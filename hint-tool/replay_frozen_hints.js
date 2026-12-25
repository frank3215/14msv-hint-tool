#!/usr/bin/env node
'use strict';

const fs = require('node:fs');
const fsp = fs.promises;
const path = require('node:path');
const crypto = require('node:crypto');
const readline = require('node:readline');
const { execFileSync } = require('node:child_process');
const { performance } = require('node:perf_hooks');
const { isDeepStrictEqual } = require('node:util');

const P = require('./prover.js');
const Certificate = require('./proof_certificate.js');
const Audit = require('./scan_proof_audit.js');

const REPO_ROOT = path.resolve(__dirname, '..');
const TOOL_NAME = 'hint-tool/replay_frozen_hints.js';
const SCHEMA_VERSION = 1;
const USAGE = '用法：node hint-tool/replay_frozen_hints.js <source.jsonl> <new-output-dir> [--id <id> ...]';

class CliError extends Error {
  constructor(message, exitCode = 1) {
    super(message);
    this.name = 'CliError';
    this.exitCode = exitCode;
  }
}

function parseArgs(argv) {
  if (argv.includes('--help') || argv.includes('-h')) return { help: true };
  const positional = [];
  const requestedIds = [];
  for (let index = 0; index < argv.length; index++) {
    const arg = argv[index];
    if (arg === '--id') {
      const value = argv[index + 1];
      if (value === undefined || value === '' || value === '--id') {
        throw new CliError('--id 后缺少提示 id', 2);
      }
      requestedIds.push(value);
      index++;
    } else if (arg.startsWith('--id=')) {
      const value = arg.slice('--id='.length);
      if (!value) throw new CliError('--id= 后缺少提示 id', 2);
      requestedIds.push(value);
    } else if (arg.startsWith('-')) {
      throw new CliError('未知选项：' + arg, 2);
    } else {
      positional.push(arg);
    }
  }
  if (positional.length !== 2) throw new CliError(USAGE, 2);
  return {
    help: false,
    source: path.resolve(positional[0]),
    outputDir: path.resolve(positional[1]),
    requestedIds,
  };
}

function messageOf(error) {
  return error && error.message ? error.message : String(error);
}

function roundMs(value) {
  return Math.round(value * 1000) / 1000;
}

function sha256(value) {
  return crypto.createHash('sha256').update(value).digest('hex');
}

async function hashFile(filePath) {
  const hash = crypto.createHash('sha256');
  for await (const chunk of fs.createReadStream(filePath)) hash.update(chunk);
  return hash.digest('hex');
}

function deepFreeze(value, seen = new WeakSet()) {
  if (!value || typeof value !== 'object' || seen.has(value)) return value;
  seen.add(value);
  for (const key of Object.keys(value)) deepFreeze(value[key], seen);
  return Object.freeze(value);
}

function runGit(args) {
  return execFileSync('git', args, {
    cwd: REPO_ROOT,
    encoding: 'utf8',
    maxBuffer: 32 * 1024 * 1024,
    stdio: ['ignore', 'pipe', 'pipe'],
  });
}

function captureRepoSnapshot() {
  const snapshot = {
    root: REPO_ROOT,
    commit: null,
    dirty: null,
    status: [],
    loadedFiles: {},
    error: null,
  };
  try {
    snapshot.commit = runGit(['rev-parse', 'HEAD']).trim();
    const rawStatus = runGit([
      '-c', 'core.quotepath=false',
      'status', '--porcelain=v1', '--untracked-files=all', '--', '.',
    ]);
    snapshot.status = rawStatus.split(/\r?\n/).filter(Boolean);
    snapshot.dirty = snapshot.status.length > 0;

    const loaded = Object.keys(require.cache)
      .filter(file => file.startsWith(REPO_ROOT + path.sep) && file.endsWith('.js'))
      .map(file => path.relative(REPO_ROOT, file).split(path.sep).join('/'))
      .sort();
    const statusByPath = new Map();
    if (loaded.length) {
      const rawLoadedStatus = runGit([
        '-c', 'core.quotepath=false',
        'status', '--porcelain=v1', '--untracked-files=all', '--', ...loaded,
      ]);
      for (const line of rawLoadedStatus.split(/\r?\n/).filter(Boolean)) {
        const status = line.slice(0, 2);
        let file = line.slice(3);
        if (file.includes(' -> ')) file = file.split(' -> ').at(-1);
        statusByPath.set(file, status);
      }
    }
    for (const relativePath of loaded) {
      const absolutePath = path.join(REPO_ROOT, ...relativePath.split('/'));
      snapshot.loadedFiles[relativePath] = {
        sha256: sha256(fs.readFileSync(absolutePath)),
        gitStatus: statusByPath.get(relativePath) || 'clean',
      };
    }
  } catch (error) {
    snapshot.error = messageOf(error);
  }
  return snapshot;
}

function loadedFilesEqual(left, right) {
  const leftKeys = Object.keys(left || {}).sort();
  const rightKeys = Object.keys(right || {}).sort();
  if (leftKeys.length !== rightKeys.length) return false;
  for (let index = 0; index < leftKeys.length; index++) {
    const key = leftKeys[index];
    if (key !== rightKeys[index]) return false;
    if (left[key].sha256 !== right[key].sha256) return false;
    if (left[key].gitStatus !== right[key].gitStatus) return false;
  }
  return true;
}

function rendererMetadata() {
  const renderPath = path.join(REPO_ROOT, 'hint-tool', 'proof_render.js');
  const auditPath = path.join(REPO_ROOT, 'hint-tool', 'scan_proof_audit.js');
  return {
    rendererVersion: Audit.CARD_METRIC_RENDERER_VERSION,
    cardMetricRendererVersionSource: 'scan_proof_audit.CARD_METRIC_RENDERER_VERSION',
    proofRenderSha256: sha256(fs.readFileSync(renderPath)),
    scanProofAuditSha256: sha256(fs.readFileSync(auditPath)),
  };
}

function emptyStats(uniqueRequestedIds) {
  return {
    sourceLines: 0,
    blankLines: 0,
    parsedRecords: 0,
    malformedRecords: 0,
    skippedRecords: 0,
    matchedRecords: 0,
    duplicateSourceRecords: 0,
    duplicateSourceIds: [],
    replayedRecords: 0,
    statusCounts: {
      replayed: 0,
      'no-proof': 0,
      error: 0,
    },
    auditClassifications: {},
    foundRequestedIds: [],
    missingRequestedIds: uniqueRequestedIds.slice(),
  };
}

async function writeJsonAtomic(filePath, value) {
  const tempPath = filePath + '.tmp';
  await fsp.writeFile(tempPath, JSON.stringify(value, null, 2) + '\n', {
    encoding: 'utf8',
    flag: 'wx',
  });
  await fsp.rename(tempPath, filePath);
}

function traceSummary(checked) {
  if (!checked || checked.ok !== true) return null;
  try {
    const trace = checked.trace;
    return {
      version: trace.version ?? null,
      status: trace.status ?? null,
      scope: trace.scope ?? null,
      stepCount: Array.isArray(trace.steps) ? trace.steps.length : null,
      assumptionCount: Array.isArray(trace.assumptions) ? trace.assumptions.length : null,
    };
  } catch (_) {
    return null;
  }
}

function addError(errors, value) {
  const text = typeof value === 'string' ? value : messageOf(value);
  if (text && !errors.includes(text)) errors.push(text);
}

async function replayOneRecord(record, context) {
  const {
    recordLine, sourcePath, outputDir, htmlDir, stats, rendererVersion, resultHandle,
  } = context;
  const recordStarted = performance.now();
  const id = record.id;
  const input = record.proverInput;
  if (!input || typeof input !== 'object' || Array.isArray(input)) {
    const errors = ['选中记录的 proverInput 缺失或不是对象'];
    const row = {
      schemaVersion: SCHEMA_VERSION,
      id,
      source: sourcePath,
      line: recordLine,
      input: null,
      proverInputJson: null,
      proverInputSha256: null,
      evidenceSha256: null,
      rendererVersion,
      status: 'error',
      result: null,
      certificateVerification: { ok: false, errors, trace: null },
      inputUnchangedAfterProve: null,
      inputUnchangedAfterAudit: null,
      audit: null,
      classification: null,
      needsHumanReview: null,
      renderedCardCount: null,
      text: null,
      htmlPath: null,
      htmlRelativePath: null,
      htmlSha256: null,
      htmlLength: null,
      timings: { totalMs: roundMs(performance.now() - recordStarted) },
      errors,
    };
    await resultHandle.write(JSON.stringify(row) + '\n');
    stats.replayedRecords++;
    stats.statusCounts.error++;
    return;
  }

  const proverInputJson = JSON.stringify(input);
  const evidenceJson = JSON.stringify(input.evidence);
  const proverInputSha256 = sha256(proverInputJson);
  const evidenceSha256 = evidenceJson === undefined ? null : sha256(evidenceJson);
  // Freeze the parsed record.proverInput itself. The solver gets an unfrozen deep copy.
  deepFreeze(input);

  const errors = [];
  const timings = {};
  let result = null;
  let resultForOutput = null;
  let solverInput = null;
  let inputUnchangedAfterProve = null;
  let proveThrew = false;
  let proveMs = null;
  let proveStarted = null;
  try {
    solverInput = structuredClone(input);
    proveStarted = performance.now();
    result = P.proveHint(solverInput);
    proveMs = roundMs(performance.now() - proveStarted);
    resultForOutput = result === undefined ? null : result;
    inputUnchangedAfterProve = isDeepStrictEqual(solverInput, input);
    if (!inputUnchangedAfterProve) {
      addError(errors, 'P.proveHint 修改了传入的深复制 proverInput');
    }
    if (result && result.ok !== true && result.error) addError(errors, result.error);
  } catch (error) {
    proveThrew = true;
    proveMs = proveStarted === null ? null : roundMs(performance.now() - proveStarted);
    addError(errors, (proveStarted === null ? '深复制 proverInput 异常：' : 'P.proveHint 异常：') +
      messageOf(error));
  }
  timings.proveMs = proveMs;

  const proof = result && result.proof ? result.proof : null;
  let checked = null;
  let verifyMs = null;
  const verifyStarted = performance.now();
  try {
    checked = Certificate.verifyProof(proof === null ? undefined : structuredClone(proof));
  } catch (error) {
    checked = { ok: false, errors: ['Certificate.verifyProof 异常：' + messageOf(error)] };
  }
  verifyMs = roundMs(performance.now() - verifyStarted);
  timings.verifyMs = verifyMs;

  const certificateOk = !!(checked && checked.ok === true);
  if (proof !== null && !certificateOk) {
    for (const error of (checked && checked.errors) || ['Certificate.verifyProof 未通过']) {
      addError(errors, error);
    }
  }
  if (result && result.ok === true && proof === null) {
    addError(errors, 'P.proveHint 返回 ok:true 但缺少 proof');
  }

  let text = null;
  let textRenderError = null;
  let textRenderInvalid = false;
  let textMs = null;
  if (proof !== null) {
    const textStarted = performance.now();
    try {
      text = P.renderProofText(structuredClone(proof), input);
      if (typeof text !== 'string') {
        textRenderInvalid = true;
        addError(errors, 'P.renderProofText 未返回字符串');
      }
    } catch (error) {
      textRenderError = messageOf(error);
      addError(errors, 'P.renderProofText 异常：' + textRenderError);
    }
    textMs = roundMs(performance.now() - textStarted);
  }
  timings.renderTextMs = textMs;

  let html = null;
  let htmlRenderError = null;
  let htmlRenderInvalid = false;
  let htmlMs = null;
  if (proof !== null) {
    const htmlStarted = performance.now();
    try {
      html = P.renderProofHtml(structuredClone(proof), input);
      if (typeof html !== 'string') {
        htmlRenderInvalid = true;
        addError(errors, 'P.renderProofHtml 未返回字符串');
      } else if (!html) {
        htmlRenderInvalid = true;
        addError(errors, 'P.renderProofHtml 返回空内容');
      }
    } catch (error) {
      htmlRenderError = messageOf(error);
      addError(errors, 'P.renderProofHtml 异常：' + htmlRenderError);
    }
    htmlMs = roundMs(performance.now() - htmlStarted);
  }
  timings.renderHtmlMs = htmlMs;

  let htmlRelativePath = null;
  let htmlPath = null;
  let htmlSha256 = null;
  let htmlLength = null;
  let writeHtmlMs = null;
  if (typeof html === 'string') {
    htmlRelativePath = path.posix.join('html', `line-${String(recordLine).padStart(8, '0')}.html`);
    htmlPath = path.join(outputDir, htmlRelativePath);
    htmlSha256 = sha256(html);
    htmlLength = Buffer.byteLength(html, 'utf8');
    const writeStarted = performance.now();
    await fsp.writeFile(path.join(htmlDir, path.basename(htmlRelativePath)), html, {
      encoding: 'utf8',
      flag: 'wx',
    });
    writeHtmlMs = roundMs(performance.now() - writeStarted);
  }
  timings.writeHtmlMs = writeHtmlMs;

  let audit = null;
  let auditError = null;
  let auditMs = null;
  let inputUnchangedAfterAudit = null;
  const auditStarted = performance.now();
  try {
    const auditResult = resultForOutput === null ? null : structuredClone(resultForOutput);
    audit = Audit.auditProof(structuredClone(input), auditResult);
    inputUnchangedAfterAudit = isDeepStrictEqual(input, JSON.parse(proverInputJson));
    if (!inputUnchangedAfterAudit) addError(errors, '重放流程修改了冻结的 proverInput');
    if (audit && audit.classification === 'invalid-proof') {
      addError(errors, '审计分类为 invalid-proof：' + (audit.reason || '未给出原因'));
    }
    if (proof !== null && audit && audit.verified !== true &&
        audit.classification !== 'invalid-proof') {
      addError(errors, '公开证书重放通过，但审计未标记 verified:true');
    }
  } catch (error) {
    auditError = messageOf(error);
    addError(errors, 'scan_proof_audit.auditProof 异常：' + auditError);
  }
  auditMs = roundMs(performance.now() - auditStarted);
  timings.auditMs = auditMs;

  const hasCriticalError = proveThrew ||
    inputUnchangedAfterProve !== true ||
    inputUnchangedAfterAudit !== true ||
    (proof !== null && !certificateOk) ||
    (result && result.ok === true && proof === null) ||
    textRenderError !== null ||
    textRenderInvalid ||
    htmlRenderError !== null ||
    htmlRenderInvalid ||
    auditError !== null ||
    (audit && audit.classification === 'invalid-proof') ||
    (proof !== null && audit && audit.verified !== true &&
      audit.classification !== 'invalid-proof');
  let status;
  if (hasCriticalError) status = 'error';
  else if (result && result.ok === true && proof !== null) status = 'replayed';
  else status = 'no-proof';

  const renderedCardCount = audit && Object.prototype.hasOwnProperty.call(audit, 'renderedCardCount')
    ? audit.renderedCardCount
    : null;
  timings.totalMs = roundMs(performance.now() - recordStarted);

  const row = {
    schemaVersion: SCHEMA_VERSION,
    id,
    source: sourcePath,
    line: recordLine,
    input,
    proverInputJson,
    proverInputSha256,
    evidenceSha256,
    rendererVersion,
    status,
    result: resultForOutput,
    certificateVerification: {
      ok: !!(checked && checked.ok),
      errors: checked && Array.isArray(checked.errors) ? checked.errors : [],
      trace: traceSummary(checked),
    },
    inputUnchangedAfterProve,
    inputUnchangedAfterAudit,
    audit,
    classification: audit ? audit.classification ?? null : null,
    needsHumanReview: audit ? audit.needsHumanReview ?? null : null,
    renderedCardCount,
    text,
    htmlPath,
    htmlRelativePath,
    htmlSha256,
    htmlLength,
    timings,
    errors,
  };
  await resultHandle.write(JSON.stringify(row) + '\n');

  stats.replayedRecords++;
  stats.statusCounts[status]++;
  const classification = row.classification;
  if (classification) {
    stats.auditClassifications[classification] =
      (stats.auditClassifications[classification] || 0) + 1;
  }
}

async function replay(options) {
  const started = performance.now();
  const startedAt = new Date().toISOString();

  let outputStat = null;
  try {
    outputStat = await fsp.lstat(options.outputDir);
  } catch (error) {
    if (error.code !== 'ENOENT') throw error;
  }
  if (outputStat !== null) {
    throw new CliError('输出目录已存在，拒绝覆盖：' + options.outputDir, 2);
  }

  let sourceStat = null;
  try {
    sourceStat = await fsp.stat(options.source);
  } catch (error) {
    throw new CliError('无法读取源 JSONL：' + messageOf(error), 1);
  }
  if (!sourceStat.isFile()) throw new CliError('源路径不是普通文件：' + options.source, 1);

  const startHash = await hashFile(options.source);
  const startStat = await fsp.stat(options.source);
  const repoStart = captureRepoSnapshot();
  const renderer = rendererMetadata();

  try {
    await fsp.mkdir(path.dirname(options.outputDir), { recursive: true });
    await fsp.mkdir(options.outputDir);
  } catch (error) {
    if (error.code === 'EEXIST') {
      throw new CliError('输出目录已存在，拒绝覆盖：' + options.outputDir, 2);
    }
    throw new CliError('无法创建输出目录：' + messageOf(error), 1);
  }
  const htmlDir = path.join(options.outputDir, 'html');
  await fsp.mkdir(htmlDir);

  const uniqueRequestedIds = Array.from(new Set(options.requestedIds));
  const duplicateRequestedIds = uniqueRequestedIds.filter(id =>
    options.requestedIds.filter(value => value === id).length > 1);
  const wantedIds = new Set(uniqueRequestedIds);
  const foundIds = new Set();
  const firstLineById = new Map();
  const stats = emptyStats(uniqueRequestedIds);
  const manifestPath = path.join(options.outputDir, 'manifest.json');
  const resultsPath = path.join(options.outputDir, 'results.jsonl');
  const runErrors = [];

  const manifest = {
    schemaVersion: SCHEMA_VERSION,
    kind: 'frozen-hint-replay-manifest',
    tool: TOOL_NAME,
    state: 'running',
    startedAt,
    finishedAt: null,
    durationMs: null,
    invocation: {
      source: options.source,
      outputDir: options.outputDir,
      requestedIds: options.requestedIds,
      requestedIdCount: options.requestedIds.length,
      uniqueRequestedIdCount: uniqueRequestedIds.length,
      duplicateRequestedIds,
    },
    source: {
      path: options.source,
      startSha256: startHash,
      endSha256: null,
      unchanged: null,
      start: {
        size: startStat.size,
        mtimeMs: startStat.mtimeMs,
        ino: startStat.ino,
      },
      end: null,
    },
    rendererVersion: renderer.rendererVersion,
    renderer,
    repo: {
      start: repoStart,
      end: null,
      selectedFilesStableDuringRun: null,
      statusStableDuringRun: null,
    },
    stats,
    errors: runErrors,
  };
  await fsp.writeFile(manifestPath, JSON.stringify(manifest, null, 2) + '\n', 'utf8');

  let resultHandle = null;
  let streamError = null;
  try {
    resultHandle = await fsp.open(resultsPath, 'wx');
    const inputStream = fs.createReadStream(options.source);
    const lines = readline.createInterface({
      input: inputStream,
      crlfDelay: Infinity,
    });
    let lineNumber = 0;
    try {
      for await (const rawLine of lines) {
        lineNumber++;
        stats.sourceLines++;
        if (!rawLine.trim()) {
          stats.blankLines++;
          continue;
        }
        let record;
        try {
          record = JSON.parse(rawLine);
          if (!record || typeof record !== 'object' || Array.isArray(record)) {
            throw new Error('记录不是 JSON 对象');
          }
        } catch (error) {
          stats.malformedRecords++;
          stats.statusCounts.error++;
          const row = {
            schemaVersion: SCHEMA_VERSION,
            id: null,
            source: options.source,
            line: lineNumber,
            input: null,
            proverInputJson: null,
            proverInputSha256: null,
            evidenceSha256: null,
            rendererVersion: renderer.rendererVersion,
            status: 'error',
            result: null,
            certificateVerification: { ok: false, errors: [], trace: null },
            inputUnchangedAfterProve: null,
            inputUnchangedAfterAudit: null,
            audit: null,
            classification: null,
            needsHumanReview: null,
            renderedCardCount: null,
            text: null,
            htmlPath: null,
            htmlRelativePath: null,
            htmlSha256: null,
            htmlLength: null,
            timings: { totalMs: 0 },
            errors: ['JSON 解析失败：' + messageOf(error)],
          };
          await resultHandle.write(JSON.stringify(row) + '\n');
          continue;
        }
        stats.parsedRecords++;
        if (typeof record.id !== 'string' || !record.id) {
          stats.malformedRecords++;
          stats.statusCounts.error++;
          const row = {
            schemaVersion: SCHEMA_VERSION,
            id: null,
            source: options.source,
            line: lineNumber,
            input: record.proverInput ?? null,
            proverInputJson: null,
            proverInputSha256: null,
            evidenceSha256: null,
            rendererVersion: renderer.rendererVersion,
            status: 'error',
            result: null,
            certificateVerification: { ok: false, errors: [], trace: null },
            inputUnchangedAfterProve: null,
            inputUnchangedAfterAudit: null,
            audit: null,
            classification: null,
            needsHumanReview: null,
            renderedCardCount: null,
            text: null,
            htmlPath: null,
            htmlRelativePath: null,
            htmlSha256: null,
            htmlLength: null,
            timings: { totalMs: 0 },
            errors: ['记录缺少非空字符串 id'],
          };
          await resultHandle.write(JSON.stringify(row) + '\n');
          continue;
        }
        if (wantedIds.size && !wantedIds.has(record.id)) {
          stats.skippedRecords++;
          continue;
        }
        stats.matchedRecords++;
        if (foundIds.has(record.id)) {
          const firstLine = firstLineById.get(record.id);
          stats.duplicateSourceRecords++;
          stats.duplicateSourceIds.push({
            id: record.id,
            firstLine,
            duplicateLine: lineNumber,
          });
          addError(runErrors,
            `源 JSONL 存在重复 id：${record.id}（首次第 ${firstLine} 行，再次第 ${lineNumber} 行），已跳过后一条`);
          continue;
        }
        foundIds.add(record.id);
        firstLineById.set(record.id, lineNumber);
        if (!record.proverInput || typeof record.proverInput !== 'object' ||
            Array.isArray(record.proverInput)) {
          stats.malformedRecords++;
        }
        await replayOneRecord(record, {
          recordLine: lineNumber,
          sourcePath: options.source,
          outputDir: options.outputDir,
          htmlDir,
          stats,
          rendererVersion: renderer.rendererVersion,
          resultHandle,
        });
      }
    } finally {
      lines.close();
      inputStream.destroy();
    }
  } catch (error) {
    streamError = error;
    addError(runErrors, '流式重放中断：' + messageOf(error));
  } finally {
    if (resultHandle !== null) {
      try {
        await resultHandle.close();
      } catch (error) {
        addError(runErrors, '关闭 results.jsonl 失败：' + messageOf(error));
      }
    }
  }

  let endHash = null;
  let endStat = null;
  let sourceUnchanged = false;
  try {
    endHash = await hashFile(options.source);
    endStat = await fsp.stat(options.source);
    sourceUnchanged = startHash === endHash &&
      startStat.size === endStat.size &&
      startStat.mtimeMs === endStat.mtimeMs &&
      startStat.ino === endStat.ino;
  } catch (error) {
    addError(runErrors, '重放结束时无法核对源 JSONL：' + messageOf(error));
  }
  const repoEnd = captureRepoSnapshot();
  if (!sourceUnchanged) addError(runErrors, '源 JSONL 在重放期间发生变化');

  const selectedFilesStableDuringRun =
    repoStart.commit === repoEnd.commit &&
    loadedFilesEqual(repoStart.loadedFiles, repoEnd.loadedFiles);
  const statusStableDuringRun = isDeepStrictEqual(repoStart.status, repoEnd.status);
  if (!selectedFilesStableDuringRun) {
    addError(runErrors, '已加载仓库模块或提交在重放期间发生变化');
  }
  if (repoStart.error) addError(runErrors, '记录开始仓库状态失败：' + repoStart.error);
  if (repoEnd.error) addError(runErrors, '记录结束仓库状态失败：' + repoEnd.error);

  stats.foundRequestedIds = uniqueRequestedIds.filter(id => foundIds.has(id));
  stats.missingRequestedIds = uniqueRequestedIds.filter(id => !foundIds.has(id));

  const finishedAt = new Date().toISOString();
  const durationMs = roundMs(performance.now() - started);
  manifest.state = (streamError || runErrors.length || stats.malformedRecords ||
    stats.missingRequestedIds.length || stats.duplicateSourceRecords ||
    stats.statusCounts.error) ? 'failed' : 'completed';
  manifest.finishedAt = finishedAt;
  manifest.durationMs = durationMs;
  manifest.source.endSha256 = endHash;
  manifest.source.unchanged = sourceUnchanged;
  manifest.source.end = endStat === null ? null : {
    size: endStat.size,
    mtimeMs: endStat.mtimeMs,
    ino: endStat.ino,
  };
  manifest.repo.end = repoEnd;
  manifest.repo.selectedFilesStableDuringRun = selectedFilesStableDuringRun;
  manifest.repo.statusStableDuringRun = statusStableDuringRun;
  await writeJsonAtomic(manifestPath, manifest);

  const exitCode = manifest.state === 'completed' ? 0 : 1;
  return {
    exitCode,
    summary: {
      state: manifest.state,
      outputDir: options.outputDir,
      manifestPath,
      resultsPath,
      htmlDir,
      sourceUnchanged,
      repoDirtyAtStart: repoStart.dirty,
      repoDirtyAtEnd: repoEnd.dirty,
      selectedFilesStableDuringRun,
      statusStableDuringRun,
      stats,
      errors: runErrors,
    },
  };
}

async function main() {
  let options;
  try {
    options = parseArgs(process.argv.slice(2));
    if (options.help) {
      console.log(USAGE);
      return;
    }
    const result = await replay(options);
    console.log(JSON.stringify(result.summary));
    if (result.exitCode !== 0) {
      const missing = result.summary.stats.missingRequestedIds;
      if (missing.length) console.error('未命中的 --id：' + missing.join(', '));
      if (result.summary.errors.length) {
        console.error('重放存在问题：' + result.summary.errors.join('；'));
      }
      process.exitCode = result.exitCode;
    }
  } catch (error) {
    console.error(messageOf(error));
    process.exitCode = error instanceof CliError ? error.exitCode : 1;
  }
}

if (require.main === module) main();

module.exports = {
  parseArgs,
  replay,
};
