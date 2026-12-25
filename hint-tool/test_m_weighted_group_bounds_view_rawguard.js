'use strict';

// Narrow M View rawguard + current representative readable-entry check.
// No math enumeration and no search changes are performed here.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Core = require('./proof_core.js');
const Certificate = require('./proof_certificate.js');
const Prover = require('./prover.js');
const GroupBounds = require('./proof_weighted_group_bounds.js');
const View = require('./proof_weighted_group_bounds_view.js');
const UniqueView = require('./proof_unique_intersection_chain_view.js');
const Audit = require('./scan_proof_audit.js');
const Support = require('./pattern_cases/m-weighted-group-bounds-support.js');
const Reps = require('./pattern_cases/m-current-reps.js');

function expectThrow(fn, pattern, label) {
  let error = null;
  try {
    fn();
  } catch (caught) {
    error = caught;
  }
  assert(error, label + ' 必须被拒绝');
  if (pattern) assert.match(error.message, pattern, label + ' 错误消息：' + error.message);
  return error.message;
}

function clone(value) {
  return structuredClone(value);
}

function checkLegalThree() {
  const saved = JSON.parse(fs.readFileSync(path.join(
    __dirname, 'pattern_cases', 'm-uniform-group-saved.json',
  ), 'utf8'));
  const expectedCards = { original: 2, k2: 3, 'strong-k2': 4 };
  const cases = saved.entries.map(entry => [
    entry.name, entry.proof, expectedCards[entry.name],
  ]);
  const summary = [];
  for (const [name, proof, expectedCards] of cases) {
    assert.equal(proof.multi, true, name + ' 必须是 multi');
    const checked = Certificate.verifyProof(clone(proof));
    assert.equal(checked.ok, true, name + ' 公共重放');
    assert.doesNotThrow(() => UniqueView.validateClaimsContainers(proof, {
      directChain: true,
    }), name + ' 共享 claims 容器校验不得误拒合法证书');
    const operatorClaims = proof.root.steps.filter(step =>
      step.kind === 'operator' && Array.isArray(step.claims) && step.claims.length);
    assert(operatorClaims.length >= (name === 'strong-k2' ? 2 : 1),
      name + ' 应包含实际 operator claims');
    const inspected = View.inspect(clone(proof), clone(checked.trace));
    const rendered = View.render(clone(proof), clone(checked.trace));
    assert(Array.isArray(inspected.records) && inspected.records.length > 0,
      name + ' inspect 应返回 records');
    assert.equal(rendered.cards.length, expectedCards, name + ' render 卡数');
    summary.push(`${name}:${rendered.cards.length}`);
  }
  console.log('PASS legal-three · ' + summary.join(' · ') +
    ' · shared claims guard accepts legal multi/operator claims');
}

function rawMutations() {
  const extra = object => { object.extra = 1; };
  const symbol = object => { object[Symbol('audit')] = 1; };
  const hidden = object => Object.defineProperty(object, 'hidden', {
    value: 1, enumerable: false, configurable: true, writable: true,
  });
  const prototype = object =>
    Object.setPrototypeOf(object, Object.create(Object.getPrototypeOf(object)));
  const nonwritable = (object, key) =>
    Object.defineProperty(object, key, { writable: false });
  const nonenumerable = (object, key) =>
    Object.defineProperty(object, key, { enumerable: false });
  const accessor = (object, key) => {
    const value = object[key];
    Object.defineProperty(object, key, {
      get() { return value; }, enumerable: true, configurable: true,
    });
  };
  const list = [];
  for (const [name, get] of [
    ['root', proof => proof.root],
    ['imports', proof => proof.root.imports],
    ['assumptions', proof => proof.root.assumptions],
    ['steps', proof => proof.root.steps],
    ['step0', proof => proof.root.steps[0]],
    ['children0', proof => proof.root.steps[0].children],
    ['premises0', proof => proof.root.steps[0].premises],
    ['claims0', proof => proof.root.steps[0].claims],
    ['cells0', proof => proof.root.steps[0].claims[0].prop.body.cells],
  ]) {
    for (const [kind, mutate] of [
      ['extra', extra], ['symbol', symbol], ['hidden', hidden],
      ['prototype', prototype],
    ]) list.push([`${name}-${kind}`, proof => mutate(get(proof))]);
  }
  for (const [name, get, key] of [
    ['root', proof => proof.root, 'direct'],
    ['steps', proof => proof.root.steps, '0'],
    ['step0', proof => proof.root.steps[0], 'op'],
    ['imports', proof => proof.root.imports, 'length'],
  ]) {
    for (const [kind, mutate] of [
      ['nonwritable', nonwritable], ['nonenumerable', nonenumerable],
      ['accessor', accessor],
    ]) {
      if (key === 'length' && kind !== 'nonwritable') continue;
      list.push([`${name}-${kind}`, proof => mutate(get(proof), key)]);
    }
  }
  list.push(
    ['facts-negative-zero', proof => {
      proof.facts[proof.facts.indexOf(0)] = -0;
    }],
    ['target-negative-zero', proof => { proof.target.value = -0; }],
    ['finish-descriptor', proof => nonwritable(proof.root.finish, 'type')],
    ['steps-hole', proof => { delete proof.root.steps[0]; }],
    ['root-direct-false', proof => { proof.root.direct = false; }],
    ['imports-real', proof => {
      proof.root.imports.push({ kind: 'prop', scope: 'root', id: 1 });
    }],
    ['assumptions-real', proof => {
      proof.root.assumptions.push({ kind: 'cell', cell: 0, val: 0 });
    }],
    ['args-date', proof => { proof.root.steps[0].args = new Date(0); }],
    ['args-map', proof => { proof.root.steps[0].args = new Map(); }],
    ['args-typed-array', proof => {
      proof.root.steps[0].args = new Uint8Array();
    }],
    ['args-custom-object', proof => {
      proof.root.steps[0].args = Object.create({});
    }],
    ['count-zero-negative-zero', proof => {
      proof.root.steps[0].claims[0].prop.body.value = -0;
    }],
  );
  return list;
}

function deepClaimsMutations() {
  return [
    ['stats-claims', proof => { proof.stats = { claims: [] }; }],
    ['stats-nested-claims', proof => {
      proof.stats = { meta: { deep: { claims: [] } } };
    }],
    ['verified-claims', proof => { proof.verified = { claims: [] }; }],
    ['verifyErrors-claims', proof => {
      proof.verifyErrors = { claims: [] };
    }],
    ['args-claims', proof => { proof.root.steps[0].args.claims = []; }],
    ['args-deep-claims', proof => {
      proof.root.steps[0].args = { ...proof.root.steps[0].args, deep: { claims: [] } };
    }],
    ['claim-prop-claims', proof => {
      proof.root.steps[0].claims[0].prop.claims = [];
    }],
    ['claim-body-claims', proof => {
      proof.root.steps[0].claims[0].prop.body.claims = [];
    }],
  ];
}

function checkRawGuard() {
  const original = Support.defaultProof(Support.ORIGINAL_BOARD).proof;
  const trace = Certificate.verifyProof(clone(original)).trace;
  for (const [label, mutate] of rawMutations()) {
    const inspectedProof = clone(original);
    mutate(inspectedProof);
    expectThrow(() => View.inspect(inspectedProof, clone(trace)), null,
      'raw-shape inspect: ' + label);
    const renderedProof = clone(original);
    mutate(renderedProof);
    expectThrow(() => View.render(renderedProof, clone(trace)), null,
      'raw-shape render: ' + label);
  }
  for (const [label, mutate] of deepClaimsMutations()) {
    const inspectedProof = clone(original);
    mutate(inspectedProof);
    expectThrow(() => View.inspect(inspectedProof, clone(trace)),
      /未授权 claims 容器/, 'metadata/deep claims inspect: ' + label);
    const renderedProof = clone(original);
    mutate(renderedProof);
    expectThrow(() => View.render(renderedProof, clone(trace)),
      /未授权 claims 容器/, 'metadata/deep claims render: ' + label);
  }

  // Accessors must be rejected by descriptor inspection without invoking the
  // getter on any raw proof/container path.
  for (const [label, install] of [
    ['root-scope-getter', proof => {
      Object.defineProperty(proof.root, 'scope', {
        enumerable: true, configurable: true,
        get() { throw new Error('root.scope getter was read'); },
      });
    }],
    ['steps-getter', proof => {
      Object.defineProperty(proof.root, 'steps', {
        enumerable: true, configurable: true,
        get() { throw new Error('root.steps getter was read'); },
      });
    }],
    ['stats-claims-getter', proof => {
      proof.stats = {};
      Object.defineProperty(proof.stats, 'claims', {
        enumerable: true, configurable: true,
        get() { throw new Error('stats.claims getter was read'); },
      });
    }],
    ['args-clue-getter', proof => {
      Object.defineProperty(proof.root.steps[0].args, 'clue', {
        enumerable: true, configurable: true,
        get() { throw new Error('args.clue getter was read'); },
      });
    }],
  ]) {
    for (const [entry, invoke] of [
      ['shared-guard', proof => UniqueView.validateClaimsContainers(proof, {
        directChain: true,
      })],
      ['view-inspect', proof => View.inspect(proof, clone(trace))],
      ['view-render', proof => View.render(proof, clone(trace))],
    ]) {
      const proof = clone(original);
      install(proof);
      let reads = 0;
      // install() above created one throwing accessor; swap it for a counter
      // so any getter read is observable without aborting the assertion first.
      const walkReplace = (value, depth = 0) => {
        if (!value || typeof value !== 'object' || depth > 8) return;
        for (const key of Reflect.ownKeys(value)) {
          const descriptor = Object.getOwnPropertyDescriptor(value, key);
          if (descriptor && typeof descriptor.get === 'function') {
            Object.defineProperty(value, key, {
              enumerable: descriptor.enumerable,
              configurable: descriptor.configurable,
              get() { reads++; return undefined; },
            });
          } else if (descriptor && 'value' in descriptor &&
              typeof descriptor.value === 'object') {
            walkReplace(descriptor.value, depth + 1);
          }
        }
      };
      walkReplace(proof);
      expectThrow(() => invoke(proof), null,
        `${entry} readonly getter: ${label}`);
      assert.equal(reads, 0,
        `${entry} readonly getter must not be read: ${label}`);
    }
  }
  console.log('PASS rawguard · raw shape ' + rawMutations().length +
    ' + metadata/deep claims ' + deepClaimsMutations().length +
    ' + readonly getters zero-read');
}

function checkUmdBrowserOrder() {
  const original = Support.defaultProof(Support.ORIGINAL_BOARD).proof;
  const trace = Certificate.verifyProof(clone(original)).trace;
  const sandbox = {
    structuredClone,
    HintEngine: require('./engine.js'),
    HintProofCore: Core,
    HintProofView: require('./proof_view.js'),
    HintProofCertificate: Certificate,
    HintProofWeightedGroupBounds: GroupBounds,
  };
  sandbox.self = sandbox;
  // index-friendly currently loads M View before Unique View.
  const code = fs.readFileSync(
    path.join(__dirname, 'proof_weighted_group_bounds_view.js'), 'utf8');
  new Function('self', code)(sandbox);
  assert.equal(typeof sandbox.HintProofWeightedGroupBoundsView?.render,
    'function', 'M View 必须在 Unique 尚未加载时仍可加载');
  sandbox.HintProofUniqueIntersectionChainView = UniqueView;
  const rendered = sandbox.HintProofWeightedGroupBoundsView.render(
    clone(original), clone(trace));
  assert.equal(rendered.cards.length, 2);
  console.log('PASS umd · M View loads before Unique and validates after Unique appears');
}

function checkCurrentReps() {
  const expectedCards = {
    'normal:M:5x5/[M][@c]5x5-10-11976@r0': 1,
    'normal:M:5x5/[M][@c]5x5-10-11976@r5': 3,
  };
  const results = [];
  for (const rep of Reps) {
    const input = clone(rep.proverInput);
    const result = Prover.proveHint(clone(input));
    assert.equal(result.ok, true, rep.id + ' 生产入口应成功');
    const checked = Prover.verifyProof(clone(result.proof));
    assert.equal(checked.ok, true, rep.id + ' 公共 verifyProof 应通过');
    assert.doesNotThrow(() => UniqueView.validateClaimsContainers(result.proof, {
      directChain: true,
    }), rep.id + ' 共享 claims guard 不得误拒合法 multi/operator claims');
    const trace = Certificate.verifyProof(clone(result.proof)).trace;
    const steps = result.proof.root.steps.map(step =>
      step.op || step.rule?.type);
    if (rep.id.endsWith('@r0')) {
      assert.doesNotMatch(steps.join('|'), /unique-intersection/);
    } else {
      assert.doesNotThrow(() => UniqueView.validateChain(
        clone(result.proof), clone(trace), { input: clone(input) }),
      rep.id + ' Unique 链 guard 应接受 multi');
    }
    const inspected = View.inspect(clone(result.proof), clone(trace), {
      input: clone(input),
    });
    const rendered = View.render(clone(result.proof), clone(trace), {
      input: clone(input),
    });
    assert(Array.isArray(inspected.records) && inspected.records.length);
    assert.equal(rendered.cards.length, expectedCards[rep.id],
      rep.id + ' View 卡数');
    const text = Prover.renderProofText(clone(result.proof), clone(input));
    const html = Prover.renderProofHtml(clone(result.proof), clone(input));
    assert(text.length > 0 && html.length > 0,
      rep.id + ' 公共 Text/HTML 应可写出');
    const audit = Audit.auditProof(clone(input), {
      ok: true, proof: clone(result.proof),
    });
    assert.equal(audit.classification, 'verified-simple-candidate',
      rep.id + ' Audit');
    results.push({
      id: rep.id,
      steps,
      cards: rendered.cards.length,
      textLength: text.length,
      htmlLength: html.length,
      audit: audit.classification,
    });
    console.log(
      `PASS current-rep ${rep.id} · ${steps.join(' → ')} · ` +
      `cards ${rendered.cards.length} · Text ${text.length} · HTML ${html.length} · ` +
      `Audit ${audit.classification}`,
    );
  }
  return results;
}

checkLegalThree();
checkRawGuard();
checkUmdBrowserOrder();
checkCurrentReps();

module.exports = { checkLegalThree, checkRawGuard, checkUmdBrowserOrder, checkCurrentReps };
