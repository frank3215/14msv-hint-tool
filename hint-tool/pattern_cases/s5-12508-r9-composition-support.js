'use strict';

/*
 * Production acceptance for the two standard connected-region fixtures.
 *
 * Each fixture's find entry calls Prover.proveHint(publicInput) with no
 * options. The returned proof is replayed by the public Certificate verifier,
 * and the audit below resolves every count-sum premise to the actual block or
 * physical-source step that produced it. Merely having an operator name in
 * the trace is not accepted.
 */
const assert = require('node:assert/strict');
const fs = require('node:fs');
const Prover = require('../prover.js');
const Certificate = require('../proof_certificate.js');
const Block = require('../proof_snake_block_count.js');
const Original = require('./s5-12508-r9-composition-original.js');
const Promoted = require('./s5-12508-r9-composition-promoted.js');

const DATA =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/next-sp-gap-dispatch-5fd42c8.json';

const EXPECTED_ORIGINAL = [
  'count.source',
  'count.snake-block-max3',
  'count.snake-block-max3',
  'count.source',
  'count.sum',
  'count.remainder',
  'count.source',
  'count.remainder',
  'count.conn-separator',
  'count.fill',
];
const EXPECTED_PROMOTED = [
  'count.source',
  'count.snake-block-max3',
  'count.snake-block-max3',
  'count.snake-block-max3',
  'count.sum',
  'count.remainder',
  'count.snake-block-max3',
  'count.snake-block-max3',
  'count.snake-block-max3',
  'count.sum',
  'count.remainder',
  'count.conn-separator',
  'count.fill',
];
const ORIGINAL_LOWER = [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24];
const ORIGINAL_UPPER = [3, 4, 8, 9];

const nameOf = entry => entry.step.op || entry.step.rule?.type;
const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
  a.length === b.length && a.every((cell, index) => cell === b[index]);
const unionCells = items => [...new Set(items.flatMap(item => item.cells))]
  .sort((a, b) => a - b);
const factKey = ref => JSON.stringify([
  ref?.kind || 'prop', ref?.scope ?? null, ref?.id ?? null,
]);

function claimOf(entry) {
  const claims = entry.step.claims || [];
  assert.equal(claims.length, 1,
    '第 ' + (entry.index + 1) + ' 步必须只发布一个结论');
  return claims[0];
}

function countBody(entry) {
  const claim = claimOf(entry);
  assert.equal(claim.prop?.theory, 'count',
    '第 ' + (entry.index + 1) + ' 步应发布计数结论');
  return claim.prop.body;
}

function publicInput(ctx, target) {
  assert.equal(ctx.snake, true, 'fixture 必须启用 [S]');
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { cell: target.cell, value: target.value },
    evidence: [
      { kind: 'snake' },
      ...(Number.isInteger(ctx.total)
        ? [{ kind: 'total', value: ctx.total }]
        : []),
    ],
    snake: true,
    ...(Number.isInteger(ctx.total) ? { total: ctx.total } : {}),
  };
}

function provePublic(input, label) {
  // Final acceptance uses the real public default, with no options argument.
  const result = Prover.proveHint(structuredClone(input));
  assert.equal(result.ok, true, label + ': ' + (result.error || '未找到证明'));
  assert.equal(result.proof?.mode, 'direct', label + ' 应返回直接证明');
  assert.equal(result.proof?.verified, true,
    label + ' 的生产返回必须已经通过公共校验');
  assert.equal(result.proof.root?.direct, true, label + ' 的根节点必须是直接证明');
  const checked = Certificate.verifyProof(result.proof);
  assert.equal(checked.ok, true,
    label + ': ' + (checked.errors || []).join('；'));
  assert.equal(checked.trace?.status, 'proved');
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(entry => entry.children.length === 0),
    label + ' 必须是无分支的直接证明');
  return { result, checked };
}

function auditTrace(trace, target, expectedOps, label) {
  const entries = trace.steps;
  assert.equal(entries.length, expectedOps.length,
    label + ' 的公共 Certificate 必须包含完整 ' + expectedOps.length + ' 步');
  const used = Certificate.directGoalSteps(trace, target);
  assert.equal(used.length, expectedOps.length,
    label + ' 不得夹带未参与目标读取链的步骤');
  assert.deepEqual(used.map(entry => entry.index),
    entries.map((_, index) => index),
    label + ' 的全部步骤必须按顺序进入目标读取链');
  assert.deepEqual(used.map(nameOf), expectedOps, label + ' 步骤顺序不符');

  const producers = new Map();
  for (const entry of used) {
    claimOf(entry);
    for (const fact of entry.facts || []) {
      if (fact?.id === undefined) continue;
      const key = factKey(fact);
      assert(!producers.has(key), label + ' 重复发布了事实 ' + key);
      producers.set(key, entry);
    }
    const refs = new Set((entry.refs || []).map(factKey));
    for (const ref of entry.step.premises || []) {
      assert(refs.has(factKey(ref)),
        label + ' 第 ' + (entry.index + 1) + ' 步的前提未被公共重放记录');
      if (ref.id === undefined) continue;
      const producer = producers.get(factKey(ref));
      assert(producer,
        label + ' 第 ' + (entry.index + 1) + ' 步的前提没有对应的已重放来源');
      assert(producer.index < entry.index,
        label + ' 第 ' + (entry.index + 1) + ' 步只能引用前面已经推出的事实');
    }
  }

  function dependsOn(entry, needed, seen = new Set()) {
    if (entry === needed) return true;
    if (!entry || seen.has(entry)) return false;
    seen.add(entry);
    return (entry.step.premises || [])
      .filter(ref => ref.id !== undefined)
      .some(ref => {
        const producer = producers.get(factKey(ref));
        return producer && dependsOn(producer, needed, new Set(seen));
      });
  }
  const conclusion = used.at(-1);
  for (const entry of used) {
    assert(dependsOn(conclusion, entry),
      label + ' 第 ' + (entry.index + 1) + ' 步不在最终目标的前提依赖里');
  }
  return { used, producers };
}

function premiseProducers(entry, producers) {
  return (entry.step.premises || [])
    .filter(ref => ref.id !== undefined)
    .map(ref => {
      const producer = producers.get(factKey(ref));
      assert(producer,
        '第 ' + (entry.index + 1) + ' 步的前提 ' + factKey(ref) +
        ' 没有对应的实际来源步骤');
      return producer;
    });
}

function blockInfos(used, N) {
  return used.filter(entry => entry.step.op === Block.OPERATOR)
    .map(entry => {
      const body = countBody(entry);
      const top = entry.step.args?.top;
      const cells = Block.blockAt(N, top);
      assert(cells, 'block 步骤必须给出合法的 2x2 左上角');
      assert(sameCells(body.cells, cells),
        'block 步骤发布的格组必须与 args.top 的 2x2 一致');
      assert.equal(body.side, 'max');
      assert.equal(body.value, 3);
      assert.deepEqual(entry.step.premises, [],
        'snake-block 来源不应依赖其他计数前提');
      return {
        entry,
        top,
        cells: body.cells.slice(),
        value: body.value,
      };
    });
}

function auditOriginal(trace, target = Original.input.target) {
  const label = Original.id;
  const { used, producers } = auditTrace(
    trace, target, EXPECTED_ORIGINAL, label);

  const totalSource = used[0];
  assert.deepEqual(totalSource.step.premises, [{ kind: 'total' }]);
  const totalBody = countBody(totalSource);
  assert.equal(totalBody.side, 'exact');
  assert.equal(totalBody.value, 10);

  const blocks = blockInfos(used, Original.input.N);
  assert.equal(blocks.length, 2, '原盘目标依赖链应有两块 2x2 上界');
  const blockByEntry = new Map(blocks.map(block => [block.entry, block]));

  const sum = used[4];
  const sumBody = countBody(sum);
  assert.deepEqual(sumBody, {
    cells: ORIGINAL_LOWER, side: 'max', value: 9,
  });
  const sumDeps = premiseProducers(sum, producers);
  assert.equal(sumDeps.length, 3);
  const blockDeps = sumDeps.filter(entry =>
    entry.step.op === Block.OPERATOR);
  const capacityDeps = sumDeps.filter(entry =>
    entry.step.op === 'count.source');
  assert.equal(blockDeps.length, 2,
    'sum 必须实际引用两块 2x2 上界');
  assert.equal(capacityDeps.length, 1,
    'sum 必须再实际引用剩余格的物理上界');
  assert(blockDeps.every(entry => blockByEntry.has(entry)),
    'sum 的两块前提必须来自目标链里的真实 block 步骤');
  assert.deepEqual(
    blockDeps.map(entry => entry.index).sort((a, b) => a - b),
    blocks.map(block => block.entry.index).sort((a, b) => a - b),
    '不能出现只挂名但未进入 sum 的 block 步骤');

  const blockCells = blocks.flatMap(block => block.cells);
  assert.equal(new Set(blockCells).size, 8,
    '原盘两块 2x2 必须两两不交');
  const rest = ORIGINAL_LOWER.filter(cell =>
    !blockCells.includes(cell));
  assert.equal(rest.length, 3);
  const capacitySource = capacityDeps[0];
  assert.deepEqual(capacitySource.step.premises,
    [{ kind: 'capacity', cells: rest }]);
  assert.deepEqual(countBody(capacitySource), {
    cells: rest, side: 'max', value: 3,
  });
  assert(sameCells(
    unionCells([...blocks, { cells: rest }]),
    ORIGINAL_LOWER,
  ));

  const upperMin = used[5];
  assert.deepEqual(countBody(upperMin), {
    cells: ORIGINAL_UPPER, side: 'min', value: 1,
  });
  assert.deepEqual(
    premiseProducers(upperMin, producers).map(entry => entry.index),
    [totalSource.index, sum.index],
  );

  const upperSource = used[6];
  assert.deepEqual(upperSource.step.premises,
    [{ kind: 'capacity', cells: ORIGINAL_UPPER }]);
  assert.deepEqual(countBody(upperSource), {
    cells: ORIGINAL_UPPER, side: 'max', value: 4,
  });

  const lowerMin = used[7];
  assert.deepEqual(countBody(lowerMin), {
    cells: ORIGINAL_LOWER, side: 'min', value: 6,
  });
  assert.deepEqual(
    premiseProducers(lowerMin, producers).map(entry => entry.index),
    [totalSource.index, upperSource.index],
  );

  const separator = used[8];
  assert.deepEqual(countBody(separator), {
    cells: [9], side: 'min', value: 1,
  });
  assert.deepEqual(
    premiseProducers(separator, producers).map(entry => entry.index),
    [upperMin.index, lowerMin.index],
  );

  const fill = used[9];
  assert.deepEqual(claimOf(fill).prop, {
    theory: 'bool', body: { cell: 9, val: 1 },
  });
  assert.deepEqual(
    premiseProducers(fill, producers).map(entry => entry.index),
    [separator.index],
  );

  for (let omitted = 0; omitted < blocks.length; omitted++) {
    const kept = blocks.filter((_, index) => index !== omitted);
    const covered = new Set(kept.flatMap(block => block.cells));
    const remainder = ORIGINAL_LOWER.filter(cell => !covered.has(cell));
    const cap = kept.reduce((value, block) => value + block.value, 0) +
      remainder.length;
    assert.equal(remainder.length, 7);
    assert.equal(cap, Original.input.total);
  }

  return {
    steps: used.length,
    blocks: blocks.length,
    rest,
  };
}

function auditPromoted(trace, target = Promoted.input.target) {
  const label = Promoted.id;
  const { used, producers } = auditTrace(
    trace, target, EXPECTED_PROMOTED, label);

  const totalSource = used[0];
  assert.deepEqual(totalSource.step.premises, [{ kind: 'total' }]);
  const totalBody = countBody(totalSource);
  assert.equal(totalBody.side, 'exact');
  assert.equal(totalBody.value, 10);

  const blocks = blockInfos(used, Promoted.input.N);
  assert.equal(blocks.length, 6,
    'N=11 推广应实际发布两侧共六块 2x2 上界');
  const blockByEntry = new Map(blocks.map(block => [block.entry, block]));

  const sums = used.filter(entry => entry.step.op === 'count.sum');
  assert.equal(sums.length, 2);
  const sides = sums.map(sum => countBody(sum).cells);
  assert.deepEqual(sides.map(side => side.length), [12, 12]);
  assert.equal(new Set(sides.flat()).size, 24,
    '两侧各 12 格必须互不重叠');
  assert(sameCells(totalBody.cells, unionCells(sides.map(cells => ({ cells })))),
    '全盘精确计数必须正好覆盖桥分出的 24 个未知格');

  const referencedBlocks = [];
  for (const sum of sums) {
    const body = countBody(sum);
    assert.equal(body.side, 'max');
    assert.equal(body.value, 9);
    assert.equal(sum.step.premises.length, 3,
      '每侧的 sum 必须恰有三个实际前提');
    const deps = premiseProducers(sum, producers);
    assert.equal(deps.length, 3);
    assert(deps.every(entry => entry.step.op === Block.OPERATOR),
      '每侧 sum 的三个前提必须全部来自实际 block 来源，而非只检查名字');
    const sideBlocks = deps.map(entry => {
      const block = blockByEntry.get(entry);
      assert(block, 'sum 的前提必须对应目标链中的真实 block 步骤');
      return block;
    });
    assert.equal(new Set(sideBlocks.map(block => block.entry.index)).size, 3,
      '同一侧 sum 不能重复引用同一块');
    assert.equal(new Set(sideBlocks.flatMap(block => block.cells)).size, 12,
      '每侧三块 2x2 必须两两不交');
    assert(sameCells(unionCells(sideBlocks), body.cells),
      '每侧三块必须恰好铺满该侧，sum 才能给出 max 9');
    referencedBlocks.push(...sideBlocks.map(block => block.entry.index));
  }
  assert.deepEqual(
    [...new Set(referencedBlocks)].sort((a, b) => a - b),
    blocks.map(block => block.entry.index).sort((a, b) => a - b),
    '六个 block 都必须实际进入某个 sum 前提，不能有装饰性步骤',
  );
  assert.equal(referencedBlocks.length, 6);

  const remainders = used.filter(entry =>
    entry.step.op === 'count.remainder');
  assert.equal(remainders.length, 2);
  for (const remainder of remainders) {
    const body = countBody(remainder);
    assert.equal(body.side, 'min');
    assert.equal(body.value, 1);
    const deps = premiseProducers(remainder, producers);
    assert.equal(deps.length, 2);
    assert.equal(deps[0], totalSource,
      '余数的全盘下界必须实际引用已发布的总数来源');
    assert.equal(deps[1].step.op, 'count.sum');
    const otherSide = sides.find(side =>
      !sameCells(side, countBody(deps[1]).cells));
    assert(sameCells(body.cells, otherSide),
      '总数减去一侧 max 9 后，剩余格组必须正好是另一侧');
  }
  assert.deepEqual(
    remainders.map(entry =>
      premiseProducers(entry, producers)[1].index).sort((a, b) => a - b),
    sums.map(sum => sum.index).sort((a, b) => a - b),
    '两侧各自的三块上界都必须实际进入一次余数推导',
  );

  const separator = used[11];
  assert.deepEqual(countBody(separator), {
    cells: [16], side: 'min', value: 1,
  });
  assert.deepEqual(
    premiseProducers(separator, producers).map(entry => entry.index),
    remainders.map(entry => entry.index),
    'separator 必须实际引用桥两侧各自的正下界',
  );

  const fill = used[12];
  assert.deepEqual(claimOf(fill).prop, {
    theory: 'bool', body: { cell: 16, val: 1 },
  });
  assert.deepEqual(
    premiseProducers(fill, producers).map(entry => entry.index),
    [separator.index],
  );

  for (const side of sides) {
    const sideBlocks = blocks.filter(block =>
      block.cells.every(cell => side.includes(cell)));
    assert.equal(sideBlocks.length, 3);
    for (let omitted = 0; omitted < sideBlocks.length; omitted++) {
      const kept = sideBlocks.filter((_, index) => index !== omitted);
      const covered = new Set(kept.flatMap(block => block.cells));
      const remainder = side.filter(cell => !covered.has(cell));
      const cap = kept.reduce((value, block) => value + block.value, 0) +
        remainder.length;
      assert.equal(remainder.length, 4);
      assert.equal(cap, Promoted.input.total,
        '少任一块时上界仍等于总数，推不出另一侧至少一雷');
    }
  }

  return {
    steps: used.length,
    blocks: blocks.length,
    sides: sides.map(side => side.length),
  };
}

function findWith(ctx, initial, target, fixture, audit) {
  assert.equal(ctx.snake, true, 'fixture 必须启用 [S]');
  assert(Array.isArray(initial), 'finder 必须从原始盘面出发');
  assert.deepEqual(Array.from(initial), Array.from(ctx.facts),
    'finder 不得在搜索前预填事实');
  const input = publicInput(ctx, target);
  assert.deepEqual(input, fixture.input,
    '标准 board 与冻结的公开 input 必须完全一致');
  const { result, checked } = provePublic(input, fixture.id);
  audit(checked.trace, target);
  return result.proof.root;
}

function findOriginal(ctx, initial, target, fixture = Original) {
  return findWith(ctx, initial, target, fixture, auditOriginal);
}

function findPromoted(ctx, initial, target, fixture = Promoted) {
  return findWith(ctx, initial, target, fixture, auditPromoted);
}

function assertFrozenOriginal() {
  if (!fs.existsSync(DATA)) return;
  const dispatch = JSON.parse(fs.readFileSync(DATA, 'utf8'));
  assert.equal(dispatch.parentCommit,
    '5fd42c88b28f0bc3e710a14c783306db49e7efe3');
  const frozen = dispatch.hints.find(hint => hint.id === Original.id);
  assert(frozen, '冻结记录中应包含原盘 r9');
  assert.deepEqual(frozen.input, Original.input,
    '原盘输入必须与冻结记录逐字一致');
}

function main() {
  assertFrozenOriginal();
  const originalProof = provePublic(Original.input, Original.id);
  const original = auditOriginal(originalProof.checked.trace);
  const promotedProof = provePublic(Promoted.input, Promoted.id);
  const promoted = auditPromoted(promotedProof.checked.trace);

  console.log('PASS original · no-options Prover.proveHint · ' +
    original.steps + ' steps public-verified · 2 actual blocks + rest ' +
    JSON.stringify(original.rest) + ' -> max 9');
  console.log('PASS promoted · no-options Prover.proveHint · ' +
    promoted.steps + ' steps public-verified · ' +
    promoted.blocks + ' actual blocks, sides ' +
    JSON.stringify(promoted.sides) +
    '; each sum has 3 block producers and omitting any gives cap 10');
  return { original, promoted };
}

module.exports = {
  findOriginal,
  findPromoted,
  auditOriginal,
  auditPromoted,
};
if (require.main === module) main();
