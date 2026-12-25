'use strict';

// Research probe only. It registers no operator and changes no shared file.
// The theorem checked here uses only the authorized clue readings and known
// flags in the fixture; other numbers, total mines and hidden board constraints
// are never read.
const assert = require('node:assert/strict');
const Fixtures = require('./m5-weighted-overlap-fixtures.js');
const Core = require('../proof_core.js');
const Engine = require('../engine.js');
const Composition = require('../proof_composition.js');
const Operators = require('../proof_operators.js');
const State = require('../proof_state.js');
const Prover = require('../prover.js');
const Side = require('../proof_weighted_side_comparison.js');
const defaultOperatorsBeforeRequire = Object.keys(
  Composition.registry.operators).sort();
const GroupBounds = require('../proof_weighted_group_bounds.js');
assert.deepEqual(Object.keys(Composition.registry.operators).sort(),
  defaultOperatorsBeforeRequire, '重复导入独立模块不能改写默认注册表');

const FIXTURE = Fixtures[0];
assert.equal(FIXTURE.id, 'normal:M:5x5/[M][@c]5x5-10-12885@r10');
assert.deepEqual(FIXTURE.input, {
  N: 5,
  rows: ['.1?..', '2.443', 'F3...', '35...', '2F...'],
  multi: true,
  target: { cell: 6, value: 1 },
  evidence: [
    { kind: 'clue', cell: 7, value: 4 },
    { kind: 'clue', cell: 9, value: 3 },
  ],
});

const original = structuredClone(FIXTURE.input);
const promotionMine = {
  id: 'promotion-mine',
  input: {
    N: 7,
    rows: [
      '?F..???',
      '?.7?2??',
      '??..???',
      '???????',
      '???????',
      '???????',
      '???????',
    ],
    multi: true,
    target: { cell: 2, value: 1 },
    evidence: [
      { kind: 'clue', cell: 9, value: 7 },
      { kind: 'clue', cell: 11, value: 2 },
    ],
  },
};
const promotionSafe = {
  id: 'promotion-safe',
  input: {
    N: 7,
    rows: [
      '?F..???',
      '?.4?2??',
      '??..???',
      '???????',
      '???????',
      '???????',
      '???????',
    ],
    multi: true,
    target: { cell: 2, value: 0 },
    evidence: [
      { kind: 'clue', cell: 9, value: 4 },
      { kind: 'clue', cell: 11, value: 2 },
    ],
  },
};
const promotionK2 = {
  id: 'promotion-k2',
  input: {
    N: 7,
    rows: [
      '???????',
      '?2..???',
      '?.5..??',
      '??.2???',
      '??.????',
      '???????',
      '???????',
    ],
    multi: true,
    target: { cell: 18, value: 0 },
    evidence: [
      { kind: 'clue', cell: 8, value: 2 },
      { kind: 'clue', cell: 16, value: 5 },
      { kind: 'clue', cell: 24, value: 2 },
    ],
  },
};

for (const input of [
  original, promotionMine.input, promotionSafe.input, promotionK2.input,
]) {
  assert.equal(Object.hasOwn(input, 'total'), false);
  assert.equal(input.multi, true);
  assert.equal(input.rows.length, input.N);
  assert(input.rows.every(row => row.length === input.N), '盘面必须是 N×N');
}

const weight = (N, cell) => {
  const row = Math.floor(cell / N), col = cell % N;
  const value = (row + col) % 2 === 1 ? 2 : 1;
  assert.equal(value, Engine.mineWeight(row, col, true));
  return value;
};

function stateOf(input) {
  const text = input.rows.join('');
  return [...text].map(ch => ch === '.' ? -1 : ch === 'F' ? 1 : 0);
}

function neighbours(N, cell) {
  const row = Math.floor(cell / N), col = cell % N, out = [];
  for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
    if (!dr && !dc) continue;
    const r = row + dr, c = col + dc;
    if (r >= 0 && r < N && c >= 0 && c < N) out.push(r * N + c);
  }
  return out.sort((a, b) => a - b);
}

function authorizedClues(input) {
  const clues = input.evidence.filter(item => item.kind === 'clue');
  assert.equal(new Set(clues.map(clue => clue.cell)).size, clues.length);
  for (const clue of clues) {
    assert(Number.isInteger(clue.value) && clue.value >= 0);
    const row = Math.floor(clue.cell / input.N), col = clue.cell % input.N;
    assert.equal(Number(input.rows[row][col]), clue.value);
  }
  return clues;
}

// Exhaust every unknown cell while enforcing only the two authorized clue
// readings under [M]. Known digits other than those two clues are fixed safe
// cells; their displayed readings are deliberately not enforced.
function enumerateModels(input) {
  const initial = stateOf(input), unknown = initial.flatMap((value, cell) =>
    value === -1 ? [cell] : []);
  const clues = authorizedClues(input);
  const values = new Map(unknown.map(cell => [cell, new Set()]));
  let count = 0;
  for (let mask = 0; mask < 2 ** unknown.length; mask++) {
    const state = initial.slice();
    unknown.forEach((cell, bit) => {
      state[cell] = (mask >> bit) & 1;
    });
    let valid = true;
    for (const clue of clues) {
      let score = 0;
      for (const cell of neighbours(input.N, clue.cell))
        if (state[cell] === 1) score += weight(input.N, cell);
      if (score !== clue.value) {
        valid = false;
        break;
      }
    }
    if (!valid) continue;
    count++;
    for (const cell of unknown) values.get(cell).add(state[cell]);
  }
  assert(count > 0, '枚举没有得到合法模型');
  return {
    count,
    targetValues: [...values.get(input.target.cell)].sort(),
    forced: unknown.flatMap(cell => {
      const seen = [...values.get(cell)].sort();
      return seen.length === 1 ? [{ cell, val: seen[0] }] : [];
    }),
  };
}

// General research relation:
// A squeezing clue has a heavy common group H (weight 2) and a light
// exclusive group L (weight 1). After clearing adjacent flags, if the clue
// needs a heavy mine even when every L cell is a mine, while k+1 heavy mines
// alone would already exceed its reading, H has exactly k mines.
// A filling clue shares H and has only light exclusive cells E. Once H has k
// mines, E must contribute its full capacity (all mines) or zero (all safe)
// when the filling clue's remaining reading reaches either endpoint.
function analyzePin(input, squeezeCell, fillCell) {
  const state = stateOf(input), clues = new Map(
    authorizedClues(input).map(clue => [clue.cell, clue]),
  );
  assert(clues.has(squeezeCell) && clues.has(fillCell) &&
    squeezeCell !== fillCell);

  function clueState(cell) {
    const clue = clues.get(cell), mineNeighbours = [], unknown = [];
    let knownScore = 0;
    for (const other of neighbours(input.N, cell)) {
      if (state[other] === 1) {
        mineNeighbours.push(other);
        knownScore += weight(input.N, other);
      } else if (state[other] === -1) {
        unknown.push(other);
      }
    }
    return { cell, value: clue.value, knownScore, residual: clue.value - knownScore,
      mineNeighbours, unknown };
  }

  const squeeze = clueState(squeezeCell), fill = clueState(fillCell);
  const squeezeSet = new Set(squeeze.unknown), fillSet = new Set(fill.unknown);
  const common = squeeze.unknown.filter(cell => fillSet.has(cell));
  const squeezeOnly = squeeze.unknown.filter(cell => !fillSet.has(cell));
  const fillOnly = fill.unknown.filter(cell => !squeezeSet.has(cell));
  assert(common.every(cell => weight(input.N, cell) === 2));
  assert(squeezeOnly.every(cell => weight(input.N, cell) === 1));
  assert(fillOnly.every(cell => weight(input.N, cell) === 1));

  const lower = Math.max(0, Math.ceil((squeeze.residual - squeezeOnly.length) / 2));
  const upper = Math.min(common.length, Math.floor(squeeze.residual / 2));
  if (lower !== upper) return {
    applicable: false, common, squeezeOnly, fillOnly, lower, upper,
  };

  const commonMines = lower;
  const fillRequired = fill.residual - 2 * commonMines;
  assert(fillRequired >= 0 && fillRequired <= fillOnly.length);
  const forced = fillRequired === fillOnly.length
    ? fillOnly.map(cell => ({ cell, val: 1 }))
    : fillRequired === 0
      ? fillOnly.map(cell => ({ cell, val: 0 }))
      : [];
  return {
    applicable: true,
    squeeze: { cell: squeezeCell, value: squeeze.value, knownScore: squeeze.knownScore,
      residual: squeeze.residual, flags: squeeze.mineNeighbours },
    fill: { cell: fillCell, value: fill.value, knownScore: fill.knownScore,
      residual: fill.residual, flags: fill.mineNeighbours },
    common, squeezeOnly, fillOnly, lower, upper, commonMines,
    fillRequired, forced,
  };
}

function reason(input, analysis) {
  const sq = analysis.squeeze, fl = analysis.fill;
  const k = analysis.commonMines;
  assert(k > 0 && k + 1 > Math.floor(sq.residual / 2));
  assert((k - 1) * 2 + analysis.squeezeOnly.length < sq.residual);
  assert(fl.residual - 2 * k === analysis.fillRequired);
}

// Background check over variable group sizes and residual readings. Only
// counts in each homogeneous group matter, so enumerating counts verifies the
// proposition without tying it to any board shape.
function checkAbstractConfigurations() {
  let feasible = 0;
  const byK = new Map();
  for (let heavy = 0; heavy <= 4; heavy++) {
    for (let squeezeLight = 0; squeezeLight <= 5; squeezeLight++) {
      for (let fillLight = 0; fillLight <= 5; fillLight++) {
        for (let squeezeReading = 0; squeezeReading <= 12; squeezeReading++) {
          const lower = Math.max(0,
            Math.ceil((squeezeReading - squeezeLight) / 2));
          const upper = Math.min(heavy, Math.floor(squeezeReading / 2));
          if (lower !== upper) continue;
          const commonMines = lower;
          const squeezeCounts = [];
          for (let mines = 0; mines <= heavy; mines++)
            if (2 * mines <= squeezeReading &&
                2 * mines + squeezeLight >= squeezeReading)
              squeezeCounts.push(mines);
          if (!squeezeCounts.length) continue;
          assert(squeezeCounts.every(mines => mines === commonMines));

          for (let fillReading = 0; fillReading <= 12; fillReading++) {
            const jointCounts = [];
            for (let mines = 0; mines <= heavy; mines++)
              for (let squeezeMines = 0; squeezeMines <= squeezeLight; squeezeMines++)
                for (let fillMines = 0; fillMines <= fillLight; fillMines++)
                  if (2 * mines + squeezeMines === squeezeReading &&
                      2 * mines + fillMines === fillReading)
                    jointCounts.push([mines, fillMines]);
            if (!jointCounts.length) continue;
            assert(jointCounts.every(([mines]) => mines === commonMines));
            assert(jointCounts.every(([, lightMines]) =>
              lightMines === fillReading - 2 * commonMines));
            feasible++;
            byK.set(commonMines, (byK.get(commonMines) || 0) + 1);
          }
        }
      }
    }
  }
  return { feasible, byK };
}

// Exhaust the single-clue uniform-weight atom without a board shape.
// G is the chosen same-weight unknown group; R is the rest of the clue's
// unknown neighbours. Published count bounds give R a mine interval [L, U].
// Every assignment inside that interval must land in the atom's output.
function checkUniformGroupBounds() {
  const rangeFor = (weight, size, restOne, restTwo, lower, upper, residual) => {
    const leastRest = lower <= restOne
      ? lower
      : restOne + 2 * (lower - restOne);
    const greatestRest = upper <= restTwo
      ? 2 * upper
      : 2 * restTwo + (upper - restTwo);
    return {
      min: Math.max(0, Math.ceil((residual - greatestRest) / weight)),
      max: Math.min(size, Math.floor((residual - leastRest) / weight)),
    };
  };

  let feasible = 0, intervalCases = 0;
  for (const weight of [1, 2]) {
    for (let size = 1; size <= 5; size++) {
      for (let restOne = 0; restOne <= 3; restOne++) {
        for (let restTwo = 0; restTwo <= 3; restTwo++) {
          const restSize = restOne + restTwo;
          for (let lower = 0; lower <= restSize; lower++) {
            for (let upper = lower; upper <= restSize; upper++) {
              for (let residual = 0; residual <= 12; residual++) {
                let seen = false;
                const output = rangeFor(
                  weight, size, restOne, restTwo, lower, upper, residual,
                );
                for (let mine = 0; mine <= size; mine++) {
                  for (let restTwoMines = 0;
                    restTwoMines <= restTwo; restTwoMines++) {
                    for (let restOneMines = 0;
                      restOneMines <= restOne; restOneMines++) {
                      const restMines = restTwoMines + restOneMines;
                      if (restMines < lower || restMines > upper) continue;
                      if (weight * mine + 2 * restTwoMines +
                          restOneMines !== residual) continue;
                      seen = true;
                      assert(mine >= output.min && mine <= output.max,
                        '单线索夹界没有包含一个合法赋值');
                    }
                  }
                }
                if (!seen) continue;
                assert(output.min <= output.max);
                feasible++;
                if (output.min < output.max) intervalCases++;
              }
            }
          }
        }
      }
    }
  }

  assert.deepEqual(rangeFor(2, 2, 2, 0, 0, 2, 3), { min: 1, max: 1 });
  assert.deepEqual(rangeFor(1, 2, 0, 2, 1, 1, 4), { min: 2, max: 2 });
  assert.deepEqual(rangeFor(2, 4, 1, 0, 0, 1, 5), { min: 2, max: 2 });
  assert.deepEqual(rangeFor(1, 2, 0, 2, 1, 1, 2), { min: 0, max: 0 });
  return { feasible, intervalCases };
}

function operatorAudit(input, squeezeCell, fillCell) {
  const facts = Array.from(Core.parseRows(input.N, input.rows));
  const clues = authorizedClues(input);
  const ctx = {
    ...input, multi: true, n: input.N * input.N, facts, clues,
    adj: Core.buildAdj(input.N),
  };
  const snapshot = { st: facts, facts: [], version: 2, scope: 'root' };
  const fill = Side.analyzeFill(ctx, snapshot, squeezeCell, fillCell);
  const parity = Side.analyzeParity(ctx, snapshot, squeezeCell, fillCell);
  return {
    sideFillAvailable: fill !== null,
    parityCells: parity ? parity.exclusiveOrdinary : [],
    parityValue: parity ? parity.parity : null,
  };
}

function contextOf(input) {
  const facts = Array.from(Core.parseRows(input.N, input.rows));
  const evidence = structuredClone(input.evidence);
  return {
    ...input,
    rows: input.rows.slice(),
    target: input.target && { ...input.target },
    evidence,
    n: input.N * input.N,
    facts,
    clues: evidence.filter(item => item.kind === 'clue'),
    adj: Core.buildAdj(input.N),
  };
}

function countProp(cells, side, value) {
  return {
    theory: 'count',
    body: { cells: cells.slice().sort((a, b) => a - b), side, value },
  };
}

function countIndex(snapshot, cells) {
  const key = cells.slice().sort((a, b) => a - b).join(',');
  return snapshot.facts.filter(fact =>
    fact.kind === 'prop' && fact.content?.theory === 'count' &&
    fact.content.body.cells.join(',') === key);
}

function generatedStep(ctx, state, input, predicate) {
  const snapshot = State.snapshot(state);
  for (const proposal of GroupBounds.generate(ctx, snapshot, input.target)) {
    const step = proposal.steps[0];
    if (predicate(step)) return step;
  }
  throw new Error('真实 generate 没有产出预期步骤');
}

function resolvedPremisesFor(snapshot, step) {
  return step.premises.map(ref => {
    const fact = snapshot.facts.find(item =>
      (item.kind || 'prop') === (ref.kind || 'prop') &&
      item.scope === ref.scope && item.id === ref.id);
    assert(fact);
    return {
      ref,
      prop: fact.content,
      fact: fact.content?.theory === 'count' ? fact.content.body : fact.content,
    };
  });
}

function runGroupBoundChains() {
  assert.equal(typeof Composition.registry.operators[GroupBounds.OPERATOR]?.generate,
    'function', '默认生产注册表应当已经登记该算子');
  const registry = Composition.createRegistry(GroupBounds.extension);
  const inspect = Operators.createInspector(registry);

  function fresh(input) {
    const ctx = contextOf(input);
    return {
      ctx,
      state: State.createState(ctx, ctx.facts, {
        scope: 'root', version: 2,
      }),
    };
  }

  function commit(run, step) {
    const effect = inspect(run.ctx, run.state, structuredClone(step));
    assert(effect, '公共组合回放拒绝了步骤：' + JSON.stringify(step));
    const next = State.commitChecked(run.state, effect);
    assert(next);
    run.state = next;
  }

  function countFillStep(state, cells, val) {
    const fact = countIndex(State.snapshot(state), cells)[0];
    assert(fact);
    const id = State.nextId(state, 'prop');
    return {
      kind: 'operator',
      op: 'count.fill',
      premises: [{ kind: 'prop', scope: 'root', id: fact.id }],
      args: {},
      claims: cells.slice().sort((a, b) => a - b).map((cell, index) => ({
        id: id + index,
        prop: { theory: 'bool', body: { cell, val } },
      })),
      children: [],
    };
  }

  const originalRun = fresh(original);
  const originalInitial = State.snapshot(originalRun.state);
  const originalCommon = generatedStep(
    originalRun.ctx, originalRun.state, original,
    step => step.args.clue === 9 &&
      step.args.group.join(',') === '3,13' &&
      step.claims.length === 1 &&
      step.claims[0].prop.body.side === 'exact' &&
      step.claims[0].prop.body.value === 1,
  );
  assert(GroupBounds.check(originalRun.ctx, originalInitial, {
    step: originalCommon,
    claims: originalCommon.claims,
    premises: resolvedPremisesFor(originalInitial, originalCommon),
  }));
  commit(originalRun, originalCommon);
  const originalExclusive = generatedStep(
    originalRun.ctx, originalRun.state, original,
    step => step.args.clue === 7 &&
      step.args.group.join(',') === '6,12' &&
      step.claims.length === 1 &&
      step.claims[0].prop.body.side === 'exact' &&
      step.claims[0].prop.body.value === 2,
  );
  assert.equal(originalExclusive.premises.length, 1,
    '填满独有格必须引用共同格恰一雷的计数事实');
  commit(originalRun, originalExclusive);
  commit(originalRun, countFillStep(originalRun.state, [6, 12], 1));
  const originalAfter = State.snapshot(originalRun.state);
  assert.equal(originalAfter.st[6], 1);
  assert.equal(originalAfter.st[12], 1);

  const k2Run = fresh(promotionK2.input);
  const k2Initial = State.snapshot(k2Run.state);
  const generatedSides = new Set(), k2Steps = [];
  for (const proposal of GroupBounds.generate(
    k2Run.ctx, k2Initial, promotionK2.input.target,
  )) {
    const step = proposal.steps[0];
    k2Steps.push(step);
    for (const claim of step.claims)
      generatedSides.add(claim.prop.body.side);
  }
  assert.deepEqual([...generatedSides].sort(), ['exact', 'max', 'min']);
  assert.equal(k2Steps.some(step => step.args.clue === 14), false,
    '生成器不能读取当前证据之外的线索');
  for (const step of k2Steps)
    assert(inspect(k2Run.ctx, k2Run.state, structuredClone(step)),
      '真实生成器的每个初始建议都必须通过公共回放');
  const intervalStep = k2Steps.find(step =>
    step.args.clue === 16 && step.args.group.join(',') === '9,15,17' &&
    step.claims.length === 2 &&
    step.claims.some(claim =>
      claim.prop.body.side === 'min' && claim.prop.body.value === 1) &&
    step.claims.some(claim =>
      claim.prop.body.side === 'max' && claim.prop.body.value === 2));
  assert(intervalStep, '生成器必须能同时给出非退化的雷数上下界');
  const k2Info = GroupBounds.analyze(k2Run.ctx, k2Initial, {
    clue: 16, group: [9, 15, 17, 23],
  });
  assert.equal(k2Info.minGroup, 2);
  assert.equal(k2Info.maxGroup, 2);
  assert.equal(GroupBounds.analyze(k2Run.ctx, k2Initial, {
    clue: 16, group: [9, 10],
  }), null, '同一组不能混用计两次和计一次的格');
  assert.equal(GroupBounds.analyze(k2Run.ctx, k2Initial, {
    clue: 14, group: [9],
  }), null, '当前证据之外的线索读数不能被读取');

  const heavyTwo = generatedStep(
    k2Run.ctx, k2Run.state, promotionK2.input,
    step => step.args.clue === 16 &&
      step.args.group.join(',') === '9,15,17,23' &&
      step.claims.length === 1 &&
      step.claims[0].prop.body.side === 'exact' &&
      step.claims[0].prop.body.value === 2,
  );
  assert.equal(heavyTwo.premises.length, 0);
  assert(GroupBounds.check(k2Run.ctx, k2Initial, {
    step: heavyTwo,
    claims: heavyTwo.claims,
    premises: [],
  }));
  const outsideEvidence = structuredClone(heavyTwo);
  outsideEvidence.args = { clue: 14, group: [9] };
  outsideEvidence.claims = [{ id: 1, prop: countProp([9], 'exact', 0) }];
  assert.equal(GroupBounds.check(k2Run.ctx, k2Initial, {
    step: outsideEvidence,
    claims: outsideEvidence.claims,
    premises: [],
  }), false, '校验器不能读取当前证据之外的线索');
  for (const wrongValue of [1, 3]) {
    const wrongHeavy = structuredClone(heavyTwo);
    wrongHeavy.claims[0].prop.body.value = wrongValue;
    assert.equal(GroupBounds.check(k2Run.ctx, k2Initial, {
      step: wrongHeavy,
      claims: wrongHeavy.claims,
      premises: [],
    }), false, '共同组恰两雷必须拒绝其他雷数');
  }
  const changedClue = contextOf(promotionK2.input);
  changedClue.clues.find(clue => clue.cell === 16).value = 6;
  changedClue.evidence.find(clue => clue.cell === 16).value = 6;
  changedClue.rows[2] = '?.6..??';
  assert.equal(GroupBounds.check(changedClue, k2Initial, {
    step: heavyTwo,
    claims: heavyTwo.claims,
    premises: [],
  }), false, '把线索 16 从 5 改成 6 后，恰两雷必须被拒绝');
  commit(k2Run, heavyTwo);

  const nearPair = generatedStep(
    k2Run.ctx, k2Run.state, promotionK2.input,
    step => step.args.clue === 8 &&
      step.args.group.join(',') === '9,15' &&
      step.claims.length === 1 &&
      step.claims[0].prop.body.side === 'exact' &&
      step.claims[0].prop.body.value === 1,
  );
  assert(GroupBounds.check(k2Run.ctx, State.snapshot(k2Run.state), {
    step: nearPair,
    claims: nearPair.claims,
    premises: resolvedPremisesFor(State.snapshot(k2Run.state), nearPair),
  }));
  commit(k2Run, nearPair);

  const afterPair = State.snapshot(k2Run.state);
  const wholeFact = countIndex(afterPair, [9, 15, 17, 23])[0];
  const pairFact = countIndex(afterPair, [9, 15])[0];
  const remainderStep = {
    kind: 'operator',
    op: 'count.remainder',
    premises: [
      { kind: 'prop', scope: 'root', id: wholeFact.id },
      { kind: 'prop', scope: 'root', id: pairFact.id },
    ],
    args: {},
    claims: [{
      id: State.nextId(k2Run.state, 'prop'),
      prop: countProp([17, 23], 'exact', 1),
    }],
    children: [],
  };
  commit(k2Run, remainderStep);

  const beforeLast = State.snapshot(k2Run.state);
  const lightZero = generatedStep(
    k2Run.ctx, k2Run.state, promotionK2.input,
    step => step.args.clue === 24 &&
      step.args.group.join(',') === '18,30' &&
      step.claims.length === 1 &&
      step.claims[0].prop.body.side === 'exact' &&
      step.claims[0].prop.body.value === 0,
  );
  assert.equal(lightZero.premises.length, 1,
    '独有组恰零雷必须引用余下重格恰一雷');
  assert.deepEqual(
    State.snapshot(k2Run.state).facts.find(fact =>
      fact.id === lightZero.premises[0].id)?.content,
    countProp([17, 23], 'exact', 1),
    '夹定结论必须来自当前作用域内已发布的普通计数事实',
  );
  assert(GroupBounds.check(k2Run.ctx, beforeLast, {
    step: lightZero,
    claims: lightZero.claims,
    premises: resolvedPremisesFor(beforeLast, lightZero),
  }));
  const removedPremise = structuredClone(lightZero);
  removedPremise.premises = [];
  assert.equal(GroupBounds.check(k2Run.ctx, beforeLast, {
    step: removedPremise,
    claims: removedPremise.claims,
    premises: [],
  }), false, '撤掉余格恰一雷的计数前提后，恰好零雷必须被拒绝');
  assert.equal(GroupBounds.analyze(k2Run.ctx, beforeLast, {
    clue: 24, group: [18, 30],
  }, [{
    fact: { cells: [9, 15], side: 'exact', value: 1 },
  }]), null, '不属于其余未知格的前提不能被消费');
  commit(k2Run, lightZero);
  commit(k2Run, countFillStep(k2Run.state, [18, 30], 0));

  const k2After = State.snapshot(k2Run.state);
  assert.equal(k2After.st[18], 0);
  assert.equal(k2After.st[30], 0);
  assert.deepEqual([9, 15, 17, 23].map(cell => k2After.st[cell]),
    [-1, -1, -1, -1], '夹定共同组后，四颗重格没有被逐格定值');
  return {
    originalSteps: ['weighted.group-bounds(9→[3,13]=1)',
      'weighted.group-bounds(7→[6,12]=2)', 'count.fill([6,12])'],
    k2Steps: ['weighted.group-bounds(16→[9,15,17,23]=2)',
      'weighted.group-bounds(8→[9,15]=1)',
      'count.remainder([9,15,17,23]-[9,15]=[17,23]=1)',
      'weighted.group-bounds(24→[18,30]=0)', 'count.fill([18,30])'],
  };
}

function searchProbe(input) {
  const fallback = Prover.proveHint(structuredClone(input));
  const atomic = Prover.proveHint(structuredClone(input), { atomicOnly: true });
  const labels = result => result.ok
    ? result.proof.root.steps.map(step =>
      step.op || step.rule?.type || step.kind)
    : [];
  assert.equal(fallback.ok, true);
  assert.equal(fallback.proof.verified, true);
  return {
    defaultLabels: labels(fallback),
    atomicFound: atomic.ok,
    atomicError: atomic.ok ? null : atomic.error,
  };
}

const abstractCheck = checkAbstractConfigurations();
assert(abstractCheck.byK.has(2), '背景核对必须包含共同组恰两雷');
const uniformCheck = checkUniformGroupBounds();

const originalModels = enumerateModels(original);
const originalPin = analyzePin(original, 9, 7);
assert.equal(originalPin.applicable, true);
assert.deepEqual(originalPin.common, [3, 13]);
assert.deepEqual(originalPin.squeezeOnly, [4, 14]);
assert.deepEqual(originalPin.fillOnly, [6, 12]);
assert.equal(originalPin.commonMines, 1);
assert.deepEqual(originalPin.forced, [
  { cell: 6, val: 1 },
  { cell: 12, val: 1 },
]);
assert.deepEqual(originalModels, {
  count: 512,
  targetValues: [1],
  forced: [{ cell: 6, val: 1 }, { cell: 12, val: 1 }],
});
reason(original, originalPin);

const mineModels = enumerateModels(promotionMine.input);
const minePin = analyzePin(promotionMine.input, 11, 9);
assert.equal(minePin.applicable, true);
assert.deepEqual(minePin.squeeze.knownScore, 0);
assert.deepEqual(minePin.fill.flags, [1]);
assert.equal(minePin.fill.knownScore, 2);
assert.equal(minePin.fill.residual, 5);
assert.deepEqual(minePin.fillOnly, [2, 8, 16]);
assert.equal(minePin.commonMines, 1);
assert.deepEqual(minePin.forced, [
  { cell: 2, val: 1 },
  { cell: 8, val: 1 },
  { cell: 16, val: 1 },
]);
assert.deepEqual(mineModels, {
  count: 2,
  targetValues: [1],
  forced: [{ cell: 2, val: 1 }, { cell: 8, val: 1 }, { cell: 16, val: 1 }],
});
reason(promotionMine.input, minePin);

const safeModels = enumerateModels(promotionSafe.input);
const safePin = analyzePin(promotionSafe.input, 11, 9);
assert.equal(safePin.applicable, true);
assert.equal(safePin.fill.knownScore, 2);
assert.equal(safePin.fill.residual, 2);
assert.equal(safePin.fillRequired, 0);
assert.deepEqual(safePin.forced, [
  { cell: 2, val: 0 },
  { cell: 8, val: 0 },
  { cell: 16, val: 0 },
]);
assert.deepEqual(safeModels, {
  count: 2,
  targetValues: [0],
  forced: [{ cell: 2, val: 0 }, { cell: 8, val: 0 }, { cell: 16, val: 0 }],
});
reason(promotionSafe.input, safePin);

const k2Models = enumerateModels(promotionK2.input);
assert.deepEqual(k2Models, {
  count: 4,
  targetValues: [0],
  forced: [
    { cell: 10, val: 1 },
    { cell: 18, val: 0 },
    { cell: 30, val: 0 },
  ],
});
for (const cell of [9, 15, 17, 23])
  assert.equal(k2Models.forced.some(item => item.cell === cell), false,
    '四颗共同计两次的未知格都必须保持逐格未定');

const groupChains = runGroupBoundChains();

const originalOperators = operatorAudit(original, 9, 7);
assert.equal(originalOperators.sideFillAvailable, false);
assert.deepEqual(originalOperators.parityCells, [4, 6, 12, 14]);
assert.equal(originalOperators.parityValue, 1);

const originalSearch = searchProbe(original);
assert.deepEqual(originalSearch.defaultLabels,
  ['weighted.group-bounds', 'weighted.group-bounds', 'count-fill']);
assert.equal(originalSearch.atomicFound, true);
const mineSearch = searchProbe(promotionMine.input);
assert.deepEqual(mineSearch.defaultLabels,
  ['weighted.group-bounds', 'weighted.group-bounds', 'count-fill']);
assert.equal(mineSearch.atomicFound, true);
const safeSearch = searchProbe(promotionSafe.input);
assert.deepEqual(safeSearch.defaultLabels,
  ['weighted.group-bounds', 'weighted.group-bounds', 'count-fill']);
assert.equal(safeSearch.atomicFound, true);
const k2Search = searchProbe(promotionK2.input);
assert.deepEqual(k2Search.defaultLabels, [
  'weighted.group-bounds', 'weighted.group-bounds',
  'weighted.group-bounds', 'count-fill',
]);
assert.equal(k2Search.atomicFound, false);

console.log(
  `PASS original · models=${originalModels.count} · common {3,13} 恰 1 雷` +
  ` · exclusive {6,12} 全雷 · default=${originalSearch.defaultLabels.join(',')}` +
  ` · atomicOnly=${originalSearch.atomicFound}`,
);
console.log(
  `PASS promotion-mine · models=${mineModels.count} · clear flag 1` +
  ` · common {3,17} 恰 1 雷 · exclusive {2,8,16} 全雷` +
  ` · default=${mineSearch.defaultLabels.join(',')} · atomicOnly=${mineSearch.atomicFound}`,
);
console.log(
  `PASS promotion-safe · models=${safeModels.count} · clear flag 1` +
  ` · common {3,17} 恰 1 雷 · exclusive {2,8,16} 全空` +
  ` · default=${safeSearch.defaultLabels.join(',')} · atomicOnly=${safeSearch.atomicFound}`,
);
console.log(
  `PASS promotion-k2 · models=${k2Models.count} · common {9,15,17,23} 恰 2 雷` +
  ' · none individually fixed · exclusive {18,30} 全空' +
  ` · default=${k2Search.defaultLabels.join(',')} · atomicOnly=${k2Search.atomicFound}`,
);
console.log(
  `PASS independent generator/replay · original ${groupChains.originalSteps.length} steps` +
  ` · k2 ${groupChains.k2Steps.length} steps`,
);
console.log(
  'PASS rejection · wrong claim, changed clue reading and removed count premise all rejected',
);
console.log(
  `PASS variable-size background check · ${abstractCheck.feasible} feasible` +
  ` combinations · includes k=2 (${abstractCheck.byK.get(2)})`,
);
console.log(
  `PASS uniform-group bounds · ${uniformCheck.feasible} feasible configurations` +
  ` · ${uniformCheck.intervalCases} non-singleton intervals`,
);
