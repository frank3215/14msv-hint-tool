/* Presentation of exact counts, weighted counts, linear bounds and mine groups. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./count_bounds_core.js'), require('./weighted_counts.js'), require('./linear_bounds.js'),
      require('./mine_rules.js'), require('./proof_core.js'), require('./proof_view.js'), require('./proof_certificate.js'), require('./proof_composition.js'),require('./outside_rules.js'),require('./proof_domino_implication.js'),require('./proof_rules.js'),require('./proof_color_difference_view.js'),require('./proof_cross_count_view.js'),require('./proof_eye_extreme_view.js'),require('./proof_wall2_simple_view.js'),require('./proof_snake_local_view.js'),require('./proof_domino_partner_cover_view.js'),require('./proof_eye_prefix_view.js'),require('./proof_liar_count_view.js'),require('./proof_conn_reach_group_view.js'),require('./proof_cancellation_zero_fill_view.js'),require('./proof_outside_neighbor_cover_view.js'),require('./proof_weighted_side_comparison_view.js'),require('./proof_balance_count_view.js'),require('./proof_conn_capacity_partition_view.js'),require('./proof_balance_line_fill_view.js'),require('./proof_x_overlap_tight_view.js'),require('./proof_balance_parity_view.js'),require('./proof_domino_partner_exclusion_view.js'),require('./proof_domino_known_mine_contact_view.js'),require('./proof_domino_partner_existence_view.js'),require('./proof_n_zero_pairs_view.js'),require('./proof_balance_equal_line_floor_view.js'),require('./proof_balance_difference_fill_view.js'),require('./proof_p_arc_saturation_view.js'),require('./proof_domino_partner_exclusion_chain_view.js'),require('./proof_connected_small_region_view.js'),require('./proof_eye_visible_relation_view.js'),require('./proof_mine_neighbor_cover_chain_view.js'),require('./proof_no_mine_neighbor_view.js'),require('./proof_connected_region_bounds_view.js'),require('./proof_snake_separator_chain_view.js'),require('./proof_p_segment_groups_view.js'),require('./proof_liar_source_chain_view.js'),require('./proof_balance_source_chain_view.js'),require('./proof_weighted_group_bounds_view.js'),require('./proof_unique_intersection_chain_view.js'));
  } else {
    root.HintProofAlgebraView = factory(root.HintCountBoundsCore, root.HintWeightedCounts, root.HintLinearBounds, root.HintMineRules,
      root.HintProofCore, root.HintProofView, root.HintProofCertificate, root.HintProofComposition,root.HintOutside,root.HintProofDominoImplication,root.HintProofRules,root.HintProofColorDifferenceView,root.HintProofCrossCountView,root.HintProofEyeExtremeView,root.HintProofWall2SimpleView,root.HintProofSnakeLocalView,root.HintProofDominoPartnerCoverView,root.HintProofEyePrefixView,root.HintProofLiarCountView,root.HintProofConnReachGroupView,root.HintProofCancellationZeroFillView,root.HintProofOutsideNeighborCoverView,root.HintProofWeightedSideComparisonView,root.HintProofBalanceCountView,root.HintConnCapacityPartitionView,root.HintProofBalanceLineFillView,root.HintProofXOverlapTightView,root.HintProofBalanceParityView,root.HintProofDominoPartnerExclusionView,root.HintProofDominoKnownMineContactView,root.HintProofDominoPartnerExistenceView,root.HintProofNZeroPairsView,root.HintProofBalanceEqualLineFloorView,root.HintProofBalanceDifferenceFillView,root.HintProofPArcSaturationView,root.HintProofDominoPartnerExclusionChainView,root.HintProofConnectedSmallRegionView,root.HintProofEyeVisibleRelationView,root.HintProofMineNeighborCoverChainView,root.HintProofNoMineNeighborView,root.HintProofConnectedRegionBoundsView,root.HintProofSnakeSeparatorChainView,root.HintProofPSegmentGroupsView,root.HintProofLiarSourceChainView,root.HintProofBalanceSourceChainView,root.HintProofWeightedGroupBoundsView,root.HintProofUniqueIntersectionChainView);
  }
})(typeof self !== 'undefined' ? self : this, function (Count, Weighted, Linear, MineRules, Core, View, Certificate, Composition,Outside,DominoImplication,Rules,ColorDifferenceView,CrossCountView,EyeExtremeView,Wall2SimpleView,SnakeLocalView,DominoPartnerCoverView,EyePrefixView,LiarCountView,ConnReachGroupView,CancellationZeroFillView,OutsideNeighborCoverView,WeightedSideComparisonView,BalanceCountView,ConnCapacityPartitionView,BalanceLineFillView,XOverlapTightView,BalanceParityView,DominoPartnerExclusionView,DominoKnownMineContactView,DominoPartnerExistenceView,NZeroPairsView,BalanceEqualLineFloorView,BalanceDifferenceFillView,PArcSaturationView,DominoPartnerExclusionChainView,ConnectedSmallRegionView,EyeVisibleRelationView,MineNeighborCoverChainView,NoMineNeighborView,ConnectedRegionBoundsView,SnakeSeparatorChainView,PSegmentGroupsView,LiarSourceChainView,BalanceSourceChainView,WeightedGroupBoundsView,UniqueIntersectionChainView) {
  'use strict';
  function knownTotalText(proof,before,remaining){
    const known=Array.from(before).filter(value=>value===1).length;
    if(!Number.isInteger(proof.total)||proof.total-known!==remaining)
      throw new Error('总雷数图卡的已知雷与剩余雷数不一致');
    const flags=Array.from(proof.facts).filter(value=>value===1).length;
    const knownText=known===flags?`已有 ${known} 面旗`:`目前已知 ${known} 颗雷`;
    return `全盘共 ${proof.total} 颗雷，${knownText}，未知格里还剩 ${remaining} 颗雷。`;
  }
  const { MINE, SAFE, cellsName, valText, adjacentClues, sameCells } = Core;
  const {
    caseBadge, caseCard, caseRegion, escHtml, labeler, renderFigure, conclusionCard, assignmentTitle, lettersList, countWords, sumOf, scaledSum, linearNotation,
    WEIGHTED_GROUP_COLORS, regionToken, FORMULA_COLORS, unitTerms, formulaRegions, formulaDetails,
  } = View;

  function quadCells(ref,N){
    return ref.cells||[ref.top,ref.top+1,ref.top+N,ref.top+N+1];
  }

  function countSourceRef(entry){
    return entry.step.rule?.type==='source'?entry.step.rule.from[0]:
      entry.step.op==='count.source'?entry.step.premises[0]:null;
  }

  function entryCount(entry){
    return entry.step.bound||entry.step.claims?.find(c=>c.prop.theory==='count')?.prop.body;
  }

  // Presentation only: a single upper/lower group must cover exactly the
  // complement of the result. An upper bound may first be projected.
  function simpleRemainderInfo(step,parents){
    const result=step.bound;
    if(step.rule?.type!=='remainder'||parents.length!==2||!result?.cells.length||
      step.presentation||step.rule.replacements?.length||step.args?.formula===true||step.rule.formula===true)return null;
    const [whole,original]=parents,rest=whole.cells.filter(c=>!result.cells.includes(c));
    if([whole,original,result].some(p=>!Number.isInteger(p.value)||p.value<0||p.value>p.cells.length||
      new Set(p.cells).size!==p.cells.length)||result.cells.some(c=>!whole.cells.includes(c)))return null;
    const full=['min','exact'].includes(whole.side)&&['max','exact'].includes(original.side)&&
      ['min','exact'].includes(result.side)&&result.value===result.cells.length&&
      whole.value===original.value+result.cells.length&&
      rest.every(c=>original.cells.includes(c))&&original.cells.every(c=>!result.cells.includes(c));
    const empty=['max','exact'].includes(whole.side)&&['min','exact'].includes(original.side)&&
      ['max','exact'].includes(result.side)&&result.value===0&&whole.value===original.value&&
      sameCells(rest,original.cells);
    if(!full&&!empty)return null;
    const projected=!sameCells(rest,original.cells);
    return {whole,original,result,projected,part:projected?{cells:rest,side:'max',value:original.value}:original};
  }

  function simpleRemainderText(api,info,wholeSource,partSource){
    const {whole,original,part,result,projected}=info;
    const text=projected?[api.projectCount({source:partSource,whole:original,result:part,plain:true})]:[];
    text.push(api.deductCount({source:wholeSource,capSource:partSource,whole,parts:[part],result}));
    return text;
  }

  function disjointTotalInfo(step,parents){
    const result=step.bound,[whole,...groups]=parents;
    if(step.rule?.type!=='remainder'||step.presentation||step.args?.formula===true||step.rule.formula===true||
      result?.side!=='max'||result.value!==0||
      !result.cells.length||groups.length<1||!['exact','max'].includes(whole?.side)||whole.value!==groups.length||
      groups.some(g=>!['min','exact'].includes(g.side)||g.value!==1))return null;
    const cells=[...result.cells,...groups.flatMap(g=>g.cells)];
    return new Set(cells).size===cells.length&&new Set(whole.cells).size===whole.cells.length&&
      cells.length===whole.cells.length&&cells.every(c=>whole.cells.includes(c))?{whole,groups,result}:null;
  }

  function simpleRemainderCard(proof,step,st,ctx,bounds,number,reference){
    if(step.kind!=='bound'||ctx.wall||step.rule?.type!=='remainder')return null;
    const refs=step.rule.from,parents=refs.map(ref=>Count.read(ref,ctx,st,bounds));
    const info=simpleRemainderInfo(step,parents);
    if(!info)return null;
    if(refs[0].kind==='clue')info.whole=Count.read({...refs[0],side:'exact'},ctx,st,bounds);
    const writer=View.createProofWriter(ctx),card=writer.card({number,before:st,conclusions:step.conclusions||[],
      describe:api=>{
        const source=ref=>ref.kind==='clue'?api.clue(ref.cell):ref.kind==='total'?'全盘雷数':
          ref.kind==='quad'?'[Q] '+api.group(quadCells(ref,ctx.N)):
          ref.kind==='triple'?api.line(ref.cells):ref.kind==='bound'?`结论 ${reference(ref.id)}`:'格数上界';
        return {title:step.conclusions?.length?api.conclusionTitle({items:step.conclusions}):api.count(step.bound),
          text:simpleRemainderText(api,info,source(refs[0]),source(refs[1]))};
      }});
    return {writer,card};
  }

  function sameValue(a, b) {
    if (a === b) return true;
    if (a === null || b === null || typeof a !== 'object' || typeof b !== 'object') return false;
    if (Array.isArray(a) || Array.isArray(b)) {
      if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
      return a.every((value, index) => sameValue(value, b[index]));
    }
    const keys = Object.keys(a), other = Object.keys(b);
    return keys.length === other.length &&
      keys.every(key => Object.prototype.hasOwnProperty.call(b, key) && sameValue(a[key], b[key]));
  }

  const regionRef = (api, cells) => cells.length === 1 ? api.cell(cells[0]) : api.group(cells);
  const cnCount = n => {
    if (!Number.isInteger(n) || n < 0) return String(n);
    const unit = ['零', '一', '两', '三', '四', '五', '六', '七', '八', '九'];
    const digit = ['零', '一', '二', '三', '四', '五', '六', '七', '八', '九'];
    if (n < 10) return unit[n];
    if (n === 10) return '十';
    if (n < 20) return '十' + digit[n % 10];
    if (n < 100) return digit[Math.floor(n / 10)] + '十' + (n % 10 ? digit[n % 10] : '');
    return String(n);
  };
  const SNAKE_BLOCK_COLORS = ['blue', 'violet', 'mint', 'rose', 'gold', 'indigo', 'lime'];
  const SNAKE_REMAINDER_COLOR = 'orange';

  // Complete replayed [S] partition: disjoint 2x2 block upper bounds on their
  // unknown cells, plus one capacity group, fill the remaining total. The two
  // cards only compose existing checked steps through the public writer.
  function snakeBlockPartitionCards(proof, trace) {
    if (!proof || proof.version !== 2 || proof.mode !== 'direct' || proof.snake !== true ||
        !Number.isInteger(proof.N) || !Core.validRows(proof.N, proof.rows) ||
        !Core.validTarget(proof.target, proof.N * proof.N) || proof.target.value !== 1 ||
        !Number.isInteger(proof.total) || !Array.isArray(proof.clues) || proof.clues.length)
      return null;
    for (const name of ['conn', 'multi', 'liar', 'wall', 'cancellation', 'cross',
      'p', 'e', 'balance', 'domino', 'outside', 'quad', 'triple'])
      if (proof[name] === true) return null;
    if (!proof.root || proof.root.direct !== true || proof.root.scope !== 'root' ||
        proof.root.finish?.type !== 'goal' || !Array.isArray(proof.root.steps) ||
        !Array.isArray(proof.root.imports) || proof.root.imports.length ||
        !Array.isArray(proof.root.assumptions) || proof.root.assumptions.length ||
        !trace || trace.scope !== 'root' || trace.status !== 'proved' ||
        trace.finish?.type !== 'goal' || !Array.isArray(trace.imports) || trace.imports.length ||
        !Array.isArray(trace.assumptions) || trace.assumptions.length ||
        trace.children?.length ||
        !Array.isArray(trace.steps) || trace.steps.length !== proof.root.steps.length ||
        trace.steps.some(entry => entry.children?.length))
      return null;
    const initial = Array.from(Core.parseRows(proof.N, proof.rows));
    if (!sameValue(Array.from(proof.facts || []), initial) ||
        !sameValue(trace.before, initial) || !sameValue(trace.assumed, initial))
      return null;
    const unknown = initial.flatMap((value, cell) => value === -1 ? [cell] : []);
    const flags = initial.filter(value => value === 1).length;
    const residual = proof.total - flags;
    if (residual < 0 || residual > unknown.length) return null;
    if (!sameValue(Certificate.directGoalSteps(trace, proof.target).map(entry => entry.index),
        trace.steps.map((_, index) => index)))
      return null;

    const keyOf = ref => JSON.stringify([ref.kind || 'prop', ref.scope || 'root', ref.id]);
    const records = [], blocks = [], blockByProp = new Map(), capByKey = new Map();
    let totalRecord = null, capacityRecord = null, partitionRecord = null, fillRecord = null;
    let previous = initial.slice();
    for (let index = 0; index < trace.steps.length; index++) {
      const entry = trace.steps[index], step = entry?.step;
      if (!entry || entry.index !== index || entry.scope !== 'root' ||
          !Array.isArray(entry.children) || entry.children.length ||
          !sameValue(entry.before, previous) || !sameValue(step, proof.root.steps[index]) ||
          !Array.isArray(entry.after) || entry.after.length !== initial.length)
        return null;
      const before = Array.from(entry.before), after = Array.from(entry.after);
      if (after.some(value => ![-1, 0, 1].includes(value))) return null;
      const facts = Array.isArray(entry.facts) ? entry.facts : [];
      if (step.kind === 'operator' && step.op === 'count.snake-block-max3') {
        if (!step.args || Object.keys(step.args).length !== 1 || !Number.isInteger(step.args.top) ||
            !Array.isArray(step.premises) || step.premises.length ||
            !Array.isArray(step.claims) || step.claims.length !== 1)
          return null;
        const top = step.args.top, N = proof.N;
        if (top < 0 || top >= N * N || Math.floor(top / N) >= N - 1 || top % N >= N - 1) return null;
        const cells = [top, top + 1, top + N, top + N + 1];
        const claim = step.claims[0], body = claim?.prop?.body;
        if (claim?.prop?.theory !== 'count' || !body || body.side !== 'max' || body.value !== 3 ||
            !sameValue(body.cells, cells))
          return null;
        const flags = cells.filter(cell => before[cell] === 1 && initial[cell] === 1).length;
        const derived = cells.filter(cell => before[cell] === 1 && initial[cell] !== 1).length;
        const known = flags + derived;
        const s = cells.filter(cell => before[cell] === 0).length;
        const u = cells.filter(cell => before[cell] === -1).length;
        if (known > 3 || !u) return null;
        const upper = Math.min(u, 3 - known);
        if (upper < 0) return null;
        if (!facts.some(fact => fact?.kind === 'prop' && fact.id === claim.id &&
            fact.scope === 'root' && sameValue(fact.content, claim.prop)))
          return null;
        if (!sameValue(before, after)) return null;
        const record = {
          type: 'block', index, top, cells, claim, flags, derived, known, s, u, upper,
          empty: u - upper,
          propKey: keyOf({ kind: 'prop', scope: 'root', id: claim.id }),
          bound: { cells: cells.filter(cell => before[cell] === -1), side: 'max', value: upper },
        };
        if (!known && !s) {
          record.capKey = record.propKey;
          capByKey.set(record.propKey, { key: record.propKey, bound: record.bound,
            cells: record.bound.cells, value: record.bound.value });
        }
        blocks.push(record); records.push(record);
        blockByProp.set(record.propKey, record);
      } else if (step.kind === 'bound' && step.rule?.type === 'reduce-known') {
        if (!Array.isArray(step.rule.from) || step.rule.from.length !== 1 ||
            !Number.isSafeInteger(step.id)) return null;
        const ref = step.rule.from[0], block = ref && blockByProp.get(keyOf(ref));
        if (!block || block.reduce) return null;
        const bound = step.bound;
        if (!bound || bound.side !== 'max' || !sameValue(bound.cells, block.bound.cells) ||
            bound.value !== block.upper)
          return null;
        if (!facts.some(fact => fact?.kind === 'bound' && fact.id === step.id &&
            fact.scope === 'root' && sameValue(fact.content, bound)))
          return null;
        if (!sameValue(before, after)) return null;
        const key = keyOf({ kind: 'bound', scope: 'root', id: step.id });
        const record = { type: 'reduce', index, block, bound, key };
        block.reduce = record;
        block.capKey = key;
        capByKey.set(key, { key, bound, cells: bound.cells, value: bound.value });
        records.push(record);
      } else if (step.kind === 'bound' && step.rule?.type === 'source') {
        if (!Array.isArray(step.rule.from) || step.rule.from.length !== 1 ||
            !Number.isSafeInteger(step.id) || !step.bound) return null;
        const ref = step.rule.from[0], bound = step.bound;
        if (!ref || !sameValue(before, after)) return null;
        if (ref.kind === 'total') {
          if (totalRecord || !sameValue(bound, { cells: unknown.slice(), side: 'exact', value: residual })) return null;
          if (!facts.some(fact => fact?.kind === 'bound' && fact.id === step.id &&
              fact.scope === 'root' && sameValue(fact.content, bound)))
            return null;
          totalRecord = { type: 'total', index, id: step.id, bound,
            key: keyOf({ kind: 'bound', scope: 'root', id: step.id }) };
          records.push(totalRecord);
        } else if (ref.kind === 'capacity') {
          if (capacityRecord || !Array.isArray(ref.cells) || !ref.cells.length ||
              new Set(ref.cells).size !== ref.cells.length ||
              !sameValue(ref.cells.slice().sort((a, b) => a - b), ref.cells) ||
              ref.cells.some(cell => !Number.isInteger(cell) || cell < 0 || cell >= initial.length ||
                initial[cell] !== -1))
            return null;
          if (!sameValue(bound, { cells: ref.cells.slice(), side: 'max', value: ref.cells.length })) return null;
          if (!facts.some(fact => fact?.kind === 'bound' && fact.id === step.id &&
              fact.scope === 'root' && sameValue(fact.content, bound)))
            return null;
          const key = keyOf({ kind: 'bound', scope: 'root', id: step.id });
          capacityRecord = { type: 'capacity', index, id: step.id, bound,
            cells: ref.cells.slice(), key };
          capByKey.set(key, { key, bound, cells: ref.cells.slice(), value: ref.cells.length });
          records.push(capacityRecord);
        } else return null;
      } else if (step.kind === 'bound' && step.rule?.type === 'partition-tight') {
        if (partitionRecord || !totalRecord || !capacityRecord ||
            !Number.isSafeInteger(step.id) || !step.bound ||
            !Array.isArray(step.rule.from) || step.rule.from.length < 2) return null;
        const refs = step.rule.from, wholeRef = refs[0], bound = step.bound;
        if (!sameValue(wholeRef, { kind: 'bound', scope: 'root', id: totalRecord.id })) return null;
        const caps = refs.slice(1).map(ref => capByKey.get(keyOf(ref)));
        if (caps.some(cap => !cap) || caps.length !== blocks.length + 1) return null;
        const capKeys = new Set(caps.map(cap => cap.key));
        if (!capKeys.has(capacityRecord.key) ||
            blocks.some(block => !block.capKey || !capKeys.has(block.capKey))) return null;
        const capCells = caps.flatMap(cap => cap.cells);
        if (new Set(capCells).size !== capCells.length ||
            !sameValue(capCells.slice().sort((a, b) => a - b), totalRecord.bound.cells) ||
            caps.reduce((sum, cap) => sum + cap.value, 0) !== totalRecord.bound.value)
          return null;
        if (bound.side !== 'exact' || !sameValue(bound.cells, capacityRecord.cells) ||
            bound.value !== capacityRecord.cells.length)
          return null;
        if (!facts.some(fact => fact?.kind === 'bound' && fact.id === step.id &&
            fact.scope === 'root' && sameValue(fact.content, bound)))
          return null;
        if (!sameValue(before, after)) return null;
        const key = keyOf({ kind: 'bound', scope: 'root', id: step.id });
        partitionRecord = { type: 'partition', index, id: step.id, bound, caps,
          total: totalRecord, capacity: capacityRecord, key };
        capByKey.set(key, { key, bound, cells: bound.cells, value: bound.value });
        records.push(partitionRecord);
      } else if (step.kind === 'derive' && step.rule?.type === 'count-fill') {
        if (fillRecord || !partitionRecord ||
            !sameValue(step.rule.from, { kind: 'bound', scope: 'root', id: partitionRecord.id })) return null;
        const cells = capacityRecord.cells;
        if (!Array.isArray(step.conclusions) || step.conclusions.length !== cells.length) return null;
        const seen = new Set();
        for (const item of step.conclusions) {
          if (!item || !cells.includes(item.cell) || item.val !== 1 || seen.has(item.cell)) return null;
          seen.add(item.cell);
        }
        if (seen.size !== cells.length) return null;
        const expected = initial.slice();
        for (const cell of cells) expected[cell] = 1;
        if (!sameValue(after, expected) || !sameValue(before, initial)) return null;
        fillRecord = { type: 'fill', index,
          conclusions: step.conclusions.map(item => ({ cell: item.cell, val: item.val })) };
        records.push(fillRecord);
      } else return null;
      previous = after;
    }
    if (!totalRecord || !capacityRecord || !partitionRecord || !fillRecord || !blocks.length ||
        blocks.length > SNAKE_BLOCK_COLORS.length || !sameValue(previous, trace.after))
      return null;
    const blockCells = blocks.flatMap(block => block.cells);
    if (new Set(blockCells).size !== blockCells.length) return null;
    const groupCells = [...blocks.flatMap(block => block.bound.cells), ...capacityRecord.cells];
    if (new Set(groupCells).size !== groupCells.length ||
        !sameValue(groupCells.slice().sort((a, b) => a - b), unknown.slice().sort((a, b) => a - b)))
      return null;
    const groupSum = blocks.reduce((sum, block) => sum + block.bound.value, 0) +
      capacityRecord.cells.length;
    if (groupSum !== residual || residual !== totalRecord.bound.value) return null;
    const allowedEmpties = unknown.length - residual;
    if (blocks.reduce((sum, block) => sum + block.empty, 0) !== allowedEmpties) return null;
    const targetCell = proof.target.cell;
    if (!capacityRecord.cells.includes(targetCell)) return null;
    const finalAfter = initial.slice();
    for (const cell of capacityRecord.cells) finalAfter[cell] = 1;
    if (!sameValue(trace.after, finalAfter)) return null;
    const card1Indices = records.filter(record => record.type === 'block' || record.type === 'reduce')
      .map(record => record.index).sort((a, b) => a - b);
    const card2Indices = records.filter(record => ['total', 'capacity', 'partition', 'fill'].includes(record.type))
      .map(record => record.index).sort((a, b) => a - b);
    const covered = [...card1Indices, ...card2Indices];
    if (covered.length !== trace.steps.length || new Set(covered).size !== trace.steps.length) return null;

    const writer = View.createProofWriter(proof);
    const capacityCells = capacityRecord.cells;
    const blockColors = blocks.map((_, index) => SNAKE_BLOCK_COLORS[index]);
    const capacityColor = SNAKE_REMAINDER_COLOR;
    const allUnknownHaveEmpty = blocks.every(block => block.empty > 0);
    const reserved1 = blocks.map((block, index) => ({
      cells: block.bound.cells.slice(), color: blockColors[index],
    }));
    const card1 = writer.card({
      number: 1, before: initial.slice(), conclusions: [], reserved: reserved1,
      describe: api => {
        const tokens = blocks.map(block => regionRef(api, block.bound.cells));
        const groupTitle = blocks.length === 1 ? `${tokens[0]}至少有一格空`
          : `${tokens.join('、')}各至少有一格空`;
        const title = allUnknownHaveEmpty
          ? groupTitle
          : '每个 2×2 方块至少有一格空';
        const lines = [
          `按 [S]，雷连成一条路径，不能闭圈；2×2 的四条边围成一圈，所以四格中至少有一格空。` +
            `见${api.wiki('s-block-three', '任意 2×2 至多三颗雷')}。`,
        ];
        const knownPhrase = block => {
          const parts = [];
          if (block.flags)
            parts.push(`${cnCount(block.flags)}面旗`);
          if (block.derived)
            parts.push(`${cnCount(block.derived)}颗已知雷`);
          return parts.length ? `有${parts.join('和')}` : '没有已知雷';
        };
        const sameShape = blocks.every(block =>
          block.flags === blocks[0].flags && block.derived === blocks[0].derived &&
          block.s === blocks[0].s && block.u === blocks[0].u && block.empty === blocks[0].empty);
        if (sameShape && blocks[0].empty > 0) {
          const block = blocks[0], knownText = knownPhrase(block);
          const safeText = block.s ? `，另有 ${block.s} 格已知安全` : '';
          const mineWord = block.flags && !block.derived ? '旗' : '已知雷';
          const emptyText = block.known > 0
            ? `；${mineWord}不是空，所以每块的未定格中至少留${cnCount(block.empty)}格空`
            : `；四格中至少有一格空，所以每块的未定格中至少留${cnCount(block.empty)}格空`;
          lines.push(`图中每个 2×2 方块里${knownText}${safeText}，另${cnCount(block.u)}格未定${emptyText}：${groupTitle}。`);
        } else {
          blocks.forEach((block, index) => {
            const knownText = knownPhrase(block);
            const safeText = block.s ? `，另有 ${block.s} 格已知安全` : '';
            lines.push(`${tokens[index]}所在的 2×2 方块里${knownText}${safeText}；` +
              (block.empty > 0
                ? `另${cnCount(block.u)}格未定中至少留${cnCount(block.empty)}格空。`
                : `已知安全格为空，另${cnCount(block.u)}格未定不能据此说有空。`));
          });
        }
        return { title, text: lines };
      },
    });
    card1.before = initial.slice();
    card1.scope = 'root'; card1.role = 'derive'; card1.recordIndices = card1Indices;
    card1.opts.quadTops = [...new Set(blocks.map(block => block.top))];

    const reserved2 = [...reserved1, { cells: capacityCells.slice(), color: capacityColor }];
    const conclusions = capacityCells.map(cell => ({ cell, val: 1 }));
    const card2 = writer.card({
      number: 2, before: initial.slice(), conclusions, reserved: reserved2,
      describe: api => {
        const tokens = blocks.map(block => regionRef(api, block.bound.cells));
        const capacityToken = regionRef(api, capacityCells);
        const targetToken = api.cell(targetCell);
        const title = capacityCells.length === 1 ? `${targetToken}是雷` : `${capacityToken}全是雷`;
        const sourceLine = flags > 0
          ? `全盘共有${cnCount(proof.total)}颗雷，盘面已有${cnCount(flags)}面旗，`
          : `全盘共有${cnCount(proof.total)}颗雷，盘面没有旗，`;
        const lines = [sourceLine +
          `所以${cnCount(unknown.length)}个未知格中还要放${cnCount(residual)}颗雷，` +
          (allowedEmpties === 0
            ? '未知格里不能留空格。'
            : `未知格里最多只能留${cnCount(allowedEmpties)}格空。`)];
        const emptyParts = blocks.map((block, index) => ({
          token: tokens[index], empty: block.empty,
        })).filter(part => part.empty > 0);
        const grouped = emptyParts.length > 0 &&
          emptyParts.every(part => part.empty === emptyParts[0].empty);
        const emptyText = grouped
          ? (emptyParts.length === 1
            ? `${emptyParts[0].token}至少留${cnCount(emptyParts[0].empty)}格空`
            : `${emptyParts.map(part => part.token).join('、')}各至少留${cnCount(emptyParts[0].empty)}格空`)
          : emptyParts.map(part => `${part.token}至少留${cnCount(part.empty)}格空`).join('、');
        const prefixWithUnknown = emptyParts.length
          ? `由上一张卡，${emptyText}；所有未知格里的空格都已经在` +
            `${emptyParts.length === 1 ? '这一组' : emptyParts.length === 2 ? '这两组' : '这几组'}里，所以`
          : '所以';
        if (capacityCells.length === 1) {
          lines.push(`${prefixWithUnknown}${targetToken}不能是空，${targetToken}是雷。`);
        } else {
          lines.push(`${prefixWithUnknown}${capacityToken}里没有空格，${capacityToken}全是雷，` +
            `其中${targetToken}是雷。`);
        }
        return { title, text: lines };
      },
    });
    card2.before = initial.slice();
    card2.scope = 'root'; card2.role = 'derive'; card2.recordIndices = card2Indices;
    if (!sameValue(Array.from(card1.after), initial) ||
        !sameValue(Array.from(card2.after), finalAfter) ||
        card2.opts.letters.get(targetCell) !== 'A')
      return null;
    for (const card of [card1, card2]) {
      const plain = String(card.title + '\n' + card.text).replace(/<[^>]*>/g, '');
      if (/名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|雷位|占去|上界|undefined|NaN|[=＋−≤≥+]|\u0001|\u0002/.test(plain))
        return null;
    }
    const html = writer.html(proof, [card1, card2], []);
    const text = writer.text([card1, card2]);
    return { writer, cards: [card1, card2], html, text };
  }

  function connSeparatorSource(premise,before){
    const ref=premise?.ref,fact=premise?.fact;
    if(!ref||!fact||!Array.isArray(before))return null;
    if(ref.kind==='flag'){
      const cell=ref.cell;
      if(!Number.isInteger(cell)||cell<0||cell>=before.length||before[cell]!==MINE)return null;
      return {kind:'flag',cells:[cell],known:[cell]};
    }
    if(premise.prop&&premise.prop.theory!=='count')return null;
    const {cells,side,value}=fact;
    if(!Array.isArray(cells)||!cells.length||new Set(cells).size!==cells.length||
      cells.some(c=>!Number.isInteger(c)||c<0||c>=before.length)||
      !['min','max','exact'].includes(side)||!Number.isInteger(value)||value<0||value>cells.length)return null;
    const known=cells.filter(c=>before[c]===MINE),unknown=cells.filter(c=>before[c]===-1);
    if(side==='exact'&&(value<known.length||value>known.length+unknown.length)||
      side==='min'&&value>known.length+unknown.length||side==='max'&&value<known.length)return null;
    const lower=side==='max'?known.length:Math.max(known.length,value);
    if(lower<1)return null;
    return {kind:'count',cells:cells.filter(c=>before[c]!==SAFE),known,unknown,
      remaining:{cells:unknown,side,value:value-known.length},fact};
  }

  function connSeparatorCut(claims,before){
    const prop=Array.isArray(claims)&&claims.length===1?claims[0]?.prop:null,
      cut=prop?.theory==='count'?prop.body:null;
    if(!cut||cut.side!=='min'||cut.value!==1||!Array.isArray(cut.cells)||!cut.cells.length||
      new Set(cut.cells).size!==cut.cells.length||
      cut.cells.some(c=>!Number.isInteger(c)||c<0||c>=before.length||before[c]!==-1))return null;
    return cut;
  }

  function exclusiveSingleTarget(facts,result){
    if(!result||result.side!=='min'||result.value!==1||!Array.isArray(result.cells)||
      result.cells.length!==1||!Array.isArray(facts)||facts.length<3)return null;
    const groups=facts.slice(0,-1),cap=facts.at(-1),k=groups.length;
    if(k<2||groups.some(g=>!g||!Array.isArray(g.cells))||!cap||!Array.isArray(cap.cells))return null;
    const lower=f=>(f.side==='min'||f.side==='exact')&&f.value>=1,
      upper=f=>(f.side==='max'||f.side==='exact')&&f.value>=0;
    if(!groups.every(lower)||!upper(cap)||cap.value>=k)return null;
    const common=groups[0].cells.filter(c=>groups.slice(1).every(g=>g.cells.includes(c)));
    if(common.length!==1||common[0]!==result.cells[0])return null;
    const target=common[0],seen=new Set();
    for(const g of groups)for(const c of g.cells){
      if(c===target)continue;
      if(seen.has(c))return null;
      seen.add(c);
    }
    const exclusive=[...seen].sort((a,b)=>a-b);
    if(!sameCells(cap.cells,exclusive))return null;
    return {k,target,cap,exclusive};
  }

  function legacyCapText(step,before,ctx,api){
    const rule=step.rule,values=before.slice(),joint=rule.type==='joint-cap';
    const items=(joint?step.bound.cells:[rule.start]).map(cell=>({cell,val:1}));
    items.forEach(x=>values[x.cell]=x.val);
    const text=[api.assumeCells({items})],trace=joint?rule.exclusion.trace:rule.trace;
    for(const t of trace){
      if(t.ref.kind==='triple')for(const empty of t.cells)text.push(api.tripleEmpty({line:t.ref.cells,
        mines:t.ref.cells.filter(c=>values[c]===MINE),empty,known:t.ref.cells.filter(c=>before[c]===MINE)}));
      else {
        const all=ctx.adj[t.ref.cell],clue=ctx.clues.find(c=>c.cell===t.ref.cell),mines=all.filter(c=>values[c]===MINE);
        text.push(api.clueDebit({clue:clue.cell,value:clue.value,known:mines.filter(c=>before[c]===MINE),
          derived:mines.filter(c=>before[c]!==MINE),unknown:all.filter(c=>values[c]===-1)}));
        text.push(api.concludeCells({items:t.cells.map(cell=>({cell,val:t.val}))}));
      }
      t.cells.forEach(c=>values[c]=t.val);
    }
    const conflict=joint&&rule.exclusion.conflict;
    if(conflict)text.push(conflict.kind==='triple'?api.tripleConflict({line:conflict.cells,mines:conflict.cells}):
      api.clueConflict({clue:conflict.cell,value:ctx.clues.find(c=>c.cell===conflict.cell).value,
        mines:ctx.adj[conflict.cell].filter(c=>values[c]===MINE),unknown:ctx.adj[conflict.cell].filter(c=>values[c]===-1)}));
    text.push(`因此${api.group(step.bound.cells)}不能同时有雷，至多一雷。`);
    return {title:api.count(step.bound),text};
  }

  function checkedCountText(entry, proof, ctx, api, reference, assumedCells,localSources=new Map()) {
    if(entry.step.kind==='operator'){
      const op=entry.step.op,parents=entry.premises||[],claims=entry.step.claims,
        noAlternation=()=>api.wiki('outside-checkerboard','2×2 不能雷空交错'),
        mineExit=()=>api.wiki('outside-mine-exit','唯一出口'),
        source=ref=>ref.kind==='clue'?api.clue(ref.cell):ref.kind==='triple'?api.line(ref.cells):
          ref.kind==='quad'?'[Q] '+api.group(quadCells(ref,ctx.N)):
          ref.kind==='capacity'?'格数上界':ref.kind==='total'?'总雷数':reference(ref),
        remaining=f=>({cells:f.cells.filter(c=>entry.before[c]===-1),side:f.side,value:f.value-f.cells.filter(c=>entry.before[c]===MINE).length}),
        citeRemaining=(p,val=MINE)=>{
          const rest=remaining(p.fact),fixed=p.fact.cells.filter(cell=>entry.before[cell]===MINE);
          if(!fixed.length)return api.citeCount({source:source(p.ref),fact:rest,val});
          return `由${source(p.ref)}，${api.count(p.fact)}。其中${fixed.map(api.cell).join('、')}已经有雷，余下的${api.count(rest)}。`;
        };
      if(op==='group-parity.combine'||op==='group-parity.tight'){
        const named=cells=>cells.length===1?api.letter(cells[0]):api.group(cells),
          parityWord=value=>(value&1)?'奇数':'偶数',
          unknown=cells=>cells.filter(cell=>entry.before[cell]===-1),
          flags=cells=>cells.filter(cell=>entry.before[cell]===MINE),
          text=[],sources=[];
        const describeSource=p=>{
          const prop=p.prop||(p.fact&&{theory:'count',body:p.fact}),b=prop?.body;
          if(!b)throw new Error('奇偶图卡缺少已校验的来源关系');
          let cells,value;
          if(prop.theory==='color-difference'){
            const positive=unknown(b.positive),negative=unknown(b.negative),
              positiveFlags=flags(b.positive),negativeFlags=flags(b.negative);
            cells=[...positive,...negative].sort((a,b)=>a-b);
            value=(b.value-positiveFlags.length+negativeFlags.length)&1;
            text.push(`由${source(p.ref)}，${named(b.positive)}与${named(b.negative)}`+
              (b.value===0?'雷数相同。':`雷数相差${Math.abs(b.value)}颗。`));
            if(positiveFlags.length||negativeFlags.length)
              text.push(`两边的已知雷分别是${positiveFlags.length}颗和${negativeFlags.length}颗；把这些已知雷单列后，`+
                `余下两边的雷数奇偶${value?'相反':'相同'}。`);
            else text.push(`两边雷数奇偶${value?'相反':'相同'}，合起来是${parityWord(value)}颗雷。`);
          }else if(prop.theory==='group-parity'||prop.theory==='count'){
            cells=unknown(b.cells);value=(b.value-flags(b.cells).length)&1;
            text.push(`由${source(p.ref)}，`+(prop.theory==='count'?`${api.count(b)}。`:
              `${named(b.cells)}的雷数是${parityWord(b.value)}。`));
            if(flags(b.cells).length)
              text.push(`其中已经确定的雷有${flags(b.cells).length}颗；略去这些已知雷后，剩余格的雷数是${parityWord(value)}。`);
            else if(prop.theory==='count')
              text.push(`这个雷数是${parityWord(value)}。`);
          }else throw new Error('奇偶图卡不能把非计数关系当成雷数');
          sources.push({cells,value});
        };
        if(op==='group-parity.tight'){
          describeSource(parents[0]);
          const b=claims[0].prop.body;
          for(const p of parents.slice(1))text.push(citeRemaining(p));
          const cells=unknown(b.cells);
          text.push(cells.length===1?`这里只剩${named(cells)}一格，${parityWord(sources[0].value)}雷数说明它${b.value?'是雷':'为空'}。`:
            `这些格只有${cells.length}格，结合上述雷数范围和奇偶，${named(cells)}恰有${b.value}颗雷。`);
          return {title:api.count(b),text};
        }
        for(const clue of entry.step.args.clues||[]){
          const all=ctx.adj[clue.cell],cells=unknown(all),known=flags(all),value=(clue.value+1-known.length)&1;
          text.push(`按 [L]，${api.clue(clue.cell)}的读数与实际雷数奇偶相反。`+
            (known.length?`其中已有${known.length}颗已知雷，略去后，`:'')+
            `${named(cells)}的雷数是${parityWord(value)}。`);
          sources.push({cells,value});
        }
        parents.forEach(describeSource);
        const b=claims[0].prop.body,appearances=new Map();
        for(const s of sources)for(const cell of s.cells)appearances.set(cell,(appearances.get(cell)||0)+1);
        if([...appearances.values()].some(count=>count>1))
          text.push('重复出现的同一格，可以两次两次一起略去；每次略去成双的雷，不改变合起来的奇偶。');
        const odd=sources.filter(s=>s.value).length;
        text.push(odd?`上述奇数雷的组共有${odd}组；每两组奇数雷合起来都是偶数颗雷，因此剩下的${named(b.cells)}有${parityWord(b.value)}颗雷。`:
          `上述各组都有偶数颗雷，合起来仍是偶数颗雷；略去成双出现的格子后，${named(b.cells)}仍有偶数颗雷。`);
        return {title:`${named(b.cells)}的雷数是${parityWord(b.value)}`,text};
      }
      if(op==='count.conn-separator'){
        const cut=connSeparatorCut(claims,entry.before),sides=parents.map(p=>connSeparatorSource(p,entry.before));
        if(!cut||parents.length!==2||sides.some(side=>!side))
          throw new Error('连接分隔图卡缺少两侧至少一雷的来源或 min 1 结论');
        const named=cells=>cells.length===1?api.cell(cells[0]):api.group(cells),text=[],names=[],nameCells=[];
        for(const [i,p] of parents.entries()){
          const side=sides[i];
          if(side.kind==='flag'){
            const name=named(side.cells);names.push(name);nameCells.push(side.cells);text.push(`${name}是已知雷。`);continue;
          }
          const rem=side.remaining;
          if(rem.cells.length&&(rem.side==='min'||rem.side==='exact')&&rem.value>=1){
            names.push(named(rem.cells));
            nameCells.push(rem.cells);
            text.push(api.citeCount({source:source(p.ref),fact:rem}));
          }else{
            names.push(named(side.cells));
            nameCells.push(side.cells);
            text.push(api.citeCount({source:source(p.ref),fact:p.fact}));
            if(side.known.length)text.push(`${named(side.known)}是已知雷。`);
          }
        }
        const cutName=api.group(cut.cells);
        const start=nameCells[0].length===1?`${names[0]}这颗雷`:`${names[0]}中的任一颗雷`;
        const end=nameCells[1].length===1?`${names[1]}这颗雷`:`${names[1]}里的雷`;
        const startsInCut=nameCells[0].some(cell=>cut.cells.includes(cell));
        text.push(`按 [C]，所有雷要通过横、竖或斜方向相邻的雷连在一起。按「${api.wiki('conn-separator','雷路经过分隔组')}」，安全格挡住绕路；`+
          `连接${start}和${end}的雷路都必须经过${cutName}${startsInCut?`（起点在${cutName}内也算经过）`:''}，因此${api.count(cut)}。`);
        return {title:api.count(cut),text};
      }
      if(op==='bool.count-implication')return {title:claims.map(c=>api.implicationText(c.prop.body)).join('；'),
        text:claims.map(c=>api.countImplication({source:source(parents[0].ref),fact:parents[0].fact,implication:c.prop.body}))};
      if(op==='bool.domino-partner-implication'){
        const info=DominoImplication.inspect(ctx,entry.before,claims[0].prop);
        if(!info)throw new Error('搭档关系图卡缺少可重算的唯一搭档');
        const a=api.cell(info.when.cell),b=api.cell(info.then.cell),text=[
          `[D] 每颗雷恰好有一颗上下左右相邻的雷搭档。${a}的已知空邻格不能作搭档。`];
        for(const blocked of info.blocked)text.push(
          `${api.cell(blocked.cell)}紧挨着已知雷${blocked.blockers.map(api.cell).join('、')}，里面的雷会与已有的雷配对，不能再与${a}配对。`);
        text.push(`${a}因此只剩${b}可作搭档；${a}里的雷必然带出${b}里的雷。`,
          `这条关系见${api.wiki('domino-only-partner','雷格只剩一个搭档')}。`);
        return {title:`${a}里的雷必然带出${b}里的雷`,text};
      }
      if(op==='bool.domino-shared-partner-safe'){
        const local={...ctx,n:ctx.N*ctx.N,facts:entry.before},
          item=claims[0].prop.body,legacy=Rules.createLocalRules(local).capacityCandidates(entry.before).find(s=>
          s.rule?.type==='domino-shared-partner-safe'&&s.conclusions.length===1&&
          s.conclusions[0].cell===item.cell&&s.conclusions[0].val===item.val&&
          Rules.verifyDerive(local,s,entry.before,new Map())===null);
        if(!legacy)throw new Error('共享搭档图卡缺少已校验的局部关系');
        return api.dominoSharedPartnerSafe(legacy.rule);
      }
      if(op==='bool.transitive')return {title:api.implicationText(claims[0].prop.body),text:[api.chainImplications({
        sources:parents.map(p=>source(p.ref)),first:parents[0].prop.body,second:parents[1].prop.body})]};
      if(op==='bool.apply')return {title:api.conclusionTitle({items:Composition.claimAssignments(claims)}),text:[api.applyImplication({
        source:source(parents[0].ref),implication:parents[0].prop.body})]};
      if(op==='bool.cover')return {title:api.conclusionTitle({items:Composition.claimAssignments(claims)}),text:api.coverImplications({
        source:source(parents[0].ref),fact:parents[0].fact,implications:parents.slice(1).map(p=>p.prop.body),result:claims[0].prop.body})};
      if(op==='bool.anchored-cover'){
        const [area,...routes]=parents,item=claims[0].prop.body,links=routes.map(p=>p.prop.body),
          w=Composition.anchoredCover(area.fact,entry.before,item,links),
          group=w.covered.length===2?w.covered.map(api.cell).join('、'):api.group(w.covered);
        const clue=item.val===1&&area.ref.kind==='clue'&&ctx.clues.find(c=>c.cell===area.ref.cell),
          known=clue&&ctx.adj[clue.cell].filter(c=>entry.before[c]===1).length;
        const quota=clue?`${source(area.ref)}是 ${clue.value}，${known?'旁边已有 '+known+' 颗雷，':''}余下的${api.count(remaining(area.fact))}。`:citeRemaining(area,item.val);
        return {title:api.conclusionTitle({items:[item]}),text:[
          w.rest.length?quota+
            `除${group}外，只剩${api.group(w.rest)}这 ${w.rest.length} 格，所以${group}中至少有 ${w.need-w.rest.length} ${item.val?'颗雷':'个空格'}。`:quota,
          ...links.map((l,i)=>`由${source(routes[i].ref)}，${api.implicationText(l)}。`),
          `${group}中必有的${item.val?'雷':'空格'}，在${api.cell(item.cell)}本身或带出${api.cell(item.cell)}中的${item.val?'雷':'空格'}，所以${api.conclusionTitle({items:[item]})}。`]};
      }
      if(op==='bool.one-mine-layouts'){
        const p=parents[0],r=Composition.oneMineLayouts(ctx,entry.before,p.fact);
        return {title:'枚举唯一雷的位置',text:[`由${source(p.ref)}，${api.group(p.fact.cells)}中恰有一雷。`,
          ...r.layouts.map(l=>l.sealed?`雷在${api.cell(l.mine)}时，${l.forcedSafe.length?api.group(l.forcedSafe)+'随之为空。':''}这颗雷的四邻${api.group(l.sealed)}全为空，无法连到板外，排除。`:
            l.face?`雷在${api.cell(l.mine)}时，${api.group(l.face)}违反 [O] 的「${noAlternation()}」，排除。`:
            `保留候选：雷在${api.cell(l.mine)}。`),api.concludeCells({items:Composition.claimAssignments(claims)})]};
      }
      if(op==='bool.unique-intersection'){
        const val=entry.step.args.val,items=Composition.claimAssignments(claims),text=parents.map(p=>citeRemaining(p,val));
        if(parents.length===2&&items.length&&items.every(item=>item.val===SAFE)){
          const a=remaining(parents[0].fact),b=remaining(parents[1].fact),
            high=b.value>a.value?b:a,low=high===b?a:b,
            hiRef=high===b?parents[1].ref:parents[0].ref,loRef=high===b?parents[0].ref:parents[1].ref,
            common=high.cells.filter(cell=>low.cells.includes(cell)),
            highOnly=high.cells.filter(cell=>!low.cells.includes(cell)),
            lowOnly=low.cells.filter(cell=>!high.cells.includes(cell));
          if(high.side==='exact'&&low.side==='exact'&&common.length&&highOnly.length&&
            high.value-low.value===highOnly.length&&items.every(item=>lowOnly.includes(item.cell))){
            return {title:api.conclusionTitle({items}),text:[
              `由${source(hiRef)}，${api.group(high.cells)}恰有 ${high.value} 颗雷；由${source(loRef)}，${api.group(low.cells)}恰有 ${low.value} 颗雷。`,
              `两组共同看到${api.group(common)}，共同的雷两边都数到。多出的 ${highOnly.length} 颗雷只能在${api.group(highOnly)}中；这里正好 ${highOnly.length} 格，所以全是雷。`,
              `多出的雷已经全在这边，另一边独有的${api.group(lowOnly)}全为空。`,
              api.concludeCells({items})]};
          }
        }
        if(parents.length>2){
          const groups=parents.map(p=>remaining(p.fact).cells),common=groups[0].filter(c=>groups.slice(1).every(g=>g.includes(c)));
          text.push(`${val?'这颗雷':'这个空格'}必须同时在上述各区中，所以只能在${api.group(common)}中。`);
        }
        return {title:api.conclusionTitle({items}),text:[...text,api.concludeCells({items})]};
      }
      if(op==='bool.count-combination'){
        const info=Composition.combineCounts(parents.map(p=>p.fact),entry.step.args.signs,{st:entry.before}),items=Composition.claimAssignments(claims);
        const [floor,...caps]=info.sources,b=items.length===1&&items[0].val===0?items[0].cell:null;
        // The common cells contribute equally. A mine on the lone low-side
        // cell fills every high-side slot, including the other exit.
        const style=Composition.combinationStyle(entry,proof.selection?.preferences,ctx);
        if(style.kind==='double-cover'){
          const {a,floorIndex,m,caps,totalSlots,capSum,kt,val,ct}=style,floor=info.sources[floorIndex],floorSrc=source(parents[floorIndex].ref);
          const equation=api.equations();
          const clueEq=equation.add(`由${floorSrc}：`,`${api.plus(floor.cells)} = ${floor.value}`);
          const totalEq=m>1?equation.add(`${equation.ref(clueEq)} × ${m}：`,`${api.scale(m,floor.cells)} = ${m} × ${floor.value} = ${totalSlots}`):clueEq;
          const capItems=caps.map(({i,weight,fact})=>({weight,fact,src:source(parents[i].ref)}));
          const capEqs=capItems.map(x=>equation.add(`由${x.src}：`,
            x.weight>1?`${api.scale(x.weight,x.fact.cells)} ≤ ${x.weight} × ${x.fact.value} = ${x.weight*x.fact.value}`:`${api.plus(x.fact.cells)} ≤ ${x.fact.value}`));
          const sumTerms=capItems.map(x=>`${x.weight*x.fact.value}`).join(' + ');
          const perCell=new Map();
          for(const x of capItems)for(const c of x.fact.cells){
            const e=perCell.get(c)||{count:0};e.count+=x.weight;perCell.set(c,e);
          }
          const byCoeff=new Map();
          for(const [c,e] of [...perCell].sort((a,b)=>a[0]-b[0])){
            const cells=byCoeff.get(e.count)||[];cells.push(c);byCoeff.set(e.count,cells);
          }
          const lhsTerms=[...byCoeff].sort((a,b)=>a[0]-b[0]).map(([coeff,cells])=>api.scale(coeff,cells)).join(' + ');
          const sumEq=equation.add(`${equation.refs(capEqs)}：`,`${lhsTerms} ≤ ${sumTerms} = ${capSum}`);
          const targetTerm=k=>k===1?api.cell(a):`${k} × ${api.cell(a)}`;
          const subEq=equation.add(`由 ${equation.ref(totalEq)} − ${equation.ref(sumEq)} 式：`,kt>0
            ?`${targetTerm(kt)} ≥ ${totalSlots} − ${capSum} = ${totalSlots-capSum}`
            :`${targetTerm(-kt)} ≤ ${capSum} − ${totalSlots} = ${capSum-totalSlots}`);
          const finish=kt>0
            ?`由 ${equation.ref(subEq)} 式：若${api.cell(a)}为空，左边为 0，小于 ${totalSlots-capSum}，所以${api.conclusionTitle({items})}。`
            :`由 ${equation.ref(subEq)} 式：若${api.cell(a)}有雷，左边为 ${-kt}，大于 ${capSum-totalSlots}，所以${api.conclusionTitle({items})}。`;
          return {title:api.conclusionTitle({items}),text:[equation.render(finish)]};
        }
        if(style.kind==='slot-cover'){
          const {cap,reserved,limit,gate,room,peers,triggers,a,val}=style,slot=val?'雷位':'空位',
            state=val?'有雷':'为空',src=r=>source(parents[r.i].ref),fact=r=>info.sources[r.i],
            held=reserved.map(r=>api.citeCount({source:src(r),fact:fact(r),val})).join(''),
            exactRoom=[cap,...reserved].every(r=>fact(r).side==='exact'),
            xs=api.group(triggers),bs=api.group(peers),goal=api.cell(a);
          return {title:api.conclusionTitle({items}),text:[
            `由${src(cap)}，它的未定格${countWords(fact(cap),val)}。${held}留给其他格子的${slot}${exactRoom?'恰有':'至多有'} ${room} 个。`,
            `${xs}中任一格${state}，就要占一个${slot}，${bs}便不能全部${state}。由${src(limit)}，${bs}和${goal}合起来${countWords(fact(limit),1-val)}；这个位置已被${bs}占用，所以${goal}${state}。`,
            `由${src(gate)}，${goal}与${xs}合起来${countWords(fact(gate),val)}。其中每一格${state}都保证${goal}${state}。`]};
        }
        if(style.kind==='adjacent'){
          const i=entry.step.args.signs.indexOf(1),j=1-i,h=info.sources[i],l=info.sources[j];
          const only=h.cells.filter(c=>!l.cells.includes(c)),other=l.cells.filter(c=>!h.cells.includes(c));
          return {title:api.conclusionTitle({items}),text:[
            `按${api.wiki('vanilla-adjacent-difference','相邻作差')}，${source(parents[i].ref)}与${source(parents[j].ref)}共同看到的雷可以略过。`,
            `前者还需要的雷比后者多 ${h.value-l.value} 颗。`+(only.length?`这正好占满前者独有的${api.group(only)}。`:'前者没有独有的未定格。')+
            (other.length?`后者独有的${api.group(other)}只能留空。`:'') ]};
        }
        if(style.kind==='implication'){
          const {a,b,top,gap}=style;
          {
            const x=api.cell(a),y=api.cell(b),h=source(parents[0].ref),l=source(parents[1].ref);
            return {title:api.conclusionTitle({items}),text:[
              `两条线索共同看到的雷一样多。只看各自多出来的格子：${h}的${api.group(top)}要比${l}的${y}多 ${gap} 颗雷。`,
              `如果${y}有雷，${h}多出来的格子就得全部放雷，所以${x}也有雷。`,
              `由${source(parents[2].ref)}，${x}、${y}${countWords(info.sources[2])}，而${y}不能单独是雷，因此${x}必是雷。`]};
          }
        }
        if(style.kind==='cover'){
          const others=[...new Set(caps.map(p=>p.cells.find(c=>c!==b)))],rest=floor.cells.length-others.length;
          return {title:api.conclusionTitle({items}),text:[api.citeCount({source:source(parents[0].ref),fact:floor}),
            ...(rest?[`除${api.group(others)}外只有 ${rest} 格，所以${api.group(others)}至少有 ${floor.value-rest} 颗雷。`]:[]),
            `${api.cell(b)}和${api.group(others)}中的每一格都不能同雷，所以雷放不到${api.cell(b)}。`]};
        }
        if(style.kind==='filled'){
          const [w,...parts]=info.sources,signs=entry.step.args.signs,v=signs[0]===-1?1:0,name=v?'雷格':'空格';
          const quota=v?w.value:w.cells.length-w.value;
            return {title:api.conclusionTitle({items}),text:[`由${source(parents[0].ref)}，未定格中只有 ${quota} 个${name}。`,
              parts.map(p=>api.stateCount(p,v)).join('，')+
              `。各组不重叠，已经占完所有${name}。`,api.concludeCells({items})]};
        }
        const [whole,part]=parents.map(p=>p.fact),rest=whole?.cells.filter(c=>!part?.cells.includes(c));
        if(parents.length===2&&parents[1].ref.kind==='prop'&&entry.step.args.signs[0]===1&&entry.step.args.signs[1]===-1&&
          whole.side==='exact'&&part.side==='max'&&part.cells.every(c=>whole.cells.includes(c))&&
          rest.length===items.length&&items.every(a=>a.val===1&&rest.includes(a.cell))&&whole.value-part.value===rest.length)
          return {title:api.conclusionTitle({items}),text:[api.deductCount({source:source(parents[0].ref),capSource:source(parents[1].ref),
            whole,parts:[part],result:{cells:rest,side:'min',value:rest.length}}),api.concludeCells({items})]};
        return {title:api.conclusionTitle({items}),text:api.combineCounts({sources:parents.map((p,i)=>({source:source(p.ref),fact:info.sources[i]})),
          signs:entry.step.args.signs,form:info.form,max:info.max,items})};
      }
      if(op==='implication.outside-safe-gate'){
        const region=entry.step.args.region,gate=claims[0].prop.body.then.cell,w=Outside.safeGate(ctx,entry.before,region,gate);
        const area=api.group(region),exit=api.cell(gate);
        return {title:`若${area}中有空格，${exit}必为空`,text:
          `按 [O]，这个空格必须在板内连到区外的已知空格${api.cell(w.anchor)}。沿上下左右走，离开${area}的唯一出口是${exit}。`};
      }
      if(op==='bool.same-state-fill'){
        const items=Composition.claimAssignments(claims),relations=parents.slice(0,-1),w=parents.at(-1),
          edges=Composition.stateEdges(relations.map(p=>p.fact)),g=Composition.stateGroup(edges,items[0].cell),
          used=new Set();
        for(const {cell} of items)for(let n=cell;g.parents.has(n);){const {a,e}=g.parents.get(n);used.add(e);n=a;}
        return {title:api.conclusionTitle({items}),text:[
          ...[...used].map(e=>e.flip?`由${source(relations[e.refs[0]].ref)}，${api.cell(e.a)}、${api.cell(e.b)}一雷一空。`:
            `${e.refs.map(i=>source(relations[i].ref)).join('和')}的剩余雷数一样；去掉共同的格子，各剩${api.cell(e.a)}和${api.cell(e.b)}，所以这两格同为雷或同为空。`),
          `由「${api.wiki('same-state-fill','同状态定格')}」，${api.group(items.map(i=>i.cell))}中的格子状态相同。${citeRemaining(w,items[0].val)}`,
          api.concludeCells({items})]};
      }
      if(op==='bool.outside-path-quota'||op==='bool.outside-detour'){
        const via=op==='bool.outside-detour',item=claims[0].prop.body,v=via?item.val:1-item.val,
          [p,...limits]=parents,{anchor,ends}=entry.step.args,word=v?'雷':'空',slots=word+'位',goal=item.cell,
          m=Outside.routeMap(ctx,entry.before,p.fact,v,limits),{net}=m,
          starts=v?m.rim:[via?ends[0]:anchor??m.known[0]],
          end=via?ends.at(-1):goal,d=m.distances(starts,via?goal:undefined),need=d[end],
          cells=cs=>cs.length===1?api.cell(cs[0]):api.group(cs),text=[];
        const endpoint=api.cell(end),start=v?'板边':api.cell(starts[0]),gate=api.cell(goal);
        text.push(via?(v?`按 [O]，旗格${endpoint}必须沿雷路通到板边。`:
          `按 [O]，${start}和${endpoint}都是空格，两格之间必须有一条上下左右相接的空路。`):
          (v?`按 [O]，${gate}要成为雷格，就必须有雷路从板边通到${gate}。`:
          `按 [O]，${gate}要成为空格，就必须有空路从${start}通到${gate}。`));
        for(const [i,q] of limits.entries()){
          const leaves=[...net.leaves].filter(([,j])=>j===i).map(([c])=>c),
            edges=[...net.blocked].filter(([,j])=>j===i).map(([k])=>[Math.floor(k/net.g.n),k%net.g.n]);
          const clue=q.ref.kind==='clue'&&ctx.clues.find(k=>k.cell===q.ref.cell);
          if(leaves.length===1&&clue&&leaves[0]===clue.cell&&ctx.adj[clue.cell].length-clue.value===1&&!v)
            text.push(`${source(q.ref)}周围 ${ctx.adj[clue.cell].length} 格有 ${clue.value} 颗雷，只留一个空格。它是空路的尽头，不能从这里穿过去。`);
          else{
            text.push(q.prop?.theory==='implication'?`由${source(q.ref)}，${api.implicationText(q.prop.body)}。`:citeRemaining(q,v));
            if(leaves.length)text.push(`${cells(leaves)}的上下左右最多只有一个${word}格。路线可以在那里起步或结束，但不能穿过去。`);
          }
          if(edges.length)text.push(edges.length<=4?`${edges.map(([a,b])=>api.blockedEdge(a,b)).join('、')}的两端不能同为${word}格，${word}路不能沿这些边走。`:
            `这组未定格至多有一个${word}格，${word}路不能连续经过组内两格。`);
        }
        text.push(citeRemaining(p,v));
        const origin='从'+start,
          layers=Number.isFinite(need)&&need<=5?Array.from({length:need},(_,i)=>m.area.filter(c=>d[c]===i+1)):[],
          route=`按「${api.wiki('outside-path-quota','路径占位')}」，${origin}${via?'绕开'+api.cell(goal):''}到${api.cell(end)}`;
        if(!Number.isFinite(need))text.push(route+'已无通路。');
        else{
          const show=(via||anchor!==undefined||limits.length)&&layers.length&&layers.every(g=>g.length>0)&&layers.flat().length<=12;
          text.push(route+(show?`，沿途必须依次经过${layers.map(cells).join(' → ')}，每层至少占一格。`:
            `至少要占用这组中的 ${need} 格。`)+`这里只剩 ${m.capacity} 个${slots}，${via?'绕行的'+slots+'不够':'走不到目标格'}。`);
        }
        if(via)text.push(`所以${start}到${endpoint}的${word}路必经${gate}。`);
        text.push(api.concludeCells({items:[item]}));
        return {title:api.conclusionTitle({items:[item]}),text};
      }
      if(op==='bool.outside-mine-edge-cut'||op==='bool.outside-mine-gate'||op==='implication.outside-mine-gate'){
        const items=Composition.claimAssignments(claims),conditional=op==='implication.outside-mine-gate',
          origins=conditional?claims.map(c=>c.prop.body.when.cell):undefined,gated=conditional||op==='bool.outside-mine-gate',
          gate=conditional?claims[0].prop.body.then.cell:gated?items[0].cell:undefined,
          cells=gated?entry.step.args.region:items.map(a=>a.cell),region=api.group(cells),
          g=Outside.mineEdgeGraph(ctx,entry.before,parents),w=Outside.mineEdgeBoundary(g,entry.before,cells,gate,origins);
        const text=parents.map((p,i)=>{
          const edges=w.exits.filter(e=>e.index===i).map(e=>api.blockedEdge(e.from,e.to)).join('、');
          let why=p.ref.kind==='clue'?`${source(p.ref)}的数字是 ${ctx.clues.find(c=>c.cell===p.ref.cell).value}，`:`由${source(p.ref)}，`;
          if(g.room[i]!==undefined){
            const support=p.ref.kind==='clue'?ctx.adj[p.ref.cell]:p.ref.kind==='total'?entry.before.keys():p.ref.kind==='triple'?p.ref.cells:p.fact.cells;
            const flags=Array.from(support).filter(c=>entry.before[c]===1);
            if(flags.length)why+=`已有 ${flags.length} 颗雷（${api.group(flags)}），`;
            why+=(g.room[i]?'未定格'+countWords(remaining(p.fact)):'未定格没有剩余雷位')+'，所以';
          }
          return why+`${edges} 的两端不能同时为雷。`;
        });
        const clueCells=new Set(ctx.clues.map(c=>c.cell)),plain=w.safe.filter(c=>!clueCells.has(c)),
          safeNames=[...(plain.length?[api.group(plain)]:[]),...w.safe.filter(c=>clueCells.has(c)).map(api.clue)];
        if(conditional){
          const exit=api.cell(gate),one=origins.length===1,start=one?api.cell(origins[0]):api.group(origins),
            title=one?api.implicationText(claims[0].prop.body):`${start}中任一格有雷时，${api.letter(gate)}一定有雷`;
          if(cells.length===1&&!w.exits.length){
            return {title,text:[`${start}不在板边。它的上下左右，除了${exit}，其余三格都是已知空格。`,
              `按 [O]，若${start}有雷，${exit}就是这颗雷通往板外的${mineExit()}，所以${exit}也有雷。`]};
          }
          if(safeNames.length)text.push(`通向${safeNames.join('、')}的方向都被已知空格挡住。`);
          text.push(`${region}不接触板边，雷路离开它的${mineExit()}是${exit}。按 [O]，若${start}${one?'':'中任一格'}有雷，这颗雷通往板外的路必经${exit}，所以${exit}也有雷。`);
          return {title,text};
        }
        if(gated){
          text.unshift(`${region}不接触板边。按 [O]，区内已知的雷${api.cell(w.anchor)}必须沿上下左右的雷格走出这个区域，才能连到板外。`);
          if(safeNames.length)text.push(`通向${safeNames.join('、')}的方向都被已知空格挡住。`);
          text.push(`雷路离开${region}的${mineExit()}是${api.cell(gate)}，`+api.concludeCells({items}));
          return {title:'雷路唯一出口',text};
        }
        const known=safeNames.length?`${w.exits.length?'其余':'所有'}四邻出口都通向已知空格（${safeNames.join('、')}）。`:'';
        text.push(`${region}不接触板边。${w.exits.length?'图中打 × 的边不能走雷路。':''}${known}按 [O]，每颗雷都必须沿四方向雷路通到板外。板外的雷路到不了${region}。`,api.concludeCells({items}));
        return {title:'雷路到不了'+(cells.length<=3?cells.map(api.cell).join('、'):region),text};
      }
      if(op==='bool.outside-neighbor-cover'){
        const cell=claims[0].prop.body.cell,adj=Outside.geometry(ctx.N).adj[cell],safe=adj.filter(c=>entry.before[c]===0),
          items=Composition.claimAssignments(claims);
        const dir=c=>c===cell-ctx.N?'上方':c===cell+ctx.N?'下方':c<cell?'左侧':'右侧';
        const name=c=>ctx.clues.some(q=>q.cell===c)?api.clue(c):api.cell(c);
        return {title:api.conclusionTitle({items}),text:[
          ...(safe.length?[`${api.cell(cell)}的${safe.map(c=>dir(c)+'是'+name(c)).join('，')}；${safe.length===1?'这个方向没有雷':'这些方向都没有雷'}。`]:[]),
          ...parents.map(p=>{
            const rem=remaining(p.fact),
              neighbors=adj.filter(c=>entry.before[c]===-1&&p.fact.cells.includes(c)).map(c=>dir(c)+'的'+api.cell(c));
            return `由${source(p.ref)}，${api.group(rem.cells)}${countWords(rem)}，所以${api.cell(cell)}不能和${neighbors.join('、')}${neighbors.length>1?'中的任何一格':''}同时为雷。`;
          }),
          `按 [O] 的「${api.wiki('outside-neighbor-cover','内部雷没有四邻出口')}」：板内的雷至少要与一颗雷上下或左右相邻，否则接不出通往板外的雷路。${api.cell(cell)}的四个方向都不能接出雷路，${api.concludeCells({items})}`]};
      }
      if(op==='bool.outside-corner-cover'){
        return {title:'相连的空格必经拐角',text:claims.flatMap(({prop:p})=>{
          const t=p.body.cell,w=Outside.cornerCover(ctx,entry.before,parents[0].fact,parents[1].fact,t);
          const goal=api.cell(t);
          return [citeRemaining(parents[0])+`其中任取一颗雷，都与${goal}是一个 2×2 方块的对角。`,
            `方块里其余三格${w.blocked.length?'要么在'+api.group(w.slots)+'中，要么是已知空格'+api.group(w.blocked):'都在'+api.group(w.slots)+'中'}。${citeRemaining(parents[1])}所以这三格至少有两个空格。`,
            `由「${noAlternation()}」，方块内的空格必须沿边连成一片。剩下三格排成 L 形，两条边都经过拐角${goal}，${api.concludeCells({items:[p.body]})}`];
        })};
      }
      if(op==='bool.outside-exit-quota'){
        const [q,e]=parents,items=Composition.claimAssignments(claims),w=Outside.exitQuota(ctx,entry.before,q.fact,e.fact,items[0].cell);
        const whole=remaining(q.fact),area=q.ref.kind==='total'?`全盘剩下的 ${whole.cells.length} 个未定格`:api.group(whole.cells);
        const rest=whole.side==='exact'&&e.fact.side==='exact'?'恰有':'至多有';
        return {title:'空路需要两个空位',text:[`由${source(q.ref)}，${area}${countWords(whole,SAFE)}。${citeRemaining(e,SAFE)}所以剩下的${api.group(w.rest)}${rest} 1 个空格。`,
          ...items.map(a=>`从${api.cell(a.cell)}沿空路走向已知空格${api.cell(w.anchor)}，起点和第一步必须是两个不同的空格，却都要占用这同一个空位。`),api.concludeCells({items})]};
      }
      if(op==='count.outside-corner')return {title:'[O] 对角占位',text:claims.map(({prop:{body:f}})=>{
        const [a,b]=f.cells,N=ctx.N,name=f.side==='max'?'空格':'雷格';
        return `这个 2×2 中，${api.group([Math.floor(a/N)*N+b%N,Math.floor(b/N)*N+a%N])}都是${name}。由「${noAlternation()}」，另一对${api.group(f.cells)}至少占一个${name}。`;
      })};
      if(op==='count.side-coverage'){
        const p=parents[0],h=entry.step.args.center,b=claims[0].prop.body,
          w=Outside.sideCoverage(ctx,entry.before,h,p.fact),name=w.v?'雷格':'空格',
          area=[...w.cells,...w.fixedCells].sort((a,b)=>a-b),need=w.need+w.fixedCells.length,
          n=w.v?b.value:b.cells.length-b.value,mask=w.sides.reduce((m,c,i)=>m|(b.cells.includes(c)?1<<i:0),0),
          caps=w.capacities.filter(({m})=>w.sides.filter((_,i)=>m&mask&(1<<i)).length<n),
          cap=Math.max(...caps.map(x=>x.capacity)),title=n===1&&b.cells.length===1?
            api.conclusionTitle({items:[{cell:b.cells[0],val:w.v}]}):`${api.group(b.cells)}中至少有 ${n} 个${name}`;
        return {title,text:[`中心${api.cell(h)}是${name}。由${source(p.ref)}和已知格，${api.stateCount({cells:area,side:p.fact.side,value:w.v?need:area.length-need},w.v)}。`,
          `按${api.wiki('outside-side-coverage','四邻覆盖斜角')}，每个同色正邻只能覆盖自己和紧贴它的两个角；重叠的角只算一次。`,
          caps.length?`${api.group(b.cells)}只取 ${n-1} 个或更少的同色方向，最多覆盖其中 ${cap} 格。要盖住 ${need} 格，${title}。`:
            `要盖住已知的同色格${api.group(w.fixedCells)}，${title}。`]};
      }
      if(op==='bool.outside-corner-majority'){
        const {cell,val}=claims[0].prop.body,h=entry.step.args.anchor,p=parents[0],name=val?'雷格':'空格';
        return {title:'[O] 三格定拐角',text:[api.citeCount({source:source(p.ref),fact:p.fact,val})+`${api.cell(h)}${val?'为空':'是雷'}，这三个位置排成 L 形。`,
          `由「${api.wiki('outside-corner-majority','三格定拐角')}」，这些${name}在方块内沿边相连，两条边都经过${api.cell(cell)}。`,api.concludeCells({items:[{cell,val}]})]};
      }
      if(op==='bool.outside-corner-quota'){
        if(entry.step.args.edge){
          const {pair:[a,b],edge:[h,k],val}=entry.step.args,name=val?'雷':'空格',
            other=val?'空格':'雷',p=parents[0],rem=remaining(p.fact),
            rest=rem.cells.filter(c=>c!==a&&c!==b),items=Composition.claimAssignments(claims);
          return {title:api.conclusionTitle({items}),text:[
            `这个 2×2 的${api.cell(h)}是${name}，${api.cell(k)}是${other}。按「${noAlternation()}」，${api.cell(a)}里的${other}必然带出${api.cell(b)}里的${other}。`,
            `由${source(p.ref)}，${api.stateCount(rem,1-val)}。`+
              `${api.cell(a)}、${api.cell(b)}之外${rest.length?`只剩${api.group(rest)}这 ${rest.length} 格`:'没有其他格'}，所以这两格中至少有一个${other}。`,
            `这两格中必有的${other}在${api.cell(b)}本身，或带出${api.cell(b)}里的${other}，因此${api.conclusionTitle({items})}。`]};
        }
        const {pair:[a,b],val}=entry.step.args,N=ctx.N,name=val?'雷格':'空格',p=parents[0];
        return {title:api.conclusionTitle({items:Composition.claimAssignments(claims)}),text:[
          `这个 2×2 的${api.group([Math.floor(a/N)*N+b%N,Math.floor(b/N)*N+a%N])}都是${name}。由「${noAlternation()}」，另一条对角线${api.group([a,b])}至少有一个${name}。`,
          `由${source(p.ref)}，未定邻格中只有一个${name}，它就在这对角格中。`,
          api.concludeCells({items:Composition.claimAssignments(claims)})]};
      }
      if(op==='bool.outside-corner')return {title:'[O] 对角定格',text:claims.map(({prop:p},i)=>{
        const {cell:a,val:v}=p.body,h=entry.step.args.anchors[i],N=ctx.N,corners=[Math.floor(h/N)*N+a%N,Math.floor(a/N)*N+h%N];
        return `这个 2×2 中，${api.group(corners)}是对角的两个${v?'雷格':'空格'}，${api.cell(h)}${v?'为空':'有雷'}。由「${noAlternation()}」，因此${api.cell(a)}${v?'有雷':'为空'}。`;
      })};
      if(op==='count.outside-split-face')return {title:'不能同雷的格对',text:[
        ...parents.map(p=>`由${source(p.ref)}，${p.fact.cells.filter(c=>entry.before[c]===-1).map(api.cell).join('、')}一雷一空。`),
        ...claims.map((c,i)=>{const t=entry.step.args.tops[i],N=ctx.N;
          return `由${api.group([t,t+1,t+N,t+N+1])}的「${noAlternation()}」，${c.prop.body.cells.map(api.cell).join('、')}不能同雷。`;})]};
      if(op==='implication.outside-split-face'){
        const pairs=parents.map(p=>p.fact.cells.filter(c=>entry.before[c]===-1)),N=ctx.N;
        return {title:'一雷一空与 2×2',text:[...pairs.map((p,i)=>`由${source(parents[i].ref)}，${p.map(api.cell).join('、')}一雷一空。`),
          ...claims.map((c,i)=>{
            const l=c.prop.body,t=entry.step.args.tops[i],face=[t,t+1,t+N,t+N+1],edge=pairs.find(p=>p.every(k=>face.includes(k)));
            if(edge)return `看${api.group(face)}：两条对边各有一雷时，由「${noAlternation()}」，两颗雷必须在同一侧。因此${api.implicationText(l)}。`;
            const known=face.filter(k=>entry.before[k]>=0),rest=face.filter(k=>entry.before[k]===-1);
            if(known.length===2&&entry.before[known[0]]===entry.before[known[1]])return `看${api.group(face)}：${known.map(api.cell).join('、')}均${entry.before[known[0]]?'有雷':'为空'}，由「${noAlternation()}」，${rest.map(api.cell).join('、')}至少一格${entry.before[known[0]]?'有雷':'为空'}。结合一雷一空，${api.implicationText(l)}。`;
            return `由${api.group(face)}内已知格的雷空、一雷一空的格对和「${noAlternation()}」，${api.implicationText(l)}。`;
          })]};
      }
      if(op==='implication.corner-exclusion'){
        const {when:a,then:b}=claims[0].prop.body,n=ctx.N,f=parents[0].fact,v=a.val;
        const corners=[Math.floor(a.cell/n)*n+b.cell%n,Math.floor(b.cell/n)*n+a.cell%n];
        const open=corners.filter(c=>entry.before[c]===-1),fixed=corners.filter(c=>entry.before[c]!==-1);
        const charged=f.cells.includes(b.cell)?b.cell:a.cell,kind=v?'雷':'空格';
        const pair=[a.cell,b.cell].map(api.cell).join('、');
        return {title:`${pair}不能同为${kind}`,text:[
          `按「${noAlternation()}」，对角的${pair}若同为${kind}，另外两角至少有一个也是${kind}。`,
          ...(fixed.length?[`${fixed.map(api.cell).join('、')}已知${v?'为空':'有雷'}。`]:[]),
          ...(open.length?[`由${source(parents[0].ref)}，${api.count(f)}。${api.cell(charged)}和${open.map(api.cell).join('、')}都在这组里，不能既让${api.cell(charged)}是${kind}，又在转角放一个${kind}。`]:[])]};
      }
      if(op==='implication.outside-corner')return {title:claims.map(c=>api.implicationText(c.prop.body)).join('；'),text:[
        `按 [O]，${noAlternation()}：一条对角线是两颗雷时，另一条不能是两个空格；雷空互换也一样。`,
        ...claims.map(({prop:p},i)=>{
          const h=entry.step.args.anchors[i],{when:a,then:b}=p.body,blocked=h+a.cell-b.cell;
          return `已知${api.cell(h)}${a.val?'有雷':'为空'}，转角${api.cell(blocked)}${a.val?'为空':'有雷'}，所以${api.implicationText(p.body)}。`;
        })]};
      if(op==='bool.implication-cap'){
        const [cap,...routes]=parents,f=cap.fact;
        return {title:api.conclusionTitle({items:Composition.claimAssignments(claims)}),text:[
          citeRemaining(cap),
          ...claims.map(({prop:p})=>{
            const c=p.body.cell,ends=routes.map(r=>r.prop.body).filter(l=>l.when.cell===c).map(l=>l.then.cell);
            const charged=[...new Set([c,...ends])].filter(x=>f.cells.includes(x)&&entry.before[x]===-1);
            return `由${[...new Set(routes.filter(r=>r.prop.body.when.cell===c).map(r=>source(r.ref)))].join('、')}，${api.cell(c)}有雷需要${api.group(charged)}同时有雷，超过剩余雷位，因此${api.cell(c)}为空。`;
          })]};
      }
      if(op==='count.outside-quota-exit'){
        const exits=claims[0].prop.body.cells,w=Outside.quotaExit(ctx,entry.before,parents[0].fact,exits);
        const p=parents[0],f=remaining(p.fact),outside=f.cells.length-w.inside.length;
        return {title:api.count(w.bound),text:[api.citeCount({source:source(p.ref),fact:f}),
          ...(outside?[`其中只有 ${outside} 格在${api.group(w.inside)}以外，所以${api.count({cells:w.inside,side:'min',value:f.value-outside})}。`]:[]),
          `从这些格沿雷路通到板边，一定经过${api.group(exits)}，因此${api.count(w.bound)}。见${mineExit()}。`]};
      }
      if(op==='count.outside-safe-cut'||op==='count.outside-mine-cut'){
        const w=Outside.cut(ctx,entry.before,op==='count.outside-safe-cut'?'safe':'mine',entry.step.args.region);
        return {title:op==='count.outside-safe-cut'?'[O] 空区出口':'[O] 雷区出口',text:[api.outsideCut({...w,fact:w.bound})]};
      }
      if(entry.step.op==='count.local-layout'){
        const layouts=Composition.localLayouts(entry.step.args.cells,parents.map(p=>p.fact));
        return {title:layouts.length===1?'唯一排法':'局部排法',text:[api.localLayout({cells:entry.step.args.cells,
          sources:parents.map(p=>source(p.ref)),layoutCount:layouts.length,
          items:Composition.claimAssignments(entry.step.claims)})]};
      }
      const step=entry.step,b=step.claims.find(c=>c.prop.theory==='count')?.prop.body;
      return checkedCountText({...entry,step:{kind:b?'bound':'derive',bound:b,rule:{...step.args,type:entry.variant,from:step.premises}},
        assignments:entry.assignments||Composition.claimAssignments(step.claims)},proof,ctx,api,reference,assumedCells,localSources);
    }
    const { step, before, premises: resolved = [], assignments = [] } = entry;
    const rule = step.rule, result = step.bound;
    const parents = resolved.slice(0, [].concat(rule.from || []).length);
    const text = [], assumed = new Set(assumedCells);
    let titleOverride;
    const count = fact => {
      const goal=ctx.target?.cell;
      if(fact.cells.length>1&&fact.cells.includes(goal))
        return `${api.cell(goal)}、${api.group(fact.cells.filter(c=>c!==goal))}${countWords(fact)}`;
      return fact.cells.length?api.count(fact):`空区域的雷数为 ${fact.value}`;
    };
    const source = ref => {
      const local=localSources.get(scopedFactKey({...ref,scope:ref.scope??entry.scope}));
      if(local&&countSourceRef(local))return source(countSourceRef(local));
      if (ref.kind === 'clue') return api.clue(ref.cell);
      if (ref.kind === 'quad') return '[Q] '+api.group(quadCells(ref,ctx.N));
      if (ref.kind === 'triple') return api.line(ref.cells);
      if (ref.kind === 'capacity') return '格数上界';
      if (ref.kind === 'total') return '总雷数';
      return reference(ref);
    };
    const cite = ({ ref, fact }) => {
      const local=localSources.get(scopedFactKey({...ref,scope:ref.scope??entry.scope}));
      const prior=local&&entryCount(local);
      if(prior&&sameCells(prior.cells,fact.cells)&&prior.side===fact.side&&prior.value===fact.value)return;
      if(exactRemainder&&ref.kind==='bound'){
        text.push(`由${source(ref)}，${api.group(fact.cells)}${countWords(fact)}。`);return;
      }
      if(ref.kind==='quad'){
        const square=quadCells(ref,ctx.N),safe=square.filter(c=>before[c]===SAFE),
          mines=square.filter(c=>before[c]===MINE);
        text.push(`按 [Q]，每个 2×2 方块至少有一颗雷。${api.group(square)}是这样的方块。`+
          (safe.length?`其中${api.group(safe)}已知是空。`:'')+
          (mines.length?`其中${api.group(mines)}是已知雷。`:'')+
          (fact.cells.length?`其余未知格${api.group(fact.cells)}${countWords(fact)}。`:''));
        return;
      }
      if(ref.kind==='total'){
        text.push(knownTotalText(proof,before,fact.value));return;
      }
      if (ref.kind === 'clue' && fact.side === 'exact' && fact.cells.length) {
        const mines = ctx.adj[ref.cell].filter(c => before[c] === 1);
        if(fact.cells.length>1&&fact.cells.includes(ctx.target?.cell)){
          text.push(`${api.clue(ref.cell)}读数为 ${ctx.clues.find(c=>c.cell===ref.cell).value}，`+
            (mines.length?`旁边已有${mines.map(api.cell).join('、')}这些雷，`:'')+
            `剩余的${count(fact)}。`);
          return;
        }
        text.push(api.clueDebit({ clue: ref.cell, value: ctx.clues.find(c => c.cell === ref.cell).value,
          known: mines.filter(c => proof.facts[c] === 1),
          assumed: mines.filter(c => proof.facts[c] !== 1 && assumed.has(c)),
          derived: mines.filter(c => proof.facts[c] !== 1 && !assumed.has(c)), unknown: fact.cells }));
      } else text.push(fact.cells.length ? api.citeCount({ source: source(ref), fact }) : `由${source(ref)}，${count(fact)}。`);
    };
    const facts = parents.map(p => p.fact);
    const exactRemainder=step.kind==='bound'&&rule.type==='remainder'&&result.side==='exact'&&
      parents.length>=2&&facts[0]?.side==='exact'&&facts.slice(1).every(p=>p.side==='exact')&&
      [facts[0],...facts.slice(1),result].every(p=>Number.isInteger(p.value)&&p.value>=0&&p.value<=p.cells.length&&
        p.cells.every(c=>before[c]===-1))&&
      (()=>{
        const partition=[...facts.slice(1).flatMap(p=>p.cells),...result.cells],scope=new Set(facts[0].cells);
        return partition.length===scope.size&&new Set(partition).size===partition.length&&partition.every(c=>scope.has(c))&&
          facts[0].value===facts.slice(1).reduce((n,p)=>n+p.value,0)+result.value;
      })();
    const simple=step.kind==='bound'?simpleRemainderInfo(step,facts):null;
    if(simple)return {title:assignments.length?api.conclusionTitle({items:assignments}):count(result),
      text:simpleRemainderText(api,simple,source(parents[0].ref),source(parents[1].ref))};
    const total=step.kind==='bound'?disjointTotalInfo(step,facts):null;
    if(total&&source(parents[0].ref)==='总雷数')
      return {title:assignments.length?api.conclusionTitle({items:assignments}):count(result),text:[
        `${knownTotalText(proof,before,total.whole.value)}${total.groups.map(g=>api.group(g.cells)).join('、')}各至少有一颗雷，且互不重叠。`+
        `这些雷全在这 ${total.groups.length} 组中，所以${result.cells.map(c=>api.cell(c)+'是空').join('、')}。`]};
    if(step.kind==='bound'&&rule.type==='remainder'&&result.side==='exact'&&result.value===1&&parents.length===2&&
      facts[1].value>0&&parents.every(p=>p.ref.kind==='clue'&&ctx.adj[p.ref.cell].every(c=>before[c]!==1)))
      return {title:count(result),text:[api.deductCount({source:source(parents[0].ref),partSource:source(parents[1].ref),
        whole:facts[0],parts:[facts[1]],result})]};
    if(step.kind==='bound'&&rule.type==='project'&&result.side==='min'&&result.value>0&&parents.length===1)
      return {title:count(result),text:[api.projectCount({source:source(parents[0].ref),whole:facts[0],result})]};
    if(step.kind==='bound'&&rule.type==='remainder'&&result.side==='min'&&parents.length===2&&
      parents.every(p=>p.ref.kind==='clue'))return {title:count(result),text:[api.deductCount({
        source:source(parents[0].ref),capSource:source(parents[1].ref),whole:facts[0],parts:facts.slice(1),result})]};
    if(step.kind==='bound'&&rule.type==='remainder'&&result.side==='min'&&result.cells.length<=3&&parents[0]?.ref.kind==='clue')
      return {title:count(result),text:[api.deductCount({source:source(parents[0].ref),whole:facts[0],parts:facts.slice(1),result,
        compact:true,reasons:parents.slice(1).map(p=>source(p.ref))})]};
    const formulaCover=step.kind==='bound'&&rule.type==='source-cover'&&!!rule.replacements?.length;
    if(!['triple-unit','triple-batch'].includes(rule.type)&&!formulaCover)parents.forEach(cite);
    if (step.kind === 'bound') {
      if (rule.type === 'sum') text.push(api.addBounds({ parts: facts, result, formula: true }));
      else if(rule.type==='project')text.push(`因此，${count(result)}。`);
      else if (rule.type === 'remainder') {
        if(exactRemainder){
          const parts=parents.slice(1).map(p=>api.group(p.fact.cells)).join('、'),rest=api.group(result.cells);
          text.push(`${parents.length>2?'上述子区域互不重叠；':''}去掉${parts}，只剩下${rest}这 ${result.cells.length} 格，`+
            `所以${rest}${countWords(result)}。`);
        }else text.push(total
          ? `${total.groups.map(g=>api.group(g.cells)).join('、')}互不重叠，各至少有一颗雷；`+
            `这 ${total.groups.length} 组已经需要 ${total.whole.value} 颗不同的雷。`+
            `这里${total.whole.side==='max'?'至多':'恰好'}有 ${total.whole.value} 颗雷，所以${count(result)}。`
          : `从整体中扣除上述子区域，得到${count(result)}。`);
      }
      else if (rule.type === 'reduce-known') {
        const known = facts[0].cells.filter(c => before[c] === 1);
        const empty = facts[0].cells.filter(c => before[c] === 0);
        text.push(`${known.length ? '扣除已确定的雷' + api.group(known) + '，' : ''}` +
          `${empty.length ? '移除已确定的空格' + api.group(empty) + '，' : ''}得到${count(result)}。`);
      } else if (rule.type === 'tight') text.push(`同一区域的上下界相同，因此${count(result)}。`);
      else if (rule.type === 'partition-tight') {
        text.push(`各分区互不重叠且完整覆盖${api.group(facts[0].cells)}；各分区上界之和等于整体雷数 ${facts[0].value}，` +
          `所以每部分都达到其上界，${count(result)}。`);
      } else if (rule.type === 'intersection') {
        if (rule.via === 'exclusive') {
          const single=result.side==='min'?exclusiveSingleTarget(facts,result):null;
          if(single){
            const target=api.cell(single.target);
            text.push(`这几组各要一颗雷；独有格${api.group(single.exclusive)}最多只有 ${single.cap.value} 颗雷，`+
              `给不齐这 ${single.k} 组，剩下必须落在唯一共有格${target}，所以${target}是雷。`);
          }else text.push(...(result.side === 'min'
            ? api.sharedDeficit({ groups: facts.slice(0, -1), cap: facts.at(-1), result })
            : [api.sharedUpper({ caps: facts.slice(0, -1), floor: facts.at(-1), result })]));
        }
        else text.push(`两区域相加会重复计入交集；扣除并集上界，得到${count(result)}。`);
      } else if (rule.type === 'clique') text.push(`区域内任意两格都不能同时有雷，因此${count(result)}。`);
      else if (rule.type === 'source-cover') {
        const weights = new Map();
        facts.forEach((p, index) => {
          const terms = new Map(p.cells.map(c => [c, 1]));
          for (const replacement of (rule.replacements || []).filter(x => x.index === index)) {
            terms.delete(replacement.high);
            terms.set(replacement.low, (terms.get(replacement.low) || 0) + 1);
          }
          for (const [cell, weight] of terms) weights.set(cell, (weights.get(cell) || 0) + weight);
        });
        if(formulaCover){
          const cellsExpr=cells=>api.plus(cells);
          const op=f=>f.side==='exact'?'=':f.side==='max'?'≤':'≥';
          const equation=api.equations();
          const capEqs=facts.map((p,i)=>equation.add(`由${source(parents[i].ref)}：`,`${cellsExpr(p.cells)} ≤ ${p.value}`));
          let extra=parents.length;
          const relationEqs=[];
          for(const rep of rule.replacements||[]){
            const lowPairs=[].concat(rep.comparison?.lower||[]).map(()=>resolved[extra++]);
            const upPairs=[].concat(rep.comparison?.upper||[]).map(()=>resolved[extra++]);
            const lowEqs=lowPairs.map(p=>equation.add(`由${source(p.ref)}：`,`${cellsExpr(p.fact.cells)} ${op(p.fact)} ${p.fact.value}`));
            const upEqs=upPairs.map(p=>equation.add(`由${source(p.ref)}：`,`${cellsExpr(p.fact.cells)} ${op(p.fact)} ${p.fact.value}`));
            relationEqs.push(equation.add(`由 ${equation.refs(lowEqs)} − ${equation.refs(upEqs)} 式：`,`${api.cell(rep.high)} ≥ ${api.cell(rep.low)}`));
          }
          const budget=facts.reduce((n,p)=>n+p.value,0);
          const expr=[...weights].map(([cell,w])=>w>1?`${w} × ${api.cell(cell)}`:api.cell(cell)).join(' + ');
          const originalExpr=facts.map(p=>api.plus(p.cells)).join(' + ');
          const subFormula=rule.replacements?.length
            ?`${expr} ≤ ${originalExpr} ≤ ${budget}`
            :`${expr} ≤ ${budget}`;
          const subEq=equation.add(`由 ${equation.refs([...capEqs,...relationEqs])} 式：`,subFormula);
          const allUnit=[...weights.values()].every(w=>w===1);
          const sortedWeights=[...weights.values()].sort((a,b)=>a-b);
          const neededForNext=sortedWeights.slice(0,result.value+1).reduce((n,w)=>n+w,0);
          const capacityReason=result.value<sortedWeights.length
            ?`每格只能为0或1；要放入 ${result.value+1} 颗雷，至少占用计入次数最少的 ${result.value+1} 格，共 ${neededForNext} 个名额，超过 ${budget}。`
            :`每格只能为0或1，共 ${sortedWeights.length} 格，至多容纳这么多颗雷。`;
          const conclusion=allUnit
            ?`由 ${equation.ref(subEq)} 式：${expr} ≤ ${budget}，即${count(result)}。`
            :`由 ${equation.ref(subEq)} 式：${expr} ≤ ${budget}。${capacityReason}因此${count(result)}。`;
          text.push(equation.render(conclusion));
        } else {
          const multiplicities = [...new Set(weights.values())];
          if (multiplicities.length === 1 && !rule.replacements?.length) {
            const budget = facts.reduce((n, p) => n + p.value, 0), multiplicity = multiplicities[0];
            text.push(api.combineUniform({ parts: facts, result }));
            text.push(api.integerUpper({ cells: result.cells, budget, multiplicity, value: result.value }));
          } else {
            const groups = multiplicities.sort((a, b) => a - b).map(k => `${api.group([...weights].filter(([, v]) => v === k).map(([c]) => c))}各计入 ${k} 次`);
            text.push(`相加后${groups.join('，')}，总预算为 ${facts.reduce((n, p) => n + p.value, 0)}；` +
              `按最少计入次数计算可容纳的雷数，得到${count(result)}。`);
          }
        }
      } else if (rule.type === 'count.snake-block-max3') {
        const cells = result.cells;
        const knownCells = cells.filter(cell => before[cell] === 1);
        const flags = knownCells.filter(cell => proof.facts?.[cell] === 1).length;
        const derived = knownCells.length - flags;
        const safe = cells.filter(cell => before[cell] === 0).length;
        const unknown = cells.filter(cell => before[cell] === -1);
        const upper = Math.min(unknown.length, 3 - knownCells.length);
        return {
          title: `${api.group(cells)}至多 3 颗雷`,
          text: [
            '按 [S]，雷连成一条路径，不能闭圈；2×2 的四条边围成一圈，所以四格中至少有一格空。',
            ...(knownCells.length ? [flags && derived
              ? `其中已有 ${flags} 面旗和 ${derived} 颗此前推出的雷，都是已知雷，不是空。`
              : flags ? `其中已有 ${flags} 面旗，旗是已知雷，不是空。`
                : `其中已有 ${derived} 颗此前推出的雷，是已知雷，不是空。`] : []),
            ...(safe ? [`另有 ${safe} 格已知安全，安全格不是雷。`] : []),
            ...(unknown.length ? [`余下 ${unknown.length} 个未知格中至多 ${upper} 颗雷。`] : []),
            `通用原因见${api.wiki('s-block-three', '任意 2×2 至多三颗雷')}。`,
          ],
        };
      } else if (['joint-cap','implication-cap'].includes(rule.type))text.push(...legacyCapText(step,before,ctx,api).text);
      else if (rule.type !== 'source') throw new Error('尚未支持的计数图卡：' + rule.type);
      return { title: assignments.length?api.conclusionTitle({items:assignments}):count(result), text };
    }
    if (rule.type === 'count-fill' || rule.type === 'case-count-unit') {
      const fact = facts[0], conditions = fact.cells.filter(c => before[c] !== -1).map(cell => ({ cell, val: before[cell] }));
      if (fact.side === 'exact') text.push(api.countForces({ fact, conditions, items: assignments }));
      else {
        const mines = conditions.filter(c => c.val === 1).length;
        const left = fact.cells.length - conditions.length;
        if (conditions.length) text.push(api.concludeCells({ items: conditions, prefix: '其中已确定' }));
        if(mines)text.push(`扣除 ${mines} 颗已确定的雷，剩余 ${left} 格${fact.side === 'max' ? '至多' : '至少'}有 ${fact.value - mines} 颗雷。`);
      }
    } else if (rule.type === 'clue-unit') {
      const clueCell = rule.clue?.cell ?? rule.cell;
      const clue = ctx.clues.find(c => c.cell === clueCell);
      const mines = ctx.adj[clueCell].filter(c => before[c] === 1);
      const unknown = ctx.adj[clueCell].filter(c => before[c] === -1);
      const earlierSafe = ctx.adj[clueCell].filter(c => before[c] === 0 && proof.facts[c] === -1);
      if (earlierSafe.length)
        text.push(`此前已推出${earlierSafe.length === 1 ? api.letter(earlierSafe[0]) : api.group(earlierSafe)}${earlierSafe.length === 1 ? '为空' : '全为空'}。`);
      text.push(api.clueDebit({ clue: clueCell, value: clue.value, known: mines.filter(c => proof.facts[c] === 1),
        assumed: mines.filter(c => proof.facts[c] !== 1 && assumed.has(c)),
        derived: mines.filter(c => proof.facts[c] !== 1 && !assumed.has(c)),
        unknown, items: assignments }));
      if (assignments.length === 1 && unknown.length === 1) {
        const item = assignments[0], name = api.letter(item.cell);
        titleOverride = `${name}${item.val ? '是雷' : '为空'}`;
        text.push(`${api.clue(clueCell)}周围其余格都已确定，未定格只剩${name}；${item.val ? `还需要的这一颗雷只能在${name}，所以${name}是雷` : `需要的雷已经齐了，所以${name}为空`}。`);
      }
    } else if (rule.type === 'triple-unit' || rule.type === 'triple-batch') {
      const links = rule.type === 'triple-unit' ? [{ cells: rule.cells, cell: assignments[0].cell }] : rule.links;
      for (const link of links) text.push(api.tripleEmpty({ line: link.cells,
        mines: link.cells.filter(c => before[c] === 1), empty: link.cell,
        known: link.cells.filter(c => proof.facts[c] === 1) }));
    } else if (['domino-partner-mine', 'domino-partner-safe', 'domino-run-cap',
      'domino-no-partner-safe', 'domino-shared-partner-safe', 'domino-reverse-shared-partner-safe', 'domino-path-shield-safe', 'domino-run-two-seal-safe', 'domino-corner-support-safe', 'domino-pair-clue-cap', 'domino-partner-set-cap', 'domino-unique-exit-mine',
      'domino-partner-subset-safe', 'domino-residual-run-fill',
      'domino-elbow-anchor', 'domino-l-corner-safe', 'domino-channel-mine', 'domino-l-spill-safe',
      'domino-run-spill-safe', 'domino-chain-saturation', 'domino-partner-quota-fill',
      'domino-quota-overflow', 'domino-partner-cap-mine'].includes(rule.type)) {
      const cardText = dominoCardText(api, rule);
      titleOverride = cardText.title;
      text.push(...(Array.isArray(cardText.text) ? cardText.text : [cardText.text]));
    } else throw new Error('尚未支持的推导图卡：' + rule.type);
    return { title: titleOverride || api.conclusionTitle({ items: assignments }), text };
  }

  const scopedFactKey = ref => JSON.stringify([ref.scope, ref.kind||'prop', ref.id]);
  const traceAssignments = entry => entry.after.flatMap((val, cell) =>
    val !== entry.before[cell] ? [{ cell, val }] : []);

  function treeCountPlan(trace) {
    const nodes = [], plan = new Map();
    const visit = node => {
      nodes.push(node);
      node.steps.forEach(entry => entry.children.forEach(child => visit(child.trace)));
      (node.children || []).forEach(child => visit(child.trace));
    };
    visit(trace);
    const byScope = new Map(nodes.map(node => [node.scope, node]));
    for (const record of Certificate.planProofCards(trace)) {
      if (record.type !== 'step') continue;
      const node = byScope.get(record.scope), entry = node.steps[record.index];
      const segment = (record.segment || [record.step]).map(step => step.kind === 'bound'
        ? node.steps.find(item => item.step.kind === step.kind && item.step.id === step.id) : step.kind==='operator'?
          node.steps.find(item=>item.step.op===step.op&&item.step.claims?.[0]?.id===step.claims?.[0]?.id):entry);
      if (segment.some(item => !item)) throw new Error('共享图卡计划引用了不存在的生产步骤');
      for (const item of segment) plan.set(item, { hidden: item !== entry, steps: segment });
    }
    return plan;
  }

  function checkedTreeCards(proof, trace, countPlan, firstNumber = 1, inheritedAssumptions = []) {
    const ctx = { ...proof, adj: Core.buildAdj(proof.N) }, writer = View.createProofWriter(ctx);
    const descriptors = [], owners = new Map(), facts = new Map();
    let number = firstNumber;
    const add = (node, role, before, conclusions, assumed, label, describe) => {
      const headingLabel = role === 'assumption' ? '假设' : role === 'cases' ? '分支' : role === 'conflict' ? '矛盾' : '结论';
      const descriptor = { node, role, before, conclusions, assumed: assumed.slice(), label,
        headingLabel, describe,
        number: number++ };
      descriptors.push(descriptor);
      return descriptor;
    };
    const bind = (entry, descriptor) => {
      for (const fact of entry.facts || []) {
        const key = scopedFactKey({ ...fact, scope: fact.scope ?? entry.scope });
        owners.set(key, descriptor); facts.set(key, fact.kind==='prop'?fact.content.body:fact.content || fact.bound);
      }
    };
    const reference = (ref, descriptor) => {
      const owner = owners.get(scopedFactKey({ ...ref, scope: ref.scope ?? descriptor.node.scope }));
      if (!owner) throw new Error('图卡引用没有可见的生产者：' + scopedFactKey(ref));
      const role = owner.headingLabel || '结论';
      if (owner === descriptor) return role === '假设' ? '本卡前述假设' : '本卡前述结论';
      if (owner.number >= descriptor.number) throw new Error('图卡引用不是此前建立的事实');
      return `<button type="button" class="proof-ref" data-proof-ref="${owner.number}" aria-label="跳转到${escHtml(role)} ${owner.number}">${escHtml(role)} ${owner.number}</button>`;
    };
    const conflictText = (node, api, descriptor) => {
      const cf = node.finish.conflict, before = node.after;
      if(cf.type==='outside-conflict'){
        let w=Outside.cut(ctx,before,cf.kind,cf.region);
        if(w?.kind==='safe'&&w.conflict){
          // Compare only the two components of the certified witnesses. Unknown
          // cells remain traversable; only established mines can seal a region.
          const parts=Outside.components(Outside.geometry(ctx.N),c=>before[c]!==1)
            .filter(cs=>cs.includes(w.anchor)||cs.includes(w.other))
            .sort((a,b)=>a.length-b.length||a[0]-b[0]);
          if(parts.length===2){
            const cs=parts[0],swapped=cs.includes(w.other),small=Outside.cut(ctx,before,'safe',cs);
            if(small?.conflict)w={...small,anchor:swapped?w.other:w.anchor,other:swapped?w.anchor:w.other};
          }
        }
        return api.outsideCut({...w,conflict:true});
      }
      const ref = cf.from || cf.ref || (cf.kind === 'bound' ? { ...cf, scope: node.scope } : null);
      if (cf.type === 'assume-conflict') return `假设${api.cell(cf.cell)}${cf.val ? '有雷' : '为空'}，` +
        `与此前已确定该格${cf.actual ? '有雷' : '为空'}矛盾。`;
      if (cf.type === 'triple-conflict' || cf.kind === 'triple') return api.tripleConflict({ line: cf.cells, mines: cf.cells });
      if (cf.type === 'clue-conflict' || cf.kind === 'clue') {
        const cell = cf.clue?.cell ?? cf.cell;
        return api.clueConflict({ clue: cell, value: ctx.clues.find(c => c.cell === cell).value,
          mines: ctx.adj[cell].filter(c => before[c] === 1), unknown: ctx.adj[cell].filter(c => before[c] === -1) });
      }
      if (ref?.kind === 'bound'||ref?.kind==='prop') {
        const fact = facts.get(scopedFactKey({ ...ref, scope: ref.scope ?? node.scope }));
        if (!fact) throw new Error('矛盾引用的事实没有已校验来源');
        return `由${reference(ref, descriptor)}，` + api.boundCountConflict({ fact,
          mines: fact.cells.filter(c => before[c] === 1), unknown: fact.cells.filter(c => before[c] === -1) });
      }
      if (cf.type === 'bound-pair-conflict') {
        const read = ref => facts.get(scopedFactKey({...ref,scope:ref.scope??node.scope})) ||
          Count.read({...ref,side:ref.side||'exact'},ctx,before,new Map());
        const source = ref => ref.kind==='total'?'总雷数':ref.kind==='clue'?api.clue(ref.cell):
          ref.kind==='triple'?api.line(ref.cells):ref.kind==='capacity'?'格数上界':reference(ref,descriptor);
        const lower = read(cf.lower), upper = read(cf.upper);
        if (!lower || !upper) throw new Error('计数上下界矛盾缺少已校验来源');
        if(cf.lower.kind==='total')return `全盘总雷数为 ${ctx.total}，已有 ${before.filter(v=>v===1).length} 颗雷，剩余格还需要 ${cf.low} 颗雷。`+
          `由${source(cf.upper)}，这些格至多容纳 ${cf.high} 颗雷；下界 ${cf.low} 超过上界 ${cf.high}，矛盾。`;
        return `由${source(cf.lower)}与${source(cf.upper)}，${api.count(lower)}、${api.count(upper)}，` +
          `扣除已确定的雷后，下界 ${cf.low} 超过上界 ${cf.high}，矛盾。`;
      }
      throw new Error('尚未支持的树形矛盾图卡：' + cf.type);
    };
    const conflictTitle = (node, api, descriptor) => {
      const cf = node.finish.conflict, before = node.after;
      if (cf.type === 'clue-conflict' || cf.kind === 'clue') {
        const cell = cf.clue?.cell ?? cf.cell;
        const value = ctx.clues.find(c => c.cell === cell).value;
        const mines = ctx.adj[cell].filter(c => before[c] === 1).length;
        const unknown = ctx.adj[cell].filter(c => before[c] === -1).length;
        return mines > value
          ? `${api.clue(cell)}周围已有 ${mines} 颗雷，超过读数 ${value}`
          : `${api.clue(cell)}需要 ${value} 颗雷，但周围最多只有 ${mines + unknown} 颗`;
      }
      if (cf.type === 'assume-conflict') {
        return `假设${api.cell(cf.cell)}${cf.val ? '有雷' : '为空'}，但此前已确定该格${cf.actual ? '有雷' : '为空'}`;
      }
      if (cf.type === 'bound-pair-conflict') {
        return `扣除已确定的雷后，下界 ${cf.low} 超过上界 ${cf.high}`;
      }
      return conflictText(node, api, descriptor).replace(/[。.]$/u, '');
    };
    const splitCells = split => split.type === 'cell' ? [split.cell] : split.cells;
    const caseConditionTitle = (split, children, api) => {
      const traces = (children || []).map(child => child?.trace).filter(Boolean);
      if (split.type === 'cell') {
        const values = [];
        for (const trace of traces) for (const a of trace.assumptions || []) {
          if (a?.kind === 'cell' && a.cell === split.cell && (a.val === 0 || a.val === 1) && !values.includes(a.val))
            values.push(a.val);
        }
        values.sort((a, b) => a - b);
        const listed = values.length ? values : [0, 1];
        return `${api.cell(split.cell)}${listed.map(v => v ? '有雷' : '为空').join('或')}`;
      }
      const cells = splitCells(split), values = [], branches = [];
      let completeAssignments = traces.length > 0;
      for (const trace of traces) {
        const assigned = new Map();
        for (const a of trace.assumptions || []) {
          if (a?.kind === 'cell' && cells.includes(a.cell) && (a.val === 0 || a.val === 1))
            assigned.set(a.cell, a.val);
          if (a?.kind === 'count' && Array.isArray(a.cells) && a.cells.length === cells.length &&
              cells.every(cell => a.cells.includes(cell)) && Number.isInteger(a.value) && !values.includes(a.value))
            values.push(a.value);
        }
        const ordered = cells.filter(cell => assigned.has(cell));
        if (!ordered.length) { completeAssignments = false; continue; }
        if (ordered.length !== cells.length) completeAssignments = false;
        branches.push(ordered.map(cell => ({ cell, val: assigned.get(cell) })));
      }
      if (branches.length) {
        if (completeAssignments && Number.isInteger(split.count) &&
            branches.every(branch => branch.length === cells.length &&
              branch.filter(item => item.val === 1).length === split.count)) {
          if (split.count === 0) return `${api.group(cells)}全为空`;
          const mines = [];
          for (const branch of branches) {
            const phrase = branch.filter(item => item.val === 1).map(item => api.cell(item.cell)).join('、') + '有雷';
            if (!mines.includes(phrase)) mines.push(phrase);
          }
          return `${api.group(cells)}恰有 ${split.count} 颗雷：${mines.join('或')}`;
        }
        return branches.map(branch => branch.map(({ cell, val }) => `${api.cell(cell)}${val ? '有雷' : '为空'}`).join('、')).join('或');
      }
      values.sort((a, b) => a - b);
      if (values.length) return `${api.group(cells)}有 ${values.join('、')} 颗雷`;
      if (Number.isInteger(split.count)) return `${api.group(cells)}恰有 ${split.count} 颗雷`;
      return `${api.group(cells)}内各格雷空`;
    };
    const walk = (node, inherited, label) => {
      const assumed = [...new Set([...inherited, ...node.assumptions.flatMap(a => a.kind === 'cell' ? [a.cell] : a.cells||[])])];
      if (node.assumptions.length) {
        const cells = node.assumptions.filter(a => a.kind === 'cell');
        const descriptor = add(node, 'assumption', node.before,
          cells.filter(a => node.before[a.cell] === -1).map(a => ({ cell: a.cell, val: a.val })), assumed, label, api => ({
            title: [
              ...cells.map(a => `${api.cell(a.cell)}${a.val ? '有雷' : '为空'}`),
              ...node.assumptions.filter(a => a.kind === 'count').map(a => `${api.group(a.cells)}` +
                `${a.side === 'max' ? '至多' : a.side === 'min' ? '至少' : '恰有'} ${a.value} 颗雷`),
            ].join('；') || api.assumeCells({ items: cells }).replace(/^若/, '').replace(/：$/, '') ||
              '分支假设条件',
            text: [cells.length ? api.assumeCells({ items: cells }) : '',
              ...node.assumptions.filter(a => a.kind === 'count').map(a => `${api.count({ cells: a.cells, side: a.side||'exact', value: a.value })}时：`)].filter(Boolean)
          }));
        for (const [index,a] of node.assumptions.filter(a => a.kind === 'count').entries()) {
          const key = scopedFactKey({ scope: node.scope, kind: 'bound', id: index+1 });
          owners.set(key, descriptor); facts.set(key, { cells: a.cells, side: a.side||'exact', value: a.value });
        }
      }
      for (const entry of node.steps) {
        const { step } = entry;
        if(step.op==='refute'){
          const prop=step.claims[0].prop,isCount=prop.theory==='count',name=isCount?'计数引理':prop.theory==='implication'?'条件引理':'引理',lemmaLabel=[label,`${name} ${entry.index+1}`].filter(Boolean).join(' · ');
          const describe=api=>isCount?api.count(prop.body):prop.theory==='implication'?api.implicationText(prop.body):
            `${api.cell(prop.body.cell)}${prop.body.val?'有雷':'为空'}`;
          add(node,'lemma',entry.before,[],assumed,lemmaLabel,api=>({title:name,text:`证明${describe(api)}，在子证明中排除其所有相反情况。`}));
          entry.children.forEach(child=>walk(child.trace,assumed,lemmaLabel));
          const descriptor=add(node,'lemma-end',entry.before,traceAssignments(entry),assumed,lemmaLabel,api=>({title:name+'得证',text:`相反情况均产生矛盾，因此${describe(api)}。`}));
          bind(entry,descriptor);continue;
        }
        if(step.rule?.type==='count-refutation'){
          const lemmaLabel=[label,`计数引理 ${entry.index+1}`].filter(Boolean).join(' · ');
          add(node,'lemma',entry.before,[],assumed,lemmaLabel,api=>({title:'计数引理',text:`证明${api.count(step.bound)}，反设其互补雷数界限，并在子证明中排除。`}));
          walk(entry.children[0].trace,assumed,lemmaLabel);
          const descriptor=add(node,'lemma-end',entry.before,[],assumed,lemmaLabel,api=>({title:'计数引理得证',text:`上述反设产生矛盾，因此${api.count(step.bound)}。`}));
          bind(entry,descriptor);continue;
        }
        if (step.kind === 'lemma') {
          const lemmaLabel = [label, `引理 ${entry.index + 1}`].filter(Boolean).join(' · ');
          add(node, 'lemma', entry.before, [], assumed, lemmaLabel, api => ({ title: '引理',
            text: `证明${api.cell(step.cell)}${step.val ? '有雷' : '为空'}：反设其取相反值，并在子证明中排除该假设。` }));
          walk(entry.children[0].trace, assumed, lemmaLabel);
          add(node, 'lemma-end', entry.before, traceAssignments(entry), assumed, lemmaLabel, api => ({ title: '引理得证',
            text: api.concludeCells({ items: [{ cell: step.cell, val: step.val }], prefix: '上述反设已被反驳，因此' }) }));
          continue;
        }
        if (entry.children?.length) {
          const p=step.args?.split,split=p?(p.theory==='bool'?{type:'cell',cell:p.body.cell}:{type:'group',cells:p.body.cells}):step.rule.split || (step.rule.type === 'cell-count-cases'
            ? { type: 'cell', cell: step.rule.shared[0] } : { type: 'group', cells: step.rule.shared });
          const items=traceAssignments(entry),bad=entry.children.filter(c=>c.status==='refuted'),
            trivial=entry.children.find(c=>c.status!=='refuted'&&!c.trace.steps.length);
          if(split.type==='cell'&&entry.children.length===2&&bad.length===1&&trivial&&items.length===1&&
            items[0].cell===split.cell&&trivial.trace.assumptions.some(a=>a.kind==='cell'&&a.cell===split.cell&&a.val===items[0].val)&&
            !(step.claims||[]).some(c=>c.prop.theory!=='bool')){
            walk(bad[0].trace,assumed,label);
            const result=add(node,'cases-end',entry.before,items,assumed,label,api=>({title:api.conclusionTitle({items}),
              text:api.concludeCells({items,prefix:'因此'})}));
            bind(entry,result);continue;
          }
          add(node, 'cases', entry.before, [], assumed, label, api => ({ title: caseConditionTitle(split, entry.children, api),
            text: `${api.group(splitCells(split))}的所有可能情况逐一分类讨论。` }));
          entry.children.forEach((child, i) => walk(child.trace, assumed, [label, `情况 ${i + 1}`].filter(Boolean).join(' · ')));
          const descriptor=add(node, 'cases-end', entry.before, traceAssignments(entry), assumed, label, api => {
            const items=traceAssignments(entry);
            return { title: items.length ? api.conclusionTitle({items}) : '所有分支假设均推出同一结论',
            text: [api.mergeCases({ cells: splitCells(split), single: split.type === 'cell',
              excluded: entry.children.filter(c => c.status === 'refuted').length }),... (step.claims||[]).filter(c=>c.prop.theory==='count').map(c=>api.count(c.prop.body)),
              ...(items.length?[api.concludeCells({ items })]:[])] };
          });
          bind(entry,descriptor);
          continue;
        }
        const planned = countPlan.get(entry);
        if (planned?.hidden) continue;
        const segment = planned?.steps || [entry];
        const descriptor = add(node, 'step', segment[0].before, traceAssignments(entry), assumed, label, api => {
          if(segment.length>=2&&(step.op==='count.fill'||['count-fill','case-count-unit'].includes(step.rule?.type))){
            const first=segment[0],title=api.conclusionTitle({items:traceAssignments(entry)});
            if(first.step.op==='count.remainder'&&first.premises.length===2){
              const [whole,part]=first.premises,src=p=>p.ref.kind==='clue'?api.clue(p.ref.cell):
                p.ref.kind==='total'?'总雷数':p.ref.kind==='triple'?api.line(p.ref.cells):
                p.ref.kind==='capacity'?'格数上界':reference(p.ref,descriptor);
              const text=[`由${src(whole)}，${api.count(whole.fact)}。`,`由${src(part)}，${api.count(part.fact)}。`];
              text.push(traceAssignments(entry)[0].val?'其余位置必须全部有雷。':'这些雷位已被占满。');
              return {title,text};
            }
            return {title,text:segment.slice(0,-1).flatMap(item=>checkedCountText({...item,assignments:traceAssignments(item)},proof,ctx,api,r=>reference(r,descriptor),assumed).text)};
          }
          const localSources=new Map(),remember=item=>{
            if(countSourceRef(item))for(const fact of item.facts||[])
              localSources.set(scopedFactKey({...fact,scope:fact.scope??item.scope}),item);
          };
          const last=segment.at(-1),lastFacts=last.premises.map(p=>p.fact),
            lastStep=last.step.kind==='operator'?{...last.step,bound:entryCount(last),rule:{type:last.variant}}:last.step,
            simple=simpleRemainderInfo(lastStep,lastFacts),
            wholeRef=last.premises[0]?.ref,
            wholeSource=wholeRef&&segment.slice(0,-1).find(item=>(item.facts||[]).some(fact=>
              scopedFactKey({...fact,scope:fact.scope??item.scope})===
              scopedFactKey({...wholeRef,scope:wholeRef.scope??last.scope}))),
            total=(wholeRef?.kind==='total'||wholeSource&&countSourceRef(wholeSource)?.kind==='total')&&
              disjointTotalInfo(lastStep,lastFacts),
            sourcesOnly=segment.slice(0,-1).every(item=>countSourceRef(item));
          if(sourcesOnly&&(simple||total))segment.slice(0,-1).forEach(remember);
          const content = segment.flatMap(item=>{
            if(sourcesOnly&&item!==last&&countSourceRef(item)&&
              (simple||total&&countSourceRef(item).kind==='total'))return [];
            const result=checkedCountText({ ...item, assignments: traceAssignments(item) }, proof, ctx, api,
              ref => reference(ref, descriptor), assumed,localSources);
            remember(item);return [result];
          });
          return { title: content.at(-1).title, text: content.flatMap(c => c.text) };
        });
        descriptor.entries=segment;
        segment.forEach(item => bind(item, descriptor));
      }
      if (node.finish.type === 'conflict') {
        const descriptor = add(node, 'conflict', node.after, [], assumed, label, api => {
          const text = conflictText(node, api, descriptor);
          return { title: conflictTitle(node, api, descriptor), text };
        });
      } else if (node.finish.type === 'cases-refuted') {
        const split = node.finish.split;
        add(node, 'cases', node.after, [], assumed, label, api => ({ title: caseConditionTitle(split, node.children, api),
          text: `${api.group(splitCells(split))}的所有可能情况逐一反驳。` }));
        node.children.forEach((child, i) => walk(child.trace, assumed, [label, `情况 ${i + 1}`].filter(Boolean).join(' · ')));
        add(node, 'cases-refuted', node.after, [], assumed, label, api => ({ title: '所有分支假设均不成立',
          text: `${api.group(splitCells(split))}的全部情况均产生真实矛盾，因此当前分支不可能成立。` }));
      }
    };
    walk(trace, inheritedAssumptions, '');
    // Keep the separator and the disjoint count groups fixed across a short
    // direct connectivity proof. The figure caption references each complete
    // group, so the writer uses the same reservations on every card.
    const reserved=[];
    if(proof.mode==='direct'&&trace.steps.every(entry=>!entry.children?.length)){
      const separator=trace.steps.find(entry=>entry.step.op==='count.conn-separator');
      const cut=separator&&connSeparatorCut(separator.step.claims,separator.before);
      if(cut?.cells.length>1){
        reserved.push({cells:cut.cells.slice(),color:'blue'});
        const occupied=new Set(cut.cells),colors=['orange','violet','mint','rose','gold'];
        const candidates=[
          ...trace.steps.filter(entry=>entry.index>separator.index&&entry.step.kind==='bound'&&entry.step.rule?.type==='remainder'),
          ...trace.steps.filter(entry=>entry.step.kind==='bound'&&entry.step.rule?.type==='source'&&entry.step.rule.from?.some(ref=>ref.kind==='clue')),
        ];
        for(const entry of candidates){
          const group=entry.step.bound?.cells?.filter(cell=>cell!==proof.target.cell);
          if(!Array.isArray(group)||group.length<2||group.some(cell=>occupied.has(cell)))continue;
          reserved.push({cells:group.slice(),color:colors[reserved.length-1]||'indigo'});
          group.forEach(cell=>occupied.add(cell));
        }
      }
    }
    const cards = descriptors.map(descriptor => {
      const colorEntry=descriptor.entries?.length===1?descriptor.entries[0]:null,
        color=colorEntry&&ColorDifferenceView.handles(colorEntry.step.op)
          ?ColorDifferenceView.card(proof,colorEntry,{number:descriptor.number,writer}):null;
      let finish=null;
      if(proof.cancellation&&colorEntry?.step.op==='bool.unique-intersection'){
        for(const balanceEntry of descriptor.node.steps.filter(entry=>
          entry.index<colorEntry.index&&entry.step.op==='n.color-balance').reverse()){
          finish=ColorDifferenceView.finishCard(proof,colorEntry,
            {number:descriptor.number,writer,balanceEntry,reference:ref=>reference(ref,descriptor)});
          if(finish)break;
        }
      }
      const cross=colorEntry&&CrossCountView.handles(colorEntry.step.op)?CrossCountView.card(proof,colorEntry,{number:descriptor.number,writer}):null;
      const eye=colorEntry&&EyeExtremeView?.handles(colorEntry.step.op)?EyeExtremeView.card(proof,colorEntry,{number:descriptor.number,writer}):null;
      const prefix=colorEntry&&EyePrefixView?.handles(colorEntry.step.op)?EyePrefixView.card(proof,colorEntry,{number:descriptor.number,writer}):null;
      const wall2=colorEntry&&Wall2SimpleView?.handles(colorEntry.step.op)?Wall2SimpleView.card(proof,colorEntry,{number:descriptor.number,writer}):null;
      const snake=colorEntry&&SnakeLocalView?.handles(colorEntry.step.op)?SnakeLocalView.card(proof,colorEntry,{number:descriptor.number,writer}):null;
      const domino=colorEntry&&DominoPartnerCoverView?.handles(colorEntry.step.op)?
        DominoPartnerCoverView.card(proof,colorEntry,{number:descriptor.number,writer,reference:ref=>reference(ref,descriptor)}):null;
      const partnerExclusion=colorEntry&&DominoPartnerExclusionView?.handles(colorEntry.step.op)?
        DominoPartnerExclusionView.card(proof,colorEntry,{number:descriptor.number,writer,reference:ref=>reference(ref,descriptor)}):null;
      const mineContact=colorEntry&&DominoKnownMineContactView?.handles(colorEntry.step.op)?
        DominoKnownMineContactView.card(proof,colorEntry,{number:descriptor.number,writer}):null;
      const partnerExistence=colorEntry&&DominoPartnerExistenceView?.handles(colorEntry.step.op)?
        DominoPartnerExistenceView.card(proof,colorEntry,{number:descriptor.number,writer,reference:ref=>reference(ref,descriptor)}):null;
      const outside=colorEntry&&OutsideNeighborCoverView?.handles(colorEntry.step.op)?
        OutsideNeighborCoverView.card(proof,colorEntry,{number:descriptor.number,writer,reference:ref=>reference(ref,descriptor)}):null;
      const connector=colorEntry&&ConnReachGroupView?.handles(colorEntry.step.op)?
        ConnReachGroupView.card(proof,colorEntry,{number:descriptor.number,writer}):null;
      const weightedSide=colorEntry&&WeightedSideComparisonView?.handles(colorEntry.step.op)?
        WeightedSideComparisonView.render(proof,[colorEntry],{number:descriptor.number,writer}):null;
      const card = weightedSide?.cards[0]||connector?.card||outside?.card||partnerExclusion?.card||partnerExistence?.card||mineContact?.card||domino?.card||snake?.card||prefix?.card||eye?.card||wall2?.card||cross?.card||finish?.card||color?.card||writer.card({ number: descriptor.number, before: descriptor.before, conclusions: descriptor.conclusions, reserved,
        label: descriptor.headingLabel || '结论',
        css: 'punified-card ' + (descriptor.role === 'conflict' || descriptor.role === 'cases-refuted' ? 'pconflict' :
          descriptor.role === 'assumption' ? 'passumption' : descriptor.role === 'lemma' ? 'plemma' : 'pcount-card'),
        describe: api => {
          const content = descriptor.describe(api);
          return { ...content, title: [descriptor.label, content.title].filter(Boolean).join(' · '),
            ...(reserved.length?{figureCaption:`各图中的${reserved.map(group=>api.group(group.cells)).join('、')}各自保持相同范围。`}:{}) };
        } });
      card.opts.assumedCells = descriptor.assumed;
      card.scope = descriptor.node.scope; card.role = descriptor.role;
      card.before = descriptor.before.slice();
      card.opts.quadTops=[...new Set((descriptor.entries||[])
        .flatMap(e=>e.step.rule?.from||e.step.premises||[]).filter(ref=>ref.kind==='quad')
        .map(ref=>ref.top??Math.min(...ref.cells)))];
      return card;
    });
    return { writer, cards };
  }

  function traceHasUniqueIntersection(trace) {
    if (!trace || typeof trace !== 'object') return false;
    for (const entry of trace.steps || []) {
      if (entry?.step?.op === 'bool.unique-intersection') return true;
      for (const child of entry?.children || [])
        if (traceHasUniqueIntersection(child?.trace)) return true;
    }
    for (const child of trace.children || [])
      if (traceHasUniqueIntersection(child?.trace)) return true;
    return false;
  }

  function unifiedProofCards(proof, input) {
    if (!proof || typeof proof !== 'object' || Array.isArray(proof))
      throw new Error('不支持的证明版本');
    if (typeof UniqueIntersectionChainView?.validateProofData !== 'function' ||
        typeof UniqueIntersectionChainView?.validateClaimsContainers !== 'function')
      throw new Error('树形图卡缺少 claims 容器校验器');
    UniqueIntersectionChainView.validateProofData(proof);
    if (proof.version !== 2) throw new Error('不支持的证明版本');
    const checked = (Certificate.inspectProof || Certificate.verifyProof)(proof);
    const trace = checked.trace;
    if (!checked.ok || !trace) throw new Error('树形图卡必须来自已校验的证书：' + (checked.errors || []).join('；'));
    if (proof.mode === 'direct' && proof.root?.direct !== true)
      throw new Error('直接证明图卡只接受闭合、根级、无假设、无子分支的 direct 根');
    const directChain = proof.mode === 'direct' && proof.root?.direct === true &&
      proof.root?.finish?.type === 'goal' &&
      Array.isArray(proof.root?.steps) && Array.isArray(trace.steps) &&
      proof.root.steps.length === trace.steps.length &&
      trace.steps.every(entry => !entry.children?.length);
    UniqueIntersectionChainView.validateClaimsContainers(proof, { directChain });
    if (directChain && traceHasUniqueIntersection(trace)) {
      if (!input) throw new Error('唯一交集图卡需要该轮原始提示 input，以核对最小证据');
      const singleStepUnique = proof.mode === 'direct' &&
        trace.steps.length === 1 && !trace.steps[0]?.children?.length &&
        proof.root?.steps?.length === 1 &&
        proof.root.steps[0]?.op === 'bool.unique-intersection';
      if (!singleStepUnique) {
        if (typeof UniqueIntersectionChainView?.validateChain !== 'function')
          throw new Error('唯一交集图卡：缺少多步链校验器');
        UniqueIntersectionChainView.validateChain(proof, trace, { input });
      }
    }
    if(proof.liar===true&&proof.mode==='direct'){
      try{
        const readable=LiarSourceChainView?.render(proof,trace);
        if(readable?.cards.length)return {writer:readable.writer,cards:readable.cards};
      }catch(_){} // Unsupported complete L chains retain the public refusal.
      const readable=LiarCountView?.render(proof,trace);
      if(readable){
        const records=[readable.analysis.anchor.exact,readable.analysis.comparison.difference,
          readable.analysis.remainder.result,readable.analysis.finish.result];
        readable.cards.forEach((card,i)=>{card.scope=records[i].entry.scope;card.role='derive';});
        return {writer:readable.writer,cards:readable.cards};
      }
    }
    if(proof.mode==='direct'&&trace.steps.every(entry=>!entry.children?.length)){
      if(proof.snake===true){
        try{
          const readable=snakeBlockPartitionCards(proof,trace);
          if(readable?.cards.length)return {writer:readable.writer,cards:readable.cards};
        }catch(_){}
      }
      if(proof.root?.steps?.length===1&&proof.root.steps[0]?.op==='bool.unique-intersection'){
        if(!input)throw new Error('唯一交集图卡需要该轮原始提示 input，以核对最小证据');
        const readable=UniqueIntersectionChainView?.renderChain(proof,trace,{input});
        const covered=readable?.cards?.flatMap(card=>Array.isArray(card.recordIndices)?card.recordIndices:[]);
        if(readable?.cards.length===1&&covered?.length===1&&covered[0]===0&&
            readable.recordIndices?.length===1&&readable.recordIndices[0]===0&&
            readable.analysis?.inputBound===true)
          return {writer:readable.writer,cards:readable.cards};
        throw new Error('唯一交集图卡未完整覆盖该轮原始提示');
      }
      for(const view of [SnakeSeparatorChainView,ConnectedRegionBoundsView,ConnectedSmallRegionView,EyeVisibleRelationView,MineNeighborCoverChainView,NoMineNeighborView]){
        try{
          const readable=view?.render(proof,trace);
          if(readable?.cards.length)return {writer:readable.writer,cards:readable.cards};
        }catch(_){}
      }
      if(proof.domino===true){
        try{
          const readable=DominoPartnerExclusionChainView?.render(proof,trace);
          if(readable)return {writer:readable.writer,cards:readable.cards};
        }catch(_){}
      }
      if(proof.p===true){
        try{
          const readable=PSegmentGroupsView?.render(proof,trace,{input});
          if(readable?.cards.length)return {writer:readable.writer,cards:readable.cards};
        }catch(_){}
        try{
          const readable=PArcSaturationView?.render(proof,trace);
          if(readable)return {writer:readable.writer,cards:readable.cards};
        }catch(_){}
      }
      if(proof.cancellation===true){
        try{
          const readable=ColorDifferenceView?.renderChain(proof,trace);
          if(readable)return {writer:readable.writer,cards:readable.cards};
        }catch(_){} // Other N chains retain their own checked presentation.
        try{
          const readable=NZeroPairsView?.render(proof,trace);
          if(readable)return {writer:readable.writer,cards:readable.cards};
        }catch(_){} // Other N chains retain their own checked presentation.
      }
      if(proof.cross===true){
        try{
          const readable=CrossCountView?.renderChain(proof,trace);
          if(readable)return {writer:readable.writer,cards:readable.cards};
        }catch(_){}
        const readable=XOverlapTightView?.render(proof,trace);
        if(readable)return {writer:readable.writer,cards:readable.cards};
      }
      if(proof.balance===true){
        let sourceError=null;
        try{
          const source=BalanceSourceChainView?.render(proof,trace);
          if(source?.cards.length)return {writer:source.writer,cards:source.cards};
        }catch(error){sourceError=error;}
        const filled=BalanceDifferenceFillView?.render(proof,trace);
        if(filled){
          filled.cards.forEach(card=>{card.scope=trace.scope;card.role='derive';});
          return {writer:filled.writer,cards:filled.cards};
        }
        const floor=BalanceEqualLineFloorView?.render(proof,trace);
        if(floor)return {writer:floor.writer,cards:floor.cards};
        const parity=BalanceParityView?.render(proof,trace);
        if(parity)return {writer:parity.writer,cards:parity.cards};
        const lineFill=BalanceLineFillView?.render(proof,trace);
        if(lineFill)return {writer:lineFill.writer,cards:lineFill.cards};
        const readable=BalanceCountView?.render(proof,trace);
        if(readable)return {writer:readable.writer,cards:readable.cards};
        if(sourceError)throw sourceError;
      }
      const names=trace.steps.map(entry=>entry.step.op||entry.step.rule?.type);
      if(proof.multi===true&&names.includes('weighted.group-bounds')){
        let readable=null;
        try{
          readable=WeightedGroupBoundsView?.render(proof,trace,{input});
        }catch(error){
          // With the original input supplied, an M binding/chain rejection
          // must surface instead of falling back to an unbound generic card.
          // Without input, keep the legacy public direct-render behavior.
          if(input!==undefined)throw error;
        }
        if(readable?.cards.length)
          return {writer:readable.writer,cards:readable.cards};
        if(input!==undefined)
          throw new Error('M 多雷图卡未能绑定该轮原始提示');
      }
      if(proof.conn===true&&names.join('|')==='source|remainder|remainder|count.conn-separator|count-fill'){
        const readable=ConnCapacityPartitionView?.render(proof,trace);
        if(readable){
          readable.cards.forEach(card=>{card.scope=readable.info.link.scope;card.role='derive';});
          return {writer:readable.writer,cards:readable.cards};
        }
      }
      if(proof.multi===true&&names.every(name=>WeightedSideComparisonView.handles(name))){
        const readable=WeightedSideComparisonView.render(proof,trace);
        if(readable)return {writer:readable.writer,cards:readable.cards};
      }
      // These views consume only the complete checked dependency chain they explain.
      if(proof.conn===true&&names.at(-1)==='bool.conn-single-connector-safe'&&
          names.every(name=>['source','count.source','remainder','count.remainder',
            'clue-unit','bool.conn-single-connector-safe'].includes(name))&&
          names.filter(name=>name==='bool.conn-single-connector-safe').length===1){
        const readable=ConnReachGroupView.render(proof,trace);
        if(readable?.cards.length){
          readable.items.forEach(item=>{item.card.scope=item.entry.scope;item.card.role='derive';});
          return {writer:readable.writer,cards:readable.cards};
        }
      }
      if(proof.cancellation===true&&names.length===3&&
          names[0]==='n.color-balance'&&names[1]==='n.difference-upper-bound'&&names[2]==='remainder'){
        const readable=CancellationZeroFillView.render(proof,trace);
        readable.items.forEach(item=>{item.card.scope=item.scope;item.card.role='derive';});
        return {writer:readable.writer,cards:readable.cards};
      }
    }
    return checkedTreeCards(proof, trace, treeCountPlan(trace));
  }

  function checkedCardsHtml(proof, writer, cards, assumedCells = []) {
    return cards.map(card => {
      const attrs = ` data-proof-scope="${escHtml(card.scope)}" data-proof-title="${escHtml(card.title.replace(/<[^>]*>/g, ''))}"` +
        ` data-proof-tone="${card.role === 'conflict' || card.role === 'cases-refuted' ? 'conflict' : card.role.endsWith('-end') ? 'result' : ''}"`;
      return writer.html(proof, [card], assumedCells).replace(/^<div\b/, '$&' + attrs);
    }).join('');
  }

  function renderUnifiedProofHtml(proof, input) {
    const { writer, cards } = unifiedProofCards(proof, input);
    const result = `目标必${proof.target.value ? '为雷' : '为空'}。`;
    const body = checkedCardsHtml(proof, writer, cards);
    return `<div class="phtml"><div class="ptheorem">定理：${result}</div>${body}` +
      `<div class="pconclude">${proof.mode === 'direct' ? '综上，' : '反设不成立，因此'}${result}</div></div>`;
  }

  function renderUnifiedProofText(proof, input) {
    const { writer, cards } = unifiedProofCards(proof, input);
    const result = `目标必${proof.target.value ? '为雷' : '为空'}。`;
    return `定理：${result}\n${writer.text(cards)}\n${proof.mode === 'direct' ? '综上，' : '反设不成立，因此'}${result}`;
  }

  // Adapt checked counting steps into semantic references. All visual choices
  // belong to View.createProofWriter, shared by both classification tactics.
  function countStepText(steps, initial, ctx, initialBounds, api, compact=false) {
    const st=initial.slice(),bounds=new Map(initialBounds),byId=new Map(steps.filter(s=>s.kind==='bound').map(s=>[s.id,s])),texts=[];
    const expanded=steps.some(s=>s.rule?.type==='intersection');
    const origin=ref=>{
      if(ref.kind==='clue')return [ref.cell];
      return ref.kind==='bound'?(byId.get(ref.id)?.rule.from||[]).flatMap(origin):[];
    };
    const source=ref=>{
      const clues=[...new Set(origin(ref))];
      return clues.length?clues.map(api.clue).join('、'):'已有格组结论';
    };
    for(const s of steps) {
      if(s.kind==='bound') {
        const zeroTriple=s.rule.type==='source'&&s.rule.from[0].kind==='triple'&&s.bound.side==='max'&&s.bound.value===0&&s.conclusions?.length;
        if(zeroTriple)for(const x of s.conclusions)texts.push(api.tripleEmpty({line:s.rule.from[0].cells,
          mines:s.rule.from[0].cells.filter(c=>st[c]===1),empty:x.cell,known:s.rule.from[0].cells.filter(c=>initial[c]===1)}));
        else if(s.rule.type==='source'&&s.rule.from[0].kind==='triple')
          texts.push(api.citeCount({source:api.line(s.rule.from[0].cells),fact:s.bound}));
        else if(s.rule.type==='remainder'&&(!compact||expanded||s.conclusions?.length)) {
          const base=Count.read(s.rule.from[0],ctx,st,bounds),caps=s.rule.from.slice(1).map(r=>Count.read(r,ctx,st,bounds));
          texts.push(api.deductCount({source:source(s.rule.from[0]),whole:base,parts:caps,result:s.bound}));
        }
        if(compact&&s.rule.type==='sum'&&s.bound.side==='max') {
          const parts=s.rule.from.map(ref=>Count.read(ref,ctx,st,bounds));
          s.rule.from.forEach((ref,i)=>{if(ref.kind==='capacity')texts.push(api.citeCount({source:'格数上界',fact:parts[i]}));});
          texts.push(api.addBounds({parts,result:s.bound}));
        }
        if(s.rule.type==='intersection') {
          const parents=s.rule.from.map(ref=>Count.read(ref,ctx,st,bounds));
          parents.forEach((p,i)=>texts.push(api.citeCount({source:source(s.rule.from[i]),fact:p})));
          if(s.bound.side==='min')texts.push(...api.sharedDeficit({groups:parents.slice(0,-1),cap:parents.at(-1),result:s.bound}));
          else texts.push(api.sharedUpper({caps:parents.slice(0,-1),floor:parents.at(-1),result:s.bound}));
        }
        bounds.set(s.id,s.bound);
      } else if(s.rule.type==='triple-unit')
        texts.push(api.tripleEmpty({line:s.rule.cells,mines:s.rule.cells.filter(c=>st[c]===1),empty:s.conclusions[0].cell,known:s.rule.cells.filter(c=>initial[c]===1)}));
      else if(s.rule.type==='case-count-unit') {
        const p=Count.read(s.rule.from,ctx,st,bounds);
        const conditions=p.cells.filter(c=>st[c]!==-1).map(cell=>({cell,val:st[cell]}));
        if(!compact||s.rule.from.id!==1)texts.push(api.countForces({source:source(s.rule.from),fact:p,conditions,items:s.conclusions}));
      }
      if(s.kind==='bound'&&s.conclusions?.length&&!(s.rule.type==='source'&&s.rule.from[0].kind==='triple'&&s.bound.side==='max'&&s.bound.value===0))
        texts.push(api.concludeCells({items:s.conclusions}));
      for(const c of s.conclusions||[])st[c.cell]=c.val;
    }
    return texts;
  }

  function overlapCaseCards(proof,step,initial,ctx,number) {
    let checkedChildren;
    const general = step.rule.cases.some(c => c.steps.some(s => s.kind === 'lemma' ||
      s.kind === 'derive' && !['case-count-unit', 'triple-unit'].includes(s.rule?.type) ||
      s.kind === 'bound' && !['source', 'sum', 'remainder', 'intersection'].includes(s.rule?.type)));
    if (general) {
      const checked = (Certificate.inspectProof || Certificate.verifyProof)(proof);
      if (!checked.ok || !checked.trace) throw new Error('通用分类图卡缺少已校验的树形回放');
      const encoded = JSON.stringify(step);
      const find = (node, inherited = []) => {
        const assumed = [...inherited, ...node.assumptions.flatMap(a => a.kind === 'cell' ? [a.cell] : a.cells)];
        for (const entry of node.steps) {
          if (JSON.stringify(entry.step) === encoded && entry.before.every((v, i) => v === initial[i])) return { node, entry, assumed };
          for (const child of entry.children) { const result = find(child.trace, assumed); if (result) return result; }
        }
        return null;
      };
      const found = find(checked.trace);
      if (!found) throw new Error('分类步骤不在已校验的回放中');
      const trace = { ...found.node, assumptions: [], before: found.entry.before, after: found.entry.after,
        steps: [found.entry], finish: { type: 'goal' }, children: [] };
      if (found.entry.children.some(child => child.trace.steps.some(entry => entry.children.length))) {
        return checkedTreeCards(proof, trace, treeCountPlan(trace), number, found.assumed).cards;
      }
      checkedChildren = found.entry.children;
    }
    const rule=step.rule,info=Certificate.inspectOverlapCases(rule,ctx,initial);
    if(!info)throw new Error('分类图卡必须来自已校验的证书');
    const writer=View.createProofWriter(ctx),cards=[],small=rule.type==='group-count-cases',single=rule.type==='cell-count-cases';
    const reserved=[{cells:info.shared,color:'gold'}];
    const add=spec=>cards.push(writer.card({number:number+cards.length,reserved,...spec}));
    if(!single)add({before:initial,css:'poverlap-start',describe:api=>{
      const area=api.group(info.shared),texts=small?countStepText(rule.premises,initial,ctx,new Map(),api):
        info.sources.map((s,i)=>'由'+api.clue(rule.clues[i])+'，扣去已知雷后需 '+s.need+' 颗雷，独有邻格'+api.group(info.exclusive[i])+'只有 '+info.exclusive[i].length+' 格。');
      texts.push(area+'共 '+info.shared.length+' 格，所以只需讨论 '+info.counts.join('、')+' 颗雷。');
      return {title:area+'恰有 '+info.counts.join(' 或 ')+' 颗雷',text:texts};
    }});
    for(const c of rule.cases) {
      if(info.selfTarget&&!c.conflict)continue;
      add({before:initial,conclusions:info.selfTarget?step.conclusions:c.steps.flatMap(s=>s.conclusions||[]),css:'poverlap-case',describe:api=>{
      const child = checkedChildren?.[rule.cases.indexOf(c)].trace;
      const text = child ? child.steps.flatMap(entry => checkedCountText({ ...entry, assignments: traceAssignments(entry) }, proof, ctx, api,
        ref => ref.id === 1 ? '本分类假设' : '本分类前述计数', child.assumptions.flatMap(a => a.kind === 'cell' ? [a.cell] : a.cells)).text)
        : countStepText(c.steps,initial,ctx,new Map([[1,{cells:info.shared,side:'exact',value:c.count}]]),api,single);
      if(info.selfTarget)text.unshift(api.assumeCells({items:[{cell:rule.target.cell,val:c.count}]}));
      if(c.conflict) {
        const checked = child ? { st: child.after, bounds: new Map([[1, { cells: info.shared, side: 'exact', value: c.count }],
          ...child.steps.flatMap(entry => entry.facts.filter(f => f.kind === 'bound').map(f => [f.id, f.content || f.bound]))]) }
          : Certificate.verifyOverlapBranch(ctx,initial,info.shared,c.count,c.steps,rule.target,c.conflict);
        if (!checked) throw new Error('分类矛盾缺少已校验的回放');
        const st = checked.st, conflict = c.conflict;
        const ref = ['bound', 'clue', 'triple'].includes(conflict.kind) ? conflict : conflict.from || conflict.ref ||
          (conflict.type === 'triple-conflict' ? { kind: 'triple', cells: conflict.cells } :
            conflict.type === 'clue-conflict' ? { kind: 'clue', cell: conflict.clue?.cell ?? conflict.clue ?? conflict.cell } : null);
        if(ref?.kind==='triple')text.push(api.tripleConflict({line:ref.cells,mines:ref.cells.filter(c=>st[c]===1)}));
        else if(ref?.kind==='clue')text.push(api.clueConflict({clue:ref.cell,value:ctx.clues.find(q=>q.cell===ref.cell).value,
          mines:ctx.adj[ref.cell].filter(c=>st[c]===1),unknown:ctx.adj[ref.cell].filter(c=>st[c]===-1)}));
        else if (ref?.kind === 'bound') {const fact=checked.bounds.get(ref.id);
          if (!fact) throw new Error('分类矛盾引用的计数事实不存在');
          text.push(api.boundCountConflict({fact,
          mines:fact.cells.filter(c=>st[c]===1),unknown:fact.cells.filter(c=>st[c]===-1)}));}
        else if (conflict.type === 'bound-pair-conflict') {
          const lower = checked.bounds.get(conflict.lower.id), upper = checked.bounds.get(conflict.upper.id);
          if (!lower || !upper) throw new Error('分类上下界矛盾缺少已校验来源');
          text.push(`${api.count(lower)}、${api.count(upper)}；扣除当前已知雷后，下界超过上界，矛盾。`);
        } else throw new Error('尚未支持的分类矛盾：' + conflict.type);
        text.push(api.excludeCountCase({cells:info.shared,count:c.count,single}));
        if(info.selfTarget)text.push(api.concludeCells({items:step.conclusions}));
      } else if(single&&!c.steps.some(s=>s.conclusions?.some(x=>x.cell===rule.target.cell&&x.val===rule.target.value)))
        text.push(api.concludeCells({items:[{cell:rule.target.cell,val:rule.target.value}]}));
      return {title:api.group(info.shared)+(single?(c.count?'有雷时':'为空时'):'恰有 '+c.count+' 颗雷时')+
        (c.conflict?'，产生矛盾':'，绿框'+(rule.target.value?'有雷':'为空')),text};
    }});
    }
    if(!info.selfTarget)add({before:initial,conclusions:[{cell:rule.target.cell,val:rule.target.value}],css:'poverlap-merge',describe:api=>({
      title:'绿框必'+(rule.target.value?'为雷':'为空'),text:api.mergeCases({cells:info.shared,single,excluded:rule.cases.filter(c=>c.conflict).length})
    })});
    return cards;
  }

  function exactGroupCoverCards(proof,step,st,ctx,number) {
    const rule=step.rule,info=Count.inspectExactGroupCover(rule,ctx,st),writer=View.createProofWriter(ctx);
    if(!info)throw new Error('精确分组图卡必须来自已校验证书');
    const reference=ref=>ref.kind==='clue'?null:number+ref.id-1;
    const cards=rule.premises.map((s,i)=>writer.card({number:number+i,before:st,describe:r=>{
      const parents=s.rule.from.map(ref=>Count.read(ref,ctx,st,info.prior)),text=[];
      if(s.rule.type==='source'||s.rule.type==='remainder'&&parents.length===1&&
        sameCells(parents[0].cells,s.bound.cells)&&parents[0].side===s.bound.side&&parents[0].value===s.bound.value){
        const ref=s.rule.from[0],source=ref.kind==='clue'?r.clue(ref.cell):ref.kind==='total'?'全盘雷数':
          ref.kind==='triple'?r.line(ref.cells):`结论 ${reference(ref)}`;
        return {title:r.count(s.bound),text:r.citeCount({source,fact:s.bound})};
      }
      for(const ref of s.rule.from)if(ref.kind==='clue') {
        const q=ctx.clues.find(q=>q.cell===ref.cell),adj=ctx.adj[ref.cell];
        text.push(r.clueDebit({clue:q.cell,value:q.value,known:adj.filter(c=>st[c]===1),unknown:adj.filter(c=>st[c]===-1)}));
      }
      const ref=s.rule.from[0];
      text.push(r.deductCount({source:ref.kind==='clue'?r.clue(ref.cell):`结论 ${reference(ref)}`,whole:parents[0],parts:parents.slice(1),result:s.bound}));
      return {title:r.count(s.bound),text};
    }}));
    cards.push(writer.card({number:number+cards.length,before:st,conclusions:step.conclusions,
      reserved:rule.groups.map((g,i)=>({cells:g.cells,color:['gold','violet','mint','rose','indigo','lime','blue','orange'][i%8]})),describe:r=>{
        const text=[r.citeCount({source:`结论 ${reference(rule.from)}`,fact:info.fact}),r.fullGroupDemand({fact:info.fact,groups:rule.groups.map(g=>g.cells)})];
        for(const g of rule.groups) {
          text.push(`${r.group(g.cells)}全是雷会推出以下关系：`);
          const values=st.slice();g.cells.forEach(c=>values[c]=1);
          for(const t of g.trace) {
            if(t.ref.kind==='triple')text.push(r.tripleEmpty({line:t.ref.cells,mines:t.ref.cells.filter(c=>values[c]===1),empty:t.cells[0],known:t.ref.cells.filter(c=>st[c]===1),nameKnown:true}));
            else if(t.ref.kind==='bound') {
              const fact=info.prior.get(t.ref.id),conditions=fact.cells.filter(c=>values[c]!==-1).map(cell=>({cell,val:values[cell]}));
              text.push(r.countForces({source:`结论 ${reference(t.ref)}`,fact,conditions,items:t.cells.map(cell=>({cell,val:t.val}))}));
            } else {
              const adj=ctx.adj[t.ref.cell],mines=adj.filter(c=>values[c]===1);
              text.push(r.clueDebit({clue:t.ref.cell,value:ctx.clues.find(q=>q.cell===t.ref.cell).value,known:mines.filter(c=>st[c]===1),assumed:mines.filter(c=>st[c]!==1&&g.cells.includes(c)),derived:mines.filter(c=>st[c]!==1&&!g.cells.includes(c)),unknown:adj.filter(c=>values[c]===-1),items:t.cells.map(cell=>({cell,val:t.val}))}));
            }
            t.cells.forEach(c=>values[c]=t.val);
          }
        }
        text.push('至少一组全是雷，每组全雷都带出同一结论。',r.concludeCells({items:step.conclusions}));
        return {title:r.conclusionTitle({items:step.conclusions}),text};
      }}));
    return cards;
  }
  function renderExactGroupCover(proof,step,st,assumedCells,ctx,number) {
    return View.createProofWriter(ctx).html(proof,exactGroupCoverCards(proof,step,st,ctx,number),assumedCells);
  }

  function partitionPackCards(proof,step,st,ctx,number) {
    const rule=step.rule,info=Count.inspectPartitionPack(rule,ctx,st),writer=View.createProofWriter(ctx);
    if(!info)throw new Error('分组全雷图卡必须来自已校验证书');
    const premise=rule.premises.at(-1),whole=Count.read(premise.rule.from[0],ctx,st,info.prior);
    const split=ref=>{const s=ref.kind==='bound'&&rule.premises.find(s=>s.id===ref.id);return s?.rule?.type==='sum'?s.rule.from.flatMap(split):s?.rule?.type==='source'?s.rule.from:[ref];};
    const refs=premise.rule.from.slice(1).flatMap(split),parts=refs.map(ref=>Count.read(ref,ctx,st,info.prior));
    const colors=['gold','orange','violet','mint'],reserved=info.groups.map((g,i)=>({cells:g.group,color:colors[i%colors.length]}));
    return [writer.card({number,before:st,reserved,css:'ppartition-pack',describe:r=>({title:r.count(info.source),text:[
      ...parts.map((p,i)=>r.citeCount({source:refs[i].kind==='triple'?r.line(refs[i].cells):'格数上界',fact:p})),
      r.deductCount({source:r.clue(premise.rule.from[0].cell),whole,parts,result:info.source}),
      `将剩余格分成${info.groups.map(g=>r.group(g.group)).join('、')}。`
    ]})}),writer.card({number:number+1,before:st,conclusions:step.conclusions,reserved,css:'ppartition-pack',describe:r=>({
      title:'绿框必为空',text:[r.citeCount({source:`结论 ${number}`,fact:info.source}),...r.fullGroupCover({fact:info.source,groups:info.groups,target:rule.cover.target})]
    })})];
  }
  function renderPartitionPack(proof,step,st,assumedCells,ctx,number) {
    return View.createProofWriter(ctx).html(proof,partitionPackCards(proof,step,st,ctx,number),assumedCells);
  }

  // Leaf triple sources each force at least one empty cell in their unknown
  // group.  When those disjoint groups need exactly all remaining empty cells
  // in scope, every unknown cell outside them is a mine.  This is an
  // independent direct argument from the authorized total and the visible
  // flags/unknown cells; it only applies to directly explainable leaf source
  // bounds.  Other non-leaf capacity certificates are not rendered as human
  // proof cards; only the reader-verifiable total-only case keeps the simple
  // capacity card below.
  function simpleTripleEmptyInfo(proof,step,st,ctx) {
    const rule=step.rule;
    if(!rule||rule.type!=='total-triple-capacity'||!ctx||ctx.triple!==true||
      !Number.isInteger(ctx.total)||!Number.isInteger(ctx.N)||ctx.N<1||
      !st||st.length!==ctx.N*ctx.N||!Array.isArray(rule.caps)||!rule.caps.length)return null;
    const target=rule.target;
    if(!target||target.value!==1||!Number.isInteger(target.cell)||
      target.cell<0||target.cell>=st.length||st[target.cell]!==-1)return null;
    let known=0;const unknown=[];
    for(let cell=0;cell<st.length;cell++){
      if(st[cell]===1)known++;
      else if(st[cell]===-1)unknown.push(cell);
    }
    const remainingMines=ctx.total-known,remainingEmpties=unknown.length-remainingMines;
    if(remainingMines<0||remainingEmpties<0)return null;
    const groups=[],used=new Set();let sumCount=0;
    for(let index=0;index<rule.caps.length;index++){
      const cap=rule.caps[index];
      if(!cap||cap.kind!=='bound'||!cap.bound||!cap.rule)return null;
      if(cap.rule.type==='sum'){
        if(++sumCount>1||index!==rule.caps.length-1)return null;
        continue;
      }
      if(cap.rule.type!=='source'||!Array.isArray(cap.rule.from)||cap.rule.from.length!==1||
        !cap.rule.from[0]||cap.rule.from[0].kind!=='triple'||
        !Array.isArray(cap.rule.from[0].cells)||cap.rule.from[0].cells.length!==3)return null;
      const block=cap.rule.from[0].cells.slice();
      if(new Set(block).size!==3||block.some(cell=>!Number.isInteger(cell)||cell<0||cell>=st.length))return null;
      if(block.some(cell=>st[cell]===0))return null;
      const read=Count.read({kind:'triple',cells:block},ctx,st,new Map());
      if(!read||read.side!=='max'||cap.bound.side!=='max'||
        !sameCells(read.cells,cap.bound.cells)||read.value!==cap.bound.value)return null;
      const cells=read.cells.slice();
      if(!cells.length||cells.some(cell=>st[cell]!==-1)||read.value!==cells.length-1)return null;
      if(cells.some(cell=>used.has(cell)))return null;
      cells.forEach(cell=>used.add(cell));
      const flags=block.filter(cell=>st[cell]===1).sort((a,b)=>a-b);
      if(flags.length+cells.length!==3)return null;
      groups.push({block,cells,flags,empties:cells.length-read.value});
    }
    if(!groups.length||used.has(target.cell))return null;
    const requiredEmpties=groups.reduce((sum,group)=>sum+group.empties,0);
    if(requiredEmpties!==remainingEmpties)return null;
    const initialFlags=Array.isArray(proof.facts)
      ?Array.from(proof.facts).filter(value=>value===1).length:known;
    return {groups,unknown,known,initialFlags,remainingMines,remainingEmpties,requiredEmpties};
  }

  function simpleTotalCapacityCards(proof,step,st,ctx,number) {
    const simple=simpleTripleEmptyInfo(proof,step,st,ctx);
    if(!simple)return null;
    const rule=step.rule,writer=View.createProofWriter(ctx);
    const {groups,unknown,known,initialFlags,remainingMines,remainingEmpties,requiredEmpties}=simple;
    const knownText=known===initialFlags
      ?`盘面已有 ${known} 颗雷（${known} 面旗）`
      :`盘面已有 ${known} 颗雷（其中 ${initialFlags} 面旗）`;
    const countText=`全盘共 ${ctx.total} 颗雷，${knownText}，剩余 ${unknown.length} 格还需 ${remainingMines} 颗雷，也就是只有 ${remainingEmpties} 个空格。`;
    const n=groups.length,groupCountText=n===1?'这组':`这${cnCount(n)}组`;
    const first=writer.card({number,before:st,css:'ptotal-capacity',describe:r=>{
      const lines=[];
      for(const group of groups){
        const line=r.line(group.block);
        const groupRef=group.cells.length===1?r.cell(group.cells[0]):r.group(group.cells);
        if(!group.flags.length){
          lines.push(`由${line}，${groupRef}这三格连续未知，不能全是雷，所以其中至少有一格空（不确定是哪一格）。`);
        }else if(group.flags.length===1){
          const flagRef=r.cell(group.flags[0]);
          lines.push(`由${line}，连续三格中${flagRef}是已知雷，另外两格（即${groupRef}）不能都是雷，所以其中至少有一格空（不确定是哪一格）。`);
        }else{
          const flagRefs=group.flags.map(cell=>r.cell(cell)).join('、');
          lines.push(`由${line}，连续三格已有${flagRefs}两颗已知雷，剩下${groupRef}必为空。`);
        }
      }
      return {title:n===1?'这组三连至少有一格空':`${cnCount(n)}组三连各至少有一格空`,
        text:[countText,...lines,n===1
          ?`这组未知格至少要占去 ${requiredEmpties} 个空格。`
          :`${groupCountText}未知格互不重叠，至少要占去 ${requiredEmpties} 个空格。`]};
    }});
    const second=writer.card({number:number+1,before:st,conclusions:step.conclusions,css:'ptotal-capacity',describe:r=>{
      const groupRefs=groups.map(group=>group.cells.length===1?r.cell(group.cells[0]):r.group(group.cells));
      const groupList=groupRefs.join('、'),targetRef=r.cell(rule.target.cell);
      const groupName=n===1?'这组':`这${cnCount(n)}组`;
      return {title:'绿框必为雷',text:[
        `全盘未知格只有 ${remainingEmpties} 个空格，而上一张卡的${groupList}${groupName}已经至少要占去 ${requiredEmpties} 个空格，所以全部空格都在这${n===1?'组':`${cnCount(n)}组`}里，组外没有空格。`,
        `组外未知格全是雷；${targetRef}不在这${n===1?'组':`${cnCount(n)}组`}里，所以${targetRef}是雷。`
      ]};
    }});
    return [first,second];
  }

  function totalCapacityCards(proof,step,st,ctx,number) {
    const rule=step.rule,info=Count.inspectTotalCapacity(rule,ctx,st),writer=View.createProofWriter(ctx);
    if(!info)throw new Error('总雷数图卡必须来自已校验证书');
    const simple=simpleTotalCapacityCards(proof,step,st,ctx,number);
    if(simple)return simple;
    if(rule.caps.length)throw new Error('当前总雷数证法不支持空位模板，不能作为人类证明卡');
    const split=ref=>{const s=ref.kind==='bound'&&rule.caps.find(s=>s.id===ref.id);return s?.rule?.type==='sum'?s.rule.from.flatMap(split):s?.rule?.type==='source'?s.rule.from:[ref];};
    const refs=split(rule.from),parts=refs.map(ref=>Count.read(ref,ctx,st,info.prior));
    return [writer.card({number,before:st,css:'ptotal-capacity',describe:r=>({title:r.count(info.cap),text:[...parts.map((p,i)=>{
      const ref=refs[i],known=ref.kind==='triple'?ref.cells.filter(c=>st[c]===1):[];
      const source=ref.kind==='triple'?r.line(ref.cells)+(known.length?'，扣去已知雷'+known.map(r.cell).join('、'):''):'格数上界';
      return r.citeCount({source,fact:p});
    }),r.addBounds({parts,result:info.cap})]})}),writer.card({number:number+1,before:st,conclusions:step.conclusions,css:'ptotal-capacity',describe:r=>({
      title:'绿框必为雷',text:[`[R] 总雷数为 ${ctx.total}，盘面已有 ${info.known} 颗雷，剩余 ${info.others.length+1} 格还需 ${info.remaining} 颗雷。`,
        r.deductCount({source:'[R] 总雷数',whole:{cells:[...info.others,rule.target.cell],side:'exact',value:info.remaining},parts:[info.cap],result:{cells:[rule.target.cell],side:'min',value:1}}),r.concludeCells({items:step.conclusions})]
    })})];
  }
  function renderTotalCapacity(proof,step,st,assumedCells,ctx,number) {
    return View.createProofWriter(ctx).html(proof,totalCapacityCards(proof,step,st,ctx,number),assumedCells);
  }

  function differenceCapacityCards(proof,step,initial,ctx,number) {
    const info=Count.inspectDifferenceCapacity(step.rule,ctx,initial);
    if(!info)throw new Error('线索作差图卡必须来自独立校验的证书');
    const dominoRun=step.rule.cap?.kind==='domino-run';
    const cap={...info.cap,kind:step.rule.cap?.kind};
    return [View.createProofWriter(ctx).card({number,before:initial,conclusions:step.conclusions,
      css:'pdifference-capacity',describe:r=>({title:dominoRun?'[D] '+r.group(info.exclusive[0])+'全为空':'线索作差，'+r.group(info.exclusive[0])+'全为空',
        text:r.clueDifferenceCapacity({...info,cap,line:step.rule.cap.cells,items:step.conclusions})})})];
  }
  // [D] 正向配对闭包与直接容量算子共用的卡面映射。
  function dominoCardText(api, rule) {
    switch (rule.type) {
      case 'domino-partner-mine': return api.dominoPartnerMine(rule);
      case 'domino-partner-safe': return api.dominoPartnerSafe(rule);
      case 'domino-run-cap': return api.dominoRunCap(rule);
      case 'domino-no-partner-safe': return api.dominoNoPartnerSafe(rule);
      case 'domino-shared-partner-safe': return api.dominoSharedPartnerSafe(rule);
      case 'domino-reverse-shared-partner-safe': return api.dominoReverseSharedPartnerSafe(rule);
      case 'domino-path-shield-safe': return api.dominoPathShieldSafe(rule);
      case 'domino-run-two-seal-safe': return api.dominoRunTwoSealSafe(rule);
      case 'domino-corner-support-safe': return api.dominoCornerSupportSafe(rule);
      case 'domino-pair-clue-cap': return api.dominoPairClueCap(rule);
      case 'domino-partner-set-cap': return api.dominoPartnerSetCap(rule);
      case 'domino-unique-exit-mine': return api.dominoUniqueExitMine(rule);
      case 'domino-partner-subset-safe': return api.dominoPartnerSubsetSafe(rule);
      case 'domino-residual-run-fill': return api.dominoResidualRunFill(rule);
      case 'domino-elbow-anchor': return api.dominoElbowAnchor(rule);
      case 'domino-l-corner-safe': return api.dominoLCornerSafe(rule);
      case 'domino-channel-mine': return api.dominoChannelMine(rule);
      case 'domino-l-spill-safe': return api.dominoLSpillSafe(rule);
      case 'domino-run-spill-safe': return api.dominoRunSpillSafe(rule);
      case 'domino-chain-saturation': return api.dominoChainSaturation(rule);
      case 'domino-partner-quota-fill': return api.dominoPartnerQuotaFill(rule);
      case 'domino-block-cap-fill': return api.dominoBlockCapFill(rule);
      case 'domino-anchor-partner-fill': return api.dominoAnchorPartnerFill(rule);
      case 'domino-diff-l-spill-safe': return api.dominoDiffLSpillSafe(rule);
      case 'domino-partner-cover-cap': return api.dominoPartnerCoverCap(rule);
      case 'domino-ladder-edge-safe': return api.dominoLadderEdgeSafe(rule);
      case 'domino-total-region-fill': return api.dominoTotalRegionFill(rule);
      case 'domino-clue-cap-mine': return api.dominoClueCapMine(rule);
      case 'domino-partner-cap-mine': return api.dominoPartnerCapMine(rule);
      case 'domino-quota-overflow': return api.dominoQuotaOverflow(rule);
      case 'domino-local-network-fill': return api.dominoLocalNetworkFill(rule);
      default: throw new Error('未知 [D] 图卡类型：' + rule.type);
    }
  }
  // [D] 正向配对闭包：partner-mine / partner-safe / run-cap 与五种容量算子各一张同源图卡。
  function dominoClosureCards(proof,step,initial,ctx,number) {
    const rule=step.rule;
    const describe=api=>dominoCardText(api, rule);
    return [View.createProofWriter(ctx).card({number,before:initial,conclusions:step.conclusions,
      css:'pdomino-closure',describe})];
  }
  function exclusiveCountCards(proof,step,initial,ctx,number) {
    const rule=step.rule,info=Count.inspectExclusiveCounts(rule,ctx,initial),writer=View.createProofWriter(ctx);
    if(!info)throw new Error('独有区雷数图卡必须来自完整校验的枚举');
    const spec={sources:info.sources.map(s=>s.clue),regions:info.raw,known:info.known},excluded=rule.cases.filter(c=>c.conflict);
    const reserved=[{cells:info.raw[0],color:'gold'},{cells:info.raw[1],color:'blue'}];
    const cards=[writer.card({number,before:initial,reserved,css:'pexclusive-count-start',describe:r=>({
      title:r.group(info.raw[0])+'只能有 '+info.counts.map(c=>c+info.known[0].length).join(' 或 ')+' 颗雷',
      text:r.exclusiveCountRange({...spec,counts:info.counts})
    })})];
    for(const item of excluded)cards.push(writer.card({number:number+cards.length,before:initial,
      conclusions:cards.length===excluded.length?step.conclusions:[],reserved,css:'pexclusive-count-exclusion',describe:r=>{
        const checked=Count.replayExclusiveCase(ctx,initial,info.exclusive[0],item),bounds=checked.bounds,values=initial.slice();
        const text=[r.exclusiveCountProjection({...spec,count:item.count})];
        const canonical=item.premises.length===2&&sameCells(item.premises[0].bound.cells,info.shared)&&sameCells(item.premises[1].bound.cells,info.exclusive[1]);
        if(!canonical)for(const s of item.premises) {
          const from=s.rule.from,parents=from.map(ref=>Count.read(ref,ctx,initial,bounds));
          text.push(r.deductCount({source:from[0].kind==='clue'?r.clue(from[0].cell):'本档雷数及前述扣减',whole:parents[0],parts:parents.slice(1),result:s.bound}));
        }
        for(const t of item.trace) {
          if(t.ref.kind==='triple')for(const empty of t.cells)text.push(r.tripleEmpty({line:t.ref.cells,mines:t.ref.cells.filter(c=>values[c]===1),empty,known:t.ref.cells.filter(c=>initial[c]===1),nameKnown:true}));
          else if(t.ref.kind==='bound') {
            const fact=bounds.get(t.ref.id),conditions=fact.cells.filter(c=>values[c]!==-1).map(cell=>({cell,val:values[cell]}));
            if(t.ref.id===1&&item.count===info.exclusive[0].length)text.push(r.countSaturation({cells:info.raw[0],value:item.count+info.known[0].length}));
            else if(canonical&&t.ref.id===item.premises[1].id&&[0,info.exclusive[1].length].includes(item.count-info.delta))text.push(r.concludeCells({items:t.cells.map(cell=>({cell,val:t.val}))}));
            else text.push(r.countForces({source:t.ref.id===1?'本档雷数（扣去盘面已知雷后）':'公共区及其他已知计数的扣减',fact,conditions,items:t.cells.map(cell=>({cell,val:t.val}))}));
          } else {
            const adjacent=ctx.adj[t.ref.cell],mines=adjacent.filter(c=>values[c]===1);
            text.push(r.clueDebit({clue:t.ref.cell,value:ctx.clues.find(c=>c.cell===t.ref.cell).value,known:mines.filter(c=>initial[c]===1),derived:mines.filter(c=>initial[c]!==1),unknown:adjacent.filter(c=>values[c]===-1)}),r.concludeCells({items:t.cells.map(cell=>({cell,val:t.val}))}));
          }
          t.cells.forEach(c=>values[c]=t.val);
        }
        const ref=item.conflict;
        if(ref.kind==='clue')text.push(r.clueConflict({clue:ref.cell,value:ctx.clues.find(c=>c.cell===ref.cell).value,mines:ctx.adj[ref.cell].filter(c=>values[c]===1),unknown:ctx.adj[ref.cell].filter(c=>values[c]===-1)}));
        else if(ref.kind==='triple')text.push(`${r.line(ref.cells)}上的${r.group(ref.cells)}全有雷，违反无三连。`);
        else {const fact=bounds.get(ref.id);text.push(r.exactCountConflict({fact,mines:fact.cells.filter(c=>values[c]===1),empty:fact.cells.filter(c=>values[c]===0),unknown:fact.cells.filter(c=>values[c]===-1)}));}
        text.push(`${r.group(info.raw[0])}不可能有 ${item.count+info.known[0].length} 颗雷。`);
        if(cards.length===excluded.length)text.push(r.exclusiveCountConclusion({...spec,count:info.retained[0],items:step.conclusions}));
        return {title:r.group(info.raw[0])+'不能有 '+(item.count+info.known[0].length)+' 颗雷',text};
      }}));
    return cards;
  }
  function renderExclusiveCounts(proof,step,st,assumedCells,ctx,number) {
    return View.createProofWriter(ctx).html(proof,exclusiveCountCards(proof,step,st,ctx,number),assumedCells);
  }

  function layoutCaseCards(proof,step,initial,ctx,number) {
    const rule=step.rule,info=Count.inspectLayoutCases(rule,ctx,initial),writer=View.createProofWriter(ctx),cards=[],decided=Count.layoutDecidesTarget(rule);
    if(!info)throw new Error('雷位组合图卡必须来自完整校验的枚举');
    const emptyOf=item=>rule.cells.filter(c=>!item.mines.includes(c));
    const condition=(r,item)=>`若${item.mines.map(r.cell).join('、')}有雷，${emptyOf(item).map(r.cell).join('、')}为空`;
    function traceText(item,r) {
      const values=initial.slice();rule.cells.forEach(c=>values[c]=item.mines.includes(c)?1:0);
      const texts=[];
      for(const t of item.trace) {
        if(t.ref.kind==='layout-face'){
          const h=t.ref.top,face=[h,h+1,h+ctx.N,h+ctx.N+1],src=t.ref.from;
          const extra=src?(src.kind==='total'?'全盘总雷数':r.clue(src.cell)):'';
          const q=src&&Count.layoutSource(ctx,values,src);
          const count=q?r.count({cells:q.cells.filter(c=>values[c]===-1),side:'exact',value:q.quota-q.cells.filter(c=>values[c]===1).length}):'';
          texts.push(`看${r.group(face)}：${extra?extra+'要求'+count+'；':''}按「${r.wiki('outside-checkerboard','2×2 不能雷空交错')}」，${r.concludeCells({items:t.cells.map(cell=>({cell,val:t.val}))})}`);
        }else if(t.ref.kind==='total'){
          texts.push(`全盘共 ${ctx.total} 颗雷，已有 ${values.filter(v=>v===1).length} 面旗。${r.concludeCells({items:t.cells.map(cell=>({cell,val:t.val}))})}`);
        }else if(t.ref.kind==='layout-pack'){
          const p=Count.layoutSource(ctx,values,t.ref);
          texts.push(`由${r.clue(t.ref.cell)}，未定邻格要放 ${p.need} 颗雷。`+
            p.parts.map(g=>`按${r.line(g.line)}，${r.count({cells:g.cells,side:'max',value:g.cap})}。`).join('')+
            `各组不重叠，即使都放满，剩下的${r.group(p.cells)}也必须全是雷。`);
        } else if(t.ref.kind==='triple') {
          const mines=t.ref.cells.filter(c=>values[c]===1);
          for(const empty of t.cells)texts.push(r.tripleEmpty({line:t.ref.cells,mines,empty,known:mines.filter(c=>initial[c]===1),nameKnown:true}));
        } else {
          const adjacent=ctx.adj[t.ref.cell],mines=adjacent.filter(c=>values[c]===1);
          texts.push(r.clueDebit({clue:t.ref.cell,value:ctx.clues.find(c=>c.cell===t.ref.cell).value,
            known:mines.filter(c=>initial[c]===1),assumed:mines.filter(c=>item.mines.includes(c)),derived:mines.filter(c=>initial[c]!==1&&!item.mines.includes(c)),
            unknown:adjacent.filter(c=>values[c]===-1)}),r.concludeCells({items:t.cells.map(cell=>({cell,val:t.val}))}));
        }
        t.cells.forEach(c=>values[c]=t.val);
      }
      if(item.conflict) {
        const ref=item.conflict;
        texts.push(ref.kind==='layout-face'?`${r.group([ref.top,ref.top+1,ref.top+ctx.N,ref.top+ctx.N+1])}没有符合${ref.from?(ref.from.kind==='total'?'总雷数':r.clue(ref.from.cell))+'和':''}「${r.wiki('outside-checkerboard','2×2 不能雷空交错')}」的摆法。`:
          ref.kind==='total'?`现有雷数和剩余格数无法满足全盘 ${ctx.total} 雷。`:
          ref.kind==='triple'?`${r.line(ref.cells)}上的${ref.cells.map(r.cell).join('、')}全有雷，违反无三连。`:
          r.clueConflict({clue:ref.cell,value:ctx.clues.find(c=>c.cell===ref.cell).value,mines:ctx.adj[ref.cell].filter(c=>values[c]===1),unknown:ctx.adj[ref.cell].filter(c=>values[c]===-1)}));
      }
      return texts;
    }
    cards.push(writer.card({number,before:initial,conclusions:decided?step.conclusions:[],reserved:[{cells:rule.cells,color:'blue'}],css:'playout-start',describe:r=>{
      const known=ctx.adj[rule.clue].filter(c=>initial[c]===1);
      const text=[r.clueDebit({clue:rule.clue,value:info.source.clue.value,known,unknown:rule.cells}),
        r.layoutSummary({source:r.clue(rule.clue),cells:rule.cells,need:rule.need,total:rule.layouts.length+rule.excluded.length,remaining:rule.layouts.length}),
        ...rule.layouts.map(item=>condition(r,item))];
      if(rule.excluded.length)text.push('<details><summary>展开不可能组合的排除证据</summary>'+rule.excluded.map(item=>r.layoutCase({mines:item.mines,empty:emptyOf(item)})+'<br>'+traceText(item,r).join('<br>')).join('<br>')+'</details>');
      if(decided)text.push(r.layoutConclusion({target:rule.target,remaining:rule.layouts.length}));
      return {title:decided?`绿框必${rule.target.value?'为雷':'为空'}`:`${r.clue(rule.clue)}的雷位只剩 ${rule.layouts.length} 种可能`,text};
    }}));
    if(decided)return cards;
    for(const item of rule.layouts) {
      if(item.mirror)continue;
      const index=rule.layouts.indexOf(item),mirrors=rule.layouts.filter(l=>l.mirror?.of===index);
      const empty=emptyOf(item),conclusions=[...rule.cells.map(cell=>({cell,val:item.mines.includes(cell)?1:0})),...item.trace.flatMap(t=>t.cells.map(cell=>({cell,val:t.val})))];
      const card=writer.card({number:number+cards.length,before:initial,conclusions,reserved:[{cells:item.mines,color:'gold'},{cells:empty,color:'blue'}],css:'playout-case',describe:r=>({
        title:condition(r,item),text:[...traceText(item,r),
          ...mirrors.map(l=>{const last=l.trace.find(t=>t.cells.includes(rule.target.cell));
            return `${condition(r,l)}，推导与上述步骤镜像对应。`+
              (last?.ref.kind==='triple'?`此时由${r.line(last.ref.cells)}上的两雷，仍推出原目标${r.cell(rule.target.cell)}为空。`:
                `镜像推导同样确定${r.cell(rule.target.cell)}。`);}),r.concludeCells({items:[{cell:rule.target.cell,val:rule.target.value}]})]
      })});card.opts.assumedCells=rule.cells;cards.push(card);
    }
    cards.push(writer.card({number:number+cards.length,before:initial,conclusions:step.conclusions,css:'playout-merge',describe:r=>({
      title:`绿框必${rule.target.value?'为雷':'为空'}`,text:[`全部组合都已覆盖，剩余 ${rule.layouts.length} 种组合均推出同一结论。`,r.concludeCells({items:step.conclusions})]
    })}));return cards;
  }
  function renderLayoutCases(proof,step,st,assumedCells,ctx,number) {
    return View.createProofWriter(ctx).html(proof,layoutCaseCards(proof,step,st,ctx,number),assumedCells);
  }

  function renderOverlapCases(proof,step,st,assumedCells,ctx,number) {
    const writer = View.createProofWriter(ctx), cards = overlapCaseCards(proof,step,st,ctx,number);
    return cards.some(card => card.scope) ? checkedCardsHtml(proof, writer, cards, assumedCells)
      : writer.html(proof, cards, assumedCells);
  }

  // Show the identity on the left side and then substitute the exact
  // clue sum. The residual can contain negatives if a clue neighbor was
  // not covered by any of the squares.
  function describeSquareSubtraction(squares, caps, capNames, nameCell, br, region) {
    const { negation, expression } = linearNotation(nameCell, region);
    const cover = Linear.add(squares);
    const cap = negation(Linear.add(caps));
    const leftover = Linear.add([...squares, ...caps]);
    const part = form => `(${expression(form.terms)})`;
    const expanded = squares.map(p => part(Linear.add([p]))).join(' + ');
    const indexed = squares.map((p, i) => `[${i + 1}]${p.factor > 1 ? `（乘 ${p.factor}）` : ''}`);
    const source = caps.length === 1 && !(caps[0].factor > 1) ? `${capNames[0]}的等式`
      : capNames.map((name, i) => `${name}的等式${caps[i].factor > 1 ? `（乘 ${caps[i].factor}）` : ''}`).join('、') + '相加得到的等式';
    const capCoeffs = new Map(cap.terms), coverCoeffs = new Map(cover.terms);
    const origins = !region && caps.length === 1 && leftover.terms.length <= 4
      ? leftover.terms.filter(([, k]) => k > 0).map(([c]) => {
        const k = capCoeffs.get(c);
        return k ? `${nameCell(c)} 在方块和里计 ${coverCoeffs.get(c)} 次，等式里只计 ${k} 次`
          : `${nameCell(c)} 不在这个等式的计数范围内`;
      }) : [];
    const rest = expression(leftover.terms);
    if (region) {
      return `方块合计：${expression(cover.terms)} ≥ ${cover.min}。${br}` +
        `减去${source} ${expression(cap.terms)} = ${cap.min}，得 ${rest} ≥ ${cover.min} − ${cap.min} = ${leftover.min}。`;
    }
    return `${squares.length === 1 ? `用方块 ${indexed[0]} 的下界` : `将方块 ${indexed.join('、')} 的下界相加`}：${cover.min} ≤ ${expanded}${br}` +
      `= ${part(cap)} + ${part(leftover)}。${br}` +
      (origins.length ? `其中 ${origins.join('；')}。${br}` : '') +
      `代入${source} ${expression(cap.terms)} = ${cap.min}，得 ${cover.min} ≤ ${cap.min} + ${part(leftover)}。${br}` +
      `两边减去 ${cap.min}，得 ${rest} ≥ ${cover.min} − ${cap.min} = ${leftover.min}。`;
  }

  function describeLinearStep(step, info, nameCell, nameClue, br, region, reference = id => id) {
    const { negation, expression, formula } = linearNotation(nameCell, region);
    const title = step.conclusions
      ? region ? [MINE, SAFE].map(val => {
        const cells = step.conclusions.filter(x => x.val === val).map(x => x.cell);
        return cells.length && `${region.group(cells)} 必${cells.length > 1 ? '全' : ''}为${valText(val)}`;
      }).filter(Boolean).join('；')
        : step.conclusions.map(x => `${nameCell(x.cell)} 必为${valText(x.val)}`).join('；')
      : formula(step.bound);
    const locals = info.sources.filter(p => p.ref.kind !== 'linear');
    const prior = info.sources.filter(p => p.ref.kind === 'linear');
    const clues = locals.filter(p => p.ref.kind === 'clue' || p.ref.kind === 'total');
    const squares = locals.filter(p => p.ref.kind === 'quad');
    const clueName = p => p.ref.kind === 'total' ? '[R] 总雷数' : nameClue(p.ref.cell);
    const times = p => p.factor === 1 ? '' : `（此式乘 ${p.factor}）`;
    const lines = [];
    if (clues.length) {
      lines.push(clues.map(p => {
        const form = p.ref.side === 'min' ? p.form : negation(p.form);
        return `${p.ref.kind === 'total' ? '[R] 扣除已知雷' : nameClue(p.ref.cell, form.min)}：${formula(form, true)}${times(p)}`;
      }).join('；') + '。');
    }
    if (squares.length) {
      lines.push(`按 [Q]，每个编号方块至少有一雷：${br}` +
        squares.map((p, i) => `[${i + 1}] ${formula(p.form)}${times(p)}`).join('；') + '。');
    }
    const local = Linear.add(locals);
    const bothEquations = locals.length === 2 && clues.length === 2 && clues[0].ref.side !== clues[1].ref.side;
    if (squares.length && clues.length && clues.every(p => p.ref.side === 'max')) {
      lines.push(describeSquareSubtraction(squares, clues, clues.map(clueName), nameCell, br, region));
    } else if (locals.length > 1) {
      const word = bothEquations ? '两式相减并抵消同项' : '合并各式并抵消同项';
      lines.push(`${word}，得 ${formula(local, bothEquations)}。`);
    }
    const cells = new Set([...step.bound.terms.map(([c]) => c), ...prior.flatMap(p => p.form.terms.map(([c]) => c))]);
    const localProjection = Linear.project(local, cells);
    const explainDrop = p => `每格的雷值是 0 或 1，因此 ${expression(p.dropped)} ≤ ${p.max}，所以 ${formula(p.bound)}。`;
    if (localProjection.dropped.length) lines.push(explainDrop(localProjection));
    if (prior.length) {
      const refs = prior.map(p => `结论 ${reference(p.ref.id)}（${formula(p.form)}）${times(p)}`).join('、');
      const merged = Linear.add([{ form: localProjection.bound }, ...prior]);
      const projected = Linear.project(merged, new Set(step.bound.terms.map(([c]) => c)));
      lines.push(`${locals.length ? '再加上' : '合并'}${refs}，得 ${formula(merged)}。`);
      if (projected.dropped.length) lines.push(explainDrop(projected));
    }
    if (info.divisor > 1) {
      lines.push(`将 ${formula(info.beforeRounding)} 两边除以 ${info.divisor}。每格雷值非负，系数向上取整只会增大左边；左边成为整数后，右边也可向上取整，得 ${formula(step.bound)}。`);
    }
    if (step.conclusions) lines.push(region ? `每区的雷数是整数，最多等于格数，所以 ${title}。`
      : `每格的雷值只能为 0 或 1，所以 ${title}。`);
    return { title, text: lines.join(br) };
  }

  function describeLinearRegions(proof, step, st, ctx, info, lab, clueName, reference) {
    const regionColors = new Map();
    const paint = (cells, color) => cells.forEach(c => regionColors.set(c, color));
    const { name, candidates, letters, focusCells } = mineCellLabels(proof.target.cell, lab);
    const figure = { regionColors, focusCells, letters };
    const result = step.conclusions || [];
    if (!result.length) {
      const comparison = Linear.regionComparison(info);
      if (!comparison) return null;
      const { small, large, shared, smaller, larger, gap, cell, triggers } = comparison;
      const flags = part => ctx.adj[part.ref.cell].filter(c => st[c] === MINE);
      const lowFlags = flags(small), highFlags = flags(large);
      const common = shared.concat(lowFlags.filter(c => highFlags.includes(c)));
      paint(common, 'shared');
      paint(smaller, 'blue');
      paint(larger, 'orange');
      const subject = name(cell), marked = candidates(triggers);
      const low = clueName(small.ref.cell), high = clueName(large.ref.cell);
      const blue = regionToken('blue'), orange = regionToken('orange');
      const overlap = common.length ? `${low}和${high}都数${regionToken('shared')}，这片区域的雷对两边贡献相同。`
        : `${low}和${high}各数自己的区域。`;
      const known = sameCells(lowFlags, highFlags) ? '' :
        `各自计入已知雷后，${low}还有 ${-small.form.min} 颗雷未找到，${high}还有 ${large.form.min} 颗。`;
      const difference = gap ? `${orange}比${blue}多 ${gap} 颗雷` : `${orange}和${blue}雷数相同`;
      const comparisonText = adjacentClues(ctx.N, small.ref.cell, large.ref.cell)
        ? `${known}将${high}和${low}${known ? '的剩余雷数' : ''}相减，得${difference}。`
        : `${overlap}${known}所以${difference}。`;
      const blueLimit = triggers.length > 1 ? `${orange}填满时，${blue}也只有一颗雷。` : '';
      const text = `${comparisonText}<br>` +
        `只要${blue}有雷，${orange}就至少需要 ${larger.length} 颗雷，必须填满它的 ${larger.length} 格，其中包括${subject}。<br>` +
        `${marked}${triggers.length > 1 ? '中任意一格' : ''}有雷，${subject}就一定有雷。${blueLimit}`;
      const outcome = `${marked}${triggers.length > 1 ? '中任意一格' : ''}有雷，则${subject}必为雷`;
      return { figure, outcome, text, cls: 'plinear-compare' };
    }
    if (result.length !== 1 || result[0].val !== MINE) return null;
    const cell = result[0].cell;
    const cover = Linear.regionCover(info, cell);
    if (!cover) return null;
    const { cap, budget, groups, containsCell, reasons } = cover;
    const subject = name(cell);
    const required = coverCells(cover, cell);
    paint(coverRemainder(budget, required), 'gold');
    const marked = candidates(required);
    const total = cap.ref.kind === 'total';
    const description = describeMineCover(linearCoverQuota(cover, required, ctx, st), {
      marked, names: groups.map((_, i) => `方块 [${i + 1}]`), squares: true, area: regionToken('gold'),
      source: total ? ' [R] 总雷数' : clueName(cap.ref.cell), br: '<br>',
    });
    const references = reasons.map(id => `结论 ${reference(id)}`).join('、');
    const closes = !references ? '' : `${marked}${required.length === 1 ? '有雷' : '中至少有一颗雷'}。由${references}，` +
      `${containsCell ? '即使雷在其他格，也能推出' : '这些格里哪格有雷，都能推出'}${subject}有雷。<br>`;
    const text = `${description}<br>${closes}<b>${subject}必为雷。</b>`;
    return { figure, outcome: `${subject}必为雷`, text, cls: 'plinear-cover' };
  }

  function renderLinearCard(proof, step, st, assumedCells, ctx, established, lab, clueLabels, number, reference) {
    const info = Linear.inspect(step, ctx, st, established);
    const cells = info.sources.flatMap(p => p.form.terms.map(([c]) => c));
    const clues = [...new Set(info.sources.filter(p => p.ref.kind === 'clue').map(p => p.ref.cell))];
    const quadTops = info.sources.filter(p => p.ref.kind === 'quad').map(p => p.ref.top);
    const clueBadges = new Map(clues.map(c => [c, clueLabels.get(c)]));
    const clueName = c => `线索${clueLabels.get(c)}（${ctx.clues.find(x => x.cell === c).value}）`;
    const next = st.slice();
    const newCells = new Set();
    for (const x of step.conclusions || []) {
      next[x.cell] = x.val;
      newCells.add(x.cell);
    }
    const regions = describeLinearRegions(proof, step, st, ctx, info, lab, clueName, reference);
    if (regions) {
      newCells.delete(proof.target.cell);
      const figure = renderFigure(proof, next, {
        targetCell: proof.target.cell, assumedCells, useCells: new Set(clues), clueBadges, quadTops, newCells, ...regions.figure,
      });
      return conclusionCard(figure, number, regions.outcome, regions.text, regions.cls);
    }
    const nameCell = c => `<b>${escHtml(lab.of(c))}</b>`;
    const nameClue = (c, remaining) => {
      const value = ctx.clues.find(x => x.cell === c).value;
      return `${clueName(c)}${remaining != null && value !== remaining
        ? `扣除 ${value - remaining} ${proof.multi ? '点已知雷权重' : '颗已知雷'}` : ''}`;
    };
    const detail = describeLinearStep(step, info, nameCell, nameClue, '<br>', null, reference);
    const opts = { targetCell: proof.target.cell, assumedCells, useCells: new Set(clues), clueBadges, quadTops, newCells };
    const detailFigure = renderFigure(proof, next, {
      ...opts, letters: new Map(cells.map(c => [c, lab.of(c)])), outlineUnmarkedLetters: true,
      boundCells: step.conclusions ? null : new Set(step.bound.terms.map(([c]) => c)),
    });
    const footer = formulaDetails(detailFigure, `<b>${detail.title}</b><br>${detail.text}`);
    const wholeMines = ctx.multi && describeWholeMineQuota(ctx, step, info, clueName, null, reference, proof.target.cell);
    if (wholeMines) {
      return conclusionCard(renderFigure(proof, next, { ...opts, ...wholeMines.figure }),
        number, wholeMines.outcome, wholeMines.text, 'pformula pweighted-whole-mines', footer);
    }
    const combination = ctx.multi && describeWeightedCombination(ctx, step, info, clueName, '<br>', null, proof.target.cell);
    if (combination) {
      return conclusionCard(renderFigure(proof, next, { ...opts, ...combination.figure }),
        number, combination.outcome, combination.text, 'pformula pweighted-combination', footer);
    }
    const quota = ctx.multi && describeWeightedQuota(step, info, ctx, nameClue, reference);
    if (quota) {
      return conclusionCard(renderFigure(proof, next, { ...opts, ...quota.figure }),
        number, quota.outcome, quota.text, 'pformula pweighted-quota', footer);
    }
    const region = formulaRegions([step.bound.terms, ...info.sources.map(p => p.form.terms),
      ...[MINE, SAFE].map(val => unitTerms((step.conclusions || []).filter(x => x.val === val).map(x => x.cell)))], proof.target.cell);
    const figure = renderFigure(proof, next, { ...opts, ...region.figure });
    const { title, text } = describeLinearStep(step, info, nameCell, nameClue, '<br>', region, reference);
    return conclusionCard(figure, number, title, text, 'pformula', footer);
  }

  function describeWholeMineQuota(ctx, step, info, nameClue, nameCell, reference = id => id, main) {
    const { sources, dropped, max, divisor, beforeRounding } = info;
    const sep = nameCell ? ' ' : '';
    const remaining = p => p.ref.side === 'min' ? p.form.min : -p.form.min;
    const afterKnown = parts => parts.some(p => remaining(p) !== ctx.clues.find(c => c.cell === p.ref.cell).value)
      ? '扣除已知雷后' : '';
    const groupName = (cells, region) => nameCell ? cellsName(ctx.N, cells) : region.group(cells);
    if (!step.conclusions) {
      const [source] = sources;
      if (sources.length !== 1 || source.ref.kind !== 'clue' || source.ref.side !== 'min' || source.factor !== 1 ||
          step.bound.min <= 0 || step.bound.terms.some(([, k]) => k !== 1)) return null;
      const cells = step.bound.terms.map(([c]) => c);
      const outside = dropped.map(([c]) => c);
      const region = nameCell ? null : formulaRegions([cells, outside].map(unitTerms), null, ['violet', 'blue']);
      const group = groupName(cells, region);
      const need = beforeRounding.min;
      const limit = outside.length ? `，${nameCell ? '这组格以外的未知邻格' : region.group(outside)}最多提供 ${max} 点` : '';
      const perMine = need > 1 && divisor > 1 ? `，而每颗雷最多计 ${divisor} 点` : '';
      return { figure: region?.figure, outcome: `${group} 至少有 ${step.bound.min} 颗雷`,
        text: `${nameClue(source.ref.cell)}${sep}${afterKnown([source])}需计 ${remaining(source)} 点${limit}。` +
        `${group}${sep}至少要提供 ${need} 点${perMine}，所以至少有 ${step.bound.min} 颗雷。` };
    }
    if (divisor !== 1 || step.conclusions.length !== 1 || step.conclusions[0].val !== SAFE) return null;
    const [prior] = sources.filter(p => p.ref.kind === 'linear');
    const caps = sources.filter(p => p.ref.kind === 'clue' && p.ref.side === 'max' && p.factor === 1);
    if (!prior || caps.length < 2 || caps.length + 1 !== sources.length ||
        prior.form.min <= 0 || !prior.form.terms.length || prior.form.terms.some(([, k]) => k !== 1)) return null;
    const cell = step.conclusions[0].cell;
    const cells = prior.form.terms.map(([c]) => c);
    const cap = Linear.add(caps);
    const costs = new Map(cap.terms.map(([c, k]) => [c, -k]));
    if (cells.includes(cell) || cells.some(c => (costs.get(c) || 0) < prior.factor)) return null;
    const budget = -cap.min, charge = costs.get(cell);
    const used = prior.factor * prior.form.min, limit = budget - used;
    if (!charge || limit < 0 || limit >= charge) return null;
    const region = nameCell ? null : formulaRegions([cells, [cell]].map(unitTerms), main, ['violet', 'mint']);
    const group = groupName(cells, region), target = nameCell ? nameCell(cell) : cell === main ? '绿框格' : region.group([cell]);
    const names = caps.map(p => nameClue(p.ref.cell)).join(' + ');
    const spend = prior.form.min === 1 ? '' : `（合计至少 ${used} 点）`;
    return { figure: region?.figure, outcome: `${target} 必为空`, text: `${names}${sep}${afterKnown(caps)}合计 ${budget} 点。` +
      `由结论 ${reference(prior.ref.id)}，${group}${sep}至少有 ${prior.form.min} 颗雷，每颗至少占 ${prior.factor} 点${spend}。` +
      `${target}${sep}最多分到 ${budget} − ${used} = ${limit} 点，而有雷要占 ${charge} 点，所以必为空。` };
  }

  function describeWeightedCombination(ctx, step, { sources, raw }, nameClue, br, nameCell, main) {
    if (step.conclusions?.length !== 1 || sources.length < 3 ||
        sources.some(p => p.ref.kind !== 'clue')) return null;
    const { cell, val } = step.conclusions[0];
    const k = raw.terms.find(([c]) => c === cell)?.[1];
    if (!k) return null;
    // Keep the target on the left and move negative terms to the right.
    const sign = Math.sign(k), charge = Math.abs(k), gap = sign * raw.min;
    const oriented = raw.terms.map(([c, n]) => [c, sign * n]);
    const left = oriented.filter(([, n]) => n > 0);
    const right = oriented.filter(([, n]) => n < 0).map(([c, n]) => [c, -n]);
    const asPoints = terms => terms.map(([c, n]) => [c, n / Weighted.weight(ctx.N, c)]);
    const region = nameCell ? null : formulaRegions([asPoints(left), asPoints(right), [[cell, 1]]], main);
    const sum = (terms, constant) => [
      ...(constant ? [String(constant)] : []),
      ...(region ? region.summands(asPoints(terms)) : terms.map(([c, n]) => n === 1 ? nameCell(c) : `${n} × ${nameCell(c)}`)),
    ].join(' + ') || '0';
    const clueSum = side => {
      const names = sources.filter(p => (p.ref.side === 'min' ? sign : -sign) === side)
        .map(p => p.factor === 1 ? nameClue(p.ref.cell) : `${p.factor} × ${nameClue(p.ref.cell)}`);
      return names.length > 1 ? `（${names.join(' + ')}）` : names[0];
    };
    const plus = clueSum(1), minus = clueSum(-1);
    if (!plus || !minus) return null;
    const adjusted = sources.some(p => Math.abs(p.form.min) !== ctx.clues.find(c => c.cell === p.ref.cell).value);
    const intro = `${adjusted ? '各线索扣除已知雷后，' : ''}计算 ${plus} − ${minus}，同一格在两边各计一次就抵消一次，得：`;
    const leftOffset = Math.max(0, -gap), rightOffset = Math.max(0, gap);
    const eq = `${sum(left, leftOffset)} = ${sum(right, rightOffset)}。`;
    const target = nameCell ? nameCell(cell) : cell === main ? '绿框格' : region.group([cell]);
    const capacity = terms => terms.reduce((total, [, n]) => total + n, 0);
    const rightCap = capacity(right), rightMax = rightOffset + rightCap;
    const rightLimit = rightOffset && rightCap ? `${rightOffset} + ${rightCap} = ${rightMax}` : rightMax;
    const budget = val === SAFE
      ? `右边最多计 ${rightLimit} 点${leftOffset
          ? `，扣掉左边固定的 ${leftOffset} 点，${target}最多分到 ${rightMax - leftOffset} 点` : ''}；` +
        `${target}有雷会计 ${charge} 点，所以必为空。`
      : `右边至少计 ${rightOffset} 点，左边除${target}外最多计 ${leftOffset + capacity(left) - charge} 点，` +
        `所以${target}至少要计 ${gap - capacity(left) + charge} 点，必为雷。`;
    return { outcome: `${target} 必为${valText(val)}`, text: [intro, eq, budget].join(br), figure: region?.figure };
  }

  function describeWeightedQuota(step, { sources, dropped }, ctx, nameClue, reference = id => id) {
    if (sources.length !== 2 || sources.some(s => s.factor !== 1)) return null;
    const kept = step.bound.terms.map(([c]) => c);
    const sign = Math.sign(step.bound.terms[0][1]);
    const weighted = (terms, sign) => terms.every(([c, k]) => k === sign * Weighted.weight(ctx.N, c));
    if (!weighted(step.bound.terms, sign)) return null;
    const hasKnown = (cell, quota) => ctx.clues.find(c => c.cell === cell).value !== quota;
    const needText = (cell, quota) => `${nameClue(cell, quota)}${hasKnown(cell, quota) ? '后' : ''}还需 ${quota} 点`;
    const clue = side => sources.find(s => s.ref.kind === 'clue' && s.ref.side === side);
    const plus = clue('min'), minus = clue('max');
    if (!step.conclusions && plus && minus) {
      const [base, guide] = sign > 0 ? [plus, minus] : [minus, plus];
      const baseCells = new Set(base.form.terms.map(([c]) => c));
      const guideCells = new Set(guide.form.terms.map(([c]) => c));
      if (kept.some(c => !baseCells.has(c) || guideCells.has(c))) return null;
      const sharedCells = [...baseCells].filter(c => guideCells.has(c));
      if (!sharedCells.length) return null;
      const extra = sign > 0
        ? [...baseCells].filter(c => !guideCells.has(c) && !kept.includes(c))
        : [...guideCells].filter(c => !baseCells.has(c));
      const maxExtra = extra.reduce((m, c) => m + Weighted.weight(ctx.N, c), 0);
      const [need, quota] = [sign * base.form.min, -sign * guide.form.min];
      const region = formulaRegions([kept, sharedCells, extra].map(unitTerms), null, ['shared', 'gold', 'blue']);
      const [stripe, gold, blue] = [region.group(kept), region.group(sharedCells), region.group(extra)];
      if (sign > 0) {
        const limit = maxExtra ? `(${quota} + ${maxExtra})` : quota;
        return { figure: region.figure, outcome: `${stripe} 至少计 ${step.bound.min} 点`, text:
          `${gold}也由${nameClue(guide.ref.cell)}计入，${hasKnown(guide.ref.cell, quota) ? '扣除已知雷后' : ''}最多计 ${quota} 点` +
          (maxExtra ? `；${blue}最多计 ${maxExtra} 点。` : '。') +
          `${needText(base.ref.cell, need)}，除这${maxExtra ? '两' : '一'}区外只数${stripe}，所以条纹区至少计 ${need} − ${limit} = ${step.bound.min} 点。` };
      }
      const used = quota - maxExtra;
      const floor = maxExtra ? `${quota} − ${maxExtra} = ${used}` : used;
      return { figure: region.figure, outcome: `${stripe} 最多计 ${-step.bound.min} 点`, text:
        `${needText(guide.ref.cell, quota)}，` +
        (maxExtra ? `${blue}最多计 ${maxExtra} 点，所以` : '全由金区提供，所以') +
        `${gold}至少计 ${floor} 点。${needText(base.ref.cell, need)}，其中也数${gold}，${stripe}最多计 ${need} − ${used} = ${-step.bound.min} 点。` };
    }
    const consumer = sign > 0 ? plus : minus;
    const group = sources.find(s => s.ref.kind === 'linear');
    if (!consumer || !group || dropped.length || !step.conclusions?.length ||
        !weighted(group.form.terms, -sign)) return null;
    const counted = new Set(consumer.form.terms.map(([c]) => c));
    const shared = group.form.terms.map(([c]) => c);
    if (!shared.length || !shared.every(c => counted.has(c) && !kept.includes(c))) return null;
    const region = formulaRegions([shared, kept].map(unitTerms), null, ['shared', 'orange']);
    const stripe = region.group(shared), rest = region.group(kept);
    const quota = sign * consumer.form.min, used = -sign * group.form.min, limit = sign * step.bound.min;
    const partial = step.conclusions.length < kept.length;
    const subject = partial ? `${rest}的染色格` : rest;
    const one = partial ? '其中任意染色格' : kept.length === 1 ? '此格' : '其中任意一格';
    const least = Math.min(...step.conclusions.map(({ cell }) => Weighted.weight(ctx.N, cell)));
    const intro = `${needText(consumer.ref.cell, quota)}。由结论 ${reference(group.ref.id)}，${stripe}`;
    if (sign < 0) {
      return { figure: region.figure, outcome: `${subject} 必为空`, text:
        `${intro}至少占 ${used} 点，所以${rest}最多计 ${quota} − ${used} = ${limit} 点。${one}有雷就至少计 ${least} 点。` };
    }
    const capacity = step.bound.terms.reduce((n, [, k]) => n + k, 0);
    return { figure: region.figure, outcome: `${subject} 必为雷`, text:
      `${intro}最多占 ${used} 点，所以${rest}至少计 ${quota} − ${used} = ${limit} 点。` +
      `${rest}的容量是 ${capacity} 点；若${one}无雷，最多只剩 ${capacity - least} 点，达不到 ${limit} 点。` };
  }

  // The cover certificate guarantees that removing its candidates leaves
  // disjoint groups inside the budget. Present that check as a local assumption.
  function describeMineCover({ groups, cap, need, candidates }, { marked, names, area, source, squares = false, br = '' }) {
    const assumption = `如果${marked}${candidates.length > 1 ? '都' : ''}没有雷，`;
    const by = groups.every(g => g.ref.kind === 'quad') ? '按 [Q]，' : '';
    const excluded = new Set(candidates);
    const remaining = groups.map(g => g.cells.filter(c => !excluded.has(c)).length);
    const blocked = groups.findIndex((g, i) => remaining[i] < g.need);
    if (blocked >= 0) {
      return `${assumption}${by}${names[blocked]}最多只能放 ${remaining[blocked]} 颗雷，` +
        `但至少需要 ${groups[blocked].need} 颗雷，矛盾。`;
    }
    const list = squares ? '方块 ' + names.map((_, i) => `[${i + 1}]`).join('、') : names.join('、');
    const multiple = groups.length > 1;
    const first = groups[0].need;
    const needs = groups.every(g => g.need === first)
      ? `${list}仍${multiple ? '各' : ''}需要${first === 1 ? '一' : ' ' + first + ' '}颗雷`
      : groups.map((g, i) => `${names[i]}至少需要 ${g.need} 颗雷`).join('，');
    const balance = multiple ? `此时它们剩下的候选格都在${area}，且互不重叠，所以至少需要 ${need} 颗不同的雷。`
      : `此时剩下的候选格都在${area}。`;
    const known = cap.known?.length;
    const deduction = !known ? '' : cap.weighted ? '计入已知雷的权重后，' : `计入已知的 ${known} 颗雷后，`;
    return `${assumption}${by}${needs}。${br}${balance}` +
      `但按${source}，${deduction}只剩 ${cap.quota} 个雷名额，矛盾。`;
  }

  const coverCells = (cover, cell) => cover.containsCell ? [...cover.triggers, cell] : cover.triggers;

  function coverRemainder(budget, excluded) {
    const cells = new Set(excluded);
    return [...budget].filter(c => !cells.has(c));
  }

  function linearCoverQuota({ cap, quota, groups }, candidates, ctx, st) {
    const total = cap.ref.kind === 'total';
    const cells = total ? st.keys() : ctx.adj[cap.ref.cell];
    return {
      groups: groups.map(({ ref, form }) => ({ ref, cells: form.terms.map(([c]) => c), need: 1 })),
      cap: { quota, known: [...cells].filter(c => st[c] === MINE), weighted: !total && ctx.multi },
      need: groups.length, candidates,
    };
  }

  function mineCellLabels(main, lab) {
    const focusCells = new Set(), letters = new Map();
    const name = cell => {
      if (cell === main) return '绿框';
      letters.set(cell, lab.of(cell));
      return `<b>${escHtml(lab.of(cell))}</b> 格`;
    };
    const candidates = cells => {
      const others = cells.filter(c => c !== main);
      const names = others.length <= 2 ? others.map(name) : ['蓝色虚线框标出的格子'];
      if (others.length > 2) others.forEach(c => focusCells.add(c));
      if (cells.includes(main)) names.push('绿框');
      return names.length === 1 ? names[0] : names.slice(0, -1).join('、') + '和' + names.at(-1);
    };
    return { name, candidates, focusCells, letters };
  }

  function renderMineFactCard(proof, step, st, assumedCells, ctx, facts, lab, referenceNumber, number) {
    const info = MineRules.inspect(step, ctx, st, facts);
    const main = proof.target.cell, { fact, rule } = step;
    const { name, candidates, focusCells, letters } = mineCellLabels(main, lab);
    const regionColors = new Map(), clueBadges = new Map(), quadTops = [];
    const paint = (cells, color) => cells.forEach(c => regionColors.set(c, color));
    const clueName = cell => {
      if (!clueBadges.has(cell)) clueBadges.set(cell, caseBadge(clueBadges.size));
      return `线索${clueBadges.get(cell)}（${ctx.clues.find(c => c.cell === cell).value}）`;
    };
    const groupClaim = cells => cells.length === 1 ? `${candidates(cells)}必为雷`
      : `${candidates(cells)}中至少有一颗雷`;
    const reference = id => `结论 ${referenceNumber(id)}`;
    const sourceName = ({ kind, cell, top, id }) => {
      if (kind === 'clue') return `${clueName(cell)}的剩余候选格`;
      if (kind === 'total') return '[R] 的剩余候选格';
      if (kind === 'fact') return `${reference(id)}的格组`;
      return `方块 [${quadTops.push(top)}]`;
    };
    let text, outcome, prefix='';
    if (rule.type === 'clue-comparison') {
      const { small, large, shared, smaller, larger, gap } = info;
      const common = shared.concat(small.known.filter(c => large.known.includes(c)));
      paint(common, 'shared');
      paint(smaller, 'blue');
      paint(larger, 'orange');
      const low = clueName(small.ref.cell), high = clueName(large.ref.cell);
      const blue = regionToken('blue'), orange = regionToken('orange'), subject = name(fact.target);
      const overlap = common.length ? `${low}和${high}都数${regionToken('shared')}，这片区域的雷对两边贡献相同。`
        : `${low}和${high}各数自己的区域。`;
      const known = small.known.length === large.known.length ? '' :
        `各自计入已知雷后，${low}还缺 ${small.quota} 颗雷，${high}还缺 ${large.quota} 颗。`;
      const difference = gap ? `${orange}比${blue}多 ${gap} 颗雷` : `${orange}和${blue}雷数相同`;
      const comparisonText = adjacentClues(ctx.N, small.ref.cell, large.ref.cell)
        ? `${known}将${high}和${low}${known ? '的剩余雷数' : ''}相减，得${difference}。`
        : `${overlap}${known}所以${difference}。`;
      const trigger = fact.cells.length === 1 ? `${candidates(fact.cells)}有雷`
        : `${candidates(fact.cells)}中任意一格有雷`;
      outcome = `${trigger}，${subject}就一定有雷`;
      text = `${comparisonText}<br>` +
        `只要${blue}有雷，${orange}就需要至少 ${larger.length} 颗雷，必须填满它的 ${larger.length} 格，其中包括${subject}。<br>` +
        outcome + '。';
    } else if (rule.type === 'cover') {
      const { cap, groups } = info;
      paint(coverRemainder(cap.cells, info.candidates), 'gold');
      const names = groups.map(g => sourceName(g.ref));
      const source = cap.ref.kind === 'total' ? ' [R] 总雷数' : clueName(cap.ref.cell);
      const squares = groups.every(g => g.ref.kind === 'quad');
      const reason = describeMineCover(info, {
        marked: candidates(fact.cells), names, source, area: regionToken('gold'), br: '<br>', squares,
      });
      text = `${reason}<br>${groupClaim(fact.cells)}。`;
    } else if (rule.type === 'group-source') {
      const { ref } = info.source;
      const prefix = ref.kind === 'quad' ? '按 [Q]，' : '';
      const source = sourceName(ref);
      const remaining = ref.kind === 'quad' ? `这个方块里，只有${candidates(fact.cells)}还可能有雷。` : '';
      text = `${prefix}${source}至少有一颗雷。${remaining}<br>${groupClaim(fact.cells)}。`;
    } else {
      const { source, paths } = info;
      const head = `由${reference(rule.group)}，${groupClaim(source.cells)}。`;
      const lead = fact.cells.length === 1 && fact.cells[0] === main ? '绿框' : fact.cells.map(name).join('、');
      const { indirect, direct, compact } = MineRules.resolveRoutes(paths, fact, main);
      if (compact && direct.length) {
        const other = indirect.length === 1 ? name(indirect[0].start) : candidates(indirect.map(r => r.start)) + '中任意一格';
        text = `${head}即使雷在${other}${indirect.length === 1 ? '' : '里'}，由${reference(indirect[0].path[0].id)}，绿框也有雷。<br>` +
          '<b>绿框必为雷。</b>';
      } else if (compact) {
        const places = source.cells.length === 2
          ? `在${name(source.cells[0])}还是${name(source.cells[1])}` : '在哪个标出的格子里';
        text = `${head}<br>无论这颗雷${places}，由${reference(indirect[0].path[0].id)} 都能推出<b>${lead}必为雷。</b>`;
      } else if (paths.length>1) {
        const base={targetCell:main,assumedCells};
        prefix=caseCard(renderFigure(proof,st,{...base,letters,focusCells:new Set(source.cells)}),
          number,'按雷格来源分类',head+'下列起点至少有一个成立，不要求互斥。','pmine-resolve');
        for (const [j,{start,path}] of paths.entries()) {
          const route=[start,...path.map(e=>e.target)], tag=caseRegion([start],'假雷',main);
          const body='假设'+name(start)+'有雷。'+(path.length ? path.map(e=>reference(e.id)+'推出'+name(e.target)+'有雷').join('，再')+'。' :
            '这一格已在所求格组中。');
          prefix+=caseCard(renderFigure(proof,st,{...base,...tag,routeSets:[route],
            letters:new Map(route.filter(c=>c!==main).map(c=>[c,lab.of(c)]))}),
            number+j+1,'情况'+caseBadge(j),body,'pmine-resolve pcase');
        }
        number+=paths.length+1;
        text='合并各情况：每个起点都能把雷定位到所求格组。'+groupClaim(fact.cells)+'。';
      } else {
        const cases = paths.map(({ start, path }) => path.length
          ? `${name(start)}有雷：${path.map(e => `由${reference(e.id)}推出${name(e.target)}有雷`).join('，再')}`
          : `${name(start)}有雷：已经在${lead}中`);
        const result = fact.cells.length === 1 ? `${lead}必为雷` : `${lead}中至少有一颗雷`;
        text = `${head}<br>无论是哪一格有雷，都能推出同一结论：<br>${cases.join('；<br>')}。<br>${result}。`;
      }
    }
    const next = st.slice();
    const newCells = new Set();
    for (const x of step.conclusions || []) {
      next[x.cell] = x.val;
      if (prefix || x.cell !== main) newCells.add(x.cell);
    }
    const figure = renderFigure(proof, next, {
      targetCell: main, assumedCells, regionColors, focusCells, letters, clueBadges, quadTops, newCells,
      useCells: new Set(clueBadges.keys()),
    });
    return prefix+conclusionCard(figure, number, outcome || groupClaim(fact.cells), text, `pmine-${rule.type}`);
  }

  // Keep a negative delta off the page by ordering the larger remaining
  // clue first. With an empty side, only the nonempty sum needs to be shown.
  function nonnegativeDifference(pos, neg, delta, sum, arithmetic, moveAcross = false, wrap = sum) {
    if (!pos.length || !neg.length) {
      return `${sum(pos.length ? pos : neg)} = ${arithmetic}`;
    }
    if (moveAcross) return delta ? `${sum(pos)} = ${delta} + ${sum(neg)}（${arithmetic}）`
      : `${sum(pos)} = ${sum(neg)}`;
    return `${sum(pos)} − ${wrap(neg)} = ${arithmetic}`;
  }

  function describeClueSubtraction(left, right, original, nameClue, sum, { moveAcross, wrap, unit = '点' } = {}) {
    const reverse = original.need < 0;
    const [a, b] = reverse ? [right, left] : [left, right];
    const [pos, neg] = reverse ? [original.neg, original.pos] : [original.pos, original.neg];
    const delta = a.need - b.need;
    const adjusted = [a, b].filter(c => c.need !== c.value);
    const known = adjusted.length ? '扣除已知雷后，' +
      adjusted.map(c => `${nameClue(c.cell)}剩 ${c.value} − ${c.value - c.need} = ${c.need}${unit}`).join('，') + '。' : '';
    const source = `将${nameClue(a.cell)}和${nameClue(b.cell)}${adjusted.length ? '的剩余计数' : ''}相减，得 `;
    const number = `${a.need} − ${b.need} = ${delta}`;
    return `${known}${source}${nonnegativeDifference(pos, neg, delta, sum, number, moveAcross, wrap)}。`;
  }

  function weightedBalance({ pos, neg, need }, sum, wrap = sum) {
    return need < 0 || (!pos.length && neg.length)
      ? nonnegativeDifference(neg, pos, -need, sum, -need, false, wrap)
      : nonnegativeDifference(pos, neg, need, sum, need, false, wrap);
  }

  function weightedProjection(N, cells, { eq, projection: p }) {
    const isGrey = i => Weighted.weight(N, i) === 2;
    const grey = cells.every(isGrey), ordinary = cells.every(i => !isGrey(i));
    const side = p.sign > 0 ? eq.pos : eq.neg, opposite = p.sign > 0 ? eq.neg : eq.pos;
    const rest = side.filter(i => !cells.includes(i)), parity = Math.abs(eq.need) % 2;
    const uniqueParity = n => n >= parity && n < parity + 2;
    const limitIsOne = grey && p.lo === 0 && p.hi === 1;
    const obviousParity = (grey && !opposite.length && rest.length && rest.every(i => !isGrey(i)) &&
        uniqueParity(rest.length) && !limitIsOne) ||
      (ordinary && (rest.length || opposite.length) && p.otherStride === 2 && uniqueParity(cells.length));
    const offset = p.sign * eq.need;
    const oppositeOnly = !rest.length && opposite.length > 0;
    const oppositeMax = p.sign > 0 ? -p.minOther : p.maxOther;
    return { isGrey, grey, ordinary, rest, opposite, obviousParity, limitIsOne, offset, oppositeOnly, oppositeMax };
  }

  const shiftCount = offset => offset ? `，${offset > 0 ? '加上' : '减去'} ${Math.abs(offset)}` : '';

  function weightedTerms(N, cells, nameCell) {
    const grey = cells.filter(i => Weighted.weight(N, i) === 2);
    const ordinary = cells.filter(i => Weighted.weight(N, i) === 1);
    const sum = group => sumOf(group, nameCell);
    return [ordinary.length && sum(ordinary), grey.length && scaledSum(grey, 2, sum)].filter(Boolean).join(' + ') || '0';
  }

  // Display/audit recognition only. Every declared assignment must follow
  // directly from this clue and the state before this step, without using
  // another assignment from the same step or an intermediate weighted count.
  function inspectWeightedCapacity(ctx, before, step) {
    const r=step?.rule,items=step?.conclusions,N=ctx.N;
    if(!ctx.multi||ctx.liar||ctx.wall||ctx.cross||ctx.cancellation||
      !Number.isInteger(N)||N<1||before?.length!==N*N||
      !Array.isArray(items)||!items.length||
      new Set(items.map(x=>x?.cell)).size!==items.length)return null;
    let source;
    if(step.kind==='weighted-count'&&r?.type==='weighted-balance'){
      if(r.minus!=null||!Array.isArray(r.subtract)||r.subtract.length)return null;
      const count=step.count;
      if(!Array.isArray(count?.cells)||count.cells.length!==items.length||
        new Set(count.cells).size!==count.cells.length||
        !items.every(x=>count.cells.includes(x?.cell)))return null;
      source=r.clue;
    }else if(step.kind==='derive'&&r?.type==='weighted-clue-unit'){
      if(items.length!==1)return null;
      source=r.clue?.cell;
    }else return null;
    const clue=ctx.clues?.find(c=>c.cell===source);
    if(!clue||!Number.isInteger(clue.value)||before[source]!==SAFE||
      r.type==='weighted-clue-unit'&&r.clue.value!==clue.value)return null;
    const neighbors=Core.buildAdj(N)[source];
    if(!neighbors||neighbors.some(c=>![-1,SAFE,MINE].includes(before[c])))return null;
    const weight=c=>Weighted.weight(N,c),known=neighbors.filter(c=>before[c]===MINE),
      unknown=neighbors.filter(c=>before[c]===-1),
      knownPoints=known.reduce((sum,c)=>sum+weight(c),0),
      need=clue.value-knownPoints,capacity=unknown.reduce((sum,c)=>sum+weight(c),0);
    // Feasibility is a precondition of the elementary capacity comparison.
    // Weight-1 cells fill every gap between the even weight-2 contributions.
    if(need<0||need>capacity||!unknown.some(c=>weight(c)===1)&&need%2)return null;
    const conclusions=[];
    for(const x of items){
      if(!x||!Number.isInteger(x.cell)||!unknown.includes(x.cell)||![SAFE,MINE].includes(x.val))return null;
      const w=weight(x.cell),other=unknown.filter(c=>c!==x.cell),otherCapacity=capacity-w;
      if(x.val===SAFE?need>=w:need<=otherCapacity)return null;
      conclusions.push({cell:x.cell,val:x.val,weight:w,other,otherCapacity});
    }
    if(step.kind==='weighted-count'&&step.count.value!==
      conclusions.reduce((sum,x)=>sum+x.weight*x.val,0))return null;
    return {clue,known,knownPoints,unknown,need,conclusions};
  }

  function weightedCapacityCard(ctx, before, step, number) {
    const info=inspectWeightedCapacity(ctx,before,step);
    if(!info)return null;
    const writer=View.createProofWriter(ctx),items=step.conclusions;
    const card=writer.card({number,before,conclusions:items,css:'pweighted pweighted-capacity',
      describe:api=>{
        const {clue,known,knownPoints,need,conclusions}=info,text=[];
        text.push(known.length
          ? `${api.clue(clue.cell)}（读数 ${clue.value}）看到的已知雷${api.group(known)}已占 ${knownPoints} 点，未知邻格还需 ${need} 点。`
          : `${api.clue(clue.cell)}（读数 ${clue.value}）的未知邻格合计只能计 ${need} 点。`);
        for(const w of [1,2]){
          const safe=conclusions.filter(x=>x.val===SAFE&&x.weight===w);
          if(!safe.length)continue;
          const named=safe.map(x=>api.cell(x.cell)).join('、');
          text.push(need===0
            ? `线索周围已经有足够的雷，${named}都是空格。`
            : `染色格${named}有雷就计 2，线索只剩 1，所以这些格都是空格。`);
        }
        for(const x of conclusions.filter(x=>x.val===MINE)){
          text.push(x.other.length
            ? `除${api.cell(x.cell)}外，其余未知邻格${api.group(x.other)}即使全是雷，也至多计 ${x.otherCapacity} 点，仍不够线索所需的 ${need} 点。${api.concludeCells({items:[x]})}`
            : `${api.cell(x.cell)}是唯一的未知邻格，线索还需要雷，所以${api.cell(x.cell)}是雷。`);
        }
        if(conclusions.some(x=>x.val===SAFE))text.push(`所以${items.filter(x=>x.val===SAFE)
          .map(x=>api.cell(x.cell)+'是空').join('、')}。`);
        return {title:items.map(x=>api.conclusionTitle({items:[x]})).join('，'),text};
      }});
    return {card,writer};
  }

  function describeWeightedStep(N, step, info, nameCell, nameClue, br, reference = id => id) {
    const { left, right, original, eq, used, projection: p } = info;
    const { cells, value } = step.count;
    const { grey, ordinary, rest, opposite, obviousParity, limitIsOne, offset, oppositeOnly, oppositeMax } = weightedProjection(N, cells, info);
    const terms = group => weightedTerms(N, group, nameCell);
    const wrap = group => group.length > 1 ? `(${terms(group)})` : terms(group);
    const group = terms(cells);
    const parityText = () => {
      const names = cells.map(nameCell).join('、');
      const subject = `${grey ? '灰格' : '未染色格'} ${names}`;
      return `由奇偶性，${subject}${step.conclusions
        ? ` 必${cells.length > 1 ? '全' : ''}为${valText(step.conclusions[0].val)}`
        : ` 恰有 ${grey ? value / 2 : value} 颗雷`}。`;
    };
    if (obviousParity && !right && !used.length) {
      const known = left.value !== left.need ? '扣除已知雷后，' : '';
      return `${nameClue(left.cell)}${known ? ` ${known}` : '的'}未知邻格加权雷数为 ${left.need}，${parityText()}`;
    }
    const clueLine = c => `${nameClue(c.cell)}：${terms(c.cells)} = ${c.value === c.need ? c.need : `${c.value} − ${c.value - c.need} = ${c.need}`}`;
    const adjacent = right && adjacentClues(N, left.cell, right.cell);
    const lines = adjacent ? [] : [clueLine(left) + (right ? '；' + clueLine(right) : '') + '。'];
    if (adjacent) {
      lines.push(describeClueSubtraction(left, right, original, nameClue, terms, { moveAcross: oppositeOnly && !used.length, wrap }));
    } else if (right) {
      const shared = left.cells.filter(i => right.cells.includes(i));
      lines.push(shared.length ? `相减抵消共有格 ${terms(shared)}，得 ${weightedBalance(original, terms, wrap)}。`
        : `两式相减，得 ${weightedBalance(original, terms, wrap)}。`);
    }
    if (used.length) {
      const counts = used.map(f => `结论 ${reference(f.id)}（${terms(f.cells)} = ${f.value}）`).join('、');
      lines.push(`代入${counts}，得 ${weightedBalance(eq, terms, wrap)}。`);
    }

    if (obviousParity) return [...lines, parityText()].join(br);
    if (limitIsOne) {
      lines.push(`${group} 至多为 1；灰格有雷就贡献 2，所以 ${group} = 0。`);
    } else if (rest.length || opposite.length) {
      const parityReason = grey ? '灰格贡献只能是偶数，' : p.otherStride === 2
        ? `其余格子的加权和为偶数，因此这组的加权和为${eq.need % 2 ? '奇' : '偶'}数，` : '';
      const range = oppositeOnly
        ? `另一组可计 0 至 ${oppositeMax} 点${shiftCount(offset)}`
        : !opposite.length ? `其余格可计 0 至 ${p.sign > 0 ? p.maxOther : -p.minOther} 点`
          : p.minOther === p.maxOther ? `其余项的和为 ${p.minOther}`
          : `其余项的和介于 ${p.minOther} 与 ${p.maxOther} 之间`;
      lines.push(p.lo === p.hi ? `${range}，结合本组容量，得 ${group} = ${value}。`
        : `${range}，得 ${p.lo} ≤ ${group} ≤ ${p.hi}；${parityReason}所以 ${group} = ${value}。`);
    }
    if (step.conclusions) {
      lines.push(`所以 ${cells.map(nameCell).join('、')} 必${cells.length > 1 ? '全' : ''}为${valText(step.conclusions[0].val)}。`);
    } else if (grey) {
      lines.push(`即 ${sumOf(cells, nameCell)} = ${value / 2}：这组灰格恰有 ${value / 2} 颗雷。`);
    } else if (ordinary) {
      lines.push(`这组未染色格恰有 ${value} 颗雷。`);
    } else {
      lines.push(`这组的加权和是 ${value}。`);
    }
    return lines.join(br);
  }

  function describeWeightedRegions(proof, step, info, shared, established, nameClue, reference) {
    const { left, right, original, eq, used, projection: p } = info;
    const { cells, value } = step.count;
    const { grey, ordinary, rest, opposite, obviousParity, limitIsOne, offset, oppositeOnly, oppositeMax } = weightedProjection(proof.N, cells, info);
    const colors = new Map();
    const paint = (group, color) => group.forEach(c => colors.set(c, color));
    const stepColor = id => WEIGHTED_GROUP_COLORS[(id - 1) % WEIGHTED_GROUP_COLORS.length];
    const targetOnly = cells.length === 1 && cells[0] === proof.target.cell;
    // Keep the side whole when its count is used directly. The green outline singles out the target.
    const mergeTarget = targetOnly && !opposite.length && (obviousParity || (limitIsOne && Math.abs(eq.need) === 1));
    paint(shared, 'shared');
    paint(eq.pos, 'blue');
    paint(eq.neg, 'orange');
    for (const f of used) paint(f.cells, stepColor(f.id));
    if (!mergeTarget) paint(cells, stepColor(step.id));

    const tokens = group => [...new Set(group.map(c => colors.get(c)))].map(color => regionToken(color));
    const region = group => tokens(group).join('与');
    const sum = group => {
      const names = tokens(group);
      return names.length > 1 ? '(' + names.join(' + ') + ')' : names[0] || '0';
    };
    const clue = c => nameClue(c.cell);
    const remaining = c => `${clue(c)}扣除已知雷的 ${c.value - c.need} 点后余 ${c.need}`;
    const groupRef = targetOnly && step.conclusions ? '绿框格' : region(cells);
    const result = step.conclusions ? `${groupRef}必${cells.length > 1 ? '全' : ''}为${valText(step.conclusions[0].val)}`
      : grey ? `${groupRef}恰有 ${value / 2} 颗雷（计 ${value}）`
      : ordinary ? `${groupRef}恰有 ${value} 颗雷` : `${groupRef}计 ${value}`;
    const lines = [];
    if (right) {
      if (adjacentClues(proof.N, left.cell, right.cell)) {
        const replaceNegative = used.length === 1 && original.neg.length > 0 && !eq.neg.length;
        lines.push(describeClueSubtraction(left, right, original, nameClue, sum, {
          moveAcross: (oppositeOnly && !used.length) || replaceNegative,
        }));
      } else {
        const adjusted = [left, right].filter(c => c.value !== c.need).map(remaining);
        if (adjusted.length) lines.push(adjusted.join('，') + '。');
        const compare = shared.length ? `都数了${regionToken('shared')}，相减时这片抵消` : '没有共有的未知格，可直接相减';
        lines.push(`${clue(left)}和${clue(right)}${compare}：${weightedBalance(original, sum)}。`);
      }
    } else {
      if (!used.length && !step.conclusions && cells.length === left.cells.length) {
        const known = left.value - left.need;
        const deduction = known ? '扣除已知雷后，' : '的';
        const arithmetic = known ? `${left.value} − ${known} = ${value}` : value;
        return { colors, result, lines: [`${clue(left)}${deduction}剩余 ${cells.length} 格（${region(cells)}）恰好计 ${arithmetic} 点。`] };
      }
      const total = `${left.value === left.need ? clue(left) : remaining(left)}：${region(left.cells)}合计 ${left.need}`;
      if (obviousParity && !used.length) return { colors, result, lines: [`${total}，由奇偶性，${result}。`] };
      lines.push(total + '。');
    }
    if (used.length) {
      const prior = used.map(f => `结论 ${reference(f.id)} 已知${region(f.cells)}${f.cells.length < established.get(f.id).cells.length
        ? '的剩余未知格' : ''}计 ${f.value}`).join('，');
      let after = weightedBalance(eq, sum);
      if (used.length === 1) {
        const [f] = used;
        const positive = original.pos.includes(f.cells[0]);
        if (!eq.pos.length && positive) {
          after = `${region(eq.neg)}计 ${f.value} ${original.need < 0 ? '+' : '−'} ${Math.abs(original.need)} = ${-eq.need}`;
        } else if (!eq.neg.length) {
          const arithmetic = original.need < 0 ? `${f.value} − ${-original.need}`
            : `${original.need} ${positive ? '−' : '+'} ${f.value}`;
          after = `${region(eq.pos)}计 ${arithmetic} = ${eq.need}`;
        }
      }
      lines.push(`${prior}，所以${after}。`);
    }
    if (obviousParity) {
      lines.push(`由奇偶性，${result}。`);
    } else if (limitIsOne) {
      const bound = mergeTarget ? '绿框是灰格' : `${groupRef}至多计 1`;
      lines.push(`${bound}，有雷就计 2，所以${result}。`);
    } else {
      if (rest.length || opposite.length) {
        const range = p.lo === p.hi ? String(p.lo) : `${p.lo}～${p.hi}`;
        const otherPos = p.sign > 0 ? rest : opposite, otherNeg = p.sign > 0 ? opposite : rest;
        const limit = oppositeOnly
          ? `${region(opposite)}可计 0～${oppositeMax} 点${shiftCount(offset)}`
          : opposite.length
          ? `${sum(otherPos)} − ${sum(otherNeg)} 的范围是 ${p.minOther}～${p.maxOther}`
          : `${region(rest)}最多计 ${p.sign > 0 ? p.maxOther : -p.minOther}`;
        const parity = p.lo === p.hi ? '' : grey ? '，其中只有偶数可取'
          : p.otherStride === 2 ? `，其中只有${eq.need % 2 ? '奇' : '偶'}数可取` : '';
        lines.push(`${limit}，所以${groupRef}只能计 ${range}${parity}。`);
      }
      lines.push(`${result}。`);
    }
    return { colors, result, lines };
  }

  function renderWeightedCard(proof, step, st, assumedCells, ctx, established, lab, clueLabels, number, reference) {
    const readable=weightedCapacityCard(ctx,st,step,number);
    if(readable)return readable.writer.html(proof,[readable.card],assumedCells);
    const info = Weighted.inspect(step, ctx, st, established);
    const clues = [info.left, info.right].filter(Boolean);
    const badges = new Map(clues.map(c => [c.cell, clueLabels.get(c.cell)]));
    const shared = info.right ? info.left.cells.filter(c => info.right.cells.includes(c)) : [];
    const letters = new Map(clues.flatMap(c => c.cells.map(i => [i, lab.of(i)])));
    const next = st.slice();
    for (const x of step.conclusions || []) next[x.cell] = x.val;
    const opts = {
      targetCell: proof.target.cell, assumedCells, useCells: new Set(badges.keys()), clueBadges: badges,
      newCells: new Set((step.conclusions || []).map(x => x.cell)),
    };
    const nameClue = c => `线索${badges.get(c)}（${clues.find(x => x.cell === c).value}）`;
    const detailFigure = renderFigure(proof, next, {
      ...opts, letters, outlineUnmarkedLetters: true, sharedCells: new Set(shared),
      boundCells: step.conclusions ? null : new Set(step.count.cells),
    });
    const detailText = describeWeightedStep(ctx.N, step, info, c => `<b>${escHtml(lab.of(c))}</b>`, nameClue, '<br>', reference);
    const { colors, result, lines } = describeWeightedRegions(proof, step, info, shared, established, nameClue, reference);
    const figure = renderFigure(proof, next, { ...opts, regionColors: colors });
    const details = formulaDetails(detailFigure, detailText);
    return conclusionCard(figure, number, result, lines, 'pweighted', details);
  }

  const overlapRegions = { shared: 'shared', from: 'orange', rest: 'violet' };
  const isWeightedStep = s => s.kind === 'weighted-count' || s.kind === 'weighted-overlap';
  const isParityStep = s => s.kind === 'weighted-parity';

  const parityWord = value => value ? '奇数' : '偶数';
  const parityRelation = value => value ? '一雷一空' : '同雷同空';
  const parityRuleText = '先扣去已知雷；染色格有雷只加 2 点，所以余点的奇偶只看未染色未知格。';
  const parityClueText = (clue, nameClue) => clue.liar
    ? `${nameClue(clue)}实际值与显示值奇偶相反${clue.need === clue.value ? '' : `，扣除已知的 ${clue.value - clue.need} ${clue.multi ? '点' : '颗雷'}`}，剩余的${clue.multi ? '点数' : '雷数'}为${parityWord(clue.parity)}`
    : `${nameClue(clue)}${clue.need === clue.value
    ? '是' : `扣除已知雷后剩 ${clue.need} 点，是`}${parityWord(clue.parity)}`;
  const paritySourceText = (clue, nameClue, names) =>
    `${parityClueText(clue, nameClue)}，所以 ${names(clue.cells)} 的雷数为${parityWord(clue.parity)}。`;

  function describeParityStep(step, info, nameCell, nameClue, view = null, reference = id => id) {
    const names = cells => cells.map(nameCell).join('、');
    const source = (info.links || info.sources || [info.clue])[0];
    const ruleText = source.liar
      ? '[L] 线索加 1 和减 1 得到的数奇偶相同。' + (source.multi ? parityRuleText : '')
      : parityRuleText;
    const unknown = source.multi ? '未染色未知格' : '未知邻格';
    if (info.links) {
      const lines = [ruleText];
      for (const [i, clue] of info.links.entries()) {
        const pair = names(info.path.slice(i, i + 2));
        lines.push(`${parityClueText(clue, nameClue)}，它的${unknown}只有 ${pair}，所以两格${parityRelation(clue.parity)}。`);
      }
      if (info.links.length > 1) {
        const flips = info.links.filter(c => c.parity).length;
        const reason = flips ? `沿链每遇到「一雷一空」就换一次状态，一共换 ${flips} 次，所以` : '串起这些关系，';
        lines.push(`${reason}${names(step.parity.cells)} ${parityRelation(step.parity.value)}。`);
      }
      return lines;
    }
    const { cells, value } = step.parity;
    if (info.sources) {
      const lines = [ruleText];
      const group = view && cells.length > 1 ? view.group : names(cells);
      if (!view || info.sources.length === 1) {
        lines.push(...info.sources.map(c => paritySourceText(c, nameClue, names)));
      }
      if (info.sources.length > 1) {
        const odd = info.sources.filter(c => c.parity).length;
        lines.push(`把这 ${info.sources.length} 条线索的${source.multi ? '余点' : '剩余雷数'}相加，其中 ${odd} 条余奇数，总和为${parityWord(value)}。`);
        lines.push(`同一格每出现两次，合计只贡献 0 或 2 ${source.multi ? '点' : '颗雷'}，可以成对划掉。`);
        if (info.canceled.length) {
          const canceled = view ? view.canceled : names(info.canceled);
          lines.push(`${canceled}各出现偶数次，全部划掉。`);
        }
        lines.push(`剩下 ${group} 各出现一次，因此这组的雷数为${parityWord(value)}。`);
      }
      if (step.conclusions) lines.push(`只有一格，所以 ${group} 必为${valText(value)}。`);
      return lines;
    }
    const subject = nameCell(step.parity.cells[0]);
    const { clue, group } = info;
    const groupRef = view && group.cells.length > 2 ? view.group : names(group.cells);
    const count = group.cells.length === 2
      ? ` ${parityRelation(group.value)}，${group.value ? '恰有 1 颗雷' : '合计 0 或 2 颗雷'}`
      : ` 的雷数为${parityWord(group.value)}`;
    const neighbors = view && group.cells.length > 2 ? `${groupRef} 和 ${subject}` : names(clue.cells);
    return [
      `${parityClueText(clue, nameClue)}，${unknown}只有 ${neighbors}。`,
      `由结论 ${reference(step.rule.from)}，${groupRef}${count}。要凑成${parityWord(clue.parity)}，${subject} 必为${valText(step.parity.value)}。`,
    ];
  }

  function parityOutcome(step, nameCells) {
    const { cells, value } = step.parity;
    return step.conclusions ? assignmentTitle(step.conclusions, nameCells)
      : cells.length === 2 ? `${nameCells(cells)} ${parityRelation(value)}`
      : `${nameCells(cells)}的雷数为${parityWord(value)}`;
  }

  function renderParityCard(proof, step, st, assumedCells, info, lab, clueLabels, number, reference) {
    const { name, letters } = mineCellLabels(proof.target.cell, lab);
    const usedClues = info.links || info.sources || [info.clue];
    const badges = new Map(usedClues.map(c => [c.cell, clueLabels.get(c.cell)]));
    const nameClue = c => `线索${badges.get(c.cell)}（${c.value}）`;
    const nameCell = c => c === proof.target.cell ? '绿框格' : name(c);
    const group = info.group?.cells || step.parity.cells;
    const canceled = info.canceled || info.path?.filter(c => !group.includes(c)) || [];
    const regionColors = new Map(canceled.map(c => [c, 'shared']));
    for (const c of group) if (c !== proof.target.cell || !step.conclusions) regionColors.set(c, 'violet');
    const lines = describeParityStep(step, info, nameCell, nameClue, {
      group: regionToken('violet'), canceled: regionToken('shared'),
    }, reference);
    const outcome = parityOutcome(step, cells => cells.length > 2 ? regionToken('violet') : cells.map(nameCell).join('、'));
    const next = st.slice();
    for (const x of step.conclusions || []) next[x.cell] = x.val;
    const opts = {
      targetCell: proof.target.cell, assumedCells, regionColors,
      useCells: new Set(badges.keys()), clueBadges: badges, newCells: new Set((step.conclusions || []).map(x => x.cell)),
    };
    const figure = renderFigure(proof, next, { ...opts, letters });
    let details = '';
    if (info.sources?.length > 1) {
      const names = cells => cells.map(nameCell).join('、');
      const text = info.sources.map(c => paritySourceText(c, nameClue, names)).join('<br>');
      details = formulaDetails(renderFigure(proof, next, { ...opts, letters }), text, '逐条核对线索');
    }
    return conclusionCard(figure, number, outcome, lines, 'pweighted pweighted-parity', details);
  }

  function describeWeightedOverlap(N, step, info, nameClue, nameRegion, nameCell) {
    const { source, clue, from, sourceValues, clueValues, common, transfer, group, conclusions } = info;
    const { region } = step.rule;
    const a = nameClue(source.cell), b = nameClue(clue.cell);
    const s = nameRegion('shared', a), f = nameRegion('from', a), r = nameRegion('rest', b);
    const need = c => c.need === c.value ? c.need : `${c.value} − ${c.value - c.need} = ${c.need}`;
    const lines = [];
    if (nameCell) {
      for (const [c, name] of [[source, a], [clue, b]]) {
        lines.push(`${name}：${weightedTerms(N, c.cells, nameCell)} = ${need(c)}。`);
      }
    } else {
      const known = [[source, a], [clue, b]].filter(([c]) => c.need !== c.value)
        .map(([c, name]) => `${name}扣除已知雷后剩 ${need(c)} 点`);
      if (known.length) lines.push(known.join('，') + '。');
    }
    const val = conclusions[0].val;
    const end = `${nameRegion(region, region === 'from' ? a : b)}必${group.cells.length === 1 ? '' : '全'}为${valText(val)}。`;
    if (transfer) {
      const { lower, room, restMax, sharedMin } = transfer;
      lines.push(from.cells.length
        ? `${a}中，${f}最多计 ${from.cap} 点，所以${s}至少计 ${source.need} − ${from.cap} = ${lower} 点。`
        : `${a}的剩余邻格都在${s}，所以${s}计 ${lower} 点。`);
      const parity = room !== restMax ? `；${r}都是灰格，只能计偶数，所以最多计 ${restMax} 点` : '';
      lines.push(`这样${b}最多给${r}留下 ${clue.need} − ${lower} = ${room} 点${parity}。`);
      lines.push(`所以${s}至少计 ${clue.need} − ${restMax} = ${sharedMin} 点，已达到该区上限，${end}`);
    } else {
      const options = values => values.join(' 或 ');
      lines.push(`${a}允许${s}计 ${options(sourceValues)} 点；${b}允许${s}计 ${options(clueValues)} 点。`);
      const points = common[0];
      const sharedResult = `两条线索都允许的只有 ${points} 点`;
      if (region === 'shared') lines.push(`${sharedResult}，${end}`);
      else {
        const c = region === 'from' ? source : clue;
        const area = region === 'from' ? f : r;
        lines.push(`${sharedResult}，所以${area}计 ${c.need} − ${points} = ${c.need - points} 点，${end}`);
      }
    }
    if (nameCell) lines.push(`${conclusions.map(x => nameCell(x.cell)).join('、')} 必${group.cells.length > 1 ? '全' : ''}为${valText(val)}。`);
    return lines;
  }

  const plainOverlapRegion = (region, name) => region === 'shared' ? '共有格' : `${name}的独有格`;

  function renderWeightedOverlapCard(proof, step, st, assumedCells, ctx, lab, clueLabels, number) {
    const info = Weighted.inspectOverlap(step, ctx, st);
    const clues = [info.source, info.clue];
    const badges = new Map(clues.map(c => [c.cell, clueLabels.get(c.cell)]));
    const nameClue = c => `线索${badges.get(c)}（${clues.find(x => x.cell === c).value}）`;
    const next = st.slice();
    for (const x of step.conclusions) next[x.cell] = x.val;
    const opts = {
      targetCell: proof.target.cell, assumedCells, useCells: new Set(badges.keys()), clueBadges: badges,
      newCells: new Set(step.conclusions.map(x => x.cell)),
    };
    const regionColors = new Map(Object.entries(overlapRegions).flatMap(([k, color]) => info[k].cells.map(i => [i, color])));
    const figure = renderFigure(proof, next, { ...opts, regionColors });
    const lines = describeWeightedOverlap(ctx.N, step, info, nameClue, k => regionToken(overlapRegions[k]));
    const letters = new Map(clues.flatMap(c => c.cells.map(i => [i, lab.of(i)])));
    const detailFigure = renderFigure(proof, next, {
      ...opts, letters, outlineUnmarkedLetters: true, sharedCells: new Set(info.shared.cells),
    });
    const detail = describeWeightedOverlap(ctx.N, step, info, nameClue, plainOverlapRegion, c => `<b>${escHtml(lab.of(c))}</b>`);
    const outcome = assignmentTitle(step.conclusions, () => regionToken(overlapRegions[step.rule.region]));
    return conclusionCard(figure, number, outcome, lines, 'pweighted', formulaDetails(detailFigure, detail.join('<br>')));
  }

  function diffEquations(d, nameSum, clue1, clue2, br, region) {
    const b = nameSum(d.B), s = nameSum(d.S);
    const intro = region ? '两条线索剩余的雷数：' : '格子的雷值：有雷为 1，无雷为 0。扣除已确定的雷：';
    const wrap = cells => (region ? region.parts(cells).length : cells.length) > 1 ? `(${nameSum(cells)})` : nameSum(cells);
    if (d.adjacent || region) {
      const left = { ...d.c2, need: d.r2 }, right = { ...d.c1, need: d.r1 };
      const diff = { pos: d.B, neg: d.A, need: d.r2 - d.r1 };
      return describeClueSubtraction(left, right, diff, c => c === left.cell ? clue2 : clue1, nameSum, { wrap, unit: '颗' });
    }
    return intro + br +
      `${clue1}：${nameSum([...d.A, ...d.S])} = ${d.r1}；${clue2}：${nameSum([...d.B, ...d.S])} = ${d.r2}。${br}` +
      `${d.S.length ? `共有格 ${s} 相减抵消，` : '两式相减，'}独有格满足：${b} − ${wrap(d.A)} = ${d.r2 - d.r1}。`;
  }

  function describeClueDiff(d, nameCell, nameCells, clue1, clue2, br, region) {
    const nameSum = region ? region.sum : cells => sumOf(cells, nameCell);
    const a = nameSum(d.A), b = nameSum(d.B), s = nameSum(d.S), delta = d.r2 - d.r1;
    let reason;
    if (region && (!d.nA || !d.nB)) {
      // One scope contains the other. Their difference already gives the
      // exact count in the extra cells; only explain the shared count if used.
      const [clue, count] = d.nA ? [clue2, d.r2] : [clue1, d.r1];
      reason = d.forced.S == null ? '' : `${clue}只数${s}，剩余 ${count} 颗雷全在这里。`;
    } else if (d.A.length && d.B.length && (delta === d.nB || delta === -d.nA)) {
      const [full, empty, size, remain] = delta === d.nB ? [b, a, d.nB, d.r1] : [a, b, d.nA, d.r2];
      reason = `要达到这个差值，只能一边取最大值、另一边取 0：${full} = ${size}，${empty} = 0。`;
      if (d.forced.S != null) reason += `代回得 ${s} = ${remain}。`;
    } else if (d.S.length) {
      reason = `两条线索的独有格分别只能放 0～${d.nA} 和 0～${d.nB} 颗雷。代入两式，得 ${d.sMin} ≤ ${s} ≤ ${d.sMax}；` +
        `独有格的雷数分别是 ${d.r1} − (${s}) 和 ${d.r2} − (${s})。`;
    } else {
      reason = '两组没有共有格，直接用各自线索的余量。';
    }
    const groups = ['A', 'B', 'S'].filter(key => d.forced[key] != null).map(key =>
      `${nameCells(d[key])} 必${d[key].length > 1 ? '全' : ''}为${valText(d.forced[key])}`);
    return [diffEquations(d, nameSum, clue1, clue2, br, region), reason, `所以 ${groups.join('；')}。`].filter(Boolean).join(br);
  }

  function describeQuadDiffCover(info, cell, nameCell, clue1, clue2, br, region) {
    const { d, groups, hits, targetHits, maxRepeat } = info;
    const nameSum = region ? region.sum : cells => sumOf(cells, nameCell);
    const t = nameCell(cell), a = nameSum(d.A);
    const rest = d.B.filter(c => c !== cell), capacity = rest.length;
    const compare = rest.length ? `其余独有格 ${nameSum(rest)} ≤ ${capacity}，所以 ` : '因此 ';
    const comparesTo = (region ? region.parts(d.A).length > 1 : d.A.length > 1) ? `(${a})` : a;
    const first = diffEquations(d, nameSum, clue1, clue2, br, region) + br + compare + `${t} ≥ ${comparesTo}。`;
    const extra = [...hits].filter(([, k]) => k > 1);
    const repeats = (region ? region.summands(extra.map(([c, k]) => [c, k - 1]))
      : extra.map(([i, k]) => scaledSum([i], k - 1, nameSum))).join(' + ');
    const targetSum = targetHits ? scaledSum([cell], targetHits, nameSum) : '';
    const extras = [repeats, targetSum].filter(Boolean).join(' + ');
    const squares = groups.map((g, i) => `[${i + 1}] ${nameSum(g)} ≥ 1`).join('；');
    const source = [...d.A, ...d.S].sort((a, b) => a - b);
    const known = d.m1 ? `${d.c1.value} − ${d.m1} = ${d.r1}` : d.r1;
    const squareForms = groups.map(g => ({ form: { terms: g.map(i => [i, 1]), min: 1 } }));
    const cap = { form: { terms: source.map(i => [i, -1]), min: -d.r1 } };
    const omitted = source.filter(i => !hits.has(i));
    const omitExplanation = omitted.length
      ? `未被方块计入的邻格 ${nameSum(omitted)} ≥ 0，所以 ${extras} ≥ ${groups.length - d.r1}。${br}` : '';
    const repBound = extra.length
      ? `重复计入的 ${repeats} ${extra.length === 1 && d.A.length === 1 ? '=' : '≤'} ${scaledSum(d.A, maxRepeat, nameSum)} ≤ ${scaledSum([cell], maxRepeat, nameSum)}，故 `
      : '故 ';
    const second = `按 [Q] 无方，每个编号的 2×2 框至少一雷：${br}${squares}。${br}` +
      `${clue1}的未知邻格和是 ${nameSum(source)} = ${known}。${br}` +
      describeSquareSubtraction(squareForms, [cap], [clue1], nameCell, br, region) + br + omitExplanation + repBound +
      `${scaledSum([cell], targetHits + maxRepeat, nameSum)} ≥ 1，所以 ${t} = 1，目标格必为雷。`;
    return [first, second];
  }

  function describeQuadQuotaConflict(info, clue, nameCell, clueName, br, region) {
    const { groups, need } = info;
    const nameSum = region ? region.sum : cells => sumOf(cells, nameCell);
    const sources = groups.map((g, i) => `[${i + 1}] ${nameSum(g)}${g.length === 1 ? ' 必为雷' : ' ≥ 1'}`);
    const known = clue.value - need;
    return `矛盾：按 [Q] 无方，每个编号方块至少一雷：${br}${sources.join('；')}。${br}` +
      `这些候选格互不重叠，且都在${clueName}的邻格里。它已经有 ${known} 颗雷，只剩 ${clue.value} − ${known} = ${need} 颗，` +
      `而方块至少需要 ${groups.length} 颗（${groups.length} > ${need}）。`;
  }

  function describeCountStep(step, ctx, st, bounds, nameCells, nameClue, nameResult, nameSum, br, region, reference = id => id) {
    const simple=simpleRemainderCard(ctx,step,st,ctx,bounds,1,reference);
    if(simple)return simple.card.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,'');
    if(step.presentation?.type==='shared-demand-conclusion') {
      const parents=step.rule.from.map(r=>Count.read(r,ctx,st,bounds)),groups=parents.slice(0,-1),cap=parents.at(-1),need=groups.reduce((n,p)=>n+p.value,0);
      return `各区域分别计数，合计至少需要 ${need} 份雷计数；共有区域之外至多提供 ${cap.value} 份，因此至少 ${need-cap.value} 份必须来自共有区域。`+
        `共有区域中每颗雷计入 ${groups.length} 次，所以${nameCells(step.bound.cells)}${countWords(step.bound)}。`;
    }
    if(step.rule.type==='joint-cap') {
      const cf=step.rule.exclusion,source=r=>r.kind==='clue'?`线索 ${nameClue(r.cell)}`:`无三连 ${nameCells(r.cells)}`;
      return `${nameCells(step.bound.cells)}同时有雷时，`+cf.trace.map(t=>`由${source(t.ref)}，${nameCells(t.cells)}${t.val?'有雷':'为空'}`).join('；')+
        `，违反${source(cf.conflict)}。因此这两格不能同时有雷，至多一雷。`;
    }
    if(step.rule.type==='reduce-known')return `由结论 ${reference(step.rule.from[0].id)}，扣除已确定的雷与空格后，${nameCells(step.bound.cells)}${countWords(step.bound)}。`;
    if (step.presentation?.type === 'shared-capacity') {
      const parents = step.rule.from.map(r => Count.read(r, ctx, st, bounds)), floor = parents.at(-1);
      const cap = parents.slice(0,-1).reduce((n,p)=>n+p.value,0);
      return parents.slice(0,-1).map((p,i)=>`由结论 ${reference(step.rule.from[i].id)}，${nameCells(p.cells)}至多有 ${p.value} 颗雷`).join('；') +
        `。共有目标格被数两次；其余格 ${nameCells(floor.cells)}恰有 ${floor.value} 颗雷。合计 ${cap} 个名额扣除其余格后只剩 ${cap-floor.value} 个，不足以容纳目标的一颗雷被数两次，因此目标必为空。`;
    }
    if (['source-cover', 'group-switch'].includes(step.rule.type)) {
      const parents = step.rule.from.map(r => Count.read(r, ctx, st, bounds));
      const source = r => r.kind === 'triple' ? `无三连 ${nameCells(r.cells)}` : r.kind === 'clue' ? `线索 ${nameClue(r.cell)}` : r.kind === 'bound' ? `结论 ${reference(r.id)}` : '格数上界';
      const trace = ts => (ts || []).map(t => `由${source(t.ref)}，${nameCells(t.cells)}${t.val === MINE ? '有雷' : '为空'}`).join('；');
      const end = `${nameCells(step.bound.cells)}至多有 ${step.bound.value} 颗雷。`;
      if (step.rule.type === 'group-switch') return `${nameCells(parents[0].cells)}未全为雷时，结合${source(step.rule.from[1])}得${end}${br}` +
        `${nameCells(parents[0].cells)}全为雷时，${step.rule.routes.map(r => trace(r.trace)).join('；')}，也得${end}${br}两种情况涵盖全部可能。`;
      if (step.rule.replacements.length) return step.rule.replacements.map(r => r.comparison
        ? `比较${source(r.comparison.lower)}与${source(r.comparison.upper)}，扣除共有格后，${nameCells([r.low])}的雷数不超过${nameCells([r.high])}；在${source(step.rule.from[r.index])}中替换计数位置，并按重复计数扣除名额，得${end}`
        : `${nameCells([r.low])}有雷时，${trace(r.trace)}，故其雷数不超过${nameCells([r.high])}；在${source(step.rule.from[r.index])}的上界中替换后，${end}`).join(br);
      const weights = new Map(); parents.forEach(p => p.cells.forEach(c => weights.set(c, (weights.get(c) || 0) + 1)));
      const budget = parents.reduce((n, p) => n + p.value, 0);
      return parents.map((p, i) => `由${source(step.rule.from[i])}，${nameCells(p.cells)}至多有 ${p.value} 颗雷`).join('；') +
        `。上界合计为 ${budget}；${new Set(weights.values()).size === 1 ? `每格都计入 ${weights.values().next().value} 次` : '按每格计入次数从少到多占用名额'}，因此只能容纳 ${step.bound.value} 颗雷，得${end}`;
    }
    const isBound = step.kind === 'bound';
    const refs = isBound ? step.rule.from : [step.rule.from];
    const parents = refs.map(ref => Count.read(ref, ctx, st, bounds));
    const describe = (p, i) => {
      const ref = refs[i];
      if (ctx.wall && ref.kind === 'total' && ctx.total === p.value) return `按 [R]，全盘共 ${p.value} 颗雷`;
      if (ref.kind === 'total') return `按 [R]，全盘共 ${ctx.total} 颗雷`+(ctx.total===p.value?'':`，已确定 ${ctx.total-p.value} 颗，还剩 ${p.value} 颗`);
      const group = nameCells(p.cells);
      if (ref.kind === 'quad') return `按 [Q]，方块的候选格 ${group} ${countWords(p)}`;
      if (ref.kind === 'triple') {
        const known = ref.cells.filter(c => st[c] === MINE).length;
        return `按 [T] 无三连，连续三格 ${nameCells(ref.cells)} 至多有 2 颗雷` +
          (known ? `，扣去 ${known} 颗已知雷，未定格 ${group} ${countWords(p)}` : '');
      }
      if (ctx.wall && ref.kind === 'clue') {
        const { clue, count, known } = Count.physicalClue(ctx, st, ref.cell);
        const deducted = known ? `，扣掉 ${known} 颗已知雷` : '';
        return `数墙${nameClue(ref.cell)}的段长和为 ${[...String(clue.value)].join(' + ')} = ${count}${deducted}，未知邻格 ${group} 恰有 ${p.value} 颗雷`;
      }
      if (ref.kind === 'clue') return `线索${nameClue(ref.cell)}的未知邻格 ${group} 恰有 ${p.value} 颗雷`;
      if (ref.kind === 'bound') return `由结论 ${reference(ref.id)}，${group} ${countWords(p)}`;
      return `${group} 共 ${p.cells.length} 格，至多容纳 ${p.value} 颗雷`;
    };
    const sources = parents.map(describe).join('；');
    if (!isBound) {
      const cells = nameCells(step.conclusions.map(c => c.cell));
      return `${sources}，所以 ${cells} ${step.conclusions[0].val === MINE ? '必为雷' : '必为空'}。`;
    }
    const b = step.bound, first = parents[0].value;
    const sum = parents.slice(1).reduce((s, p) => s + p.value, 0);
    if (b.side === 'exact') {
      if(step.rule.type==='source'||step.rule.type==='remainder'&&parents.length===1)return sources+'。';
      if (step.rule.type === 'tight') return `${sources}。${br}` +
        `${nameSum(b.cells)} ≥ ${b.value}，且 ${nameSum(b.cells)} ≤ ${b.value}，所以 ${nameSum(b.cells)} = ${b.value}。`;
      return `${sources}。${br}从精确总数扣去精确子组：${nameSum(b.cells)} = ${first} − ${sum} = ${b.value}。`;
    }
    let reason;
    if (step.rule.type === 'clique') {
      return `${parents.map(p => `${nameSum(p.cells)} ≤ 1`).join('；')}。${br}` +
        `这些格任意两格都不能同时有雷，因此 ${nameSum(b.cells)} ≤ 1。`;
    } else if (step.rule.type === 'source') {
      return `${sources}。`;
    } else if (step.rule.type === 'sum') {
      reason = '这些格组互不重叠，雷数界限可以直接相加';
    } else if (step.rule.type === 'remainder') {
      if (refs[0].kind === 'total' && b.value === 0 && parents.length > 1) {
        reason = parents.length === 2 ? '这个格组占满了剩下的雷' : '这些格组互不重叠，合起来占满了剩下的雷';
        if (ctx.wall) reason += '，余量 ' + parents.map(p => p.value).join(' − ') + ' = 0';
      } else if (parents.length === 1) reason = b.side === 'min'
        ? '所求格组就是剩余邻格，沿用它的雷数下界'
        : '所求格组包含在这条线索的邻格内，沿用它的雷数上限';
      else if (b.side === 'max') reason = `从上限 ${first} 里扣除其他不重叠格组至少占用的 ${sum} 颗雷`;
      else reason = `这组至少要有 ${first} 颗雷，其他格合计最多容纳 ${sum} 颗，剩余格至少有 ${first} − ${sum} = ${b.value} 颗雷`;
    } else {
      const prefix = region ? `${sources}。` : `${sources}。${br}格子的雷值：有雷为 1，无雷为 0。`;
      const result = `所以${nameResult(b.cells)}${countWords(b)}。`;
      const wrap = cells => region && region.parts(cells).length <= 1 ? nameSum(cells) : `(${nameSum(cells)})`;
      const times = (cells, k) => region ? (k === 1 ? nameSum(cells) : `${k} × ${wrap(cells)}`)
        : scaledSum(cells, k, nameSum);
      if (b.side === 'max') {
        const caps = parents.slice(0, -1), needed = parents.at(-1), k = caps.length;
        const shared = times(b.cells, k);
        const other = wrap(needed.cells);
        const combined = caps.map(p => wrap(p.cells)).join(' + ');
        const limit = caps.map(p => p.value).join(' + ');
        const room = caps.reduce((total, p) => total + p.value, 0) - needed.value;
        const equals = k === 2 && needed.cells.length === caps[0].cells.length + caps[1].cells.length - 2 * b.cells.length;
        return `${prefix}${br}共有格 ${nameCells(b.cells)} 在每组里都算一遍，共计 ${k} 次；${k === 2 ? '独有格' : '共有格以外的'} ${nameCells(needed.cells)} ${equals ? '恰好算一次' : '至少算一次'}。${br}` +
          `${shared} + ${other} ${equals ? '=' : '≤'} ${combined} ≤ ${limit}。${br}` +
          `扣掉 ${other} ≥ ${needed.value}，得 ${shared} ≤ ${limit} − ${needed.value} = ${room}。${br}` +
          `共有格的雷数是非负整数，将上界除以 ${k} 并向下取整，得 ${nameSum(b.cells)} ≤ ${b.value}，${result}`;
      }
      const [a, c, cap] = parents;
      const union = step.rule.via === 'union', k = union ? 1 : 2;
      const shared = times(b.cells, k);
      const base = wrap(cap.cells), sum = a.value + c.value;
      const left = a.cells.filter(cell => !b.cells.includes(cell)), right = c.cells.filter(cell => !b.cells.includes(cell));
      const split = `第一组独有格：${nameCells(left) || '无'}；第二组独有格：${nameCells(right) || '无'}；共有格：${nameCells(b.cells)}。`;
      return `${prefix}${split}${br}两组相加时，共有格算两次。${br}` +
        `${wrap(a.cells)} + ${wrap(c.cells)} = ${base} + ${shared} ≥ ${sum}。${br}` +
        `${union ? '并集' : '两组独有格合计'} ${base} ≤ ${cap.value}，相减得 ${shared} ≥ ${sum} − ${cap.value} = ${sum - cap.value}。${br}` +
        (union ? result : `除以 2 并向上取整，得 ${nameSum(b.cells)} ≥ ${b.value}，${result}`);
    }
    const saturated = step.conclusions && b.side === 'min' && b.value === b.cells.length
      ? `，这正好等于剩余的 ${b.cells.length} 个格子，必须全部填满` : '';
    return `${sources}。${reason}${saturated}，所以${nameResult(b.cells)}${countWords(b)}。`;
  }

  // One explanation model for count certificates: cited facts, set operation,
  // resulting bound. Geometry, names and colors are views of those same sets.
  function regionCountExplanation(step, parents, group, notation=null) {
    const total = list => list.reduce((n,p)=>n+p.value,0), b=step.bound, rule=step.rule;
    if(notation?.formula) {
      const {sum,relation,statement}=notation,form=p=>`(${sum(p.cells)})`;
      if(rule.type==='remainder') {
        const [base,...parts]=parents,other=total(parts);
        return `${sum(b.cells)} ${relation(b.side)} ${base.value} − (${parts.map(p=>p.value).join(' + ')||'0'}) = ${base.value-other}。`;
      }
      if(rule.type==='sum')return `${sum(b.cells)} ${relation(b.side)} ${parents.map(p=>p.value).join(' + ')} = ${b.value}。`;
      if(rule.type==='intersection'&&b.side==='min') {
        const groups=parents.slice(0,-1),cap=parents.at(-1),common=form(b),outside=form(cap),needed=total(groups),k=rule.via==='union'?groups.length-1:groups.length;
        return `${groups.map(form).join(' + ')} = ${outside} + ${k} × ${common} ≥ ${groups.map(p=>p.value).join(' + ')} = ${needed}。<br>`+
          `${outside} ≤ ${cap.value}，所以 ${k} × ${common} ≥ ${needed} − ${cap.value} = ${needed-cap.value}。<br>`+
          (b.cells.length===1?`${sum(b.cells)} 只能为 0 或 1，因此 ${sum(b.cells)} = 1。`:`雷数取整数，得到 ${statement(b)}。`);
      }
      if(rule.type==='intersection'&&b.side==='max') {
        const caps=parents.slice(0,-1),floor=parents.at(-1);
        return `${caps.length} × ${form(b)} ≤ ${caps.map(p=>p.value).join(' + ')} − ${floor.value} = ${total(caps)-floor.value}。<br>雷数取整数，得到 ${statement(b)}。`;
      }
    }
    if (rule.type === 'remainder') {
      const [base,...parts]=parents;
      return `从${group(base.cells)}的${base.side==='max' ? '上界' : '所需雷数'} ${base.value} 中，扣除${parts.map(p=>group(p.cells)).join('、')}合计${b.side==='max' ? '至少占用' : '至多容纳'}的 ${total(parts)} 颗雷。`;
    }
    if (rule.type === 'partition-tight') {
      const [whole,...caps]=parents;
      return `${caps.map(p=>group(p.cells)).join('、')}互不重叠，覆盖${group(whole.cells)}；各区上界合计 ${total(caps)}，恰好等于所需的 ${whole.value} 颗雷，因此每区都达到自身上界。`;
    }
    if (rule.type === 'intersection' && b.side==='max') {
      const caps=parents.slice(0,-1), floor=parents.at(-1), budget=total(caps), room=budget-floor.value;
      return `${caps.length} 个区域的上界合计 ${budget}，共有区域${group(b.cells)}里的每颗雷被计入 ${caps.length} 次。` +
        `扣除${group(floor.cells)}至少占用的 ${floor.value} 个名额，只剩 ${room} 个；每颗雷需要 ${caps.length} 个名额，因此共有区域至多容纳 ${b.value} 颗雷。`;
    }
    if(rule.type==='intersection'&&b.side==='min') {
      const groups=parents.slice(0,-1),cap=parents.at(-1),need=total(groups),gap=need-cap.value;
      return `${groups.map(p=>group(p.cells)).join('、')}分别计数，合计至少需要 ${need} 份雷计数。`+
        `共有区域之外的格子只属于其中一个区域，至多提供 ${cap.value} 份；因此至少 ${gap} 份必须由共有区域提供。`+
        (b.cells.length===1 ? `共有区域只有${group(b.cells)}这一格，因此这格必须为雷。` : `共有区域中的每颗雷计入 ${groups.length} 次，所以共有区域至少有 ${b.value} 颗雷。`);
    }
    if(rule.type==='sum')return `这些区域互不重叠，覆盖${group(b.cells)}，将各自上界相加，合计至多有 ${b.value} 颗雷。`;
    if (rule.type==='source-cover') {
      const weights=new Map(); parents.forEach((p,i)=>p.cells.forEach(c=>{
        const r=rule.replacements.find(r=>r.index===i && r.high===c), cell=r ? r.low : c; weights.set(cell,(weights.get(cell)||0)+1);
      }));
      const budget=total(parents), ordered=[...weights.values()].sort((a,c)=>a-c);
      const counts=[...new Set(ordered)].map(k=>`${group([...weights].filter(([,w])=>w===k).map(([c])=>c))}每格计入 ${k} 次`).join('；');
      const retained=rule.replacements.filter(r=>parents[r.index].cells.includes(r.low));
      const why=retained.map(r=>`原计数已经包含${group([r.low])}一次，替换${group([r.high])}的计数后，${group([r.low])}又增加一次；原来那一次仍保留。`).join('');
      const required=ordered.slice(0,b.value+1).reduce((n,k)=>n+k,0);
      return why+`替换用的是雷数不更大的格子，因此替换后的计数仍至多为 ${budget}。${counts}。` +
        (b.value<weights.size ? (weights.size===2 && b.value===1
          ? `${group([...weights.keys()])}各有一颗雷就会被计入 ${required} 次，超过上界 ${budget}；所以不能同时有雷，至多有 1 颗雷。`
          : `每颗雷按所在格的计入次数占用名额。即使先使用计入次数最少的格子，${b.value+1} 颗雷也至少占 ${required} 个名额，超过上界 ${budget}，因此至多有 ${b.value} 颗雷。`) : `所计区域共有 ${weights.size} 格，至多容纳 ${b.value} 颗雷。`);
    }
    return '';
  }

  function renderRegionCountCard(proof, step, st, assumedCells, ctx, bounds, number, reference) {
    const rule=step.rule, parents=rule.from.map(r=>Count.read(r,ctx,st,bounds));
    const comparisons=(rule.replacements || []).filter(r=>r.comparison);
    const refs=[...comparisons.flatMap(r=>[r.comparison.lower,r.comparison.upper].flat()),...rule.from];
    const facts=refs.map(r=>Count.read(r,ctx,st,bounds));
    const labels=labeler(proof.displayLabelCells || [...new Set(proof.root.steps.flatMap(s=>[...(s.bound?.cells||[]),...(s.rule?.replacements||[]).flatMap(r=>[r.low,r.high])]))]);
    facts.forEach(p=>p.cells.forEach(c=>labels.of(c)));
    const names=cells=>cells.map(c=>c===proof.target.cell ? '绿框' : `<b>${escHtml(labels.of(c))}</b>`).join('、');
    const palette=[['blue','#3b82f6'],['gold','#eab308'],['orange','#f97316'],['violet','#8b5cf6'],['mint','#14b8a6'],['rose','#ec4899'],['indigo','#6366f1']];
    const painted=new Map(), key=cells=>[...cells].sort((a,b)=>a-b).join(',');
    const register=cells=>{
      const id=key(cells); if (!painted.has(id)) {
        const i=painted.size,[colorKey,color]=palette[i%palette.length],token=i<palette.length ? regionToken(colorKey) : `<span style="color:${color}">区域 ${i+1}</span>`;
        painted.set(id,{cells,color,token,label:token.replace(/<[^>]*>/g,'')});
      } return painted.get(id).token;
    };
    // A partition has several simultaneous results; other rules have one.
    const results=rule.type==='partition-tight' ? parents.slice(1).map(p=>({...p,side:'exact'})) : [step.bound];
    if(rule.type==='sum')facts.forEach(p=>register(p.cells));
    results.forEach(p=>register(p.cells)); facts.forEach(p=>register(p.cells));
    const visibleCells = new Map([...painted.values()].map(area=>[area,[]]));
    const assigned = new Set();
    for (const area of painted.values()) for (const cell of area.cells) if (!assigned.has(cell)) {
      assigned.add(cell); visibleCells.get(area).push(cell);
    }
    const group=cells=>{
      if(cells.length===1)return names(cells);
      const pieces=new Map();
      for(const c of cells) {
        const area=[...painted.values()].find(p=>p.cells.includes(c));
        if (!pieces.has(area)) pieces.set(area,[]);
        pieces.get(area).push(c);
      }
      return [...pieces].map(([area,part])=>visibleCells.get(area).length > 1 ? `${area.token}中的 ${names(part)}` : names(part)).join('、');
    };
    const clueBadges=new Map(ctx.clues.map((c,i)=>[c.cell,caseBadge(i)]));
    const lines=[...new Map(refs.flatMap(r=>r.kind==='triple' ? [r.cells] : []).map(c=>[key(c),c])).values()];
    const lineColors=lines.map((_,i)=>palette[i%palette.length][1]);
    const source=r=>r.kind==='clue' ? `线索${clueBadges.get(r.cell)}` : r.kind==='bound' ? `结论 ${reference(r.id)}` : r.kind==='capacity' ? '格数上界' :
      `<span style="color:${lineColors[lines.findIndex(l=>sameCells(l,r.cells))]}">${['蓝','金','橙','紫','青','粉','靛'][lines.findIndex(l=>sameCells(l,r.cells))%7]}色无三连</span>`;
    const notation=View.countNotation([...facts,...results],{cellName:c=>`<b>${escHtml(labels.of(c))}</b>`,groupName:group});
    const sentence=(ref,p)=>`由${source(ref)}，${notation.statement(p)}。`;
    const basis=refs.map((r,i)=>sentence(r,facts[i]));
    const operations=comparisons.map(r=>{
      const lowRefs=[r.comparison.lower].flat(),upRefs=[r.comparison.upper].flat();
      const low=lowRefs.map(ref=>Count.read(ref,ctx,st,bounds)),up=upRefs.map(ref=>Count.read(ref,ctx,st,bounds));
      const lowerCells=low.flatMap(p=>p.cells), upperCells=up.flatMap(p=>p.cells),common=[...new Set(lowerCells.filter(c=>upperCells.includes(c)))];
      const weights=cells=>{const map=new Map();cells.forEach(c=>map.set(c,(map.get(c)||0)+1));return map;};
      const lowerWeights=weights(lowerCells),upperWeights=weights(upperCells);
      const describe=map=>[...new Set(map.values())].sort((a,b)=>b-a).map(k=>`${names([...map].filter(([,n])=>n===k).map(([c])=>c))}${k===1?'各计一次':`各计 ${k} 次`}`).join('；');
      const cancelled=new Map(common.map(c=>[c,Math.min(lowerWeights.get(c),upperWeights.get(c))]));
      const sum=list=>list.reduce((n,p)=>n+p.value,0);
      const components=(refs,counts)=>refs.map((ref,i)=>`${source(ref)}给出的${group(counts[i].cells)}${countWords(counts[i])}`).join('；');
      const lowerOrigin=lowRefs.length>1 ? `将以下下界相加：${components(lowRefs,low)}。` : `下界来自${components(lowRefs,low)}。`;
      const upperOrigin=upRefs.length>1 ? `相加的是以下 ${upRefs.length} 条上界：${components(upRefs,up)}。<br>这些上界分别为 ${up.map(p=>p.value).join('、')}，合计 ${sum(up)}。` : `上界来自${components(upRefs,up)}。`;
      return lowerOrigin+`<br>下界这份计数：${describe(lowerWeights)}，至少为 ${sum(low)}。<br>`+
        upperOrigin+`<br>相加后得到上界这份计数：${describe(upperWeights)}，至多为 ${sum(up)}。` +
        `所以上界这份计数不超过下界这份。<br>` +
        (common.length ? `两份计数中同时扣除相同部分：${describe(cancelled)}。` : '两份计数没有相同部分。') +
        `扣除后，上界这边只剩${names([r.low])}一次，下界这边只剩${names([r.high])}一次，因此${names([r.low])}的雷数不超过${names([r.high])}。<br>`+
        `在${source(rule.from[r.index])}中，把${names([r.high])}的那一次计数换成${names([r.low])}，计数只会减小或保持不变，原上界仍然成立。`;
    });
    operations.push(regionCountExplanation(step,parents,group,notation));
    const conclusions=results.map((p,i)=>`${results.length>1 ? String.fromCharCode(97+i)+'. ' : ''}${notation.statement(p)}`).join('；');
    const next=st.slice();(step.conclusions||[]).forEach(x=>next[x.cell]=x.val);
    const text=(notation.formula?'字母表示对应格子的雷数：有雷为 1，空格为 0。<br>':'')+basis.join('<br>')+'<br>'+operations.join('<br>')+'<br>'+`因此${conclusions}。` +
      (step.conclusions?.length ? `区域雷数达到边界，所以${assignmentTitle(step.conclusions,cells=>names(cells))}。` : '');
    const figure=renderFigure(proof,next,{targetCell:proof.target.cell,assumedCells,letters:labels.map,clueBadges,
      countRegions:[...painted.values()].map(area=>({...area,cells:visibleCells.get(area)})).filter(area=>area.cells.length>1),
      lineSets:lines,lineColors,newCells:new Set((step.conclusions||[]).map(x=>x.cell)),
      useCells:new Set(refs.filter(r=>r.kind==='clue').map(r=>r.cell))});
    const css=rule.type==='source-cover' ? 'plogical-capacity' : rule.type==='partition-tight' ? 'pexact-partition' : 'pexchange-count';
    return conclusionCard(figure,number,step.conclusions?.length ? assignmentTitle(step.conclusions,cells=>names(cells)) : conclusions,text,css);
  }

  function renderLogicalCapacityCard(proof, step, st, assumedCells, ctx, bounds, number, reference) {
    const clueBadges = new Map(ctx.clues.map((c, i) => [c.cell, caseBadge(i)]));
    const parents = step.rule.from.map(r => Count.read(r, ctx, st, bounds));
    const traces = step.rule.replacements?.map(r => r.trace || []) || step.rule.routes.map(r => r.trace);
    const comparisons = (step.rule.replacements || []).filter(r => r.comparison).flatMap(r => [r.comparison.lower, r.comparison.upper]);
    const comparisonLines = comparisons.flatMap(r => r.kind === 'bound' ? proof.root.steps.find(s => s.id === r.id)?.rule.from || [] : [r]);
    const lines = [...new Map([...step.rule.from.concat(comparisonLines).filter(r => r.kind === 'triple').map(r => r.cells),
      ...traces.flat().filter(t => t.ref.kind === 'triple').map(t => t.ref.cells)].map(c => [c.join(','), c])).values()];
    const palette = [['蓝', '#3b82f6'], ['橙', '#f97316'], ['紫', '#8b5cf6'], ['青', '#14b8a6'], ['粉', '#ec4899']];
    const lab = labeler([...new Set(proof.root.steps.flatMap(s => [...(s.bound?.cells || []), ...(s.rule?.replacements || []).flatMap(r => [r.low, r.high]), ...(s.rule?.replacements || []).flatMap(r => (r.trace || []).flatMap(t => t.cells))]))]);
    // Register every cell named by the comparison before rendering the grid.
    // lettersList can allocate new labels; doing it afterwards omits badges.
    comparisons.forEach(r => Count.read(r, ctx, st, bounds).cells.forEach(c => lab.of(c)));
    const name = cells => lettersList(cells, lab);
    const lineRef = cells => { const i = lines.findIndex(l => sameCells(l, cells)), p = palette[i % palette.length]; return `<span style="color:${p[1]}">${p[0]}色无三连</span>`; };
    const source = r => r.kind === 'triple' ? lineRef(r.cells) : r.kind === 'bound' ? `结论 ${reference(r.id)}` : r.kind === 'clue' ? `线索${clueBadges.get(r.cell)}` : '区域格数';
    const route = trace => trace.map(t => `由${source(t.ref)}，${name(t.cells)}${t.val === MINE ? '有雷' : '为空'}`).join('；');
    const regionPalette = [['gold','#eab308'],['orange','#f97316'],['violet','#8b5cf6'],['mint','#14b8a6'],['rose','#ec4899'],['indigo','#6366f1'],['lime','#84cc16']];
    const painted = new Map(), key = cells => [...cells].sort((a,b)=>a-b).join(',');
    painted.set(key(step.bound.cells), {cells:step.bound.cells,color:'#3b82f6',label:'蓝区',token:regionToken('blue')});
    const region = cells => {
      const id = key(cells);
      if (!painted.has(id)) {
        const i = painted.size-1, [colorKey,color] = regionPalette[i%regionPalette.length];
        const token = i < regionPalette.length ? regionToken(colorKey) : `<span style="color:${color}">区域 ${i+1}</span>`;
        painted.set(id,{cells,color,label:i<regionPalette.length ? token.replace(/<[^>]*>/g,'') : `区域 ${i+1}`,token});
      }
      return painted.get(id).token;
    };
    comparisons.forEach(r => region(Count.read(r,ctx,st,bounds).cells));
    const figure = renderFigure(proof, st, { targetCell: proof.target.cell, assumedCells, letters: lab.map, clueBadges,
      countRegions: comparisons.length ? [...painted.values()] : [],
      regionColors: new Map(step.bound.cells.map(c => [c, 'blue'])), lineSets: lines,
      lineColors: lines.map((_, i) => palette[i % palette.length][1]), useCells: new Set([...traces.flat().filter(t => t.ref.kind === 'clue').map(t => t.ref.cell), ...comparisons.filter(r => r.kind === 'clue').map(r => r.cell)]) });
    const outcome = `${regionToken('blue')}至多有 ${step.bound.value} 颗雷`;
    if (step.rule.type === 'group-switch') {
      const [left, right] = parents;
      return [
        conclusionCard(figure, number, `${name(left.cells)}未全为雷`, `${name(left.cells)}至多有 ${left.cells.length - 1} 颗雷；由${source(step.rule.from[1])}，${name(right.cells)}至多有 ${right.value} 颗雷。因此${outcome}。`, 'pcapacity-case'),
        conclusionCard(figure, number + 1, `${name(left.cells)}全为雷`, step.rule.routes.map(r => route(r.trace)).join('。<br>') + `。${name(right.cells)}全为空，因此${outcome}。`, 'pcapacity-case'),
        conclusionCard(figure, number + 2, outcome, '以上两种情况涵盖全部可能，蓝区的雷数均不超过这个上界。', 'pcapacity-merge'),
      ].join('');
    }
    const replacements = step.rule.replacements;
    let text;
    if (replacements.length) {
      text = replacements.map(r => {
        const intro = r.comparison ? (() => {
          const lower = Count.read(r.comparison.lower, ctx, st, bounds), upper = Count.read(r.comparison.upper, ctx, st, bounds);
          const common = lower.cells.filter(c => upper.cells.includes(c));
          return `由${source(r.comparison.lower)}，${region(lower.cells)}（${name(lower.cells)}）${countWords(lower)}；由${source(r.comparison.upper)}，${region(upper.cells)}（${name(upper.cells)}）${countWords(upper)}。` +
            (common.length ? `抵消共有格 ${name(common)} 后，` : '两区没有共有格，直接比较雷数，') +
            `${name([r.low])}的雷数不超过${name([r.high])}。`;
        })() : `${name([r.low])}有雷时，${route(r.trace)}。因此${name([r.low])}的雷数不超过${name([r.high])}。`;
        return intro + `可在${source(step.rule.from[r.index])}的计数上界中用${name([r.low])}替换${name([r.high])}。`;
      }).join('<br>');
      const weights = new Map();
      parents.forEach((p,i)=>p.cells.forEach(c=>{
        const replacement = replacements.find(r=>r.index===i && r.high===c), cell=replacement ? replacement.low : c;
        weights.set(cell,(weights.get(cell)||0)+1);
      }));
      const budget=parents.reduce((n,p)=>n+p.value,0), ordered=[...weights.values()].sort((a,b)=>a-b);
      const required=ordered.slice(0,step.bound.value+1).reduce((n,w)=>n+w,0);
      text += `<br>${parents.length===1 ? '原格组的上界' : '各原格组的上界合计'}为 ${budget}。替换后，` +
        [...new Set(weights.values())].sort((a,b)=>b-a).map(w=>`${name([...weights].filter(([,n])=>n===w).map(([c])=>c))}${w===1 ? '各计入一次' : `各计入 ${w} 次`}`).join('；') + '。';
      text += step.bound.value < weights.size ? `按计入次数从少到多放雷，放 ${step.bound.value+1} 颗至少需要 ${required} 个名额，超过上界；因此${region(step.bound.cells)}至多有 ${step.bound.value} 颗雷。`
        : `共有 ${weights.size} 格，因此${region(step.bound.cells)}至多有 ${step.bound.value} 颗雷。`;
    } else {
      const weights = new Map(); parents.forEach(p => p.cells.forEach(c => weights.set(c, (weights.get(c) || 0) + 1)));
      const budget = parents.reduce((n, p) => n + p.value, 0), min = Math.min(...weights.values());
      text = parents.map((p, i) => `由${source(step.rule.from[i])}，${name(p.cells)}至多有 ${p.value} 颗雷`).join('；') + '。<br>';
      text += `这些格组的上界合计为 ${budget}，蓝区每格${new Set(weights.values()).size === 1 ? '都' : '至少'}计入 ${min} 次。`;
      if (new Set(weights.values()).size === 1) text += `蓝区每多一颗雷就占 ${min} 个计数名额，因此至多容纳 ${step.bound.value} 颗雷。`;
      else text += `按每格计入次数从少到多占用名额，只能容纳 ${step.bound.value} 颗雷。`;
    }
    return conclusionCard(figure, number, outcome, text, 'plogical-capacity');
  }

  const sharedCountWriters=new WeakMap();
  function jointCountCard(proof,step,st,ctx,number) {
    const writer=View.createProofWriter(ctx);
    const card=writer.card({number,before:st,css:'pjoint-cap',describe:r=>legacyCapText(step,st,ctx,r)});
    return {card,writer};
  }
  function sharedCountCard(proof,step,st,ctx,bounds,number,reference) {
    if(!sharedCountWriters.has(ctx))sharedCountWriters.set(ctx,View.createProofWriter(ctx));
    const writer=sharedCountWriters.get(ctx),parents=step.rule.from.map(r=>Count.read(r,ctx,st,bounds)),b=step.bound;
    const formula=View.countNotation([...parents,b],{cellName:String,groupName:String}).formula;
    const card=writer.card({number,before:st,conclusions:step.conclusions||[],css:'pexchange-count',describe:r=>{
      const source=ref=>ref.kind==='clue'?r.clue(ref.cell):ref.kind==='triple'?r.line(ref.cells):ref.kind==='bound'?`结论 ${reference(ref.id)}`:'格数上界';
      const text=parents.map((p,i)=>r.citeCount({source:source(step.rule.from[i]),fact:p}));
      const total=parts=>parts.reduce((n,p)=>n+p.value,0);
      if(step.rule.type==='remainder') {
        const [base,...parts]=parents;
        text.push(r.deductCount({source:source(step.rule.from[0]),whole:base,parts,result:b,formula}));
      } else if(step.rule.type==='source-cover'&&step.presentation?.type==='balanced-capacity') {
        const weights=new Map();parents.forEach(p=>p.cells.forEach(c=>weights.set(c,(weights.get(c)||0)+1)));
        const k=Math.max(...weights.values()),budget=total(parents);
        if([...weights.values()].every(n=>n===k)) {
          text.push(r.combineUniform({parts:parents,result:b}));
          text.push(r.integerUpper({cells:b.cells,budget,multiplicity:k,value:b.value}));
        } else {
          const required=[...weights.values()].sort((a,b)=>a-b).slice(0,b.value+1).reduce((n,k)=>n+k,0);
          text.push(`各格按出现次数占用计数名额；${b.value+1} 颗雷至少占 ${required} 个名额，超过总上界 ${budget}，因此${r.count(b)}。`);
        }
      } else if(step.rule.type==='sum') {
        text.push(r.addBounds({parts:parents,result:b,formula}));
      } else if(step.rule.type==='intersection') {
        const groups=parents.slice(0,-1),cap=parents.at(-1);
        text.push(...r.sharedDeficit({groups,cap,result:b,formula}));
      }
      if(step.conclusions?.length)text.push(r.concludeCells({items:step.conclusions}));
      return {title:step.conclusions?.length?'绿框必为雷':r.count(b),text:formula?['字母表示对应格子的雷数：有雷为 1，空格为 0。',...text]:text};
    }});
    return {card,writer};
  }

  function countTripleRelayCard(proof,step,st,ctx,bounds,number,segment) {
    const count=segment.at(-1),whole=Count.read(count.rule.from[0],ctx,st,bounds);
    const parts=count.rule.from.slice(1).map(ref=>Count.read(ref,ctx,st,bounds));
    const byId=new Map(segment.map(s=>[s.id,s])),lines=new Map();
    const visit=ref=>{if(ref.kind==='triple')lines.set(ref.cells.join(','),ref.cells);
      else if(ref.kind==='bound')byId.get(ref.id)?.rule.from.forEach(visit);};
    count.rule.from.slice(1).forEach(visit);
    const link=step.rule.links[0],mines=[link.anchor,link.cell],writer=View.createProofWriter(ctx);
    const card=writer.card({number,before:st,conclusions:step.conclusions,css:'pcount-triple-relay',describe:r=>({
      title:r.cell(step.conclusions[0].cell)+'必为空',text:[
        ...parts.map(p=>r.citeCount({source:[...lines.values()].map(r.line).join('、')||'格数上界',fact:p})),
        r.deductCount({source:r.clue(count.rule.from[0].cell),whole,parts,result:count.bound}),
        r.concludeCells({items:count.bound.cells.map(cell=>({cell,val:1}))}),
        r.tripleEmpty({line:link.cells,mines,empty:step.conclusions[0].cell,known:proof.facts[link.anchor]===1?[link.anchor]:[],nameKnown:true})]})});
    return {card,writer};
  }
  function countDerivationCard(proof,step,st,ctx,bounds,number,segment,reference,assumedCells=[]) {
    if(['count-fill','case-count-unit'].includes(step.rule.type)){
      const writer=View.createProofWriter(ctx),card=writer.card({number,before:st,conclusions:step.conclusions,describe:r=>({
        title:r.conclusionTitle({items:step.conclusions}),text:segment.slice(0,-1).map(s=>{
          const src=s.rule.from?.[0];
          if(s.rule.type==='remainder'&&s.rule.from.length===1&&src.kind==='clue'){
            const mines=ctx.adj[src.cell].filter(c=>st[c]===MINE);
            return `${r.clue(src.cell)}（数值 ${ctx.clues.find(q=>q.cell===src.cell).value}）周围的未定格只有${r.group(ctx.adj[src.cell].filter(c=>st[c]===-1))}${mines.length?'，已有雷在'+r.group(mines):''}。`;
          }
          return describeCountStep(s,ctx,st,bounds,r.group,r.clue,r.group,r.group,' ',null,reference).replace(/线索线索/g,'线索');
        })
      })});return {writer,card};
    }
    if(step.rule.type==='triple-group-exclusion')return countTripleRelayCard(proof,step,st,ctx,bounds,number,segment);
    const writer=View.createProofWriter(ctx),byId=new Map(segment.map(s=>[s.id,s]));
    const assumed=new Set(assumedCells);
    const split=ref=>{
      const child=ref.kind==='bound'?byId.get(ref.id):null;
      return child&&child!==step&&['source','sum'].includes(child.rule.type)?child.rule.from.flatMap(split):[ref];
    };
    const remainder=step.rule.type==='remainder';
    const refs=(remainder?step.rule.from.slice(1):step.rule.from).flatMap(split);
    const parts=refs.map(ref=>Count.read(ref,ctx,st,bounds));
    const wholeRefs=remainder?split(step.rule.from[0]):[];
    const whole=remainder&&Count.read(step.rule.from[0],ctx,st,bounds);
    const card=writer.card({number,before:st,conclusions:step.conclusions,
      reserved:[{cells:step.bound.cells,color:'blue'}],css:'pcount-derivation'+(remainder?' pcount-remainder':''),describe:r=>{
      const text=[],source=ref=>{
        if(ref.kind==='clue')return r.clue(ref.cell);
        if(ref.kind==='bound')return `结论 ${reference(ref.id)}`;
        if(ref.kind==='total')return '总雷数';
        if(ref.kind==='triple') {
          const mines=ref.cells.filter(c=>st[c]===1);
          return r.line(ref.cells)+(mines.length?'及'+mines.map(c=>(proof.facts[c]===1?'盘面已知雷':assumed.has(c)?'本分支假设的雷':'此前推出的雷')+r.cell(c)).join('、'):'');
        }
        return '格数上界';
      };
      const cite=(ref,fact)=>{
        if(ref.kind==='clue') {
          const mines=ctx.adj[ref.cell].filter(c=>st[c]===1);
          text.push(r.clueDebit({clue:ref.cell,value:ctx.clues.find(c=>c.cell===ref.cell).value,
            known:mines.filter(c=>proof.facts[c]===1),assumed:mines.filter(c=>proof.facts[c]!==1&&assumed.has(c)),
            derived:mines.filter(c=>proof.facts[c]!==1&&!assumed.has(c)),unknown:fact.cells}));
        } else text.push(r.citeCount({source:source(ref),fact}));
      };
      if(remainder&&step.bound.side==='min'&&step.bound.value>0&&step.bound.cells.length<=3&&wholeRefs.length===1&&
          wholeRefs[0].kind==='clue'&&refs.length&&refs.every(ref=>['capacity','triple'].includes(ref.kind))) {
        text.push(r.deductCount({source:source(wholeRefs[0]),whole:Count.read({...wholeRefs[0],side:'exact'},ctx,st,bounds),parts,result:step.bound,compact:true,
          reasons:[...refs.filter(ref=>ref.kind==='triple').map(source),...(refs.some(ref=>ref.kind==='capacity')?['格数上界']:[])]}));
        if(step.conclusions?.length)text.push(r.concludeCells({items:step.conclusions}));
        return {title:r.count(step.bound),text};
      }
      if(whole) {
        const wholeParts=wholeRefs.map(ref=>Count.read(ref,ctx,st,bounds));
        wholeRefs.forEach((ref,i)=>cite(ref,wholeParts[i]));
        if(wholeRefs.length>1)text.push(r.addBounds({parts:wholeParts,result:whole}));
      }
      refs.forEach((ref,i)=>cite(ref,parts[i]));
      text.push(remainder?r.deductCount({source:wholeRefs.length===1?source(wholeRefs[0]):'合成的雷数界限',whole,parts,result:step.bound}):r.addBounds({parts,result:step.bound}));
      if(step.conclusions?.length)text.push(r.concludeCells({items:step.conclusions}));
      return {title:r.count(step.bound),text};
    }});
    return {card,writer};
  }

  function renderCountCard(proof, step, st, assumedCells, ctx, bounds, number, reference) {
    const simple=simpleRemainderCard(proof,step,st,ctx,bounds,number,reference);
    if(simple)return simple.writer.html(proof,[simple.card],assumedCells);
    if(proof.root.steps.some(s=>['shared-demand-conclusion','balanced-capacity'].includes(s.presentation?.type))) {
      const {card,writer}=sharedCountCard(proof,step,st,ctx,bounds,number,reference);
      return writer.html(proof,[card],assumedCells);
    }
    if(step.rule.type==='joint-cap') {
      const {card,writer}=jointCountCard(proof,step,st,ctx,number);
      return writer.html(proof,[card],assumedCells);
    }
    if (step.rule.replacements?.some(r=>r.comparison) || proof.root.steps.some(s=>s.rule?.replacements?.some(r=>Array.isArray(r.comparison?.upper))) || ['exchange-subtract','shared-capacity'].includes(step.presentation?.type) ||
        proof.root.steps.some(s=>s.rule?.type==='triple-pivot-cases'||s.presentation?.type==='shared-demand-conclusion') || step.presentation?.type==='exact-partition' && proof.root.steps.some(s=>s.rule?.replacements?.some(r=>r.comparison)))
      return renderRegionCountCard(proof,step,st,assumedCells,ctx,bounds,number,reference);
    if (['exchange-subtract', 'shared-capacity'].includes(step.presentation?.type)) {
      const parents = step.rule.from.map(r => Count.read(r, ctx, st, bounds));
      const lab = labeler([...new Set(proof.root.steps.flatMap(s => [...s.bound.cells, ...(s.rule.replacements || []).flatMap(r => [r.low, r.high])]))]);
      const name = cells => cells.map(c => c === proof.target.cell ? '绿框' : `<b>${escHtml(lab.of(c))}</b>`).join('、');
      const lines = step.rule.from.flatMap(r => r.kind === 'triple' ? [r.cells] : proof.root.steps.find(s => s.id === r.id)?.rule.from.filter(x => x.kind === 'triple').map(x => x.cells) || []);
      const colors = ['#3b82f6', '#f97316'], groups = step.presentation.type === 'shared-capacity' ? parents.slice(0,-1) : parents;
      const regions = new Map(groups.flatMap((p,i)=>p.cells.map(c=>[c,i ? 'orange' : 'blue'])));
      const next = st.slice(); (step.conclusions || []).forEach(x => next[x.cell] = x.val);
      const figure = renderFigure(proof,next,{ targetCell:proof.target.cell,assumedCells,letters:lab.map,regionColors:regions,
        lineSets:lines,lineColors:lines.map((_,i)=>colors[i%2]),newCells:new Set((step.conclusions || []).map(x=>x.cell)) });
      let text;
      if (step.presentation.type === 'exchange-subtract') {
        text = `由<span style="color:${colors[0]}">蓝色无三连</span>，${name(parents[0].cells)}至多有 ${parents[0].value} 颗雷。` +
          `由结论 ${reference(step.rule.from[1].id)}，${name(parents[1].cells)}恰有 ${parents[1].value} 颗雷。扣掉这部分，${name(step.bound.cells)}至多有 ${step.bound.value} 颗雷。`;
      } else {
        const floor = parents.at(-1), cap = parents.slice(0,-1).reduce((n,p)=>n+p.value,0);
        text = parents.slice(0,-1).map((p,i)=>`由结论 ${reference(step.rule.from[i].id)}，${name(p.cells)}至多有 ${p.value} 颗雷`).join('；') + '。<br>' +
          `两组共有的绿框被数了两次，其余格 ${name(floor.cells)}恰有 ${floor.value} 颗雷（结论 ${reference(step.rule.from.at(-1).id)}）。` +
          `合计只有 ${cap} 个雷的名额，扣除其余格后只剩 ${cap-floor.value} 个，容不下绿框的一颗雷被数两次。因此绿框必为空。`;
      }
      return conclusionCard(figure,number,step.conclusions ? '绿框必为空' : `${name(step.bound.cells)}至多有 ${step.bound.value} 颗雷`,text,'pexchange-count');
    }
    if (['source-cover', 'group-switch'].includes(step.rule.type)) return renderLogicalCapacityCard(proof, step, st, assumedCells, ctx, bounds, number, reference);
    if (step.presentation?.type === 'count-remainder') return renderCountRemainderCard(proof, step, st, assumedCells, ctx, bounds, number);
    if (step.presentation?.type === 'exact-partition') {
      const clueBadges = new Map(ctx.clues.map((c, i) => [c.cell, caseBadge(i)]));
      const regions = step.presentation.regions || [Count.read(step.rule.from[1], ctx, st, bounds), step.bound];
      const lines = step.presentation.lines;
      const palette = [['blue', '蓝', '#3b82f6'], ['orange', '橙', '#f97316'], ['violet', '紫', '#8b5cf6'],
        ['mint', '青', '#14b8a6'], ['gold', '金', '#eab308'], ['rose', '粉', '#ec4899'], ['indigo', '靛', '#6366f1'], ['lime', '绿', '#84cc16']];
      const regionColors = new Map(regions.flatMap((g, i) => g.cells.map(c => [c, palette[i % palette.length][0]])));
      const tokens = regions.map((_, i) => regionToken(palette[i % palette.length][0]));
      const source = Count.read(step.rule.from[0], ctx, st, bounds);
      const next = st.slice(); for (const x of step.conclusions || []) next[x.cell] = x.val;
      const figure = renderFigure(proof, next, { targetCell: proof.target.cell, assumedCells, regionColors, clueBadges,
        newCells: new Set((step.conclusions || []).map(x => x.cell)),
        useCells: new Set(step.rule.from[0].kind === 'clue' ? [step.rule.from[0].cell] : []), lineSets: lines, lineColors: lines.map(cells => {
          const i = regions.findIndex(g => cells.filter(c => st[c] === -1).every(c => g.cells.includes(c)));
          return i < 0 ? '#94a3b8' : palette[i % palette.length][2];
        }) });
      const ruleSource = (g, i) => {
        const [colorKey, label, color] = palette[i % palette.length];
        const related = lines.filter(line => {
          const unknown = line.filter(c => st[c] === -1);
          return unknown.length && unknown.every(c => g.cells.includes(c));
        });
        if (!related.length) {
          const ref = step.rule.from.slice(1).find(r => sameCells(Count.read(r, ctx, st, bounds).cells, g.cells));
          return ref?.kind === 'bound' ? `结论 ${reference(ref.id)}` : g.value === g.cells.length ? '区域格数' : '已有计数约束';
        }
        return `<span style="color:${color}">${label}色无三连</span>` +
          (related.some(line => line.some(c => st[c] === MINE)) ? '及已知雷' : '');
      };
      const known = step.rule.from[0].kind === 'clue' ? ctx.clues.find(c => c.cell === step.rule.from[0].cell).value - source.value : 0;
      const description = describeExactPartition(regions, source.value, tokens, ruleSource, '<br>', known);
      const { title, text } = description;
      return conclusionCard(figure, number, title, text.replace(/^线索/, `线索${clueBadges.get(step.rule.from[0].cell) || ''}`), 'pexact-partition');
    }
    if (proof.root.steps.some(s => s.rule?.type === 'clique') &&
        (step.rule.type === 'clique' || (step.rule.type === 'remainder' && step.conclusions &&
          step.rule.from.length === 2 && step.rule.from[0].kind === 'clue')))
      return renderCliqueCountCard(proof, step, st, assumedCells, ctx, bounds, number, reference);
    const isBound = step.kind === 'bound';
    const refs = isBound ? step.rule.from : [step.rule.from];
    const cells = isBound ? step.bound.cells : step.conclusions.map(c => c.cell);
    const parents = refs.map(ref => Count.read(ref, ctx, st, bounds));
    const hasOneMine = fact => fact.side === 'min' && fact.value === 1 && fact.cells.length > 1;
    const groupRegions = parents.filter(hasOneMine).map(fact => fact.cells);
    const purpleResult = isBound && hasOneMine(step.bound);
    if (purpleResult) groupRegions.push(cells);
    const lab = labeler([...cells, ...parents.flatMap((p, i) =>
      refs[i].kind === 'total' && step.rule.type !== 'intersection' ? [] : p.cells),
      ...refs.filter(ref => ref.kind === 'triple').flatMap(ref => ref.cells)]);
    const use = [...new Set(refs.filter(r => r.kind === 'clue').map(r => r.cell))];
    const badges = new Map(ctx.clues.filter(c => use.includes(c.cell)).map(c => [c.cell, caseBadge(ctx.clues.findIndex(x => x.cell === c.cell))]));
    const next = st.slice();
    for (const x of step.conclusions || []) next[x.cell] = x.val;
    const opts = {
      targetCell: proof.target.cell, assumedCells,
      useCells: new Set(use), clueBadges: badges,
      groupRegions, quadTops: refs.filter(ref => ref.kind === 'quad').map(ref => ref.top),
      focusCells: new Set(refs.filter(ref => ref.kind === 'triple').flatMap(ref => ref.cells)),
      newCells: new Set((step.conclusions || []).map(x => x.cell)),
    };
    const figure = renderFigure(proof, next, {
      ...opts, letters: lab.map, outlineUnmarkedLetters: true, boundCells: isBound && !purpleResult ? new Set(cells) : null,
    });
    const text = describeCountStep(step, ctx, st, bounds,
      cells => lettersList(cells, lab), c => `<b>${badges.get(c)}</b>`,
      cells => purpleResult ? `紫框里的 ${lettersList(cells, lab)} ` : '蓝框',
      cells => sumOf(cells, c => `<b>${escHtml(lab.of(c))}</b>`), '<br>', null, reference);
    const shown = parents.filter((_, i) => refs[i].kind !== 'total' || step.rule.type === 'intersection');
    const region = formulaRegions([cells, ...shown.map(p => p.cells),
      ...refs.filter(ref => ref.kind === 'triple').map(ref => ref.cells)].map(unitTerms), proof.target.cell,
      ['shared', 'blue', 'orange', ...FORMULA_COLORS.filter(c => !['shared', 'blue', 'orange'].includes(c))]);
    const colorFigure = renderFigure(proof, next, { ...opts, ...region.figure });
    const colorText = describeCountStep(step, ctx, st, bounds, region.group, c => `<b>${badges.get(c)}</b>`,
      cells => `${region.group(cells)} `, region.sum, '<br>', region, reference);
    const outcome = step.conclusions ? assignmentTitle(step.conclusions, region.group)
      : `${region.group(cells)} ${countWords(step.bound)}`;
    return conclusionCard(colorFigure, number, outcome, colorText, 'pformula', formulaDetails(figure, text));
  }

  function renderCliqueCountCard(proof, step, st, assumedCells, ctx, bounds, number, reference) {
    const lab = labeler(proof.root.steps.flatMap(s => s.bound?.cells || []));
    const sum = cells => sumOf([...lab.map.keys()].filter(c => cells.includes(c)), c => `<b>${escHtml(lab.of(c))}</b>`);
    const name = c => `<b>${escHtml(lab.of(c))}</b>`;
    const parents = step.rule.from.map(ref => Count.read(ref, ctx, st, bounds));
    const next = st.slice(); for (const x of step.conclusions || []) next[x.cell] = x.val;
    const fromClue = step.rule.from.find(ref => ref.kind === 'clue');
    const regionColors = new Map(step.bound.cells.map(c => [c, 'blue']));
    const figure = renderFigure(proof, next, { targetCell: proof.target.cell, assumedCells,
      letters: lab.map, regionColors, lineSets: step.rule.from.filter(ref => ref.kind === 'triple').map(ref => ref.cells),
      useCells: new Set(fromClue ? [fromClue.cell] : []), newCells: new Set((step.conclusions || []).map(x => x.cell)) });
    let title, text;
    if (step.rule.type === 'clique') {
      title = `${sum(step.bound.cells)} ≤ 1`;
      text = `沿图中连线：${parents.map(p => `${sum(p.cells)} ≤ 1`).join('；')}。<br>` +
        `任意两格都不能同时有雷，因此 <b>${sum(step.bound.cells)} ≤ 1</b>。`;
    } else {
      const clue = ctx.clues.find(c => c.cell === fromClue.cell), whole = parents[0], cap = parents[1];
      title = `${name(step.conclusions[0].cell)} 必为雷`;
      text = `线索 ${clue.value} 扣去 ${clue.value - whole.value} 颗已知雷：<b>${sum(whole.cells)} = ${whole.value}</b>。<br>` +
        `由结论 ${reference(step.rule.from[1].id)}，${sum(cap.cells)} ≤ ${cap.value}。<br>` +
        `${sum(step.bound.cells)} ≥ ${whole.value} − ${cap.value} = ${step.bound.value}，所以 ${name(step.conclusions[0].cell)} = 1。`;
    }
    return conclusionCard(figure, number, title, text, 'pclique-count');
  }

  function describeTripleCover(info, nameCells, nameCell, reference, br = ' ') {
    const anchors = [...new Set(info.links.map(link => link.anchor))];
    return `由结论 ${reference}，${nameCells(info.group.cells)}${countWords(info.group)}。${br}` +
      `${nameCells(anchors)} 已知为雷。${br}` +
      `图中连线覆盖了该格组的全部候选雷位，每条都包含目标格和一颗已知雷。${br}` +
      `该格组中的雷与对应已知雷共同排除了目标格有雷，故目标格必为空。`;
  }

  function renderTripleCoverCard(proof, step, st, assumedCells, ctx, bounds, number, reference) {
    const info = Count.inspectTripleCover(step.rule, ctx, st, bounds);
    const compact = proof.root.steps.some(s => s.kind === 'bound' && s.id === step.rule.from.id && s.presentation?.type === 'count-remainder');
    const groupColor = compact ? 'gold' : 'blue';
    const anchors = [...new Set(info.links.map(link => link.anchor))];
    const regionColors = new Map([...info.group.cells.map(c => [c, groupColor]), ...anchors.map(c => [c, 'orange'])]);
    const next = st.slice(); next[step.rule.target] = SAFE;
    const figure = renderFigure(proof, next, { targetCell: proof.target.cell, assumedCells, regionColors,
      groupRegions: [info.group.cells], lineSets: info.links.map(link => link.cells),
      ...(compact ? { lineColors: info.links.map((_, i) => ['#3b82f6', '#8b5cf6', '#f97316', '#14b8a6'][i % 4]) } : {}),
      newCells: new Set([step.rule.target]) });
    const name = c => c === step.rule.target ? '绿框' : cellsName(proof.N, [c]);
    const groupName = cells => sameCells(cells, info.group.cells) ? regionToken(groupColor) :
      sameCells(cells, anchors) ? regionToken('orange') : cellsName(proof.N, cells);
    const text = compact ? `由结论 ${reference(step.rule.from.id)}，${regionToken(groupColor)}至少有 ${info.group.value} 颗雷。<br>` +
      `由${info.links.map((_, i) => {
        const [label, color] = [['蓝', '#3b82f6'], ['紫', '#8b5cf6'], ['橙', '#f97316'], ['青', '#14b8a6']][i % 4];
        return `<span style="color:${color}">${label}色无三连</span>`;
      }).join('、')}，${regionToken(groupColor)}中任一候选有雷，都能与对应旗子一起排空绿框。<br>因此绿框必为空。`
      : describeTripleCover(info, groupName, name, reference(step.rule.from.id), '<br>');
    return conclusionCard(figure, number, '绿框必为空', text, 'ptriple-cover');
  }

  function describeTriplePack(info, source, nameGroup, nameCell, br = ' ') {
    const labels = info.groups.map((g, i) => nameGroup(g.group, i));
    const sizes = info.groups.map(g => g.group.length - 1);
    const arithmetic = [...sizes, ...(info.outside.length ? [info.outside.length] : [])].join(' + ');
    const anchors = [...new Set(info.groups.flatMap(g => g.anchors))];
    return `${source}，${info.source.cells.map(nameCell).join('、')} 至少需要 ${info.source.value} 颗雷。${br}` +
      `分成互不重叠的候选全雷组：${labels.map((label, i) => `${label}（${info.groups[i].group.length} 格）`).join('、')}。${br}` +
      `每组都留一个空位的总容量只有 ${arithmetic} = ${info.capacity} 颗雷` +
      (info.outside.length ? `（另 ${info.outside.length} 个未分组格按全雷计算）` : '') +
      `，小于所需的 ${info.source.value} 颗雷。由抽屉原理，至少一个候选组全为雷。${br}` +
      (anchors.length ? `${anchors.map(nameCell).join('、')} 已知为雷。${br}` : '') +
      `沿图中连线，每个候选组的全雷条件都与绿框` +
      (anchors.length ? '及所需的已知雷' : '') + `构成三连，排除了绿框有雷。${br}` +
      `至少一个全雷条件成立，故绿框必为空。`;
  }

  function renderTriplePackCard(proof, step, st, assumedCells, ctx, bounds, number, reference) {
    const info = Count.inspectTriplePack(step.rule, ctx, st, bounds);
    const palette = ['blue', 'orange', 'violet', 'gold', 'shared'];
    const regionColors = new Map();
    info.groups.forEach((g, i) => g.group.forEach(c => regionColors.set(c, palette[i % palette.length])));
    const anchors = [...new Set(info.groups.flatMap(g => g.anchors))];
    anchors.forEach(c => regionColors.set(c, 'gold'));
    const lab = labeler([...info.source.cells, ...anchors]);
    const name = c => c === step.rule.target ? '绿框' : `<b>${escHtml(lab.of(c))}</b>`;
    const from = step.rule.from;
    const clue = from.kind === 'clue' && ctx.clues.find(c => c.cell === from.cell);
    const source = clue ? `线索 ${clue.value} 扣去 ${clue.value - info.source.value} 颗已知雷`
      : `由结论 ${reference(from.id)}`;
    const next = st.slice(); next[step.rule.target] = SAFE;
    const figure = renderFigure(proof, next, { targetCell: proof.target.cell, assumedCells, regionColors,
      letters: lab.map, useCells: new Set(clue ? [clue.cell] : []),
      lineSets: info.groups.map(g => g.cells), newCells: new Set([step.rule.target]) });
    const text = describeTriplePack(info, source, (cells, i) => regionToken(palette[i % palette.length]), name, '<br>');
    return conclusionCard(figure, number, '绿框必为空', text, 'ptriple-pack');
  }

  function describeTripleClique(info, source, nameGroup, br = ' ', nameSum, exact = false, lineRef = () => '图中三连线') {
    const sum = cells => nameSum ? nameSum(cells) : cells.map(c => nameGroup([c])).join(' + ');
    const lines = [`${source}：<b>${sum(info.source.cells)} ${exact ? '=' : '≥'} ${info.source.value}</b>。`,
      `要证明至少一组全雷：${info.groups.map(g => nameGroup(g.group)).join('、')}。`];
    const nativePairs = info.edges.map(e => e.cells.filter(c => info.source.cells.includes(c)));
    if (nativePairs.length) lines.push(`已有约束：${nativePairs.map((p, i) => `${sum(p)} ≤ 1（${lineRef(info.edges[i].cells)}，扣去已知雷）`).join('；')}。`);
    lines.push(`先计算每个候选组都未填满时的容量：${info.groups.map(g =>
      `${sum(g.group)} ${g.group.length === 1 ? '= 0' : '≤ ' + (g.group.length - 1)}`).join('；')}。这些是本步的临时计算条件，不是已知落子。`);
    const caps = [];
    for (const cells of info.cliques) {
      lines.push(`${nameGroup(cells)} 任意两格都不能同时有雷（由${cliqueOrigins(cells)}），所以 ${sum(cells)} ≤ 1。`);
      caps.push(1);
    }
    for (const region of info.regions || []) {
      let current = region.seed.kind === 'triple'
        ? region.seed.cells.filter(c => region.cells.includes(c)) : [...region.seed.cells];
      const origins = region.seed.kind === 'triple' ?
        (2 - (region.seedKnown?.length || 0) > current.length ? `${current.length} 个未定格的容量` :
          `${lineRef(region.seed.cells)}的无三连约束${region.seedKnown?.length ? '及已知雷 ' + nameGroup(region.seedKnown) : ''}`) :
        cliqueOrigins(current);
      lines.push(`起始格组：${sum(current)} ≤ ${region.cap}（仅由${origins}）。`);
      for (const t of region.trace) {
        const known = t.blocked.filter(c => nativePairs.some(p => p.includes(c) && p.includes(t.pivot)));
        const conditional = t.blocked.filter(c => !known.includes(c));
        const reasons = [known.length && known.map(c => {
          const edge = info.edges.find(e => e.cells.includes(c) && e.cells.includes(t.pivot));
          return `${nameGroup([c])} 由${lineRef(edge.cells)}及已知雷排空`;
        }).join('；'), conditional.length && conditional.map(c => {
          const group = info.groups.find(g => g.group.length === 2 && g.group.includes(c) && g.group.includes(t.pivot));
          return `${nameGroup([c])} 由 ${sum(group.group)} ≤ 1 的临时条件排空`;
        }).join('；')].filter(Boolean).join('；');
        const next = [...current, t.pivot];
        const pivot = sum([t.pivot]);
        lines.push(`加入 ${pivot}：${pivot} = 1 时，${reasons}，只剩${t.rest.length ? ' ' + nameGroup(t.rest) : '零个其他格'}能容纳雷。` +
          `计入 ${pivot} 的一雷，<b>${sum(next)} ≤ 1 + ${t.rest.length} = ${1 + t.rest.length} ≤ ${t.cap}</b>。`);
        lines.push(`${pivot} = 0 时，${sum(next)} = ${sum(current)} ≤ ${t.cap}。` +
          `因此 ${pivot} 取 0 或 1，都有 <b>${sum(next)} ≤ ${t.cap}</b>。`);
        current = next;
      }
      caps.push(region.cap);
    }
    lines.push(`这些计数区域互不重叠，未分入区域的候选单格在本次计算中为空。` +
      `总容量 ≤ ${caps.join(' + ') || '0'} = ${info.capacity}，不足线索所需的 ${info.source.value} 颗雷。`);
    lines.push(`<b>因此至少一个候选组全雷</b>。${info.groups.map(g => `${nameGroup(g.group)} 全雷时由${lineRef(g.cells)}排除绿框有雷`).join('；')}，故绿框必为空。`);
    return lines.join(br);
    function cliqueOrigins(cells) {
      const refs = new Set();
      for (let i = 0; i < cells.length; i++) for (const c of cells.slice(i + 1)) {
        const edge = info.edges.find(e => e.cells.includes(cells[i]) && e.cells.includes(c));
        if (edge) refs.add(`${lineRef(edge.cells)}及已知雷`);
        else {
          const group = info.groups.find(g => g.group.length === 2 && g.group.includes(cells[i]) && g.group.includes(c));
          if (group) refs.add(`${sum(group.group)} ≤ 1 的临时条件`);
        }
      }
      return refs.size ? [...refs].join('、') : '单格容量';
    }
  }

  function renderTripleCliqueCard(proof, step, st, assumedCells, ctx, bounds, number, reference) {
    const info = Count.inspectTripleClique(step.rule, ctx, st, bounds);
    const colors = ['blue', 'orange', 'violet', 'gold', 'shared'], regionColors = new Map(info.source.cells.map(c => [c, 'shared']));
    info.groups.forEach((g, i) => g.group.forEach(c => regionColors.set(c, colors[i % colors.length])));
    const lines = [...info.groups.map(g => g.cells), ...info.edges.map(e => e.cells),
      ...(info.regions || []).filter(r => r.seed.kind === 'triple').map(r => r.seed.cells)];
    const palette = [['蓝', '#4ea3ff'], ['橙', '#ff9f43'], ['青', '#2fe0c8'], ['紫', '#c08cff'],
      ['粉', '#ff87b3'], ['绿', '#93d65b'], ['黄', '#e9c85b'], ['灰', '#b7c4d5']];
    const lineRef = cells => {
      const index = lines.findIndex(line => line.length === cells.length && line.every(c => cells.includes(c)));
      const [label, color] = palette[Math.max(0, index) % palette.length];
      return `<b style="color:${color}">${label}线</b>`;
    };
    const anchors = [...new Set(lines.flat().filter(c => st[c] === MINE))];
    anchors.forEach(c => regionColors.set(c, 'gold'));
    const lab = labeler([...info.source.cells, ...anchors]), from = step.rule.from;
    const clue = from.kind === 'clue' && ctx.clues.find(c => c.cell === from.cell);
    const source = clue ? `线索 ${clue.value} 扣去 ${clue.value - info.source.value} 颗已知雷` : `由结论 ${reference(from.id)}`;
    const nameGroup = cells => `〔${lettersList(cells, lab)}〕`;
    const next = st.slice(); next[step.rule.target] = SAFE;
    const figure = renderFigure(proof, next, { targetCell: proof.target.cell, assumedCells, regionColors,
      letters: lab.map, lineSets: lines, lineColors: lines.map((_, i) => palette[i % palette.length][1]),
      useCells: new Set(clue ? [clue.cell] : []), newCells: new Set([step.rule.target]) });
    const sum = cells => sumOf([...lab.map.keys()].filter(c => cells.includes(c)), c => `<b>${escHtml(lab.of(c))}</b>`);
    return conclusionCard(figure, number, '绿框必为空',
      describeTripleClique(info, source, nameGroup, '<br>', sum, Boolean(clue), lineRef), 'ptriple-clique');
  }

  function describeTripleForward(info, name, br = ' ', lineRef = () => '无三连约束', reference = id => id,
    regionName = cells => cells.map(name).join('、') + ' 所在区域', groupReference = null) {
    const sum = cells => cells.map(name).join(' + ');
    return `${groupReference != null ? `由结论 ${groupReference}，` : ''}${sum(info.group.cells)} ${info.group.side === 'exact' ? '=' : '≥'} ${info.group.value}。${br}` +
      info.routes.map(route => `若 ${name(route.start)} 有雷，则` + route.trace.map(t => {
        const source = t.ref.kind === 'bound' ? `结论 ${reference(t.ref.id)}`
          : t.ref.kind === 'clue' ? '线索' : lineRef(t.ref.cells);
        const conclusion = t.cells.map(name).join('、') + (t.val === MINE ? ' 有雷' : ' 无雷');
        if (t.ref.kind === 'bound' && t.cells.length > 1)
          return `由结论 ${reference(t.ref.id)}，${regionName(t.cells)}恰有 ${t.remaining} 颗雷，因此 ${conclusion}`;
        if (t.cells.length === 1) return `由${source}，${conclusion}`;
        return `由${source}扣去已知雷与前面推出的雷，${sum(t.cells)} ${t.ref.kind !== 'triple' ? '=' : '≤'} ${t.remaining}，所以 ${conclusion}`;
      }).join('；') + '。').join(br) +
      `${br}至少一个候选有雷，而每个候选有雷都能推出绿框无雷，故绿框必为空。`;
  }
  function refutationLetters(proof) {
    const step = proof.root.steps.find(s => s.presentation?.type === 'count-remainder' && !s.presentation.hidden);
    const source = step?.rule.from[0].cell, adj = Core.buildAdj(proof.N);
    const cells = source == null ? [] : adj[source].filter(c => proof.facts[c] === -1);
    const other = proof.clues.find(c => adj[c.cell].includes(proof.target.cell));
    const far = cells.filter(c => !other || !adj[other.cell].includes(c));
    const lines = proof.root.steps.flatMap(s => s.rule.from?.filter?.(r => r.kind === 'triple').flatMap(r => r.cells) || s.rule.links?.flatMap(r => r.cells) || []);
    return labeler([...far, ...cells.filter(c => !far.includes(c)), ...lines.filter(c => c !== proof.target.cell)]);
  }

  function countParts(ref, steps) {
    const s = ref.kind === 'bound' && steps.find(s => s.id === ref.id);
    return s?.rule?.type === 'sum' ? s.rule.from.flatMap(r => countParts(r, steps)) : [ref];
  }

  function countRegionDisplay(proof, st, ctx, refs, steps, established, assumedCells) {
    const clueBadges = new Map(ctx.clues.map((c, i) => [c.cell, caseBadge(i)]));
    const palette = [['blue', '蓝', '#3b82f6'], ['orange', '橙', '#f97316'], ['violet', '紫', '#8b5cf6'], ['mint', '青', '#14b8a6']];
    const lab = refutationLetters(proof), name = c => c === proof.target.cell ? '绿框' : `<b>${escHtml(lab.of(c))}</b>`;
    const parts = refs.map(ref => Count.read(ref, ctx, st, established)), regionColors = new Map(), lines = [], lineColors = [], reasons = [];
    parts.forEach((p, i) => {
      const [colorKey, colorName, color] = palette[i % palette.length], region = regionToken(colorKey);
      p.cells.forEach(c => regionColors.set(c, colorKey));
      const step = refs[i].kind === 'bound' && steps.find(s => s.id === refs[i].id);
      const source = step?.rule?.from?.[0] || refs[i];
      if (source.kind === 'triple') {
        lines.push(source.cells); lineColors.push(color);
        reasons.push(`由<span style="color:${color}">${colorName}色无三连</span>` +
          (source.cells.some(c => st[c] === MINE) ? '及当前确定的雷' : '') + `，${region}至多有 ${p.value} 颗雷`);
      } else if (source.kind === 'clue') {
        reasons.push(`由线索${clueBadges.get(source.cell)}扣去当前确定的雷，${region}${p.value === 0 ? '无雷' : `至多有 ${p.value} 颗雷`}`);
      } else if (refs[i].kind === 'capacity') reasons.push(`${region}共 ${p.cells.length} 格，至多有 ${p.cells.length} 颗雷`);
      else {
        const prior = steps.filter(s => s.id < step?.id), establishedBefore = new Map(prior.map(s => [s.id, s.bound]));
        const reason = step ? describeCountStep(step, ctx, st, establishedBefore,
          cells => cells.map(name).join('、'), c => cellsName(ctx.N, [c]), () => region,
          cells => cells.map(name).join(' + '), '<br>', null) : '由已有格组计数约束';
        reasons.push(`${reason}<br>因此${region}至多有 ${p.value} 颗雷`);
      }
    });
    return { name, reasons, parts, opts: { targetCell: proof.target.cell, assumedCells, letters: lab.map, regionColors,
      useCells: new Set(ctx.clues.map(c => c.cell)), clueBadges, lineSets: lines, lineColors } };
  }

  function simpleRefutationCard(proof,item,st,ctx,bounds,number) {
    const writer=View.createProofWriter(ctx),isConflict=item.type==='count-capacity-conflict';
    const card=writer.card({number,before:st,conclusions:item.conclusions||[],css:isConflict?'pcount-conflict':item.kind==='bound'?'pcount-remainder':'ptriple-batch',describe:r=>{
      const debit=cell=>{
        const q=ctx.clues.find(q=>q.cell===cell),adj=ctx.adj[cell],mines=adj.filter(c=>st[c]===1);
        return r.clueDebit({clue:cell,value:q.value,known:mines.filter(c=>proof.facts[c]===1),assumed:mines.filter(c=>proof.facts[c]!==1&&c===proof.target.cell),derived:mines.filter(c=>proof.facts[c]!==1&&c!==proof.target.cell),unknown:adj.filter(c=>st[c]===-1)});
      };
      if(item.kind==='derive')return {title:r.conclusionTitle({items:item.conclusions}),text:item.rule.links.map(l=>r.tripleEmpty({line:l.cells,mines:l.cells.filter(c=>st[c]===1),empty:l.cell,known:l.cells.filter(c=>proof.facts[c]===1),nameKnown:true}))};
      const steps=isConflict?item.caps:proof.root.steps,prior=isConflict?Count.inspectCountConflict(item,ctx,st).established:bounds;
      const expand=ref=>{const s=ref.kind==='bound'&&steps.find(s=>s.id===ref.id);return s?.rule?.type==='sum'?s.rule.from.flatMap(expand):s?.rule?.type==='source'?s.rule.from:[ref];};
      const refs=(isConflict?[item.from]:item.rule.from.slice(1)).flatMap(expand),parts=refs.map(ref=>Count.read(ref,ctx,st,prior)),text=[];
      for(let i=0;i<refs.length;i++) {
        const ref=refs[i],s=ref.kind==='bound'&&steps.find(s=>s.id===ref.id),source=s?.rule?.from[0]||ref;
        if(source.kind==='clue')text.push(debit(source.cell));
        else if(source.kind==='triple') {
          const mines=source.cells.filter(c=>st[c]===1),supports=mines.map(c=>c===proof.target.cell?'反设'+r.cell(c)+'有雷':proof.facts[c]===1?'盘面已知雷'+r.cell(c):'此前推出的雷'+r.cell(c));
          text.push(r.citeCount({source:r.line(source.cells)+(supports.length?'及'+supports.join('、'):''),fact:parts[i]}));
        } else text.push(r.citeCount({source:'格数上界',fact:parts[i]}));
      }
      const cell=isConflict?item.clue.cell:item.rule.from[0].cell;
      text.push(debit(cell));
      if(isConflict) {
        const info=Count.inspectCountConflict(item,ctx,st);
        text.push(`这些区域互不重叠，未定邻格合计至多有 ${info.cap.value} 颗雷，但${r.clue(cell)}仍需 ${info.source.need} 颗雷，矛盾。`);
        return {title:'矛盾：剩余格容不下所需雷数',text};
      }
      const whole=Count.read(item.rule.from[0],ctx,st,prior);
      text.push(`其他区域互不重叠，合计至多有 ${parts.reduce((n,p)=>n+p.value,0)} 颗雷；${r.group(item.bound.cells)}至少有 ${whole.value} − ${parts.reduce((n,p)=>n+p.value,0)} = ${item.bound.value} 颗雷。`,r.concludeCells({items:item.conclusions}));
      return {title:r.conclusionTitle({items:item.conclusions}),text};
    }});
    return {card,writer};
  }

  function renderCountRemainderCard(proof, step, st, assumedCells, ctx, bounds, number) {
    if(step.presentation?.simple){const {card,writer}=simpleRefutationCard(proof,step,st,ctx,bounds,number);return writer.html(proof,[card],assumedCells);}
    const refs = step.rule.from.slice(1).flatMap(ref => countParts(ref, proof.root.steps));
    const display = countRegionDisplay(proof, st, ctx, refs, proof.root.steps, bounds, assumedCells);
    const source = Count.read(step.rule.from[0], ctx, st, bounds), cap = display.parts.reduce((n, p) => n + p.value, 0);
    const conclusions = step.conclusions || [];
    const next = st.slice(); conclusions.forEach(x => { next[x.cell] = x.val; });
    step.bound.cells.forEach(c => display.opts.regionColors.set(c, 'gold'));
    const result = conclusions.length ? conclusions.map(x => display.name(x.cell) + (x.val === MINE ? '有雷' : '无雷')).join('、')
      : `${regionToken('gold')}至少有 ${step.bound.value} 颗雷`;
    const text = display.reasons.join('；') + '。<br>' +
      `这些区域互不重叠，合计至多有 ${cap} 颗雷。线索${display.opts.clueBadges.get(step.rule.from[0].cell)}还需 ${source.value} 颗雷，` +
      `因此剩下的${regionToken('gold')}至少有 ${step.bound.value} 颗雷。` +
      (conclusions.length ? `正好占满 ${step.bound.cells.length} 格，所以${result}。` : '');
    return conclusionCard(renderFigure(proof, next, { ...display.opts, newCells: new Set(conclusions.map(x => x.cell)) }), number, result, text, 'pcount-remainder');
  }

  function renderTripleBatchCard(proof, step, st, assumedCells, number) {
    if(proof.root.steps.some(s=>s.presentation?.simple)){const {card,writer}=simpleRefutationCard(proof,step,st,{...proof,adj:Core.buildAdj(proof.N)},new Map(),number);return writer.html(proof,[card],assumedCells);}
    const lab = refutationLetters(proof), palette = [['蓝', '#3b82f6'], ['橙', '#f97316'], ['紫', '#8b5cf6']];
    const name = c => c === proof.target.cell ? '绿框' : `<b>${escHtml(lab.of(c))}</b>`;
    const next = st.slice(); step.conclusions.forEach(x => { next[x.cell] = x.val; });
    const text = step.rule.links.map((link, i) => {
      const [label, color] = palette[i % palette.length];
      return `由<span style="color:${color}">${label}色无三连</span>及当前确定的雷，${name(link.cell)}无雷`;
    }).join('；') + '。';
    return conclusionCard(renderFigure(proof, next, { targetCell: proof.target.cell, assumedCells, letters: lab.map,
      lineSets: step.rule.links.map(l => l.cells), lineColors: step.rule.links.map((_, i) => palette[i % palette.length][1]),
      newCells: new Set(step.conclusions.map(x => x.cell)) }), number, step.conclusions.map(x => name(x.cell)).join('、') + '无雷', text, 'ptriple-batch');
  }

  function renderCountConflictCard(proof, cf, st, assumedCells, number = 1) {
    if(proof.root.steps.some(s=>s.presentation?.simple)){const {card,writer}=simpleRefutationCard(proof,cf,st,{...proof,adj:Core.buildAdj(proof.N)},new Map(),number);return writer.html(proof,[card],assumedCells);}
    const ctx = { ...proof, adj: Core.buildAdj(proof.N) }, info = Count.inspectCountConflict(cf, ctx, st);
    const display = countRegionDisplay(proof, st, ctx, countParts(cf.from, cf.caps), cf.caps, info.established, assumedCells);
    const text = display.reasons.join('；') + '。<br>' + `未定邻格合计至多有 ${info.cap.value} 颗雷，` +
      `但线索${display.opts.clueBadges.get(cf.clue.cell)}扣去当前确定的雷后仍需 ${info.source.need} 颗雷，无法满足，矛盾。`;
    return conclusionCard(renderFigure(proof, st, { ...display.opts, badCells: new Set([cf.clue.cell]) }), number, '矛盾：区域容不下所需雷数', text, 'pcount-conflict');
  }

  function localRelayPanels(proof,step,st,ctx,number,html=true) {
    const root=Count.inspectLocalRelay(step.rule,ctx,st),writer=View.createProofWriter(ctx),cards=[];
    if(!root)throw new Error('局部接力必须来自已校验证书');
    const when=(r,triggers)=>triggers.length?triggers.map(c=>r.cell(c)+'有雷').join('、')+'时，':'';
    const add=(spec,triggers)=>{const c=writer.card({number:number+cards.length,...spec});c.opts.assumedCells=triggers;cards.push(c);return c.number;};
    function traceText(trace,before,start,r) {
      const values=before.slice();if(start!=null)values[start]=1;
      const text=start!=null?[r.assumeCells({items:[{cell:start,val:1}]})]:[];
      for(const t of trace) {
        if(t.ref.kind==='triple') {
          const mines=t.ref.cells.filter(c=>values[c]===1);
          for(const empty of t.cells)text.push(r.tripleEmpty({line:t.ref.cells,mines,empty,known:mines.filter(c=>proof.facts[c]===1),nameKnown:true}));
        } else {
          const cells=ctx.adj[t.ref.cell].filter(c=>values[c]===-1);
          text.push(r.countForces({source:r.clue(t.ref.cell),fact:{cells,side:'exact',value:t.remaining},items:t.cells.map(cell=>({cell,val:t.val}))}));
        }
        t.cells.forEach(c=>values[c]=t.val);
      }
      return text;
    }
    function emit(node,triggers) {
      const split=ref=>{const s=ref.kind==='bound'&&node.caps.find(s=>s.id===ref.id);
        return s?.rule?.type==='sum'?s.rule.from.flatMap(split):s?.rule?.type==='source'?s.rule.from:[ref];};
      const refs=node.capRefs.flatMap(split),parts=refs.map(ref=>Count.read(ref,ctx,node.before,node.established));
      const groupNumber=add({before:node.before,css:'plocal-group',describe:r=>{
        const text=refs.map((ref,i)=>r.citeCount({source:ref.kind==='triple'?r.line(ref.cells):ref.kind==='clue'?r.clue(ref.cell):'格数上界',fact:parts[i]}));
        text.push(r.deductCount({source:r.clue(node.source.clue.cell),whole:{cells:node.source.cells,side:'exact',value:node.source.need},parts,result:node.group}));
        return {title:when(r,triggers)+r.count(node.group),text};
      }},triggers);
      const children=new Map();
      for(const route of node.routes.filter(r=>r.detail)) {
        const childTriggers=[...triggers,route.start];
        if(route.units.length) {
          const before=node.before.slice();before[route.start]=1;
          add({before,conclusions:route.units.flatMap(t=>t.cells.map(cell=>({cell,val:t.val}))),css:'plocal-unit',
            describe:r=>({title:r.conclusionTitle({conditions:childTriggers.map(cell=>({cell,val:1})),items:route.units.flatMap(t=>t.cells.map(cell=>({cell,val:t.val})))}),text:traceText(route.units,node.before,route.start,r)})},childTriggers);
        }
        children.set(route.start,emit(route.detail,childTriggers));
      }
      return add({before:node.before,conclusions:[{cell:step.rule.target,val:0}],css:'plocal-cover',describe:r=>{
        const text=['由结论 '+groupNumber+'，'+r.count(node.group)+'。'];
        for(const route of node.routes) {
          if(route.trace)text.push(...traceText(route.trace,node.before,route.start,r));
          else text.push(r.cell(route.start)+'有雷时，由结论 '+children.get(route.start)+'，目标为空。');
        }
        text.push(r.group(node.group.cells)+'至少一格有雷，每个候选有雷都推出目标为空。');
        text.push(r.concludeCells({items:[{cell:step.rule.target,val:0}]}));
        return {title:when(r,triggers)+'绿框为空',text};
      }},triggers);
    }
    emit(root,[]);
    const plain=s=>s.replace(/<br>/g,' ').replace(/<[^>]*>/g,'');
    return cards.map(c=>({...c,body:html?c.text:plain(c.text),title:html?c.title:plain(c.title),before:c.after}));
  }

  function renderLocalRelayCard(proof,step,st,assumedCells,ctx,number) {
    const cards=localRelayPanels(proof,step,st,ctx,number);
    return View.createProofWriter(ctx).html(proof,cards,assumedCells);
  }

  function deficitCoverCards(proof,step,st,ctx,bounds,number) {
    const info=Count.inspectDeficitCover(step.rule,ctx,st,bounds),writer=View.createProofWriter(ctx);
    if(!info)throw new Error('缺额覆盖图卡必须来自已校验证书');
    const reserved=[{cells:info.cells,color:'blue'},{cells:info.outside,color:'orange'}];
    const conditional=new Map(info.parts.map((p,i)=>[i+1,{...p,side:'exact'}]));
    const origin=(ref,seen=new Set())=>{
      if(ref.kind!=='bound')return [ref];if(seen.has(ref.id))return [];seen.add(ref.id);
      const s=proof.root.steps.find(s=>s.kind==='bound'&&s.id===ref.id);
      return s?(s.rule.from||[]).flatMap(r=>origin(r,new Set(seen))):[];
    };
    function traceText(trace,r,start=null,prior=new Map()) {
      const values=st.slice(),text=[];if(start!==null)values[start]=1;
      for(const t of trace) {
        if(t.ref.kind==='triple')for(const empty of t.cells)text.push(r.tripleEmpty({line:t.ref.cells,mines:t.ref.cells.filter(c=>values[c]===1),empty,known:t.ref.cells.filter(c=>proof.facts[c]===1),nameKnown:true}));
        else if(t.ref.kind==='clue') {
          const adjacent=ctx.adj[t.ref.cell],mines=adjacent.filter(c=>values[c]===1);
          text.push(r.clueDebit({clue:t.ref.cell,value:ctx.clues.find(c=>c.cell===t.ref.cell).value,
            known:mines.filter(c=>proof.facts[c]===1),assumed:mines.filter(c=>proof.facts[c]!==1&&c===start),derived:mines.filter(c=>proof.facts[c]!==1&&c!==start),
            unknown:adjacent.filter(c=>values[c]===-1)}),r.concludeCells({items:t.cells.map(cell=>({cell,val:t.val}))}));
        } else {
          const fact=prior.get(t.ref.id),conditions=fact.cells.filter(c=>values[c]!==-1).map(cell=>({cell,val:values[cell]}));
          // A singleton's exact count was already stated in the saturation.
          if(fact.cells.length!==1)text.push(r.countForces({source:'各部分均达到上界',fact,conditions,items:t.cells.map(cell=>({cell,val:t.val}))}));
        }
        t.cells.forEach(c=>values[c]=t.val);
      }
      return text;
    }
    const first=writer.card({number,before:st,reserved,css:'pdeficit-cap',describe:r=>{
      const text=info.parts.map((p,i)=>{
        const refs=origin(step.rule.parts[i]),sources=refs.filter(ref=>ref.kind==='clue'||ref.kind==='triple').map(ref=>{
          if(ref.kind==='clue')return r.clue(ref.cell);
          const known=ref.cells.filter(c=>st[c]===1),source=r.line(ref.cells);
          return source+(known.length?'及'+known.map(c=>(proof.facts[c]===1?'盘面已知雷':'此前推出的雷')+r.cell(c)).join('、'):'');
        });
        return r.citeCount({source:sources.length?sources.join('、'):'格数上界',fact:p});
      });
      text.push(r.addBounds({parts:info.parts,result:{cells:info.cells,side:'max',value:info.source.value}}),r.saturationPartition({parts:info.parts,area:info.cells,need:info.source.value}),...traceText(info.saturation,r,null,conditional));
      return {title:`a. ${r.count({cells:info.cells,side:'max',value:info.source.value})}<br>b. ${r.group(info.cells)}恰有 ${info.source.value} 颗雷时，绿框为空`,text};
    }});
    const second=writer.card({number:number+1,before:st,conclusions:step.conclusions,reserved,css:'pdeficit-cover',describe:r=>{
      const source=step.rule.from.kind==='clue'?r.clue(step.rule.from.cell):'前述计数结论';
      const text=[];
      if(step.rule.from.kind==='clue') {
        const cell=step.rule.from.cell,mines=ctx.adj[cell].filter(c=>st[c]===1);
        text.push(r.clueDebit({clue:cell,value:ctx.clues.find(c=>c.cell===cell).value,known:mines.filter(c=>proof.facts[c]===1),derived:mines.filter(c=>proof.facts[c]!==1),unknown:info.source.cells}));
      }
      text.push(...r.deficitAlternatives({source,whole:info.source,area:info.cells,outside:info.outside}));
      text.push(`前者由结论 ${number}b 推出绿框为空。`);
      for(const route of info.routes)text.push(r.assumeCells({items:[{cell:route.start,val:1}]}),...traceText(route.trace,r,route.start));
      text.push(r.group(info.outside)+'至少一格有雷时，每个候选都推出绿框为空。',r.concludeCells({items:step.conclusions}));
      return {title:'绿框必为空',text};
    }});
    return [first,second];
  }
  function renderDeficitCoverCard(proof,step,st,assumedCells,ctx,bounds,number) {
    return View.createProofWriter(ctx).html(proof,deficitCoverCards(proof,step,st,ctx,bounds,number),assumedCells);
  }

  function describeExactPartition(regions, total, names, source, br = ' ', known = 0) {
    const title = br + regions.map((g, i) => `${String.fromCharCode(97 + i)}. ${names[i]}恰有 ${g.value} 颗雷`).join(br);
    const text = `线索扣去${known ? ` ${known} 颗已知雷` : '已知雷'}，${names.join('、')}合计恰有 ${total} 颗雷。${br}` +
      regions.map((g, i) => `由${source(g, i)}，${names[i]}至多有 ${g.value} 颗雷。`).join(br) + br +
      `这些区域互不重叠，覆盖全部未定邻格，上界之和 ${regions.map(g => g.value).join(' + ')} = ${total}，恰好等于所需雷数，因此各区域的雷数都等于各自上界。`;
    return { title, text };
  }

  function pairCoverCards(proof,step,st,ctx,number) {
    const info=Count.inspectPairCover(step.rule,ctx,st);
    if(!info)throw new Error('双组覆盖须来自已校验证书');
    const writer=View.createProofWriter(ctx),premises=step.rule.premises,cards=[];
    let begin=0;
    for(let i=0;i<2;i++) {
      const end=premises.findIndex(s=>s.id===step.rule.groups[i].id);
      const {card}=countDerivationCard(proof,premises[end],st,ctx,info.prior,number+i,premises.slice(begin,end+1),id=>number+step.rule.groups.findIndex(r=>r.id===id));
      cards.push(card);begin=end+1;
    }
    cards.push(writer.card({number:number+2,before:st,conclusions:step.conclusions,css:'ppair-cover',describe:r=>({
      title:'绿框必为空',text:[...info.groups.map((g,i)=>r.citeCount({source:`结论 ${number+i}`,fact:g})),
        r.assumeCells({items:[{cell:info.common,val:1}]}),
        r.tripleEmpty({line:info.sharedLine,mines:info.sharedLine.filter(c=>c===info.common||st[c]===1),empty:step.rule.target,known:info.sharedLine.filter(c=>st[c]===1)}),
        r.assumeCells({items:[{cell:info.common,val:0}]}),
        ...info.groups.flatMap((g,i)=>[r.deductCount({source:`结论 ${number+i}`,whole:g,parts:[{cells:[info.common],side:'max',value:0}],result:{cells:[info.unique[i]],side:'min',value:1}}),r.concludeCells({items:[{cell:info.unique[i],val:1}]})]),
        r.tripleEmpty({line:info.line,mines:info.unique,empty:step.rule.target}),r.concludeCells({items:step.conclusions})]
    })}));
    return cards;
  }

  function tripleForwardCard(proof,step,st,ctx,bounds,number,reference=id=>id) {
    const info=Count.inspectTripleForward(step.rule,ctx,st,bounds),writer=View.createProofWriter(ctx);
    if(!info)throw new Error('三连接力必须来自已校验证书');
    const simple=info.group.side==='min';
    const card=writer.card({number,before:st,conclusions:step.conclusions,css:'ptriple-forward',describe:r=>{
      const text=[r.citeCount({source:`结论 ${reference(step.rule.from.id)}`,fact:info.group})];
      for(const route of info.routes) {
        const values=st.slice();values[route.start]=1;
        text.push(r.assumeCells({items:[{cell:route.start,val:1}]}));
        for(const t of route.trace) {
          if(t.ref.kind==='triple') {
            const mines=t.ref.cells.filter(c=>values[c]===1);
            for(const empty of t.cells)text.push(r.tripleEmpty({line:t.ref.cells,mines,empty,known:mines.filter(c=>proof.facts[c]===1),nameKnown:true}));
          } else if(t.ref.kind==='clue') {
            if(simple&&t===route.trace.at(-1)&&t.cells.includes(proof.target.cell)) {
              const fact=Count.read({...t.ref,side:'exact'},ctx,st,bounds);
              text.push(r.countForces({source:r.clue(t.ref.cell),fact,compact:true,
                conditions:fact.cells.filter(c=>values[c]!==-1).map(cell=>({cell,val:values[cell]})),
                items:[{cell:proof.target.cell,val:t.val}]}));
              t.cells.forEach(c=>values[c]=t.val);continue;
            }
            const adjacent=ctx.adj[t.ref.cell],mines=adjacent.filter(c=>values[c]===1);
            text.push(r.clueDebit({clue:t.ref.cell,value:ctx.clues.find(c=>c.cell===t.ref.cell).value,
              known:mines.filter(c=>proof.facts[c]===1),assumed:mines.filter(c=>c===route.start&&proof.facts[c]!==1),
              derived:mines.filter(c=>proof.facts[c]!==1&&c!==route.start),unknown:adjacent.filter(c=>values[c]===-1),...(simple?{}:{items:t.cells.map(cell=>({cell,val:t.val}))})}));
            if(simple)text.push(r.concludeCells({items:t.cells.map(cell=>({cell,val:t.val}))}));
          } else {
            const p=Count.read(t.ref,ctx,values,bounds),conditions=p.cells.filter(c=>values[c]!==-1).map(cell=>({cell,val:values[cell]}));
            text.push(r.countForces({source:`结论 ${reference(t.ref.id)}`,fact:p,conditions,items:t.cells.map(cell=>({cell,val:t.val}))}));
          }
          t.cells.forEach(c=>values[c]=t.val);
        }
      }
      text.push(`${r.group(info.group.cells)}至少一格有雷，每个候选有雷均推出目标为空。`);
      text.push(r.concludeCells({items:step.conclusions}));
      return {title:'绿框必为空',text};
    }});
    return {card,writer};
  }

  function renderTripleForwardCard(proof, step, st, assumedCells, ctx, bounds, number, reference = id => id) {
    const {card,writer}=tripleForwardCard(proof,step,st,ctx,bounds,number,reference);
    return writer.html(proof,[card],assumedCells);
  }

  return { unifiedProofCards, renderUnifiedProofHtml, renderUnifiedProofText, overlapCaseCards, renderOverlapCases, renderTripleBatchCard, renderCountConflictCard, localRelayPanels, renderLocalRelayCard, renderDeficitCoverCard, describeExactPartition, describeTripleForward, renderTripleForwardCard, describeTripleClique, renderTripleCliqueCard, describeTriplePack, renderTriplePackCard, describeTripleCover, renderTripleCoverCard, describeLinearStep, renderLinearCard, describeWholeMineQuota,
    describeWeightedCombination, describeMineCover, coverCells, linearCoverQuota, renderMineFactCard,
    inspectWeightedCapacity, weightedCapacityCard, describeWeightedStep, renderWeightedCard, isWeightedStep, isParityStep, describeParityStep,
    renderParityCard, parityOutcome, describeWeightedOverlap, plainOverlapRegion, renderWeightedOverlapCard,
    describeClueDiff, describeQuadDiffCover, describeQuadQuotaConflict, describeCountStep,
    differenceCapacityCards, dominoClosureCards, pairCoverCards, countDerivationCard, deficitCoverCards, exclusiveCountCards, renderExclusiveCounts, simpleRefutationCard, exactGroupCoverCards, renderExactGroupCover, partitionPackCards, renderPartitionPack, totalCapacityCards, renderTotalCapacity, layoutCaseCards, renderLayoutCases, tripleForwardCard, jointCountCard, sharedCountCard, renderCountCard, inspectSimpleTotalCapacity: simpleTripleEmptyInfo };
});
