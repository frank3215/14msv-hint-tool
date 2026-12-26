/* Find a proof certificate. SAT is an oracle, never a certificate step. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./engine.js'), require('./minisat_js.js'), require('./theory_conn.js'),
      require('./count_bounds_core.js'), require('./weighted_counts.js'), require('./linear_bounds.js'),
      require('./mine_rules.js'), require('./liar_counts.js'), require('./proof_core.js'),
      require('./proof_certificate.js'), require('./proof_rules.js'),require('./wall_position_cases.js'),require('./wall_group_cover.js'),require('./proof_shortest.js'),require('./proof_cases.js'),require('./proof_cost.js'),require('./proof_operators.js'),require('./outside_rules.js'),require('./proof_composition.js'),require('./cancellation_proof.js'),require('./cross_proof.js'),require('./proof_triple_fill_groups.js'),require('./proof_wall_enumeration_view.js'),require('./local_clue_rules.js'),require('./proof_wall_projected_enumeration_view.js'),require('./proof_unique_intersection_chain_view.js'));
  } else {
    root.HintProofSearch = factory(root.HintEngine, root.HintMiniSat, root.HintConnTheory, root.HintCountBoundsCore,
      root.HintWeightedCounts, root.HintLinearBounds, root.HintMineRules, root.HintLiarCounts,
      root.HintProofCore, root.HintProofCertificate, root.HintProofRules,root.HintWallPositions,root.HintWallGroupCover,root.HintProofShortest,root.HintProofCases,root.HintProofCost,root.HintProofOperators,root.HintOutside,root.HintProofComposition,root.HintCancellationProof,root.HintCrossProof,root.HintProofTripleFillGroups,root.HintWallEnumerationView,root.HintLocalClueRules,root.HintWallProjectedEnumerationView,root.HintProofUniqueIntersectionChainView);
  }
})(typeof self !== 'undefined' ? self : this, function (E, MS, CT, Count, Weighted, Linear, MineRules, Liar, Core, Certificate, Rules, Positions, GroupCover, Shortest, Cases, Cost, Operators,Outside,Composition, Cancellation, Cross, TripleFillGroups, WallEnumeration, Local, ProjectedView, ChainView) {
  'use strict';
  const {
    MINE, SAFE, UNK, PATH_SPLIT_BUDGET, buildAdj, parseRows, validRows, validTarget, clueEvidenceError,
    clueInfo, totalPartitionInfo, knownMinesArr,
  } = Core;
  const { verifyProof, verifySteps, createBranch, applyAssignments, nodeComplexity } = Certificate;

  const { FastSatSolver } = MS;
  const { makeConnTheory } = CT;
  const inconsistentBoard = '盘面事实与提示证据互相矛盾';
  // Same human-readable defaults as first_proof.js and the browser controls.
  // These rank checked alternatives only when the caller supplied no explicit
  // preferences; they never remove a fallback or override forceRefutation.
  const IMPLICIT_HUMAN_PREFERENCES = Object.freeze({
    avoidRefutation: true,
    avoidArithmetic: true,
    avoidCases: true,
    avoidAttention: true,
    avoidImplications: true,
  });

  // Shared structured [W] dependency analysis for the selector and audit.
  // wall-chain reads the parent Core reading API directly; wall-unit keeps
  // the actual wallCardPlan structure path. Complete visible enumeration is
  // not an implication.
  function isWallImplicationFact(fact) {
    if (!fact || !Array.isArray(fact.cells)) return false;
    if (fact.kind === 'same') return true;
    if (fact.kind !== 'exclude' || !Number.isInteger(fact.mask)) return false;
    return fact.mask > 0 && fact.mask < (2 ** fact.cells.length) - 1;
  }
  function wallStepImplicationDependencies(proof, before, step) {
    if (!proof || !before || !step || step.kind !== 'derive' || !step.rule) return [];
    const rule = step.rule;
    if (rule.type === 'wall-chain') {
      const reading = Core.inspectWallChainReading(proof, before, rule);
      if (!reading) return [];
      return (reading.implications || []).map(item => ({
        op: item.step,
        source: item.source,
        ...(item.clue !== undefined ? { clue: item.clue } : {}),
        fact: item.fact,
      }));
    }
    if (rule.type === 'wall-unit') {
      // wallCardPlan is null when the readable/enumeration view renders the
      // step. Those complete visible forms are not implications.
      const plan = Certificate.wallCardPlan(proof, before, step);
      if (!Array.isArray(plan)) return [];
      return plan.filter(card => isWallImplicationFact(card.fact))
        .map(card => ({ source: 'wall-unit', reason: card.reason?.kind || null, fact: card.fact }));
    }
    return [];
  }

  function proofWallImplicationDependencies(proof) {
    if (!proof || typeof proof !== 'object') return [];
    let checked;
    try { checked = verifyProof(proof); } catch (_) { return []; }
    if (!checked?.ok) return [];
    const dependencies = [];
    const visit = trace => {
      for (const entry of trace?.steps || []) {
        const step = entry?.step;
        if (step?.kind === 'derive' &&
            (step.rule?.type === 'wall-chain' || step.rule?.type === 'wall-unit')) {
          for (const item of wallStepImplicationDependencies(proof, entry.before, step))
            dependencies.push({ ...item, rule: step.rule.type, index: entry.index });
        }
        for (const child of entry?.children || []) if (child?.trace) visit(child.trace);
      }
      for (const child of trace?.children || []) if (child?.trace) visit(child.trace);
    };
    visit(checked.trace);
    return dependencies;
  }

  // Avoidance preferences are soft ordering/annotation signals only. A valid,
  // completely readable certificate is never discarded because a preference is
  // unmet; its selection.unmet records the exact trade-off for the reader.
  //
  // General proposition (independent of any particular board): for any board
  // size N, any minimal evidence set and target value, when a publicly verified
  // proof's rendered presentation uses conditional, case-split or
  // exclusion/refutation reasoning, the preference layer derives those traits
  // from the actual certificate rules and presentation and keeps the candidate
  // selectable. N, clue count, rule family and target value are variable; no
  // level, coordinate or fixed-scheme matching is used.
  const PRESENTATION_CONDITION = /(?:若(?!干)|如果|假如|假设|假定|不妨|设[^，。；\n]{0,24}(?:是雷|为雷|为空|是空))/u;
  const PRESENTATION_REFUTATION = /(?:矛盾|冲突|不成立|不可能|行不通|放不下|容不下|凑不够|排除|违背|违反|无解|不能成立)/u;
  const PRESENTATION_CASES = /(?:分类|分支|情况|排法|方案|第\s*[0-9一二三四五六七八九十]+\s*(?:种|类|处)|逐一|枚举|两(?:种|类)|三(?:种|类)|四(?:种|类))/u;
  const PRESENTATION_CLASSIFICATION_HINT = /(?:假设|分类讨论|两类|两种情况|分支|情况[一二三四1-4]|第[一二三四1-4]类|(?:^|[。；\s])设[^。；\n]{0,24}(?:是雷|为雷|为空|是空)|第\s*\d+\s*种(?:保留|行不通)|行不通)/u;
  const PRESENTATION_ARITHMETIC = /(?:联立|代入两式|连续(?:扣减|作差)|加权(?:计数|组合))/u;
  const PRESENTATION_ARITHMETIC_EXPR = /(?:[0-9零一二三四五六七八九十]+\s*[−+×÷]\s*[0-9零一二三四五六七八九十]+|=\s*[^。\n]{0,24}[−+×÷]\s*[0-9零一二三四五六七八九十])/u;
  // Operator/rule style families mirrored with scan_proof_audit so public
  // preference traits and audit style flags stay truthful for the same
  // certificate, independent of the requested preference set.
  const STYLE_ARITHMETIC_OPERATORS = new Set([
    'linear-bound', 'weighted-count', 'weighted-overlap', 'weighted-parity',
    'weighted-clue-unit', 'liar-count-chain', 'liar-pair-quota',
  ]);
  const STYLE_ATTENTION_OPERATORS = new Set([
    'count.side-coverage', 'triple-deficit-cover', 'triple-clique-exclusion',
    'triple-local-relay', 'triple-pack-exclusion', 'triple-forward-exclusion',
    'domino-chain-saturation', 'domino-path-shield-safe',
    'domino-ladder-edge-safe', 'domino-local-network-fill',
  ]);
  function operatorStyleFlags(step, rule) {
    const name = step.op || rule?.type || step.kind || '';
    const arithmetic = STYLE_ARITHMETIC_OPERATORS.has(name) ||
      name.startsWith('linear-') || name.startsWith('weighted-') ||
      (name === 'source-cover' && rule && Array.isArray(rule.replacements) &&
        rule.replacements.some(item => !item || !item.comparison)) ||
      (name === 'bool.count-combination' && step.args &&
        Array.isArray(step.args.signs) && step.args.signs.length > 2);
    const attention = STYLE_ATTENTION_OPERATORS.has(name) ||
      /^bool\.outside-|^count\.outside-|^implication\.outside-/.test(name) ||
      (name === 'triple-clique-exclusion' && rule && Array.isArray(rule.regions) &&
        rule.regions.some(region => region && region.add && region.add.length)) ||
      (name === 'intersection' && step.presentation &&
        step.presentation.type !== 'shared-capacity') ||
      ((name === 'linear-bound' || rule?.type === 'linear-bound') &&
        ((rule?.terms && rule.terms.length > 4) ||
         (step.bound?.terms && step.bound.terms.length > 4)));
    return { arithmetic, attention };
  }

  // The renderer is the single source for what a presentation actually says.
  // Load it lazily so proof_search keeps its existing dependency direction
  // (proof_render already requires proof_search) and browser callers can use
  // the global script loaded after this file without a load-time cycle.
  function loadProofRenderer() {
    try {
      if (typeof module === 'object' && module.exports && typeof require === 'function')
        return require('./proof_render.js');
    } catch (_) {}
    try {
      const global = typeof self !== 'undefined' ? self :
        (typeof globalThis !== 'undefined' ? globalThis : null);
      const renderer = global && global.HintProofRender;
      return renderer && typeof renderer.renderProofText === 'function' ? renderer : null;
    } catch (_) {
      return null;
    }
  }

  function presentationTextFlags(text) {
    const plain = String(text || '').replace(/<[^>]*>/g, '')
      .replace(/^\s*定理[^\n]*\n?/u, '').replace(/^\s*证明[^\n]*\n?/u, '');
    const arithmetic = plain.split(/[。；\n]+/u).some(clause => {
      const normalized = clause.replace(
        /\d+\s*×\s*\d+\s*(?:的)?(?=方块|格组|区域|棋盘|小盘|盘面)/gu, '几何')
        .replace(/任意\s*\d+\s*×\s*\d+\s*(?=至多|至少|不能)/gu, '任意方块');
      return PRESENTATION_ARITHMETIC.test(normalized) ||
        PRESENTATION_ARITHMETIC_EXPR.test(normalized);
    });
    return {
      implication: PRESENTATION_CONDITION.test(plain),
      refutation: PRESENTATION_REFUTATION.test(plain),
      cases: PRESENTATION_CASES.test(plain) || PRESENTATION_CLASSIFICATION_HINT.test(plain),
      arithmetic,
    };
  }

  // Browser-safe lazy access to the existing view/inspect modules. Node uses
  // require(); the browser uses the globals loaded by index.html. No Node-only
  // audit module is imported here.
  const presentationViewCache = new Map();
  function presentationView(file, globalName) {
    if (presentationViewCache.has(file)) return presentationViewCache.get(file);
    let mod = null;
    try {
      if (typeof module === 'object' && module.exports && typeof require === 'function')
        mod = require('./' + file);
    } catch (_) {}
    if (!mod) {
      try {
        const global = typeof self !== 'undefined' ? self :
          (typeof globalThis !== 'undefined' ? globalThis : null);
        if (global && globalName) mod = global[globalName] || null;
      } catch (_) {}
    }
    if (mod) presentationViewCache.set(file, mod);
    return mod;
  }

  function analyzePresentationText(proofText) {
    const plain = String(proofText || '')
      .replace(/<br\s*\/?>/gi, '\n')
      .replace(/<[^>]*>/g, '')
      .split('\n')
      .filter(line => !/^\s*定理[：:]/.test(line))
      .join('\n');
    const clauses = plain.split(/[。；\n]+/u).map(part => part.trim()).filter(Boolean);
    const result = { refutation: [], cases: [], arithmetic: [], enumeration: false };
    let conditionalContext = 0;
    for (const clause of clauses) {
      if (/反证|反设/u.test(clause)) result.refutation.push(clause);
      const hasCondition = /(?:如果|若|假如|假设|假定|不妨|先看[^，。]{0,60}是否|令[^，。]{0,40}(?:为空|为雷)|设[^，。]{0,40}(?:为空|为雷))/u.test(clause);
      if (hasCondition) conditionalContext = Math.max(conditionalContext, 2);
      const hasImpossibility = /(?:矛盾|冲突|不成立|不可能|放不下|容纳不下|装不下|无解|违反|不能成立|无法配对|找不到(?:搭档|雷|出口)|不连通|补不满|凑不满)/u.test(clause);
      const branchLanguage = /(?:分支|这种情况|该情况|前者|后者|这一支)/u.test(clause);
      if (hasImpossibility && (conditionalContext > 0 || branchLanguage)) result.refutation.push(clause);
      if (/(?:分类讨论|按[^，。]{0,24}分类|逐格核对路径|(?:分(?:成)?)?(?:两|三|四|多|若干)种(?:情况|分支))/u.test(clause)) {
        result.cases.push(clause);
      }
      const arithmeticClause = clause.replace(
        /\d+\s*×\s*\d+\s*(?:的)?(?=方块|格组|区域|棋盘|小盘|盘面)/gu, '几何')
        .replace(/任意\s*\d+\s*×\s*\d+\s*(?=至多|至少|不能)/gu, '任意方块');
      if (/(?:联立|代入两式|连续(?:扣减|作差)|加权(?:计数|组合))/u.test(arithmeticClause) ||
          /[0-9零一二三四五六七八九十]+\s*[−+×÷]\s*[0-9零一二三四五六七八九十]+/u.test(arithmeticClause) ||
          /=\s*[^。\n]{0,24}[−+×÷]\s*[0-9零一二三四五六七八九十]/u.test(arithmeticClause)) {
        result.arithmetic.push(clause);
      }
      if (/(?:枚举|逐个尝试|逐一尝试|所有可行布局|所有组合)/u.test(clause)) result.enumeration = true;
      conditionalContext = Math.max(0, conditionalContext - 1);
    }
    return result;
  }

  function presentationRecordStructuralStyles(record) {
    const traceEntry = record && record.traceEntry || {};
    const step = record && record.step || traceEntry.step || {};
    const rule = record && record.rule || step.rule || null;
    const name = record && record.name || step.op || (rule && rule.type) || step.kind || 'unknown';
    const caseTypes = ['cases', 'clue-layout-cases', 'cell-count-cases', 'clue-exclusive-counts'];
    const caseOps = ['cases', 'count.local-layout', 'bool.one-mine-layouts'];
    const enumTypes = ['clue-layout-cases', 'cell-count-cases', 'clue-exclusive-counts'];
    const enumOps = ['count.local-layout', 'bool.one-mine-layouts'];
    const cases = caseTypes.includes(rule && rule.type) || caseOps.includes(step.op) ||
      caseOps.includes(name) ||
      Boolean(rule && Array.isArray(rule.cases) && rule.cases.length) ||
      Boolean(rule && Array.isArray(rule.layouts) && rule.layouts.length);
    const layoutCases = rule && rule.type === 'cases' &&
      ((rule.split && rule.split.type === 'layout') ||
       (Array.isArray(rule.layouts) && rule.layouts.length));
    const enumeration = enumTypes.includes(rule && rule.type) || layoutCases ||
      enumOps.includes(step.op) || enumOps.includes(name);
    const refutation = name === 'refute' || name === 'cases' ||
      (rule && (rule.type === 'refute' || rule.type === 'cases' || rule.type === 'count-refutation'));
    return { cases, refutation, enumeration };
  }

  function presentationStyleRecords(proof, trace) {
    const nodes = [], entries = [];
    let order = 0;
    function addNode(node, parentId, relation) {
      const info = { id: nodes.length, trace: node || {}, parentId, relation, entries: [], childNodeIds: [] };
      nodes.push(info);
      for (const entry of Array.isArray(node && node.steps) ? node.steps : []) {
        const entryInfo = { order: order++, nodeId: info.id, entry, childNodeIds: [] };
        const step = entry && entry.step ? entry.step : {};
        const childRelation = step.kind === 'lemma' ? 'lemma-refutation' : 'case-or-refutation';
        for (const child of Array.isArray(entry && entry.children) ? entry.children : []) {
          if (child && child.trace) entryInfo.childNodeIds.push(addNode(child.trace, info.id, childRelation));
        }
        info.entries.push(entryInfo);
        entries.push(entryInfo);
      }
      for (const child of Array.isArray(node && node.children) ? node.children : []) {
        if (child && child.trace) info.childNodeIds.push(addNode(child.trace, info.id, 'case-split'));
      }
      return info.id;
    }
    addNode(trace || {}, null, 'root');
    const root = nodes[0];
    if (!root) return [];
    const selected = new Set(), activeNodes = new Set([0]);
    function activateNode(id) {
      if (activeNodes.has(id)) return;
      activeNodes.add(id);
      const node = nodes[id];
      if (!node) return;
      for (const entry of node.entries) activateEntry(entry);
      for (const childId of node.childNodeIds) activateNode(childId);
    }
    function activateEntry(entry) {
      if (selected.has(entry)) return;
      selected.add(entry);
      for (const childId of entry.childNodeIds) activateNode(childId);
    }
    const direct = proof.mode === 'direct' || (proof.version !== 2 && proof.root && proof.root.direct === true);
    if (direct) {
      let used = [];
      try {
        used = Array.isArray(trace && trace.steps)
          ? Certificate.directGoalSteps(trace, proof.target) : [];
      } catch (_) { used = []; }
      const byTraceEntry = new Map(root.entries.map(entry => [entry.entry, entry]));
      for (const traceEntry of used) {
        const entry = byTraceEntry.get(traceEntry);
        if (entry) activateEntry(entry);
      }
      if (!selected.size) for (const entry of root.entries) activateEntry(entry);
    } else {
      for (const entry of root.entries) activateEntry(entry);
    }
    for (const childId of root.childNodeIds) activateNode(childId);
    const factKey = ref => !ref || ref.id === undefined ? null :
      JSON.stringify([ref.kind || 'prop', ref.scope === undefined ? null : ref.scope, ref.id]);
    const producers = new Map();
    for (const entry of entries) {
      const facts = Array.isArray(entry.entry.facts) ? entry.entry.facts : [];
      for (const fact of facts) {
        const key = factKey(fact);
        if (!key) continue;
        if (!producers.has(key)) producers.set(key, []);
        producers.get(key).push(entry);
      }
    }
    let changed = true;
    while (changed) {
      changed = false;
      const wanted = new Set();
      for (const nodeId of activeNodes) {
        const node = nodes[nodeId];
        for (const ref of Array.isArray(node.trace.imports) ? node.trace.imports : []) {
          const key = factKey(ref);
          if (key) wanted.add(key);
        }
      }
      for (const entry of selected) {
        const refs = Array.isArray(entry.entry.refs) ? entry.entry.refs : [];
        for (const ref of refs) {
          const key = factKey(ref);
          if (key) wanted.add(key);
        }
      }
      for (const key of wanted) {
        for (const producer of producers.get(key) || []) {
          if (!selected.has(producer)) { activateEntry(producer); changed = true; }
        }
      }
    }
    return [...selected].sort((a, b) => a.order - b.order).map(entryInfo => {
      const traceEntry = entryInfo.entry || {};
      const step = traceEntry.step && typeof traceEntry.step === 'object' ? traceEntry.step : {};
      const rule = step.rule && typeof step.rule === 'object' ? step.rule : null;
      const name = step.op || (rule && rule.type) || step.kind || 'unknown';
      return { name, step, rule, traceEntry };
    });
  }

  // Shared with scan_proof_audit: the verified readable/total/capacity/
  // difference views exempt a record from operator arithmetic/attention in
  // exactly the same order and with the same before/trace coverage. The
  // implication check is performed before these exemptions by callers.
  function inspectPresentationRecordExemptions(proof, trace, input, records) {
    const AlgebraView = presentationView('proof_algebra_view.js', 'HintProofAlgebraView');
    const WeightedDifference = presentationView('proof_weighted_difference_view.js', 'HintProofWeightedDifferenceView');
    const Wall2SimpleView = presentationView('proof_wall2_simple_view.js', 'HintProofWall2SimpleView');
    const LocalClueRules = presentationView('local_clue_rules.js', 'HintLocalClueRules');
    const LocalClueView = presentationView('proof_local_clue_view.js', 'HintProofLocalClueView');
    const ChainView = presentationView('proof_unique_intersection_chain_view.js', 'HintProofUniqueIntersectionChainView');
    const LiarSourceChainView = presentationView('proof_liar_source_chain_view.js', 'HintProofLiarSourceChainView');
    const WeightedGroupBoundsView = presentationView('proof_weighted_group_bounds_view.js', 'HintProofWeightedGroupBoundsView');
    const SnakeSeparatorChainView = presentationView('proof_snake_separator_chain_view.js', 'HintProofSnakeSeparatorChainView');
    const ClueOverlapUnitView = presentationView('proof_clue_overlap_unit_view.js', 'HintProofClueOverlapUnitView');
    const CrossDisjointGroupsView = presentationView('proof_cross_disjoint_groups_view.js', 'HintProofCrossDisjointGroupsView');
    const ConnGateSingleView = presentationView('proof_conn_gate_single_view.js', 'HintConnGateSingleView');
    const ColorDifferenceView = presentationView('proof_color_difference_view.js', 'HintProofColorDifferenceView');
    const NZeroPairsView = presentationView('proof_n_zero_pairs_view.js', 'HintProofNZeroPairsView');
    const ConnReachGroupView = presentationView('proof_conn_reach_group_view.js', 'HintProofConnReachGroupView');
    const OutsideNeighborCoverView = presentationView('proof_outside_neighbor_cover_view.js', 'HintProofOutsideNeighborCoverView');
    const DominoPartnerExclusionView = presentationView('proof_domino_partner_exclusion_view.js', 'HintProofDominoPartnerExclusionView');
    const DominoKnownMineContactView = presentationView('proof_domino_known_mine_contact_view.js', 'HintProofDominoKnownMineContactView');
    const DominoPartnerExistenceView = presentationView('proof_domino_partner_existence_view.js', 'HintProofDominoPartnerExistenceView');
    const WeightedSideComparisonView = presentationView('proof_weighted_side_comparison_view.js', 'HintProofWeightedSideComparisonView');
    const CancellationZeroFillView = presentationView('proof_cancellation_zero_fill_view.js', 'HintProofCancellationZeroFillView');
    const DominoPartnerExclusionChainView = presentationView('proof_domino_partner_exclusion_chain_view.js', 'HintProofDominoPartnerExclusionChainView');
    const PArcSaturationView = presentationView('proof_p_arc_saturation_view.js', 'HintProofPArcSaturationView');
    const BalanceSourceChainView = presentationView('proof_balance_source_chain_view.js', 'HintProofBalanceSourceChainView');
    const BalanceDifferenceFillView = presentationView('proof_balance_difference_fill_view.js', 'HintProofBalanceDifferenceFillView');
    const BalanceEqualLineFloorView = presentationView('proof_balance_equal_line_floor_view.js', 'HintProofBalanceEqualLineFloorView');
    const BalanceParityView = presentationView('proof_balance_parity_view.js', 'HintProofBalanceParityView');
    const BalanceLineFillView = presentationView('proof_balance_line_fill_view.js', 'HintProofBalanceLineFillView');
    const BalanceCountView = presentationView('proof_balance_count_view.js', 'HintProofBalanceCountView');
    const ConnCapacityPartitionView = presentationView('proof_conn_capacity_partition_view.js', 'HintConnCapacityPartitionView');
    const CrossCountView = presentationView('proof_cross_count_view.js', 'HintProofCrossCountView');
    const XOverlapTightView = presentationView('proof_x_overlap_tight_view.js', 'HintProofXOverlapTightView');
    const PSegmentGroupsView = presentationView('proof_p_segment_groups_view.js', 'HintProofPSegmentGroupsView');
    const ConnectedRegionBoundsView = presentationView('proof_connected_region_bounds_view.js', 'HintProofConnectedRegionBoundsView');
    const ConnectedSmallRegionView = presentationView('proof_connected_small_region_view.js', 'HintProofConnectedSmallRegionView');
    const EyeVisibleRelationView = presentationView('proof_eye_visible_relation_view.js', 'HintProofEyeVisibleRelationView');
    const CountRelayView = presentationView('proof_count_relay_view.js', 'HintProofCountRelayView');
    const MineNeighborCoverChainView = presentationView('proof_mine_neighbor_cover_chain_view.js', 'HintProofMineNeighborCoverChainView');
    const NoMineNeighborView = presentationView('proof_no_mine_neighbor_view.js', 'HintProofNoMineNeighborView');
    const capacityRecords = new Set(records.filter(record => {
      if (!AlgebraView || typeof AlgebraView.inspectWeightedCapacity !== 'function') return false;
      try { return Boolean(AlgebraView.inspectWeightedCapacity(proof, record.traceEntry.before, record.step)); }
      catch (_) { return false; }
    }));
    const differenceRecords = new Set(records.filter(record => {
      if (!WeightedDifference || typeof WeightedDifference.inspect !== 'function') return false;
      try { return Boolean(WeightedDifference.inspect(proof, record.traceEntry.before, record.step)); }
      catch (_) { return false; }
    }));
    const totalCapacityRecords = new Set(records.filter(record => {
      if (record.rule?.type !== 'total-triple-capacity' || !record.traceEntry?.before) return false;
      try {
        return Boolean(AlgebraView && AlgebraView.inspectSimpleTotalCapacity &&
          AlgebraView.inspectSimpleTotalCapacity(proof, record.step,
            Array.from(record.traceEntry.before), { ...proof }));
      } catch (_) { return false; }
    }));
    const readableRecords = new Set();
    if (LocalClueRules && LocalClueRules.isLocalProof(proof)) {
      try {
        const shown = LocalClueView.render(proof, input);
        const covered = shown?.model?.steps?.map(item => item.entry.index);
        if (shown?.cards.length === trace.steps.length && records.length === trace.steps.length &&
            covered?.length === trace.steps.length && covered.every((index, i) => index === trace.steps[i].index))
          records.forEach(record => readableRecords.add(record));
      } catch (_) {}
    }
    if (proof.version === 2 && proof.mode === 'direct' && proof.root?.direct === true &&
        trace.steps.length === 1 && records.length === 1 && records[0].traceEntry?.index === 0) {
      try {
        const shown = ChainView.renderChain(proof, trace, { input });
        const cards = Array.isArray(shown?.cards) ? shown.cards : [];
        const covered = cards.flatMap(card => Array.isArray(card.recordIndices) ? card.recordIndices : []);
        const items = Array.isArray(shown?.items) ? shown.items : [];
        if (cards.length === 1 &&
            Array.isArray(shown.recordIndices) && shown.recordIndices.length === 1 && shown.recordIndices[0] === 0 &&
            covered.length === 1 && covered[0] === 0 &&
            items.length === 1 && items[0]?.entry?.index === 0 &&
            Array.isArray(items[0].entries) && items[0].entries.length === 1 &&
            items[0].entries[0]?.index === 0 && items[0].card === cards[0] &&
            shown.analysis?.cardCount === 1 && shown.analysis?.inputBound === true)
          readableRecords.add(records[0]);
      } catch (_) {}
    }
    if (proof.liar === true && proof.mode === 'direct') {
      try {
        const shown = LiarSourceChainView.render(proof, trace);
        const covered = shown?.cards.flatMap(card => card.recordIndices);
        if (shown?.cards.length && covered.length === trace.steps.length &&
            covered.every((index, i) => index === trace.steps[i].index))
          records.forEach(record => readableRecords.add(record));
      } catch (_) {}
    }
    if (proof.mode === 'direct' && proof.multi === true) {
      try {
        const shown = WeightedGroupBoundsView.render(proof, trace);
        const covered = shown?.cards.flatMap(card => card.recordIndices || []);
        if (shown?.cards.length && records.length === trace.steps.length &&
            covered.length === trace.steps.length &&
            covered.every((index, i) => index === trace.steps[i].index))
          records.forEach(record => readableRecords.add(record));
      } catch (_) {}
    }
    if (proof.mode === 'direct') {
      try {
        const shown = SnakeSeparatorChainView.render(proof, trace);
        const covered = shown?.cards.flatMap(card => card.recordIndices || []);
        if (shown?.cards.length && records.length === trace.steps.length &&
            covered.length === trace.steps.length &&
            covered.every((index, i) => index === trace.steps[i].index))
          records.forEach(record => readableRecords.add(record));
      } catch (_) {}
      for (const view of [PSegmentGroupsView, ConnectedRegionBoundsView, ConnectedSmallRegionView,
        EyeVisibleRelationView, CountRelayView, MineNeighborCoverChainView, NoMineNeighborView]) {
        if (!view || typeof view.render !== 'function') continue;
        try {
          const shown = view.render(proof, trace);
          if (shown?.cards.length) records.forEach(record => readableRecords.add(record));
        } catch (_) {}
      }
    }
    if (proof.version === 1 && proof.mode === 'direct' &&
        proof.root?.steps?.length === 1 && trace.steps.length === 1 &&
        records.length === 1 && records[0].name === 'clue-overlap-unit') {
      try {
        const shown = ClueOverlapUnitView.render(proof, trace);
        if (shown?.cards.length === 1) readableRecords.add(records[0]);
      } catch (_) {}
    }
    if (proof.version === 1 && proof.mode === 'direct' && proof.cross === true &&
        proof.root?.steps?.length === 1 && trace.steps.length === 1 &&
        records.length === 1 && records[0].name === 'x-network') {
      try {
        const shown = CrossDisjointGroupsView.render(proof, trace);
        const cards = Array.isArray(shown?.cards) ? shown.cards : [];
        const covered = cards.flatMap(card => Array.isArray(card.recordIndices) ? card.recordIndices : []);
        if (cards.length >= 2 && Array.isArray(shown?.pages) &&
            cards.length === shown.pages.length + 1 &&
            shown.analysis?.proof === proof &&
            shown.items?.length === 1 && shown.items[0]?.entry?.index === 0 &&
            covered.length === cards.length && covered.every(index => index === 0))
          readableRecords.add(records[0]);
      } catch (_) {}
    }
    if (proof.version === 1 && proof.mode === 'direct' &&
        records.length === 1 && records[0].name === 'conn-gate-quota') {
      try {
        const shown = ConnGateSingleView.render(proof, trace);
        if (shown?.cards.length) readableRecords.add(records[0]);
      } catch (_) {}
    }
    if (proof.mode === 'direct' && proof.cancellation === true) {
      try {
        const shown = ColorDifferenceView.renderChain(proof, trace);
        if (shown?.cards.length) records.forEach(record => readableRecords.add(record));
      } catch (_) {}
      try {
        const shown = NZeroPairsView.render(proof, trace);
        if (shown?.cards.length) records.forEach(record => readableRecords.add(record));
      } catch (_) {}
    }
    const readableViews = [ConnReachGroupView, OutsideNeighborCoverView,
      DominoPartnerExclusionView, DominoKnownMineContactView, DominoPartnerExistenceView].filter(Boolean);
    if (Wall2SimpleView && trace.steps.length === records.length && trace.steps.length > 0 &&
        trace.steps.every(entry => Wall2SimpleView.handles(entry?.step?.op))) {
      try {
        const shown = Wall2SimpleView.render(proof, trace);
        const items = Array.isArray(shown?.items) ? shown.items : [];
        const cards = Array.isArray(shown?.cards) ? shown.cards : [];
        if (items.length === trace.steps.length && cards.length === trace.steps.length &&
            items.every((item, index) => item?.analysis &&
              item.analysis.op === trace.steps[index].step.op &&
              item.card === cards[index]))
          records.forEach(record => readableRecords.add(record));
      } catch (_) {}
    }
    for (const record of records) {
      for (const view of readableViews) {
        if (!view.handles(record.name)) continue;
        try { if (view.inspect(proof, record.traceEntry)) readableRecords.add(record); } catch (_) {}
      }
      if (WeightedSideComparisonView && WeightedSideComparisonView.handles(record.name)) {
        try { if (WeightedSideComparisonView.inspect(proof, [record.traceEntry])) readableRecords.add(record); } catch (_) {}
      }
    }
    if (proof.mode === 'direct' && proof.cancellation === true && records.length === 3 &&
        records[0].name === 'n.color-balance' && records[1].name === 'n.difference-upper-bound' && records[2].name === 'remainder') {
      try {
        const shown = CancellationZeroFillView.render(proof, records.map(record => record.traceEntry));
        if (shown?.cards.length === 3) records.forEach(record => readableRecords.add(record));
      } catch (_) {}
    }
    if (proof.mode === 'direct' && proof.domino === true) {
      try {
        const shown = DominoPartnerExclusionChainView.render(proof, trace);
        if (shown?.cards.length) records.forEach(record => readableRecords.add(record));
      } catch (_) {}
    }
    if (proof.mode === 'direct' && proof.p === true) {
      try {
        const shown = PArcSaturationView.render(proof, trace);
        if (shown?.cards.length) records.forEach(record => readableRecords.add(record));
      } catch (_) {}
    }
    if (proof.mode === 'direct' && proof.balance === true &&
        records.every(record => !record.traceEntry.children?.length)) {
      let shown = null;
      try {
        shown = BalanceSourceChainView.render(proof, trace);
        const covered = shown?.cards.flatMap(card => card.recordIndices);
        if (shown?.cards.length && covered.length === trace.steps.length &&
            covered.every((index, i) => index === trace.steps[i].index))
          records.forEach(record => readableRecords.add(record));
      } catch (_) {}
      if (!shown?.cards.length) {
        try {
          const entries = records.map(record => record.traceEntry);
          const legacy = BalanceDifferenceFillView.render(proof, trace) ||
            BalanceEqualLineFloorView.render(proof, trace) ||
            BalanceParityView.render(proof, trace) ||
            BalanceLineFillView.render(proof, entries) ||
            BalanceCountView.render(proof, entries);
          if (legacy?.cards.length) records.forEach(record => readableRecords.add(record));
        } catch (_) {}
      }
    }
    if (proof.mode === 'direct' && proof.conn === true &&
        records.map(record => record.name).join('|') === 'source|remainder|remainder|count.conn-separator|count-fill') {
      try {
        const shown = ConnCapacityPartitionView.render(proof, records.map(record => record.traceEntry));
        if (shown?.cards.length === 3) records.forEach(record => readableRecords.add(record));
      } catch (_) {}
    }
    if (proof.mode === 'direct' && proof.cross === true) {
      try {
        const shown = CrossCountView.renderChain(proof, trace);
        if (shown?.cards.length) records.forEach(record => readableRecords.add(record));
      } catch (_) {}
      try {
        const shown = XOverlapTightView.render(proof, trace);
        if (shown?.cards.length && shown.info.sources.every(source => source.value === 1))
          records.forEach(record => readableRecords.add(record));
      } catch (_) {}
    }
    return { readableRecords, totalCapacityRecords, capacityRecords, differenceRecords };
  }

  function inspectPresentationStyleForProof(proof, trace, input) {
    const flags = { enumeration: false, cases: false, refutation: false,
      implication: false, arithmetic: false, attention: false };
    if (!proof || !trace) return flags;
    let text = '';
    const renderer = loadProofRenderer();
    if (renderer && typeof renderer.renderProofText === 'function') {
      try { text = renderer.renderProofText(proof, input) || ''; } catch (_) { text = ''; }
    }
    const textAnalysis = analyzePresentationText(text);
    if (textAnalysis.refutation.length) flags.refutation = true;
    if (textAnalysis.cases.length) flags.cases = true;
    if (textAnalysis.arithmetic.length) flags.arithmetic = true;
    if (textAnalysis.enumeration) flags.enumeration = true;
    const records = presentationStyleRecords(proof, trace);
    const exemptions = inspectPresentationRecordExemptions(proof, trace, input, records);
    const implicationOps = new Set(['bool.anchored-cover', 'bool.cover',
      'bool.count-implication', 'bool.apply', 'bool.transitive']);
    const hiddenEnumerationOps = new Set(['x-network', 'n-network-cancel',
      'bool.one-mine-layouts', 'count.local-layout', 'clue-exclusive-counts']);
    for (const record of records) {
      const { name, step, rule, traceEntry } = record;
      const structural = presentationRecordStructuralStyles(record);
      if (structural.cases) flags.cases = true;
      if (structural.refutation) flags.refutation = true;
      if (structural.enumeration) flags.enumeration = true;
      if (step.kind === 'lemma') {
        flags.cases = true;
        flags.refutation = true;
      }
      const wallRelations = step.kind === 'derive' &&
        (name === 'wall-chain' || name === 'wall-unit') && traceEntry.before
        ? wallStepImplicationDependencies(proof, traceEntry.before, step) : [];
      const claimsImplication = Array.isArray(step.claims) && step.claims.some(claim =>
        claim && claim.prop && claim.prop.theory === 'implication');
      if (implicationOps.has(name) || name.startsWith('implication.') ||
          claimsImplication || wallRelations.length > 0) flags.implication = true;
      // Exemption order mirrors scan_proof_audit after its implication check.
      if (exemptions.readableRecords.has(record)) continue;
      if (exemptions.totalCapacityRecords.has(record)) continue;
      if (exemptions.capacityRecords.has(record)) continue;
      if (exemptions.differenceRecords.has(record)) continue;
      if (name === 'domino-local-network-fill') {
        if (rule && Number.isInteger(rule.focus)) continue;
        flags.arithmetic = true;
        flags.attention = true;
        continue;
      }
      if (hiddenEnumerationOps.has(name)) continue;
      const opStyle = operatorStyleFlags(step, rule);
      if (opStyle.attention) flags.attention = true;
      if (opStyle.arithmetic) flags.arithmetic = true;
    }
    return flags;
  }

  // Local-arrangement cards (two-op [W] wall-chain relays) expose their real
  // presentation traits from the actual card/spec records: window/branch
  // alternatives give cases, excluded boards give refutation, and only an
  // intermediate implication card gives implication. Branch assumptions in
  // C/M are classification, not implication.
  function inspectLocalArrangementPresentation(proof) {
    if (!proof || typeof proof !== 'object' || proof.wall !== true ||
        proof.mode !== 'direct' || proof.root?.steps?.length !== 1) return null;
    const rule = proof.root.steps[0]?.rule;
    if (!rule || rule.type !== 'wall-chain' || !Array.isArray(rule.ops) || rule.ops.length !== 2)
      return null;
    const facts = proof.facts;
    if (!facts || typeof facts.length !== 'number') return null;
    const state = Array.isArray(facts) ? facts.slice() : Array.from(facts);
    const renderer = loadProofRenderer();
    if (!renderer || typeof renderer.inspectWallArrangementPresentation !== 'function') return null;
    try { return renderer.inspectWallArrangementPresentation(proof, state); }
    catch (_) { return null; }
  }

  function analysisPresentationFlags(analysis) {
    const flags = { enumeration: false, cases: false, refutation: false, implication: false };
    if (!analysis || typeof analysis !== 'object') return flags;
    const list = Array.isArray(analysis.flags) ? analysis.flags.map(String) : [];
    const joined = list.join(' ');
    if (analysis.hasImplications === true ||
        (Array.isArray(analysis.implications) && analysis.implications.length) ||
        /implication/i.test(joined)) flags.implication = true;
    if (analysis.hasRefutation === true || analysis.usesRefutation === true ||
        analysis.refutation === true || /refut|exclu|contradict/i.test(joined)) flags.refutation = true;
    if (analysis.hasCases === true || analysis.usesCases === true ||
        analysis.cases === true || /case|branch/i.test(joined)) flags.cases = true;
    if (analysis.enumeration === true || analysis.mode === 'projected-enumeration' ||
        analysis.mode === 'compact-window-min-gap') flags.enumeration = true;
    if (typeof analysis.classification === 'string' &&
        /small-enumeration/i.test(analysis.classification)) flags.enumeration = true;
    const branchPlan = analysis.branchPlan;
    if (branchPlan && typeof branchPlan === 'object') {
      const branches = Array.isArray(branchPlan.branches) ? branchPlan.branches : [];
      if (branches.length > 1) flags.cases = true;
      if (branches.some(branch => branch && (
        branch.status === 'excluded' || branch.contradiction ||
        /exclu|refut/i.test(String(branch.status || ''))))) flags.refutation = true;
      if (Array.isArray(branchPlan.coverage) && branchPlan.coverage.some(item =>
        item && /exclu|refut/i.test(String(item.status || '')))) flags.refutation = true;
    }
    if (Array.isArray(analysis.unmet)) {
      if (analysis.unmet.includes('avoidImplications')) flags.implication = true;
      if (analysis.unmet.includes('avoidCases')) flags.cases = true;
      if (analysis.unmet.includes('avoidRefutation')) flags.refutation = true;
    }
    for (const [key, value] of Object.entries(analysis)) {
      if (key === 'classification') continue;
      if (typeof value !== 'boolean' && typeof value !== 'string' && !Array.isArray(value)) continue;
      const text = Array.isArray(value) ? value.map(String).join(' ') : String(value);
      if (/refut|exclu/i.test(key) && (value === true || /refut|exclu/i.test(text))) flags.refutation = true;
      if (/case|branch/i.test(key) && (value === true || /case|branch/i.test(text))) flags.cases = true;
      if (/implication/i.test(key) && (value === true || /implication/i.test(text))) flags.implication = true;
      if (/enumeration|enumerates/i.test(key) && value === true) flags.enumeration = true;
    }
    return flags;
  }

  function mergePresentationFlags(...parts) {
    const result = { enumeration: false, cases: false, refutation: false, implication: false };
    for (const part of parts) {
      if (!part) continue;
      for (const key of Object.keys(result)) if (part[key] === true) result[key] = true;
    }
    return result;
  }

  function presentationClassification(flags) {
    const parts = [];
    if (flags.enumeration) parts.push('enumeration');
    if (flags.cases) parts.push('cases');
    if (flags.refutation) parts.push('refutation');
    if (flags.implication) parts.push('implication');
    return parts.length ? parts.join('+') : 'direct';
  }

  function preferenceKeyList(requested) {
    const keys = ['avoidRefutation', 'avoidCases', 'avoidAttention'];
    if (typeof requested?.avoidImplications === 'boolean') keys.push('avoidImplications');
    if (typeof requested?.avoidArithmetic === 'boolean') keys.push('avoidArithmetic');
    return keys;
  }

  function unmetFromPresentation(flags, requested) {
    if (!requested) return [];
    return preferenceKeyList(requested).filter(key => {
      if (requested[key] !== true) return false;
      if (key === 'avoidRefutation') return flags.refutation === true;
      if (key === 'avoidCases') return flags.cases === true;
      if (key === 'avoidImplications') return flags.implication === true;
      if (key === 'avoidArithmetic') return flags.arithmetic === true;
      if (key === 'avoidAttention') return flags.attention === true;
      return false;
    });
  }

  function publicPresentationTraits(flags, proof, forcedUnavailable = [], methodLabel = '') {
    const enumeration = flags.enumeration === true || /枚举/.test(String(methodLabel || ''));
    const combined = { ...flags, enumeration };
    return {
      enumeration,
      cases: flags.cases === true,
      refutation: flags.refutation === true,
      implication: flags.implication === true,
      arithmetic: flags.arithmetic === true,
      attention: flags.attention === true,
      classification: presentationClassification(combined),
      unmet: Array.isArray(proof?.selection?.unmet) ? proof.selection.unmet.slice() : [],
      ...(forcedUnavailable.length ? { forcedUnavailable: forcedUnavailable.slice() } : {}),
    };
  }

  function canonicalProofIdentity(proof) {
    if (!proof || typeof proof !== 'object') return '';
    const clean = (value, key) => {
      if (Array.isArray(value)) return value.map(item => clean(item));
      if (!value || typeof value !== 'object') return value;
      const out = {};
      for (const name of Object.keys(value).sort()) {
        if (name === 'stats' || name === 'verified' || name === 'verifyErrors') continue;
        if (key === 'selection' && name !== 'presentation') continue;
        out[name] = clean(value[name], name);
      }
      return out;
    };
    const out = {};
    for (const name of Object.keys(proof).sort()) {
      if (name === 'stats' || name === 'verified' || name === 'verifyErrors') continue;
      if (name === 'selection') {
        const selection = proof.selection;
        if (selection && typeof selection === 'object' && selection.presentation !== undefined)
          out.selection = { presentation: clean(selection.presentation, 'presentation') };
        continue;
      }
      out[name] = clean(proof[name], name);
    }
    return JSON.stringify(out);
  }

  // Normalize explicit selection preferences. forceEnumeration and
  // forceRefutation are mutually exclusive; if a caller supplies both true,
  // forceEnumeration wins deterministically. forceEnumeration never disables
  // the avoid* preferences, so other clue styles keep their original choice.
  function normalizePreferences(proofPreferences) {
    if (proofPreferences == null) return null;
    const preferenceKeys = ['avoidRefutation', 'avoidCases', 'avoidAttention'];
    if (typeof proofPreferences.avoidImplications === 'boolean') preferenceKeys.push('avoidImplications');
    if (typeof proofPreferences.avoidArithmetic === 'boolean') preferenceKeys.push('avoidArithmetic');
    const requested = Object.fromEntries(preferenceKeys.map(k => [k, proofPreferences[k] === true]));
    if (typeof proofPreferences.excludeMisc === 'boolean') requested.excludeMisc = proofPreferences.excludeMisc;
    if (typeof proofPreferences.forceEnumeration === 'boolean') requested.forceEnumeration = proofPreferences.forceEnumeration;
    if (typeof proofPreferences.forceRefutation === 'boolean') requested.forceRefutation = proofPreferences.forceRefutation;
    if (requested.forceEnumeration) requested.forceRefutation = false;
    if (requested.forceRefutation) {
      requested.avoidRefutation = false;
      if (typeof requested.forceEnumeration === 'boolean') requested.forceEnumeration = false;
    }
    return requested;
  }

  // Reuse the complete WallEnumeration View as the strict gate for a forced
  // [W] enumeration proof. The View must cover the single wall-unit step, its
  // full conclusions, target, and authorized clue evidence, and render cards.
  function completeWallEnumerationView(proof, before, step) {
    if (!WallEnumeration || !proof || proof.version !== 1 || proof.mode !== 'direct' ||
        proof.wall !== true || proof.root?.direct !== true ||
        !Array.isArray(proof.root.steps) || proof.root.steps.length !== 1)
      return null;
    const rootStep = proof.root.steps[0];
    if (!step || !rootStep || step.kind !== 'derive' || rootStep.kind !== 'derive' ||
        step.rule?.type !== 'wall-unit' || rootStep.rule?.type !== 'wall-unit' ||
        !Array.isArray(step.rule.cells) || !step.rule.cells.length ||
        !Array.isArray(rootStep.rule.cells) || rootStep.rule.cells.length !== step.rule.cells.length ||
        rootStep.rule.cells.some((cell, index) => cell !== step.rule.cells[index]) ||
        !Array.isArray(step.conclusions) || !step.conclusions.length ||
        !Array.isArray(rootStep.conclusions) || rootStep.conclusions.length !== step.conclusions.length ||
        !Array.isArray(proof.clues) || proof.clues.length < 2 ||
        !proof.target || !Number.isInteger(proof.target.cell) ||
        (proof.target.value !== SAFE && proof.target.value !== MINE))
      return null;
    const stepKeys = new Set();
    for (const item of step.conclusions) {
      if (!item || !Number.isInteger(item.cell) || (item.val !== SAFE && item.val !== MINE))
        return null;
      stepKeys.add(`${item.cell}:${item.val}`);
    }
    if (stepKeys.size !== step.conclusions.length ||
        !rootStep.conclusions.every(item => item &&
          stepKeys.has(`${item.cell}:${item.val}`)))
      return null;
    const analysis = WallEnumeration.inspect(proof, before, step);
    if (!analysis || !Array.isArray(analysis.conclusions) ||
        analysis.conclusions.length !== step.conclusions.length ||
        !analysis.conclusions.every(item => item &&
          stepKeys.has(`${item.cell}:${item.val}`)))
      return null;
    if (!analysis.target || analysis.target.cell !== proof.target.cell ||
        analysis.target.value !== proof.target.value ||
        !Array.isArray(analysis.evidence) || !analysis.evidence.length)
      return null;
    const evidenceCells = new Set();
    for (const item of analysis.evidence) {
      if (!item || item.kind !== 'clue' || !Number.isInteger(item.cell) ||
          !Number.isInteger(item.value) || evidenceCells.has(item.cell))
        return null;
      const clue = proof.clues.find(entry => entry && entry.cell === item.cell);
      if (!clue || clue.value !== item.value) return null;
      evidenceCells.add(item.cell);
    }
    if (!step.rule.cells.every(cell => evidenceCells.has(cell))) return null;
    if (analysis.mode === 'compact-window-min-gap' && proof.clues.length !== 2) return null;
    let rendered;
    try {
      rendered = WallEnumeration.render(proof, before, { ...step, kind: 'derive' }, { first: 1 });
    } catch (_) { return null; }
    if (!rendered || !Array.isArray(rendered.cards) || !rendered.cards.length) return null;
    return analysis;
  }

  // A projected enumeration is a presentation of the existing wall-chain
  // certificate, never a new mathematical step. The selection metadata only
  // dispatches here; the complete fresh public replay, input binding, raw
  // claims guard, step/fact/card coverage and focus bounds all come from the
  // real ProjectedView.
  function isProjectedWallEnumerationPresentation(proof) {
    const presentation = proof && proof.selection && proof.selection.presentation;
    return Boolean(presentation && typeof presentation === 'object' &&
      presentation.type === 'projected-wall-enumeration');
  }

  function completeWallProjectedEnumeration(proof, input) {
    if (!ProjectedView || typeof ProjectedView.render !== 'function') return null;
    if (!input || typeof input !== 'object' || Array.isArray(input)) return null;
    if (!ChainView || typeof ChainView.validateClaimsContainers !== 'function') return null;
    try {
      ChainView.validateClaimsContainers(proof, { directChain: true });
      ChainView.validateClaimsContainers(input, { directChain: true });
    } catch (_) {
      return null;
    }
    if (!proof || proof.version !== 1 || proof.mode !== 'direct' ||
        proof.wall !== true || proof.root?.direct !== true ||
        !Array.isArray(proof.root.steps) || proof.root.steps.length !== 1)
      return null;
    const step = proof.root.steps[0];
    if (!step || step.kind !== 'derive' || step.rule?.type !== 'wall-chain' ||
        !Array.isArray(step.rule.ops) || !step.rule.ops.length ||
        !Array.isArray(proof.facts) || !Array.isArray(proof.clues) ||
        !proof.target || typeof proof.target !== 'object')
      return null;
    let shown;
    try {
      shown = ProjectedView.render(proof, Array.from(proof.facts), step,
        { input, first: 1 });
    } catch (_) {
      return null;
    }
    if (!shown || !shown.analysis || !Array.isArray(shown.cards) ||
        !shown.cards.length || typeof shown.text !== 'string' || !shown.text ||
        typeof shown.html !== 'string' || !shown.html)
      return null;
    const analysis = shown.analysis;
    if (analysis.mode !== 'projected-enumeration' ||
        analysis.classification !== 'small-enumeration-candidate')
      return null;
    if (!analysis.target || analysis.target.cell !== proof.target.cell ||
        analysis.target.value !== proof.target.value)
      return null;
    if (!Array.isArray(analysis.evidence) ||
        analysis.evidence.length !== proof.clues.length)
      return null;
    if (analysis.evidence.some((item, index) => !item || item.kind !== 'clue' ||
        item.cell !== proof.clues[index].cell || item.value !== proof.clues[index].value))
      return null;
    if (!Array.isArray(analysis.conclusions) ||
        !Array.isArray(step.conclusions) ||
        analysis.conclusions.length !== step.conclusions.length ||
        analysis.conclusions.some((item, index) => !item ||
          item.cell !== step.conclusions[index].cell ||
          item.val !== step.conclusions[index].val))
      return null;
    const coverage = analysis.traceCoverage;
    if (!coverage || coverage.freshPublicReplay !== true ||
        coverage.inputBound !== true || coverage.rootSteps !== 1 ||
        coverage.traceSteps !== 1 ||
        coverage.opsCovered !== step.rule.ops.length ||
        coverage.opFactsCovered !== true ||
        coverage.conclusionsCovered !== true || coverage.goalCovered !== true)
      return null;
    if (!analysis.inputBinding || analysis.inputBinding.bound !== true)
      return null;
    if (!Array.isArray(analysis.focus) || !analysis.focus.length ||
        analysis.initialCount !== 2 ** analysis.focus.length)
      return null;
    if (analysis.outsideFocusAssumedSafe !== false) return null;
    if (!Array.isArray(analysis.finalSchemes) ||
        !Number.isInteger(analysis.finalCount) ||
        analysis.finalCount !== analysis.finalSchemes.length ||
        analysis.finalCount < 1)
      return null;
    if (shown.cards.length !== analysis.cardCount ||
        analysis.cardCount !== step.rule.ops.length + 1)
      return null;
    if (JSON.stringify(shown.step) !== JSON.stringify(step)) return null;
    if (!Array.isArray(analysis.ops) ||
        analysis.ops.length !== step.rule.ops.length)
      return null;
    for (let index = 0; index < step.rule.ops.length; index++) {
      const op = step.rule.ops[index], record = analysis.ops[index];
      if (!op || !record || record.index !== index ||
          record.factHolds !== true || record.projectionVerified !== true)
        return null;
      if (!record.fact ||
          JSON.stringify(record.fact) !== JSON.stringify(op.fact))
        return null;
      if (!Array.isArray(record.clues) ||
          JSON.stringify(record.clues) !== JSON.stringify(op.clues))
        return null;
      if (!Array.isArray(record.from) ||
          JSON.stringify(record.from) !== JSON.stringify(op.from))
        return null;
      if (!Array.isArray(record.afterMasks) || !record.afterMasks.length ||
          !Array.isArray(record.factChecks) ||
          record.factChecks.length !== record.afterMasks.length ||
          record.factChecks.some(check => !check || check.holds !== true))
        return null;
    }
    return shown;
  }

  function visibleWallEnumerationProof(proof, input) {
    if (!proof || typeof proof !== 'object' || proof.wall !== true) return false;
    if (isProjectedWallEnumerationPresentation(proof)) {
      try { return Boolean(completeWallProjectedEnumeration(proof, input)); }
      catch (_) { return false; }
    }
    const steps = proof.root?.steps;
    if (proof.mode === 'direct' && Array.isArray(steps) && steps.length === 1 &&
        steps[0]?.kind === 'derive' && steps[0].rule?.type === 'wall-unit') {
      try {
        return Boolean(WallEnumeration &&
          WallEnumeration.inspect(proof, Int8Array.from(proof.facts || []), steps[0]));
      } catch (_) { return false; }
    }
    return false;
  }

  // Traits describe the actual human-readable presentation, not merely
  // proof.root.direct. Complete W enumerations keep their small-enumeration
  // classification; projected case explanations and conditional wall-chain
  // cards expose classification/refutation/implication explicitly.
  function presentationForProof(proof, input, shown) {
    const flags = { enumeration: false, cases: false, refutation: false,
      implication: false, arithmetic: false };
    if (!proof || typeof proof !== 'object') return flags;
    const local = inspectLocalArrangementPresentation(proof);
    if (local) return {
      enumeration: local.enumeration === true,
      cases: local.cases === true,
      refutation: local.refutation === true,
      implication: local.implication === true,
      arithmetic: false,
      attention: false,
    };
    const projected = isProjectedWallEnumerationPresentation(proof);
    let display = shown || null;
    if (projected && !display) {
      try { display = completeWallProjectedEnumeration(proof, input); }
      catch (_) { display = null; }
    }
    let dependencies = [];
    try { dependencies = proofWallImplicationDependencies(proof); } catch (_) {}
    if (dependencies.length) flags.implication = true;
    if (display?.analysis) {
      const analysisFlags = analysisPresentationFlags(display.analysis);
      if (analysisFlags.enumeration) flags.enumeration = true;
      if (analysisFlags.cases) flags.cases = true;
      if (analysisFlags.refutation) flags.refutation = true;
      if (analysisFlags.implication) flags.implication = true;
    }
    if (projected && display) {
      flags.enumeration = true;
      flags.cases = true;
      const analysisTraits = display.analysis?.preferenceTraits;
      if (display.analysis?.usesClassification === true ||
          analysisTraits?.avoidCases === true) flags.cases = true;
      if (display.analysis?.usesRefutation === true ||
          analysisTraits?.avoidRefutation === true) flags.refutation = true;
      if (display.analysis?.usesImplications === true ||
          analysisTraits?.avoidImplications === true) flags.implication = true;
    }
    const visible = visibleWallEnumerationProof(proof, input);
    if (visible) flags.enumeration = true;
    if (proof.wall !== true) return flags;
    let text = display?.text || '';
    if (!text) {
      const renderer = loadProofRenderer();
      if (renderer && typeof renderer.renderProofText === 'function') {
        try { text = renderer.renderProofText(proof, input) || ''; }
        catch (_) { text = ''; }
      }
    }
    if (!text) return flags;
    const textFlags = presentationTextFlags(text);
    if (textFlags.arithmetic) flags.arithmetic = true;
    if (projected) {
      if (textFlags.cases) flags.cases = true;
      if (textFlags.refutation) flags.refutation = true;
      if (textFlags.implication) flags.implication = true;
    } else if (visible) {
      // Old compact small enumerations stay clean; an explicit presentation
      // with hypothesis/classification branches is marked honestly.
      const analysisFlags = analysisPresentationFlags(display?.analysis);
      const branchRepresentation = PRESENTATION_CLASSIFICATION_HINT.test(String(text));
      if (branchRepresentation || analysisFlags.cases || analysisFlags.refutation) {
        if (textFlags.cases || branchRepresentation || analysisFlags.cases) flags.cases = true;
        if (textFlags.refutation || analysisFlags.refutation) flags.refutation = true;
        if (textFlags.implication || analysisFlags.implication) flags.implication = true;
      }
    } else {
      if (textFlags.cases) flags.cases = true;
      if (textFlags.refutation) flags.refutation = true;
      if (textFlags.implication) flags.implication = true;
    }
    return flags;
  }

  function encodeAtMost(s, lits, k) {
    const m = lits.length;
    if (k < 0) return false;
    if (k >= m) return true;
    if (k === 0) { for (const l of lits) s.addClause([-l]); return true; }
    const base = s.nVars;
    const idx = (i, j) => base + i * k + j; // s[i][j], i=0..m-2, j=1..k
    s.nVars = base + (m - 1) * k;
    for (let i = 0; i <= m - 2; i++) {
      s.addClause([-lits[i], idx(i, 1)]);
      if (i >= 1) {
        for (let j = 2; j <= k; j++) s.addClause([-lits[i], -idx(i - 1, j - 1), idx(i, j)]);
        for (let j = 1; j <= k; j++) s.addClause([-idx(i - 1, j), idx(i, j)]);
      }
    }
    for (let i = 1; i <= m - 1; i++) s.addClause([-lits[i], -idx(i - 1, k)]);
    return true;
  }

  // SAT checks board facts and selected evidence; it is not part of certificate replay.
  function createSatModel({N, n, clues, multi, liar, wall, cancellation, coloring, total, quad, triple, conn, outside, domino, cross, reach, p, e, snake, balance}, onSolve = () => {}) {
    const connTheory = Outside.combineTheories(conn ? makeConnTheory(N) : null, outside ? Outside.makeOutsideTheory(N) : null);
    const blocks = quad || outside ? E.quadBlocks(N) : [];
    const clueCNF = E.encodeConstraints(N, [...clues.map(c => ({
      kind: 'clue', cell: c.cell, value: c.value, multi, liar, wall, p, e,
      cross: cross === true || c.cross === true,
      reach: c.reach || reach || 2,
      cancellation: cancellation === true || c.cancellation === true,
      coloring: c.coloring || coloring || 'checker',
    })), ...(snake ? [{kind:'snake'}] : []), ...(balance ? [{kind:'balance'}] : [])]);
    const satVarCount = clueCNF.varCount, clueClauses = clueCNF.enc;

    return function satModel(st, extra) {
      onSolve();
      const s = new FastSatSolver();
      s.nVars = satVarCount;
      for (let i = 0; i < n; i++) {
        if (st[i] === MINE) s.addClause([i + 1]);
        else if (st[i] === SAFE) s.addClause([-(i + 1)]);
      }
      if (extra) s.addClause([extra.val === MINE ? extra.cell + 1 : -(extra.cell + 1)]);
      for (const cls of clueClauses) for (const cl of cls) s.addClause(cl.slice());
      if (quad) for (const block of blocks) s.addClause(block.map(i => i + 1));
      if (triple) for (const block of E.tripleBlocks(N)) s.addClause(block.map(i => -(i + 1)));
      if (domino) for (const cl of E.dominoClauses(N)) s.addClause(cl.slice());
      if (total != null) {
        let mfix = 0; const U = [];
        for (let i = 0; i < n; i++) {
          if (st[i] === MINE) mfix++;
          else if (st[i] === UNK) U.push(i + 1);
        }
        const need = total - mfix;
        if (need < 0 || need > U.length) return null;
        if (!encodeAtMost(s, U, need)) return null;
        if (!encodeAtMost(s, U.map(v => -v), U.length - need)) return null;
      }
      if (outside) for (const [a,b,c,d] of blocks) {
        s.addClause([a+1,-b-1,-c-1,d+1]);s.addClause([-a-1,b+1,c+1,-d-1]);
      }
      if (connTheory) s.theory = connTheory;
      if (!(s.ok && s.solve())) return null;
      const m = new Int8Array(n);
      for (let i = 0; i < n; i++) m[i] = s.val[i + 1] === 1 ? MINE : SAFE;
      return m;
    };
  }

  // ---------- [N] cancellation direct operators ----------
  // SAT is used only as a force/consistency precheck; the certificate below is
  // built solely from symbolic color-group/capacity steps and replayed by the
  // public verifier.
  function cancellationProofObject(ctx, facts, target, steps, requested) {
    const node = { assume: null, direct: true, steps };
    return {
      version: 1, N: ctx.N, rows: ctx.rows.map(r => String(r)),
      facts: Array.from(facts),
      clues: ctx.clues.map(c => ({ cell: c.cell, value: c.value })),
      conn: !!ctx.conn, outside: !!ctx.outside, quad: !!ctx.quad, triple: !!ctx.triple,
      multi: false, liar: false, wall: false, domino: !!ctx.domino,
      cancellation: true, coloring: ctx.coloring || 'checker', total: ctx.total,
      target: { cell: target.cell, value: target.value }, mode: 'direct', root: node,
      ...(requested ? { selection: { preferences: requested, unmet: [] } } : {}),
      stats: { cancellationSteps: steps.length },
    };
  }

  function proveCancellation(ctx, facts, target, preferences, options = {}) {
    const solved = Cancellation.solveGoal(ctx, facts, target, options);
    if (!solved) return { ok: false, error: '[N] 相消变体在当前算子集合下未找到可校验的直接证明' };
    const proof = cancellationProofObject(ctx, facts, target, solved.steps, preferences);
    const checked = verifyProof(proof);
    proof.verified = checked.ok;
    proof.verifyErrors = checked.errors;
    if (!checked.ok) return { ok: false, error: '[N] 相消证书校验失败：' + checked.errors.slice(0, 3).join('；'), proof };
    return { ok: true, proof, method: '相消颜色组推导' };
  }

  // ---------- [X] cross-line direct operators ----------
  // SAT is used only as a force/consistency precheck; the certificate is built
  // solely from shared-mask group-count steps and replayed by the verifier.
  function crossProofObject(ctx, facts, target, steps, requested) {
    const node = { assume: null, direct: true, steps };
    return {
      version: 1, N: ctx.N, rows: ctx.rows.map(r => String(r)),
      facts: Array.from(facts),
      clues: ctx.clues.map(c => ({ cell: c.cell, value: c.value, cross: true, reach: c.reach || ctx.reach || 2 })),
      cross: true, reach: ctx.reach || 2, total: ctx.total,
      target: { cell: target.cell, value: target.value }, mode: 'direct', root: node,
      ...(requested ? { selection: { preferences: requested, unmet: [] } } : {}),
      stats: { crossSteps: steps.length },
    };
  }

  function proveCross(ctx, facts, target, preferences, options = {}) {
    const solved = Cross.solveGoal(ctx, facts, target, options);
    if (!solved) return { ok: false, error: '[X] 十字线变体在当前算子集合下未找到可校验的直接证明' };
    const proof = crossProofObject(ctx, facts, target, solved.steps, preferences);
    const checked = verifyProof(proof);
    proof.verified = checked.ok;
    proof.verifyErrors = checked.errors;
    if (!checked.ok) return { ok: false, error: '[X] 十字线证书校验失败：' + checked.errors.slice(0, 3).join('；'), proof };
    return { ok: true, proof, method: '十字线组计数推导' };
  }

  // Specialized clue sources publish checked facts into the same forward queue.
  // Public replay validates the proposal before the legacy solver is considered.
  function unifiedClueCounts(ctx, facts, target, preferences, options = {}) {
    const services = {
      replayNode: Certificate.replayNode,
      createReplayHandle: Certificate.createReplayHandle,
    };
    if (options.directOnly) {
      // Direct unique-intersection/remainder proofs and implication/cover
      // compositions can tie on argument effort; the unified queue keeps the
      // first equal-cost offer. Try the unconditional proof first and fall
      // back to the ordinary queue when no direct proof exists.
      const usesImplication = step => step && (
        (step.op || '').includes('implication') || step.op === 'bool.cover' ||
        (step.rule?.type || '').includes('implication') ||
        (step.claims || []).some(claim => claim.prop?.theory === 'implication'));
      services.generateOperators = (ctx, state, objective, session) => {
        const handle = Operators.generateOperators(ctx, state, objective, session);
        return {
          recordId: handle.recordId, domain: handle.domain,
          close: reason => handle.close(reason),
          advance(slice) {
            while (true) {
              const result = handle.advance(slice);
              if (result.status !== 'candidate' ||
                  !(result.candidate.steps || []).some(usesImplication)) return result;
            }
          },
        };
      };
    }
    const result = Cases.generateProof(ctx, facts, target, {
      ...(preferences || {}),
      ms: 2000, work: 500000, checks: 12000, maxDepth: 0,
      avoidRefutation: true, forceRefutation: false,
    }, services);
    return result?.status === 'proved' && result.node?.direct ? result : null;
  }

  // ---------- main proof search ----------
  const FORCE_REF_UNAVAILABLE_ERROR =
    '强制反证：本次搜索未找到可校验的反证证明。可关闭“强制使用反证法”后尝试其他证法。';
  function isActualDirectProof(proof) {
    if (!proof || typeof proof !== 'object') return false;
    return proof.mode === 'direct' ? proof.root?.direct !== false :
      (proof.version !== 2 && proof.root?.direct === true);
  }
  function finalizeEarlyDirectForced(result, options) {
    if (!result || result.ok !== true || !result.proof) return result;
    const requested = normalizePreferences(options?.preferences || null);
    if (!requested?.forceRefutation || !isActualDirectProof(result.proof)) return result;
    if (options?.allowForcedFallback !== true) return { ok: false, error: FORCE_REF_UNAVAILABLE_ERROR };
    const forced = [];
    for (const list of [result.forcedUnavailable, result.proof.selection?.forcedUnavailable]) {
      if (!Array.isArray(list)) continue;
      for (const key of list) if (!forced.includes(key)) forced.push(key);
    }
    if (!forced.includes('forceRefutation')) forced.push('forceRefutation');
    result.forcedUnavailable = forced.slice();
    if (result.proof.selection && typeof result.proof.selection === 'object') {
      result.proof.selection.forcedUnavailable = forced.slice();
    } else {
      result.proof.selection = { preferences: requested, unmet: [], forcedUnavailable: forced.slice() };
    }
    if (result.traits && typeof result.traits === 'object') result.traits.forcedUnavailable = forced.slice();
    return result;
  }
  function proveHint(input, options={}) {
    let result;
    if (Local && Local.isLocalInput(input)) result=proveLocalRuleHint(input, options);
    else {
      const localRules=['p','e','snake'].filter(key=>input[key]===true||
        (input.evidence||[]).some(ev=>ev.kind===key||ev[key]===true));
      if(localRules.length)result=proveUnifiedHint(input,{...options,avoidRefutation:true,maxDepth:0});
    else if((input.evidence||[]).some(ev=>ev.kind==='balance'))
      result=proveUnifiedHint(input,{...options,avoidRefutation:true,maxDepth:0});
    else if(options.atomicOnly)result=proveUnifiedHint(input,options);
    else {
      result=searchProof(input, false, options.alternatives === true, options.preferences || null,
        options.allowForcedFallback === true);
    }
    }
    return finalizeEarlyDirectForced(result, options);
  }

  function proveLocalRuleHint(input, options = {}) {
    try {
      const compiled = Local.compileLocalEvidence(input);
      const N = compiled.N, n = N * N;
      const ctx = {
        N, n, rows: compiled.rows.slice(), facts: compiled.factsArray.slice(),
        clues: [], localClues: compiled.clues,
        adj: buildAdj(N), target: { cell: compiled.target.cell, value: compiled.target.value },
        wall: false, multi: false, liar: false, cancellation: false,
        coloring: 'checker', cross: false, reach: 2, total: null,
        conn: false, outside: false, quad: false, triple: false, domino: compiled.domino === true,
        p: false, e: false, snake: false, balance: false,
      };
      const services = {
        registry: Certificate.registry,
        inspectOperator: Certificate.inspectOperator,
        generateOperators: Certificate.generateOperators,
        createConflictHandle: Certificate.createConflictHandle,
        replayNode: Certificate.replayNode,
        createReplayHandle: Certificate.createReplayHandle,
      };
      const generated = Cases.generateProof(ctx, compiled.factsArray, compiled.target, {
        ...options, ...(options.preferences || {}),
        avoidRefutation: true, maxDepth: 0,
      }, services);
      if (generated.status !== 'proved' || !generated.node) {
        return { ok: false, error: '逐线索局部规则搜索在本次预算内未找到完整证明', stats: generated.stats || null };
      }
      const proof = {
        version: 2, N, rows: compiled.rows.slice(), facts: compiled.factsArray.slice(),
        evidence: JSON.parse(JSON.stringify(compiled.evidence)),
        clues: JSON.parse(JSON.stringify(compiled.clues)),
        target: { cell: compiled.target.cell, value: compiled.target.value },
        root: generated.node,
        mode: generated.node.direct ? 'direct' : 'refutation',
        ...(compiled.domino === true ? { domino: true } : {}),
        stats: { unifiedSearch: generated.stats, discoveryEffort: generated.effort },
      };
      const checked = verifyProof(proof);
      proof.verified = checked.ok; proof.verifyErrors = checked.errors;
      return checked.ok
        ? { ok: true, proof, method: '逐线索局部规则统一推导', alternatives: [] }
        : { ok: false, error: '逐线索局部规则证书校验失败：' + checked.errors.join('；'), proof };
    } catch (error) {
      return { ok: false, error: error.message || String(error), errorCode: error.code };
    }
  }

  function proveUnifiedHint(input,options={}) {
    try {
      const N=input.N,n=N*N,rows=Array.isArray(input.rows)?input.rows.slice():String(input.rows).trim().split(/\r?\n/);
      const wall=input.wall===true,multi=input.multi===true,liar=input.liar===true;
      const rule=key=>input[key]===true||(input.evidence||[]).some(ev=>ev.kind===key||ev[key]===true);
      const p=rule('p'),e=rule('e'),snake=rule('snake');
      if((p||e)&&[p,e,multi,liar,wall,rule('cancellation'),rule('cross')].filter(Boolean).length!==1)
        return {ok:false,error:'[P]、[E] 与其他数字读法不能同时解释线索'};
      const cancellation = input.cancellation === true || (input.evidence||[]).some(e=>e.kind==='cancellation');
      const coloring = (input.evidence||[]).find(e=>e.kind==='cancellation')?.coloring || input.coloring || 'checker';
      const cross = input.cross === true || (input.evidence||[]).some(e=>e.kind==='cross');
      const crossReach = (input.evidence||[]).find(e=>e.kind==='cross')?.reach || input.reach || 2;
      if(cross && (multi||liar||wall||cancellation||input.domino===true))return {ok:false,error:'[X] 十字线不能与 [M]、[L]、[W]、[N] 或 [D] 同时解释线索'};
      if(cancellation && (multi||liar||wall))return {ok:false,error:'[N] 相消不能与 [M]、[L] 或 [W] 同时解释线索'};
      if(!validRows(N,rows,wall)||!validTarget(input.target,n))return {ok:false,error:'盘面或目标格式无效'};
      const facts=parseRows(N,rows,wall),clues=(input.evidence||[]).filter(e=>e.kind==='clue').map(({cell,value})=>({cell,value,...(cross?{cross:true,reach:crossReach}:{})}));
      if(facts[input.target.cell]!==UNK)return {ok:false,error:'目标格不是未知格'};
      const evidenceError=clueEvidenceError(N,rows,facts,clues,multi,liar,wall,cancellation,cross,{p,e});if(evidenceError)return {ok:false,error:evidenceError};
      const totalInfo=E.readTotal(N,input.evidence||[]);if(totalInfo.error)return {ok:false,error:totalInfo.error};
      const flags=kind=>(input.evidence||[]).some(e=>e.kind===kind);
      const balance=flags('balance');
      const domino = input.domino === true || flags('domino');
      const ctx={N,n,rows,facts,clues,adj:buildAdj(N),target:input.target,wall,multi,liar,cancellation,coloring,cross,reach:crossReach,total:totalInfo.total,conn:flags('conn'),outside:flags('outside'),quad:flags('quad'),triple:flags('triple'),domino,p,e,snake,balance};
      ctx.excludeMisc=options.preferences?.excludeMisc===true;
      if (!createSatModel(ctx)(facts)) return {ok:false,error:inconsistentBoard};
      // [N] signed-difference certificates use dedicated color-group operators;
      // the SAT precheck above only confirms force/consistency and never enters
      // the certificate.
      if (cancellation||cross) {
        const generated=unifiedClueCounts(ctx,facts,input.target,options.preferences||options);
        if(generated){
          const root=Certificate.pruneDirect(ctx,generated.node);
          const proof={version:2,N,rows,facts:Array.from(facts),clues,
            conn:ctx.conn,outside:ctx.outside,quad:ctx.quad,triple:ctx.triple,
            multi,liar,wall,total:ctx.total,domino,
            ...(cancellation?{cancellation:true,coloring}:{}),
            ...(cross?{cross:true,reach:crossReach}:{}),
            target:input.target,root,mode:'direct',
            stats:{unifiedSearch:generated.stats,discoveryEffort:generated.effort}};
          const checked=verifyProof(proof);proof.verified=checked.ok;proof.verifyErrors=checked.errors;
          if(checked.ok)return {ok:true,proof,method:'统一算子推导',alternatives:[]};
        }
        return cross?proveCross(ctx,facts,input.target,options.preferences||null,{deadline:Date.now()+2500}):
          proveCancellation(ctx, facts, input.target, options.preferences || null, { unified: true });
      }
      const generated=Cases.generateProof(ctx,facts,input.target,{...options,...options.preferences},
        {replayNode:Certificate.replayNode,createReplayHandle:Certificate.createReplayHandle});
      if(generated.status==='open')return {ok:false,error:'统一算子搜索在本次预算内未找到完整证明',stats:generated.stats};
      const proof={version:2,N,rows,facts:Array.from(facts),clues,conn:ctx.conn,outside:ctx.outside,quad:ctx.quad,triple:ctx.triple,multi,liar,wall,total:ctx.total,domino,
        ...(p?{p:true}:{}),...(e?{e:true}:{}),...(snake?{snake:true}:{}),...(balance?{balance:true}:{}),
        ...(cancellation?{cancellation:true,coloring}:{}),
        ...(cross?{cross:true,reach:crossReach}:{}),
        target:input.target,root:Certificate.pruneDirect(ctx,generated.node),mode:generated.status==='proved'?'direct':'refutation',stats:{unifiedSearch:generated.stats,discoveryEffort:generated.effort}};
      const checked=verifyProof(proof);proof.verified=checked.ok;proof.verifyErrors=checked.errors;
      return checked.ok?{ok:true,proof,method:'统一算子推导',alternatives:[]}:{ok:false,error:'统一证书校验失败：'+checked.errors.join('；'),proof};
    }catch(error){return {ok:false,error:error.message};}
  }

  // Autoplay has already checked satisfiability and found exactly one forced cell.
  // Thus any direct deduction from these facts must conclude that cell.
  // The human writer explains total-triple-capacity only through disjoint
  // leaf triple groups whose one-empty requirements consume all remaining
  // empty cells.  Keep that same readability guard in default selection so
  // an unsupported capacity/clique certificate is not chosen ahead of other
  // readable candidates; preference truth stays with the audit.
  function readableTotalTripleCapacity(ctx, st, rule) {
    if (!ctx || ctx.triple !== true || !Number.isInteger(ctx.total) ||
        !Number.isInteger(ctx.N) || ctx.N < 1 || !st || st.length !== ctx.N * ctx.N ||
        !rule || rule.type !== 'total-triple-capacity' || !Array.isArray(rule.caps) ||
        !rule.caps.length) return false;
    const target = rule.target;
    if (!target || target.value !== 1 || !Number.isInteger(target.cell) ||
        target.cell < 0 || target.cell >= st.length || st[target.cell] !== -1) return false;
    let known = 0, unknown = 0;
    for (let cell = 0; cell < st.length; cell++) {
      if (st[cell] === 1) known++;
      else if (st[cell] === -1) unknown++;
    }
    const remainingMines = ctx.total - known, remainingEmpties = unknown - remainingMines;
    if (remainingMines < 0 || remainingEmpties < 0) return false;
    const used = new Set();
    let sumCount = 0, groups = 0;
    for (let index = 0; index < rule.caps.length; index++) {
      const cap = rule.caps[index];
      if (!cap || cap.kind !== 'bound' || !cap.bound || !cap.rule) return false;
      if (cap.rule.type === 'sum') {
        if (++sumCount > 1 || index !== rule.caps.length - 1) return false;
        continue;
      }
      if (cap.rule.type !== 'source' || !Array.isArray(cap.rule.from) ||
          cap.rule.from.length !== 1 || !cap.rule.from[0] ||
          cap.rule.from[0].kind !== 'triple' || !Array.isArray(cap.rule.from[0].cells) ||
          cap.rule.from[0].cells.length !== 3) return false;
      const block = cap.rule.from[0].cells.slice();
      if (new Set(block).size !== 3 ||
          block.some(cell => !Number.isInteger(cell) || cell < 0 || cell >= st.length) ||
          block.some(cell => st[cell] === 0)) return false;
      const read = Count.read({ kind: 'triple', cells: block }, ctx, st, new Map());
      if (!read || read.side !== 'max' || cap.bound.side !== 'max' ||
          read.value !== cap.bound.value || read.cells.length !== cap.bound.cells.length ||
          read.cells.some((cell, i) => cell !== cap.bound.cells[i])) return false;
      const cells = read.cells;
      if (!cells.length || cells.some(cell => st[cell] !== -1) ||
          read.value !== cells.length - 1 || cells.some(cell => used.has(cell))) return false;
      cells.forEach(cell => used.add(cell));
      if (block.filter(cell => st[cell] === 1).length + cells.length !== 3) return false;
      groups++;
    }
    return groups > 0 && !used.has(target.cell) && groups === remainingEmpties;
  }

  function hasOneStepProof(input) {
    if (Local && Local.isLocalInput(input)) {
      const result = proveHint(input, { atomicOnly: true });
      return result.ok && result.proof.mode === 'direct' && result.proof.root.steps.length === 1;
    }
    if(['p','e','snake'].some(key=>input[key]===true||
        (input.evidence||[]).some(ev=>ev.kind===key||ev[key]===true))){
      const result=proveHint(input,{atomicOnly:true});
      return result.ok&&result.proof.mode==='direct'&&result.proof.root.steps.length===1;
    }
    const result = searchProof(input, true);
    if (!result.ok) throw new Error(result.error);
    return result.oneStep;
  }

  function searchProof(input, oneStepOnly, alternatives = false, proofPreferences = null,
                        allowForcedFallback = false) {
    const comparedPreferences = proofPreferences == null ? IMPLICIT_HUMAN_PREFERENCES : proofPreferences;
    const preferenceKeys = ['avoidRefutation', 'avoidCases', 'avoidAttention'];
    if(typeof comparedPreferences?.avoidImplications==='boolean')preferenceKeys.push('avoidImplications');
    if(typeof comparedPreferences?.avoidArithmetic==='boolean')preferenceKeys.push('avoidArithmetic');
    const requested = normalizePreferences(proofPreferences);
    if (requested?.forceRefutation) requested.avoidRefutation = false;
    const preferenceSnapshot = requested || comparedPreferences;
    let forcedUnavailable = [];
    const tStart = Date.now();
    const N = input.N, n = N * N;
    const rows = Array.isArray(input.rows) ? input.rows.slice() : String(input.rows).trim().split(/\r?\n/);
    const multi = input.multi === true;
    const liar = input.liar === true, wall = input.wall === true;
    let cancellation = input.cancellation === true;
    let coloring = input.coloring || 'checker';
    let cross = input.cross === true;
    let crossReach = Number.isInteger(input.reach) ? input.reach : 2;
    const specialClues = multi || liar || wall || cancellation || cross;
    if (wall && (multi || liar)) return { ok: false, error: '[W] 不能与 [M] 或 [L] 同时解释线索' };
    if (cancellation && (multi || liar || wall)) return { ok: false, error: '[N] 相消不能与 [M]、[L] 或 [W] 同时解释线索' };
    if (cross && (multi || liar || wall || cancellation || input.domino === true))
      return { ok: false, error: '[X] 十字线不能与 [M]、[L]、[W]、[N] 或 [D] 同时解释线索' };
    if (!validRows(N, rows, wall)) return { ok: false, error: '盘面行格式不正确' };
    const facts = parseRows(N, rows, wall);
    const clues = [];
    const { total, error } = E.readTotal(N, input.evidence || []);
    if (error) return { ok: false, error };
    let conn = false, outside = false, quad = false, triple = false, domino = input.domino === true;
    for (const ev of (input.evidence || [])) {
      if (ev.kind === 'clue') clues.push({ cell: ev.cell, value: ev.value, ...(cross || ev.cross ? { cross: true, reach: ev.reach || crossReach } : {}) });
      else if (ev.kind === 'cross') {
        cross = true;
        if (Number.isInteger(ev.reach)) crossReach = ev.reach;
      }
      else if (ev.kind === 'cancellation') {
        cancellation = true;
        if (ev.coloring) coloring = ev.coloring;
      }
      else if (ev.kind === 'conn') conn = true;
      else if (ev.kind === 'outside') outside = true;
      else if (ev.kind === 'quad') quad = true;
      else if (ev.kind === 'triple') triple = true;
      else if (ev.kind === 'domino') domino = true;
    }
    if (cross && domino) return { ok: false, error: '[X] 十字线不能与 [D] 多米诺同时启用' };
    if (cancellation && (multi || liar || wall)) return { ok: false, error: '[N] 相消不能与 [M]、[L] 或 [W] 同时解释线索' };
    const target = input.target;
    if (!validTarget(target, n)) return { ok: false, error: '目标格无效或越界' };
    if (facts[target.cell] !== UNK) return { ok: false, error: '目标格在盘面事实中已是已知格' };
    const clueError = clueEvidenceError(N, rows, facts, clues, multi, liar, wall, cancellation, cross);
    if (clueError) return { ok: false, error: clueError };

    const adj = buildAdj(N);
    const ctx = { N, n, rows, clues, adj, multi, liar, wall, cancellation, coloring, cross, reach: crossReach, total, quad, triple, conn, outside, domino, facts, target };
    ctx.excludeMisc=requested?.excludeMisc===true;
    const displayCosts=new WeakMap(),argumentCosts=new WeakMap(),displayTraits=new WeakMap(),methodTraitCache=new WeakMap();
    const nodeVerified=new WeakMap(),traceStyleCache=new WeakMap();
    function argumentCost(node){
      if(!argumentCosts.has(node)){
        const proofForCheck={...ctx,facts:Array.from(facts),version:node.finish?2:1,mode:node.direct?'direct':'refutation',root:node};
        const checked=verifyProof(proofForCheck);
        if(checked.ok)nodeVerified.set(node,{proof:proofForCheck,trace:checked.trace});
        const style={arithmetic:false,implication:false,wallImplication:false};
        function walk(trace){
          for(const e of trace?.steps||[]){
            if(e.step.op==='bool.count-combination'){
              const styleKind=Composition.combinationStyle(e,preferenceSnapshot,ctx).kind;
              style[styleKind]=true;
              if(styleKind==='double-cover')style.arithmetic=true;
            }
            if(e.step.kind==='bound'&&e.step.rule?.type==='source-cover'&&e.step.rule.replacements?.length)style.arithmetic=true;
            if((e.step.kind==='linear-bound'||['clue-diff','clue-difference-capacity'].includes(e.step.rule?.type))&&
              !(e.step.rule?.type==='clue-difference-capacity'&&e.step.rule?.cap?.kind==='domino-run')&&
              !Composition.adjacentDifference(ctx,e.step,e.premises))style.arithmetic=true;
            if(e.step.kind==='derive'&&e.step.rule?.type==='domino-local-network-fill'&&!e.step.rule?.focus){
              // 多组线索/搭档名额沿共享格连续扣减，属于“很多加减”。
              // 单次总量扣减是特例，不在此标记；focus 步只取一颗锚点，按单次定格处理。
              style.arithmetic=true;
            }
            if(e.step.kind==='derive'&&
                (e.step.rule?.type==='wall-chain'||e.step.rule?.type==='wall-unit')&&
                wallStepImplicationDependencies(ctx,e.before,e.step).length){
              style.implication=true;
              style.wallImplication=true;
            }
            for(const child of e.children||[])walk(child.trace);
          }
          for(const child of trace?.children||[])walk(child.trace);
        }
        if(checked.ok)walk(checked.trace);
        displayTraits.set(node,style);
        argumentCosts.set(node,checked.ok?Cost.fromTrace(ctx,checked.trace).effort:Infinity);
      }
      return argumentCosts.get(node);
    }
    function nodeComplexity(context,state,node,inline=false,display=false){
      if(!node?.finish)return Certificate.nodeComplexity(context,state,node,inline,display);
      const key=inline+':'+display,cached=displayCosts.get(node)||new Map();
      if(!cached.has(key))cached.set(key,Certificate.nodeComplexity({...context,
        mode:node.direct?'direct':'refutation'},state,node,inline,display));
      displayCosts.set(node,cached);return cached.get(key);
    }
    const wallTextTraits = new WeakMap();
    function proofForTraits(node) {
      return {
        version: node.finish ? 2 : 1,
        ...(node.finish ? { mode: node.direct ? 'direct' : 'refutation' } :
          node.direct ? { mode: 'direct' } : {}),
        N, rows: rows.map(row => String(row)), facts: Array.from(facts),
        clues: clues.map(clue => ({ cell: clue.cell, value: clue.value,
          ...(cross ? { cross: true, reach: clue.reach || crossReach } : {}) })),
        conn, outside, quad, triple, multi, domino, ...(liar ? { liar } : {}),
        ...(wall ? { wall } : {}),
        ...(cancellation ? { cancellation: true, coloring } : {}),
        ...(cross ? { cross: true, reach: crossReach } : {}), total,
        target: { cell: target.cell, value: target.value }, root: node,
      };
    }
    function wallNodePresentationFlags(node) {
      // Presentation traits describe the certificate's actual readable
      // presentation regardless of whether the caller supplied preferences.
      // Only selection.unmet (and implicit sorting through preferenceSnapshot)
      // depends on the requested preference set.
      if (!wall) return null;
      if (wallTextTraits.has(node)) return wallTextTraits.get(node);
      const flags = { enumeration: false, cases: false, refutation: false,
        implication: false, arithmetic: false };
      let proof = null;
      try { proof = proofForTraits(node); } catch (_) { proof = null; }
      const local = proof ? inspectLocalArrangementPresentation(proof) : null;
      if (local) {
        flags.enumeration = local.enumeration === true;
        flags.cases = local.cases === true;
        flags.refutation = local.refutation === true;
        flags.implication = local.implication === true;
        flags.arithmetic = false;
        flags.localArrangement = true;
        wallTextTraits.set(node, flags);
        return flags;
      }
      const visible = Boolean(proof && visibleWallEnumerationProof(proof, null));
      if (visible) flags.enumeration = true;
      const renderer = loadProofRenderer();
      let text = '';
      if (proof && renderer && typeof renderer.renderProofText === 'function') {
        try {
          const input = {
            N, rows: rows.slice(),
            evidence: clues.map(clue => ({ kind: 'clue', cell: clue.cell, value: clue.value })),
            ...(multi ? { multi: true } : {}), ...(liar ? { liar: true } : {}),
            ...(wall ? { wall: true } : {}),
            ...(cancellation ? { cancellation: true, coloring } : {}),
            ...(cross ? { cross: true, reach: crossReach } : {}),
            ...(domino ? { domino: true } : {}), ...(quad ? { quad: true } : {}),
            ...(triple ? { triple: true } : {}), ...(conn ? { conn: true } : {}),
            ...(outside ? { outside: true } : {}), ...(total != null ? { total } : {}),
            target: { cell: target.cell, value: target.value },
          };
          text = renderer.renderProofText(proof, input) || '';
        } catch (_) { text = ''; }
      }
      if (text) {
        const textFlags = presentationTextFlags(text);
        if (textFlags.arithmetic) flags.arithmetic = true;
        if (visible) {
          // Compact small enumerations keep their existing clean classification.
          // Only an explicit hypothesis/classification presentation is marked
          // as case/refutation/implication trade-off.
          if (PRESENTATION_CLASSIFICATION_HINT.test(text)) {
            if (textFlags.cases || PRESENTATION_CLASSIFICATION_HINT.test(text)) flags.cases = true;
            if (textFlags.refutation) flags.refutation = true;
            if (textFlags.implication) flags.implication = true;
          }
        } else {
          if (textFlags.cases) flags.cases = true;
          if (textFlags.refutation) flags.refutation = true;
          if (textFlags.implication) flags.implication = true;
        }
      }
      wallTextTraits.set(node, flags);
      return flags;
    }
    function presentationInputForTraits() {
      return {
        N, rows: rows.map(row => String(row)),
        evidence: clues.map(clue => ({ kind: 'clue', cell: clue.cell, value: clue.value,
          ...(clue.cross ? { cross: true, reach: clue.reach || crossReach } : {}) })),
        ...(multi ? { multi: true } : {}), ...(liar ? { liar: true } : {}),
        ...(wall ? { wall: true } : {}),
        ...(cancellation ? { cancellation: true, coloring } : {}),
        ...(cross ? { cross: true, reach: crossReach } : {}),
        ...(domino ? { domino: true } : {}), ...(quad ? { quad: true } : {}),
        ...(triple ? { triple: true } : {}), ...(conn ? { conn: true } : {}),
        ...(outside ? { outside: true } : {}), ...(total != null ? { total } : {}),
        target: { cell: target.cell, value: target.value },
      };
    }
    function traceStyleForNode(node) {
      if (traceStyleCache.has(node)) return traceStyleCache.get(node);
      const verified = nodeVerified.get(node);
      let style = null;
      if (verified) {
        try {
          style = inspectPresentationStyleForProof(verified.proof, verified.trace,
            presentationInputForTraits());
        } catch (_) { style = null; }
      }
      traceStyleCache.set(node, style);
      return style;
    }
    const pruned=new WeakMap();
    let unifiedResult;
    function discoverUnified(forwardOnly=false){
      if(unifiedResult===undefined){unifiedResult=specialClues?null:Cases.generateProof(ctx,facts,target,
        {ms:2000,work:500000,checks:12000,maxDepth:forwardOnly?0:1,...requested,avoidRefutation:forwardOnly},
        {replayNode:Certificate.replayNode,createReplayHandle:Certificate.createReplayHandle});
        if(unifiedResult?.node)unifiedResult={...unifiedResult,node:pruneCandidate(unifiedResult.node)};
      }
      return unifiedResult;
    }
    function unifiedFallback(error){
      const result=discoverUnified();
      if(!result?.node)return {ok:false,error,...(result?{stats:{unifiedSearch:result.stats}}:{})};
      const proof=certify(result.node,1);
      if(!proof.verified)return {ok:false,error:'统一证书校验失败：'+proof.verifyErrors.join('；'),proof};
      proof.stats.unifiedSearch={...result.stats,cardLowerBoundReached:nodeComplexity(ctx,facts,result.node,true,true).steps===1};
      return {ok:true,proof,...(alternatives?{method:proofMethod(result.node),alternatives:[]}:{})};
    }
    const localRules = Rules.createLocalRules(ctx);
    const { plainClues, liarOrder, liarPairs, inClue, findPathRule, findPathQuota } = localRules;
    const direct = steps => ({ assume: null, direct: true, steps });
    const oneStep = step => step && direct([step]);
    const caseServices={replayLegacyBranch:Certificate.replayLegacyBranch,inspectOverlapCases:Certificate.inspectOverlapCases,
      nodeCost:(ctx,st,node)=>nodeComplexity(ctx,st,node,true,true).steps};
    // A tactic reads the current board and tries to prove a requested cell.
    // Availability is independent of scheduling; a mixed board can use all
    // compatible tactics. A tactic returns a certificate, never a bare claim.
    const tactics = new Map([
      ['smallPack',triple&&!specialClues&&((st,goal)=>Count.proveLayoutCases(ctx,st,goal,true))],
      ['uniqueIntersection',!specialClues&&((st,goal)=>Operators.proveUniqueIntersection(ctx,st,goal))],
      ['outside', outside && ((st,goal)=>Operators.proveOutside(ctx,st,goal))],
      ['partition', total != null && ((st, goal) => oneStep(findTotalPartitionStep(st, goal)))],
      ['path', !specialClues && conn && ((st, goal, work = { left: PATH_SPLIT_BUDGET }) => {
        const rule = goal.value === SAFE && findPathRule(st, goal.cell, knownMinesArr(st), work);
        return rule && oneStep({ kind: 'derive', rule, conclusions: [{ cell: goal.cell, val: SAFE }] });
      })],
      ['liarQuota', liar && ((st, goal, caseFree) => oneStep(findLiarPairQuotaStep(st, goal, caseFree)))],
      ['parity', (multi || liar) && ((st, goal) => Weighted.proveParity(ctx, st, goal))],
      ['liarChain', liar && ((st, goal, options) => oneStep(Liar.proveChain(ctx, st, liarOrder, goal, options)))],
      ['weighted', multi && !liar && ((st, goal, limit) => Weighted.prove(ctx, st, goal, limit))],
      ['weightedQuota', multi && !liar && ((st, goal) => Linear.proveWeightedQuota(ctx, st, goal))],
      ['clueCombination', !liar && !wall && ((st, goal, limit) => multi
        ? Linear.proveClueCombination(ctx, st, goal, limit) : Operators.proveClueCombination(ctx, st, goal))],
      ['count', !multi && !liar && ((st, goal) => {
        const counted=Count.prove(ctx,st,goal);
        const totalCapacity=counted?.direct&&counted.steps?.length===1&&
          counted.steps[0].rule?.type==='total-triple-capacity';
        if(counted&&(!totalCapacity||readableTotalTripleCapacity(ctx,st,counted.steps[0].rule)))return counted;
        return Operators.proveTotalTripleCapacity(ctx,st,goal);
      })],
      ['countExchange', triple && !specialClues && ((st, goal) => Count.proveCountComparisonCover(ctx, st, goal) || Count.proveCountExchange(ctx, st, goal))],
      ['sharedCapacity', triple && !specialClues && ((st, goal) => Count.proveSharedCapacity(ctx, st, goal))],
      ['overlapCases', triple && !specialClues && ((st, goal) => Cases.proveOverlapCases(ctx, st, goal, false, [], caseServices))],
      ['groupCases', triple && !specialClues && ((st, goal) => Cases.proveOverlapCases(ctx, st, goal, true, [], caseServices))],
      ['cellCases', triple && !specialClues && ((st, goal) => Cases.proveOverlapCases(ctx, st, goal, 'single',requested?.avoidRefutation?[goal.cell]:[], caseServices))],
      ['layoutCases', !specialClues && ((st, goal) => Count.proveLayoutCases(ctx, st, goal) ||
        Cases.proveRegisteredLayouts(ctx,st,goal,{replayNode:Certificate.replayNode,createReplayHandle:Certificate.createReplayHandle}))],
      ['localLayout', !specialClues && triple && ((st, goal) => Operators.proveLocalLayout(ctx, st, goal))],
      ['implicationCover', !specialClues && ((st, goal) => Operators.proveImplicationCover(ctx, st, goal))],
      ['differenceCapacity', !specialClues && ((st, goal) => Count.proveDifferenceCapacity(ctx, st, goal))],
      ['connGateQuota', conn && !specialClues && ((st, goal) => {
        const step = Rules.findConnGateQuotaStep(ctx, st, goal);
        return step ? oneStep(step) : null;
      })],
      ['exclusiveCounts', !specialClues && ((st, goal) => Count.proveExclusiveCounts(ctx, st, goal))],
      ['capacityCases', triple && !specialClues && ((st, goal) => Count.proveLogicalCapacity(ctx, st, goal, true))],
      ['pivotCases', triple && !specialClues && ((st, goal) => Count.provePivotCases(ctx, st, goal))],
      ['tripleGeometry', triple && ((st, goal) => Count.proveTripleGeometry(ctx, st, goal))],
      ['mineFacts', (st, goal, singleStep) => MineRules.prove(ctx, st, goal, singleStep)],
      ['linear', !liar && !wall && quad && ((st, goal) => Linear.prove(ctx, st, goal))],
    ].filter(([, find]) => find));
    const tryTactic = (name, arg, st = facts, goal = target) => tactics.get(name)?.(st, goal, arg) || null;
    if (oneStepOnly) {
      if (findTotalPartitionStep(facts) || localRules.wallClues(facts, false, target)) return { ok: true, oneStep: true };
      const st = facts.slice();
      applyOneRule(st, null, false);
      if (st[target.cell] === target.value) return { ok: true, oneStep: true };
      const opposite = facts.slice();
      opposite[target.cell] = 1 - target.value;
      // The assumption isn't a deduction. Only count a conflict that needs no intermediate steps.
      if (applyOneRule(opposite, null, false, true) !== 'none') return { ok: true, oneStep: true };
      const shortTactics = [
        ...(triple ? [['tripleGeometry']] : []),
        ['uniqueIntersection'], ['connGateQuota'], ['path'], ['outside'], ['weighted', 1], ['clueCombination'], ['mineFacts', true],
        ...(liar ? [['parity']] : []),
        ...(total != null && target.value === SAFE ? [['count']] : []),
      ];
      return { ok: true, oneStep: shortTactics.some(([name, arg]) => {
        const candidate = tryTactic(name, arg);
        return candidate?.steps.length === 1 && candidate.steps[0].rule?.type !== 'triple-local-relay';
      }) };
    }

    function findTotalPartitionStep(st, goal = target) {
      if (total == null || st[goal.cell] !== UNK) return null;
      for (const clue of clues) {
        const info = totalPartitionInfo(ctx, st, clue);
        if (info?.conclusions.some(c => c.cell === goal.cell && c.val === goal.value)) {
          return { kind: 'derive', rule: { type: 'total-partition', clue }, conclusions: info.conclusions };
        }
      }
      return null;
    }

    function findLiarPairQuotaStep(st, goal, caseFree) {
      if (!liar || st[goal.cell] !== UNK) return null;
      for (const cap of liarOrder) {
        if (!adj[cap.cell].includes(goal.cell)) continue;
        const nearby = c => c.cell !== cap.cell && adj[c.cell].some(i => adj[cap.cell].includes(i) && st[i] === UNK);
        for (const [c1, c2] of liarPairs) {
          if (c1.cell === cap.cell || c2.cell === cap.cell || (!nearby(c1) && !nearby(c2))) continue;
          const rule = { type: 'liar-pair-quota', c1, c2, cap };
          const info = Liar.inspectQuota(ctx, st, rule);
          if (info?.conclusions.some(c => c.cell === goal.cell && c.val === goal.value) &&
              (!caseFree || info.pair.common.length === 1)) {
            return { kind: 'derive', rule: { ...rule, cases: info.pair.common }, conclusions: info.conclusions };
          }
        }
      }
      return null;
    }

    let satCalls = 0, structureSatCalls = 0;
    const satModel = createSatModel(ctx, () => { satCalls++; });

    // [X] cross-line clues use the plus-line region semantics. SAT here is the
    // exact cross CNF and only a force/consistency precheck; the direct proof is
    // built by Cross.solveGoal and replayed by the public verifier. Returning
    // before the legacy search also guarantees the eight-neighbour clue-unit
    // tactics never emit a pseudo-proof on an [X] board.
    if (cross) {
      if (!satModel(facts, null)) return { ok: false, error: inconsistentBoard };
      const opp = facts.slice();
      opp[target.cell] = 1 - target.value;
      if (satModel(opp, null)) return { ok: false, error: '证据无法推出该结论：存在反例盘面（[X] 十字线语义）' };
      if (!satModel(facts, { cell: target.cell, val: target.value }))
        return { ok: false, error: inconsistentBoard };
      const unified=oneStepOnly?null:unifiedClueCounts(ctx,facts,target,requested);
      if(unified?.node){
        const node=pruneCandidate(Certificate.pruneDirect(ctx,unified.node)),proof=certify(node,1);
        if(proof.verified){
          proof.stats={...proof.stats,crossSteps:node.steps.length,unifiedSearch:unified.stats};
          return {ok:true,proof,method:'统一算子推导',alternatives:[]};
        }
      }
      const solved = Cross.solveGoal(ctx, facts, target, { deadline: Date.now() + 2500 });
      if (!solved) {
        return { ok: false, error: '[X] 十字线算子在本次预算内未覆盖该目标',
          stats: { satCalls, ms: Date.now() - tStart } };
      }
      const node = { assume: null, direct: true, steps: solved.steps };
      const proof = certify(node, 1);
      if (!proof.verified) {
        return { ok: false, error: '内部形式化校验失败：' + proof.verifyErrors.slice(0, 3).join('；'), proof };
      }
      proof.stats = { ...proof.stats, crossSteps: solved.steps.length };
      return { ok: true, proof, method: '十字线组计数推导', alternatives: [] };
    }

    // [N] phase 1: SAT oracle already uses signed-difference CNF. Legacy count
    // tactics interpret clue.value as an exact mine count, so they must not emit
    // certificates for cancellation boards. Run the force/consistency precheck,
    // then the dedicated color-group operators; SAT never enters the certificate.
    if (cancellation) {
      const opp = facts.slice();
      opp[target.cell] = 1 - target.value;
      if (satModel(opp, null)) return { ok: false, error: '证据无法推出该结论：存在反例盘面（[N] 相消语义）' };
      if (!satModel(facts, { cell: target.cell, val: target.value }))
        return { ok: false, error: inconsistentBoard };
      const unified = oneStepOnly ? null : unifiedClueCounts(ctx, facts, target, requested);
      if (unified?.node) {
        const node = pruneCandidate(unified.node);
        const proof = certify(node, 1);
        if (proof.verified) {
          proof.stats = { ...proof.stats, cancellationSteps: node.steps.length,
            unifiedSearch: { ...unified.stats, cardLowerBoundReached:
              nodeComplexity(ctx, facts, node, true, true).steps === 1 } };
          return { ok: true, proof, method: '统一算子推导', alternatives: [] };
        }
      }
      const solved = Cancellation.solveGoal(ctx, facts, target, { deadline: Date.now() + Cancellation.SOLVE_DEADLINE_MS });
      if (!solved) {
        return { ok: false, error: '[N] 相消变体的直接算子在本次预算内未覆盖该目标',
          stats: { satCalls, ms: Date.now() - tStart } };
      }
      const node = { assume: null, direct: true, steps: solved.steps };
      const proof = certify(node, 1);
      if (!proof.verified) {
        return { ok: false, error: '内部形式化校验失败：' + proof.verifyErrors.slice(0, 3).join('；'), proof };
      }
      proof.stats = { ...proof.stats, cancellationSteps: solved.steps.length };
      return { ok: true, proof, method: '相消颜色组推导', alternatives: [] };
    }

    function applyOneRule(st, steps, record, conflictsOnly = false, checkPathConflicts = conflictsOnly) {
      const result = localRules.next(st, conflictsOnly, checkPathConflicts);
      if (!result) return 'none';
      if (result.kind !== 'derive') return result;
      applyAssignments(st, result);
      if (record) steps.push(result);
      return null;
    }

    function applyRulesToFixpoint(st, steps, record, goal, limit = 10000) {
      for (let guard = 0; guard < Math.min(10000, limit); guard++) {
        if (goal && st[goal.cell] === goal.value) return null;
        // Scoring probes omit the extra path search; actual refutations check it.
        const r = applyOneRule(st, steps, record, false, record);
        if (r === 'none') return null;
        if (r && r.type) return r;
      }
      return null;
    }

    function tryDirectProof(overlap = false, maxSteps = Infinity) {
      const st = facts.slice();
      const steps = [];
      const caseFree = Number.isFinite(maxSteps);
      const pathWork = { left: PATH_SPLIT_BUDGET, caseFree };
      const pathCells = target.value === SAFE ? [target.cell, ...candCells.filter(x => x !== target.cell)] : candCells;
      for (let guard = 0; guard < 200; guard++) {
        if (st[target.cell] === target.value) return { assume: null, direct: true, steps };
        if (steps.length >= maxSteps) return null;
        const partition = findTotalPartitionStep(st);
        if (partition) return { assume: null, direct: true, steps: [...steps, partition] };
        const wallStep = localRules.wallClues(st, false, target);
        if (wallStep) return direct(steps.concat(wallStep));
        const r = applyOneRule(st, steps, true);
        if (r && r.type) return null;
        if (st[target.cell] === target.value) return { assume: null, direct: true, steps };
        // A path using just the board facts is shorter than starting with an unrelated deduction.
        if (!caseFree && !specialClues && guard === 0 && r !== 'none' && conn && target.value === SAFE) {
          const rule = findPathQuota(facts, target.cell, knownMinesArr(facts), pathWork);
          if (rule) return { assume: null, direct: true, steps: [{ kind: 'derive', conclusions: [{ cell: target.cell, val: SAFE }], rule }] };
        }
        if (r === 'none') {
          const gateQuota = tryTactic('connGateQuota', undefined, st);
          if (gateQuota) return direct(steps.concat(gateQuota.steps));
          const quota = tryTactic('liarQuota', caseFree, st);
          if (quota) return direct(steps.concat(quota.steps));
          if (overlap) {
            const chain = tryTactic('liarChain', { caseFree, maxSteps: maxSteps - steps.length }, st);
            if (chain) return direct(steps.concat(chain.steps));
          }
          if (specialClues || !conn || !clues.length || pathWork.left <= 0 || st[target.cell] !== UNK) return null;
          let advanced = false;
          for (const x of pathCells) {
            if (st[x] !== UNK) continue;
            const path = tryTactic('path', pathWork, st, { cell: x, value: SAFE });
            if (!path) continue;
            applyAssignments(st, path.steps[0]);
            steps.push(...path.steps);
            advanced = true;
            break;
          }
          if (!advanced) return null;
        }
      }
      return null;
    }

    function tacticArg(name, pathWork, maxSteps = Infinity) {
      if (name === 'path') return pathWork;
      if (name === 'clueCombination') return 2;
      if (name === 'liarQuota') return pathWork.caseFree;
      if (name === 'liarChain') return { caseFree: pathWork.caseFree, maxSteps };
      return undefined;
    }

    function fitsWithoutCases(candidate, maxSteps, st = facts) {
      if (!candidate) return false;
      const cost = nodeComplexity(ctx, st, candidate);
      return !cost.branches && cost.steps <= maxSteps;
    }

    function tryCombinedProof(model, maxSteps = Infinity) {
      const branch = createBranch(facts), { st } = branch, steps = [];
      const end = Date.now() + 300, maxPasses = 8, maxProbes = 24;
      const caseFree = Number.isFinite(maxSteps);
      const pathWork = { left: PATH_SPLIT_BUDGET, caseFree };
      const distance = cell => Math.max(Math.abs(Math.floor(cell / N) - Math.floor(target.cell / N)),
        Math.abs(cell % N - target.cell % N));
      const bridgeCells = candCells.filter(cell => cell !== target.cell && facts[cell] === UNK)
        .sort((a, b) => inClue[b] - inClue[a] || distance(a) - distance(b));
      const forced = new Map();
      let probes = 0;
      function appendProof(goal) {
        const remaining = caseFree ? maxSteps - nodeComplexity(ctx, facts, direct(steps)).steps : Infinity;
        if (remaining <= 0) return false;
        for (const name of tactics.keys()) {
          if (Date.now() >= end) return false;
          const arg = tacticArg(name, pathWork, remaining);
          const plan = tryTactic(name, arg, st, goal);
          if (!plan?.direct || !plan.steps.length) continue;
          if (caseFree && !fitsWithoutCases(plan, remaining, st)) continue;
          // A fresh segment can only use its own symbolic facts. After checking,
          // rebase those IDs and publish its assignments to the common board.
          const check = createBranch(st);
          if (verifySteps(ctx, plan.steps, check, '候选推导') || check.st[goal.cell] !== goal.value) continue;
          for (const step of branch.rebase(plan.steps)) {
            steps.push(step);
            branch.apply(step);
          }
          return true;
        }
        return false;
      }
      for (let pass = 0; pass < maxPasses; pass++) {
        if (Date.now() >= end) return null;
        const conflict = applyRulesToFixpoint(st, steps, true, target, maxSteps - steps.length);
        if (conflict) return null;
        if (st[target.cell] === target.value || appendProof(target)) return direct(steps);
        let advanced = false;
        for (const cell of bridgeCells) {
          if (st[cell] !== UNK) continue;
          if (Date.now() >= end) return null;
          // Keep SAT out of the certificate. The model supplies the value to
          // try; an opposite model tells us to skip an unforced bridge cell.
          if (!forced.has(cell)) {
            if (probes >= maxProbes) continue;
            probes++;
            forced.set(cell, !satModel(st, { cell, val: 1 - model[cell] }));
          }
          if (forced.get(cell) && appendProof({ cell, value: model[cell] })) {
            advanced = true;
            break;
          }
        }
        if (!advanced) return null;
      }
      return st[target.cell] === target.value ? direct(steps) : null;
    }

    // ---- minimal refutation search (DPLL-style case split, cost = proof cards) ----
    // Every state below is already UNSAT (the root assumption makes it so), so branching on
    // a cell is just a case split: prove the opposite branch as a lemma, then continue in
    // the main branch; minimise the total number of cards. Build a greedy proof first,
    // then try to shorten it within the remaining search budget.
    const stats = { nodes: 0 };
    const TIME_BUDGET_MS = 350;
    let deadline = tStart + TIME_BUDGET_MS;
    let work = 0, timedOut = false;
    const WORK_LIMIT = 600000;
    const memo = new Map();

    const candCells = [];
    // With just clues and [Q], all other unknowns can be mines without weakening
    // any constraint. Only split outside clue neighborhoods when another rule
    // can force those cells to be safe.
    for (let i = 0; i < n; i++) if (inClue[i] || triple || ((quad || specialClues) && (conn || total != null))) candCells.push(i);
    if (!candCells.length) for (let i = 0; i < n; i++) candCells.push(i);

    function stateKey(st) {
      let s = '';
      for (let i = 0; i < n; i++) s += st[i] === UNK ? '.' : (st[i] === MINE ? '1' : '0');
      return s;
    }

    // Explore alternate rule orders under just the opposite target. Greedy
    // propagation may fill unrelated cells or prove each forced square
    // separately before seeing that they already overfill a clue.
    function tryShortQuadRefutation(assume, st, maxSteps) {
      const queue = [{ st, steps: [] }];
      const seen = new Set([stateKey(st)]);
      const stateLimit = 96;
      for (let i = 0; i < queue.length; i++) {
        const cur = queue[i];
        const conflict = applyOneRule(cur.st, null, false, true, false);
        if (conflict !== 'none') return { assume, steps: cur.steps, conflict };
        if (cur.steps.length + 1 >= maxSteps || queue.length >= stateLimit) continue;
        for (const step of localRules.alternates(cur.st)) {
          const next = cur.st.slice();
          applyAssignments(next, step);
          const key = stateKey(next);
          if (seen.has(key)) continue;
          seen.add(key);
          queue.push({ st: next, steps: cur.steps.concat(step) });
          if (queue.length >= stateLimit) break;
        }
      }
      return null;
    }

    // Look-ahead score for a candidate split (cell = val): assumes the opposite branch is
    // refuted as a lemma, so estimate subproof cost by how far the rules get on it.
    function splitEstimate(st, cell, val) {
      const a = st.slice(); a[cell] = 1 - val;
      const sa = [];
      const cfa = applyRulesToFixpoint(a, sa, false);
      const estSub = 1 + sa.length + (cfa ? 1 : 8);
      const b = st.slice(); b[cell] = val;
      const sb = [];
      const cfb = applyRulesToFixpoint(b, sb, false);
      const estMain = sb.length + (cfb ? 1 : 5);
      let sc = 0;
      for (const c of plainClues) {
        for (const j of adj[c.cell]) if (j === cell) {
          let m = 0, u = 0;
          for (const q of adj[c.cell]) { const v = q === cell ? val : st[q]; if (v === MINE) m++; else if (v === UNK) u++; }
          if (m > c.value || m + u < c.value) sc += 20;
          else if (u === 0 || m === c.value || m + u === c.value) sc += 3;
          break;
        }
      }
      return 1 + estSub + estMain - sc;
    }

    function orderedCands(st) {
      const out = [];
      for (const cell of candCells) {
        if (st[cell] !== UNK) continue;
        out.push({ cell, val: SAFE, score: splitEstimate(st, cell, SAFE) });
        out.push({ cell, val: MINE, score: splitEstimate(st, cell, MINE) });
      }
      out.sort((a, b) => a.score - b.score || a.cell - b.cell);
      return out;
    }

    function overBudget() {
      if (timedOut) return true;
      if ((work++ & 63) === 0 && (Date.now() > deadline || work > WORK_LIMIT)) { timedOut = true; }
      return timedOut;
    }

    let rngState = 20261218;
    function rnd01() {
      rngState = (Math.imul(rngState, 1103515245) + 12345) & 0x7fffffff;
      return rngState / 0x7fffffff;
    }

    // Greedy refutation: pick a high-scoring split, then recurse until proved or out of time.
    // With `noisy` the candidate choice is randomised (multi-start search keeps the best).
    function greedyRefute(st0, cell, val, noisy, end) {
      if (Date.now() >= end) return null;
      const st = st0.slice();
      if (st[cell] !== UNK) {
        if (st[cell] !== val) return { cost: 2, steps: [], conflict: { type: 'assume-conflict', cell, val, actual: st[cell] } };
        return { cost: 1, steps: [], conflict: null };
      }
      st[cell] = val;
      const steps = [];
      const cf = applyRulesToFixpoint(st, steps, true);
      if (cf) return { cost: 1 + steps.length + 1, steps, conflict: cf };
      const cont = greedyStall(st, noisy, end);
      return cont && { cost: 1 + steps.length + cont.cost, steps: steps.concat(cont.steps), conflict: cont.conflict };
    }

    function greedyStall(st, noisy, end) {
      if (Date.now() >= end) return null;
      const cands = orderedCands(st);
      if (noisy) {
        // pick randomly among the top few candidates (weighted toward better scores)
        cands.sort((a, b) => (a.score + (rnd01() - 0.5) * 4) - (b.score + (rnd01() - 0.5) * 4));
      }
      let chosen = null, chosenSub = null;
      for (const { cell, val } of cands) {
        if (Date.now() >= end) return null;
        const sub = greedyRefute(st, cell, 1 - val, noisy, end);
        if (sub && sub.conflict) { chosen = { cell, val }; chosenSub = sub; break; }
      }
      if (!chosen) return null;
      const { cell, val } = chosen, sub = chosenSub;
      const tmp = st.slice(); tmp[cell] = val;
      const stepsC = [];
      const cfC = applyRulesToFixpoint(tmp, stepsC, true);
      const lemmaStep = { kind: 'lemma', cell, val, source: 'split', subproof: { assume: { cell, val: 1 - val }, steps: sub.steps, conflict: sub.conflict } };
      if (cfC) {
        return { cost: 1 + sub.cost + stepsC.length + 1, steps: [lemmaStep].concat(stepsC), conflict: cfC };
      }
      const cont = greedyStall(tmp, noisy, end);
      return cont && { cost: 1 + sub.cost + stepsC.length + cont.cost, steps: [lemmaStep].concat(stepsC, cont.steps), conflict: cont.conflict };
    }

    // Return an exact/optimised segment {cost, steps, conflict} within cap, or null.
    function refuteAssume(st0, cell, val, cap) {
      if (cap < 2 || overBudget()) return null;
      const st = st0.slice();
      if (st[cell] !== UNK) {
        if (st[cell] !== val) {
          return { cost: 2, steps: [], conflict: { type: 'assume-conflict', cell, val, actual: st[cell] } };
        }
        return { cost: 1, steps: [], conflict: null };
      }
      st[cell] = val;
      const steps = [];
      const cf = applyRulesToFixpoint(st, steps, true);
      if (cf) {
        const cost = 1 + steps.length + 1;
        return cost <= cap ? { cost, steps, conflict: cf } : null;
      }
      const rem = cap - 1 - steps.length;
      const cont = solveStall(st, rem);
      if (!cont) return null;
      return { cost: 1 + steps.length + cont.cost, steps: steps.concat(cont.steps), conflict: cont.conflict };
    }

    function solveStall(st, cap) {
      if (cap < 4 || overBudget()) return null;
      const key = stateKey(st);
      const m = memo.get(key);
      if (m) {
        if (m.res && m.res.cost <= cap) return m.res;
        if (m.failCap >= cap) return null;
      }
      const cands = orderedCands(st);
      let best = null;
      for (const { cell, val } of cands) {
        if (overBudget()) break;
        const budget = best ? best.cost - 1 : cap;
        if (budget < 4) break;
        const sub = refuteAssume(st, cell, 1 - val, budget - 2);
        if (!sub || sub.conflict == null) continue;
        const rem = budget - 1 - sub.cost;
        if (rem < 1) continue;
        const tmp = st.slice(); tmp[cell] = val;
        const stepsC = [];
        const cfC = applyRulesToFixpoint(tmp, stepsC, true);
        let segSteps, segConflict, contCost;
        if (cfC) {
          segSteps = stepsC; segConflict = cfC; contCost = stepsC.length + 1;
        } else {
          if (stepsC.length >= rem) continue;
          const cont = solveStall(tmp, rem - stepsC.length);
          if (!cont) continue;
          segSteps = stepsC.concat(cont.steps); segConflict = cont.conflict;
          contCost = stepsC.length + cont.cost;
        }
        const total = 1 + sub.cost + contCost;
        if (total <= budget) {
          const lemmaStep = {
            kind: 'lemma', cell, val, source: 'split',
            subproof: { assume: { cell, val: 1 - val }, steps: sub.steps, conflict: sub.conflict },
          };
          best = { cost: total, steps: [lemmaStep].concat(segSteps), conflict: segConflict };
        }
      }
      if (best) { memo.set(key, { res: best }); return best; }
      if (timedOut) return null;
      memo.set(key, { failCap: Math.max((m && m.failCap) || 0, cap) });
      return null;
    }

    function tryCountingRefutation(state0, assumeLiteral) {
      if (!triple || specialClues || state0[assumeLiteral.cell] !== UNK) return null;
      const initial = state0.slice(); initial[assumeLiteral.cell] = assumeLiteral.val;
      const immediate = Count.findCountConflict(ctx, initial);
      if (immediate) return { assume: assumeLiteral, steps: [], conflict: immediate };
      let best = null;
      const cells = [...new Set(clues.flatMap(c => adj[c.cell]))].filter(c => initial[c] === UNK);
      const saturation=[];
      for(const clue of clues) {
        const source=Count.physicalClue(ctx,initial,clue.cell);if(!source)continue;
        for(const block of E.tripleBlocks(N)) {
          const ref={kind:'triple',cells:block},cap=Count.read(ref,ctx,initial,new Map());
          if(!cap||!cap.cells.every(c=>source.cells.includes(c)))continue;
          const remaining=source.cells.filter(c=>!cap.cells.includes(c));
          if(!remaining.length||source.need-cap.value!==remaining.length)continue;
          const step={kind:'bound',id:1,bound:{cells:remaining,side:'min',value:remaining.length},rule:{type:'remainder',from:[{kind:'clue',cell:clue.cell,side:'min'},ref]},conclusions:remaining.map(cell=>({cell,val:MINE}))};
          if(Count.verify(step,ctx,initial,new Map()))saturation.push({steps:[step]});
        }
      }
      const triples=E.tripleBlocks(N),contact=cell=>triples.some(b=>b.includes(assumeLiteral.cell)&&b.includes(cell));
      const simpleCells=cells.slice().sort((a,b)=>Number(contact(b))-Number(contact(a))).slice(0,24);
      for (const find of [...simpleCells.map(cell=>()=>Count.proveSimpleRemainder(ctx,initial,{cell,value:MINE})),...cells.slice(0,24).map(cell=>()=>Count.prove(ctx,initial,{cell,value:MINE})),...saturation.map(p=>()=>p)]) {
        const plan = find();
        if (!plan) continue;
        const branch = createBranch(initial);
        if (verifySteps(ctx, plan.steps, branch, '计数反证')) continue;
        const steps = plan.steps.map(s => ({ ...s })), last = steps.at(-1);
        if (last.kind === 'bound' && last.rule.type === 'remainder' && last.rule.from[0].kind === 'clue' &&
            steps.slice(0, -1).every(s => !s.conclusions?.length && (['source', 'sum'].includes(s.rule.type) ||
              s.rule.type === 'remainder' && s.rule.from.length === 1 && s.rule.from[0].kind === 'clue'))) {
          steps.forEach(s => { s.presentation = { ...s.presentation, type: 'count-remainder', hidden: s !== last }; });
        }
        // A counted clue may force mines whose geometric effects reach a
        // different clue. Keep every evidence neighborhood available.
        const region = new Set(clues.flatMap(c=>adj[c.cell])), links = new Map();
        for (const block of E.tripleBlocks(N)) {
          const unknown = block.filter(c => branch.st[c] === UNK);
          if (unknown.length === 1 && region.has(unknown[0]) && block.filter(c => branch.st[c] === MINE).length === 2)
            links.set(unknown[0], { cell: unknown[0], cells: block });
        }
        if (links.size) {
          const rule = { type: 'triple-batch', links: [...links.values()].sort((a, b) => a.cell - b.cell) };
          const batch = { kind: 'derive', rule, conclusions: Count.inspectTripleBatch(rule, ctx, branch.st).conclusions };
          steps.push(batch); branch.apply(batch);
        }
        const capacityConflict=Count.findCountConflict(ctx,branch.st);
        const continuation=!capacityConflict&&tryShortQuadRefutation(assumeLiteral,branch.st,4);
        if(continuation)steps.push(...continuation.steps);
        const conflict = capacityConflict || continuation?.conflict;
        if (!conflict) continue;
        const node = { assume: assumeLiteral, steps, conflict };
        const cost=nodeComplexity(ctx,state0,node,true,true).steps,previous=best&&nodeComplexity(ctx,state0,best,true,true).steps;
        if (!best || cost<previous || conflict.type==='triple-conflict'&&best.conflict.type==='count-capacity-conflict'&&cost<=previous) best = node;
        if (nodeComplexity(ctx, state0, best).steps <= 3) break;
      }
      return best;
    }

    function proveNode(state0, assumeLiteral) {
      const counted = tryCountingRefutation(state0, assumeLiteral);
      if (counted) return counted;
      stats.nodes++;
      // [Q] can bring many cells into the case search. Stop expanding the
      // initial tree if the local deductions haven't kept it small.
      let best = greedyRefute(state0, assumeLiteral.cell, assumeLiteral.val, false, quad ? Date.now() + 1200 : Infinity);
      if (!best || !best.conflict) return null;
      let node = { assume: { cell: assumeLiteral.cell, val: assumeLiteral.val }, steps: best.steps, conflict: best.conflict };
      if (!best.steps.some(step => step.kind === 'lemma')) return node;
      // 2) multi-start randomised greedy within a time slice: shrink the proof
      const multiEnd = Date.now() + Math.floor(TIME_BUDGET_MS * 0.55);
      for (let trial = 0; trial < 400 && Date.now() < multiEnd; trial++) {
        rngState = (rngState * 1103515245 + 12345 + trial * 7919) & 0x7fffffff;
        try {
          const cand = greedyRefute(state0, assumeLiteral.cell, assumeLiteral.val, true, quad ? multiEnd : Infinity);
          if (cand && cand.conflict && cand.cost < best.cost) best = cand;
        } catch (e) { /* ignore bad trial */ }
      }
      node = { assume: { cell: assumeLiteral.cell, val: assumeLiteral.val }, steps: best.steps, conflict: best.conflict };
      // 3) exact search under the best bound with remaining time
      timedOut = false; work = 0;
      const improved = refuteAssume(state0, assumeLiteral.cell, assumeLiteral.val, best.cost - 1);
      if (improved && improved.conflict && improved.cost < best.cost) {
        node = { assume: { cell: assumeLiteral.cell, val: assumeLiteral.val }, steps: improved.steps, conflict: improved.conflict };
      }
      return node;
    }

    // The opposite value must be impossible, and the claimed value must have
    // a model. Otherwise inconsistent input could "prove" either value.
    const rootAssume = { cell: target.cell, val: 1 - target.value };
    const pre = facts.slice(); pre[target.cell] = rootAssume.val;
    if (satModel(pre, null)) return { ok: false, error: '证据无法推出该结论：存在反例盘面' };
    const model = satModel(facts, { cell: target.cell, val: target.value });
    if (!model) return { ok: false, error: inconsistentBoard };

    // [W] forced enumeration is a selection mode, not a preference score.
    // Generate wall-unit candidates through the existing W ring/pair
    // generator and accept only a complete WallEnumeration View. If none
    // exists, fail explicitly instead of falling back to another proof style.
    if (wall && requested?.forceEnumeration === true) {
      const before = Array.from(facts);
      // Prefer the existing production wall-chain generator. The raw
      // certificate keeps its original clues, ops, evidence and target; only
      // a complete fresh ProjectedView replay may select its explicit
      // small-enumeration presentation.
      try {
        const chain = Core.WallChain.prove(ctx, facts, target);
        if (chain) {
          const node = { assume: null, direct: true, steps: [chain] };
          const proof = certify(node, 1);
          if (proof.verified) {
            proof.selection = {
              ...(requested ? { preferences: requested, unmet: [] } : {}),
              presentation: {
                type: 'projected-wall-enumeration',
                mode: 'projected-enumeration',
                classification: 'small-enumeration-candidate',
              },
            };
            const shown = completeWallProjectedEnumeration(proof, input);
            if (shown) {
              const flags = presentationForProof(proof, input, shown);
              if (requested) proof.selection.unmet = unmetFromPresentation(flags, requested);
              return { ok: true, proof, method: '雷段投影枚举', alternatives: [],
                traits: publicPresentationTraits(flags, proof, [], '雷段投影枚举') };
            }
          }
        }
      } catch (_) {
        // Unsupported projected cases fall through to the existing complete
        // wall-unit enumeration below, or fail explicitly.
      }
      const wallOrder = clues.slice().sort((a, b) =>
        Number(adj[b.cell].includes(target.cell)) - Number(adj[a.cell].includes(target.cell)));
      const wallPairs = wallOrder.flatMap((a, i) => wallOrder.slice(i + 1)
        .filter(b => adj[a.cell].some(cell => adj[b.cell].includes(cell) && facts[cell] === UNK))
        .map(b => [a.cell, b.cell]));
      const candidateCells = [...wallOrder.map(clue => [clue.cell]), ...wallPairs];
      const seenCells = new Set();
      let forced = null;
      for (const cells of candidateCells) {
        const key = cells.join(',');
        if (seenCells.has(key)) continue;
        seenCells.add(key);
        const locals = cells.map(cell => {
          const clue = clues.find(item => item.cell === cell);
          return clue ? Core.wallLocal(N, facts, clue) : null;
        });
        if (locals.some(local => !local)) continue;
        let layouts;
        if (locals.length === 1) layouts = locals;
        else {
          const pair = Core.wallPair(facts, locals[0], locals[1]);
          if (!pair) continue;
          layouts = pair.layouts;
        }
        if (layouts.some(layout => !layout.masks.length)) continue;
        const conclusions = Core.wallConclusions(facts, layouts);
        if (!conclusions.length ||
            !conclusions.some(item => item.cell === target.cell && item.val === target.value))
          continue;
        const step = { kind: 'derive', rule: { type: 'wall-unit', cells: cells.slice() }, conclusions };
        const node = { assume: null, direct: true, steps: [step] };
        const proof = certify(node, 1);
        if (!proof.verified) continue;
        const analysis = completeWallEnumerationView(proof, before, step);
        if (!analysis) continue;
        const flags = presentationForProof(proof, input, null);
        if (requested && proof.selection)
          proof.selection.unmet = unmetFromPresentation(flags, requested);
        forced = { proof, method: proofMethod(node), analysis, flags };
        break;
      }
      if (!forced) {
        if (!allowForcedFallback) return { ok: false,
          error: '当前提示尚不支持该证法：没有可完整展示的少量[W]枚举方案。请关闭“强制枚举证明（[W]）”后尝试其它证法。' };
        forcedUnavailable = ['forceEnumeration'];
      } else {
        return { ok: true, proof: forced.proof, method: forced.method, alternatives: [],
          traits: publicPresentationTraits(forced.flags, forced.proof, [], forced.method) };
      }
    }

    // Count the visible empty positions before legacy proof search. This
    // composes checked triple sources and the existing remainder relation.
    if(triple&&!oneStepOnly&&!alternatives&&requested?.forceRefutation!==true){
      const filled=TripleFillGroups.prove(ctx,facts,target);
      if(filled){
        const proof=certify(filled,1);
        if(proof.verified)return {ok:true,proof,method:'空格已全部落在这些组中',alternatives:[]};
      }
    }

    if(conn&&target.value===MINE&&!multi&&!liar&&!wall&&!cancellation&&!cross&&
        !oneStepOnly&&!alternatives&&requested?.forceRefutation!==true){
      const unified=unifiedClueCounts(ctx,facts,target,requested);
      const names=unified?.node?.steps.map(step=>step.op||step.rule?.type);
      if(names?.join('|')==='source|remainder|remainder|count.conn-separator|count-fill'){
        const proof=certify(Certificate.pruneDirect(ctx,unified.node),1);
        if(proof.verified)return {ok:true,proof,method:'两组中的雷经过同一格',alternatives:[]};
      }
    }

    // [L/M] numeric clues are not ordinary counts. The public unified queue may
    // publish authorized liar-count sources, group parity and count differences;
    // keep the legacy tactics as a fallback when it finds no checked proof.
    if ((liar||multi) && !oneStepOnly && !alternatives && requested?.forceRefutation !== true) {
      const directUnified = liar ? unifiedClueCounts(ctx,facts,target,requested,{directOnly:true}) : null;
      const unified = directUnified?.node ? directUnified : unifiedClueCounts(ctx,facts,target,requested);
      if(unified?.node){
        const node=pruneCandidate(Certificate.pruneDirect(ctx,unified.node)),proof=certify(node,1);
        if(proof.verified){
          proof.stats={...proof.stats,unifiedSearch:{...unified.stats,
            cardLowerBoundReached:nodeComplexity(ctx,facts,node,true,true).steps===1}};
          return {ok:true,proof,method:'统一算子推导',alternatives:[]};
        }
      }
    }

    const mixed = [conn, outside, quad, triple, multi, liar, wall, total != null].filter(Boolean).length >= 2;
    const roundsCount = rule => rule?.type === 'liar-count-chain' && rule.ops.some(op => op.kind === 'count-cell-bound');
    function preferCaseFree(candidate) {
      const { steps, branches } = nodeComplexity(ctx, facts, candidate, true, true);
      if (candidate.direct && !branches) return candidate;
      // A compact refutation card can hide a long sequence of deductions.
      // Prefer readable forward proofs; allow refutation only when no such
      // proof is found within a generous but bounded presentation budget.
      let limit = candidate.direct ? steps : Math.max(12, 2 * steps + 3), best = null;
      function consider(alternative) {
        if (!alternative) return;
        const cost = nodeComplexity(ctx, facts, alternative, true, true);
        if (alternative.direct && !cost.branches && cost.steps <= limit) {
          best = alternative;
          limit = cost.steps - 1;
        }
      }
      consider(directRoot);
      consider(tryDirectProof(true, limit));
      const pathWork = { left: PATH_SPLIT_BUDGET, caseFree: true };
      for (const name of tactics.keys()) {
        if (limit < 1) break;
        consider(tryTactic(name, tacticArg(name, pathWork, limit)));
      }
      if (best && !best.steps.some(step => roundsCount(step.rule))) return best;
      if (candidate.direct && steps <= 12) return candidate;

      // A single refutation does not require following multiple branches.
      // Keep an equally short direct bound, but check for a shorter refutation.
      const st = pre.slice(), refutation = [];
      while (refutation.length < limit) {
        const conflict = applyOneRule(st, null, false, true);
        if (conflict !== 'none') {
          const alternative = { assume: rootAssume, steps: refutation, conflict };
          if (fitsWithoutCases(alternative, limit)) return alternative;
          break;
        }
        if (applyOneRule(st, refutation, true) !== null) break;
      }
      if (best) return best;
      const combined = mixed && tryCombinedProof(model, limit);
      return fitsWithoutCases(combined, limit) ? combined : candidate;
    }

    // Lead with the locally readable explanations for the clue style at hand.
    // These preferences only affect presentation; they do not exclude tactics
    // from the cooperative pass or from independent verification.
    const local = () => tryDirectProof();
    const find = (name, arg) => () => tryTactic(name, arg);
    const preferences = liar ? [
      { find: local }, { find: find('parity'), keepAt: 2 }, { find: () => tryDirectProof(true), keepAt: 0 },
    ] : multi ? [
      { find: find('weighted') }, { find: find('weightedQuota'), keepAt: 2 },
      { find: find('clueCombination', 2), keepAt: 2 }, { find: find('parity'), keepAt: 2 },
      { find: local, keepAt: 1, shorter: true },
    ] : triple ? [
      { find: find('sharedCapacity') }, { find: find('countExchange'),keepAt:0 }, { find: find('tripleGeometry'), shorter: true }, { find: find('count'), keepAt: 0 }, { find: local, keepAt: 0 },
    ] : quad ? [
      { find: find('count') }, { find: local, keepAt: 0 },
    ] : [
      { find: local }, { find: find('differenceCapacity') }, { find: find('outside'), keepAt: 2, shorter: true }, { find: find('clueCombination') }, { find: find('count'), keepAt: total != null ? 1 : 0, shorter: true },
    ];
    const considered = [];
    if(triple&&!specialClues)preferences.unshift({find:find('smallPack')});
    if(!specialClues)preferences.unshift({find:find('uniqueIntersection')});
    if(outside&&!specialClues&&!requested?.forceRefutation)preferences.unshift({find:()=>Operators.oneMineProof(ctx,facts,target)});
    let directRoot;
    for (const { find, keepAt, shorter } of preferences) {
      const candidate = find();
      if (candidate) considered.push(candidate);
      if (candidate && (!directRoot || nodeComplexity(ctx,facts,candidate,true,true).steps < nodeComplexity(ctx,facts,directRoot,true,true).steps)) directRoot = candidate;
    }
    if(!specialClues&&!requested?.forceRefutation&&(alternatives||!directRoot||nodeComplexity(ctx,facts,directRoot,true,true).steps>2)) {
      const counted=tryTactic('exclusiveCounts');
      if(counted) {
        if(alternatives)considered.push(counted);
        if(!directRoot||nodeComplexity(ctx,facts,counted,true,true).steps<nodeComplexity(ctx,facts,directRoot,true,true).steps)directRoot=counted;
      }
    }
    if (wall && (!directRoot || nodeComplexity(ctx, facts, directRoot).steps > 2)) {
      const chain = oneStep(Core.WallChain.prove(ctx, facts, target));
      if (chain && (!directRoot || nodeComplexity(ctx, facts, chain).steps < nodeComplexity(ctx, facts, directRoot).steps)) directRoot = chain;
    }
    const compareShared=wall && (!directRoot || nodeComplexity(ctx,facts,directRoot,false,true).steps>=2);
    if (wall && (compareShared || alternatives)) {
      const fill=Core.wallOverlapFillStep(ctx,facts,target);
      const segment=Core.wallRunTransferStep(ctx,facts,target);
      const group=segment?.conclusions.length>1 && segment.conclusions.length>(fill?.conclusions.length||0) ? segment : fill;
      const quota=(alternatives || !(group?.conclusions.length>1)) && Core.wallRunQuotaStep(ctx,facts,target);
      const shared=oneStep(group?.conclusions.length>1 ? group : quota || group || segment);
      if(alternatives)for(const candidate of [fill,segment,quota])if(candidate)considered.push(oneStep(candidate));
      if (compareShared && shared) {
        if (alternatives && directRoot) considered.push(directRoot);
        directRoot=shared;
      }
      if(alternatives || !directRoot || nodeComplexity(ctx,facts,directRoot,false,true).steps>2){
        const separate=oneStep(GroupCover.find(ctx,facts,target));
        if(separate){
          if(alternatives)considered.push(separate);
          if(!directRoot || nodeComplexity(ctx,facts,directRoot,false,true).steps>2){
            if(alternatives&&directRoot)considered.push(directRoot);
            directRoot=separate;
          }
        }
      }
    }
    const directCost = node => node ? nodeComplexity(ctx,facts,node,true,true).steps : Infinity;
    const preferShorter = candidate => { if (candidate && directCost(candidate) < directCost(directRoot)) directRoot = candidate; };
    const oneMineFact = directCost(directRoot) > 1 && tryTactic('mineFacts', true);
    if (oneMineFact) preferShorter(oneMineFact);
    else if (directCost(directRoot) > 1) {
      const mineFacts = tryTactic('mineFacts');
      preferShorter(mineFacts);
      if (directCost(directRoot) > 2) preferShorter(tryTactic('linear'));
    }
    const directDisplaySteps = directRoot ? nodeComplexity(ctx, facts, directRoot, true, true).steps : Infinity;
    const maxShortSteps = !directRoot ? 3 : directDisplaySteps > 12 ? 3 : 0;
    const shortRoot = quad && !specialClues && maxShortSteps > 0 && tryShortQuadRefutation(rootAssume, pre, maxShortSteps);
    let root = shortRoot || directRoot;
    // A W clue already fixes the total and the circular run lengths. A small
    // exhaustive split of its surviving local placements is a proof method in
    // its own right. It never participates in the one-step autoplay decision.
    const wallDisplayCost = tree => nodeComplexity(ctx,facts,tree,false,true);
    const isStructureChain = rule => rule?.type === 'wall-chain' && rule.ops.some(o=>Core.WallChain.isStructure(o.kind));
    const displaySteps = wall && root ? wallDisplayCost(root).steps : Infinity;
    if (wall && (alternatives || displaySteps >= 2)) {
      const structure = oneStep(Core.WallChain.proveStructure(ctx,facts,target,()=>structureSatCalls++));
      if (structure) {
        const plain = root?.steps.length === 1 && root.steps[0].rule;
        const opaqueChain = plain?.type === 'wall-chain' && !Core.inspectWallRunQuota(ctx,facts,plain);
        const withWindows = structure.steps[0].rule.ops.at(-1).kind==='structure-window';
        if (displaySteps > 2 || displaySteps === 2 && opaqueChain && withWindows) {
          if (alternatives && root) considered.push(root);
          root = structure;
        } else if (alternatives) considered.push(structure);
      }
    }
    const visibleCost = wall && root ? wallDisplayCost(root).steps : Infinity;
    const contactChain = rule => rule?.type==='wall-chain' && rule.ops.some(op=>op.kind==='run-contact');
    const contact = wall && (alternatives || visibleCost>=3)
      ? oneStep(Core.WallChain.proveContact(ctx,facts,target,()=>structureSatCalls++)) : null;
    // A nominally short relay card can compress two local arguments and a
    // previous conclusion. Compare it with two concrete diagrams whose
    // branches each use just the clue they need.
    const nestedWallCount=tree=>tree?.steps.some(s=>s.rule?.type==='wall-chain' && !isStructureChain(s.rule) &&
      s.rule.ops.some(o=>o.from.length && o.clues.length>1));
    const flagRelay=wall && Core.wallFlagRelayStep && clues.length>=3 && (alternatives || visibleCost>=3 || nestedWallCount(root))
      ? oneStep(Core.wallFlagRelayStep(ctx,facts,target)) : null;
    const positionCases=wall && Positions && clues.length>=2 && (alternatives || visibleCost>=3 || nestedWallCount(root))
      ? oneStep(Positions.find(ctx,facts,target)) : null;
    const canCompareWallCases = wall && (alternatives || !root || visibleCost>=3);
    let wallCases=null;
    if (canCompareWallCases && Core.wallCaseStep) {
      // Prefer accounting for all the highlighted cells on an ordinary local
      // card when the same small split explains them without a longer detour.
      const grouped=root?.steps.length===1 && root.steps[0].rule?.type==='wall-unit' &&
        root.steps[0].conclusions.length>1;
      if (grouped) wallCases=oneStep(Core.wallCaseStep(ctx,facts,target,{allConclusions:true}));
      if (!wallCases || wallDisplayCost(wallCases).steps>visibleCost+1)
        wallCases=oneStep(Core.wallCaseStep(ctx,facts,target)) || wallCases;
      // The cheapest axis may be a different question (starting position or
      // area count). A proof split by the anchor's segment length is a
      // distinct player-facing explanation, even when it is not the default.
      if(alternatives && wallCases?.steps[0].rule.axis.kind!=='flag-length'){
        const byFlag=Core.wallCaseStep(ctx,facts,target,{axisKind:'flag-length'});
        if(byFlag)considered.push(oneStep(byFlag));
      }
    }
    if (!root) root=contact || wallCases || flagRelay || positionCases;
    if (!root && mixed) {
      const start = Date.now();
      root = tryCombinedProof(model);
      deadline += Date.now() - start;
    }
    if (root) stats.nodes = 1;
    else root = proveNode(facts, rootAssume);
    if (!root) return unifiedFallback('证明搜索超出限制（局面过大或规则不足）');
    if (alternatives) considered.unshift(root);
    if (root !== wallCases && root !== flagRelay && root!==positionCases) root = preferCaseFree(root);
    if (wallCases && root !== wallCases) {
      const plain=root, straight=wallDisplayCost(plain), split=wallDisplayCost(wallCases);
      // A player following a particular length of a known mine reads one
      // short chain. The two branches share the question and final merge.
      // Use this only for the choice of method; pagination and proof metrics
      // always count every card in both branches.
      const r=wallCases.steps[0].rule;
      const twoLengths=r.axis.kind==='flag-length' && r.cases.length===2 &&
        r.cases.every(c=>c.outcome==='goal' && c.trail.length<=3);
      const readCost=twoLengths ? 2+Math.max(...r.cases.map(c=>c.trail.length)) : split.steps;
      if (!plain.direct || (straight.steps >= 3 &&
          readCost <= straight.steps + Number(split.branches===2))) root=wallCases;
      if (alternatives) considered.unshift(root===wallCases ? plain : wallCases);
    }
    if(flagRelay && root!==flagRelay){
      const other=root, cs=flagRelay.steps[0].rule.cases, depth=Math.max(...cs.map(c=>c.trail.length));
      const cost=wallDisplayCost(other);
      if(!other.direct || (cs.length===2 && cs.every(c=>c.outcome==='goal') &&
          (nestedWallCount(other) && depth<=4 || cost.steps>=3 && depth+2<=cost.steps+1)))root=flagRelay;
      if(alternatives)considered.unshift(root===flagRelay?other:flagRelay);
    }
    if(positionCases && root!==positionCases){
      const other=root,cs=positionCases.steps[0].rule.cases;
      // A short visible route for each possible mine can replace an opaque
      // algebraic combination. Keep simple forward bounds and shorter splits.
      const actual=wallDisplayCost(other);
      if(!other.direct || (cs.length<=3 && (nestedWallCount(other) ||
         (!actual.branches && actual.steps>=wallDisplayCost(positionCases).steps-1))))root=positionCases;
      if(alternatives)considered.unshift(root===positionCases?other:positionCases);
    }
    if (contact && root!==contact) {
      const cost=wallDisplayCost(root), visible=wallDisplayCost(contact).steps;
      const compressed=root.steps.some(s=>s.rule?.type==='wall-chain' && !isStructureChain(s.rule) &&
        !Core.inspectWallRunQuota(ctx,facts,s.rule));
      // A named contact bound and an explicit window are easier to follow
      // than a compressed chain. Allow one more card for those reasons.
      if (visible<cost.steps || visible<=cost.steps+1 && (compressed || cost.branches || !root.direct)) {
        if (alternatives) considered.push(root);
        root=contact;
      } else if (alternatives) considered.push(contact);
    }
    function pruneCandidate(node) {
      if(node?.finish){
        if(!pruned.has(node)){const root=Certificate.pruneDirect(ctx,node);pruned.set(node,root);pruned.set(root,root);}
        return pruned.get(node);
      }
      if (!node || node.direct) return node;
      if (pruned.has(node)) return pruned.get(node);
      let root = node, budget = 240;
      const valid = candidate => --budget >= 0 && verifyProof({ version: 1, N, rows, facts: Array.from(facts),
        clues, conn, outside, quad, triple, multi, liar, wall, domino, total, target, root: candidate }).ok;
      const get = (tree, path) => path.reduce((value, key) => value[key], tree);
      const replace = (tree, path, value) => {
        if (!path.length) return value;
        const [key, ...rest] = path, copy = Array.isArray(tree) ? tree.slice() : { ...tree };
        copy[key] = replace(tree[key], rest, value); return copy;
      };
      function visit(path) {
        const before = get(root, path);
        for (let i = 0; i < before.steps.length; i++) if (before.steps[i].kind === 'lemma') visit([...path, 'steps', i, 'subproof']);
        for (let i = get(root, path).steps.length - 1; i >= 0 && budget > 0; i--) {
          let current = get(root, path), step = current.steps[i];
          // Bound IDs have their own scope; keep them intact. Every proposed
          // edit is replayed against the final conflict by the independent checker.
          if (step.kind === 'derive' || step.kind === 'lemma') {
            const candidate = replace(root, path, { ...current, steps: current.steps.filter((_, j) => j !== i) });
            if (valid(candidate)) { root = candidate; continue; }
          }
          if (!(step.kind === 'bound' || step.kind === 'derive' && ['clue-unit', 'count-fill', 'triple-batch'].includes(step.rule.type))) continue;
          for (let j = (step.conclusions?.length || 0) - 1; j >= 0 && step.conclusions.length > 1 && budget > 0; j--) {
            const conclusions = step.conclusions.filter((_, k) => k !== j);
            const rule = step.kind === 'bound' || ['clue-unit', 'count-fill'].includes(step.rule.type) ? { ...step.rule, partial: true }
              : { ...step.rule, links: step.rule.links.filter(l => conclusions.some(c => c.cell === l.cell)) };
            const reduced = { ...step, rule, conclusions }, steps = current.steps.slice(); steps[i] = reduced;
            const candidate = replace(root, path, { ...current, steps });
            if (valid(candidate)) { root = candidate; current = get(root, path); step = reduced; }
          }
        }
      }
      visit([]);
      pruned.set(node, root); pruned.set(root, root); return root;
    }

    if(triple&&target.value===SAFE&&root.direct&&requested?.avoidAttention&&!requested.forceRefutation&&nodeComplexity(ctx,facts,root,true,true).steps>4) {
      const relay=Count.proveLocalRelay(ctx,facts,target);
      if(relay&&nodeComplexity(ctx,facts,relay,true,true).steps<nodeComplexity(ctx,facts,root,true,true).steps&&certify(relay,1).verified){considered.push(root);root=relay;}
    }

    function methodTraits(node) {
      if (methodTraitCache.has(node)) return methodTraitCache.get(node);
      let lemmas = 0, refutation = !node.direct, attention = false, excludesPath=false;
      // A layout table still splits on possibilities even when it fits on one card.
      const enumerates=nd=>(nd.steps||[]).some(s=>
        ['clue-layout-cases','cell-count-cases','clue-exclusive-counts','cases'].includes(s.rule?.type)||
        ['cases','count.local-layout','bool.one-mine-layouts'].includes(s.op)||
        [...(s.children||[]),s.proof,s.subproof,s.rule?.proof].some(p=>p&&enumerates(p)));
      const visit = nd => {
        for (const s of nd.steps || []) {
          if(s.op==='bool.outside-path-quota')excludesPath=true;
          if (s.kind === 'lemma'||s.rule?.type==='count-refutation') { lemmas++; refutation = true; visit(s.proof || s.subproof||s.rule.proof); }
          if(s.kind==='derive'&&s.rule?.type==='cases')s.rule.cases.forEach(c=>visit(c.node));
          const r = s.rule;
          // Splitting the goal itself only restates its refutation; it cannot
          // satisfy a preference for a proof without refutation.
          if(r?.type==='cases'&&r.split?.type==='cell'&&r.split.cell===target.cell)refutation=true;
          if(r?.type==='cell-count-cases')refutation=true;
          // 杂项性质「四邻覆盖斜角」属于高观察负担的中间结论，由 avoidAttention 偏好尽量避开。
          if (s.op === 'count.side-coverage') attention = true;
          if (r?.type === 'triple-deficit-cover' || r?.type === 'intersection' && s.presentation?.type !== 'shared-capacity' ||
              r?.type === 'triple-clique-exclusion' && r.regions?.some(p => p.add.length) ||
              s.kind === 'linear-bound' && s.bound?.terms?.length > 4) attention = true;
        }
      };
      visit(node);
      const cost = nodeComplexity(ctx, facts, node, true, true);
      const usesImplications=nd=>(nd.steps||[]).some(s=>s.claims?.some(c=>c.prop?.theory==='implication')||
        s.rule?.type==='implication-cap'||s.children?.some(usesImplications)||s.rule?.cases?.some(c=>c.node&&usesImplications(c.node))||
        [s.proof,s.subproof,s.rule?.proof].some(p=>p&&usesImplications(p)));
      const effort=argumentCost(node),style=displayTraits.get(node);
      const presentationFlags = wallNodePresentationFlags(node);
      const localPresentation = presentationFlags?.localArrangement === true;
      const traceStyle = localPresentation || wall ? null : traceStyleForNode(node);
      const flags = {
        enumeration: localPresentation || !traceStyle
          ? Boolean(presentationFlags?.enumeration)
          : Boolean(traceStyle.enumeration || presentationFlags?.enumeration),
        cases: localPresentation
          ? Boolean(presentationFlags?.cases)
          : traceStyle
            ? Boolean(cost.branches > lemmas || enumerates(node) || traceStyle.cases || presentationFlags?.cases)
            : Boolean(cost.branches > lemmas || enumerates(node) || presentationFlags?.cases),
        refutation: localPresentation
          ? Boolean(presentationFlags?.refutation)
          : Boolean(refutation || presentationFlags?.refutation || traceStyle?.refutation),
        implication: localPresentation
          ? Boolean(presentationFlags?.implication)
          : Boolean(style?.implication || style?.['slot-cover'] ||
            usesImplications(node) || presentationFlags?.implication || traceStyle?.implication),
        arithmetic: localPresentation
          ? Boolean(presentationFlags?.arithmetic)
          : traceStyle
            ? Boolean(traceStyle.arithmetic)
            : Boolean(style?.arithmetic || presentationFlags?.arithmetic),
        attention: localPresentation
          ? Boolean(attention)
          : traceStyle
            ? Boolean(traceStyle.attention)
            : Boolean(attention),
      };
      const traits={avoidArithmetic:flags.arithmetic,avoidRefutation:flags.refutation,avoidCases:flags.cases,
        avoidAttention:flags.attention,avoidImplications:flags.implication};
      const result = {node,unmet:preferenceKeys.filter(k=>preferenceSnapshot[k]&&traits[k]),cost,effort,excludesPath,
        wallImplication:Boolean(style?.wallImplication),
        presentation:{...flags,classification:presentationClassification(flags)}};
      methodTraitCache.set(node,result);
      return result;
    }
    function compareMethods(a,b){
      return a.unmet.length-b.unmet.length||Number(a.unmet.includes('avoidCases'))-Number(b.unmet.includes('avoidCases'))||
        (preferenceSnapshot.avoidRefutation?(Number(a.excludesPath)-Number(b.excludesPath)):0)||
        a.effort-b.effort||Number(!a.node.direct)-Number(!b.node.direct)||a.cost.steps-b.cost.steps||a.cost.branches-b.cost.branches;
    }
    {
      const pool = [root, directRoot, ...considered];
      if(outside&&requested?.avoidRefutation&&!requested.forceRefutation)
        pool.push(Operators.proveGoalRecipe('outside-detour',ctx,facts,target));
      if(outside&&requested?.avoidImplications&&!requested.forceRefutation){
        pool.push(Operators.proveGoalRecipe('outside-corner-majority',ctx,facts,target));
        pool.push(Operators.proveGoalRecipe('side-coverage',ctx,facts,target));
      }
      const pathWork = { left: PATH_SPLIT_BUDGET, caseFree: requested?.avoidCases === true };
      // Scheduling is not a ranking criterion. Compare all compatible local
      // tactics by the same card planner used by the renderer.
      if (!requested?.forceRefutation) {
        for (const name of tactics.keys()) pool.push(tryTactic(name, tacticArg(name, pathWork, 12)));
      }
      if (triple && !specialClues) {
        pool.push(tryTactic('tripleGeometry'));
        pool.push(Count.proveLocalRelay(ctx, facts, target), Count.proveDeficitCover(ctx, facts, target));
        if (!requested?.avoidCases) pool.push(tryTactic('overlapCases'), tryTactic('capacityCases'));
      }
      if (requested?.avoidCases && methodTraits(root).cost.branches) {
        const pathWork = { left: PATH_SPLIT_BUDGET, caseFree: true };
        pool.push(tryDirectProof(true, 12));
        for (const name of tactics.keys()) pool.push(tryTactic(name, tacticArg(name, pathWork, 12)));
      }
      // Disabling a preference permits the method; it does not force it.
      pool.push(tryShortQuadRefutation(rootAssume, pre, 5));
      pool.push(tryCountingRefutation(facts, rootAssume));
      if (requested?.forceRefutation && !pool.some(node => node && !node.direct)) {
        pool.push(proveNode(facts, rootAssume));
      }
      const choices = [...new Set(pool.filter(Boolean))].map(pruneCandidate).filter(Boolean)
        .map(node => ({ node, ...methodTraits(node) })).sort(compareMethods);
      let eligible = choices;
      if (requested?.forceRefutation) {
        const refutations = choices.filter(choice => !choice.node.direct &&
          choice.node.assume?.cell === target.cell && choice.node.assume.val === rootAssume.val);
        if (refutations.length) eligible = refutations;
        else if (allowForcedFallback) {
          forcedUnavailable = ['forceRefutation'];
          eligible = choices;
        } else return { ok: false,
          error: FORCE_REF_UNAVAILABLE_ERROR };
      }
      let selected = false;
      for (const choice of eligible) {
        if (!certify(choice.node, 1).verified) continue;
        root = choice.node; selected = true; break;
      }
      if (requested?.forceRefutation && !selected) return { ok: false,
        error: FORCE_REF_UNAVAILABLE_ERROR };
      if (alternatives) considered.push(...pool.filter(Boolean));
    }
    function certify(node, nodes) {
      let work2 = 0, lemmas = 0;
      (function countLem(nd, depth) {
        if (++work2 > 20000 || depth > 400) return;
        for (const st of nd.steps || []) if (st.kind === 'lemma') { lemmas++; countLem(st.proof || st.subproof, depth + 1); }
      })(node, 0);
      const proof = {
        version: node.finish ? 2 : 1, ...(node.finish ? {mode:node.direct?'direct':'refutation'} : node.direct ? { mode: 'direct' } : {}), N,
        rows: rows.map(r => String(r)),
        facts: Array.from(facts),
        clues: clues.map(c => ({ cell: c.cell, value: c.value, ...(cross ? { cross: true, reach: c.reach || crossReach } : {}) })),
        conn, outside, quad, triple, multi, domino, ...(liar ? { liar } : {}), ...(wall ? { wall } : {}),
        ...(cancellation ? { cancellation: true, coloring } : {}),
        ...(cross ? { cross: true, reach: crossReach } : {}), total,
        target: { cell: target.cell, value: target.value },
        root: node,
        ...(requested ? { selection: { preferences: requested, unmet: methodTraits(node).unmet,
          ...(forcedUnavailable.length ? { forcedUnavailable: forcedUnavailable.slice() } : {}) } } : {}),
        stats: { nodes, lemmas, satCalls, ...(structureSatCalls ? {structureSatCalls} : {}), ms: Date.now() - tStart },
      };
      const v = verifyProof(proof);
      proof.verified = v.ok;
      proof.verifyErrors = v.errors;
      return proof;
    }
    root = pruneCandidate(root);
    // A folded enumeration is not a one-argument lower bound.
    let unifiedSearch;
    // Q lower groups may give a direct proof even when an old refutation is
    // reported as one argument. Include it in the normal production choice.
    const preferQuadDirect=quad&&!root.direct&&!requested?.forceRefutation;
    const preferConnDirect=conn&&target.value===SAFE&&!root.direct&&!requested?.forceRefutation;
    const preferDominoDirect=domino&&!root.direct&&!requested?.forceRefutation;
    if(!specialClues&&(argumentCost(root)>1||preferQuadDirect||preferConnDirect||preferDominoDirect)){
      const result=discoverUnified(preferConnDirect||preferQuadDirect||preferDominoDirect);
      unifiedSearch=result.stats;
      if(result.node&&certify(result.node,1).verified){
        const a=methodTraits(result.node),b=methodTraits(root);
        const rank=compareMethods(a,b);
        const forceRefUnified=requested?.forceRefutation&&result.node&&!result.node.direct&&
          (a.unmet.length<b.unmet.length||
            (a.unmet.length===b.unmet.length&&!(a.unmet.includes('avoidCases')&&!b.unmet.includes('avoidCases'))));
        if(rank<0||forceRefUnified||preferQuadDirect&&result.node.direct||
          (preferConnDirect||preferDominoDirect)&&result.node.direct&&!a.cost.branches){considered.push(root);root=result.node;}else considered.push(result.node);
      }
    }
    const proof = certify(root, stats.nodes);
    proof.stats.argumentCost=argumentCost(root);
    if(unifiedSearch)proof.stats.unifiedSearch={...unifiedSearch,cardLowerBoundReached:nodeComplexity(ctx,facts,root,true,true).steps===1};
    if (!proof.verified) return { ok: false, error: '内部形式化校验失败：' + proof.verifyErrors.slice(0, 3).join('；'), proof };
    if (!alternatives) return { ok: true, proof };

    const method = proofMethod(root), choices = [], seen = new Set([method]);
    const seenProofs = new Set([canonicalProofIdentity(proof)]);
    // For W, keep one representative per reasoning family, not per generic
    // translated name. Keep the existing default labels; name a second axis
    // only if both would otherwise appear with the same label.
    function wallStyle(node){
      const label=proofMethod(node),r=node.steps.at(-1)?.rule;
      if(r?.type==='wall-overlap-fill')return [r.type,'区外余量'];
      if(r?.type==='wall-chain' && label==='共有区计数')return ['wall-shared-bound','单格界限'];
      if(r?.type==='wall-layout-cases')return ['axis:'+r.axis.kind,
        ({'flag-length':'按旗的段长',arc:'按区域雷数',start:'按段的起点',layout:'按剩余雷位'})[r.axis.kind]];
      if(r?.type==='wall-flag-relay-cases')return [r.type,'分支间换线索'];
      return [label,''];
    }
    const seenStyles=wall?new Set([wallStyle(root)[0]]):null;
    const forceRefFallback = requested?.forceRefutation === true &&
      forcedUnavailable.includes('forceRefutation');
    function offer(node) {
      node = pruneCandidate(node);
      if (!node || node === root || (!wall && choices.length>=(seen.has('局部雷位枚举')?4:3))) return;
      if (requested?.forceRefutation && !forceRefFallback && node.direct) return;
      let label = proofMethod(node);
      if(label==='单格雷空分类'&&(seen.has(label)||target.value===SAFE)&&node.steps.at(-1)?.rule.type==='cell-count-cases') {
        const pivot=node.steps.at(-1).rule.shared[0];label+=`（${Math.floor(pivot/N)+1},${pivot%N+1}）`;
      }
      let key;
      if(wall){
        const [style,detail]=wallStyle(node);key=style;
        if(seenStyles.has(key))return;
        if(seen.has(label)&&detail)label+='（'+detail+'）';
      }
      if(seen.has(label))return;
      const candidate = certify(node, 1);
      if (!candidate.verified) return;
      const identity = canonicalProofIdentity(candidate);
      if (seenProofs.has(identity)) return;
      seenProofs.add(identity);
      const cost = nodeComplexity(ctx, facts, node, true, true);
      const shortRefutation = !node.direct && !cost.branches && cost.steps <= Math.max(6, nodeComplexity(ctx, facts, root, true, true).steps);
      choices.push({ method: label, proof: candidate,
        traits: publicPresentationTraits(methodTraits(node).presentation, candidate, forcedUnavailable, label) });
      seen.add(label);
      if(wall)seenStyles.add(key);
    }
    // Keep a short, branch-free refutation available even when the default
    // honors a preference for direct proofs. Reserve its slot before case methods.
    if (triple && !specialClues && root.direct && !requested?.forceRefutation) {
      const refutation = pruneCandidate(tryCountingRefutation(facts, rootAssume));
      if (refutation) {
        const cost = nodeComplexity(ctx, facts, refutation, true, true);
        if (!cost.branches && cost.steps <= Math.max(6, nodeComplexity(ctx, facts, root, true, true).steps)) offer(refutation);
      }
    }
    if(outside&&!specialClues&&!requested?.forceRefutation)offer(Operators.proveGoalRecipe('outside-placement',ctx,facts,target));
    if (!specialClues && !requested?.forceRefutation) {offer(tryTactic('smallPack'));offer(Operators.oneMineProof(ctx,facts,target));offer(tryTactic('exclusiveCounts'));offer(tryTactic('layoutCases'));}
    if (triple && !requested?.forceRefutation) {
      const cells=tryTactic('cellCases');offer(cells);
      if(cells&&choices.length<(seen.has('局部雷位枚举')?4:3))offer(Cases.proveOverlapCases(ctx,facts,target,'single',[cells.steps.at(-1).rule.shared[0]],caseServices));
    }
    if (triple && !requested?.forceRefutation) offer(tryTactic('pivotCases'));
    if (triple && !requested?.forceRefutation) offer(tryTactic('overlapCases'));
    if (triple && !requested?.forceRefutation) offer(tryTactic('capacityCases'));
    if (liar && !seen.has('分区计数')) {
      offer(tryTactic('liarChain', { maxSteps: 5, caseFree: true, partitionOnly: true }));
    }
    considered.forEach(offer);
    if (triple && !requested?.forceRefutation && choices.length<(seen.has('局部雷位枚举')?4:3)) offer(tryTactic('groupCases'));
    // Additional strategies share the preflight and use their own bounded
    // searches; stop between strategies when the extra time is spent.
    const extraDeadline = Date.now() + 120;
    for (const [name, label, arg] of [
      ['parity', '奇偶推理'], ['liarChain', null, { maxSteps: 5 }], ['liarQuota', '分类讨论'],
      ['partition', '总雷数'], ['weighted', '加权计数'], ['weightedQuota', '加权计数'],
      ['clueCombination', multi ? '加权计数' : '多线索组合', 2], ['count', '计数界'], ['mineFacts', '雷组推理'],
      ['linear', '计数界'], ['path', '连通性'],
    ]) {
      if (choices.length >= 2 || Date.now() >= extraDeadline) break;
      if (!seen.has(label)) offer(tryTactic(name, arg));
    }
    return { ok: true, proof, method,
      traits: publicPresentationTraits(methodTraits(root).presentation, proof, forcedUnavailable, method),
      alternatives: choices,
      ...(forcedUnavailable.length ? { forcedUnavailable: forcedUnavailable.slice() } : {}) };

    function proofMethod(node) {
      if(node.steps.some(s=>s.rule?.type==='cases'&&s.rule.split?.type==='layout'))return '局部雷位枚举';
      if(node.steps.some(s=>s.op==='implication.outside-corner'||s.op==='bool.outside-corner-quota'))return '2×2 不交错';
      if(node.steps.some(s=>s.op==='count.outside-quota-exit'))return '雷路出口';
      if(node.steps.some(s=>s.op==='count.outside-split-face')&&node.steps.some(s=>s.op==='bool.count-combination'))return '摆雷位置排除';
      if(node.steps.some(s=>s.rule?.type==='clue-layout-cases'&&s.rule.layouts.some(l=>l.trace.some(t=>t.ref.kind==='layout-pack'))))return '小线索枚举与无三连占位';
      if(node.steps.some(s=>s.op==='bool.one-mine-layouts'))return '枚举唯一雷的位置';
      if(node.steps.some(s=>s.op==='implication.outside-mine-gate'))return '雷路必经格';
      if(node.steps.some(s=>s.op==='bool.anchored-cover'))return '候选格连带定格';
      if(node.steps.some(s=>s.op==='count.side-coverage'))return '四邻覆盖斜角';
      if(node.steps.some(s=>s.op==='bool.outside-corner-majority'))return '三格定拐角';
      if(node.steps.some(s=>s.op==='bool.outside-corner-cover'))return '空格转角连通';
      if(node.steps.some(s=>s.op==='bool.outside-mine-gate'))return '雷路唯一出口';
      if(node.steps.some(s=>s.op==='bool.outside-mine-edge-cut'))return '雷路封边';
      if(node.steps.some(s=>s.op==='bool.outside-path-quota'))return '路径占位';
      if(node.steps.some(s=>s.op==='bool.outside-detour'))return '绕行必经格';
      if(node.steps.some(s=>/^count\.outside-/.test(s.op||'')))return '[O] 连通推理';
      if(node.steps.some(s=>s.op==='bool.count-combination'))return '多线索组合';
      if(node.steps.some(s=>s.op==='bool.cover'))return '条件覆盖';
      if(node.steps.some(s=>s.rule?.type==='triple-pair-cover'))return '两组共同格覆盖';
      if(node.steps.some(s=>s.rule?.type==='triple-forward-exclusion'&&node.steps.some(b=>
          b.kind==='bound'&&b.id===s.rule.from.id&&b.bound.side==='min')))return '格组正向覆盖';
      if(node.steps.some(s=>s.rule?.type==='clue-difference-capacity'))return '线索作差';
      if(node.steps.some(s=>s.rule?.type==='clue-exclusive-counts'))return '独有区雷数枚举';
      if(node.steps.some(s=>['triple-partition-pack','exact-group-cover'].includes(s.rule?.type)))return '分组全雷覆盖';
      if(node.steps.some(s=>s.rule?.type==='total-triple-capacity'))return '总雷数与无三连';
      if(node.steps.some(s=>s.rule?.type==='clue-layout-cases'))return '局部雷位枚举';
      if(node.steps.some(s=>s.presentation?.type==='balanced-capacity'))return '区域容量合并';
      if(node.steps.some(s=>s.presentation?.type==='shared-demand-conclusion'))return '共有区域补雷';
      if(node.steps.some(s=>s.rule?.type==='triple-pivot-cases'))return '单格雷空分类';
      if(node.steps.some(s=>s.rule?.type==='cell-count-cases'&&s.rule.shared[0]===target.cell))return '目标格雷空枚举';
      if(node.steps.some(s=>s.rule?.type==='cell-count-cases'))return '单格雷空分类';
      if (node.steps.some(s => s.rule?.replacements?.some(r => r.comparison))) return '区域换位计数';
      if (node.steps.some(s => s.rule?.type === 'group-switch')) return '格组全雷分类';
      if (node.steps.some(s => s.rule?.type === 'group-count-cases')) return '小集合雷数分类';
      if (node.steps.some(s => s.rule?.type === 'clue-overlap-cases')) return '交集雷数分类';
      if(node.steps.some(s=>s.rule?.type==='wall-position-cases'))return '雷位分类';
      if (node.steps.some(s=>s.rule?.type==='wall-layout-cases'||s.rule?.type==='wall-flag-relay-cases')) return '雷段分类';
      if (nodeComplexity(ctx, facts, node).branches) return '分类讨论';
      if (!node.direct) return '反证';
      const type = node.steps.at(-1)?.rule?.type || '';
      if (type === 'triple-local-relay') return '局部格组接力';
      if (type === 'triple-deficit-cover') return '区域缺额';
      if (['triple-group-exclusion', 'triple-pack-exclusion', 'triple-clique-exclusion'].includes(type)) return '三连覆盖';
      if (type.startsWith('parity-')) return '奇偶推理';
      if (type === 'liar-count-chain') {
        const rule = node.steps.at(-1).rule, op = rule.ops.at(-1);
        if (roundsCount(rule)) return '计数取整';
        if (op.kind === 'combine-bounds') return '计数作差';
        if (op.kind === 'project-count' || op.kind === 'subtract-counts') {
          const st = facts.slice();
          for (const step of node.steps.slice(0, -1)) applyAssignments(st, step);
          return Liar.isDifferenceChain(Liar.inspectChain(ctx, st, rule)) ? '计数作差' : '分区计数';
        }
      }
      if (type === 'clue-diff') return '计数作差';
      if (type === 'wall-group-cover') return '分组计数';
      if (type === 'wall-overlap-fill') return '共有区计数';
      if (type === 'wall-run-transfer') return '雷段定位';
      if (type === 'wall-chain') {
        const rule=node.steps.at(-1).rule;
        if (contactChain(rule)) return '雷段补位';
        if (isStructureChain(rule)) return rule.ops.at(-1).kind==='structure-window' ? '相邻雷段' : '子结构接力';
        return node.steps.length===1 && Core.inspectWallRunQuota(ctx,facts,rule) ? '共有区计数' : '雷段接力';
      }
      if (type === 'wall-unit') return '雷段排布';
      if (type.startsWith('total-')) return '总雷数';
      if (/^(path|conn|corridor|clue-cut)/.test(type)) return '连通性';
      if (type.startsWith('weighted-')) return '加权计数';
      if (type.startsWith('linear-') || type === 'count-fill') return '计数界';
      if (['resolve', 'group-source', 'cover'].includes(type)) return '雷组推理';
      return '直接计数';
    }
  }

  return { proveHint, hasOneStepProof, proveUnifiedHint, wallStepImplicationDependencies,
    isProjectedWallEnumerationPresentation, completeWallProjectedEnumeration,
    presentationForProof, presentationTextFlags, inspectLocalArrangementPresentation,
    inspectPresentationRecordExemptions, presentationRecordStructuralStyles,
    inspectPresentationStyleForProof };
});
