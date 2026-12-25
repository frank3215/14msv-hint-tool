'use strict';

/*
 * Stateless audit for one proof object.
 *
 * This module deliberately treats P.verifyProof() as only the formal replay
 * check.  A direct proof still needs a human-readable dependency audit: the
 * default proof mode and proof.selection.unmet are not approval signals.
 */

const P = require('./prover.js');
const { wallStepImplicationDependencies, isProjectedWallEnumerationPresentation,
  completeWallProjectedEnumeration } = require('./proof_search.js');
const crypto = require('node:crypto');
const Certificate = require('./proof_certificate.js');
const { inspectWeightedCapacity } = require('./proof_algebra_view.js');
const WeightedDifference = require('./proof_weighted_difference_view.js');
const WallEnumeration = require('./proof_wall_enumeration_view.js');
const ConnReachGroupView = require('./proof_conn_reach_group_view.js');
const CancellationZeroFillView = require('./proof_cancellation_zero_fill_view.js');
const OutsideNeighborCoverView = require('./proof_outside_neighbor_cover_view.js');
const WeightedSideComparisonView = require('./proof_weighted_side_comparison_view.js');
const BalanceCountView = require('./proof_balance_count_view.js');
const ConnCapacityPartitionView = require('./proof_conn_capacity_partition_view.js');
const ClueOverlapUnitView = require('./proof_clue_overlap_unit_view.js');
const BalanceLineFillView = require('./proof_balance_line_fill_view.js');
const ConnGateSingleView = require('./proof_conn_gate_single_view.js');
const XOverlapTightView = require('./proof_x_overlap_tight_view.js');
const BalanceParityView = require('./proof_balance_parity_view.js');
const DominoPartnerExclusionView = require('./proof_domino_partner_exclusion_view.js');
const DominoKnownMineContactView = require('./proof_domino_known_mine_contact_view.js');
const NZeroPairsView = require('./proof_n_zero_pairs_view.js');
const BalanceEqualLineFloorView = require('./proof_balance_equal_line_floor_view.js');
const BalanceDifferenceFillView = require('./proof_balance_difference_fill_view.js');
const PArcSaturationView = require('./proof_p_arc_saturation_view.js');
const DominoPartnerExclusionChainView = require('./proof_domino_partner_exclusion_chain_view.js');
const ConnectedSmallRegionView = require('./proof_connected_small_region_view.js');
const EyeVisibleRelationView = require('./proof_eye_visible_relation_view.js');
const CountRelayView = require('./proof_count_relay_view.js');
const MineNeighborCoverChainView = require('./proof_mine_neighbor_cover_chain_view.js');
const NoMineNeighborView = require('./proof_no_mine_neighbor_view.js');
const ColorDifferenceView = require('./proof_color_difference_view.js');
const CrossCountView = require('./proof_cross_count_view.js');
const ConnectedRegionBoundsView = require('./proof_connected_region_bounds_view.js');
const SnakeSeparatorChainView = require('./proof_snake_separator_chain_view.js');
const PSegmentGroupsView = require('./proof_p_segment_groups_view.js');
const CrossDisjointGroupsView = require('./proof_cross_disjoint_groups_view.js');
const LiarSourceChainView = require('./proof_liar_source_chain_view.js');
const BalanceSourceChainView = require('./proof_balance_source_chain_view.js');
const WeightedGroupBoundsView = require('./proof_weighted_group_bounds_view.js');
const UniqueIntersectionChainView = require('./proof_unique_intersection_chain_view.js');
const LocalClueRules = require('./local_clue_rules.js');
const LocalClueView = require('./proof_local_clue_view.js');
const { directGoalSteps } = Certificate;

const LONG_PROOF_CARD_THRESHOLD = 10;
const CARD_METRIC_RENDERER_VERSION = 37;

const Classification = Object.freeze({
  NO_PROOF: 'no-proof',
  INVALID_PROOF: 'invalid-proof',
  STRUCTURAL_REFUTATION_CASES: 'structural-refutation/cases',
  ARITHMETIC: 'arithmetic',
  IMPLICATION_ATTENTION_UNMET: 'implication/attention unmet',
  UNREVIEWED: 'unreviewed',
  VERIFIED_SIMPLE_CANDIDATE: 'verified-simple-candidate',
  SMALL_ENUMERATION_CANDIDATE: 'small-enumeration-candidate',
});

const PREFERENCE_ORDER = Object.freeze([
  'avoidRefutation',
  'avoidCases',
  'avoidArithmetic',
  'avoidImplications',
  'avoidAttention',
]);

const READING_MODES = Object.freeze(['multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e']);
const EVIDENCE_RULES = Object.freeze(['conn', 'outside', 'quad', 'triple', 'domino', 'snake', 'balance']);

// These operators can be explained by counting flags, a direct inclusion,
// comparing two visibly marked groups, or an extreme capacity bound.  The
// whitelist is intentionally conservative: an unseen operator goes to human
// review instead of being treated as a simple proof.
const SIMPLE_OPERATORS = new Set([
  // Direct clue/rule filling and flag counting.
  'clue-unit', 'bool.clue-unit', 'triple-unit', 'bool.triple-unit',
  'quad-unit', 'total-unit', 'liar-clue-unit',
  'count.fill', 'count-fill', 'x-clue-fill', 'n-clue-fill',
  // Region inclusion, comparison and extreme capacity.
  'source', 'count.source', 'project', 'count.project',
  'reduce-known', 'count.reduce-known', 'remainder', 'count.remainder',
  'tight', 'partition-tight', 'shared-capacity', 'shared-demand',
  'shared-demand-conclusion', 'exact-partition', 'exact-group-cover',
  'deficit-cap', 'joint-cap', 'clue-diff', 'clue-difference-capacity',
  'exchange-subtract', 'bool.count-combination',
  'n-pair-cancel', 'n-total-quota',
  // Short domino partner/capacity consequences.
  'domino-partner-mine', 'domino-partner-safe', 'domino-unique-exit-mine',
  'domino-no-partner-safe', 'domino-partner-subset-safe',
  'domino-partner-cap-mine', 'domino-quota-overflow',
  'bool.domino-quota-overflow', 'domino-anchor-partner-fill',
  'domino-block-cap-fill', 'domino-partner-quota-fill',
  'domino-shared-partner-safe',
]);

const HIDDEN_ENUMERATION_OPERATORS = new Set([
  'x-network', 'n-network-cancel',
  'bool.one-mine-layouts', 'count.local-layout', 'clue-exclusive-counts',
]);

const ARITHMETIC_OPERATORS = new Set([
  'linear-bound', 'weighted-count', 'weighted-overlap', 'weighted-parity',
  'weighted-clue-unit', 'liar-count-chain', 'liar-pair-quota',
]);

const IMPLICATION_OPERATORS = new Set([
  'bool.anchored-cover', 'bool.cover', 'bool.count-implication',
  'bool.apply', 'bool.transitive',
]);

const HIGH_ATTENTION_OPERATORS = new Set([
  'count.side-coverage', 'triple-deficit-cover', 'triple-clique-exclusion',
  'triple-local-relay', 'triple-pack-exclusion', 'triple-forward-exclusion',
  'domino-chain-saturation', 'domino-path-shield-safe',
  'domino-ladder-edge-safe', 'domino-local-network-fill',
]);

const EMBEDDED_REFUTATION_OPERATORS = new Set(['conn-gate-quota']);
const EXPLICIT_REFUTATION_OPERATORS = new Set(['refute', 'cases']);

function uniq(values) {
  return [...new Set(values.filter(value => value !== undefined && value !== null && value !== ''))];
}

function decodeHtmlEntities(value) {
  return String(value).replace(/&(#x[0-9a-f]+|#\d+|amp|lt|gt|quot|apos|nbsp);/gi, (whole, name) => {
    const key = name.toLowerCase();
    if (key === 'amp') return '&';
    if (key === 'lt') return '<';
    if (key === 'gt') return '>';
    if (key === 'quot') return '"';
    if (key === 'apos') return "'";
    if (key === 'nbsp') return ' ';
    if (key.startsWith('#x')) return String.fromCodePoint(parseInt(key.slice(2), 16));
    if (key.startsWith('#')) return String.fromCodePoint(parseInt(key.slice(1), 10));
    return whole;
  });
}

function htmlAttributes(tag) {
  const attrs = {};
  const source = String(tag || '');
  const re = /([a-zA-Z_:][a-zA-Z0-9_:.-]*)\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'=<>`]+))/g;
  let match;
  while ((match = re.exec(source))) {
    attrs[match[1].toLowerCase()] = decodeHtmlEntities(match[2] ?? match[3] ?? match[4] ?? '');
  }
  return attrs;
}

function classTokens(attrs) {
  return new Set(String(attrs && attrs.class || '').split(/\s+/).filter(Boolean));
}

function htmlToPlain(value) {
  const withBreaks = String(value || '')
    .replace(/<br\s*\/?>/gi, '\n')
    .replace(/<\/(?:p|div|li)>/gi, '\n')
    .replace(/<[^>]*>/g, '');
  return decodeHtmlEntities(withBreaks).replace(/[ \t\f\v]+/g, ' ').replace(/\s*\n\s*/g, '\n').trim();
}

function collapseWhitespace(value) {
  return String(value || '').replace(/\s+/g, ' ').trim();
}

function visibleCharacterCount(value) {
  return [...String(value || '').replace(/\s+/g, '')].length;
}

function cleanCardTitle(value) {
  return collapseWhitespace(value)
    .replace(/^第\s*\d+\s*步\s*(?:[：:]|·)\s*/u, '')
    .replace(/^结论\s*\d+\s*[：:]\s*/u, '')
    .trim();
}

function firstClause(value) {
  const plain = collapseWhitespace(String(value || '').replace(/\n/g, ' '));
  return plain.split(/[。；]/u)[0].trim();
}

function parseProofTextCard(raw, number) {
  const line = decodeHtmlEntities(String(raw || '').replace(/<[^>]*>/g, '')).trim();
  const split = line.match(/^([\s\S]*?)。([\s\S]*)$/u);
  const title = cleanCardTitle(split ? split[1] : line);
  const body = split ? split[2].trim() : '';
  return {
    number,
    title,
    conclusion: title || firstClause(line),
    titleLength: visibleCharacterCount(title),
    bodyLength: visibleCharacterCount(body),
    textLength: visibleCharacterCount(title + body),
  };
}

function cardsFromProofText(proofText) {
  const lines = String(proofText || '').split(/\r?\n/);
  const cards = [];
  let current = null;
  let legacyCardLines = false;
  for (const line of lines) {
    const numbered = line.match(/^第\s*(\d+)\s*步：\s*(.*)$/u);
    if (numbered) {
      current = { number: Number(numbered[1]), raw: numbered[2] };
      cards.push(current);
      continue;
    }
    if (/^\s*\d+\.\s*结论\s+\d+\s*[：:]/u.test(line) ||
        /^\s*第\s*\d+\s*步\s*·/u.test(line)) {
      legacyCardLines = true;
      continue;
    }
    if (/^\s*第\s*\d+\s*步/u.test(line)) {
      legacyCardLines = true;
      continue;
    }
    if (!current || !line.trim()) continue;
    if (/^(?:综上|反设不成立|故\s|因此反设)/u.test(line.trim())) continue;
    // A custom writer may put a literal newline inside one card. Keep it with
    // that card instead of mistaking the continuation for another card.
    current.raw += (current.raw ? ' ' : '') + line.trim();
  }
  if (legacyCardLines || !cards.length) return null;
  if (cards.some((card, index) => card.number !== index + 1)) return null;
  return cards.map(card => parseProofTextCard(card.raw, card.number));
}

function titleHeadingInHtml(textHtml) {
  const re = /<b\b[^>]*>/gi;
  let match;
  while ((match = re.exec(textHtml))) {
    const attrs = htmlAttributes(match[0]);
    const classes = classTokens(attrs);
    if (!classes.has('pstep-title') && !classes.has('pcase-title')) continue;
    const tags = /<\/?b\b[^>]*>/gi;
    tags.lastIndex = re.lastIndex;
    let depth = 1;
    let next;
    while ((next = tags.exec(textHtml))) {
      if (/^<\//.test(next[0])) depth--;
      else depth++;
      if (depth === 0) {
        return {
          start: match.index,
          end: tags.lastIndex,
          inner: textHtml.slice(re.lastIndex, next.index),
        };
      }
    }
    return null;
  }
  return null;
}

function parseHtmlCard(raw, index) {
  const textHtml = raw.textHtml || raw.cardHtml || '';
  const heading = titleHeadingInHtml(textHtml);
  const headingPlain = heading ? htmlToPlain(heading.inner) : '';
  const headingNumber = headingPlain.match(/^第\s*(\d+)\s*步/u) ||
    headingPlain.match(/^结论\s*(\d+)/u);
  const declaredTitle = raw.declaredTitle ? collapseWhitespace(raw.declaredTitle) : '';
  const title = cleanCardTitle(declaredTitle || headingPlain || '');
  const bodyHtml = heading
    ? textHtml.slice(0, heading.start) + textHtml.slice(heading.end)
    : textHtml;
  const body = htmlToPlain(bodyHtml).replace(/^[\s：:·]+/u, '').trim();
  const fullPlain = htmlToPlain(textHtml);
  const number = Number.isInteger(raw.proofNumber)
    ? raw.proofNumber
    : headingNumber ? Number(headingNumber[1]) : null;
  const titleLength = visibleCharacterCount(title);
  const bodyLength = title ? visibleCharacterCount(body) : visibleCharacterCount(fullPlain);
  return {
    number,
    title,
    conclusion: title || firstClause(fullPlain),
    titleLength,
    bodyLength,
    textLength: title ? titleLength + bodyLength : bodyLength,
  };
}

function cardsFromHtml(html) {
  const source = String(html || '');
  const re = /<\/?div\b[^>]*>/gi;
  const stack = [];
  const rawCards = [];
  let match;
  while ((match = re.exec(source))) {
    const tag = match[0];
    if (/^<\//.test(tag)) {
      const node = stack.pop();
      if (!node) continue;
      if (node.isText && node.owner) {
        node.owner.textHtml += source.slice(node.contentStart, match.index);
      }
      if (node.isCard && node.card) {
        node.card.cardHtml = source.slice(node.contentStart, match.index);
      }
      continue;
    }
    const attrs = htmlAttributes(tag);
    const classes = classTokens(attrs);
    const isCard = classes.has('pstep') && !classes.has('poverview');
    let card = null;
    if (isCard) {
      const proofNumber = /^\d+$/.test(attrs['data-proof-number'] || '')
        ? Number(attrs['data-proof-number']) : null;
      card = {
        position: rawCards.length + 1,
        proofNumber,
        declaredTitle: attrs['data-proof-title'] || '',
        textHtml: '',
        cardHtml: '',
      };
      rawCards.push(card);
    }
    let owner = null;
    if (classes.has('pstep-text')) {
      for (let i = stack.length - 1; i >= 0; i--) {
        if (stack[i].card) {
          owner = stack[i].card;
          break;
        }
      }
    }
    if (/\/\s*>$/.test(tag)) continue;
    stack.push({
      isCard,
      isText: classes.has('pstep-text'),
      card,
      owner,
      contentStart: re.lastIndex,
    });
  }
  return rawCards.map(parseHtmlCard);
}

function normalizeMetricCard(card, index) {
  const number = Number.isInteger(card && card.number)
    ? card.number
    : Number.isInteger(card && card.proofNumber) ? card.proofNumber : null;
  const title = cleanCardTitle(card && card.title || '');
  let titleLength = Number.isFinite(card && card.titleLength)
    ? Math.max(0, Math.trunc(card.titleLength)) : visibleCharacterCount(title);
  let bodyLength = Number.isFinite(card && card.bodyLength)
    ? Math.max(0, Math.trunc(card.bodyLength))
    : visibleCharacterCount(card && (card.body ?? card.text) || '');
  let textLength = Number.isFinite(card && card.textLength)
    ? Math.max(0, Math.trunc(card.textLength)) : titleLength + bodyLength;
  if (!title) {
    titleLength = 0;
    bodyLength = textLength;
  }
  const conclusion = cleanCardTitle(card && card.conclusion || '') ||
    title || firstClause(card && (card.body ?? card.text) || '');
  return {
    index: index + 1,
    number,
    title: title || null,
    conclusion,
    titleLength,
    bodyLength,
    textLength,
  };
}

function repeatedConclusionCandidates(cards) {
  const groups = new Map();
  for (const card of cards) {
    const key = collapseWhitespace(card.conclusion || '')
      .replace(/[。.!！?？]+$/u, '');
    if (!key) continue;
    if (!groups.has(key)) groups.set(key, []);
    groups.get(key).push(card);
  }
  return [...groups.entries()]
    .filter(([, matches]) => matches.length > 1)
    .map(([conclusion, matches]) => ({
      conclusion,
      occurrences: matches.length,
      cards: matches.map(card => ({
        index: card.index,
        number: card.number,
        title: card.title,
        textLength: card.textLength,
      })),
    }));
}

function unavailableCardMetric(reason, renderError = null) {
  return {
    available: false,
    source: null,
    rendererVersion: CARD_METRIC_RENDERER_VERSION,
    threshold: LONG_PROOF_CARD_THRESHOLD,
    renderedCardCount: null,
    longProof: false,
    longProofReviewRequired: false,
    repeatedConclusionCandidates: [],
    cards: [],
    cardTextLengths: [],
    totalTextLength: null,
    reason: reason || '没有可用的实际渲染卡片',
    renderError,
  };
}

// Pure metric over already rendered cards. The long-proof rule depends only
// on the actual card count (> 10); text length is recorded for inspection and
// is never used as an acceptance threshold.
function evaluateRenderedCards(inputCards, options = {}) {
  const cards = (Array.isArray(inputCards) ? inputCards : []).map(normalizeMetricCard);
  const threshold = Number.isInteger(options.threshold) && options.threshold >= 0
    ? options.threshold : LONG_PROOF_CARD_THRESHOLD;
  const renderedCardCount = cards.length;
  const longProof = renderedCardCount > threshold;
  const cardTextLengths = cards.map(card => card.textLength);
  return {
    available: true,
    source: options.source || 'cards',
    rendererVersion: CARD_METRIC_RENDERER_VERSION,
    threshold,
    renderedCardCount,
    longProof,
    longProofReviewRequired: longProof,
    repeatedConclusionCandidates: repeatedConclusionCandidates(cards),
    cards,
    cardTextLengths,
    totalTextLength: cardTextLengths.reduce((sum, length) => sum + length, 0),
    reason: longProof
      ? `实际渲染 ${renderedCardCount} 张卡，超过 ${threshold} 张；长证明待人工审核，数学有效性判定不变。`
      : `实际渲染 ${renderedCardCount} 张卡，不超过 ${threshold} 张。`,
    renderError: null,
  };
}

// Reuse the audit/worker proofText when it exposes the writer's one-line-per-
// card format. Legacy v1 text can collapse or expand rendered cases, so only
// that case (or an unstructured v2 custom writer) renders HTML once.
function measureRenderedCards(proof, options = {}) {
  if (!proof || typeof proof !== 'object') {
    return unavailableCardMetric('没有可用证明，未测量实际渲染卡片');
  }
  if (typeof options.proofText === 'string') {
    const fromText = cardsFromProofText(options.proofText);
    if (fromText && fromText.length) {
      return evaluateRenderedCards(fromText, {
        source: 'proof-text',
        threshold: options.threshold,
      });
    }
  }
  let html = typeof options.html === 'string' ? options.html : null;
  let renderError = null;
  if (html == null) {
    try {
      html = P.renderProofHtml(proof, options.input);
    } catch (error) {
      renderError = error && error.message ? error.message : String(error);
    }
  }
  if (renderError !== null) {
    return unavailableCardMetric('公共 HTML 写出器失败，无法核对实际渲染卡片', renderError);
  }
  const fromHtml = cardsFromHtml(html);
  if (!fromHtml.length) {
    return unavailableCardMetric('公共 HTML 输出中没有找到实际证明卡');
  }
  return evaluateRenderedCards(fromHtml, {
    source: 'html',
    threshold: options.threshold,
  });
}

function certificateDigest(proof) {
  try {
    return crypto.createHash('sha256').update(JSON.stringify(proof)).digest('hex');
  } catch (_) {
    return null;
  }
}

function cachedCardMetric(check, proof) {
  if (!check || typeof check !== 'object' || !check.cardMetric ||
      !check.cardMetricProofDigest || check.cardMetric.available !== true) return null;
  if (check.cardMetric.rendererVersion !== CARD_METRIC_RENDERER_VERSION) return null;
  if (check.cardMetricProofDigest !== certificateDigest(proof)) return null;
  const source = check.cardMetric.source;
  const cards = Array.isArray(check.cardMetric.cards) ? check.cardMetric.cards : [];
  if (!cards.length) return null;
  return evaluateRenderedCards(cards, { source });
}

function cardMetricFields(metric) {
  const value = metric || unavailableCardMetric();
  return {
    cardMetric: value,
    renderedCardCount: value.renderedCardCount,
    longProof: value.longProof === true,
    longProofReviewRequired: value.longProofReviewRequired === true,
    longProofCardThreshold: value.threshold,
    repeatedConclusionCandidates: value.repeatedConclusionCandidates,
    cardTextLengths: value.cardTextLengths,
  };
}

function finalizeWithCardMetric(result, metric) {
  const longProof = !!(metric && metric.available && metric.longProofReviewRequired);
  return {
    ...result,
    ...cardMetricFields(metric),
    needsHumanReview: result.needsHumanReview === true || longProof,
    flags: uniq([
      ...(Array.isArray(result.flags) ? result.flags : []),
      ...(longProof ? ['long-proof-human-review-required'] : []),
    ]),
  };
}

function makeEmpty(classification, reason, flags = []) {
  const metric = unavailableCardMetric(reason);
  return {
    reason,
    usedOperators: [],
    unmet: [],
    assumptions: [],
    needsHumanReview: classification === Classification.UNREVIEWED ||
      classification === Classification.VERIFIED_SIMPLE_CANDIDATE,
    verified: false,
    classification,
    flags: uniq(flags),
    proofText: '',
    ...cardMetricFields(metric),
  };
}

function normalizeRows(rows) {
  if (Array.isArray(rows)) return rows.map(String);
  if (typeof rows === 'string') return rows.trim().split(/\r?\n/);
  return [];
}

function cellLabel(N, cell) {
  if (!Number.isInteger(N) || N <= 0 || !Number.isInteger(cell) || cell < 0) return String(cell);
  return `(${Math.floor(cell / N) + 1},${cell % N + 1})`;
}

function clueKey(clue) {
  return `${clue.cell}:${clue.value}`;
}

function sameStringList(a, b) {
  if (a.length !== b.length) return false;
  return a.every((value, index) => value === b[index]);
}

function extractProof(result) {
  if (!result || typeof result !== 'object') return { proof: null, ok: false, error: '', check: null };
  if (result.proof && typeof result.proof === 'object') {
    return {
      proof: result.proof,
      ok: result.ok !== false,
      error: typeof result.error === 'string' ? result.error : '',
      check: result.check && typeof result.check === 'object' ? result.check : null,
    };
  }
  if (result.root && typeof result.root === 'object') {
    return { proof: result, ok: true, error: '', check: result.check && typeof result.check === 'object' ? result.check : null };
  }
  return {
    proof: null,
    ok: result.ok === true,
    error: typeof result.error === 'string' ? result.error : '',
    check: result.check && typeof result.check === 'object' ? result.check : null,
  };
}

function inspectEvidence(input) {
  const evidence = Array.isArray(input && input.evidence) ? input.evidence : [];
  const clueKeys = new Set();
  const kinds = new Set();
  const totals = new Set();
  let crossReach = null;
  let coloring = null;

  for (const item of evidence) {
    if (!item || typeof item !== 'object' || typeof item.kind !== 'string') continue;
    kinds.add(item.kind);
    if (item.kind === 'clue' && Number.isInteger(item.cell) && Number.isInteger(item.value)) {
      clueKeys.add(clueKey(item));
      // IHS represents N/X as the interpretation of each selected clue,
      // rather than a separate rule candidate. Preserve that authorization.
      if (item.cross === true) {
        kinds.add('cross');
        const reach = Number.isInteger(item.reach) ? item.reach : 2;
        if (crossReach !== null && crossReach !== reach) crossReach = NaN;
        else crossReach = reach;
      }
      if (item.cancellation === true) {
        kinds.add('cancellation');
        const currentColoring = item.coloring || 'checker';
        if (coloring !== null && coloring !== currentColoring) coloring = '__conflicting__';
        else coloring = currentColoring;
      }
      for(const key of ['p','e'])if(item[key]===true)kinds.add(key);
    } else if (item.kind === 'total' && Number.isInteger(item.value)) {
      totals.add(item.value);
    } else if (item.kind === 'cross' && Number.isInteger(item.reach)) {
      crossReach = item.reach;
    } else if (item.kind === 'cancellation' && typeof item.coloring === 'string') {
      coloring = item.coloring;
    }
  }

  return { clueKeys, kinds, totals, crossReach, coloring };
}

function checkEvidenceBoundary(input, proof) {
  const violations = [];
  const evidence = inspectEvidence(input);
  if (Number.isNaN(evidence.crossReach)) violations.push('输入 evidence 含冲突的十字范围');
  if (evidence.coloring === '__conflicting__') violations.push('输入 evidence 含冲突的相消着色');
  const N = Number.isInteger(input && input.N) ? input.N : normalizeRows(input && input.rows).length;

  if (proof.N !== N) violations.push(`棋盘尺寸不符（证明 ${proof.N}，输入 ${N}）`);
  const inputRows = normalizeRows(input && input.rows);
  const proofRows = normalizeRows(proof.rows);
  if (!sameStringList(inputRows, proofRows)) violations.push('证明盘面行与输入不一致');

  const inputTarget = input && input.target;
  const proofTarget = proof && proof.target;
  if (!inputTarget || !proofTarget ||
      inputTarget.cell !== proofTarget.cell || inputTarget.value !== proofTarget.value) {
    violations.push('证明目标与输入目标不一致');
  }

  const localInput=LocalClueRules.isLocalInput(input),localProof=LocalClueRules.isLocalProof(proof);
  if(localInput||localProof){
    if(localInput!==localProof)violations.push('输入与证明的逐线索规则身份不一致');
    else try{
      const expected=LocalClueRules.compileLocalEvidence(input);
      const actual=LocalClueRules.compileLocalProofMetadata(proof);
      if(!LocalClueRules.sameCanonical(expected.evidence,actual.evidence)||
          (expected.domino===true)!==(actual.domino===true))
        violations.push('证明的全局 [D] 授权或最小 evidence 与输入不一致');
      if(!LocalClueRules.sameCanonical(expected.clues,actual.clues))
        violations.push('证明使用的逐线索规则、读数或来源与原始 evidence 不一致');
      if(!sameStringList(expected.rows,actual.rows)||!LocalClueRules.sameCanonical(expected.factsArray,actual.factsArray))
        violations.push('逐线索证明的已知盘面事实与输入不一致');
    }catch(error){violations.push(error.message||String(error));}
    return {violations,evidence};
  }

  const proofClues = Array.isArray(proof.clues) ? proof.clues : [];
  const proofClueKeys = new Set();
  let proofUsesCrossClue = false;
  for (const clue of proofClues) {
    if (!clue || !Number.isInteger(clue.cell) || !Number.isInteger(clue.value)) {
      violations.push('证明线索格式无效');
      continue;
    }
    proofClueKeys.add(clueKey(clue));
    if (clue.cross === true) {
      proofUsesCrossClue = true;
      if (evidence.crossReach !== null) {
        const actualReach = Number.isInteger(clue.reach) ? clue.reach :
          (Number.isInteger(proof.reach) ? proof.reach : 2);
        if (actualReach !== evidence.crossReach) {
          violations.push(`线索 ${cellLabel(N, clue.cell)} 的 cross.reach=${actualReach} 与 evidence 的 ${evidence.crossReach} 不符`);
        }
      }
    }
  }
  const missing = [...evidence.clueKeys].filter(key => !proofClueKeys.has(key));
  const extra = [...proofClueKeys].filter(key => !evidence.clueKeys.has(key));
  if (missing.length || extra.length) {
    const describe = keys => keys.map(key => {
      const [cell, value] = key.split(':').map(Number);
      return `${cellLabel(N, cell)}=${value}`;
    }).join('、');
    const detail = [];
    if (missing.length) detail.push(`漏用证据线索 ${describe(missing)}`);
    if (extra.length) detail.push(`引入证据外线索 ${describe(extra)}`);
    violations.push(detail.join('；'));
  }

  if (evidence.totals.size > 1) violations.push('输入 evidence 含多个冲突总雷数');
  const evidenceTotal = evidence.totals.size === 1 ? [...evidence.totals][0] : null;
  if (proof.total != null) {
    if (evidenceTotal === null) violations.push(`证明使用了 evidence 外的总雷数 ${proof.total}`);
    else if (proof.total !== evidenceTotal) {
      violations.push(`证明总雷数 ${proof.total} 不等于 evidence 内的 ${evidenceTotal}`);
    }
  }

  for (const rule of EVIDENCE_RULES) {
    if (proof[rule] === true && !evidence.kinds.has(rule)) {
      violations.push(`启用了 evidence 未允许的规则 ${rule}`);
    }
  }
  if (proofUsesCrossClue && !evidence.kinds.has('cross')) {
    violations.push('线索十字读数不在 evidence 的 cross 规则内');
  }
  if (proof.cross === true && evidence.crossReach !== null) {
    const actualReach = Number.isInteger(proof.reach) ? proof.reach : 2;
    if (actualReach !== evidence.crossReach) {
      violations.push(`cross.reach=${actualReach} 与 evidence 的 ${evidence.crossReach} 不符`);
    }
  }
  if (proof.cancellation === true && evidence.coloring !== null &&
      proof.coloring !== evidence.coloring) {
    violations.push(`相消着色 ${proof.coloring || 'checker'} 与 evidence 的 ${evidence.coloring} 不符`);
  }

  // These flags interpret selected clues; they do not introduce extra clues.
  for (const mode of READING_MODES) {
    if (proof[mode] === true && (!input || input[mode] !== true) &&
        !(['p','e'].includes(mode)&&evidence.kinds.has(mode))) {
      violations.push(`证明启用了输入未设置的读数模式 ${mode}`);
    }
  }
  for(const mode of ['p','e']){
    if(evidence.kinds.has(mode)&&proof[mode]!==true)
      violations.push(`证明没有按 evidence 的 ${mode} 读法解释数字`);
  }

  return { violations, evidence };
}

function factKey(ref) {
  if (!ref || ref.id === undefined) return null;
  return JSON.stringify([ref.kind || 'prop', ref.scope === undefined ? null : ref.scope, ref.id]);
}

function assumptionRecord(assumption, scope, source) {
  if (!assumption || typeof assumption !== 'object') return null;
  if (assumption.kind === 'cell') {
    return {
      kind: 'cell', cell: assumption.cell, val: assumption.val,
      scope, source,
    };
  }
  const body = assumption.bound || assumption.content || assumption;
  if (assumption.kind === 'count' || assumption.kind === 'bound' ||
      Array.isArray(body.cells)) {
    return {
      kind: assumption.kind === 'count' ? 'count' : 'bound',
      cells: Array.isArray(body.cells) ? body.cells.slice() : [],
      side: body.side || 'exact',
      value: body.value,
      scope, source,
    };
  }
  return {
    kind: String(assumption.kind || 'unknown'),
    scope, source,
  };
}

function indexTrace(trace) {
  const nodes = [];
  const entries = [];
  let order = 0;

  function addNode(node, parentId, relation) {
    const info = {
      id: nodes.length,
      trace: node || {},
      parentId,
      relation,
      entries: [],
      childNodeIds: [],
    };
    nodes.push(info);

    for (const entry of Array.isArray(node && node.steps) ? node.steps : []) {
      const entryInfo = {
        order: order++,
        nodeId: info.id,
        entry,
        childNodeIds: [],
      };
      const step = entry && entry.step ? entry.step : {};
      const childRelation = step.kind === 'lemma' ? 'lemma-refutation' : 'case-or-refutation';
      for (const child of Array.isArray(entry && entry.children) ? entry.children : []) {
        if (child && child.trace) {
          entryInfo.childNodeIds.push(addNode(child.trace, info.id, childRelation));
        }
      }
      info.entries.push(entryInfo);
      entries.push(entryInfo);
    }

    for (const child of Array.isArray(node && node.children) ? node.children : []) {
      if (child && child.trace) {
        info.childNodeIds.push(addNode(child.trace, info.id, 'case-split'));
      }
    }
    return info.id;
  }

  addNode(trace, null, 'root');
  return { nodes, entries };
}

function selectEntries(input, proof, trace) {
  const indexed = indexTrace(trace);
  const selected = new Set();
  const activeNodes = new Set([0]);
  const direct = proof.mode === 'direct' || (proof.version !== 2 && proof.root && proof.root.direct === true);

  function activateNode(id) {
    if (activeNodes.has(id)) return;
    activeNodes.add(id);
    const node = indexed.nodes[id];
    if (!node) return;
    for (const entry of node.entries) activateEntry(entry);
    for (const childId of node.childNodeIds) activateNode(childId);
  }

  function activateEntry(entry) {
    if (selected.has(entry)) return;
    selected.add(entry);
    for (const childId of entry.childNodeIds) activateNode(childId);
  }

  const root = indexed.nodes[0];
  if (direct) {
    let used = [];
    try {
      used = Array.isArray(trace && trace.steps)
        ? directGoalSteps(trace, proof.target)
        : [];
    } catch (_) {
      used = [];
    }
    const byTraceEntry = new Map(root.entries.map(entry => [entry.entry, entry]));
    for (const traceEntry of used) {
      const entry = byTraceEntry.get(traceEntry);
      if (entry) activateEntry(entry);
    }
    // A formally closed direct goal must change the target.  Falling back to
    // all root entries only keeps malformed/unsupported trace shapes visible.
    if (!selected.size) {
      for (const entry of root.entries) activateEntry(entry);
    }
  } else {
    for (const entry of root.entries) activateEntry(entry);
  }
  for (const childId of root.childNodeIds) activateNode(childId);

  // Imported facts and explicit scoped references are real dependencies.
  // Find their producers among checked trace entries and include those too.
  const producers = new Map();
  for (const entry of indexed.entries) {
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
      const node = indexed.nodes[nodeId];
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
        if (!selected.has(producer)) {
          activateEntry(producer);
          changed = true;
        }
      }
    }
  }

  return {
    indexed,
    selectedEntries: [...selected].sort((a, b) => a.order - b.order),
    activeNodeIds: [...activeNodes].sort((a, b) => a - b),
    direct,
  };
}

function operatorRecord(entryInfo) {
  const traceEntry = entryInfo.entry || {};
  const step = traceEntry.step && typeof traceEntry.step === 'object' ? traceEntry.step : {};
  const rule = step.rule && typeof step.rule === 'object' ? step.rule : null;
  const name = step.op || (rule && rule.type) || step.kind || 'unknown';
  return { name, step, rule, traceEntry };
}

function analyzeProofText(proofText) {
  const plain = String(proofText || '')
    .replace(/<br\s*\/?>/gi, '\n')
    .replace(/<[^>]*>/g, '')
    .split('\n')
    .filter(line => !/^\s*定理[：:]/.test(line))
    .join('\n');
  const clauses = plain.split(/[。；\n]+/u).map(part => part.trim()).filter(Boolean);
  const result = {
    refutation: [],
    cases: [],
    arithmetic: [],
    enumeration: false,
  };

  let conditionalContext = 0;
  for (const clause of clauses) {
    if (/反证|反设/u.test(clause)) result.refutation.push(clause);

    const hasCondition = /(?:如果|若|假如|假设|假定|不妨|先看[^，。]{0,60}是否|令[^，。]{0,40}(?:为空|为雷)|设[^，。]{0,40}(?:为空|为雷))/u.test(clause);
    if (hasCondition) conditionalContext = Math.max(conditionalContext, 2);

    const hasImpossibility = /(?:矛盾|冲突|不成立|不可能|放不下|容纳不下|装不下|无解|违反|不能成立|无法配对|找不到(?:搭档|雷|出口)|不连通|补不满|凑不满)/u.test(clause);
    const branchLanguage = /(?:分支|这种情况|该情况|前者|后者|这一支)/u.test(clause);
    if (hasImpossibility && (conditionalContext > 0 || branchLanguage)) {
      result.refutation.push(clause);
    }

    if (/(?:分类讨论|按[^，。]{0,24}分类|逐格核对路径|(?:分(?:成)?)?(?:两|三|四|多|若干)种(?:情况|分支))/u.test(clause)) {
      result.cases.push(clause);
    }

    // Dimensions name a visible shape; they are not an arithmetic derivation.
    // Mask only an explicit shape noun, preserving any calculation beside it.
    const arithmeticClause = clause.replace(
      /\d+\s*×\s*\d+\s*(?:的)?(?=方块|格组|区域|棋盘|小盘|盘面)/gu, '几何')
      .replace(/任意\s*\d+\s*×\s*\d+\s*(?=至多|至少|不能)/gu, '任意方块');
    if (/(?:联立|代入两式|连续(?:扣减|作差)|加权(?:计数|组合))/u.test(arithmeticClause) ||
        /[0-9零一二三四五六七八九十]+\s*[−+×÷]\s*[0-9零一二三四五六七八九十]+/u.test(arithmeticClause) ||
        /=\s*[^。\n]{0,24}[−+×÷]\s*[0-9零一二三四五六七八九十]/u.test(arithmeticClause)) {
      result.arithmetic.push(clause);
    }

    if (/(?:枚举|逐个尝试|逐一尝试|所有可行布局|所有组合)/u.test(clause)) {
      result.enumeration = true;
    }
    conditionalContext = Math.max(0, conditionalContext - 1);
  }

  return result;
}

function claimsHaveImplication(traceEntry) {
  const step = traceEntry && traceEntry.step;
  if (!step || !Array.isArray(step.claims)) return false;
  return step.claims.some(claim => claim && claim.prop && claim.prop.theory === 'implication');
}

const WALL_COMPACT_PROOF_KEYS = [
  'version', 'mode', 'N', 'rows', 'facts', 'clues',
  'conn', 'outside', 'quad', 'triple', 'multi', 'domino', 'liar', 'wall',
  'cancellation', 'coloring', 'cross', 'reach', 'balance', 'p', 'e', 'snake',
  'total', 'target', 'root', 'selection', 'stats', 'verified', 'verifyErrors',
];
const WALL_COMPACT_TRACE_KEYS = [
  'scope', 'version', 'before', 'imports', 'assumptions', 'assumed',
  'steps', 'finish', 'status', 'target', 'after', 'children',
];
const WALL_COMPACT_TRACE_ENTRY_KEYS = [
  'index', 'step', 'scope', 'version', 'before', 'after', 'premises',
  'reads', 'refs', 'facts', 'provider', 'variant', 'trust', 'children',
];

function compactPlainObject(value) {
  return value !== null && typeof value === 'object' &&
    !Array.isArray(value) && Object.getPrototypeOf(value) === Object.prototype;
}

function compactOwn(value, key) {
  return Object.prototype.hasOwnProperty.call(value, key);
}

function compactExactKeys(value, keys) {
  return compactPlainObject(value) && Reflect.ownKeys(value).length === keys.length &&
    keys.every(key => compactOwn(value, key));
}

function compactAllowedKeys(value, keys) {
  return compactPlainObject(value) &&
    Reflect.ownKeys(value).every(key => typeof key === 'string' && keys.includes(key));
}

function compactEmptyArray(value) {
  return Array.isArray(value) && value.length === 0;
}

function compactState(value, n) {
  return Array.isArray(value) && value.length === n &&
    value.every(item => item === -1 || item === 0 || item === 1);
}

function compactWallStepShape(step, n) {
  if (!compactExactKeys(step, ['kind', 'rule', 'conclusions']) ||
      step.kind !== 'derive' ||
      !compactExactKeys(step.rule, ['type', 'cells']) ||
      step.rule.type !== 'wall-unit' ||
      !Array.isArray(step.rule.cells) || step.rule.cells.length !== 2 ||
      new Set(step.rule.cells).size !== 2 ||
      step.rule.cells.some(cell =>
        !Number.isInteger(cell) || cell < 0 || cell >= n) ||
      !Array.isArray(step.conclusions) || !step.conclusions.length)
    return false;
  const seen = new Set();
  for (const item of step.conclusions) {
    if (!compactExactKeys(item, ['cell', 'val']) ||
        !Number.isInteger(item.cell) || item.cell < 0 || item.cell >= n ||
        (item.val !== 0 && item.val !== 1) || seen.has(item.cell))
      return false;
    seen.add(item.cell);
  }
  return true;
}

function sameCompactWallStep(left, right, n) {
  if (!compactWallStepShape(left, n) || !compactWallStepShape(right, n) ||
      left.rule.cells.some((cell, index) => cell !== right.rule.cells[index]) ||
      left.conclusions.length !== right.conclusions.length)
    return false;
  return left.conclusions.every((item, index) =>
    item.cell === right.conclusions[index].cell &&
    item.val === right.conclusions[index].val);
}

function strictCompactWallCandidate(proof, trace, selection, records, analysis) {
  if (!analysis || analysis.mode !== 'compact-window-min-gap') return false;
  if (!compactAllowedKeys(proof, WALL_COMPACT_PROOF_KEYS) ||
      proof.version !== 1 || proof.mode !== 'direct' || proof.wall !== true ||
      !Number.isInteger(proof.N) || proof.N < 1 ||
      !compactState(proof.facts, proof.N * proof.N) ||
      !compactExactKeys(proof.target, ['cell', 'value']) ||
      !Array.isArray(proof.clues) || proof.clues.length !== 2 ||
      proof.clues.some(clue => !compactExactKeys(clue, ['cell', 'value'])) ||
      proof.verified === false || (Array.isArray(proof.verifyErrors) && proof.verifyErrors.length))
    return false;
  const root = proof.root;
  if (!compactAllowedKeys(root, ['assume', 'direct', 'steps']) ||
      !compactOwn(root, 'assume') || root.assume !== null ||
      root.direct !== true || !Array.isArray(root.steps) || root.steps.length !== 1)
    return false;
  if (!compactAllowedKeys(trace, WALL_COMPACT_TRACE_KEYS) ||
      trace.scope !== 'root' || trace.version !== 1 || trace.status !== 'proved' ||
      !compactEmptyArray(trace.imports) || !compactEmptyArray(trace.assumptions) ||
      !compactExactKeys(trace.finish, ['type']) || trace.finish.type !== 'goal' ||
      !compactExactKeys(trace.target, ['cell', 'value']) ||
      trace.target.cell !== proof.target.cell || trace.target.value !== proof.target.value ||
      !compactState(trace.before, proof.N * proof.N) ||
      !compactState(trace.assumed, proof.N * proof.N) ||
      !compactState(trace.after, proof.N * proof.N) ||
      !Array.isArray(trace.steps) || trace.steps.length !== 1 ||
      (Array.isArray(trace.children) && trace.children.length > 0))
    return false;
  const traceEntry = trace.steps[0];
  if (!compactAllowedKeys(traceEntry, WALL_COMPACT_TRACE_ENTRY_KEYS) ||
      traceEntry.index !== 0 || traceEntry.scope !== 'root' ||
      traceEntry.version !== 1 ||
      !compactEmptyArray(traceEntry.children) ||
      !sameCompactWallStep(root.steps[0], traceEntry.step, proof.N * proof.N))
    return false;
  if (!selection || selection.direct !== true ||
      !Array.isArray(selection.activeNodeIds) ||
      selection.activeNodeIds.length !== 1 || selection.activeNodeIds[0] !== 0 ||
      !Array.isArray(selection.selectedEntries) ||
      selection.selectedEntries.length !== 1 ||
      selection.selectedEntries[0].nodeId !== 0 ||
      selection.selectedEntries[0].entry !== traceEntry ||
      !Array.isArray(records) || records.length !== 1 ||
      records[0].name !== 'wall-unit' ||
      records[0].traceEntry !== traceEntry ||
      !sameCompactWallStep(root.steps[0], records[0].step, proof.N * proof.N))
    return false;
  if (!Array.isArray(analysis.conclusions) ||
      analysis.conclusions.length !== root.steps[0].conclusions.length ||
      !analysis.conclusions.every((item, index) =>
        compactExactKeys(item, ['cell', 'val']) &&
        item.cell === root.steps[0].conclusions[index].cell &&
        item.val === root.steps[0].conclusions[index].val))
    return false;
  return true;
}

const WALL_RING_OFFSETS = Object.freeze([
  [-1, -1], [-1, 0], [-1, 1], [0, 1],
  [1, 1], [1, 0], [1, -1], [0, -1],
]);

function compactWallUncutReceiverAttempt(proof, traceEntry) {
  if (!proof || proof.version !== 1 || proof.mode !== 'direct' ||
      proof.wall !== true || !Number.isInteger(proof.N) || proof.N < 1 ||
      !Array.isArray(proof.clues) || proof.clues.length !== 2)
    return false;
  const step = traceEntry && traceEntry.step;
  if (!step || step.kind !== 'derive' || step.rule?.type !== 'wall-unit' ||
      !Array.isArray(step.rule.cells) || step.rule.cells.length !== 2 ||
      new Set(step.rule.cells).size !== 2)
    return false;
  const before = traceEntry.before;
  const n = proof.N;
  if (!compactState(before, n * n)) return false;
  const rings = [];
  for (const cell of step.rule.cells) {
    if (!Number.isInteger(cell) || cell < 0 || cell >= n * n) return false;
    const row = Math.floor(cell / n);
    const col = cell % n;
    const ring = [];
    for (const [dr, dc] of WALL_RING_OFFSETS) {
      const rr = row + dr;
      const cc = col + dc;
      if (rr < 0 || rr >= n || cc < 0 || cc >= n) {
        ring.push(-1);
        continue;
      }
      const at = rr * n + cc;
      if (before[at] === 1) return false;
      ring.push(at);
    }
    rings.push(ring);
  }
  const shared = rings[0].filter(cell =>
    cell >= 0 && rings[1].includes(cell));
  for (let anchorIndex = 0; anchorIndex < 2; anchorIndex++) {
    const anchorCell = step.rule.cells[anchorIndex];
    const clue = proof.clues.find(item => item && item.cell === anchorCell);
    if (!clue || !Number.isInteger(clue.value) ||
        clue.value < 1 || clue.value > 8) continue;
    const anchorRing = rings[anchorIndex];
    const receiverRing = rings[1 - anchorIndex];
    const cut = anchorRing.findIndex(at => at < 0 || before[at] === 0);
    if (cut < 0) continue;
    const arcs = [];
    let run = 0;
    let arc = [];
    for (let stepIndex = 1; stepIndex <= 8; stepIndex++) {
      const at = anchorRing[(cut + stepIndex) % 8];
      if (at >= 0 && before[at] !== 0) {
        run++;
        arc.push(at);
      }
      else if (run) {
        arcs.push(arc);
        arc = [];
        run = 0;
      }
    }
    if (run) arcs.push(arc);
    const windows = [];
    for (const available of arcs) {
      for (let start = 0; start + clue.value <= available.length; start++)
        windows.push(available.slice(start, start + clue.value));
    }
    if (!windows.length || windows.length > 4) continue;
    for (const window of windows) {
      const after = before.slice();
      const windowSet = new Set(window);
      for (const cell of shared) after[cell] = windowSet.has(cell) ? 1 : 0;
      if (!receiverRing.some(at => at < 0 || after[at] === 0)) return true;
    }
  }
  return false;
}

function sameWallJson(left, right) {
  if (left === right) return true;
  if (typeof left !== typeof right) return false;
  if (left === null || right === null || typeof left !== 'object') return false;
  if (Array.isArray(left) !== Array.isArray(right)) return false;
  if (Array.isArray(left)) {
    if (left.length !== right.length) return false;
    return left.every((item, index) => sameWallJson(item, right[index]));
  }
  const leftKeys = Reflect.ownKeys(left);
  const rightKeys = Reflect.ownKeys(right);
  if (leftKeys.length !== rightKeys.length) return false;
  return leftKeys.every(key =>
    typeof key === 'string' &&
    Object.prototype.hasOwnProperty.call(right, key) &&
    sameWallJson(left[key], right[key]));
}

function collectDeepClaims(entries) {
  const claims = [];
  const implications = [];
  const visited = new WeakSet();
  const visit = (value, path, depth) => {
    if (depth > 20 || value === null || typeof value !== 'object') return;
    if (visited.has(value)) return;
    visited.add(value);
    if (Array.isArray(value)) {
      value.forEach((item, index) => visit(item, `${path}[${index}]`, depth + 1));
      return;
    }
    for (const key of Reflect.ownKeys(value)) {
      if (typeof key !== 'string') continue;
      const child = value[key];
      const childPath = path ? `${path}.${key}` : key;
      if (key === 'claims') {
        const items = Array.isArray(child) ? child : [child];
        for (let index = 0; index < items.length; index++) {
          const claim = items[index];
          if (claim === undefined || claim === null) continue;
          const claimPath = Array.isArray(child)
            ? `${childPath}[${index}]` : childPath;
          claims.push({ path: claimPath, claim });
          if (claim && typeof claim === 'object' &&
              claim.prop && typeof claim.prop === 'object' &&
              claim.prop.theory === 'implication')
            implications.push({ path: claimPath, claim });
          visit(claim, claimPath, depth + 1);
        }
        continue;
      }
      visit(child, childPath, depth + 1);
    }
  };
  for (const [name, value] of entries) visit(value, name, 0);
  return { claims, implications };
}

function strictWallUnitSingleStep(proof, trace, selection, records) {
  if (!proof || proof.version !== 1 || proof.mode !== 'direct' ||
      proof.wall !== true || !Number.isInteger(proof.N) || proof.N < 1)
    return false;
  const n = proof.N;
  const root = proof.root;
  if (!compactPlainObject(root) || !compactOwn(root, 'assume') ||
      root.assume !== null || root.direct !== true ||
      !Array.isArray(root.steps) || root.steps.length !== 1)
    return false;
  const rawStep = root.steps[0];
  if (!compactExactKeys(rawStep, ['kind', 'rule', 'conclusions']) ||
      rawStep.kind !== 'derive' ||
      !compactPlainObject(rawStep.rule) || rawStep.rule.type !== 'wall-unit' ||
      !Array.isArray(rawStep.rule.cells) || !rawStep.rule.cells.length ||
      rawStep.rule.cells.some(cell =>
        !Number.isInteger(cell) || cell < 0 || cell >= n * n) ||
      new Set(rawStep.rule.cells).size !== rawStep.rule.cells.length ||
      !Array.isArray(rawStep.conclusions) || !rawStep.conclusions.length)
    return false;
  if (!compactPlainObject(trace) || trace.scope !== 'root' ||
      trace.version !== 1 || trace.status !== 'proved' ||
      !compactEmptyArray(trace.imports) || !compactEmptyArray(trace.assumptions) ||
      !compactExactKeys(trace.finish, ['type']) || trace.finish.type !== 'goal' ||
      !compactState(trace.before, n * n) || !compactState(trace.assumed, n * n) ||
      !compactState(trace.after, n * n) ||
      !Array.isArray(trace.steps) || trace.steps.length !== 1 ||
      (Array.isArray(trace.children) && trace.children.length > 0))
    return false;
  const entry = trace.steps[0];
  if (!compactPlainObject(entry) || entry.index !== 0 ||
      entry.scope !== 'root' || entry.version !== 1 ||
      !compactEmptyArray(entry.children) ||
      !sameWallJson(rawStep, entry.step))
    return false;
  if (!selection || selection.direct !== true ||
      !Array.isArray(selection.activeNodeIds) ||
      selection.activeNodeIds.length !== 1 || selection.activeNodeIds[0] !== 0 ||
      !Array.isArray(selection.selectedEntries) ||
      selection.selectedEntries.length !== 1 ||
      selection.selectedEntries[0].nodeId !== 0 ||
      selection.selectedEntries[0].entry !== entry)
    return false;
  if (!Array.isArray(records) || records.length !== 1 ||
      records[0].name !== 'wall-unit' ||
      records[0].traceEntry !== entry ||
      !sameWallJson(records[0].step, entry.step))
    return false;
  return true;
}

function strictWallViewCoverage(proof, traceEntry, analysis) {
  if (!proof || !traceEntry || !traceEntry.step ||
      !analysis || typeof analysis !== 'object' || Array.isArray(analysis))
    return false;
  const step = traceEntry.step;
  if (!Array.isArray(step.rule?.cells) || !Array.isArray(step.conclusions) ||
      !step.conclusions.length || !Array.isArray(proof.clues) ||
      !proof.target || typeof proof.target !== 'object')
    return false;
  if (!Array.isArray(analysis.conclusions) ||
      analysis.conclusions.length !== step.conclusions.length)
    return false;
  const conclusive = new Set(step.conclusions.map(item =>
    item && Number.isInteger(item.cell) && (item.val === 0 || item.val === 1)
      ? `${item.cell}:${item.val}` : 'bad'));
  if (conclusive.has('bad') || conclusive.size !== step.conclusions.length)
    return false;
  if (!analysis.conclusions.every(item =>
    item && conclusive.has(`${item.cell}:${item.val}`)))
    return false;
  if (!analysis.target || analysis.target.cell !== proof.target.cell ||
      analysis.target.value !== proof.target.value)
    return false;
  if (!Array.isArray(analysis.evidence) || !analysis.evidence.length)
    return false;
  const evidenceCells = new Set();
  for (const item of analysis.evidence) {
    if (!item || item.kind !== 'clue' || !Number.isInteger(item.cell) ||
        !Number.isInteger(item.value) || evidenceCells.has(item.cell))
      return false;
    const clue = proof.clues.find(entry => entry && entry.cell === item.cell);
    if (!clue || clue.value !== item.value) return false;
    evidenceCells.add(item.cell);
  }
  if (!step.rule.cells.every(cell => evidenceCells.has(cell))) return false;
  return true;
}

function wallUnitUncutAttempt(proof, trace, records) {
  if (!proof || !Number.isInteger(proof.N) || proof.N < 1) return false;
  const entries = [];
  const seen = new Set();
  const add = entry => {
    if (!entry || seen.has(entry)) return;
    if (entry.step?.rule?.type === 'wall-unit') {
      seen.add(entry);
      entries.push(entry);
    }
  };
  if (Array.isArray(trace?.steps)) trace.steps.forEach(add);
  for (const record of records || [])
    if (record?.name === 'wall-unit') add(record.traceEntry);
  if (!entries.length) return false;
  const n = proof.N;
  for (const entry of entries) {
    const step = entry.step;
    const before = entry.before;
    if (!Array.isArray(before) || before.length !== n * n ||
        !Array.isArray(step?.rule?.cells) || !step.rule.cells.length)
      return true;
    for (const cell of step.rule.cells) {
      if (!Number.isInteger(cell) || cell < 0 || cell >= n * n) return true;
      const row = Math.floor(cell / n);
      const col = cell % n;
      let hasCut = false;
      for (const [dr, dc] of WALL_RING_OFFSETS) {
        const rr = row + dr;
        const cc = col + dc;
        if (rr < 0 || rr >= n || cc < 0 || cc >= n) {
          hasCut = true;
          break;
        }
        const at = rr * n + cc;
        if (before[at] === 0) {
          hasCut = true;
          break;
        }
      }
      if (!hasCut) return true;
    }
  }
  return false;
}

function hasArithmeticText(analysis) {
  return Array.isArray(analysis.arithmetic) && analysis.arithmetic.length > 0;
}

function auditProof(input, result) {
  const selected = extractProof(result);
  if (!selected.proof) {
    const flags = [];
    if (result && result.ok === true) {
      return makeEmpty(Classification.INVALID_PROOF, 'P.proveHint 返回成功但缺少 proof。', ['missing-proof']);
    }
    return makeEmpty(Classification.NO_PROOF, selected.error || 'P.proveHint 没有返回证明。', flags);
  }

  const proof = selected.proof;
  // Shared raw claims-container guard before any canonical clone or replay.
  // v1 derive steps cannot own claims; deep metadata claims are rejected.
  let v1WallChain = false;
  try {
    v1WallChain = Boolean(proof && typeof proof === 'object' && proof.version === 1 &&
      Array.isArray(proof.root?.steps) &&
      proof.root.steps.some(step => step && step.rule && step.rule.type === 'wall-chain'));
  } catch (_) {
    return makeEmpty(Classification.INVALID_PROOF, '证明原始结构无效', ['illegal-claims']);
  }
  if (v1WallChain) {
    try {
      UniqueIntersectionChainView.validateClaimsContainers(proof, { directChain: true });
    } catch (error) {
      return makeEmpty(Classification.INVALID_PROOF,
        '证明含未授权 claims 容器：' +
        ((error && error.message) || String(error)),
        ['illegal-claims']);
    }
  }
  if (input && typeof input === 'object' && !Array.isArray(input)) {
    try {
      UniqueIntersectionChainView.validateClaimsContainers(input, { directChain: true });
    } catch (error) {
      return makeEmpty(Classification.INVALID_PROOF,
        '原始输入含未授权 claims 容器：' +
        ((error && error.message) || String(error)),
        ['illegal-claims']);
    }
  }
  let checked;
  try {
    checked = P.verifyProof(proof);
  } catch (error) {
    return makeEmpty(Classification.INVALID_PROOF,
      `公共证明校验器异常：${error && error.message ? error.message : String(error)}`,
      ['verify-exception']);
  }
  if (!checked || checked.ok !== true) {
    const errors = checked && Array.isArray(checked.errors) ? checked.errors : ['未知校验错误'];
    return makeEmpty(Classification.INVALID_PROOF,
      `P.verifyProof 未通过：${errors.join('；')}`,
      ['formal-verification-failed']);
  }
  if (!selected.ok) {
    return makeEmpty(Classification.INVALID_PROOF,
      `P.proveHint 结果标记失败，即使证书可单独回放：${selected.error || '未给出错误信息'}`,
      ['result-not-ok']);
  }

  const boundary = checkEvidenceBoundary(input, proof);
  if (boundary.violations.length) {
    return makeEmpty(Classification.INVALID_PROOF,
      `最小证据边界未通过：${boundary.violations.join('；')}`,
      ['evidence-boundary-failed']);
  }

  let proofText = '';
  let renderError = null;
  try {
    proofText = P.renderProofText(proof, input);
  } catch (error) {
    renderError = error && error.message ? error.message : String(error);
  }
  let cardMetric = cachedCardMetric(selected.check, proof);
  if (!cardMetric) {
    cardMetric = measureRenderedCards(proof, {
      input,
      proofText: renderError === null ? proofText : null,
    });
  }
  if (renderError !== null) {
    return finalizeWithCardMetric({
      ...makeEmpty(Classification.UNREVIEWED,
        `证书回放与证据边界通过，但公共文本写出器失败，无法审核卡片：${renderError}`,
        ['formal-verified', 'evidence-boundary-verified', 'proof-text-render-failed']),
      verified: true,
    }, cardMetric);
  }

  const trace = checked.trace;
  const selection = selectEntries(input, proof, trace);
  const records = selection.selectedEntries.map(operatorRecord);
  // A projected enumeration is accepted only after the complete ProjectedView
  // itself freshly replays the raw certificate, binds the original input,
  // checks raw claims, covers every step/fact/card and renders both Text and
  // Html. The selection metadata only dispatches here; it never exempts.
  if (isProjectedWallEnumerationPresentation(proof)) {
    let shown = null;
    try { shown = completeWallProjectedEnumeration(proof, input); } catch (_) { shown = null; }
    if (!shown) {
      return finalizeWithCardMetric({
        reason: '该证明标记为投影枚举，但 ProjectedView 未完整重放并覆盖原始步骤、事实、结论、证据、卡片与原始输入；不能按少量枚举候选放行。',
        usedOperators: uniq(records.map(record => record.name)),
        unmet: [], assumptions: [], verified: true, needsHumanReview: true,
        classification: Classification.UNREVIEWED,
        flags: uniq(['formal-verified', 'evidence-boundary-verified',
          'projected-view-rejected', 'human-review-required']),
        proofText,
      }, cardMetric);
    }
    let projectedHtml = null;
    try { projectedHtml = P.renderProofHtml(proof, input); } catch (_) { projectedHtml = null; }
    if (shown.text !== proofText || shown.html !== projectedHtml) {
      return finalizeWithCardMetric({
        reason: '公共 Text/Html 写出器与 ProjectedView 的完整输出不一致；不能按少量枚举候选放行。',
        usedOperators: uniq(records.map(record => record.name)),
        unmet: [], assumptions: [], verified: true, needsHumanReview: true,
        classification: Classification.UNREVIEWED,
        flags: uniq(['formal-verified', 'evidence-boundary-verified',
          'projected-render-mismatch', 'human-review-required']),
        proofText,
      }, cardMetric);
    }
    return finalizeWithCardMetric({
      reason: 'ProjectedView 已新鲜重放公共证书并完整覆盖原始步骤、逐条事实、结论、证据、卡片与原始输入；完整列出焦点局部方案，单独记为少量枚举候选，仍需人工审核。',
      usedOperators: uniq(records.map(record => record.name)),
      unmet: [], assumptions: [], verified: true, needsHumanReview: true,
      classification: Classification.SMALL_ENUMERATION_CANDIDATE,
      flags: uniq(['formal-verified', 'evidence-boundary-verified', 'mode-direct',
        'explicit-small-enumeration', 'projected-wall-enumeration', 'human-review-required']),
      proofText,
    }, cardMetric);
  }
  const capacityRecords=new Set(records.filter(record=>
    inspectWeightedCapacity(proof,record.traceEntry.before,record.step)));
  const differenceRecords=new Set(records.filter(record=>
    WeightedDifference.inspect(proof,record.traceEntry.before,record.step)));
  // Approve only the checked relation that has a matching readable view.
  // No operator name alone exempts a proof from the evidence/text audit.
  const readableRecords=new Set();
  if(LocalClueRules.isLocalProof(proof)){
    try{
      const shown=LocalClueView.render(proof,input);
      const covered=shown?.model?.steps?.map(item=>item.entry.index);
      if(shown?.cards.length===trace.steps.length&&records.length===trace.steps.length&&
          covered?.length===trace.steps.length&&covered.every((index,i)=>index===trace.steps[i].index))
        records.forEach(record=>readableRecords.add(record));
    }catch(_){} // Unsupported local chains remain unreviewed.
  }
  if(proof.version===2&&proof.mode==='direct'&&proof.root?.direct===true&&
      trace.steps.length===1&&records.length===1&&records[0].traceEntry?.index===0){
    try{
      const shown=UniqueIntersectionChainView.renderChain(proof,trace,{input});
      const cards=Array.isArray(shown?.cards)?shown.cards:[];
      const covered=cards.flatMap(card=>Array.isArray(card.recordIndices)?card.recordIndices:[]);
      const items=Array.isArray(shown?.items)?shown.items:[];
      if(cards.length===1&&
          Array.isArray(shown.recordIndices)&&shown.recordIndices.length===1&&shown.recordIndices[0]===0&&
          covered.length===1&&covered[0]===0&&
          items.length===1&&items[0]?.entry?.index===0&&
          Array.isArray(items[0].entries)&&items[0].entries.length===1&&
          items[0].entries[0]?.index===0&&items[0].card===cards[0]&&
          shown.analysis?.cardCount===1&&shown.analysis?.inputBound===true)
        readableRecords.add(records[0]);
    }catch(_){} // Only a complete single-record [0] explanation grants this check.
  }
  if(proof.liar===true&&proof.mode==='direct'){
    try{
      const shown=LiarSourceChainView.render(proof,trace);
      const covered=shown?.cards.flatMap(card=>card.recordIndices);
      if(shown?.cards.length&&covered.length===trace.steps.length&&
          covered.every((index,i)=>index===trace.steps[i].index))
        records.forEach(record=>readableRecords.add(record));
    }catch(_){} // A failed/partial L View never grants an audit exception.
  }
  if(proof.mode==='direct'&&proof.multi===true){
    try{
      const shown=WeightedGroupBoundsView.render(proof,trace);
      const covered=shown?.cards.flatMap(card=>card.recordIndices||[]);
      if(shown?.cards.length&&records.length===trace.steps.length&&
          covered.length===trace.steps.length&&
          covered.every((index,i)=>index===trace.steps[i].index))
        records.forEach(record=>readableRecords.add(record));
    }catch(_){} // A failed/partial M View never grants an audit exception.
  }
  // These adapters accept only complete checked direct traces. A partial card
  // must never exempt an unexplained step from the readability audit.
  if(proof.mode==='direct'){
    try{
      const shown=SnakeSeparatorChainView.render(proof,trace);
      const covered=shown?.cards.flatMap(card=>card.recordIndices||[]);
      if(shown?.cards.length&&records.length===trace.steps.length&&
          covered.length===trace.steps.length&&
          covered.every((index,i)=>index===trace.steps[i].index))
        records.forEach(record=>readableRecords.add(record));
    }catch(_){} // A partial S View never grants an audit exception.
    for(const view of [PSegmentGroupsView,ConnectedRegionBoundsView,ConnectedSmallRegionView,EyeVisibleRelationView,CountRelayView,MineNeighborCoverChainView,NoMineNeighborView]){
      try{
        const shown=view.render(proof,trace);
        if(shown?.cards.length)records.forEach(record=>readableRecords.add(record));
      }catch(_){}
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
      const covered = cards.flatMap(card =>
        Array.isArray(card.recordIndices) ? card.recordIndices : []);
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
  if(proof.mode==='direct'&&proof.cancellation===true){
    try{
      // renderChain independently verifies and explains every supplied step.
      // The legacy partial N adapter does not grant this whole-proof approval.
      const shown=ColorDifferenceView.renderChain(proof,trace);
      if(shown?.cards.length)records.forEach(record=>readableRecords.add(record));
    }catch(_){}
    try{
      const shown=NZeroPairsView.render(proof,trace);
      if(shown?.cards.length)records.forEach(record=>readableRecords.add(record));
    }catch(_){}
  }
  const readableViews=[ConnReachGroupView,OutsideNeighborCoverView,DominoPartnerExclusionView,DominoKnownMineContactView];
  for(const record of records){
    for(const view of readableViews){
      if(!view.handles(record.name))continue;
      try{if(view.inspect(proof,record.traceEntry))readableRecords.add(record);}catch(_){}
    }
    if(WeightedSideComparisonView.handles(record.name)){
      try{if(WeightedSideComparisonView.inspect(proof,[record.traceEntry]))readableRecords.add(record);}catch(_){}
    }
  }
  if(proof.mode==='direct'&&proof.cancellation===true&&records.length===3&&
      records[0].name==='n.color-balance'&&records[1].name==='n.difference-upper-bound'&&records[2].name==='remainder'){
    try{
      const shown=CancellationZeroFillView.render(proof,records.map(record=>record.traceEntry));
      if(shown?.cards.length===3)records.forEach(record=>readableRecords.add(record));
    }catch(_){}
  }
  if(proof.mode==='direct'&&proof.domino===true){
    try{
      const shown=DominoPartnerExclusionChainView.render(proof,trace);
      if(shown?.cards.length)records.forEach(record=>readableRecords.add(record));
    }catch(_){}
  }
  if(proof.mode==='direct'&&proof.p===true){
    try{
      const shown=PArcSaturationView.render(proof,trace);
      if(shown?.cards.length)records.forEach(record=>readableRecords.add(record));
    }catch(_){}
  }
  if(proof.mode==='direct'&&proof.balance===true&&
      records.every(record=>!record.traceEntry.children?.length)){
    let shown=null;
    try{
      shown=BalanceSourceChainView.render(proof,trace);
      const covered=shown?.cards.flatMap(card=>card.recordIndices);
      if(shown?.cards.length&&covered.length===trace.steps.length&&
          covered.every((index,i)=>index===trace.steps[i].index))
        records.forEach(record=>readableRecords.add(record));
    }catch(_){} // A failed/partial B View never grants an audit exception.
    if(!shown?.cards.length){
      try{
        const entries=records.map(record=>record.traceEntry);
        const legacy=BalanceDifferenceFillView.render(proof,trace)||BalanceEqualLineFloorView.render(proof,trace)||BalanceParityView.render(proof,trace)||BalanceLineFillView.render(proof,entries)||BalanceCountView.render(proof,entries);
        if(legacy?.cards.length)records.forEach(record=>readableRecords.add(record));
      }catch(_){}
    }
  }
  if(proof.mode==='direct'&&proof.conn===true&&
      records.map(record=>record.name).join('|')==='source|remainder|remainder|count.conn-separator|count-fill'){
    try{
      const shown=ConnCapacityPartitionView.render(proof,records.map(record=>record.traceEntry));
      if(shown?.cards.length===3)records.forEach(record=>readableRecords.add(record));
    }catch(_){}
  }
  if (proof.mode === 'direct' && proof.cross === true) {
    try {
      const shown = CrossCountView.renderChain(proof, trace);
      if (shown?.cards.length)
        records.forEach(record => readableRecords.add(record));
    } catch (_) {}
    try {
      const shown = XOverlapTightView.render(proof, trace);
      // Unit sources can be counted directly. Mixed readings retain the
      // arithmetic review until their card explains that comparison visibly.
      if (shown?.cards.length && shown.info.sources.every(source => source.value === 1))
        records.forEach(record => readableRecords.add(record));
    } catch (_) {}
  }
  const usedOperators = uniq(records.map(record => record.name));
  const assumptions = [];
  const flags = ['formal-verified', 'evidence-boundary-verified'];
  if (proof.version === 2) flags.push('certificate-v2');
  else flags.push('certificate-v1');
  if (selection.direct) flags.push('mode-direct');
  else flags.push('mode-refutation');

  const structuralReasons = [];
  const unmet = new Set();
  if (!selection.direct) {
    structuralReasons.push('证明入口是反证');
    flags.push('root-refutation');
    unmet.add('avoidRefutation');
  }

  for (const nodeId of selection.activeNodeIds) {
    const node = selection.indexed.nodes[nodeId];
    const traceNode = node.trace || {};
    const source = nodeId === 0
      ? (selection.direct ? 'root-assumption' : 'root-refutation')
      : node.relation;
    for (const assumption of Array.isArray(traceNode.assumptions) ? traceNode.assumptions : []) {
      const record = assumptionRecord(assumption, traceNode.scope || 'root', source);
      if (record) assumptions.push(record);
    }
    if (Array.isArray(traceNode.imports) && traceNode.imports.length) {
      flags.push('imports-used');
    }
    if (traceNode.finish && traceNode.finish.type && traceNode.finish.type !== 'goal') {
      structuralReasons.push(`节点 ${traceNode.scope || 'root'} 以 ${traceNode.finish.type} 结束`);
      flags.push(`terminal-${traceNode.finish.type}`);
      unmet.add('avoidRefutation');
      if (traceNode.finish.type === 'cases-refuted') unmet.add('avoidCases');
    }
    if (Array.isArray(traceNode.children) && traceNode.children.length) {
      structuralReasons.push(`节点 ${traceNode.scope || 'root'} 逐分支反驳了 ${traceNode.children.length} 个情况`);
      flags.push('case-children');
      unmet.add('avoidCases');
      unmet.add('avoidRefutation');
    }
  }

  if (assumptions.length) {
    flags.push('assumptions-traversed');
    const rootAssumptions = assumptions.filter(item => item.source === 'root-refutation');
    if (rootAssumptions.length) unmet.add('avoidRefutation');
    const caseOrLemma = assumptions.filter(item =>
      /case|lemma/.test(item.source || ''));
    if (caseOrLemma.length) {
      unmet.add('avoidCases');
      unmet.add('avoidRefutation');
    }
    structuralReasons.push(`实际推导使用了 ${assumptions.length} 条假设`);
  }

  const textAudit = analyzeProofText(proofText);
  for (const record of records) {
    if (record.step.kind === 'lemma') {
      structuralReasons.push(`引理 ${record.name} 的反值子证明属于反证结构`);
      flags.push('lemma-refutation');
      unmet.add('avoidRefutation');
      unmet.add('avoidCases');
    }
    if (EXPLICIT_REFUTATION_OPERATORS.has(record.name)) {
      structuralReasons.push(`实际使用了显式${record.name === 'cases' ? '分类' : '反证'}算子 ${record.name}`);
      flags.push(record.name === 'cases' ? 'explicit-cases' : 'explicit-refutation');
      unmet.add('avoidRefutation');
      if (record.name === 'cases') unmet.add('avoidCases');
    }
    if (record.rule && record.rule.type === 'count-refutation') {
      structuralReasons.push('实际使用了计数反证子证明 count-refutation');
      flags.push('count-refutation');
      unmet.add('avoidRefutation');
    }
    if (EMBEDDED_REFUTATION_OPERATORS.has(record.name) && !readableRecords.has(record)) {
      flags.push(`embedded-refutation-operator:${record.name}`);
      unmet.add('avoidRefutation');
    }
  }

  const connGateUsed = records.some(record => record.name === 'conn-gate-quota' && !readableRecords.has(record));
  if (connGateUsed && (textAudit.refutation.length || /若|先看|矛盾|放不下/u.test(proofText))) {
    structuralReasons.push('conn-gate-quota 在当前卡面中用条件分支推出矛盾，需要改写成非反证直接推导');
    flags.push('positive-language-refutation');
  }
  if (textAudit.refutation.length) {
    structuralReasons.push(`卡面出现条件反设并导出矛盾/不可能：${textAudit.refutation[0].slice(0, 120)}`);
    flags.push('text-refutation-detected');
    unmet.add('avoidRefutation');
  }
  if (textAudit.cases.length) {
    structuralReasons.push(`卡面出现分类讨论：${textAudit.cases[0].slice(0, 120)}`);
    flags.push('text-cases-detected');
    unmet.add('avoidCases');
  }

  const operatorAudit = {
    arithmeticOps: [],
    unknownOps: [],
    hiddenEnumerationOps: [],
    implicationOps: [],
    attentionOps: [],
    neutralOps: [],
    removedLongPropagation: false,
  };

  for (const record of records) {
    const { name, step, rule, traceEntry } = record;
    const wallRelations = step.kind === 'derive' &&
      (name === 'wall-chain' || name === 'wall-unit') && traceEntry.before
      ? wallStepImplicationDependencies(proof, traceEntry.before, step) : [];
    const implication = IMPLICATION_OPERATORS.has(name) ||
      name.startsWith('implication.') || claimsHaveImplication(traceEntry) ||
      wallRelations.length > 0;
    if (implication) {
      operatorAudit.implicationOps.push(name);
      flags.push(`implication:${name}`);
      unmet.add('avoidImplications');
    }
    if(readableRecords.has(record)){
      flags.push('checked-readable-relation:'+name);
      continue;
    }
    if(capacityRecords.has(record)){
      flags.push('weighted-capacity-direct');
      continue;
    }
    if(differenceRecords.has(record)){
      flags.push('weighted-difference-direct');
      continue;
    }
    if (name === 'domino-local-network-fill' && !(rule && Number.isInteger(rule.focus))) {
      operatorAudit.removedLongPropagation = true;
      flags.push('domino-local-network-fill-without-focus');
      unmet.add('avoidArithmetic');
      unmet.add('avoidAttention');
      continue;
    }
    if (name === 'domino-local-network-fill') {
      operatorAudit.neutralOps.push(name);
      flags.push('domino-focused-network');
      continue;
    }
    if (HIDDEN_ENUMERATION_OPERATORS.has(name)) {
      operatorAudit.hiddenEnumerationOps.push(name);
      flags.push(`hidden-enumeration:${name}`);
      continue;
    }

    const attention =
      HIGH_ATTENTION_OPERATORS.has(name) ||
      /^bool\.outside-|^count\.outside-|^implication\.outside-/.test(name) ||
      (name === 'triple-clique-exclusion' &&
        rule && Array.isArray(rule.regions) && rule.regions.some(region => region && region.add && region.add.length)) ||
      (name === 'intersection' && step.presentation && step.presentation.type !== 'shared-capacity') ||
      (name === 'linear-bound' && rule && Array.isArray(rule.terms) && rule.terms.length > 4);
    if (attention) {
      operatorAudit.attentionOps.push(name);
      flags.push(`attention:${name}`);
      unmet.add('avoidAttention');
    }

    let arithmetic = ARITHMETIC_OPERATORS.has(name) ||
      name.startsWith('linear-') || name.startsWith('weighted-');
    if (name === 'source-cover' && rule && Array.isArray(rule.replacements) &&
        rule.replacements.some(item => !item || !item.comparison)) arithmetic = true;
    if (name === 'bool.count-combination' && step.args && Array.isArray(step.args.signs) &&
        step.args.signs.length > 2) arithmetic = true;
    if (arithmetic) {
      operatorAudit.arithmeticOps.push(name);
      flags.push(`arithmetic-operator:${name}`);
      unmet.add('avoidArithmetic');
    }

    // wall-unit is never approved by operator name; it is classified only
    // through the strict WallEnumeration coverage gate below.
    if (name === 'wall-unit') continue;
    if (SIMPLE_OPERATORS.has(name)) continue;
    if (implication || attention || arithmetic) continue;
    if (/^bool\.(?:outside|cover|count-implication|anchored-cover)/.test(name)) continue;
    operatorAudit.neutralOps.push(name);
    operatorAudit.unknownOps.push(name);
  }

  const wallUnitSteps = [
    ...(Array.isArray(proof?.root?.steps) ? proof.root.steps : []),
    ...(Array.isArray(trace?.steps)
      ? trace.steps.map(entry => entry?.step).filter(Boolean) : []),
    ...records.map(record => record && record.step).filter(Boolean),
  ];
  const wallUnitInvolved = wallUnitSteps.some(step =>
    step && (step.rule?.type === 'wall-unit' || step.op === 'wall-unit'));
  const wallClaimScan = wallUnitInvolved
    ? collectDeepClaims([
      ['proof', proof], ['trace', trace], ['selection', selection], ['records', records],
    ])
    : { claims: [], implications: [] };
  if (wallUnitInvolved && wallClaimScan.implications.length) {
    if (!operatorAudit.implicationOps.includes('wall-unit')) {
      operatorAudit.implicationOps.push('wall-unit');
      flags.push('implication:wall-unit');
    }
    unmet.add('avoidImplications');
  }
  const wallEnumeration = selection.direct && records.length === 1 &&
    records[0].name === 'wall-unit'
    ? WallEnumeration.inspect(proof, records[0].traceEntry.before, records[0].step)
    : null;
  const wallSingleStep = wallUnitInvolved
    ? strictWallUnitSingleStep(proof, trace, selection, records)
    : false;
  const wallUncut = wallUnitInvolved && wallEnumeration === null
    ? wallUnitUncutAttempt(proof, trace, records)
    : false;
  const wallViewCovered = wallEnumeration !== null &&
    strictWallViewCoverage(proof, records[0]?.traceEntry, wallEnumeration);
  const wallUnitStrictFailure = wallUnitInvolved &&
    (wallClaimScan.claims.length > 0 || !wallSingleStep || wallUncut ||
     (wallEnumeration !== null && !wallViewCovered));

  if (hasArithmeticText(textAudit)) {
    flags.push('arithmetic-text');
    unmet.add('avoidArithmetic');
  }
  if (textAudit.enumeration) {
    flags.push('text-enumeration');
  }

  if (proof.selection && Array.isArray(proof.selection.unmet)) {
    const declared = uniq(proof.selection.unmet).sort();
    const computed = [...unmet].sort();
    if (!sameStringList(declared, computed)) flags.push('selection-unmet-mismatch');
  }

  const canonicalUnmet = PREFERENCE_ORDER.filter(key => unmet.has(key));
  const common = {
    usedOperators,
    unmet: canonicalUnmet,
    assumptions,
    verified: true,
    flags: [],
    proofText,
  };
  const finish = result => finalizeWithCardMetric(result, cardMetric);

  // A removed long propagation is a definite arithmetic rejection even when
  // its card also happens to contain "若...".
  if (operatorAudit.removedLongPropagation) {
    return finish({
      ...common,
      reason: '使用无 focus 的 domino-local-network-fill 长传播卡；按标准移除或改写，不能作为简单直接证明。',
      needsHumanReview: false,
      classification: Classification.ARITHMETIC,
      flags: uniq([...flags, 'definite-reject']),
    });
  }

  if (structuralReasons.length || textAudit.refutation.length || textAudit.cases.length || connGateUsed) {
    const reason = structuralReasons.length
      ? uniq(structuralReasons).join('；')
      : (connGateUsed ? 'conn-gate-quota 依赖条件反证结论' : '实际证明含反证或分类结构');
    return finish({
      ...common,
      reason,
      needsHumanReview: false,
      classification: Classification.STRUCTURAL_REFUTATION_CASES,
      flags: uniq([...flags, 'definite-reject']),
    });
  }
  if (wallUnitInvolved &&
      (operatorAudit.implicationOps.length || operatorAudit.attentionOps.length)) {
    const parts = [];
    if (operatorAudit.implicationOps.length) {
      parts.push(`使用蕴含中间结论或蕴含算子 ${uniq(operatorAudit.implicationOps).join('、')}`);
    }
    if (operatorAudit.attentionOps.length) {
      parts.push(`引入高观察负担算子 ${uniq(operatorAudit.attentionOps).join('、')}`);
    }
    return finish({
      ...common,
      reason: `${parts.join('；')}；“简单直接”仍有一项未满足。`,
      needsHumanReview: false,
      classification: Classification.IMPLICATION_ATTENTION_UNMET,
      flags: uniq([...flags, 'definite-reject']),
    });
  }
  if (wallUnitStrictFailure) {
    const reason = wallUncut
      ? '该证明的 [W] wall-unit 步骤至少有一条线索环没有已知空或棋盘外切口，不能把未切环当线性弧，也不能仅按 wall-unit 算子名放行。'
      : wallEnumeration !== null && !wallViewCovered
        ? '该 [W] wall-unit 证明的 WallEnumeration View 未完整覆盖原始证明、公共 trace、结论与证据；不能按算子名放行。'
      : wallClaimScan.claims.length
        ? '该 [W] wall-unit 证明带有未纳入紧凑模式的 claims，或未满足严格单步原始证明/公共 trace/根步骤/选中覆盖要求；需单个 agent 审核。'
        : '该 [W] wall-unit 证明未满足严格单步原始证明/公共 trace/根步骤/选中覆盖要求；需单个 agent 审核。';
    return finish({
      ...common,
      reason,
      needsHumanReview: true,
      classification: Classification.UNREVIEWED,
      flags: uniq([...flags, 'compact-w-wall-strict-shape-required', 'human-review-required']),
    });
  }
  if (wallEnumeration && wallEnumeration.mode !== 'compact-window-min-gap' &&
      wallViewCovered && unmet.size === 0) {
    return finish({...common,classification:Classification.SMALL_ENUMERATION_CANDIDATE,
      needsHumanReview:true,flags:uniq([...flags,'explicit-small-enumeration','human-review-required']),
      reason:'卡面完整列出至多四种起始雷位，以及每种对应的全部另一线索雷位；单独记为少量枚举候选，仍需人工审核。'});
  }

  if (operatorAudit.unknownOps.length) {
    return finish({
      ...common,
      reason: `存在尚未纳入自动判断的算子/规则：${uniq(operatorAudit.unknownOps).join('、')}；需单个 agent 阅读正文。`,
      needsHumanReview: true,
      classification: Classification.UNREVIEWED,
      flags: uniq([...flags, 'unknown-operator', 'human-review-required']),
    });
  }

  if (operatorAudit.hiddenEnumerationOps.length) {
    return finish({
      ...common,
      reason: `依赖内部组计数或布局枚举算子 ${uniq(operatorAudit.hiddenEnumerationOps).join('、')}；隐藏枚举不能自动定论，需单个 agent 阅读正文。`,
      needsHumanReview: true,
      classification: Classification.UNREVIEWED,
      flags: uniq([...flags, 'hidden-numeric-enumeration', 'human-review-required']),
    });
  }

  if (operatorAudit.arithmeticOps.length || hasArithmeticText(textAudit)) {
    if (!operatorAudit.arithmeticOps.length && usedOperators.includes('clue-diff') &&
        usedOperators.every(name => SIMPLE_OPERATORS.has(name) && name !== 'bool.count-combination')) {
      return finish({
        ...common,
        reason: '基础相邻作差已给出直接证书；当前模板写成冗长算式，需要简化图文展示，不属于缺少通用性质。',
        gapCategory: 'presentation',
        needsHumanReview: true,
        classification: Classification.ARITHMETIC,
        flags: uniq([...flags, 'basic-adjacent-difference', 'presentation-gap']),
      });
    }
    const parts = [];
    if (operatorAudit.arithmeticOps.length) parts.push(`算术算子 ${uniq(operatorAudit.arithmeticOps).join('、')}`);
    if (hasArithmeticText(textAudit)) parts.push(`卡面有算式/联立表达“${textAudit.arithmetic[0].slice(0, 100)}”`);
    return finish({
      ...common,
      reason: `证明依赖${parts.join('，且')}；不符合无需列算式的简单直接标准。`,
      needsHumanReview: false,
      classification: Classification.ARITHMETIC,
      flags: uniq([...flags, 'definite-reject']),
    });
  }

  if (operatorAudit.implicationOps.length || operatorAudit.attentionOps.length) {
    const parts = [];
    if (operatorAudit.implicationOps.length) {
      parts.push(`使用蕴含中间结论或蕴含算子 ${uniq(operatorAudit.implicationOps).join('、')}`);
    }
    if (operatorAudit.attentionOps.length) {
      parts.push(`引入高观察负担算子 ${uniq(operatorAudit.attentionOps).join('、')}`);
    }
    return finish({
      ...common,
      reason: `${parts.join('；')}；“简单直接”仍有一项未满足。`,
      needsHumanReview: false,
      classification: Classification.IMPLICATION_ATTENTION_UNMET,
      flags: uniq([...flags, 'definite-reject']),
    });
  }

  if (wallEnumeration && wallEnumeration.mode === 'compact-window-min-gap') {
    if (unmet.size === 0 &&
        strictCompactWallCandidate(proof, trace, selection, records, wallEnumeration)) {
      return finish({
        ...common,
        classification: Classification.SMALL_ENUMERATION_CANDIDATE,
        needsHumanReview: true,
        flags: uniq([...flags, 'explicit-small-enumeration', 'human-review-required']),
        reason: '卡面完整列出至多四个锚窗口、每条可用弧上的全部互异长度次序与固定雷空原因，以及至多四个完整方案；单独记为少量枚举候选，仍需人工审核。',
      });
    }
    return finish({
      ...common,
      reason: '卡面属于紧凑 W 最小间距枚举，但原始证明、公共回放 trace、根步骤、完整结论或选中覆盖未满足严格单步要求；需单个 agent 审核。',
      needsHumanReview: true,
      classification: Classification.UNREVIEWED,
      flags: uniq([...flags, 'compact-w-wall-strict-shape-required', 'human-review-required']),
    });
  }

  const nonSimple = records.filter(record => !SIMPLE_OPERATORS.has(record.name)&&!capacityRecords.has(record)&&!differenceRecords.has(record)&&!readableRecords.has(record));
  const nestedChildren = records.some(record =>
    Array.isArray(record.traceEntry.children) && record.traceEntry.children.length > 0);
  if (nestedChildren || nonSimple.length || textAudit.enumeration) {
    const reasons = [];
    if (nestedChildren) reasons.push('依赖链含嵌套子证明');
    if (nonSimple.length) reasons.push(`算子 ${uniq(nonSimple.map(record => record.name)).join('、')} 尚未归入简单直接表`);
    if (textAudit.enumeration) reasons.push('卡面出现枚举或逐个尝试措辞');
    return finish({
      ...common,
      reason: `${reasons.join('；')}；需单个 agent 阅读正文。`,
      needsHumanReview: true,
      classification: Classification.UNREVIEWED,
      flags: uniq([...flags, 'human-review-required']),
    });
  }

  return finish({
    ...common,
    reason: `公共回放与最小证据边界通过，实际依赖仅含简单算子 ${usedOperators.join('、') || '（无）'}，未发现反证、分类或算式；仍需最终人工审核。`,
    needsHumanReview: true,
    classification: Classification.VERIFIED_SIMPLE_CANDIDATE,
    flags: uniq([...flags, 'simple-direct-candidate', 'human-review-required']),
  });
}

function auditSavedRecord(record, candidate) {
  if (!record || typeof record !== 'object') {
    throw new Error('无效的扫描记录');
  }
  const source = record.proverInput && typeof record.proverInput === 'object'
    ? record.proverInput
    : {
      ...(record.options || record.ruleOptions || {}),
      N: record.N,
      rows: record.rows,
      target: record.target,
      evidence: record.evidence,
    };
  const input = {
    ...source,
    rows: Array.isArray(source.rows) ? source.rows.slice() : source.rows,
    evidence: Array.isArray(source.evidence)
      ? source.evidence.map(item => ({ ...item }))
      : source.evidence,
    target: source.target && typeof source.target === 'object'
      ? { ...source.target }
      : source.target,
  };
  const chosen = candidate || record.proof || null;
  const ok = chosen && typeof chosen === 'object'
    ? (typeof chosen.ok === 'boolean' ? chosen.ok : chosen.verified !== false)
    : false;
  // Saved checks belong to the renderer that produced the original scan.
  // Certificate identity alone cannot detect a writer change, so re-measure
  // with the current writer instead of reusing a persisted card metric.
  return auditProof(input, { ok, proof: chosen, check: null });
}

module.exports = {
  auditProof,
  auditSavedRecord,
  analyzeProofText,
  evaluateRenderedCards,
  measureRenderedCards,
  unavailableCardMetric,
  certificateDigest,
  LONG_PROOF_CARD_THRESHOLD,
  CARD_METRIC_RENDERER_VERSION,
};
