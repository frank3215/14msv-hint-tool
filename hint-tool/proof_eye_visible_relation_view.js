/*
 * Writer cards for complete [E] visible-length chains.
 *
 * Every checked step must use one of these five direct primitives:
 *   eye.visible-difference              -> signed perpendicular-total difference;
 *   eye.visible-length-lower            -> positive ray lower bound;
 *   bool.eye-visible-length-prefix-safe -> safe cells from that bound;
 *   bool.eye-visible-prefix-safe        -> safe cells from one clue's rays;
 *   bool.eye-visible-end-mine           -> mines that stop one clue's rays.
 *
 * Presentation folds the relation length bound and its length-prefix
 * consumer into one readable comparison card. Every other checked step keeps
 * its own card. Public rendering accepts only a complete closed v2 direct
 * proof: the whole certificate, provided trace, every premise and every
 * conclusion are checked, and no step may be omitted from the cards.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(
      require('./proof_eye_visible_relation.js'), require('./eye_core.js'),
      require('./proof_view.js'), require('./proof_certificate.js'),
      require('./proof_eye_prefix.js'), require('./proof_eye_extreme.js'),
      require('./proof_eye_prefix_view.js'), require('./proof_eye_extreme_view.js'));
  else
    root.HintProofEyeVisibleRelationView =
      factory(root.HintProofEyeVisibleRelation, root.HintEyeCore, root.HintProofView,
        root.HintProofCertificate, root.HintProofEyePrefix, root.HintProofEyeExtreme,
        root.HintProofEyePrefixView, root.HintProofEyeExtremeView);
})(typeof self !== 'undefined' ? self : this, function (
  Relation, Eye, View, Certificate, EyePrefix, EyeExtreme, EyePrefixView, EyeExtremeView) {
  'use strict';

  const DIRECTION = ['上', '左', '下', '右'];
  const SUPPORTED_OPS = new Set([
    Relation.OP_DIFFERENCE,
    Relation.OP_LENGTH_LOWER,
    Relation.OP_PREFIX_SAFE,
    Relation.OP_UPPER,
    Relation.OP_PREFIX_POSITIVE,
    Relation.OP_UPPER_FROM_POSITIVE,
    Relation.OP_LOWER_READING,
    EyePrefix.OP_PREFIX_SAFE,
    EyeExtreme.OP_END_MINE,
  ]);
  const STATE_CHANGING = new Set(['prefix', 'eye-prefix', 'eye-end']);
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const fail = text => { throw new Error('E 可见长度关系图卡：' + text); };
  const refKey = ref => JSON.stringify([ref?.kind || 'prop', ref?.scope, ref?.id]);
  const stable = value => {
    if (value === null || typeof value !== 'object') return JSON.stringify(value);
    if (Array.isArray(value)) return '[' + value.map(stable).join(',') + ']';
    return '{' + Object.keys(value).sort()
      .map(key => JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  };
  const object = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const fields = (value, keys) => object(value) &&
    Object.keys(value).every(key => keys.includes(key));
  const empty = value => value === undefined ||
    (Array.isArray(value) && value.length === 0);
  const goal = value => fields(value, ['type']) && value.type === 'goal';
  const vector = (value, n) => Array.isArray(value) && value.length === n &&
    value.every(entry => entry === -1 || entry === 0 || entry === 1);

  function contextOf(proof) {
    const N = proof?.N;
    if (!Number.isSafeInteger(N) || N < 1 ||
        !Array.isArray(proof.rows) || proof.rows.length !== N ||
        proof.rows.some(row => typeof row !== 'string' || row.length !== N) ||
        !Array.isArray(proof.clues)) fail('缺少有效盘面或授权线索');
    return { ...proof, e: proof.e === true };
  }

  /*
   * A card render is an explanation of the whole proof, never of a selected
   * subsequence. Check the closed v2 root, replay the complete certificate,
   * compare the supplied trace when present, and require every checked step
   * to belong to the target ancestry and to one of this view's primitives.
   */
  function completeChain(proof, supplied) {
    contextOf(proof);
    const root = proof.root;
    if (proof.version !== 2 || proof.mode !== 'direct' || proof.e !== true ||
        proof.total != null ||
        !fields(root, ['scope', 'direct', 'imports', 'assumptions', 'steps', 'finish']) ||
        root.scope !== 'root' || root.direct !== true ||
        !Array.isArray(root.imports) || root.imports.length !== 0 ||
        !Array.isArray(root.assumptions) || root.assumptions.length !== 0 ||
        !goal(root.finish) ||
        !Array.isArray(root.steps) || !root.steps.length)
      fail('只接受没有假设和导入的闭合 v2 根直证');
    for (const step of root.steps) {
      if (!fields(step, ['kind', 'op', 'args', 'premises', 'claims', 'children']) ||
          step.kind !== 'operator' || !SUPPORTED_OPS.has(step.op) ||
          !object(step.args) || !Array.isArray(step.children) || step.children.length !== 0 ||
          !Array.isArray(step.premises) || !Array.isArray(step.claims) ||
          !step.claims.length)
        fail('整链含未解释、带分支或格式无效的根步骤');
    }

    const checked = Certificate.verifyProof(structuredClone(proof));
    if (!checked.ok) fail('完整公共重放失败：' + checked.errors.join('；'));
    const trace = checked.trace, n = proof.N * proof.N;
    if (!object(trace) || trace.scope !== root.scope || trace.version !== 2 ||
        trace.status !== 'proved' ||
        !Array.isArray(trace.imports) || trace.imports.length !== 0 ||
        !Array.isArray(trace.assumptions) || trace.assumptions.length !== 0 ||
        !empty(trace.children) || !goal(trace.finish) ||
        stable(trace.target) !== stable(proof.target) ||
        !vector(trace.before, n) || !vector(trace.assumed, n) ||
        !vector(trace.after, n) || !same(trace.assumed, trace.before) ||
        !Array.isArray(trace.steps) || trace.steps.length !== root.steps.length)
      fail('公共重放没有给出完整的根直证 trace');

    if (supplied !== undefined && supplied !== null) {
      let candidate;
      if (Array.isArray(supplied)) candidate = supplied;
      else if (Array.isArray(supplied.steps)) candidate = supplied;
      else if (supplied.trace) candidate = supplied.trace;
      else fail('提供的 trace 不是完整根直证记录');
      if (Array.isArray(candidate)) {
        if (stable(candidate) !== stable(trace.steps))
          fail('提供的步骤不是完整公共重放步骤');
      } else if (stable(candidate) !== stable(trace)) {
        fail('提供的 trace 缺少 scope、imports、assumptions、children 或步骤');
      }
    }

    const published = new Map();
    let before = trace.before;
    for (let index = 0; index < trace.steps.length; index++) {
      const entry = trace.steps[index], step = root.steps[index];
      if (!object(entry) || entry.index !== index || entry.scope !== root.scope ||
          entry.version !== 2 || stable(entry.step) !== stable(step) ||
          !Array.isArray(entry.children) || entry.children.length !== 0 ||
          !vector(entry.before, n) ||
          !vector(entry.after, n) || !same(entry.before, before) ||
          !Array.isArray(entry.premises) || !Array.isArray(entry.facts) ||
          entry.premises.length !== step.premises.length ||
          entry.facts.length !== step.claims.length ||
          !SUPPORTED_OPS.has(entry.step?.op))
        fail(`第 ${index + 1} 步与完整根 trace 不一一对应`);

      for (let j = 0; j < step.premises.length; j++) {
        const ref = step.premises[j], premise = entry.premises[j];
        if (stable(premise?.ref) !== stable(ref) ||
            !published.has(refKey(ref)) ||
            stable(published.get(refKey(ref)).prop) !== stable(premise.prop))
          fail(`第 ${index + 1} 步引用了不在先前链上的来源事实`);
      }

      const checkedEntry = inspectOne(proof, entry);
      if (!checkedEntry) fail(`第 ${index + 1} 步未被独立检查器接受`);
      for (const claim of step.claims) {
        const key = refKey({ kind: 'prop', scope: root.scope, id: claim.id });
        const stored = entry.facts.find(fact =>
          fact.kind === 'prop' && fact.scope === root.scope &&
          fact.id === claim.id && stable(fact.content) === stable(claim.prop));
        if (!stored || published.has(key))
          fail(`第 ${index + 1} 步发布事实与根声明不一致`);
        published.set(key, { prop: claim.prop, index });
      }
      before = entry.after;
    }
    if (!same(before, trace.after) ||
        trace.after[proof.target.cell] !== proof.target.value)
      fail('整链结束状态没有推出目标');
    const ancestors = Certificate.directGoalSteps(trace, proof.target);
    if (ancestors.length !== trace.steps.length)
      fail('整链含不参与目标推导的额外步骤');
    for (let index = 0; index < trace.steps.length; index++) {
      const entry = trace.steps[index];
      if (same(entry.before, entry.after)) continue;
      // A later step may merely read an unrelated safe cell as part of its
      // visibility window. An earlier state step still has to be load-bearing:
      // omitting its assignments must invalidate a later step or keep the
      // target unproved.
      let state = Array.from(entry.before), needed = false;
      for (let later = index + 1; later < trace.steps.length; later++) {
        const nextEntry = trace.steps[later];
        const next = state.slice();
        const changing = !same(nextEntry.before, nextEntry.after);
        let conflict = false;
        if (changing) {
          for (const claim of nextEntry.step.claims) {
            const body = claim?.prop?.body;
            if (claim?.prop?.theory !== 'bool' ||
                !Number.isSafeInteger(body?.cell) ||
                (body.val !== 0 && body.val !== 1) ||
                (next[body.cell] !== -1 && next[body.cell] !== body.val)) {
              conflict = true;
              break;
            }
            next[body.cell] = body.val;
          }
        }
        if (conflict) {
          needed = true;
          break;
        }
        let accepted = false;
        try {
          accepted = !!inspectOne(proof, {
            ...nextEntry, before: state, after: next, reads: undefined,
          });
        } catch (_) {
          accepted = false;
        }
        if (!accepted) {
          needed = true;
          break;
        }
        state = next;
      }
      if (!needed && state[proof.target.cell] !== proof.target.value)
        needed = true;
      if (!needed)
        fail(`第 ${index + 1} 步的结论未参与后续目标推导`);
    }
    return { checked, trace, entries: trace.steps };
  }

  function beforeOf(entry, N) {
    const before = entry?.before && Array.from(entry.before);
    if (!before || before.length !== N * N ||
        before.some(value => value !== -1 && value !== 0 && value !== 1))
      fail('缺少有效的重放前状态');
    return before;
  }

  function verifyState(proof, entry, before, conclusions = []) {
    const after = before.slice();
    for (const conclusion of conclusions) {
      if (!Number.isSafeInteger(conclusion.cell) ||
          (conclusion.val !== 0 && conclusion.val !== 1) ||
          (after[conclusion.cell] !== -1 && after[conclusion.cell] !== conclusion.val))
        fail('结论与重放前状态冲突');
      after[conclusion.cell] = conclusion.val;
    }
    if (!entry.after || !same(Array.from(entry.after), after))
      fail('重放后状态与检查器结论不一致');
    return after;
  }

  function inspectOne(proof, entry) {
    const ctx = contextOf(proof), N = ctx.N, before = beforeOf(entry, N);
    const snapshot = {
      st: before, facts: [], scope: entry?.scope || 'root', version: 2,
    };
    const request = {
      step: entry.step,
      claims: entry.step?.claims || [],
      premises: entry.premises || [],
    };
    const op = entry?.step?.op;
    let checked = null, kind = null;
    if (op === Relation.OP_DIFFERENCE) {
      checked = Relation.inspectDifference(ctx, snapshot, request);
      kind = 'difference';
    } else if (op === Relation.OP_LENGTH_LOWER) {
      checked = Relation.inspectLengthLower(ctx, snapshot, request);
      kind = 'length';
    } else if (op === Relation.OP_PREFIX_SAFE) {
      checked = Relation.inspectLengthPrefix(ctx, snapshot, request);
      kind = 'prefix';
    } else if (op === Relation.OP_UPPER) {
      checked = Relation.inspectLengthUpper(ctx, snapshot, request);
      kind = 'upper';
    } else if (op === Relation.OP_PREFIX_POSITIVE) {
      checked = Relation.inspectLengthPrefixPositive(ctx, snapshot, request);
      kind = 'positive';
    } else if (op === Relation.OP_UPPER_FROM_POSITIVE) {
      checked = Relation.inspectLengthUpperFromPositive(ctx, snapshot, request);
      kind = 'transfer';
    } else if (op === Relation.OP_LOWER_READING) {
      checked = Relation.inspectLengthLowerFromReading(ctx, snapshot, request);
      kind = 'lower-reading';
    } else if (op === EyePrefix.OP_PREFIX_SAFE) {
      checked = EyePrefix.check(ctx, snapshot, request);
      kind = 'eye-prefix';
    } else if (op === EyeExtreme.OP_END_MINE) {
      checked = EyeExtreme.check(ctx, snapshot, request);
      kind = 'eye-end';
    } else {
      return null;
    }
    if (!checked) fail('盘面、前提事实、上下界或声明未通过独立重算');
    if (entry.reads !== undefined && !same(entry.reads, checked.reads))
      fail('读取记录与独立重算不一致');
    const conclusions = STATE_CHANGING.has(kind)
      ? entry.step.claims.map(claim => ({ ...claim.prop.body })) : [];
    const after = verifyState(proof, entry, before, conclusions);
    return {
      kind, op, ctx, before, after, checks: checked.analysis || null,
      reads: checked.reads,
    };
  }

  function inspect(proof, entry) {
    return inspectOne(proof, entry);
  }

  function markCard(card, entry, entries) {
    const ordered = entries.slice().sort((a, b) => a.index - b.index);
    card.scope = entry.scope;
    card.role = 'derive';
    card.proof = {
      number: card.number,
      scope: entry.scope,
      role: 'derive',
      atoms: ordered.map(item => item.step.op),
      conclusions: ordered.flatMap(item =>
        (item.facts || []).map(fact =>
          ({ kind: fact.kind, scope: fact.scope, id: fact.id }))),
      premises: [...new Map(ordered.flatMap(item =>
        (item.premises || []).map(premise =>
          [refKey(premise.ref), premise.ref]))).values()],
    };
    return card;
  }

  function clueName(api, clue) { return api.clue(clue.cell); }

  function directionPair(alignment) {
    const axis = alignment.axis;
    return axis === 'row' ? { common: '同一横行', perpendicular: '上下' }
      : { common: '同一竖列', perpendicular: '左右' };
  }

  function differenceContent(api, proof, info) {
    const analysis = info.checks;
    const body = analysis.body;
    const pos = analysis.first, neg = analysis.second;
    const posName = clueName(api, pos), negName = clueName(api, neg);
    const { common, perpendicular } = directionPair(analysis.alignment);
    const axis = analysis.alignment.axis;
    const line = axis === 'row'
      ? { kind: 'row', index: Math.floor(pos.cell / proof.N) }
      : { kind: 'col', index: pos.cell % proof.N };
    const between = analysis.between;
    let title;
    if (body.value === 0)
      title = `${posName}和${negName}在${perpendicular}看见的总格数相同`;
    else if (body.value > 0)
      title = `${posName}在${perpendicular}比${negName}多看见 ${body.value} 格`;
    else
      title = `${negName}在${perpendicular}比${posName}多看见 ${-body.value} 格`;
    const lines = [
      `两条线索在${api.boardLine(line)}上，` +
      (between.length
        ? `它们之间的${api.group(between)}都已知为空。`
        : '它们紧挨着，中间没有格子。'),
      `沿这条${common}从任一条线索望出去，两条线索看到的都是这同一段安全格去掉自己，` +
      '所以这条线上的格数相同；两个数字自身也都各算一格。',
    ];
    if (body.value > 0) {
      lines.push(`${posName}的读数比${negName}大 ${body.value}。公共线上的格数相同，` +
        `这 ${body.value} 格只能来自${perpendicular}。`);
    } else if (body.value < 0) {
      lines.push(`${negName}的读数比${posName}大 ${-body.value}。公共线上的格数相同，` +
        `这 ${-body.value} 格只能来自${perpendicular}。`);
    } else {
      lines.push(`${posName}和${negName}的读数相同，公共线上的格数也相同，所以它们在${perpendicular}` +
        '看到的总格数仍相同。');
    }
    lines.push(`这条方向关系见${api.wiki('e-visible-difference', '同一安全线上的两条线索')}。`);
    return { title, text: lines };
  }

  function intervalFor(info, ray) {
    return info.intervals.find(item =>
      same(item.ray.clue, ray.clue) && item.ray.direction === ray.direction);
  }

  function relationDirectionText(analysis) {
    const axis = analysis.alignment.axis;
    return axis === 'row' ? '上下' : '左右';
  }

  function differenceStatement(body, posName, negName, perpendicular) {
    if (body.side === 'exact') {
      if (body.value === 0)
        return `${posName}和${negName}在${perpendicular}看见的总格数相同`;
      return body.value > 0
        ? `${posName}在${perpendicular}比${negName}多看见 ${body.value} 格`
        : `${negName}在${perpendicular}比${posName}多看见 ${-body.value} 格`;
    }
    if (body.side === 'min') {
      return body.value >= 0
        ? `${posName}在${perpendicular}看见的总格数至少比${negName}多 ${body.value} 格`
        : `${negName}在${perpendicular}比${posName}至多多看见 ${-body.value} 格`;
    }
    return body.value >= 0
      ? `${posName}在${perpendicular}比${negName}至多多看见 ${body.value} 格`
      : `${negName}在${perpendicular}看见的总格数至少比${posName}多 ${-body.value} 格`;
  }

  function targetClueOfLength(analysis) {
    return analysis.claimed.ray.clue;
  }

  function atMostDifference(left, right, value) {
    if (value > 0) return `${left}最多比${right}多 ${value} 格`;
    if (value === 0) return `${left}至多和${right}一样多`;
    return `${left}至少比${right}少 ${-value} 格`;
  }

  function atLeastDifference(left, right, value) {
    if (value > 0) return `${left}至少比${right}多 ${value} 格`;
    if (value === 0) return `${left}至少和${right}一样多`;
    return `${left}最多比${right}少 ${-value} 格`;
  }

  function totalRelation(target, opponent, value, exact) {
    if (exact) {
      if (value > 0) return `${target}比${opponent}多 ${value} 格`;
      if (value === 0) return `${target}和${opponent}一样多`;
      return `${target}比${opponent}少 ${-value} 格`;
    }
    if (value > 0) return `${target}至少比${opponent}多 ${value} 格`;
    if (value === 0) return `${target}至少和${opponent}一样多`;
    return `${target}最多比${opponent}少 ${-value} 格`;
  }

  function describeLength(api, proof, info) {
    const analysis = info.checks;
    const relation = analysis.relation;
    const body = relation.body;
    const target = analysis.claimed.ray;
    const targetName = clueName(api, target.clue);
    const targetIsPositive = body.positive.some(ray =>
      same(ray.clue, target.clue) && ray.direction === target.direction);
    const allowedSides = targetIsPositive ? ['exact', 'min'] : ['exact', 'max'];
    if (!allowedSides.includes(body.side) ||
        !Number.isSafeInteger(analysis.claimed.value) ||
        analysis.claimed.value <= 0 ||
        !Number.isSafeInteger(analysis.rawLower) || analysis.rawLower <= 0)
      fail('该步无法写成直接的逐方向比较');

    const positiveOther = body.positive.find(ray =>
      !(same(ray.clue, target.clue) && ray.direction === target.direction));
    const negativeOther = body.negative.find(ray =>
      !(same(ray.clue, target.clue) && ray.direction === target.direction));
    const opponent = targetIsPositive ? relation.negativeClue : relation.positiveClue;
    const opponentRays = targetIsPositive ? body.negative : body.positive;
    const ownOther = targetIsPositive ? positiveOther : negativeOther;
    const opponentBounds = opponentRays.map(ray => intervalFor(analysis, ray));
    const ownOtherBound = intervalFor(analysis, ownOther);
    const opponentOther = opponentRays.find(ray =>
      ray.direction === ownOther?.direction);
    const opponentTarget = opponentRays.find(ray =>
      ray.direction === target.direction);
    const opponentOtherBound = opponentOther ? intervalFor(analysis, opponentOther) : null;
    const opponentTargetBound = opponentTarget ? intervalFor(analysis, opponentTarget) : null;
    if (opponentBounds.some(bound => !bound) || !ownOtherBound ||
        !opponentOtherBound || !opponentTargetBound)
      fail('该步缺少逐方向的可见格数');

    const opponentName = clueName(api, opponent);
    const ownOtherUpper = ownOtherBound.upper;
    const opponentOtherLower = opponentOtherBound.lower;
    const opponentTargetLower = opponentTargetBound.lower;
    const favor = targetIsPositive ? body.value : -body.value;
    const otherDifferenceUpper = ownOtherUpper - opponentOtherLower;
    const targetDifferenceLower = favor - otherDifferenceUpper;
    if (!Number.isSafeInteger(otherDifferenceUpper) ||
        !Number.isSafeInteger(targetDifferenceLower) ||
        opponentTargetLower + targetDifferenceLower !== analysis.rawLower ||
        analysis.lower !== Math.max(0, analysis.rawLower))
      fail('该步无法写成两条方向之间的朴素比较');

    const otherDir = DIRECTION[ownOther.direction];
    const targetDir = DIRECTION[target.direction];
    const otherComparison = atMostDifference(
      targetName, opponentName, otherDifferenceUpper);
    const targetComparison = atLeastDifference(
      targetName, opponentName, targetDifferenceLower);
    const totalComparison = totalRelation(
      targetName, opponentName, favor, body.side === 'exact');
    const lines = [
      `只看${otherDir}方：${targetName}最多看见 ${ownOtherUpper} 格，` +
      `${opponentName}至少看见 ${opponentOtherLower} 格，所以` +
      `${otherDir}方${otherComparison}。`,
      `前面的比较表明：两边合计，${totalComparison}。`,
    ];
    if (otherDifferenceUpper >= 0 && favor > otherDifferenceUpper &&
        targetDifferenceLower > 0) {
      const totalExtra = body.side === 'exact'
        ? `多 ${favor} 格` : `至少多 ${favor} 格`;
      lines.push(
        `${otherDir}方${otherComparison}，合计却${totalExtra}，` +
        `其余至少 ${targetDifferenceLower} 格只能在${targetDir}方，` +
        `所以${targetDir}方${targetComparison}。`);
    } else {
      lines.push(
        `两边合计的差等于${otherDir}方和${targetDir}方两边的差相加：` +
        `${otherDir}方${otherComparison}，两边合计${totalComparison}，` +
        `所以${targetDir}方${targetComparison}。`);
    }
    lines.push(
      `${opponentName}在${targetDir}方至少看见 ${opponentTargetLower} 格，` +
      `而${targetDir}方${targetComparison}，` +
      `所以${targetName}在${targetDir}方至少看见 ${analysis.rawLower} 格。`,
    );
    const prefixLength = analysis.claimed.value;
    lines.push(prefixLength === 1
      ? `既然能看见至少 ${analysis.rawLower} 格，${targetDir}方紧邻线索的一格` +
        '就在第一颗雷或盘边之前，是可见的安全空格。'
      : `既然能看见至少 ${analysis.rawLower} 格，${targetDir}方最前面的 ` +
        `${prefixLength} 格都在第一颗雷或盘边之前，是连续可见的安全空格。`);
    lines.push(
      `方向上至少看见的格为什么必须为空，见` +
      `${api.wiki('e-visible-length-prefix', '至少看见的前几格为何为空')}。`);
    return { title: '', text: lines };
  }

  function differenceCard(proof, entry, info, options, writer) {
    const rendered = writer.card({
      number: options.number,
      before: info.before,
      conclusions: [],
      css: 'peye-visible-difference-card',
      describe: api => differenceContent(api, proof, info),
    });
    if (!same(rendered.after, info.after))
      fail('关系图卡的盘面状态与重放不一致');
    return markCard(rendered, entry, [entry]);
  }

  function combinedLengthCard(proof, prefixInfo, lengthInfos, options, writer) {
    const conclusions = prefixInfo.entry.step.claims.map(claim => ({ ...claim.prop.body }));
    const targetCells = conclusions.map(item => item.cell).sort((a, b) => a - b);
    const target = targetCells.includes(proof.target.cell) ? proof.target.cell : targetCells[0];
    const rendered = writer.card({
      number: options.number,
      before: prefixInfo.inspected.before,
      conclusions,
      css: 'peye-visible-length-card',
      reserved: targetCells.length > 1 ? [{ cells: targetCells, color: 'blue' }] : [],
      describe: api => {
        const lines = [
          '[E] 数字格自己算 1 格；沿上、左、下、右只数遇到第一颗雷之前的连续空格。',
        ];
        for (const lengthInfo of lengthInfos)
          lines.push(...describeLength(api, proof, lengthInfo.inspected).text);
        const name = targetCells.length === 1 ? api.letter(target) : api.group(targetCells);
        lines.push(targetCells.length === 1 ? `${name}为空。` : '这些格全空。');
        return {
          title: targetCells.length === 1 ? `${name}为空` : `${name}全为空`,
          text: lines,
        };
      },
    });
    for (const cell of targetCells) rendered.opts.regionColors.set(cell, 'blue');
    if (!same(rendered.after, prefixInfo.inspected.after))
      fail('长度前缀图卡的盘面状态与重放不一致');
    return markCard(rendered, prefixInfo.entry,
      [...lengthInfos.map(item => item.entry), prefixInfo.entry]);
  }

  function standaloneLengthCard(proof, entry, info, options, writer) {
    const analysis = info.checks;
    const rendered = writer.card({
      number: options.number,
      before: info.before,
      conclusions: [],
      css: 'peye-visible-length-card',
      describe: api => {
        const described = describeLength(api, proof, info);
        return {
          title: `${clueName(api, targetClueOfLength(analysis))}的` +
            `${DIRECTION[analysis.claimed.ray.direction]}方至少看见 ` +
            `${analysis.claimed.value} 格`,
          text: described.text,
        };
      },
    });
    if (!same(rendered.after, info.after))
      fail('长度事实图卡的盘面状态与重放不一致');
    return markCard(rendered, entry, [entry]);
  }

  function readingUpperText(api, proof, analysis) {
    const clue = analysis.clue;
    const direction = analysis.direction;
    const rays = Eye.rays(proof.N, clue.cell);
    const total = clue.value - 1;
    const zeros = [], seen = [];
    for (let i = 0; i < 4; i++) {
      if (i === direction) continue;
      const low = analysis.lowerBounds[i];
      if (low > 0) seen.push(`${DIRECTION[i]}方紧接数字的 ${low} 格已知为空`);
      else if (rays[i].length === 0) zeros.push('向' + DIRECTION[i]);
    }
    let line = `${api.clue(clue.cell)}的读数是 ${clue.value}，包含线索格自己 1 格，所以四条射线上总共只能再看见 ${total} 格。`;
    if (zeros.length) line += `${zeros.join('、')}没有格子；`;
    if (seen.length) line += `${seen.join('；')}；`;
    const otherLower = analysis.lowerBounds.reduce((sum, value, i) =>
      i === direction ? sum : sum + value, 0);
    const bound = analysis.maxValue ?? analysis.claimed.value;
    if (otherLower > 0)
      line += `其他方向已经至少看见 ${otherLower} 格，所以向${DIRECTION[direction]}最多只能看见 ${bound} 格。`;
    else
      line += `所以向${DIRECTION[direction]}最多只能看见 ${bound} 格。`;
    return line;
  }

  function combinedUpperPositiveCard(proof, positiveInfo, upperInfos, options, writer) {
    const analysis = positiveInfo.inspected.checks;
    const upper = upperInfos[0]?.inspected?.checks || null;
    const prefixOrder = analysis.ray.slice(0, analysis.maxValue + 1);
    const nonSafeSet = new Set(analysis.nonSafe);
    const rendered = writer.card({
      number: options.number,
      before: positiveInfo.inspected.before,
      conclusions: [],
      css: 'peye-visible-length-card',
      reserved: [{ cells: analysis.prefixCells.slice(), color: 'blue' }],
      describe: api => {
        const names = prefixOrder.map(cell => nonSafeSet.has(cell) ? api.letter(cell) :
          (proof.clues.some(item => item.cell === cell) ? api.clue(cell) : '已知空格'));
        const nonSafeNames = prefixOrder.filter(cell => nonSafeSet.has(cell))
          .map(cell => api.letter(cell));
        const knownSafeNames = prefixOrder.filter(cell => !nonSafeSet.has(cell))
          .map(cell => proof.clues.some(item => item.cell === cell) ? api.clue(cell) : '已知空格');
        const region = api.group(analysis.prefixCells);
        const clueName = api.clue(analysis.clue.cell);
        const dirPhrase = '向' + DIRECTION[analysis.direction];
        const title = nonSafeNames.length === 1 ? `${nonSafeNames[0]}是雷` :
          `${nonSafeNames.join('、')} 中至少有一颗雷`;
        const lines = ['[E] 数字格自己算 1 格；沿上、左、下、右只数遇到第一颗雷之前的连续空格。'];
        if (upper) lines.push(readingUpperText(api, proof, {
          ...upper, maxValue: analysis.maxValue,
        }));
        else lines.push(`${clueName}的读数是 ${analysis.clue.value}，包含线索格自己 1 格；${dirPhrase}最多只能看见 ${analysis.maxValue} 格。`);
        let line = `${dirPhrase}这条射线最前面的 ${prefixOrder.length} 格是${region}（${names.join('、')}）；最多看见 ${analysis.maxValue} 格，说明视线不能越过这 ${prefixOrder.length} 格。`;
        if (knownSafeNames.length)
          line += `其中${knownSafeNames.join('、')}是已知安全格，不是雷，所以 ${nonSafeNames.join('、')} 中至少有一颗雷。`;
        else line += `所以 ${nonSafeNames.join('、')} 中至少有一颗雷。`;
        lines.push(line);
        lines.push(`这条规律见${api.wiki('e-visible-length-prefix-positive', '最多看见的格数与前面的雷')}。`);
        return { title, text: lines };
      },
    });
    if (!same(rendered.after, positiveInfo.inspected.after))
      fail('正格组图卡的盘面状态与重放不一致');
    return markCard(rendered, positiveInfo.entry,
      [positiveInfo.entry, ...upperInfos.map(item => item.entry)]);
  }

  function standaloneUpperCard(proof, entry, info, options, writer) {
    const analysis = info.checks;
    const rendered = writer.card({
      number: options.number,
      before: info.before,
      conclusions: [],
      css: 'peye-visible-length-card',
      describe: api => {
        const clueName = api.clue(analysis.clue.cell);
        const lines = ['[E] 数字格自己算 1 格；沿上、左、下、右只数遇到第一颗雷之前的连续空格。',
          readingUpperText(api, proof, analysis)];
        lines.push(`这条规律见${api.wiki('e-visible-length-reading-bounds', '读数与其他方向的可见格数')}。`);
        return {
          title: `${clueName}向${DIRECTION[analysis.direction]}最多只能看见 ${analysis.claimed.value} 格`,
          text: lines,
        };
      },
    });
    if (!same(rendered.after, info.after)) fail('单线索上界图卡的盘面状态与重放不一致');
    return markCard(rendered, entry, [entry]);
  }

  function standalonePositiveCard(proof, entry, info, options, writer) {
    const analysis = info.checks;
    const rendered = writer.card({
      number: options.number,
      before: info.before,
      conclusions: [],
      css: 'peye-visible-length-card',
      reserved: [{ cells: analysis.prefixCells.slice(), color: 'blue' }],
      describe: api => {
        const nonSafeSet = new Set(analysis.nonSafe);
        const prefixOrder = analysis.ray.slice(0, analysis.maxValue + 1);
        const names = prefixOrder.map(cell => nonSafeSet.has(cell) ? api.letter(cell) :
          (proof.clues.some(item => item.cell === cell) ? api.clue(cell) : '已知空格'));
        const nonSafeNames = prefixOrder.filter(cell => nonSafeSet.has(cell))
          .map(cell => api.letter(cell));
        const knownSafeNames = prefixOrder.filter(cell => !nonSafeSet.has(cell))
          .map(cell => proof.clues.some(item => item.cell === cell) ? api.clue(cell) : '已知空格');
        const region = api.group(analysis.prefixCells);
        const dirPhrase = '向' + DIRECTION[analysis.direction];
        const title = nonSafeNames.length === 1 ? `${nonSafeNames[0]}是雷` :
          `${nonSafeNames.join('、')} 中至少有一颗雷`;
        let line = `${dirPhrase}这条射线最前面的 ${prefixOrder.length} 格是${region}（${names.join('、')}）；最多看见 ${analysis.maxValue} 格，说明视线不能越过这 ${prefixOrder.length} 格。`;
        if (knownSafeNames.length)
          line += `其中${knownSafeNames.join('、')}是已知安全格，不是雷，所以 ${nonSafeNames.join('、')} 中至少有一颗雷。`;
        else line += `所以 ${nonSafeNames.join('、')} 中至少有一颗雷。`;
        return { title, text: [line,
          `这条规律见${api.wiki('e-visible-length-prefix-positive', '最多看见的格数与前面的雷')}。`] };
      },
    });
    if (!same(rendered.after, info.after)) fail('前缀正格组图卡的盘面状态与重放不一致');
    return markCard(rendered, entry, [entry]);
  }

  function transferCard(proof, entry, info, options, writer) {
    const analysis = info.checks;
    const rendered = writer.card({
      number: options.number,
      before: info.before,
      conclusions: [],
      css: 'peye-visible-length-card',
      reserved: [{ cells: analysis.count.cells.slice(), color: 'blue' }],
      describe: api => {
        const clueName = api.clue(analysis.clue.cell);
        const dirPhrase = '向' + DIRECTION[analysis.direction];
        const nonSafeSet = new Set(analysis.nonSafe);
        const countNames = analysis.count.cells.map(cell => nonSafeSet.has(cell) ? api.letter(cell) :
          (proof.clues.some(item => item.cell === cell) ? api.clue(cell) : '已知空格'));
        const knownSafeNames = analysis.count.cells.filter(cell => !nonSafeSet.has(cell))
          .map(cell => proof.clues.some(item => item.cell === cell) ? api.clue(cell) : '已知空格');
        const nonSafeNames = analysis.nonSafe.slice().sort((a, b) => a - b)
          .map(cell => api.letter(cell));
        const region = api.group(analysis.count.cells);
        const prefixOrder = analysis.ray.slice(0, analysis.s);
        const prefixNames = prefixOrder.map(cell => nonSafeSet.has(cell) ? api.letter(cell) :
          (proof.clues.some(item => item.cell === cell) ? api.clue(cell) : '已知空格'));
        const lines = [];
        if (knownSafeNames.length)
          lines.push(`前面已经说明${region}（${countNames.join('、')}）中至少有一颗雷；其中${knownSafeNames.join('、')}是已知安全格，不是雷，所以 ${nonSafeNames.join('、')} 中至少有一颗雷。`);
        else lines.push(`前面已经说明${region}（${nonSafeNames.join('、')}）中至少有一颗雷。`);
        if (analysis.s === 1) {
          const first = prefixNames[0];
          lines.push(`${clueName}${dirPhrase}这条射线紧接的第一格是 ${first}；${first}是雷，视线停在它之前，看不见格子。因此${clueName}${dirPhrase}的可见长度最多是 0 格。`);
        } else {
          lines.push(`${clueName}${dirPhrase}这条射线最前面的 ${analysis.s} 格是 ${prefixNames.join('、')}；视线遇到第一颗雷就停下，所以最多只能看见靠前的 ${analysis.claimed.value} 格，后面的格都看不见。因此${clueName}${dirPhrase}的可见长度最多是 ${analysis.claimed.value} 格。`);
        }
        lines.push(`这条规律见${api.wiki('e-visible-length-prefix-positive', '最多看见的格数与前面的雷')}。`);
        return {
          title: `${clueName}${dirPhrase}最多只能看见 ${analysis.claimed.value} 格`,
          text: lines,
        };
      },
    });
    if (!same(rendered.after, info.after)) fail('正格组转上界图卡的盘面状态与重放不一致');
    return markCard(rendered, entry, [entry]);
  }

  function lowerReadingBoundParts(api, analysis) {
    const parts = [];
    for (let i = 0; i < 4; i++) {
      if (i === analysis.direction) continue;
      const upper = analysis.upperBounds[i];
      const board = analysis.boardBounds[i];
      const premiseUpper = analysis.premiseUpper[i];
      const dirName = DIRECTION[i];
      if (premiseUpper !== null && premiseUpper <= board.upper) {
        parts.push(`${dirName}方最多看见 ${upper} 格（前面已经推出）`);
      } else if (board.stop !== null) {
        parts.push(board.upper === 0
          ? `${dirName}方紧接数字就是已知雷，最多看见 0 格`
          : `${dirName}方到已知雷之前只有 ${board.upper} 格，最多看见 ${board.upper} 格`);
      } else if (board.upper === 0) {
        parts.push(`${dirName}方没有格子，看不见`);
      } else {
        parts.push(`${dirName}方到盘边只有 ${board.upper} 格，最多看见 ${board.upper} 格`);
      }
    }
    return parts;
  }

  function lowerReadingLines(api, proof, analysis, stateBefore) {
    const clueName = api.clue(analysis.clue.cell);
    const direction = analysis.direction;
    const dirName = DIRECTION[direction];
    const dirPhrase = '向' + dirName;
    const minValue = analysis.claimed.value;
    const rayCells = analysis.ray;
    const prefixOrder = rayCells.slice(0, minValue);
    const prefixNames = prefixOrder.map(cell => api.letter(cell));
    const knownSafeNames = prefixOrder.filter(cell => stateBefore[cell] === 0)
      .map(cell => api.letter(cell));
    const lines = ['[E] 数字格自己算 1 格；沿上、左、下、右只数遇到第一颗雷之前的连续空格。'];
    lines.push(`${clueName}的读数是 ${analysis.clue.value}，包含线索格自己 1 格，所以四条射线上一共看见 ${analysis.clue.value - 1} 格。`);
    const parts = lowerReadingBoundParts(api, analysis);
    const sumOther = analysis.upperBounds.reduce((sum, value, i) =>
      i === direction ? sum : sum + value, 0);
    lines.push(`${parts.join('；')}。这三条射线最多占 ${sumOther} 格，剩下的至少 ${minValue} 格只能落在${dirName}射线上，所以${clueName}${dirPhrase}至少看见 ${minValue} 格。`);
    const region = api.group(rayCells);
    let prefixLine = `${clueName}${dirPhrase}的${region}射线从近到远最前面 ${prefixOrder.length} 格是 ${prefixNames.join('、')}`;
    if (knownSafeNames.length) prefixLine += `（其中 ${knownSafeNames.join('、')} 是原盘已知空格）`;
    if (rayCells.length > prefixOrder.length) prefixLine += `，再往后才是第 ${prefixOrder.length + 1} 格`;
    prefixLine += `；${clueName}${dirPhrase}至少看见 ${minValue} 格，所以最前面的 ${prefixNames.join('、')} 这${prefixOrder.length === 1 ? '一格' : '几格'}都必须位于第一颗雷之前，因而都是空。`;
    if (prefixOrder.includes(proof.target.cell))
      prefixLine += `目标 ${api.letter(proof.target.cell)} 就在这${prefixOrder.length === 1 ? '一格' : '几格'}中，所以 ${api.letter(proof.target.cell)} 为空。`;
    lines.push(prefixLine);
    lines.push(`这条规律见${api.wiki('e-visible-length-reading-bounds', '读数与其他方向的可见格数')}。`);
    return lines;
  }

  function combinedLowerReadingCard(proof, prefixInfo, lowerInfos, options, writer) {
    const conclusions = prefixInfo.entry.step.claims.map(claim => ({ ...claim.prop.body }));
    const targetCells = conclusions.map(item => item.cell).sort((a, b) => a - b);
    const reserved = lowerInfos.map((item, index) => ({
      cells: item.inspected.checks.ray.slice(),
      color: ['orange', 'violet', 'gold', 'mint'][index] || 'orange',
    }));
    const rendered = writer.card({
      number: options.number,
      before: prefixInfo.inspected.before,
      conclusions,
      css: 'peye-visible-length-card',
      reserved,
      describe: api => {
        for (const item of lowerInfos) {
          const analysis = item.inspected.checks;
          for (const cell of analysis.ray.slice(0, analysis.claimed.value)) api.letter(cell);
        }
        const lines = [];
        for (let index = 0; index < lowerInfos.length; index++) {
          const item = lowerInfos[index];
          const built = lowerReadingLines(api, proof, item.inspected.checks, item.inspected.before);
          lines.push(...(index === 0 ? built : built.slice(1)));
        }
        const targetName = targetCells.includes(proof.target.cell)
          ? api.letter(proof.target.cell)
          : (targetCells.length === 1 ? api.letter(targetCells[0]) : api.group(targetCells));
        const title = targetCells.includes(proof.target.cell)
          ? `${targetName}为空`
          : (targetCells.length === 1 ? `${targetName}为空` : `${targetName}全为空`);
        return { title, text: lines };
      },
    });
    if (!same(rendered.after, prefixInfo.inspected.after))
      fail('读数下界与安全前缀图卡的盘面状态与重放不一致');
    return markCard(rendered, prefixInfo.entry,
      [...lowerInfos.map(item => item.entry), prefixInfo.entry]);
  }

  function standaloneLowerReadingCard(proof, entry, info, options, writer) {
    const analysis = info.checks;
    const rendered = writer.card({
      number: options.number,
      before: info.before,
      conclusions: [],
      css: 'peye-visible-length-card',
      reserved: [{ cells: analysis.ray.slice(), color: 'orange' }],
      describe: api => {
        for (const cell of analysis.ray.slice(0, analysis.claimed.value)) api.letter(cell);
        const lines = lowerReadingLines(api, proof, analysis, info.before);
        return {
          title: `${api.clue(analysis.clue.cell)}向${DIRECTION[analysis.direction]}至少看见 ${analysis.claimed.value} 格`,
          text: lines,
        };
      },
    });
    if (!same(rendered.after, info.after)) fail('单线索下界图卡的盘面状态与重放不一致');
    return markCard(rendered, entry, [entry]);
  }

  function render(proof, traceOrEntries, options = {}) {
    const { entries } = completeChain(proof, traceOrEntries);
    const writer = options.writer || View.createProofWriter(proof);
    const prepared = entries.map(entry => {
      const inspected = inspectOne(proof, entry);
      if (!inspected) fail('完整链含未通过独立重放的步骤');
      return { entry, inspected };
    });
    const prefixRefs = new Set();
    for (const item of prepared) {
      if (item.inspected.kind !== 'prefix') continue;
      for (const premise of item.entry.premises || [])
        if (premise?.ref) prefixRefs.add(refKey(premise.ref));
    }
    const consumedLength = new Set();
    for (const item of prepared) {
      if (item.inspected.kind !== 'length' && item.inspected.kind !== 'lower-reading') continue;
      if ((item.entry.facts || []).some(ref =>
        prefixRefs.has(refKey(ref)))) consumedLength.add(item);
    }
    const positiveRefs = new Set();
    for (const item of prepared) {
      if (item.inspected.kind !== 'positive') continue;
      for (const premise of item.entry.premises || [])
        if (premise?.ref) positiveRefs.add(refKey(premise.ref));
    }
    const consumedUpper = new Set();
    for (const item of prepared) {
      if (item.inspected.kind !== 'upper') continue;
      if ((item.entry.facts || []).some(ref =>
        positiveRefs.has(refKey(ref)))) consumedUpper.add(item);
    }
    const items = [], cards = [];
    const shownEntries = new Set();
    let number = options.number || 1;
    for (const item of prepared) {
      const { entry, inspected } = item;
      if (inspected.kind === 'length') {
        if (consumedLength.has(item)) continue;
        const card = standaloneLengthCard(
          proof, entry, inspected, { ...options, number }, writer);
        items.push({ kind: 'length', entries: [entry], card });
        cards.push(card);
        shownEntries.add(entry);
        number++;
        continue;
      }
      if (inspected.kind === 'upper') {
        if (consumedUpper.has(item)) continue;
        const card = standaloneUpperCard(
          proof, entry, inspected, { ...options, number }, writer);
        items.push({ kind: 'upper', entries: [entry], card });
        cards.push(card);
        shownEntries.add(entry);
        number++;
        continue;
      }
      if (inspected.kind === 'positive') {
        const refs = new Set((entry.premises || []).map(premise => refKey(premise.ref)));
        const uppers = prepared.filter(other =>
          other.inspected.kind === 'upper' &&
          (other.entry.facts || []).some(ref => refs.has(refKey(ref))));
        const card = combinedUpperPositiveCard(
          proof, item, uppers, { ...options, number }, writer);
        items.push({ kind: 'upper-positive',
          entries: [entry, ...uppers.map(x => x.entry)], card });
        cards.push(card);
        for (const upper of uppers) shownEntries.add(upper.entry);
        shownEntries.add(entry);
        number++;
        continue;
      }
      if (inspected.kind === 'transfer') {
        const card = transferCard(proof, entry, inspected, { ...options, number }, writer);
        items.push({ kind: 'transfer', entries: [entry], card });
        cards.push(card);
        shownEntries.add(entry);
        number++;
        continue;
      }
      if (inspected.kind === 'lower-reading') {
        if (consumedLength.has(item)) continue;
        const card = standaloneLowerReadingCard(
          proof, entry, inspected, { ...options, number }, writer);
        items.push({ kind: 'lower-reading', entries: [entry], card });
        cards.push(card);
        shownEntries.add(entry);
        number++;
        continue;
      }
      if (inspected.kind === 'prefix') {
        const refs = (entry.premises || []).map(premise => refKey(premise.ref));
        const lengths = prepared.filter(other =>
          other.inspected.kind === 'length' &&
          (other.entry.facts || []).some(ref => refs.includes(refKey(ref))));
        const lowerings = prepared.filter(other =>
          other.inspected.kind === 'lower-reading' &&
          (other.entry.facts || []).some(ref => refs.includes(refKey(ref))));
        if (!lengths.length && !lowerings.length) fail('前缀步骤缺少对应的先前长度事实');
        prefixRefs.add(entry.index ?? number);
        if (lowerings.length) {
          const card = combinedLowerReadingCard(
            proof, { entry, inspected }, lowerings, { ...options, number }, writer);
          items.push({ kind: 'lower-reading-prefix',
            entries: [entry, ...lowerings.map(x => x.entry)], card });
          cards.push(card);
          for (const lower of lowerings) shownEntries.add(lower.entry);
          shownEntries.add(entry);
          number++;
          continue;
        }
        const card = combinedLengthCard(
          proof, { entry, inspected }, lengths, { ...options, number }, writer);
        items.push({ kind: 'length-prefix', entries: [entry, ...lengths.map(x => x.entry)], card });
        cards.push(card);
        for (const length of lengths) shownEntries.add(length.entry);
        shownEntries.add(entry);
        number++;
        continue;
      }
      if (inspected.kind === 'eye-prefix') {
        const rendered = EyePrefixView.card(
          proof, entry, { ...options, number, writer });
        if (!rendered || !rendered.card ||
            !same(rendered.card.after, inspected.after))
          fail('前缀结论图卡的盘面状态与重放不一致');
        const card = markCard(rendered.card, entry, [entry]);
        items.push({ kind: 'eye-prefix', entries: [entry], card });
        cards.push(card);
        shownEntries.add(entry);
        number++;
        continue;
      }
      if (inspected.kind === 'eye-end') {
        const rendered = EyeExtremeView.card(
          proof, entry, { ...options, number, writer });
        if (!rendered || !rendered.card ||
            !same(rendered.card.after, inspected.after))
          fail('视线终点图卡的盘面状态与重放不一致');
        const card = markCard(rendered.card, entry, [entry]);
        items.push({ kind: 'eye-end', entries: [entry], card });
        cards.push(card);
        shownEntries.add(entry);
        number++;
        continue;
      }
      if (inspected.kind === 'difference') {
        const card = differenceCard(proof, entry, inspected, { ...options, number }, writer);
        items.push({ kind: 'difference', entries: [entry], card });
        cards.push(card);
        shownEntries.add(entry);
        number++;
      }
    }
    if (shownEntries.size !== prepared.length ||
        prepared.some(item => !shownEntries.has(item.entry)))
      fail('有已核对步骤没有进入任何一张卡');
    return { writer, items, cards, html: writer.html(proof, cards), text: writer.text(cards) };
  }

  return Object.freeze({
    handles: op => SUPPORTED_OPS.has(op),
    inspect,
    card(proof, entry, options = {}) {
      const rendered = render(proof, undefined, options);
      const index = rendered.items.findIndex(item =>
        item.entries.some(candidate => stable(candidate) === stable(entry)));
      return index >= 0 ? {
        analysis: rendered.items[index], card: rendered.cards[index],
        writer: rendered.writer,
      } : null;
    },
    render,
    html: (proof, trace, options) => render(proof, trace, options).html,
    text: (proof, trace, options) => render(proof, trace, options).text,
  });
});
