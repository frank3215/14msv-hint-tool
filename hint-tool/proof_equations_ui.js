(function () {
  'use strict';
  if (window.__peqUiBound) return;
  window.__peqUiBound = true;

  const REF_SELECTOR = '.peq-ref, .proof-ref';
  const TARGET_SELECTOR = '.peq-item.peq-pinned, .pstep.proof-pinned';
  let hoveredRef = null;

  const targetFor = ref => {
    const scope = ref.closest('.phtml');
    if (!scope) return null;
    if (ref.classList.contains('peq-ref')) {
      const id = ref.dataset.peqRef;
      const card = ref.closest('.pstep') || scope;
      return [...card.querySelectorAll('.peq-item')].find(el => el.dataset.peqId === id) || null;
    }
    if (ref.classList.contains('proof-ref')) {
      const id = ref.dataset.proofRef;
      return [...scope.querySelectorAll('.pstep[data-proof-number]')].find(el => el.dataset.proofNumber === id) || null;
    }
    return null;
  };

  const linkedClass = ref => ref.classList.contains('proof-ref') ? 'proof-linked' : 'peq-linked';
  const activeClass = ref => ref.classList.contains('proof-ref') ? 'proof-ref-active' : 'peq-ref-active';
  const pinnedClass = ref => ref.classList.contains('proof-ref') ? 'proof-pinned' : 'peq-pinned';
  const refPinnedClass = ref => ref.classList.contains('proof-ref') ? 'proof-ref-pinned' : 'peq-ref-pinned';

  function clearHover() {
    if (!hoveredRef) return;
    hoveredRef.classList.remove(activeClass(hoveredRef));
    const target = targetFor(hoveredRef);
    if (target) target.classList.remove(linkedClass(hoveredRef));
    hoveredRef = null;
  }

  function showHover(ref) {
    if (!ref || ref === hoveredRef) return;
    clearHover();
    const target = targetFor(ref);
    if (!target) return;
    hoveredRef = ref;
    ref.classList.add(activeClass(ref));
    target.classList.add(linkedClass(ref));
  }

  function clearPinned() {
    document.querySelectorAll('.peq-item.peq-pinned, .pstep.proof-pinned').forEach(el => {
      el.classList.remove('peq-pinned', 'proof-pinned');
    });
    document.querySelectorAll('.peq-ref.peq-ref-pinned, .proof-ref.proof-ref-pinned').forEach(el => {
      el.classList.remove('peq-ref-pinned', 'proof-ref-pinned');
    });
  }

  function enhanceProofReferences(root = document) {
    const scopes = [];
    if (root?.nodeType === 1 && root.matches('.phtml')) scopes.push(root);
    if (root?.querySelectorAll) scopes.push(...root.querySelectorAll('.phtml'));
    if (root === document) scopes.push(...document.querySelectorAll('.phtml'));
    for (const scope of new Set(scopes)) {
      const targets = new Set([...scope.querySelectorAll('.pstep[data-proof-number]')].map(el => el.dataset.proofNumber));
      if (!targets.size) continue;
      const walker = document.createTreeWalker(scope, NodeFilter.SHOW_TEXT);
      const nodes = [];
      while (walker.nextNode()) nodes.push(walker.currentNode);
      for (const node of nodes) {
        const parent = node.parentElement;
        if (!parent || parent.closest('.pstep-title, .proof-ref, .peq-ref, button')) continue;
        if (!/结论\s*\d+/.test(node.nodeValue)) continue;
        const frag = document.createDocumentFragment();
        const re = /结论\s*(\d+)/g;
        let last = 0, match;
        while ((match = re.exec(node.nodeValue))) {
          if (!targets.has(match[1])) continue;
          if (match.index > last) frag.append(node.nodeValue.slice(last, match.index));
          const button = document.createElement('button');
          button.type = 'button';
          button.className = 'proof-ref';
          button.dataset.proofRef = match[1];
          button.setAttribute('aria-label', `跳转到结论 ${match[1]}`);
          button.textContent = `结论 ${match[1]}`;
          frag.append(button);
          last = match.index + match[0].length;
        }
        if (!last) continue;
        if (last < node.nodeValue.length) frag.append(node.nodeValue.slice(last));
        node.parentNode.replaceChild(frag, node);
      }
    }
  }

  document.addEventListener('mouseover', event => {
    const ref = event.target.closest?.(REF_SELECTOR);
    if (ref) showHover(ref);
  });

  document.addEventListener('mouseout', event => {
    const ref = event.target.closest?.(REF_SELECTOR);
    if (!ref || hoveredRef !== ref) return;
    if (event.relatedTarget && ref.contains(event.relatedTarget)) return;
    clearHover();
  });

  document.addEventListener('focusin', event => {
    const ref = event.target.closest?.(REF_SELECTOR);
    if (ref) showHover(ref);
  });

  document.addEventListener('focusout', event => {
    const ref = event.target.closest?.(REF_SELECTOR);
    if (hoveredRef === ref) clearHover();
  });

  document.addEventListener('click', event => {
    const ref = event.target.closest?.(REF_SELECTOR);
    if (ref) {
      event.preventDefault();
      const target = targetFor(ref);
      if (!target) return;
      const wasPinned = target.classList.contains(pinnedClass(ref)) && ref.classList.contains(refPinnedClass(ref));
      clearPinned();
      clearHover();
      if (!wasPinned) {
        target.classList.add(pinnedClass(ref));
        ref.classList.add(refPinnedClass(ref));
        const reduceMotion = window.matchMedia?.('(prefers-reduced-motion: reduce)').matches;
        target.scrollIntoView({ behavior: reduceMotion ? 'auto' : 'smooth', block: 'nearest', inline: 'nearest' });
      }
      return;
    }
    if (!event.target.closest?.(TARGET_SELECTOR)) clearPinned();
  });

  document.addEventListener('keydown', event => {
    if (event.key === 'Escape') {
      clearPinned();
      clearHover();
    }
  });

  window.ProofEquationsUI = { enhance: enhanceProofReferences, hover: showHover };
})();
