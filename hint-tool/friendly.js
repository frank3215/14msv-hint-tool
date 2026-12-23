/* 友好版界面布局（index-friendly.html 专属，不加载于 index.html） */
(function () {
  document.documentElement.classList.add('friendly-ui');
  const $ = id => document.getElementById(id);
  const toolPage = $('toolPage');
  const inner = document.querySelector('.page-inner');
  if (!toolPage || !inner) {
    document.documentElement.classList.remove('friendly-pending');
    return;
  }

  const upload = $('panel-upload');
  const hintList = $('hintList');
  const boardPanel = $('boardPanel');
  const proofPanel = $('proofPanel');
  const editPanel = $('panel-edit');
  const rulesPanel = $('panel-rules');
  const resultPanel = $('panel-result');
  const propertyPanel = $('propertyPanel');
  const reviewShelf = $('reviewShelf');
  const parseMsg = $('parseMsg');
  const consPanel = [...inner.querySelectorAll('.panel')]
    .find(p => (p.querySelector('h2')?.textContent || '').includes('参与计算的限制'));

  const shell = document.createElement('div');
  shell.className = 'f-shell';
  shell.innerHTML = `
    <header class="f-hero">
      <h1>选好<em>游戏窗口</em>，马上看懂下一步。</h1>
      <p>不用先截图：点一下「选择游戏窗口」，直接读取正在玩的游戏画面，告诉你该点哪格、为什么。也可以拖入截图；画面只在你的浏览器里识别，不会上传。</p>
    </header>
    <div class="f-intake" id="fIntake"></div>
    <div class="f-stage">
      <div class="f-main">
        <section class="f-card f-answer" aria-label="下一步建议">
          <div class="f-answer-head">
            <div>
              <h2>下一步建议</h2>
              <p>先看这张卡；点下面其它提示可以切换方案，点「生成证明」看为什么。</p>
            </div>
            <span class="f-count-badge" id="fCountBadge">正在看盘面…</span>
          </div>
          <div id="fHintMount"></div>
        </section>
        <div id="fProofMount"></div>
      </div>
      <aside class="f-side">
        <section class="f-card f-board-card" aria-label="当前盘面">
          <div class="f-board-head">
            <h2>当前盘面</h2>
            <span>绿色框 = 建议处理的格子</span>
          </div>
          <div id="fBoardMount"></div>
        </section>
        <details class="f-fold" id="fEditFold">
          <summary><span>识别有误？校对盘面与规则</span><i>改格子 / 增删规则</i></summary>
          <div class="f-fold-body" id="fEditBody"></div>
        </details>
        <details class="f-fold" id="fMoreFold">
          <summary><span>更多功能与高级信息</span><i>手动标注 / 重新计算 / 求解细节</i></summary>
          <div class="f-fold-body" id="fMoreBody"></div>
        </details>
      </aside>
    </div>
  `;

  inner.replaceChildren(shell);

  const intake = shell.querySelector('#fIntake');
  const hintMount = shell.querySelector('#fHintMount');
  const boardMount = shell.querySelector('#fBoardMount');
  const proofMount = shell.querySelector('#fProofMount');
  const editBody = shell.querySelector('#fEditBody');
  const moreBody = shell.querySelector('#fMoreBody');

  if (upload) intake.appendChild(upload);
  if (boardPanel) boardMount.appendChild(boardPanel);

  // 窗口共享状态联动：选好窗口后主按钮变为「更新游戏画面」，并提供停止共享
  const snapBtn = $('btnWatchSnap');
  const stopBtn = $('btnWatchStop');
  const watchInfo = $('watchInfo');
  const winBtn = $('btnPickWindow');
  const dropBox = $('drop');
  const dropTitle = dropBox ? dropBox.querySelector(':scope > b') : null;
  const dropHint = dropBox ? dropBox.querySelector(':scope > .hint') : null;
  if (upload && winBtn) {
    const actions = upload.querySelector('.drop-actions');
    if (stopBtn && actions) actions.appendChild(stopBtn);
    if (watchInfo && dropBox) {
      const line = document.createElement('div');
      line.className = 'f-win-status';
      line.appendChild(watchInfo);
      dropBox.parentNode.insertBefore(line, dropBox.nextSibling);
    }
  }
  const IDLE_WIN_TITLE = '选择游戏窗口，不用先截图';
  const IDLE_WIN_HINT = '点「选择游戏窗口」直接抓取游戏画面并识别盘面；也可以拖入或选择截图。只在本机识别，不会上传。';
  const LIVE_WIN_TITLE = '游戏窗口已连接';
  const LIVE_WIN_HINT = '再点「更新游戏画面」抓取最新画面更新盘面，不用重新选窗口；点「停止共享」可断开。';
  const heroH1 = shell.querySelector('.f-hero h1');
  const heroP = shell.querySelector('.f-hero p');
  const IDLE_HERO_H = '选好<em>游戏窗口</em>，马上看懂下一步。';
  const IDLE_HERO_P = '不用先截图：点一下「选择游戏窗口」，直接读取正在玩的游戏画面，告诉你该点哪格、为什么。也可以拖入截图；画面只在你的浏览器里识别，不会上传。';
  const LIVE_HERO_H = '游戏窗口已连接，马上看懂<em>下一步</em>。';
  const LIVE_HERO_P = '窗口共享保持中：游戏画面变了就点「更新游戏画面」，不用重新选择窗口。画面只在你的浏览器里识别，不会上传。';
  function setBtnLabel(btn, label) {
    const last = btn.lastChild;
    if (last && last.nodeType === 3) last.nodeValue = label;
    else btn.appendChild(document.createTextNode(label));
  }
  let windowUiKey = '';
  function syncWindowUi() {
    if (!winBtn) return;
    const live = !!(stopBtn && stopBtn.style.display !== 'none');
    const busy = !!(snapBtn && snapBtn.disabled);
    const key = (live ? 'live' : 'idle') + '|' + (busy ? 'busy' : 'ready');
    if (key === windowUiKey) return;
    windowUiKey = key;
    winBtn.disabled = busy;
    setBtnLabel(winBtn, busy ? '正在抓取画面…' : (live ? '更新游戏画面' : '选择游戏窗口'));
    winBtn.title = live
      ? '窗口共享已保持：点一下直接抓取最新游戏画面更新盘面，无需重新选择窗口'
      : '选择游戏窗口并抓取当前画面，自动识别盘面，无需先截图';
    winBtn.classList.toggle('is-live', live);
    if (dropBox) dropBox.classList.toggle('is-live', live);
    if (dropTitle && dropHint) {
      dropTitle.textContent = live ? LIVE_WIN_TITLE : IDLE_WIN_TITLE;
      dropHint.textContent = live ? LIVE_WIN_HINT : IDLE_WIN_HINT;
    }
    if (heroH1 && heroP) {
      heroH1.innerHTML = live ? LIVE_HERO_H : IDLE_HERO_H;
      heroP.textContent = live ? LIVE_HERO_P : IDLE_HERO_P;
    }
  }
  syncWindowUi();
  setInterval(syncWindowUi, 250);

  if (hintList) hintMount.appendChild(hintList);
  if (proofPanel) {
    proofMount.appendChild(proofPanel);
    const ph = proofPanel.querySelector('h2');
    if (ph) ph.innerHTML = '为什么？ <small>每一步都能对着盘面核对</small>';
  }

  if (editPanel) {
    const eh = editPanel.querySelector('h2');
    if (eh) eh.innerHTML = '校对格子 <small>点格子后选类型 / 数字</small>';
    editBody.appendChild(editPanel);
  }
  if (rulesPanel) {
    const rh = rulesPanel.querySelector('h2');
    if (rh) rh.innerHTML = '规则条 <small>漏识别的变体规则可手动补上</small>';
    editBody.appendChild(rulesPanel);
  }

  const tools = document.createElement('div');
  tools.className = 'f-tools';
  [$('btnAutoHint'), $('btnToggleMark'), $('btnClear')].forEach(btn => {
    if (!btn) return;
    btn.style.display = '';
    tools.appendChild(btn);
  });
  if (tools.childElementCount) moreBody.appendChild(tools);

  const note = document.createElement('div');
  note.className = 'f-tools-note';
  note.textContent = '格子标注默认关闭，避免误点改变盘面；需要手动标雷 / 标空时再开启。';
  moreBody.appendChild(note);

  const sub = document.createElement('details');
  sub.className = 'f-subfold';
  sub.innerHTML = '<summary>求解细节（限制条 / MaxSAT / 局部性质搜索）</summary><div class="f-subfold-body"></div>';
  const subBody = sub.querySelector('.f-subfold-body');
  if (consPanel) {
    const ch = consPanel.querySelector('h2');
    if (ch) ch.textContent = '参与计算的限制条';
    subBody.appendChild(consPanel);
  }
  if (resultPanel) {
    const rh2 = resultPanel.querySelector('h2');
    if (rh2) rh2.innerHTML = 'MaxSAT 计算结果 <small>最多满足几条限制</small>';
    subBody.appendChild(resultPanel);
  }
  if (propertyPanel) subBody.appendChild(propertyPanel);
  if (subBody.childElementCount) moreBody.appendChild(sub);

  if (reviewShelf) {
    reviewShelf.hidden = false;
    moreBody.appendChild(reviewShelf);
  }

  // 证明里的「证法偏好」收进折叠项，先看结论
  const proofBox = $('proofBox');
  function tidyProofPreferences() {
    if (!proofBox) return;
    const pref = proofBox.querySelector(':scope > fieldset.proof-preferences');
    if (!pref) return;
    const fold = document.createElement('details');
    fold.className = 'f-subfold f-pref-fold';
    const sum = document.createElement('summary');
    sum.textContent = '证法偏好（高级，默认自动选择）';
    pref.replaceWith(fold);
    fold.append(sum, pref);
  }
  if (proofBox) {
    new MutationObserver(tidyProofPreferences).observe(proofBox, { childList: true });
    tidyProofPreferences();
  }

  // 空状态 / 计算中提示 + 右上角计数徽章
  const badge = shell.querySelector('#fCountBadge');
  const emptyTip = document.createElement('div');
  emptyTip.className = 'f-empty-tip';
  emptyTip.hidden = true;
  emptyTip.textContent = '当前局面暂时推不出确定的格子：可以打开「识别有误？校对盘面与规则」检查，或在「更多功能」里重新计算提示。';
  hintMount.appendChild(emptyTip);

  function syncAnswer() {
    if (!hintList || !badge) return;
    const placeholder = hintList.querySelector('.hint-placeholder');
    const items = hintList.querySelectorAll('.hint-item[data-hi]').length;
    if (placeholder) {
      badge.textContent = '正在计算…';
      emptyTip.hidden = true;
      return;
    }
    if (items) {
      const hl = hintList.querySelector('.hl-head');
      const m = hl ? hl.textContent.match(/可推出\s*(\d+)\s*个格子/) : null;
      badge.textContent = m ? `可确定 ${m[1]} 格` : `已有 ${items} 条提示`;
      emptyTip.hidden = true;
      return;
    }
    const msg = parseMsg ? parseMsg.textContent : '';
    if (/没有可推出|没有找到/.test(msg)) {
      badge.textContent = '暂无提示';
      emptyTip.hidden = false;
    } else if (/矛盾|不一致|冲突/.test(msg)) {
      badge.textContent = '盘面有冲突';
      emptyTip.hidden = true;
    } else {
      badge.textContent = '等待画面…';
      emptyTip.hidden = true;
    }
  }

  if (hintList) new MutationObserver(syncAnswer).observe(hintList, { childList: true, subtree: true, characterData: true });
  if (parseMsg) new MutationObserver(syncAnswer).observe(parseMsg, { childList: true, subtree: true, characterData: true });
  syncAnswer();
  setTimeout(syncAnswer, 300);
  document.documentElement.classList.remove('friendly-pending');
})();
