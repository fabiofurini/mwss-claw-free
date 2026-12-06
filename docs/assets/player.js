// MWSS.createPlayer: the step player shared by the example pages. Controls Back / Forward / Reset / Autoplay, the
// left and right arrow keys (with several players on a page: the player on screen), a step counter, one button per step, and an explanation panel (aria-live) with the
// reference to the statement of the paper or of the Supplementary Information. Each step draws itself: its show()
// function updates the figure (e.g. graph.setState) and returns the HTML of the explanation. API in docs/README.md.
window.MWSS = window.MWSS || {};
(() => {
  'use strict';
  const M = window.MWSS;
  const reduced = () => window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;

  // hash parameters (#step=4&w=...): read one, or set/remove one keeping the others, without adding history entries
  M.getHashParam = k => new URLSearchParams(location.hash.slice(1)).get(k);
  M.setHashParam = (k, v) => {
    const p = new URLSearchParams(location.hash.slice(1));
    if (v === null || v === undefined) p.delete(k); else p.set(k, v);
    const h = p.toString();
    try { history.replaceState(null, '', h ? '#' + h : location.pathname + location.search); } catch (e) { /* ignore */ }
  };

  // keyboard: one listener for the whole page. With several players, the arrows drive the one whose scope element
  // (opts.scope, by default the <section> that contains the controls) has the largest visible area.
  const keyed = [];
  let keyListener = false;
  function onKey(e) {
    if (e.altKey || e.ctrlKey || e.metaKey || (e.key !== 'ArrowRight' && e.key !== 'ArrowLeft')) return;
    const t = e.target, tag = t && t.tagName;
    if (tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT' || (t && t.isContentEditable)) return;
    let best = keyed.length === 1 ? keyed[0] : null, area = 0;
    if (!best) {
      const vh = window.innerHeight;
      keyed.forEach(k => { const r = k.scope.getBoundingClientRect(), a = Math.max(0, Math.min(r.bottom, vh) - Math.max(r.top, 0)); if (a > area) { area = a; best = k; } });
    }
    if (!best) return;
    e.preventDefault();
    best.api.stop();
    if (e.key === 'ArrowRight') best.api.next(); else best.api.prev();
  }

  M.createPlayer = function (opts) {
    const steps = opts.steps, n = steps.length, interval = opts.interval || 4500;
    const controls = opts.controls, panel = opts.panel, hashKey = opts.hashKey || 'step';
    let i = 0, timer = null;

    controls.classList.add('player');
    controls.innerHTML = `<div class="player-bar">
        <div class="player-buttons" role="group" aria-label="Step controls">
          <button type="button" data-act="back" aria-label="Previous step">← Back</button>
          <button type="button" data-act="forward" aria-label="Next step">Forward →</button>
          <button type="button" data-act="reset">Reset</button>
          <button type="button" data-act="play" aria-pressed="false">Autoplay</button>
        </div>
        <span class="player-count" aria-hidden="true"></span>
      </div>
      <ol class="player-steps" aria-label="Steps"></ol>`;
    const btn = a => controls.querySelector(`[data-act=${a}]`);
    const count = controls.querySelector('.player-count'), list = controls.querySelector('.player-steps');
    steps.forEach((s, k) => {
      const li = document.createElement('li'), b = document.createElement('button');
      b.type = 'button'; b.textContent = String(k + 1); b.title = s.title; b.setAttribute('aria-label', `Step ${k + 1}: ${s.title}`);
      b.addEventListener('click', () => { stop(); go(k); });
      li.appendChild(b); list.appendChild(li);
    });
    panel.classList.add('player-panel');
    panel.setAttribute('aria-live', 'polite');
    panel.setAttribute('aria-atomic', 'true');

    function render(animate) {
      const s = steps[i];
      const html = s.show ? s.show(i) : '';
      const isSI = /^SI\b|Supplementary/.test(s.ref || '');
      panel.innerHTML = `<div class="kicker"><span class="no">STEP ${String(i + 1).padStart(2, '0')} / ${String(n).padStart(2, '0')}</span>` +
        (s.ref ? `<span class="player-ref${isSI ? ' si' : ''}">${M.esc ? M.esc(s.ref) : s.ref}</span>` : '') + `</div>` +
        `<h3>${s.titleHTML || (M.esc ? M.esc(s.title) : s.title)}</h3><div class="player-body">${html}</div>`;
      if (animate && !reduced()) { panel.classList.remove('player-fade'); void panel.offsetWidth; panel.classList.add('player-fade'); }
      if (M.math) M.math(panel);
      count.textContent = `Step ${i + 1} / ${n}`;
      list.querySelectorAll('button').forEach((b, k) => {
        if (k === i) b.setAttribute('aria-current', 'step'); else b.removeAttribute('aria-current');
        b.classList.toggle('done', k < i);
      });
      btn('back').disabled = i === 0;
      btn('forward').disabled = i === n - 1;
      if (opts.onChange) opts.onChange(i, s);
      if (opts.hash !== false) M.setHashParam(hashKey, i === 0 ? null : String(i + 1));
    }
    function go(k, animate = true) { i = Math.max(0, Math.min(n - 1, k)); render(animate); }
    function next() { if (i < n - 1) go(i + 1); else stop(); }
    function prev() { go(i - 1); }
    function play() {
      if (timer) return;
      if (i === n - 1) go(0);
      btn('play').setAttribute('aria-pressed', 'true'); btn('play').textContent = 'Pause';
      timer = setInterval(() => { if (i >= n - 1) stop(); else next(); if (i >= n - 1) stop(); }, interval);
    }
    function stop() {
      if (!timer) return;
      clearInterval(timer); timer = null;
      btn('play').setAttribute('aria-pressed', 'false'); btn('play').textContent = 'Autoplay';
    }
    function reset() { stop(); go(0); }

    btn('back').addEventListener('click', () => { stop(); prev(); });
    btn('forward').addEventListener('click', () => { stop(); next(); });
    btn('reset').addEventListener('click', reset);
    btn('play').addEventListener('click', () => (timer ? stop() : play()));
    const api = {go: k => { stop(); go(k); }, next, prev, reset, play, stop, refresh: () => render(false), get index() { return i; }, get length() { return n; },
      destroy() { stop(); const k = keyed.findIndex(x => x.api === api); if (k >= 0) keyed.splice(k, 1); }};
    if (opts.keyboard !== false) {
      keyed.push({api, scope: opts.scope || controls.closest('section') || controls});
      if (!keyListener) { document.addEventListener('keydown', onKey); keyListener = true; }
    }
    const fromHash = opts.hash !== false && M.getHashParam(hashKey);
    go(fromHash && /^\d+$/.test(fromHash) ? +fromHash - 1 : (opts.start || 0), false);
    return api;
  };
})();
