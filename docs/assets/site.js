// Shared by all pages: mobile menu, the links of links.js, KaTeX helpers, number formatting, the BibTeX entry.
// Load order on every page: katex/katex.min.js, katex/contrib/auto-render.min.js, links.js, site.js (then graph.js,
// player.js and the page script, if any). Everything is exposed under window.MWSS.
window.MWSS = window.MWSS || {};
(() => {
  'use strict';
  const M = window.MWSS;

  // ---- mobile menu
  const b = document.querySelector('.menu-toggle'), nav = document.querySelector('.site-header nav');
  if (b && nav) b.addEventListener('click', () => { const o = nav.classList.toggle('open'); b.setAttribute('aria-expanded', String(o)); });

  // ---- KaTeX. Macros of the paper, usable in every formula of the site.
  M.texMacros = {
    '\\OO': '\\mathcal{O}',
    '\\Fs': 'F_T(s)', '\\Ft': 'F_T(t)', '\\Wst': 'W_T(s,t)', '\\SF': '\\mathit{SF}_T',
    '\\wmax': 'w_{\\max}'
  };
  const esc = s => String(s).replace(/[&<>"]/g, c => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;'}[c]));
  M.esc = esc;
  // MWSS.tex(src[, display]) -> HTML string of the formula (falls back to the escaped source without KaTeX).
  M.tex = (src, display = false) => {
    if (window.katex) {
      try { return window.katex.renderToString(src, {displayMode: display, throwOnError: false, macros: {...M.texMacros}}); }
      catch (e) { /* fall through */ }
    }
    return '<span class="tex-fallback">' + esc(src) + '</span>';
  };
  // MWSS.math(el): typeset the \( ... \) and \[ ... \] formulas written in the HTML of el.
  M.math = (el = document.body) => {
    if (!window.renderMathInElement) return;
    window.renderMathInElement(el, {
      delimiters: [{left: '\\[', right: '\\]', display: true}, {left: '\\(', right: '\\)', display: false}],
      throwOnError: false, macros: {...M.texMacros}, ignoredClasses: ['no-math']
    });
  };

  // ---- numbers: integers as integers, reals with at most 6 significant decimals, minus sign U+2212
  M.fmt = x => {
    if (x === null || x === undefined || Number.isNaN(x)) return '–';
    const r = Math.abs(x - Math.round(x)) < 1e-12 ? String(Math.round(x)) : String(+x.toPrecision(12)).replace(/(\.\d{0,6})\d*$/, '$1');
    return r.replace(/^-/, '−');
  };

  // ---- links (links.js). <a data-link="paper" data-empty="Paper: in preparation">Read the paper</a>
  // A filled link gets its href. An empty one is replaced by a <span class="... is-pending"> with the data-empty text
  // (default "in preparation"), so there is never a dead link.
  M.links = window.MWSS_LINKS || {};
  M.applyLinks = (root = document) => {
    root.querySelectorAll('[data-link]').forEach(el => {
      const key = el.dataset.link, url = M.links[key];
      if (url) {
        if (el.tagName === 'A') { el.href = url; if (/^https?:/.test(url)) { el.target = '_blank'; el.rel = 'noopener'; } }
        return;
      }
      const span = document.createElement('span');
      span.className = (el.className ? el.className + ' ' : '') + 'is-pending';
      span.textContent = el.dataset.empty || 'in preparation';
      span.dataset.link = key;
      el.replaceWith(span);
    });
    // Lean sources: <a data-lean="lean/MwssClawFree/File.lean#L123"><code>name</code></a> links to that line of the
    // file in the repository (links.js, key `repository`). Without a repository URL the name stays, unlinked.
    root.querySelectorAll('a[data-lean]').forEach(el => {
      const repo = (M.links.repository || '').replace(/\/+$/, '');
      if (repo) { el.href = repo + '/blob/main/' + el.dataset.lean; el.target = '_blank'; el.rel = 'noopener'; }
      else el.replaceWith(...el.childNodes);
    });
  };

  // ---- BibTeX entry of the paper: <pre class="cite" data-bibtex></pre>
  M.bibtex = () => {
    const L = M.links, lines = [
      '@misc{CiccarelliFuriniNobili,',
      '  author = {Ciccarelli, Fabio and Furini, Fabio and Nobili, Paolo},',
      '  title  = {An $\\mathcal{O}(n^2)$ algorithm for the maximum-weight stable set problem',
      '            in claw-free graphs with bounded stability number},'];
    if (L.year) lines.push(`  year   = {${L.year}},`);
    if (L.arxivId) lines.push(`  eprint = {${L.arxivId}},`, '  archivePrefix = {arXiv},');
    if (L.paper) lines.push(`  url    = {${L.paper}},`);
    else lines.push('  note   = {In preparation},');
    lines[lines.length - 1] = lines[lines.length - 1].replace(/,$/, '');
    lines.push('}');
    return lines.join('\n');
  };

  const init = () => {
    M.applyLinks();
    document.querySelectorAll('[data-bibtex]').forEach(el => { el.textContent = M.bibtex(); });
    document.querySelectorAll('[data-copy]').forEach(btn => btn.addEventListener('click', () => {
      const src = document.getElementById(btn.dataset.copy); if (!src || !navigator.clipboard) return;
      navigator.clipboard.writeText(src.textContent).then(() => { const t = btn.textContent; btn.textContent = 'Copied'; setTimeout(() => { btn.textContent = t; }, 1500); });
    }));
    M.math(document.body);
  };
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init); else init();
})();
