const left = new Editor('left', n => choose('source', n, {keep:true}));
const right = new Editor('right', n => choose('target', n, {keep:true}));
let entry = null, mode = 'result', selection = null, loadId = 0, toastId = 0;
let hits = [], hitIndex = 0, foundRow;
const current = () => selection?.matches[selection.index] || selection?.empty;
const setText = (id, value) => { $(id).textContent = value; };
const pressed = (el, value) => el.setAttribute('aria-pressed', String(value));

function notify(message) {
  clearTimeout(toastId);
  setText('toast', message);
  $('toast').hidden = false;
  toastId = setTimeout(() => { $('toast').hidden = true; }, 2750);
}

function choose(side, n, options = {}) {
  if (!entry) return;
  const matches = entry.candidates(side, n, mode);
  const exact = options.pc && matches.findIndex(m => m.step.pc === options.pc);
  const index = exact >= 0 ? exact : options.index || 0;
  const empty = {src:side === 'source' ? n : 0, dst:side === 'target' ? n : 0};
  selection = {side, n, matches, index:Number.isInteger(index) && index >= 0 && index < matches.length ? index : 0, empty};
  paint(options.keep ? side : '');
}

function paint(keep = '') {
  const {side, n, matches, index} = selection;
  const pair = current(), step = pair.step;
  left.paint(pair.src, matches.map(p => p.src));
  let affected = matches.map(p => p.dst);
  if (mode === 'locals' && pair.dst) {
    const group = entry.block.get(pair.dst);
    if (group) {
      for (let i = group; i <= entry.data.body[1]; i++) {
        if (entry.block.has(i) && entry.block.get(i) !== group) break;
        if (entry.block.get(i) === group) affected.push(i);
      }
    }
  }
  right.paint(pair.dst, affected);
  // Keep a clicked line under the pointer while its counterpart moves.
  // On the stacked mobile view each editor has its own centre.
  const clicked = keep === 'source' ? left : right;
  const bounds = clicked.el.getBoundingClientRect();
  const y = clicked.middle(clicked.active, bounds.top);
  const ratio = keep && y !== undefined && $('bridge').offsetWidth ?
    Math.max(.08, Math.min(.92, y / bounds.height)) : .41;
  if (keep !== 'source') left.center(pair.src, ratio);
  if (keep !== 'target') right.center(pair.dst, ratio);
  const fragment = [entry.info.symbol, mode, side, n, index].join('/');
  if (location.hash !== '#' + fragment) history.replaceState(null, '', '#' + fragment);
  setText('sourceLine', pair.src ? '元 ' + pair.src + ' 行' : '元 —');
  setText('targetLine', pair.dst ? '生成 ' + pair.dst + ' 行' : '生成 —');
  setText('pc', step ? hex(step.pc) : '—');
  setText('octets', step?.bytes || '');
  setText('asm', step?.asm || '対応情報なし');
  $('instruction').title = step ? 'PC ' + hex(step.pc) + '  /  ELF ' + hex(step.pc - 65536) + '  /  ' + step.asm : '';
  setText('position', matches.length ? (index + 1) + ' / ' + matches.length : '0 / 0');
  $('back').disabled = $('forward').disabled = matches.length < 2;
  $('inspect').disabled = !matches.length;
  if (!matches.length) toggleAssembly(false);
  $('switchMode').hidden = !(step && !pair.dst && mode === 'result');
  const message = locationText(entry, pair, mode);
  setText('note', message);
  $('note').title = message;
  for (const button of $('stops').children) pressed(button, +button.dataset.n === pair.src);
  if (!$('assembly').hidden) renderAssembly();
  scheduleBridge();
}

function move(delta) {
  if (!selection?.matches.length) return;
  const length = selection.matches.length;
  selection.index = (selection.index + length + delta) % length;
  paint();
}

function center() {
  left.center();
  right.center();
  scheduleBridge();
}

function toggleAssembly(open) {
  $('assembly').hidden = !open;
  $('inspect').setAttribute('aria-expanded', String(open));
  if (open) renderAssembly();
  center();
}

function renderAssembly() {
  const table = $('assembly');
  const rows = [];
  function row(cells, i) {
    const button = document.createElement('button');
    if (i === undefined) {
      button.className = 'title';
      button.disabled = true;
    } else {
      button.setAttribute('aria-current', String(i === selection.index));
      button.onclick = () => {selection.index = i; paint();};
    }
    for (const text of cells) {
      const span = document.createElement('span');
      span.textContent = text;
      span.title = text;
      button.appendChild(span);
    }
    rows.push(button);
  }
  row(['PC', '命令バイト', 'x86-64 · Intel', '元の行', '生成Cの行']);
  selection.matches.forEach(({step, src, dst}, i) => {
    const fn = step.frames.find(([n]) => n === src)?.[1] || '';
    row([hex(step.pc), step.bytes, step.asm, src ? src + '  ' + fn : '—', dst || '対応する文なし'], i);
  });
  table.replaceChildren(...rows);
  const active = table.querySelector('[aria-current=true]');
  if (active) table.scrollTop = active.offsetTop - rows[0].offsetTop - table.clientHeight / 2;
}

function showMode(next) {
  mode = next;
  const short = next === 'result';
  pressed($('result'), short);
  pressed($('locals'), !short);
  setText('targetFile', entry.info.symbol + '.c');
  setText('emit', 'module-' + next + '-c');
  const {size, included} = entry.info;
  const amount = short ? included : size;
  setText('scope', short ? '入口からの範囲' : '再開できる位置');
  setText('count', num(amount) + ' / ' + num(size) + ' 命令');
  document.querySelector('.meter').style.setProperty('--amount', (amount / size * 100) + '%');
  right.set(entry.lines[next], entry.ranges[next], entry[next]);
  right.el.scrollTop = 0;
  if (!$('finder').hidden) closeFind();
}

function switchMode(next) {
  if (!entry || mode === next) return;
  const {src, step} = current();
  const line = src || entry.data.definition[0];
  showMode(next);
  choose('source', line, {pc:step && step[next].length ? step.pc : undefined});
  if (!current().dst) right.center(entry.resultFirst, .07);
}

function landmark(n) {
  if (mode === 'result' && entry.initialMode(n) === 'locals') {
    showMode('locals');
    notify('この行の命令を再開用Cで表示しました');
  }
  choose('source', n);
}

function openPC(step) {
  if (mode === 'result' && !step.result.length) {
    showMode('locals');
    notify('指定した命令を再開用Cで表示しました');
  }
  if (step.source.length) choose('source', step.source[0], {pc:step.pc});
  else choose('target', step[mode][0], {pc:step.pc});
}

function showProof() {
  if (!entry) return;
  const {data, info} = entry, {meta} = data;
  const stops = data.steps.filter(s => s[3] === 'stop-before').length;
  setText('coverage', info.symbol + ' の ' + num(info.size) + ' 命令のうち ' + num(info.mapped) +
    ' 命令を元の行に対応付けました。読解用Cは ' + num(info.included) + ' 命令を含み、' +
    num(stops) + ' か所で命令の直前に停止します。残りの命令も再開用Cで追えます。');
  $('proof').replaceChildren();
  const details = [
    ['Nirvana', data.version], ['コンパイラ', meta.compiler],
    ['元アーカイブ', meta.archive], ['元ファイル ' + data.file, data.hashes.original],
    ['ELF', meta.elf], ['.text  ' + hex(meta.textAddress) + '  /  ' + num(meta.textSize) + ' bytes', meta.text],
    ['読解用C', data.hashes.result], ['再開用C', data.hashes.locals]
  ];
  for (const [k, v] of details) {
    const dt = document.createElement('dt'), dd = document.createElement('dd');
    dt.textContent = k;
    dd.textContent = v;
    $('proof').append(dt, dd);
  }
  setText('license', meta.url + '\n\n' + meta.license);
  $('about').showModal();
}

async function openSymbol(symbol, at = {}) {
  const info = catalog.get(symbol) || db[0];
  const run = ++loadId;
  $('loading').hidden = false;
  try {
    const loaded = entry?.info === info ? entry : await loadEntry(info);
    if (run !== loadId) return;
    entry = loaded;
    closeFind();
    document.title = info.symbol + ' · Nirvana ソース比較';
    setText('project', names[info.project]);
    setText('symbol', info.symbol);
    setText('sourceFile', entry.data.file);
    setText('release', names[info.project] + ' ' + info.release);
    $('stops').replaceChildren(...info.stops.map(([n, label]) => {
      const b = document.createElement('button');
      b.dataset.n = n;
      b.textContent = label;
      b.title = entry.data.file + '  ' + n + '行';
      b.onclick = () => landmark(n);
      return b;
    }));
    left.set(entry.lines.source, entry.ranges.source, entry.source);
    const n = info.stops[0][0];
    showMode(['result','locals'].includes(at.mode) ? at.mode : entry.initialMode(n));
    const side = at.side === 'target' ? 'target' : 'source';
    const pane = side === 'source' ? left : right;
    await document.fonts.ready;
    if (run !== loadId) return;
    if (at.line && pane.row(at.line)) choose(side, at.line, {index:at.index});
    else choose('source', n);
    if (!current().dst) right.center(mode === 'result' ? entry.resultFirst : entry.data.body[0], .07);
    if (!current().src) left.center(entry.data.definition[0], .07);
    $('loading').hidden = true;
  } catch (error) {
    setText('loading', 'データを開けません。最新版の Edge または Chrome で開いてください。 ' + error.message);
    console.error(error);
  }
}

function choices() {
  const pattern = $('filter').value.trim().toLowerCase();
  const list = $('choices');
  list.replaceChildren();
  let previous = '';
  for (const item of db) {
    const project = names[item.project];
    if (![project, item.symbol, item.label].join(' ').toLowerCase().includes(pattern)) continue;
    if (previous !== project) {
      const title = document.createElement('h3');
      title.textContent = project + ' ' + item.release;
      list.append(title);
      previous = project;
    }
    const b = document.createElement('button');
    b.setAttribute('aria-current', String(item.symbol === entry?.info.symbol));
    b.innerHTML = '<code>' + escapeText(item.symbol) + '</code><span>' + escapeText(item.label) +
      '</span><small title="入口関数の命令数">' + num(item.size) + '</small>';
    b.onclick = () => {
      $('choose').close();
      openSymbol(item.symbol);
    };
    list.append(b);
  }
  if (!list.childElementCount) list.textContent = '該当する関数がありません';
}

function openPicker() {
  $('filter').value = '';
  setText('total', new Set(db.map(x => x.project)).size + ' ライブラリ · ' + db.length + ' 関数');
  choices();
  $('choose').showModal();
  $('filter').focus();
  $('choices').scrollTop = 0;
}

function readHash() {
  const [symbol, mode, side, n, index] = location.hash.slice(1).split('/');
  openSymbol(symbol, {mode, side, line:Number(n), index:Number(index)});
}

function save(source) {
  if (!entry) return;
  const data = entry.data;
  const link = document.createElement('a');
  link.href = URL.createObjectURL(new Blob([data[source ? 'original' : mode]], {type:'text/plain;charset=utf-8'}));
  link.download = source ? data.file : entry.info.symbol + '.module-' + mode + '-c.c';
  link.click();
  setTimeout(() => URL.revokeObjectURL(link.href), 30000);
}

function closeFind() {
  foundRow?.classList.remove('found');
  $('finder').hidden = true;
  $('query').value = '';
  hits = [];
  setText('hit', '');
  scheduleBridge();
}

function openFind() {
  if (!entry) return;
  $('finder').hidden = false;
  $('query').focus();
  $('query').select();
  scheduleBridge();
}

function search() {
  foundRow?.classList.remove('found');
  const text = $('query').value.trim().toLowerCase();
  hitIndex = 0;
  hits = [];
  if (/^0x[\da-f]+$/.test(text) && entry.pc.has(Number(text))) {
    hits.push({step:entry.pc.get(Number(text))});
  } else if (/^[lr]\d+$/.test(text)) {
    const line = Number(text.slice(1));
    const side = text[0] === 'l' ? 'source' : 'target';
    if ((side === 'source' ? left : right).row(line)) hits.push({side, line});
  } else if (text) {
    hits = [...left.match(text, 'source'), ...right.match(text, 'target')];
  }
  setText('hit', !text ? '' : hits.length ? num(hits.length) + ' 件' : '一致なし');
  $('priorHit').disabled = $('nextHit').disabled = hits.length < 2;
  if (hits.length && !hits[0].step) reveal(0);
}

function reveal(delta) {
  if (!hits.length) return;
  foundRow?.classList.remove('found');
  hitIndex = (hitIndex + hits.length + delta) % hits.length;
  const hit = hits[hitIndex];
  if (hit.step) {
    openPC(hit.step);
    closeFind();
    return;
  }
  choose(hit.side, hit.line);
  foundRow = (hit.side === 'source' ? left : right).row(hit.line);
  foundRow.classList.add('found');
  setText('hit', num(hitIndex + 1) + ' / ' + num(hits.length));
}

function keydown(e) {
  if (e.isComposing || document.querySelector('dialog[open]')) return;
  if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === 'k') {
    e.preventDefault();
    openPicker();
    return;
  }
  if (e.key === 'Escape') {
    if (!$('finder').hidden) closeFind();
    else if (!$('assembly').hidden) toggleAssembly(false);
    return;
  }
  if (e.target.matches('input') || e.ctrlKey || e.metaKey || e.altKey) return;
  if (e.key === '/') {e.preventDefault();openFind();}
  if (!entry) return;
  if (e.key === '[' || e.key === ']') move(e.key === '[' ? -1 : 1);
  if (e.code === 'Space' && !e.target.closest('button')) {e.preventDefault();center();}
}

$('picker').onclick = openPicker;
$('filter').oninput = choices;
$('choose').onkeydown = e => {
  const buttons = [...$('choices').querySelectorAll('button')];
  if (e.key === 'Enter' && e.target === $('filter')) {e.preventDefault();buttons[0]?.click();}
  if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
    e.preventDefault();
    const target = buttons.indexOf(e.target) + (e.key === 'ArrowDown' ? 1 : -1);
    (buttons[target] || $('filter')).focus();
  }
};
for (const dialog of document.querySelectorAll('dialog')) {
  dialog.querySelector('.dismiss').onclick = () => dialog.close();
  dialog.onclick = e => {if (e.target === dialog) dialog.close();};
}
$('result').onclick = () => switchMode('result');
$('locals').onclick = $('switchMode').onclick = () => switchMode('locals');
$('help').onclick = $('extent').onclick = showProof;
$('wrapCode').onclick = () => {
  pressed($('wrapCode'), !document.body.classList.toggle('nowrap'));
  center();
};
$('theme').onclick = () => {
  const dark = document.documentElement.dataset.theme !== 'dark';
  document.documentElement.dataset.theme = dark ? 'dark' : 'light';
  $('theme').querySelector('use').setAttribute('href', dark ? '#sun' : '#moon');
};
$('sourceHome').onclick = () => left.center(entry?.data.definition[0], .1);
$('targetHome').onclick = () => right.center(mode === 'result' ? entry?.resultFirst : entry?.data.body[0], .1);
$('saveSource').onclick = () => save(true);
$('saveTarget').onclick = () => save(false);
$('inspect').onclick = () => toggleAssembly($('assembly').hidden);
$('center').onclick = center;
$('back').onclick = () => move(-1);
$('forward').onclick = () => move(1);
$('find').onclick = openFind;
$('endFind').onclick = closeFind;
$('query').oninput = search;
$('query').onkeydown = e => {
  if (e.isComposing || e.key !== 'Enter') return;
  e.preventDefault();
  reveal(e.shiftKey ? -1 : hits[0]?.step ? 0 : 1);
};
$('priorHit').onclick = () => reveal(-1);
$('nextHit').onclick = () => reveal(1);
$('share').onclick = async () => {
  try {
    await navigator.clipboard.writeText(location.href);
    notify('ファイル内の位置をコピーしました');
  } catch {
    window.prompt('このPCで開くためのリンク', location.href);
  }
};
window.addEventListener('resize', scheduleBridge);
window.addEventListener('hashchange', readHash);
document.addEventListener('keydown', keydown);
readHash();
