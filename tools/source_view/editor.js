// The unmodified strings remain available for download. Only visible code
// rows pass through this lexical highlighter, with escaping on every path.
const $ = id => document.getElementById(id);
const escapeText = text => String(text).replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;');
const num = value => value.toLocaleString('en-US');
const hex = value => '0x' + value.toString(16);
const unique = values => [...new Set(values)];
const keywords = new Set('if else for while do switch case default break continue goto return const static extern sizeof typedef inline register enum volatile restrict union'.split(' '));
const types = /^(?:struct|void|char|short|int|long|double|float|unsigned|signed|size_t|u?int(?:8|16|32|64)_t|u?Longf?|byte|Bytef?|uint|.+_t)$/;
const tokens = /\/\*[\s\S]*?(?:\*\/|$)|\/\/[^\n]*|"(?:[^"\\\n]|\\.)*(?:"|$)|'(?:[^'\\\n]|\\.)*(?:'|$)|#\s*\w+|\b(?:0[xX][\da-fA-F]+|\d+)[uUlL]*\b|[a-zA-Z_]\w*/g;

function highlight(raw) {
  let html = '', end = 0;
  for (const match of raw.matchAll(tokens)) {
    html += escapeText(raw.slice(end, match.index));
    const token = match[0];
    end = match.index + token.length;
    let cls = '';
    if (token[0] === '/') cls = 'comment';
    else if (token[0] === '"' || token[0] === "'") cls = 'literal';
    else if (token[0] === '#' || keywords.has(token)) cls = 'kw';
    else if (types.test(token)) cls = 'type';
    else if (/^[0-9]/.test(token)) cls = 'number';
    else if (raw[end] === '(' || (/^\s+\(/.test(raw.slice(end, end + 9)))) cls = 'fn';
    else if (/^[A-Z_][A-Z_0-9]+$/.test(token)) cls = 'number';
    const text = escapeText(token);
    html += cls ? '<span class="' + cls + '">' + text.replaceAll('\n', '</span>\n<span class="' + cls + '">') + '</span>' : text;
  }
  return (html + escapeText(raw.slice(end))).split('\n');
}

// Editable scope is deliberately absent. Keep the whole entry and adjacent
// source for inline frames, even if they lie far away in an amalgamation.
function rangesFor(length, definition, keys) {
  const ranges = [[definition[0] - 5, definition[1] + 3]];
  for (const n of keys) {
    if (n < definition[0] || n > definition[1]) ranges.push([n - 8, n + 8]);
  }
  return mergeRanges(length, ranges);
}

function mergeRanges(length, ranges) {
  const merged = [];
  for (let [start, end] of ranges.toSorted((a, b) => a[0] - b[0])) {
    start = Math.max(1, start);
    end = Math.min(end, length);
    const last = merged.at(-1);
    if (last && start <= last[1] + 14) last[1] = Math.max(last[1], end);
    else merged.push([start, end]);
  }
  return merged;
}

class Editor {
  constructor(id, select) {
    this.el = $(id);
    this.selected = [];
    this.byNumber = new Map();
    this.el.addEventListener('click', e => {
      if (!getSelection().isCollapsed) return;
      const gap = e.target.closest('button.gap');
      if (gap) {
        const begin = Number(gap.dataset.from), end = Number(gap.dataset.to);
        const anchor = this.row(end + 1);
        const previous = anchor.getBoundingClientRect().top;
        this.expand([Math.max(begin, end - 249), end]);
        this.el.scrollTop += this.row(end + 1).getBoundingClientRect().top - previous;
        scheduleBridge();
        return;
      }
      const row = e.target.closest('.row');
      if (row) select(Number(row.dataset.line));
    });
    this.el.addEventListener('scroll', scheduleBridge, {passive:true});
  }

  set(lines, ranges, index) {
    this.lines = lines;
    this.ranges = ranges;
    this.index = index;
    this.el.scrollLeft = 0;
    this.render();
  }

  expand(range) {
    this.ranges = mergeRanges(this.lines.length, [...this.ranges, range]);
    this.render();
  }

  render() {
    const pieces = [];
    let previous = 0;
    for (const [start, end] of this.ranges) {
      if (previous && start > previous + 1) {
        const count = start - previous - 1;
        pieces.push('<button class="gap" data-from="' + (previous + 1) + '" data-to="' + (start - 1) +
          '">⋯　' + num(count) + ' 行を省略　' + (count > 250 ? '直前の250行を表示' : '展開') + '　⋯</button>');
      }
      const marked = highlight(this.lines.slice(start - 1, end).join('\n'));
      for (let i = start; i <= end; ++i) {
        const mapped = this.index.has(i);
        const label = mapped ? '対応箇所を表示' : 'この行の対応はありません';
        pieces.push('<div class="row' + (mapped ? ' mapped' : '') + '" data-line="' + i +
          '"><span class="num" title="' + label + '">' + i +
          '</span><span class="txt">' + marked[i - start] + '</span></div>');
      }
      previous = end;
    }
    const digits = String(previous).length;
    this.el.style.setProperty('--numbers', (32 + digits * 7) + 'px');
    this.el.innerHTML = pieces.join('');
    this.byNumber = new Map([...this.el.querySelectorAll('.row')].map(row => [Number(row.dataset.line), row]));
    this.selected = [];
    this.paint(this.active, this.related);
  }

  row(n) { return this.byNumber.get(n); }

  paint(n, related = []) {
    for (const row of this.selected) row.classList.remove('selected', 'related');
    this.active = n;
    this.related = related;
    this.selected = [];
    for (const line of unique([n, ...related])) {
      const row = this.row(line);
      if (!row) continue;
      row.classList.add(line === n ? 'selected' : 'related');
      this.selected.push(row);
    }
  }

  center(n = this.active, ratio = .41) {
    const row = this.row(n);
    if (row) this.el.scrollTop = row.offsetTop + row.offsetHeight / 2 - this.el.clientHeight * ratio;
  }

  middle(n, top) {
    const row = this.row(n);
    if (!row) return;
    const rect = row.getBoundingClientRect();
    return rect.top + rect.height / 2 - top;
  }

  match(text, side) {
    const result = [];
    for (const [start, end] of this.ranges) {
      for (let i = start; i <= end; ++i) {
        if (this.lines[i - 1].toLowerCase().includes(text)) result.push({side, line:i});
      }
    }
    return result;
  }
}

let drawing = false;
function scheduleBridge() {
  if (drawing) return;
  drawing = true;
  requestAnimationFrame(() => {
    drawing = false;
    const svg = $('lines');
    const rect = svg.getBoundingClientRect();
    const a = left.middle(left.active, rect.top);
    const b = right.middle(right.active, rect.top);
    if (!rect.height || a === undefined || b === undefined || a < 0 || b < 0 ||
        a > rect.height || b > rect.height) {
      svg.replaceChildren();
      return;
    }
    const w = rect.width;
    svg.innerHTML = '<defs><linearGradient id="gradient" gradientUnits="userSpaceOnUse" x1="0" x2="' + w +
      '"><stop stop-color="var(--accent)"/><stop offset="1" stop-color="var(--other)"/></linearGradient></defs>' +
      '<path stroke="url(#gradient)" stroke-width="1.6" d="M0 ' + a + ' C' + (.6*w) + ' ' + a + ' ' +
      (.4*w) + ' ' + b + ' ' + w + ' ' + b + '"/><circle cx="2.5" cy="' + a +
      '" r="2.6" stroke="none" fill="var(--accent)"/><circle cx="' + (w - 2.5) + '" cy="' + b +
      '" r="2.6" fill="var(--other)" stroke="none"/>';
  });
}
