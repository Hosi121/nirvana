// Independent indexes for the two generation contracts. The result view
// drops intermediates. A missing site must not inherit the nearest line.
function append(index, key, value) {
  if (!index.has(key)) index.set(key, []);
  index.get(key).push(value);
}

function splitLines(s) {
  return s.replace(/\n$/, '').split(/\r?\n/);
}

class Entry {
  constructor(info, data) {
    this.info = info;
    this.data = data;
    this.lines = {source:splitLines(data.original), result:splitLines(data.result), locals:splitLines(data.locals)};
    this.resultFirst = this.lines.result.findIndex(s => s.startsWith('struct nirvana_result nirvana_readable(')) + 1;
    this.pc = new Map();
    this.source = new Map();
    this.result = new Map();
    this.locals = new Map();
    this.kind = new Map();
    this.block = new Map();
    const starts = new Map();
    for (const [pc, bytes, asm, projection, frames, locals] of data.steps) {
      const step = {pc, bytes, asm, projection, frames, locals, source:unique(frames.map(x => x[0])), result:[]};
      this.pc.set(pc, step);
      for (const n of step.source) append(this.source, n, step);
      for (const n of locals) starts.set(n, step);
    }
    // A click on a line within a step selects its preceding budget check.
    // Exclude structural lines and labels outside the execution step.
    let current = null, group = 0;
    for (let n = data.body[0]; n <= data.body[1]; n++) {
      const text = this.lines.locals[n - 1].trim();
      if (starts.has(n)) {
        current = starts.get(n);
        group = n;
      }
      if (current && text && !/^(?:[{}]|}\s*else\s*\{|\/[/*].*|[A-Za-z_]\w*:\s*;?)$/.test(text)) {
        append(this.locals, n, current);
        this.block.set(n, group);
      }
    }
    for (const [n, kind, pcs] of data.anchors) {
      this.kind.set(n, kind);
      for (const pc of pcs) {
        const step = this.pc.get(pc);
        step.result.push(n);
        append(this.result, n, step);
      }
    }
    this.ranges = {
      source:rangesFor(this.lines.source.length, data.definition, this.source.keys()),
      result:[[1, this.lines.result.length]],
      locals:[data.body]
    };
  }

  initialMode(n) {
    return this.source.get(n)?.some(step => step.result.length) ? 'result' : 'locals';
  }

  candidates(side, line, mode) {
    const fromSource = side === 'source';
    const steps = this[fromSource ? 'source' : mode].get(line) || [];
    const matches = [];
    for (const step of steps) {
      const dest = step[fromSource ? mode : 'source'];
      for (const n of dest.length ? dest : [0]) {
        matches.push({step, src:fromSource ? line : n, dst:fromSource ? n : line});
      }
    }
    // Start with an actual counterpart when some of this line's steps
    // have been folded away. Retain other PCs in the inspector.
    // Prefer the dispatch itself to arithmetic on the same switch line.
    // This orders verified links only. It never creates a new link.
    const dispatch = fromSource && /^\s*switch\s*\(/.test(this.lines.source[line - 1]);
    const rank = item => {
      if (!item.src || !item.dst) return 3;
      if (!dispatch) return 0;
      if (mode === 'result' && /^\s*switch\s*\(/.test(this.lines.result[item.dst - 1])) return 0;
      return /^(?:notrack )?jmp (?:r\w+|.*\[)/.test(item.step.asm) ? 1 : 2;
    };
    return matches.sort((a, b) => rank(a) - rank(b));
  }
}

async function loadEntry(info) {
  const payload = $('data-' + info.symbol).textContent.trim();
  const bytes = Uint8Array.from(atob(payload), c => c.charCodeAt(0));
  const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'));
  return new Entry(info, await new Response(stream).json());
}

const names = {zlib:'zlib', libyaml:'LibYAML', sqlite:'SQLite', bzip2:'bzip2', lua:'Lua'};
const db = JSON.parse($('catalog').textContent);
const catalog = new Map(db.map(entry => [entry.symbol, entry]));

function locationText(entry, pair, mode) {
  if (!pair.step) return 'この行に命令の対応情報はありません。点のある行を選択してください。';
  const frame = pair.step.frames.find(([n]) => n === pair.src);
  const hint = frame && frame[1] !== entry.info.symbol ? frame[1] + ' のインライン展開　·　' : '';
  if (!pair.src) return 'この命令には元ファイルの行情報がありません。';
  if (mode === 'locals') {
    const text = entry.block.get(pair.dst) === pair.dst ? '命令の開始位置' : '直前の命令開始位置に対応';
    return hint + text + '　·　行を選ぶと反対側へ移動します。';
  }
  if (!pair.dst) {
    return hint + (pair.step.projection === 'outside' ? 'この命令は読解用Cの対象範囲外です。' :
      'この命令に独立した文は残っていません。');
  }
  if (pair.step.projection === 'stop-before') return hint + 'この命令の実行前に読解用Cの範囲が終わります。';
  const note = {
    run:'命令列をまとめた文です。複数の位置が対応します。',
    group:'複数の条件をまとめた文です。',
    transfer:'分岐元の命令に対応します。',
    site:'変換後の文の位置　·　行を選ぶと反対側へ移動します。'
  };
  return hint + note[entry.kind.get(pair.dst)];
}
