/* FOS · 不动点后继 · 系数逐份加一（NER LaTeX）
 * 可独立导入 Notation Explorer Rewritten。只有初始上界 Λ。
 * 展开核心只读嵌套序列。序数名用于输入和显示。
 * Λ[n] = H(n)，H(0) = (1,ω,ε0)，H(n+1) 由 H(n) 追加自身作为一项得到。
 * 从 ζ0 起，整层前缀后接末项的两倍时，系数逐份加一。ζ0×2 的第二份为 ζ0×2+εε0,ζ0×3。
 * 用 1,ω,ε0,ζ0,ζ0×2 的短 [2] 对照两个版本。原版和两个 LaTeX 版可以共存。
 */
(() => {
  'use strict';
  // 外式是有限数组。正整数 n 缩写了 n 个并列的 1。
  // 内层从左到右记录先序深度。层地址 (b,h) 的 b 是 (1,2) 的段数，h 是尾部 1 的个数。
  // b=0 时，地址 (0,h) 直接写成 h。
  const end = a => a[a.length - 1];
  const sgn = (a, b) => +(a > b) - +(a < b);
  const fail = msg => {
    throw Error('嵌套序列 · ' + msg);
  };
  const lex = (a, b, f) => {
    if (a === b) return 0;
    for (let i = 0; i < Math.min(a.length, b.length); i++) {
      const v = f(a[i], b[i]);
      if (v) return v;
    }
    return sgn(a.length, b.length);
  };
  const fmt = a => (!Array.isArray(a) ? String(a) : '(' + a.map(fmt).join(',') + ')');
  const plain = a => (a.length ? a.map(fmt).join(',') : '0');
  const same = (a, b) =>
    a === b ||
    (Array.isArray(a) && Array.isArray(b) && a.length === b.length && a.every((x, i) => same(x, b[i])));
  function read(input) {
    let s = String(input)
      .replace(/[\s$]/g, '')
      .replace(/[（【\[]/g, '(')
      .replace(/[）】\]]/g, ')')
      .replace(/[、，]/g, ',');
    if (!s || s === '0' || s === '()' || s === '∅') return [];
    if (s.length > 2000000) fail('输入过长');
    let i = 0;
    function one() {
      if (s[i] === '(') {
        ++i;
        const a = list();
        if (s[i++] !== ')') fail('括号不配对');
        return a;
      }
      let j = i;
      while (s[i] >= '0' && s[i] <= '9') ++i;
      let n = Number(s.slice(j, i));
      if (!Number.isSafeInteger(n) || n < 1 || n > 100000)
        fail('项内只用正整数、逗号和括号，数值上限为 100000');
      return n;
    }
    function list() {
      const a = [one()];
      while (s[i] === ',') {
        ++i;
        a.push(one());
      }
      return a;
    }
    let a = list();
    if (i !== s.length) fail('第 ' + (i + 1) + ' 个字符多余');
    while (a.length === 1 && Array.isArray(a[0])) a = a[0];
    return a;
  }
  function unpack(w) {
    if (Array.isArray(w)) return w;
    return Array(w).fill(1);
  }
  const squeeze = w => (w.every(v => v === 1) ? w.length : w);
  const key = (b, h = 0) =>
    b ? Array.from({ length: 2 * b + h }, (_, i) => (i < 2 * b && i % 2 ? 2 : 1)) : h;
  const rootWord = d => [1, ...Array.from({ length: d }, (_, i) => key(i + 1))];
  const seed = d => [1, [1, 2], ...Array.from({ length: d }, (_, i) => rootWord(i + 1))];
  function addr(w) {
    if (!Array.isArray(w)) return [0, w];
    let b = 0,
      h = 0;
    for (const t of w) {
      if (t === 1) {
        ++h;
        continue;
      }
      if (t !== 2 || !h) fail('分层标记只能由 1 串和 (1,2) 段组成');
      ++b;
      h = 0;
    }
    if (!b && !h) fail('空地址');
    return [b, h];
  }
  // 一个结点是 [分隔次数,子森林]。子森林为空时普通结点是叶。
  // 折叠只用于辨认两个写法的共同部分。实际输出另存未删的历史。
  const empty = [];
  const leaf = [[0, empty]];
  const only = a => a.length === 1;
  const isLeaf = a => only(a) && !a[0][0] && !a[0][1].length;
  const mark = (d, f = empty) => (only(f) && f[0][0] > d ? f : [[d, f]]);
  const words = new WeakMap();
  function orderWord(t) {
    if (!words.has(t)) words.set(t, spell([t], 0, 1, true));
    return words.get(t);
  }
  const addrCmp = (a, b) => sgn(a[0], b[0]) || sgn(a[1], b[1]);
  const treeCompare = (a, b) => (a === b ? 0 : lex(orderWord(a), orderWord(b), addrCmp));
  const listCompare = (a, b) => lex(a, b, treeCompare);
  function join(a, b) {
    if (!a.length || !b.length) return a.length ? a : b;
    let n = a.length;
    while (n && treeCompare(a[n - 1], b[0]) < 0) --n;
    return n ? a.slice(0, n).concat(b) : b;
  }
  const tail = f => (end(f)[0] ? [end(f)] : end(f)[1]);
  const height = f => f.reduce((d, t) => Math.max(d, t[0], height(t[1])), 0);
  function fold(w) {
    if (!Array.isArray(w)) return Array(w).fill(leaf[0]);
    const a = w.map(addr);
    let i = 0;
    const at = (b, h) => i < a.length && a[i][0] === b && a[i][1] === h;
    const left = b => i < a.length && a[i][0] >= b;
    // 在同一带内按深度拆子树。连续进入新带构成一条分隔链。
    function forest(b, h) {
      let res = [];
      while (at(b, h)) {
        ++i;
        let d = 0;
        while (at(b + d + 1, 0)) {
          ++i;
          ++d;
        }
        let f = empty;
        for (let j = d; j >= 1; --j) {
          const k = b + j;
          if (left(k)) {
            let z = at(k, 1) ? mark(0, forest(k, 1)) : empty;
            z = join(z, forest(k, 0));
            if (left(k)) fail('分隔链上的内层缺少父项');
            f = mark(j, join(f, z));
          } else if (j === d) f = mark(j);
        }
        if (at(b, h + 1)) f = mark(0, join(f, forest(b, h + 1)));
        if (!d && !f.length) f = leaf;
        if (left(b + 1) || (left(b) && a[i][0] === b && a[i][1] > h)) fail('先序深度跳过了一级');
        while (res.length && treeCompare(end(res), f[0]) < 0) res.pop();
        res.push(f[0]);
      }
      return res;
    }
    const f = forest(0, 1);
    if (!f.length || i !== a.length) fail('内序列须从 1 开始');
    return f;
  }
  // 还原一棵树的短写。首路径上的高层分隔要在较低层保留入口。
  function head(t, d) {
    while (t[0] <= d && t[1].length) t = t[1][0];
    return t[0] > d ? t : null;
  }
  function spell(f, b = 0, h = 1, pairs = false) {
    const out = [];
    const emit = pairs ? (i, j = 0) => [i, j] : key;
    function put([d, F], c, t) {
      if (F.length) {
        const e = head(F[0], d);
        if (e) {
          put(e, c, t);
          const start = e === F[0] ? 1 : 0;
          for (let k = start; k < F.length; ++k) put(F[k], c + d, d ? 0 : t + 1);
          return;
        } else if (!d) {
          out.push(emit(c, t));
          for (const a of F) put(a, c, t + 1);
          return;
        }
      }
      out.push(emit(c, t));
      if (!d) return;
      for (let j = 1; j <= d; j++) out.push(emit(c + j, 0));
      if (!F.length) return;
      const k = c + d,
        a = F[0];
      if (a[0]) put(a, k, 1);
      else if (a[1].length) {
        for (const x of a[1]) put(x, k, 1);
      } else out.push(emit(k, 0));
      for (let j = 1; j < F.length; j++) put(F[j], k, 0);
    }
    for (const x of f) put(x, b, h);
    return out;
  }
  // 高段。层位是非增的自然数列，[] 为虚行，(0) 为底行。
  // 接 d 时删掉末尾所有 < d 的字母，再添 d。两行删去共同前缀后取最大的首字母。
  const placeCmp = (a, b) => lex(a, b, sgn);
  function gap(a, b) {
    let j = 0;
    while (j < a.length && a[j] === b[j]) ++j;
    return Math.max(a[j] ?? -1, b[j] ?? -1);
  }
  function step(a, d) {
    let h = a.length;
    while (h && a[h - 1] < d) --h;
    return a.slice(0, h).concat(d);
  }
  function floorRow(c, r, equal = false) {
    let l = 0,
      h = c.length;
    while (l + 1 < h) {
      const k = (l + h) >> 1;
      if (placeCmp(c[k].r, r) < Number(equal)) l = k;
      else h = k;
    }
    return c[l];
  }
  // 每个实格都有一个二叉括号式，叶为 1，分叉为 (左子树,上子树)。
  // 仅在重切括号和比较两棵树时缓存叶数，不给叶赋序数。
  const sizeCache = new WeakMap();
  function size(t) {
    if (t === 1) return 1n;
    let v = sizeCache.get(t);
    if (!v) {
      v = size(t[0]) + size(t[1]);
      sizeCache.set(t, v);
    }
    return v;
  }
  function fork(p, u) {
    const t = [p, u];
    sizeCache.set(t, size(p) + size(u));
    return t;
  }
  function trim(t) {
    if (t === 1) fail('单叶没有右叉');
    const stack = [];
    while (t[1] !== 1) {
      stack.push(t[0]);
      t = t[1];
    }
    let v = t[0];
    while (stack.length) v = fork(stack.pop(), v);
    return v;
  }
  const cell = (i, j, r, left) => ({ i, j, r, left });
  function startColumn(G) {
    const i = G.length;
    return [cell(i, 0, [], null), cell(i, 1, [0], i ? G[i - 1][0] : null)];
  }
  function closeColumn(c) {
    const z = end(c);
    z.t = 1;
    z.max = 0;
    for (let j = c.length - 2; j >= 1; --j) {
      const a = c[j],
        u = c[j + 1],
        p = u.left;
      a.j = j;
      a.t = fork(p.t, u.t);
      a.max = Math.max(gap(a.r, u.r), p.max, u.max);
    }
    return c;
  }
  function parentCell(G, a, smaller) {
    let p = a;
    do {
      if (!p.left) fail('第 ' + (a.i + 1) + ' 列找不到可接的左子树');
      p = floorRow(G[p.left.i], p.r, true);
    } while (!smaller(p));
    return p;
  }
  function appendCell(c, p) {
    const a = end(c),
      d = 1 + gap(a.r, p.r);
    if (c.length > 50000 || d > 512) fail('层数过多');
    c.push(cell(a.i, c.length, step(a.r, d), p));
  }
  // 由最左边开始给叶子重新配对，等长的两串叶子可以相消。
  function rebracket(G, t) {
    const c = startColumn(G);
    let rest = size(t);
    while (rest > 1n) {
      const p = parentCell(G, end(c), x => size(x.t) < rest);
      appendCell(c, p);
      rest -= size(p.t);
    }
    return closeColumn(c);
  }
  function reroot(cols) {
    const G = [];
    for (const c of cols) G.push(rebracket(G, c[1].t));
    return G;
  }
  function pivot(G) {
    const c = end(G);
    if (c.length === 2) return null;
    const z = end(c),
      p = z.left;
    return { p, z, d: gap(c.at(-2).r, z.r), width: G.length - 1 - p.i };
  }

  // 这部分只把外层括号与左、上分叉互相转换。剪枝和复制不查折叠树。
  function attach(p, d, u) {
    if (!d) return join(p, mark(0, u));
    if (!p.length) return mark(d, u);
    if (!only(p) || p[0][0] < d) fail('分隔层没有正确闭合');
    const inside = p[0][0] === d ? p[0][1] : p;
    return mark(d, join(inside, mark(0, u)));
  }
  function decorateColumn(c) {
    end(c).f = empty;
    for (let j = c.length - 2; j > 0; j--) {
      const u = c[j + 1];
      c[j].f = attach(u.left.f, gap(c[j].r, u.r), u.f);
    }
    return c[1].max ? c[1].f : mark(0, c[1].f);
  }
  // 当前起点的分隔层不够时，允许打开一层原本可收起的前缀。
  class MissingLevel extends Error {}
  function fromWord(G, w, lift) {
    let f = w;
    if (lift && !height(w)) {
      if (!only(w) || w[0][0]) fail('高段回到有限层时只能接一棵树');
      f = w[0][1];
    }
    const c = startColumn(G);
    end(c).f = f;
    while (f.length) {
      const a = end(c),
        p = parentCell(G, a, t => listCompare(t.f, f) < 0),
        d = gap(p.r, a.r) + 1;
      let child;
      if (!d) child = tail(f);
      else {
        if (!only(f) || f[0][0] < d) throw new MissingLevel('嵌套序列 · 此处需要更多的嵌套层');
        const core = f[0][0] === d ? f[0][1] : f;
        if (p.f.length && !core.length) fail('非空左子树不能接空的分隔链');
        child = p.f.length ? tail(core) : core;
      }
      if (listCompare(attach(p.f, d, child), f)) fail('第 ' + (a.i + 1) + ' 项和左父之间缺了中间项');
      appendCell(c, p);
      end(c).f = f = child;
    }
    return closeColumn(c);
  }

  function lowTrace(paths) {
    const inherited = [],
      out = [];
    for (let i = 0; i < paths.length; ++i) {
      const p = paths[i],
        h = p.length;
      if (!h) {
        inherited.push([[1], []]);
        out.push(1);
        continue;
      }
      const w = [];
      w[h] = [];
      let part;
      for (let j = h - 1; j >= 0; --j) {
        if (p[j + 1] !== p[j]) part = [j + 1, ...w[j + 1]];
        w[j] = inherited[p[j]][j].concat(part);
      }
      inherited.push(w);
      out.push(squeeze(w[0]));
    }
    return out;
  }

  function inherit(parent, delta, target) {
    const old = unpack(parent);
    for (let k = delta.length - 1; k >= 0; k--) {
      const joined = old.concat(delta.slice(k));
      let f;
      try {
        f = fold(joined);
      } catch (e) {
        continue;
      }
      if (!listCompare(f, target)) return innerTrace(joined);
    }
    fail('找不到保持原父序列的接枝');
  }

  // 仅在读入时选择起点。任何列都通过同一个左父搜索和分叉构造来建立。
  const firstBand = [1, [1, 2]];
  const initial = [1, [1, 2], [1, [1, 2]]];
  const joinWord = [...initial, [1, [1, 2], [1, 2]]];
  // 紧邻的下一项能否在当前父链上读取。越出可用的层时，由外层递归直接处理内词。
  function coveredLevels(items, decode = x => x) {
    let d = 1;
    while (d + 2 < items.length) {
      const v = listCompare(decode(items[d + 2]), mark(d + 1));
      if (v) return v > 0 ? null : d;
      d++;
    }
    return d;
  }
  function frame(terms) {
    if (!terms.some(t => height(t))) return -1;
    if (
      terms.length < 3 ||
      !isLeaf(terms[0]) ||
      listCompare(terms[1], mark(0, leaf)) ||
      listCompare(terms[2], mark(1))
    )
      fail('正层从 1,(1,2),(1,(1,2)) 开始');
    const d = coveredLevels(terms);
    if (d === null) fail('内部父链不包含这个分隔层');
    if (d > 510) fail('可显示的层数过多');
    // 只收起整个后缀都已越过的层。最后一项总要留在图内。
    // 普通层取严格大于，第一处错层从带一片叶的单根开始，包含该根。
    let q = Math.min(d, terms.length - 3);
    for (let i = d + 2; i < terms.length && q > 0; i++) {
      const t = terms[i];
      while (q > 1 && listCompare(t, mark(q)) <= 0) q--;
      if (q === 1 && listCompare(t, mark(1, leaf)) < 0) q--;
    }
    return q;
  }
  function openForest(terms, q) {
    const origin = closeColumn(startColumn([]));
    end(origin).f = empty;
    const G = [origin];
    const add = x => G.push(fromWord(G, x, q >= 0));
    if (q < 0) terms.forEach(add);
    else {
      add(terms[q + 1]);
      for (let i = q + 2; i < terms.length; i++) add(terms[i]);
    }
    return G;
  }
  function digits(G) {
    return G.map(c => (c.length === 2 ? 1 : c.slice(2).map(t => [t.left.i + 1, t.left.j])));
  }
  // 只给近期看过的表达式保留整棵地址树。比较缓存只保留折叠后的内词。
  const memo = new WeakMap(),
    vectors = new WeakMap(),
    recent = [];
  let stored = 0;
  function remember(x, p) {
    const cost = p.G.reduce((s, c) => s + c.length, 0);
    if (cost > 60000 || memo.has(x)) return;
    while (recent.length >= 32 || stored + cost > 60000) {
      const t = recent.shift();
      stored -= t.cost;
      memo.delete(t.x);
    }
    recent.push({ x, cost });
    stored += cost;
    memo.set(x, p);
  }
  function prepare(x) {
    if (memo.has(x)) return memo.get(x);
    const a = x.map(fold);
    let q = frame(a),
      G;
    for (;;) {
      try {
        G = openForest(a, q);
        break;
      } catch (e) {
        if (!(e instanceof MissingLevel) || q <= 0) throw e;
        q--;
      }
    }
    const data = { G, q };
    remember(x, data);
    return data;
  }
  // 还原有限深度词。零层外的第一片叶是空森林，不写入输出。
  // 同一左父连续跨越几个深度时，只传一份新增片段。
  function flatWords(G) {
    const paths = [];
    for (let i = 1; i < G.length; i++) {
      const c = G[i];
      if (c.length === 3 && c[2].left.i === 0) {
        paths.push([]);
        continue;
      }
      const row = [];
      for (let j = 2; j < c.length; j++) {
        const p = c[j].left;
        if (p.i === 0 || p.j !== j - 1) fail('有限深度的地址不连续');
        row.push(p.i - 1);
      }
      paths.push(row);
    }
    return lowTrace(paths);
  }
  function innerTrace(w) {
    return !w.some(Array.isArray) ? squeeze(w) : flatWords(openForest(w.map(fold), -1));
  }
  function show(G, q, brief = false) {
    if (q < 0) {
      const x = flatWords(G);
      return brief ? x.map(w => squeeze(spell(fold(w)))) : x;
    }
    const a = seed(q),
      history = [1, end(a)];
    let source = 1,
      level = q;
    for (let i = 0; i < G.length; i++) {
      const c = G[i],
        f = decorateColumn(c);
      if (i < 2) continue;
      let w = 1;
      if (brief) w = squeeze(spell(f));
      else if (i === 2 && c[1].max > level) {
        w = innerTrace(spell(f));
        level = c[1].max;
        source = i;
      } else if (c.length > 2) {
        const base = G[source];
        if (c.length === base.length && c.every((v, j) => j < 2 || v.left === base[j].left))
          w = history[source];
        else {
          const parent = history[c[2].left.i];
          const part = spell(mark(0, c[2].f), 0, c[1].max ? 1 : 2);
          w = inherit(parent, part, f);
        }
      }
      history.push(w);
      a.push(w);
    }
    return a;
  }
  function parseNested(s) {
    const x = read(s);
    if (runOf(x)?.large) return x;
    const p = prepare(x);
    const z = show(p.G, p.q);
    remember(z, p);
    return z;
  }
  function smallerWord(x) {
    return x.map(w => squeeze(spell(fold(w))));
  }
  function getAddresses(x) {
    const r = runOf(x);
    if (r?.large) return packedRun(r);
    const p = prepare(x);
    return digits(p.G);
  }
  function byAddresses(v) {
    if (Array.isArray(v[0])) return unpackRun(v);
    if (!v.length || v[0] !== 1) fail('地址从首叶 1 开始');
    const G = [];
    let peak = 0;
    for (const w of v) {
      const c = startColumn(G);
      if (w !== 1) {
        if (!Array.isArray(w)) fail('请用一列地址对表示分叉');
        for (const pair of w) {
          if (!Array.isArray(pair) || pair.length !== 2) fail('左枝地址要有列号和格号');
          const [i, j] = pair,
            t = G[i - 1]?.[j];
          if (!t || placeCmp(t.r, end(c).r) > 0) fail('左枝不能指向这里');
          appendCell(c, t);
        }
      }
      G.push(closeColumn(c));
      peak = Math.max(peak, c[1].max);
    }
    const q = peak ? G[1].length - 3 : -1;
    if (peak && q < 0) fail('地址缺少起点');
    const x = show(G, q);
    if (!same(getAddresses(x), v)) fail('不合当前起点的地址');
    return x;
  }
  function vector(x) {
    if (vectors.has(x)) return vectors.get(x);
    const v = x.map(fold);
    vectors.set(x, v);
    return v;
  }
  function compareUnified(x, y) {
    if (x === y) return 0;
    const a = vector(x),
      b = vector(y);
    return lex(a, b, listCompare);
  }
  const isLimit = x => x.length > 0 && end(x) !== 1;
  // 单枝连续生长的子族。V 末字为 (b,s)，Q_h 先接 (b,s+1)，再接 h 个整层字。
  // Q_{-1} 只表示一次重复末字。它可作简式的输出，不再用升层公式继续展开。
  function appendTip(v, h) {
    const t = end(v);
    if (h < 0) return v.concat([t]);
    const [b] = addr(t);
    return v.concat([t.concat([1]), ...Array.from({ length: h }, (_, j) => key(b + j + 1))]);
  }
  const shapes = new WeakMap();
  function detectRun(x) {
    if (x.length < 4 || x[0] !== 1 || !same(x[1], [1, 2]) || !same(x[2], [1, [1, 2]])) return null;
    let q = 1;
    while (q + 2 < x.length && same(x[q + 2], rootWord(q + 1))) q++;
    if (q + 2 === x.length || q > 510) return null;
    let v = x[q + 1],
      h = q;
    const branch = [];
    for (let i = q + 2; i < x.length; i++) {
      const a = x[i];
      if (!Array.isArray(a)) return null;
      const j = a.length - v.length - 1;
      if (j < 0 || j > h) return null;
      const r = j === 0 && same(end(a), end(v)) ? -1 : j;
      if (r > h || !same(a, appendTip(v, r))) return null;
      branch.push(r);
      v = a;
      h = r;
    }
    // 重复当前单根时仍使用上一层的地址。
    if (q > 1 && branch[0] === -1) return null;
    const counts = Array(q + 1).fill(1n),
      lengths = [BigInt(q + 2)];
    let total = lengths[0] + 1n;
    for (const t of branch) {
      let sum = 0n,
        cells = 1n;
      for (let j = q; j >= 0; j--) {
        sum += counts[j];
        counts[j] = sum + BigInt(j <= t);
        cells += counts[j];
      }
      lengths.push(cells);
      total += cells;
    }
    return { q, branch, lengths, total, large: end(lengths) > 40000n || total > 90000n };
  }
  function runOf(x) {
    if (!shapes.has(x)) shapes.set(x, detectRun(x));
    return shapes.get(x);
  }
  function packedRun(r) {
    return [[r.q + 1], r.branch.map(h => h + 2)];
  }
  function unpackRun(v) {
    if (v.length !== 2 || v[0].length !== 1 || !Array.isArray(v[1]) || !v[1].length)
      fail('压缩地址缺少分隔串');
    const q = v[0][0] - 1;
    if (q < 1 || q > 510 || v[1].length > 2000) fail('该压缩地址超出显示范围');
    let last = q,
      span = q;
    const x = seed(q);
    for (const t of v[1]) {
      const h = t - 2;
      if (!Number.isInteger(t) || t < 1 || h > last) fail('压缩分隔级不能递增');
      span += Math.max(h, 0);
      if (span > 2500 || span * span * x.length > 12000000) fail('该压缩地址还原后过长');
      x.push(appendTip(end(x), h));
      last = h;
    }
    if (!runOf(x)) fail('该位置应使用原接合地址');
    return x;
  }
  // 每个分隔 h 用同一记号的内序列 (1,(1,2))[h] 读出。内序列只有相邻行，所以递归在这里终止。
  const ladders = new Map();
  function diagonal(h) {
    if (!ladders.has(h)) {
      const w = expand(firstBand, h, false);
      if (!w.every((x, i) => x === i + 1)) fail('分隔递归没有产生连续深度');
      ladders.set(
        h,
        w.map(x => x - 1)
      );
    }
    return ladders.get(h);
  }
  // 找到可随新根伸长的每一段。虚格开第一段。向左越过坏根的子树保留原地址。
  function segments(G, cut) {
    const { p, d, z } = cut;
    const labels = new Map(),
      frozen = new Set(),
      passive = new Set(),
      upper = [],
      plan = [];
    for (let j = 0; j <= p.j; j++) {
      labels.set(G[p.i][j], j);
      upper.push(j === p.j ? z.r : G[p.i][j + 1].r);
    }
    for (let i = p.i + 1; i < G.length; i++) {
      const c = G[i],
        s = [[0, 0]];
      let fixedTail = 0;
      for (let j = 1; j + 1 < c.length; j++) {
        const q = c[j],
          u = c[j + 1],
          t = u.left;
        // π 沿零分隔回到左引用。标记通过 π 反向传递。
        if (gap(q.r, u.r) !== 0) continue;
        if (
          passive.has(t) ||
          (p.t === 1 && t === p && i < G.length - 1 && j > 1 && q.max < d && d <= c[j - 1].max)
        ) {
          passive.add(q);
          if (!fixedTail) fixedTail = j + 1;
          continue;
        }
        if (!labels.has(t)) continue;
        labels.set(q, labels.get(t));
        s.push([j, labels.get(t)]);
      }
      // 列内从最低标记向上，所有直接回指坏根的线都留在原处。
      if (fixedTail) for (let a = fixedTail; a < c.length; a++) if (c[a].left === p) frozen.add(c[a]);
      plan.push(s);
    }
    return { upper, plan, frozen };
  }
  // 传递一棵列树。若新旧根高度相等，跨过的分隔串为空。
  function transport(work, src, cuts, targets, k, ctx) {
    const { p, width, frozen } = ctx;
    const col = [],
      offset = k * width;
    function insert(r, t) {
      if (++ctx.added > 1000000) fail('接枝超过一百万格，请降低下标');
      col.push(cell(work.length, 0, r, t));
    }
    function refer(old, r) {
      const t = old.left;
      const moved = t && !frozen.has(old) && t.i >= p.i;
      insert(r, moved ? floorRow(work[t.i + offset], r) : t);
    }
    for (let b = 0; b < cuts.length; b++) {
      const [j, id] = cuts[b],
        stop = cuts[b + 1]?.[0] ?? src.length;
      const lo = src[j].r,
        hi = targets[id];
      refer(src[j], lo);
      if (placeCmp(lo, hi) < 0) {
        const near = work[src[j + 1].left.i + offset];
        for (let l = floorRow(near, lo, true).j; l + 1 < near.length; l++) {
          const a = near[l];
          if (placeCmp(a.r, hi) >= 0) break;
          if (placeCmp(a.r, lo) < 0) continue;
          const h = gap(a.r, near[l + 1].r);
          for (const e of diagonal(h)) insert(step(a.r, e), a);
        }
      }
      let r = hi;
      for (let l = j + 1; l < stop; l++) {
        r = step(r, gap(src[l - 1].r, src[l].r));
        refer(src[l], r);
      }
    }
    col.sort((a, b) => placeCmp(a.r, b.r));
    end(col).j = col.length - 1;
    return closeColumn(col);
  }
  // 无穷复制列流。每次以最新得到的块首为新根，仍引用同一棵模板。
  // 循环求值避免 n 层尾递归耗尽 JS 调用栈。
  function* copies(G, cut) {
    const work = G.slice(0, -1);
    const first = rebracket(work, trim(end(G)[1].t));
    work.push(first);
    yield first;
    const ctx = { ...cut, ...segments(work, cut), added: 0 };
    for (let k = 1; ; k++) {
      const targets = ctx.upper.map(r => floorRow(end(work), r).r);
      for (let j = 0; j < cut.width; j++) {
        const src = work[cut.p.i + 1 + j];
        const c = transport(work, src, ctx.plan[j], targets, k, ctx);
        work.push(c);
        yield c;
      }
    }
  }
  // 所有有限列共用一个基本列。引入新最高分隔时，长、短都取整层，保留旧版下标。
  // 完整的逐层起点。左枝依次引用前一列第 1 格一次、第 2 格两次……
  // 新的最高分隔若在普通后缀内部出现，不改变长展开的取数。
  function firstOfLevel(G, cut = pivot(G)) {
    if (G.length !== 3 || !cut || cut.d <= 0) return false;
    const root = G[1],
      tip = G[2];
    if (root.length !== cut.d + 2) return false;
    let m = 2;
    for (let j = 1; j < root.length; j++) {
      for (let k = 0; k < j; k++) if (tip[m++]?.left !== root[j]) return false;
    }
    return m === tip.length;
  }
  function develop(G, n, long) {
    const cut = pivot(G);
    if (!cut) return G.slice(0, -1);
    const fresh = firstOfLevel(G, cut);
    const take = n * cut.width + Number(long && !fresh);
    if (take > 100000) fail('一次追加的列数过多');
    const result = G.slice(0, -1),
      stream = copies(G, cut);
    for (let j = 0; j < take; j++) result.push(stream.next().value);
    return reroot(result);
  }
  // 新层的内层算法。对所有有限新层也可独立运行，与 develop 的结果核对。
  // 只取严格越过前缀末项的内层基本列，因而第一个层界无需硬写偏移量。
  function innerSeries(x, n) {
    const out = x.slice(0, -1),
      bound = unpack(end(out)),
      input = end(x);
    for (let j = 0, added = 0; added < n; j++) {
      const next = expand(input, j, false);
      if (compareUnified(next, bound) <= 0) continue;
      out.push(next);
      added++;
    }
    return out;
  }
  // 第 i 份整层副本有 binom(i+d+1,d) 个实格。只为选择等价的省空间算法估计规模。
  function largeLayer(d, n) {
    let cells = 1;
    for (let j = 1; j <= d; j++) {
      cells = (cells * (n + 1 + j)) / j;
      if (cells > 4096) return true;
    }
    return false;
  }
  function expand(x, n = 1, long = false, mode = 'auto') {
    if (!Number.isSafeInteger(n) || n < 0) fail('下标须为非负安全整数');
    if (!isLimit(x) || (!n && !long)) return x.slice(0, -1);
    const spine = runOf(x);
    if (
      spine &&
      mode !== 'graph' &&
      end(spine.branch) >= 0 &&
      (mode === 'inner' || spine.large || largeLayer(spine.q + 1, spine.branch.length + n + Number(long)))
    ) {
      if (n > 2000) fail('一次展开的内层项过多');
      return innerSeries(x, n + Number(long));
    }
    if (spine && end(spine.lengths) > 50000n) fail('此处继续逐格接枝需要超过五万格，已保留压缩地址');
    const t = prepare(x);
    // 对有限整层，此捷径和通则逐项相同。
    const record = firstOfLevel(t.G);
    if (record && (mode === 'inner' || (mode === 'auto' && largeLayer(t.q + 1, n)))) {
      if (n > 2000) fail('一次展开的内层项过多');
      return innerSeries(x, n);
    }
    return show(develop(t.G, n, long), t.q);
  }
  // 读项与写项。F 是一列分层括号 [等级,子列]。一项单独展开时用普通的低段父链读。
  // 每个二行地址 [i,j] 给出深度 i 和标记 j(0/1)。这两个数只用于转换，不调用 BMS 展开。
  const W1 = [1, 2],
    D2 = [1, 2, 1, 2],
    BB = [1, W1, [1, W1]];
  const principalCode = d => [1, W1, ...Array(d - 1).fill(D2)];
  function encodeForest(f) {
    const rows = [];
    function put(n, j) {
      if (rows.length > 300000 || n > 2500) fail('单个内词的父链太大');
      rows.push([n, j]);
    }
    function node(n, t) {
      put(n, 0);
      detail(n, t);
    }
    function detail(n, [d, children]) {
      let tail = children;
      const e = children.length ? head(children[0], d) : null;
      if (e) {
        detail(n, e);
        if (e === children[0]) tail = children.slice(1);
      } else if (d) tail = join(leaf, children);
      if (!d) {
        for (const y of tail) node(n + 1, y);
        return;
      }
      for (const y of tail) {
        put(n + 1, 1);
        for (let j = 1; j < d; j++) put(n + 2, 1);
        for (const z of y[0] ? [y] : y[1]) node(n + 2, z);
      }
    }
    for (const t of f) node(0, t);
    return rows;
  }
  // 按深度切开并列的普通树。正标记连段的长度就是要包的根级，所有下一层的普通树给出一个系数的内部。
  function decodePairs(rows) {
    let p = 0;
    const at = (n, j) => p < rows.length && rows[p][0] === n && rows[p][1] === j;
    function forest(n) {
      let out = [];
      while (at(n, 0)) {
        p++;
        let base = [],
          k = 0,
          c = [];
        function finish() {
          if (!k) return;
          const inside = base.length ? join(base, c) : isLeaf([c[0]]) ? c.slice(1) : c;
          base = mark(k, inside);
          c = [];
        }
        while (at(n + 1, 1)) {
          p++;
          let d = 1;
          while (at(n + 2, 1)) {
            p++;
            d++;
          }
          if (k && k !== d) finish();
          k = d;
          c = join(c, mark(0, forest(n + 2)));
        }
        finish();
        const low = forest(n + 1);
        if (low.length || !base.length) base = mark(0, join(base, low));
        out = join(out, base);
      }
      return out;
    }
    const result = forest(0);
    if (!result.length || p !== rows.length) fail('这一项越过了可用的父链');
    return result;
  }
  // 从二行地址直接复原普通父链，再用低段同一个 lowTrace 还原继承前缀。
  function pairsAsTerm(rows) {
    const paths = [],
      trail = [];
    for (let i = 0; i < rows.length; i++) {
      const [r, j] = rows[i];
      if (!r) {
        paths.push([]);
        trail.length = 0;
        trail.push([i, i]);
        continue;
      }
      const at = trail[r - 1];
      if (!at) fail('读回内词时跳过父项');
      paths.push(j ? [at[0], at[1]] : [at[0]]);
      trail.length = r;
      trail.push([i, j ? at[1] : i]);
    }
    return squeeze(lowTrace(paths));
  }
  // 内词普通项的地址是 ω·b+h。遇到一棵新根还原被吸收的 1 并保留其父链深度。
  function termAsPairs(a) {
    const rows = [],
      trail = [];
    for (const t of unpack(a)) {
      const [b, h] = addr(t);
      while (trail.length && addrCmp(end(trail), [b, h]) >= 0) trail.pop();
      const i = trail.length;
      if (!i) {
        if (b || h !== 1) fail('内词缺少最初的 1');
      } else {
        const [p, q] = end(trail);
        if (h ? p !== b || q + 1 !== h : p + 1 !== b) fail('内词的父链不连续');
      }
      rows.push([i, Number(!h)]);
      trail.push([b, h]);
    }
    return rows;
  }
  function termForest(a) {
    if (!Array.isArray(a) || a.every(t => !Array.isArray(t))) return fold(a);
    return decodePairs(termAsPairs(a));
  }
  function forestTerm(f) {
    if (!height(f)) return squeeze(spell(f));
    return pairsAsTerm(encodeForest(f));
  }
  // publicBase 只保留能独立读成原树的历史。其余项改用经过逆读校验的二行地址。
  // 私有工作字仍可作为接枝的瞬时数据，但绝不把它们当作外面的序数项。
  const touched = new WeakMap(),
    rawMap = new WeakMap(),
    publicMap = new WeakMap();
  const bare = a => !Array.isArray(a) || a.every(x => !Array.isArray(x));
  function checkedTerm(f, history) {
    if (history != null) {
      if (bare(history)) return history;
      try {
        const raw = termAsPairs(history);
        if (same(f, decodePairs(raw)) && classic.canonicalRows(raw)) return history;
      } catch {}
    }
    const a = forestTerm(f);
    if (!same(f, termForest(a)) || (!bare(a) && !classic.canonicalRows(termAsPairs(a))))
      fail('内项未通过独立逆读');
    return a;
  }
  function readTerm(a) {
    if (!Array.isArray(a)) return termForest(a);
    if (!touched.has(a)) touched.set(a, termForest(a));
    return touched.get(a);
  }
  function publicBase(z) {
    if (publicMap.has(z)) return publicMap.get(z);
    const x = z.map(w => (bare(w) ? w : checkedTerm(fold(w), w)));
    rawMap.set(x, z);
    publicMap.set(z, x);
    return x;
  }
  function asBase(x) {
    if (rawMap.has(x)) return rawMap.get(x);
    const z = x.map(t => (bare(t) ? t : squeeze(spell(readTerm(t)))));
    const a = parseNested(plain(z));
    if (a.length !== x.length || !a.every((w, i) => same(fold(w), readTerm(x[i]))))
      fail('内项和外序列不相容');
    rawMap.set(x, a);
    return a;
  }
  function normalizeBase(x) {
    return publicBase(asBase(x));
  }
  function baseFS(x, n, long = false, mode = 'auto') {
    return publicBase(expand(asBase(x), n, long, mode));
  }
  function baseCmp(x, y) {
    if (x === y) return 0;
    return lex(x, y, (a, b) => (a === b ? 0 : listCompare(readTerm(a), readTerm(b))));
  }
  function smallBase(x) {
    return x.map(t => forestTerm(readTerm(t)));
  }
  // 上界由有限自嵌套列的直接极限给出。只有这个形式上界在内部用一个空括号标记。
  const infinity = [[]],
    isTop = x => x.length === 1 && Array.isArray(x[0]) && x[0].length === 0;
  const levels = [BB],
    levelMap = new WeakMap([[BB, 0]]);
  function tower(d) {
    if (!Number.isSafeInteger(d) || d < 0 || d > 512) fail('有限自嵌套层数应在 0 到 512 之间');
    while (levels.length <= d) {
      const p = end(levels),
        q = p.concat([p]);
      levelMap.set(q, levels.length);
      levels.push(q);
    }
    return levels[d];
  }
  function level(x) {
    if (!Array.isArray(x)) return -1;
    if (levelMap.has(x)) return levelMap.get(x);
    let a = -1;
    if (x.length >= 3 && same(x.slice(0, 3), BB)) {
      a = x.length - 3;
      for (let j = 3; j < x.length; j++)
        if (level(x[j]) !== j - 3) {
          a = -1;
          break;
        }
    }
    levelMap.set(x, a);
    return a;
  }
  // 能在有限父链上读回的内项由括号森林比较。其余内项仍是完整的序列。
  // 能否用有限父链计算和两式的先后是两件事，比较时从左边第一个差异处决定。
  const termKind = new WeakMap(),
    zoneCache = new WeakMap(),
    independent = new WeakMap();
  function finiteTerm(a) {
    if (!Array.isArray(a)) return true;
    if (termKind.has(a)) return termKind.get(a);
    let ok = a.every(bare);
    if (ok) {
      try {
        readTerm(a);
      } catch (e) {
        if (e instanceof RangeError || /过大|过长|过多|上限|越界/.test(e.message)) throw e;
        ok = false;
      }
    }
    termKind.set(a, ok);
    return ok;
  }
  function rep(u) {
    if (!Array.isArray(u)) return unpack(u);
    if (!finiteTerm(u)) return u;
    if (!independent.has(u)) independent.set(u, unpack(forestTerm(readTerm(u))));
    return independent.get(u);
  }
  function above(x) {
    if (!zoneCache.has(x)) {
      const high =
        x.length > 3 &&
        same(x.slice(0, 3), BB) &&
        (x.slice(3).some(a => !finiteTerm(a)) || coveredLevels(x, readTerm) === null);
      zoneCache.set(x, high);
    }
    return zoneCache.get(x);
  }
  function itemCompare(a, b) {
    if (a === b) return 0;
    if (!Array.isArray(a) && !Array.isArray(b)) return sgn(a, b);
    if (finiteTerm(a) && finiteTerm(b)) return listCompare(readTerm(a), readTerm(b));
    return overall(rep(a), rep(b));
  }
  // 同一个有限表达式可以含有多次相同的子式。比较共享子式时只需走一次。
  const highComparisons = new WeakMap();
  function overall(x, y) {
    if (x === y) return 0;
    const u = isTop(x),
      v = isTop(y);
    if (u || v) return sgn(u, v);
    if (!above(x) && !above(y)) return baseCmp(x, y);
    const d = level(x),
      e = level(y);
    if (d >= 0 && e >= 0) return sgn(d, e);
    let m = highComparisons.get(x);
    if (m?.has(y)) return m.get(y);
    if (!m) highComparisons.set(x, (m = new WeakMap()));
    const c = lex(x, y, itemCompare);
    m.set(y, c);
    return c;
  }
  const limitFlag = x => isTop(x) || isLimit(x);
  const normalized = new WeakMap();
  function normal(x) {
    if (!Array.isArray(x)) fail('请输入一整列');
    if (isTop(x)) return infinity;
    if (normalized.has(x)) return normalized.get(x);
    const d = level(x);
    if (d >= 0) return tower(d);
    let y;
    if (above(x)) {
      y = BB.slice();
      for (const a of x.slice(3)) {
        if (!Array.isArray(a)) {
          if (!Number.isSafeInteger(a) || a <= 0 || a > 100000) fail('内部数字越界');
          y.push(a);
          continue;
        }
        if (!a.length || isTop(a)) fail('形式极限不能作为有限内项');
        y.push(squeeze(normal(a)));
      }
      if (!above(y)) fail('去掉重复外壳后越过层界');
    } else y = normalizeBase(x);
    normalized.set(x, y);
    normalized.set(y, y);
    return y;
  }
  // 整层由项自身识别。无需给任一层预置基本列。
  function isPrincipalStep(x) {
    if (x.length < 3 || !same(x.slice(0, 3), BB)) return false;
    for (let j = 3; j < x.length; j++) if (!same(x[j], principalCode(j - 1))) return false;
    return true;
  }
  // 按最近严格较小的左项连边。从根总取第一个孩子，所得首枝恰为最初的严格递增前缀。
  // 先追到首枝同一条父链。复制根的首个孩子须与触发复制的末项相同。
  // 对于回落后重现的父链，内项删尾要相同，最后一项要比这一支此前的每次出现都小。
  function sourceAt(x, r, e) {
    const s = r + 1;
    if (s >= e || itemCompare(x[s], x[e]) !== 0) return -1;
    let h = 0;
    while (h < s && itemCompare(x[h], x[h + 1]) < 0) h++;
    if (h === s) return s;
    // mark[i] 给出第 i 项的整条祖先链在首枝上的位置。相同末值不足以判定同源。
    const mark = [],
      stack = [];
    for (let i = 0; i <= r; i++) {
      while (stack.length && itemCompare(x[end(stack)], x[i]) >= 0) stack.pop();
      if (i <= h) mark[i] = i;
      else {
        const j = stack.length ? mark[end(stack)] : -1;
        mark[i] = j >= 0 && j < h && itemCompare(x[j + 1], x[i]) === 0 ? j + 1 : -1;
      }
      stack.push(i);
    }
    const k = mark[r];
    if (k < 0 || k >= h) return -1;
    const z = rep(x[s]),
      d = z.length - 1;
    // 接枝本身只读单根的有限父链。内项的末格用同一比较读回，不能靠冗余历史降低。
    if (d <= 0 || !z.every(bare)) return -1;
    const common = z.slice(0, -1);
    for (let i = k; i < r; i++) {
      if (mark[i] !== k || itemCompare(x[i], x[i + 1]) >= 0) continue;
      const t = rep(x[i + 1]);
      if (t.length !== d + 1 || !same(common, t.slice(0, -1))) {
        if (i === k) return -1;
        continue;
      }
      if (!bare(t[d]) || itemCompare(z[d], t[d]) >= 0) return -1;
    }
    return k + 1;
  }
  function shapeOf(x) {
    const e = x.length - 1,
      y = unpack(x[e]);
    let r = e - 1;
    while (r >= 0 && itemCompare(x[r], x[e]) >= 0) r--;
    if (r < 0) fail('最右项没有可用的左父');
    const w = e - r;
    return {
      e,
      r,
      w,
      y,
      p: rep(x[r]),
      body: x.slice(r + 1, e),
      source: sourceAt(x, r, e),
      anchor: w === 1 && overall(x.slice(0, e), y) === 0,
    };
  }
  // 寻找内项基本列中第一项越过左父的地方。内层短基本列逐项增加前缀。
  // 一旦较早位置已严格小于左父，后面无论再补多少项也不能越过。
  // 内序列作为整项读回后再比较。不同的继承前缀有时会读成同一个左父。
  function asItemCmp(a, b) {
    if (!a.length || !b.length) return sgn(a.length, b.length);
    return itemCompare(squeeze(a), squeeze(b));
  }
  // 从末项拆出最后一整组标记，得到单根内词 t。左父可以是 t，
  // 也可以是这条基本列中已有的第 k 个根。只看当前两项的行串，不保存计数器。
  function nextBlock(a, y) {
    if (!finiteTerm(a) || !finiteTerm(y)) return null;
    const b = readTerm(y);
    if (!only(b) || !b[0][0] || !b[0][1].length || !isLeaf([end(b[0][1])])) return null;
    const d = b[0][0],
      word = rep(y),
      m = word.length - d;
    if (m < 2 || !same(word[m], W1)) return null;
    for (let j = m + 1; j < word.length; j++) if (!same(word[j], D2)) return null;
    const t = word.slice(0, m),
      p = readTerm(t);
    if (!only(p) || p[0][0] < d || !same(rep(t), t)) return null;
    const u = rep(a),
      width = word.length - 1,
      offset = (u.length - m) / width;
    if (!Number.isSafeInteger(offset) || offset < 0) return null;
    if (!offset) return same(t, u) ? { d, offset } : null;
    // 按列核对 t b_(d-1) 的 k 份和最后一份 t。每份的深度平移 1 或 2。
    const f = readTerm(a);
    if (!only(f) || f[0][0] !== d - 1 || !height(f)) return null;
    const source = termAsPairs(word),
      rows = termAsPairs(u),
      step = d === 1 ? 1 : 2;
    for (let j = 0; j < rows.length; j++) {
      const [h, tag] = source[j % width];
      if (rows[j][0] !== h + step * Math.floor(j / width) || rows[j][1] !== tag) return null;
    }
    return { d, offset };
  }
  function atBlock(x) {
    const e = x.length - 1,
      y = x[e];
    if (e < 3 || !Array.isArray(y) || y.length < 3 || !finiteTerm(y)) return null;
    const t = readTerm(y);
    if (!only(t) || !t[0][0] || !t[0][1].length || !isLeaf([end(t[0][1])])) return null;
    let r = e - 1;
    while (r >= 0 && itemCompare(x[r], y) >= 0) r--;
    if (r < 0) return null;
    const hit = nextBlock(x[r], y);
    return hit ? { ...hit, r, w: e - r, y: rep(y) } : null;
  }
  // 取末项自己的第 i 个短孩子，截去末组已经开始、尚未走完的 d-1 个标记。
  // 使用整列的实际历史，截断等价于在内层反复作短 [0]。
  function blockRoot(y, d, i, ctx) {
    const a = basic(y, i, false, ctx);
    return d === 1 ? a : a.slice(0, 1 - d);
  }
  // 接入新根时，在当前图上把它的叶数加一。所得临时末列的一次旧式复制，
  // 正好写出所要的新根并把旁枝接过去。每份都用刚写出的整块重新找父。
  function steppedCopies(x, b, n, long, ctx) {
    const { d, w, y, offset } = b;
    if (n * w + Number(long) > 100000) fail('一次复制超过十万项');
    if (w === 1 && ctx.mode !== 'graph') {
      const out = x.slice(0, -1);
      for (let i = 1; i <= n + Number(long); i++) out.push(squeeze(blockRoot(y, d, offset + i, ctx)));
      // 内词按独立地址计算。接回整列时仍须写出这条父链已有的历史。
      return normalizeBase(out);
    }
    const { G, q } = prepare(asBase(x)),
      H = G.slice(0, -1);
    let cells = 0;
    for (let i = 1; i <= n + Number(long); i++) {
      const t = blockRoot(y, d, offset + i, ctx),
        c = fromWord(H, readTerm(t), true);
      if (i > n) {
        H.push(c);
        break;
      }
      const guide = rebracket(H, fork(c[1].t, 1));
      const source = H.concat([guide]),
        cut = pivot(source);
      if (!cut || cut.width !== w || cut.p.t === 1 || cut.d > d) fail('接枝位置与内层分组不一致');
      const stream = copies(source, cut);
      for (let j = 0; j < w; j++) {
        const a = stream.next().value;
        if ((cells += a.length) > 1000000) fail('接枝超过一百万格，请降低下标');
        decorateColumn(a);
        H.push(a);
      }
    }
    return publicBase(show(H, q));
  }
  function openFan(plan, ctx) {
    const { p, y } = plan;
    const hit = nextBlock(squeeze(p), squeeze(y));
    if (hit) {
      const { d, offset } = hit;
      return { index: offset + 1, at: k => blockRoot(y, d, offset + k + 1, ctx), repeat: false, d };
    }
    if (!limitFlag(y)) {
      const z = y.slice(0, -1);
      if (asItemCmp(z, p) < 0) fail('后继的前一项低于左父');
      return { index: 0, at: () => z, repeat: true };
    }
    for (let j = 0; j <= p.length + 1; j++) {
      const z = basic(y, j, false, ctx);
      const cmp = asItemCmp(z, p);
      if (cmp > 0) return { index: j, at: k => (k ? basic(y, j + k, false, ctx) : z), repeat: false };
      if (cmp < 0 && (z.length > p.length || overall(z, p.slice(0, z.length)))) break;
    }
    fail('内项的基本列没有越过左父，无法从此处接枝');
  }
  // 对可逐层追踪的侧枝，在原模板上按第 n 份副本的父位置重新接枝。
  // 被传递的部分须越过复制根，并且继承了末项删尾后的全部前缀。
  // 高层多根、未分解的更深引用仍保留原来的位置；不猜测它们的父地址。
  function graftC(y, p, u, n, ctx) {
    // 有限层内的传递只作用于同一父链语法内的单根。越出语法的整体保留，
    // 加号后面的其余单根仍分别检查。
    if (finiteTerm(y) && !finiteTerm(u)) return u;
    const yy = rep(y),
      q = rep(p),
      a = rep(u),
      d = yy.length - 1;
    if (
      !d ||
      !limitFlag(yy) ||
      same(yy, a) ||
      overall(a, q) <= 0 ||
      a.length < d ||
      !same(yy.slice(0, d), a.slice(0, d))
    )
      return u;
    if (yy.some((t, j) => (j && t === 1) || !bare(t)) || !a.every(bare)) return u;
    const py = prepare(asBase(yy)),
      pa = prepare(asBase(a));
    if (py.q !== -1 || pa.q !== -1) return u;
    const z = pivot(py.G);
    if (!z) return u;
    const v = getAddresses(asBase(basic(yy, n, false, ctx)));
    const tail = getAddresses(asBase(a)).slice(d + 1);
    for (const line of tail)
      v.push(line === 1 ? line : line.map(([col, h]) => [col + (col > z.p.i ? n * z.width : 0), h]));
    const raised = rep(publicBase(byAddresses(v)));
    // 同一条旁枝的单根，接枝后必须在整项比较下严格升高。
    // 若回落或等值，原根及其继承的字面保持不变。
    return asItemCmp(raised, u) > 0 ? raised : u;
  }
  // 副本里的每一个内项也要能作为整列在下一层出现。
  // 下标由展开本身给出。只恢复一条实际路径，不另列标准式表。成功时返回该路径的终点。
  const nestingDepth = new WeakMap();
  function wordDepth(x) {
    if (!Array.isArray(x)) return 0;
    if (nestingDepth.has(x)) return nestingDepth.get(x);
    let h = 1;
    for (const t of x) h = Math.max(h, 1 + wordDepth(t));
    nestingDepth.set(x, h);
    return h;
  }
  // 普通层只用一条列流。某一位严格低于正在匹配的流，就把该位
  // 降到目标叶数加一，再从这里复制。随后只需核对目标长度的前缀。
  function onOrdinaryPath(w) {
    const { q, G } = prepare(asBase(w));
    if (q !== -1) return null;
    let stream = null;
    for (let j = 1; j < G.length; j++) {
      const m = size(G[j][1].t);
      const cap = stream ? size(stream.next().value[1].t) : 1n << BigInt(j);
      if (m > cap) return null;
      if (m === cap || j + 1 === G.length) continue;
      const head = G.slice(0, j);
      head.push(rebracket(head, fork(G[j][1].t, 1)));
      stream = copies(head, pivot(head));
      stream.next(); // 流的首项就是已匹配的第 j 位。
    }
    return show(G, -1);
  }
  // 深度 h 的候选只需从 H(h-2) 的各个孩子往下展开。
  // H(h-2) 本身只开末项，没有要检查的旁枝。其各个孩子至多 h 层。
  // 之后单步不增深度。再次需要接枝时，待接的内项一定更浅。
  function onInnerPath(w, ctx) {
    if (!w.length || w[0] !== 1) return null;
    if (w.every(bare)) return onOrdinaryPath(w);
    let x = tower(wordDepth(w) - 2);
    if (overall(x, w) <= 0) return null;
    for (;;) {
      let y = x.slice(0, -1),
        cmp = overall(y, w),
        i = 0;
      while (cmp < 0) {
        if (!limitFlag(x) || y.length >= w.length || overall(y, w.slice(0, y.length)) !== 0) return null;
        y = basic(x, ++i, false, ctx);
        cmp = overall(y, w);
      }
      if (!cmp) return y;
      x = y;
    }
  }
  function branchCopy(plan, n, t, ctx) {
    if (plan.source < 0) return t;
    const a = unpack(t),
      w = [];
    let changed = false;
    try {
      for (let i = 0, j; i < a.length; i = j) {
        j = i + 1;
        while (j < a.length && a[j] !== 1) j++;
        const old = a.slice(i, j),
          v = graftC(plan.y, plan.p, old, n, ctx);
        if (v !== old) changed = true;
        for (const term of v) w.push(term);
      }
      if (!changed) return t;
      // 接入内层实际写出的历史。整列与整项两种比较都须给出相同的值。
      const found = onInnerPath(w, ctx);
      if (!found || overall(w, found) !== 0 || asItemCmp(w, found) !== 0) return t;
      return squeeze(found);
    } catch (e) {
      // 试接的地址或内词若不在读入域，原项保留。资源限制仍须报告。
      if (e instanceof RangeError || /过大|过长|过多|上限|越界|超过|层数应在/.test(e.message)) throw e;
      if (e instanceof MissingLevel || String(e.message).startsWith('嵌套序列 · ')) return t;
      throw e;
    }
  }
  function upperFS(x, n, long, ctx, trace) {
    const P = x.slice(0, -1),
      cfg = shapeOf(x);
    const { e, r, w, body, anchor, y } = cfg;
    const extra = Number(long && !anchor);
    if (n * w + extra > 100000) fail('一次复制超过十万项');
    if (!n && !extra && !trace) return P;
    const f = openFan(cfg, ctx);
    if (trace)
      Object.assign(trace, {
        root: r + 1,
        source: cfg.source < 0 ? null : cfg.source + 1,
        local: cfg.source < 0 ? null : r + 2,
        width: w,
        firstInner: f.index,
        successor: f.repeat,
        anchor,
        copies: [],
        cutBack: f.d ? f.d - 1 : 0,
      });
    for (let k = 0; k < n + extra; k++) {
      const t = f.at(k);
      if (!t.length || asItemCmp(t, y) >= 0 || asItemCmp(t, cfg.p) < 0) fail('复制根未落在原父与末项之间');
      P.push(squeeze(t));
      const copied = [];
      if (k < n)
        for (const a of body) {
          const b = branchCopy(cfg, k + 1, a, ctx);
          P.push(b);
          if (trace) copied.push(b);
        }
      if (trace) trace.copies.push({ index: f.index + (f.repeat ? 0 : k), term: squeeze(t), copied });
    }
    return P;
  }
  // 路径缓存只供显示超长子式。核心运算和比较不读取它。
  const displayPaths = new WeakMap();
  // s_d 是完整的逐层前缀，p 是它的最后一个内词。只改 x=(s_d,p+p)，d≥2。
  // 在规范内词里，加法 p+p 就是把两份 p 并排写。历史有别时按同一整项辨认。
  function isDoubleLayer(x) {
    if (x.length < 5 || !isPrincipalStep(x.slice(0, -1))) return false;
    const p = x[x.length - 2],
      t = end(x);
    if (!Array.isArray(t)) return false;
    const pair = p.concat(p);
    return same(t, pair) || same(rep(t), pair);
  }

  // 零下标仍按原规则处理。正下标先取原短 [1]，末尾补上三份并排的 p
  // 构成辅助词 z，再取 z 的同种 [n-1]。z 已经不满足上面的形状。
  // 这一支也适用于较浅层的递归调用，不查序数名，不向初始树加入新节点。
  function coefficientFS(x, n, long, ctx) {
    const first = baseFS(x, 1, false, ctx.mode === 'graph' ? 'graph' : 'auto');
    if (n === 1 && !long) return first;
    const p = x[x.length - 2];
    const z = normalizeBase(first.concat([p.concat(p, p)]));
    return basic(z, n - 1, long, ctx);
  }

  function basic(x, n, long = false, ctx = { count: 0 }) {
    if (!Number.isSafeInteger(n) || n < 0) fail('下标须为非负安全整数');
    if (isTop(x)) return tower(n);
    if (!limitFlag(x)) return x.slice(0, -1);
    if (!long && !n) return x.slice(0, -1);
    if (++ctx.count > 200000) fail('一次调用的内层展开超过二十万次');
    let m = ctx.direct ? null : (ctx.memo ??= new WeakMap());
    const code = 2 * n + Number(long);
    if (m?.get(x)?.has(code)) return m.get(x).get(code);
    let z, block;
    if (above(x)) {
      z = upperFS(x, n, long, ctx);
      if (above(z) && level(z) < 0) {
        const d = level(x);
        let path = d >= 5 ? 'H(' + d + ')' : displayPaths.get(x);
        if (!path) {
          const c = firstCut(x);
          if (c && c.d >= 5) path = 'H(' + c.d + ')[' + c.n + ']';
        }
        if (path && path.length < 1500) {
          if (!long || d >= 0) displayPaths.set(z, path + '[' + n + ']');
          else {
            const sh = shapeOf(x);
            if (sh.w === 1) displayPaths.set(z, path + '[' + (n + Number(!sh.anchor)) + ']');
          }
        }
      }
    } else if (n > 0 && isDoubleLayer(x)) {
      z = coefficientFS(x, n, long, ctx);
    } else if ((block = atBlock(x))) {
      z = steppedCopies(x, block, n, long, ctx);
    } else if (ctx.mode !== 'graph' && isPrincipalStep(x)) {
      z = upperFS(x, n, false, ctx);
    } else if (ctx.mode === 'inner' && x.length >= 4) {
      const chain = runOf(asBase(x))?.branch ?? [];
      z = chain.length === 1 || end(chain) >= 0 ? upperFS(x, n, long, ctx) : baseFS(x, n, long);
    } else z = baseFS(x, n, long, ctx.mode === 'graph' ? 'graph' : 'auto');
    if (m) {
      if (!m.has(x)) m.set(x, new Map());
      m.get(x).set(code, z);
    }
    return z;
  }
  const names = (() => {
    // Veblen 正规形。一个单项 [d, b, k] 代表 φ_d(b)·k；0 是空和。
    // d 为自然数，系数用 BigInt。内部的 BigInt 不进入 NER 存档。
    const Z = [],
      ONE = [[0, Z, 1n]],
      W = [[0, ONE, 1n]],
      E0 = [[1, Z, 1n]];
    const end = a => a[a.length - 1];
    const cmp = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
    const single = a => a.length === 1 && a[0][2] === 1n;
    const isOne = a => single(a) && !a[0][0] && !a[0][1].length;
    const isNat = a => !a.length || (a.length === 1 && !a[0][0] && !a[0][1].length);
    const number = n => (n ? [[0, Z, BigInt(n)]] : Z);
    const fail = s => {
      throw new Error('ω-YOS · ' + s);
    };

    function phi(d, a) {
      if (single(a) && a[0][0] > d) return a;
      if (!a.length) return d === 0 ? ONE : d === 1 ? E0 : [[d, Z, 1n]];
      if (d === 0 && isOne(a)) return W;
      return [[d, a, 1n]];
    }
    function atomCmp(a, b) {
      if (a === b) return 0;
      if (a[0] === b[0]) return ordCmp(a[1], b[1]);
      if (a[0] < b[0]) return ordCmp(a[1], [[b[0], b[1], 1n]]);
      return ordCmp([[a[0], a[1], 1n]], b[1]);
    }
    function ordCmp(a, b) {
      if (a === b) return 0;
      for (let i = 0, m = Math.min(a.length, b.length); i < m; i++) {
        const c = atomCmp(a[i], b[i]) || cmp(a[i][2], b[i][2]);
        if (c) return c;
      }
      return cmp(a.length, b.length);
    }
    function add(a, b) {
      if (!a.length || !b.length) return a.length ? a : b;
      let k = a.length;
      while (k && atomCmp(a[k - 1], b[0]) < 0) --k;
      if (!k) return b;
      if (atomCmp(a[k - 1], b[0]) === 0) {
        const t = a[k - 1];
        return a.slice(0, k - 1).concat([[t[0], t[1], t[2] + b[0][2]]], b.slice(1));
      }
      return a.slice(0, k).concat(b);
    }
    const logAtom = t => (t[0] === 0 ? t[1] : [[t[0], t[1], 1n]]);
    const wExp = a => phi(0, a);
    function mul(a, b) {
      if (!a.length || !b.length) return Z;
      const head = a[0],
        x = logAtom(head);
      let out = Z;
      for (const t of b) {
        const y = logAtom(t),
          k = t[2];
        if (!y.length) return add(out, [[head[0], head[1], head[2] * k], ...a.slice(1)]);
        const h = wExp(add(x, y))[0];
        out = add(out, [[h[0], h[1], k]]);
      }
      return out;
    }
    function pow(a, b) {
      if (!b.length) return ONE;
      if (!a.length || isOne(a)) return a;
      if (!single(a)) fail('幂的底数须是一个主项，如 ω、ε0、ζ0');
      return wExp(mul(logAtom(a[0]), b));
    }

    function dump(a) {
      return a.length
        ? a
            .map(
              ([d, x, k]) =>
                (d
                  ? 'φ' + d + '(' + dump(x) + ')'
                  : !x.length
                    ? ''
                    : isOne(x)
                      ? 'w'
                      : 'w^(' + dump(x) + ')') + (k !== 1n || (!d && !x.length) ? k : '')
            )
            .join('+')
        : '0';
    }
    const supDigits = '⁰¹²³⁴⁵⁶⁷⁸⁹',
      subDigits = '₀₁₂₃₄₅₆₇₈₉';
    function cleanInput(raw) {
      return String(raw)
        .trim()
        .replace(/^(?:(?:ω|omega|w)[ -]?YOS|FOS)\s*/i, '')
        .replace(/\\(?:left|right|,|;|!)|\$/g, '')
        .replace(/\\?(?:varepsilon|epsilon)|ϵ/gi, 'ε')
        .replace(/\\?(?:varphi|phi)|ϕ/gi, 'φ')
        .replace(/\\?zeta/gi, 'ζ')
        .replace(/\\?eta/gi, 'η')
        .replace(/\\?omega|[wＷｗ]/gi, 'ω')
        .replace(/[（【\[{]/g, '(')
        .replace(/[）】\]}]/g, ')')
        .replace(/[，、]/g, ',')
        .replace(/＋/g, '+')
        .replace(/\\(?:cdot|times)|[×⋅·＊]/g, '*')
        .replace(/[⁰¹²³⁴⁵⁶⁷⁸⁹]+/gu, s => '^' + [...s].map(x => supDigits.indexOf(x)).join(''))
        .replace(/[₀₁₂₃₄₅₆₇₈₉]/gu, x => String(subDigits.indexOf(x)))
        .replace(/\s*([+,*^_])\s*/g, '$1');
    }
    function strip(s) {
      while (s[0] === '(' && end(s) === ')') {
        let level = 0,
          full = true;
        for (let i = 0; i < s.length - 1; i++) {
          if (s[i] === '(') ++level;
          if (s[i] === ')') --level;
          if (!level) {
            full = false;
            break;
          }
        }
        if (!full) break;
        s = s.slice(1, -1).trim();
      }
      return s;
    }
    function splitInput(s) {
      let level = 0,
        begin = 0;
      const out = [];
      for (let i = 0; i < s.length; i++) {
        if (s[i] === '(') ++level;
        if (s[i] === ')' && --level < 0) fail('多余的右括号');
        if (!level && s[i] === ',') {
          out.push(s.slice(begin, i).trim());
          begin = i + 1;
        }
      }
      if (level) fail('缺少右括号');
      out.push(s.slice(begin).trim());
      return out.length === 1 ? s.split(/\s+/) : out;
    }
    function parseLabel(raw) {
      const s = raw
        .replace(/\s/g, '')
        .replace(/[eE]/g, 'ε')
        .replace(/[zZ]/g, 'ζ')
        .replace(/[hH]/g, 'η')
        .replace(/[pP]/g, 'φ');
      let i = 0,
        depth = 0;
      const digit = () => s[i] >= '0' && s[i] <= '9';
      const eat = t => s[i] === t && ++i > 0;
      function need(t) {
        if (!eat(t)) fail('在 ' + s + ' 的位置 ' + (i + 1) + ' 需要 ' + t);
      }
      function nat() {
        const start = i;
        while (digit()) i++;
        if (start === i) fail('在 ' + s + ' 的位置 ' + (i + 1) + ' 需要自然数');
        return BigInt(s.slice(start, i));
      }
      function primary() {
        if (++depth > 512) fail('输入项的嵌套超过 512 层');
        const a = atom();
        --depth;
        return a;
      }
      function atom() {
        if (eat('(')) {
          const a = sum();
          need(')');
          return a;
        }
        if (eat('ω')) return W;
        const d = ' εζη'.indexOf(s[i]);
        if (d > 0) {
          ++i;
          const underscore = eat('_');
          // 复合下标推荐写 ε_(ω^ω)，外幂则写 (εω)^ω。
          const x = !underscore && s[i] === 'ω' && s[i + 1] === '^' ? power() : primary();
          return phi(d, x);
        }
        if (eat('φ')) {
          const sub = eat('_');
          if (!sub) need('(');
          const par = sub && eat('(');
          const k = Number(nat());
          if (!Number.isSafeInteger(k)) fail('φ 的阶数过大');
          if (par) need(')');
          if (sub) need('(');
          else need(',');
          const x = sum();
          need(')');
          return phi(k, x);
        }
        return number(nat());
      }
      function power() {
        const q = primary();
        return eat('^') ? pow(q, power()) : q;
      }
      function product() {
        let x = power();
        while (eat('*') || digit()) x = mul(x, power());
        return x;
      }
      function sum() {
        let x = product();
        while (eat('+')) x = add(x, product());
        return x;
      }
      const a = sum();
      if (i !== s.length) fail('无法识别 ' + s.slice(i) + '，请检查运算符和下标');
      return a;
    }
    // 排版。把 ω^(B·q+r) 写成 B^q · ω^r（B 为主导的正阶不动点）。
    // 例如指数 ε0+ω、ε0·2、ε0·ω 分别给出 ε0·ω^ω、ε0²、ε0^ω。
    function principal(a) {
      while (a.length) {
        const t = a[0];
        if (t[0]) return [[t[0], t[1], 1n]];
        a = t[1];
      }
      return Z;
    }
    function divideByFixed(a, b) {
      const q = [];
      let j = 0;
      while (j < a.length) {
        const e = logAtom(a[j]);
        if (ordCmp(e, b) < 0) break;
        let x = e;
        if (atomCmp(e[0], b[0]) === 0) {
          const [d, v, k] = e[0];
          x = k === 1n ? e.slice(1) : [[d, v, k - 1n], ...e.slice(1)];
        }
        const h = wExp(x)[0];
        q.push([h[0], h[1], a[j][2]]);
        j++;
      }
      return [q, a.slice(j)];
    }

    function typeset(a, mode = 'plain', full = false) {
      const html = mode === 'html',
        tex = mode === 'tex';
      const w = tex ? '\\omega' : 'ω',
        times = tex ? '\\cdot ' : '×';
      const veblen = tex ? '\\varphi' : 'φ';
      const signs = tex ? ['', '\\varepsilon', '\\zeta', '\\eta'] : ['', 'ε', 'ζ', 'η'];
      function power(base, x) {
        const [s, p] = fmt(x);
        return [
          base + (tex ? '^{' + s + '}' : html ? '<sup>' + s + '</sup>' : p < 3 ? '^(' + s + ')' : '^' + s),
          3,
        ];
      }
      function term(d, x) {
        if (!d && !x.length) return ['1', 4];
        if (full || d > 3) return [veblen + '(' + d + ',' + fmt(x)[0] + ')', 4];
        if (d) {
          const [s, p] = fmt(x);
          const ix = tex ? '_{' + s + '}' : html ? '<sub>' + s + '</sub>' : p === 4 ? s : '_(' + s + ')';
          return [signs[d] + ix, 4];
        }
        if (isOne(x)) return [w, 4];
        const base = principal(x);
        if (!base.length) return power(w, x);
        const [q, r] = divideByFixed(x, base);
        let bs = fmt(base)[0];
        if (!html && !tex && !isOne(q) && bs.endsWith('ω')) bs = '(' + bs + ')';
        const head = isOne(q) ? [bs, 4] : power(bs, q);
        return r.length ? [head[0] + times + fmt(wExp(r))[0], 2] : head;
      }
      function fmt(a) {
        if (isNat(a)) return [a.length ? String(a[0][2]) : '0', 4];
        let p = 4;
        const pieces = a.map(([d, x, k]) => {
          if (!d && !x.length) return String(k);
          const t = term(d, x);
          p = k === 1n ? t[1] : 2;
          return t[0] + (k === 1n ? '' : times + k);
        });
        return [pieces.join('+'), a.length === 1 ? p : 1];
      }
      return fmt(a)[0];
    }
    // 可选的输入与核对窗口。基本列、比较、接枝和嵌套读写都不调用这个模块。
    function packed(f) {
      const answer = [];
      for (const [d, sub] of f) {
        const a = [d, packed(sub), 1n];
        if (answer.length && atomCmp(end(answer), a) === 0) end(answer)[2]++;
        else answer.push(a);
      }
      return answer;
    }
    function wide(a, lim = { count: 0 }) {
      const f = [];
      for (const [d, sub, k] of a) {
        if (d > 512 || k > 100000n || (lim.count += Number(k)) > 250000) fail('序数标签过长');
        const t = [d, wide(sub, lim)];
        for (let i = 0; i < Number(k); i++) f.push(t);
      }
      return f;
    }
    return {
      text: (f, m = 'plain', full = false) => typeset(packed(f), m, full),
      from: s => wide(parseLabel(s)),
      split: splitInput,
      strip,
      clean: cleanInput,
    };
  })();
  // 输入可以混写序数、内序列、H(k)。普通嵌套数字只经过括号解析。
  const bach = [1, W1, [1, 2, 2]],
    buch = [1, W1, [1, 2, 3]],
    gamma = [1, W1, D2, [1, 2, 1, 2, 1, 2]];
  // MHO 只保留旧四项输入的含义，不影响展开和初始树。
  const phiLimit = [1, W1, D2, [...D2, 1]];
  const namedTerms = { BHO: bach, BO: buch, Γ0: gamma, SHO: BB, MHO: BB.concat([phiLimit]) };
  function alias(s, state = { terms: new Map(), ctx: { count: 0 } }) {
    if (/^(?:Λ|∞|limit|极限|lim)$/i.test(s)) return infinity;
    const path = /^(?:Λ|∞|limit|极限|lim)((?:@\d+)+)$/i.exec(s);
    if (path) {
      const cuts = path[1].slice(1).split('@');
      if (cuts.length > 512) fail('基本列下标过多');
      let a = infinity;
      for (const k of cuts) a = basic(a, Number(k), false, state.ctx);
      return a;
    }
    let m = /^[Hh](?:\((\d+)\)|(\d+))((?:@\d+)*)$/.exec(s);
    if (m) {
      let a = tower(Number(m[1] || m[2]));
      if (m[3]) {
        const path = m[3].slice(1).split('@');
        if (path.length > 512) fail('基本列下标过多');
        let key = 'H(' + Number(m[1] || m[2]) + ')';
        for (const j of path) {
          key += '[' + j + ']';
          if (!state.terms.has(key)) {
            a = basic(a, Number(j), false, state.ctx);
            state.terms.set(key, a);
          } else a = state.terms.get(key);
        }
      }
      return a;
    }
    if (/^(?:φ\(ω,0\)|φ_?ω\(0\)|φ_?\(ω\)\(0\))$/i.test(s)) return phiLimit;
    if (/^(?:gamma0|Γ_?0)$/i.test(s)) return gamma;
    const key = s.toUpperCase();
    if (Object.hasOwn(namedTerms, key)) return namedTerms[key];
  }
  function parseMixed(source) {
    // NER 的输入框采用纯文本。这里也接受本记号在三种可输入视图中输出的公式。
    const original = String(source)
      .trim()
      .replace(/^\$\$?([\s\S]*?)\$\$?$/, '$1')
      .trim()
      .replace(/\\Lambda\b/g, 'Λ')
      .replace(/\\Gamma\s*_\s*(?:\{0\}|0)/g, 'Γ0')
      .replace(/\\mathrm\{(SHO|MHO|BHO|BO)\}/g, '$1');
    if (!original || original === '0' || original === '()' || original === '∅') return [];
    if (original.length > 2000000) fail('输入过长');
    if (
      /^[0-9,()、，（）【】[\]\s]+$/u.test(original) &&
      /[,、，()（）【】[\]]/u.test(original) &&
      !/\d\s+\d/u.test(original)
    )
      return normal(read(original));
    const sourceWithCuts = original.replace(
      /(H(?:\(\d+\)|\d+)|Λ|∞|limit|极限|lim)((?:\[\d+\])+)/gi,
      (_, h, c) => h + c.replace(/\[(\d+)\]/g, '@$1')
    );
    const cleaned = names
      .clean(sourceWithCuts)
      .replace(/\s*,\s*/g, ',')
      .replace(/\(\s+/g, '(')
      .replace(/\s+\)/g, ')');
    const cache = { terms: new Map(), ctx: { count: 0 } };
    const single = alias(cleaned, cache);
    if (single) return single;
    const strip = s => names.strip(s.trim());
    function pieces(t) {
      let a = [],
        start = 0,
        bal = 0;
      for (let j = 0; j <= t.length; j++) {
        if (j === t.length || (!bal && (t[j] === ',' || /\s/.test(t[j])))) {
          const part = t.slice(start, j).trim();
          if (part) a.push(part);
          else if (t[j] === ',' || j === t.length) fail('序列中有空项');
          start = j + 1;
          continue;
        }
        if (t[j] === '(') bal++;
        if (t[j] === ')' && --bal < 0) fail('多余的右括号');
      }
      if (bal) fail('缺少右括号');
      return a;
    }
    // 以高阶名称开头的和。按外层加号拆开，每个尾项仍按独立内词读取。
    function highSum(item) {
      if (!item.includes('+')) return;
      let bal = 0;
      for (let i = 0; i < item.length; i++) {
        if (item[i] === '(') bal++;
        if (item[i] === ')') bal--;
        if (!bal && item[i] === '+') {
          const a = alias(strip(item.slice(0, i)), cache);
          if (!a || isTop(a) || finiteTerm(a) || !a.every(bare)) return;
          const f = names.from(item.slice(i + 1));
          if (!f.length) return a;
          return a.concat(unpack(checkedTerm(f)));
        }
      }
    }
    function parseLevel(t, depth) {
      if (depth > 512) fail('括号过深');
      const a = pieces(t).map(item => {
        const sub = alias(item, cache) ?? highSum(item);
        if (sub) {
          if (isTop(sub)) fail('形式上界不能作为内部项');
          return sub;
        }
        if (/^\d+$/.test(item)) {
          const v = Number(item);
          if (!Number.isSafeInteger(v) || v < 1 || v > 100000) fail('项内只能使用有限正整数');
          return v;
        }
        const inside = strip(item);
        if (inside !== item && pieces(inside).length > 1) return parseLevel(inside, depth + 1);
        const f = names.from(item);
        if (!f.length) fail('序列内不含 0');
        return checkedTerm(f);
      });
      if (a.length > 1 && /^(?:H\(?\d+\)?(?:@\d+)*|SHO|MHO)(?:,|\s)/i.test(t) && Array.isArray(a[0]))
        return a[0].concat(a.slice(1));
      return a;
    }
    const t = strip(cleaned),
      v = alias(t, cache);
    if (v) return v;
    const a = parseLevel(t, 0);
    if (a.length === 1 && Array.isArray(a[0])) return normal(a[0]);
    return normal(a);
  }
  // 原文、HTML 和 LaTeX 都直接从同一个内项读出，分别缓存，避免串用展示结果。
  const labelCache = { plain: new WeakMap(), html: new WeakMap(), tex: new WeakMap() };
  const topLabel = style => (style === 'tex' ? '\\Lambda' : 'Λ');
  const romanLabel = (name, style) => (style === 'tex' ? '\\mathrm{' + name + '}' : name);
  function itemName(y, style = 'plain') {
    if (!Array.isArray(y)) return String(y);
    const wordMarks = labelCache[style];
    if (wordMarks.has(y)) return wordMarks.get(y);
    let label = '';
    if (same(y, BB)) label = romanLabel('SHO', style);
    else if (same(y, phiLimit)) label = style === 'tex' ? '\\varphi(\\omega,0)' : 'φ(ω,0)';
    else if (same(y, bach)) label = romanLabel('BHO', style);
    else if (same(y, buch)) label = romanLabel('BO', style);
    else if (same(y, gamma))
      label = style === 'tex' ? '\\Gamma_{0}' : style === 'html' ? 'Γ<sub>0</sub>' : 'Γ0';
    else if (finiteTerm(y)) {
      try {
        const f = readTerm(y),
          v = unpack(forestTerm(f));
        if (same(y, v) || baseCmp(v, y) === 0) label = names.text(f, style);
      } catch {}
    } else if (y.every(bare)) {
      const i = y.indexOf(1, 1);
      if (i > 0) {
        const a = y.slice(0, i),
          b = y.slice(i),
          name = itemName(a, style);
        if (name && !finiteTerm(a) && finiteTerm(b)) {
          const t = readTerm(b);
          if (same(b, unpack(forestTerm(t)))) label = name + '+' + names.text(t, style);
        }
      }
    }
    wordMarks.set(y, label);
    return label;
  }
  // 从结构识别 H(d)[n]，不在对象上记录生成历史。反向输入时仍用同一条基本列计算。
  const firstCuts = new WeakMap();
  function firstCut(x) {
    if (!Array.isArray(x) || x.length < 3 || level(x) >= 0) return null;
    if (firstCuts.has(x)) return firstCuts.get(x);
    let answer = null;
    if (above(x)) {
      let s = 3;
      while (s < x.length && level(x[s]) === s - 3) s++;
      if (s < x.length) {
        const d = s - 2;
        let ok = true;
        for (let j = s; j < x.length; j++) {
          const z = firstCut(x[j]);
          if (!z || z.d !== d - 1 || z.n !== j - s + 1) {
            ok = false;
            break;
          }
        }
        if (ok) answer = { d, n: x.length - s };
      }
    } else if (
      x[0] === 1 &&
      same(x[1], W1) &&
      x.slice(2).every((a, i) => Array.isArray(a) && a.length === i + 3 && a.every((u, j) => u === j + 1))
    ) {
      answer = { d: 0, n: x.length - 2 };
    }
    firstCuts.set(x, answer);
    return answer;
  }
  // 短写 H(k) 只是共享了先前出现的前缀。展开核心只读有限的内序列。
  function render(x, mode = 'nested', style = 'plain', depth = 0, ctx = { count: 0 }) {
    if (!x.length) return '0';
    if (isTop(x)) return topLabel(style);
    const k = level(x),
      terse = mode === 'short',
      numbered = mode !== 'nested';
    if (k >= (terse ? 1 : 5) || (k === 0 && terse)) return 'H(' + k + ')';
    if (k < 0 && above(x)) {
      const f = firstCut(x);
      if (f && f.d >= (terse ? 2 : 5)) return 'H(' + f.d + ')[' + f.n + ']';
      if (!f && displayPaths.has(x) && level(x[7]) === 4) return displayPaths.get(x);
    }
    if (depth > 512) fail('显示的括号过深');
    if (!above(x)) {
      if (!numbered) return plain(x);
      return x.map(a => names.text(readTerm(a), style)).join(',');
    }
    let start = 3;
    while (start < x.length && level(x[start]) === start - 3) start++;
    if (start - 3 < (terse ? 1 : 5)) start = 3;
    const v =
      start > 3
        ? ['H(' + (start - 3) + ')']
        : numbered
          ? BB.map(a => names.text(readTerm(a), style))
          : ['1', '(1,2)', '(1,(1,2))'];
    for (let i = start; i < x.length; i++) {
      const a = x[i];
      if (!Array.isArray(a)) {
        v.push(String(a));
        continue;
      }
      if (++ctx.count > 300000) fail('单次显示过长，请使用较短的前缀');
      if (numbered) {
        const name = itemName(a, style);
        if (name && (mode === 'terms' || !same(a, BB))) {
          v.push(name);
          continue;
        }
      }
      const z = render(a, mode, style, depth + 1, ctx);
      v.push(/^H\(\d+\)(?:\[\d+\])*$/.test(z) || z === 'MHO' ? z : '(' + z + ')');
    }
    return v.join(',');
  }
  function showNested(x) {
    return render(x);
  }
  function showOrd(x) {
    return render(x, 'ordinal');
  }
  function showShort(x) {
    return render(x, 'short');
  }
  function asOneTerm(x, style = 'plain') {
    if (isTop(x)) return topLabel(style);
    if (!x.length) return '0';
    const named = itemName(x, style);
    if (named) return named;
    // 作为一个序数项读时，继承的前缀可以被吸收。可逆的输入视图始终保留这些前缀。
    if (finiteTerm(x)) {
      try {
        return names.text(readTerm(x), style);
      } catch {}
    }
    return '(' + render(x, 'terms', style) + ')';
  }
  // 仅供核对低段旧表示。下列错层与三角化步骤取自原 FOS-SHO.js，展开核心不调用。
  const classic = (() => {
    const sign = sgn,
      last = end,
      bad = fail,
      rank = (c, j) => c[j] || 0,
      colCmp = (a, b) => lex(a, b, sgn),
      coord = (i, j) => [i + 1, j].join(',');
    function seek(P, i, j, smaller) {
      let p = j ? P[i][j - 1] : i - 1;
      // 同层父指针跳过的候选都不小于当前候选。
      while (p != null && p >= 0) {
        if (smaller(p)) return p;
        p = P[p][j];
      }
      bad(coord(i, j) + ' 缺少父项');
    }

    function parents(m) {
      const P = [];
      for (let i = 0; i < m.length; i++) {
        const ps = [];
        P.push(ps);
        for (let j = 0; j < m[i].length; ++j) {
          const d = m[i][j];
          const p = seek(P, i, j, k => rank(m[k], j) < d);
          if (rank(m[p], j) + 1 !== d) bad(coord(i, j) + ' 父链长度不连续');
          ps.push(p);
        }
      }
      return P;
    }

    const U = [1],
      V = [2],
      W = [1, 1],
      G = [2, 1];
    function shiftPrefix(col, len, by) {
      const c = col.slice();
      for (let j = 0; j < len; ++j) c[j] = rank(col, j) + by;
      while (c.length && !last(c)) c.pop();
      return c;
    }
    function largerThanRest(prefix, m, start) {
      for (let i = 0; i < prefix.length; i++) {
        if (start + i >= m.length) return true;
        const d = colCmp(prefix[i], m[start + i]);
        if (d) return d > 0;
      }
      return false;
    }
    function toTriangle(m) {
      const out = [];
      for (let i = 0; i < m.length; ++i) {
        out.push(m[i]);
        if (m[i].length) continue;
        // 空列后直到下一个 (0) 或 (1) 之前为一块。有限尾可能已经带有这块的副本。
        let end = i + 1;
        const block = [U];
        while (end < m.length && colCmp(m[end], W) >= 0) block.push(shiftPrefix(m[end++], 1, 1));
        if (block.length === 1) continue;
        block.push(V);
        if (largerThanRest(block, m, end)) for (let j = 0; j < block.length - 1; j++) out.push(block[j]);
        i = end - 1;
      }
      return out;
    }
    function fromTriangle(t) {
      const m = [];
      for (let i = 0; i < t.length; ++i) {
        m.push(t[i]);
        if (t[i].length || i + 2 >= t.length || colCmp(t[i + 1], U) || colCmp(t[i + 2], G) < 0) continue;
        let end = i + 2;
        while (end < t.length && colCmp(t[end], G) >= 0) m.push(shiftPrefix(t[end++], 1, -1));
        if (end === t.length || colCmp(t[end], V)) i = end - 1;
      }
      return m;
    }

    function yValues(t) {
      const P = parents(t),
        values = [];
      for (let i = 0; i < t.length; ++i) {
        const col = [];
        let v = 1n;
        col[t[i].length] = v;
        for (let j = t[i].length - 1; j >= 0; --j) {
          const prev = values[P[i][j]][j];
          if (prev == null) bad('这里需要 1-Y 的提取操作，超出本脚本范围');
          v += prev;
          col[j] = v;
        }
        values.push(col);
      }
      return { P, values };
    }

    const rise = c => shiftPrefix(c, c.length + 1, 1);

    // 各列前多少层的祖先链经过 pivot。按列递推，不为每个格子保存祖先集合。
    function support(P, pivot, width, end) {
      const depth = [];
      depth[pivot] = width;
      for (let i = pivot + 1; i < end; ++i) {
        let j = 0;
        while (j < width && j < P[i].length && depth[P[i][j]] > j) ++j;
        depth[i] = j;
      }
      return depth;
    }
    function replaceRange(a, start, end, block) {
      return a.slice(0, start).concat(block, a.slice(end));
    }
    function triangleToBms(t) {
      let a = t.slice();
      for (let x = a.length - 3; x >= 0; --x) {
        const y = x + 1,
          start = x + 2,
          k = a[x].length + 1;
        if (a[y].length !== k || colCmp(a[y], rise(a[x]))) continue;
        const bound = rise(a[y]);
        if (colCmp(a[start], bound) < 0) continue;
        let limit = start + 1;
        while (limit < a.length && colCmp(a[limit], bound) >= 0) ++limit;
        const P = parents(a.slice(0, limit));
        const dep = support(P, y, k, limit);
        const block = [];
        let end = start,
          keep = false;
        while (end < limit) {
          const i = end++,
            d = dep[i],
            col = a[i];
          const stop = d < k && P[i][d] === x;
          const short = stop ? col.slice(0, d + 1) : col;
          block.push(shiftPrefix(short, d, -1));
          keep = (d > 0 && !col[d] && P[i][d - 1] === y) || (stop && !!col[d + 1]);
          if (stop) break;
        }
        if (end < a.length && rank(a[end], 0) >= bound[0]) keep = true;
        a = replaceRange(a, y, keep ? y : end, block);
      }
      return a;
    }

    function ranks(a) {
      const g = openForest(a.map(fold), -1),
        m = [];
      for (let i = 1; i < g.length; i++) {
        const c = g[i],
          r = [];
        for (let j = 2; j < c.length; j++) {
          const p = c[j].left.i;
          if (p === 0) continue;
          r.push(rank(m[p - 1], j - 2) + 1);
        }
        m.push(r);
      }
      return m;
    }
    function matrix(a) {
      if (same(a, BB)) return '(0)(1^ω)';
      if (!a.length) return '0';
      if (a.length > 3000) return undefined;
      const b = triangleToBms(toTriangle(ranks(a)));
      return b.map(c => '(' + (c.length ? c.join(',') : '0') + ')').join('');
    }
    function oldY(x) {
      if (isTop(x) || above(x)) return '此处不用旧列坐标';
      if (!x.length) return '0';
      if (same(x, BB)) return '1,2,5';
      if (isPrincipalStep(x)) return '1,' + x.length;
      if (baseCmp(x, BB) < 0)
        return yValues(toTriangle(ranks(x)))
          .values.map(c => String(c[0]))
          .join(',');
      const z = asBase(x),
        u = runOf(z);
      if (u?.large) return '已压缩的单枝';
      return prepare(z)
        .G.map(c => String(size(c[1].t)))
        .join(',');
    }
    // 原低段输入的规范性条件，只约束写出时能否保留继承的字面形式。
    function canonicalRows(rows) {
      const raw = rows.map(([n, j]) => (j ? [n, j] : n ? [n] : []));
      return same(fromTriangle(toTriangle(raw)), raw);
    }
    return { matrix, oldY, canonicalRows };
  })();
  // NER 只给出 Λ。其余每个节点都通过基本列产生。
  function compactEntry(a) {
    if (!Array.isArray(a)) return String(a);
    const d = level(a);
    if (d >= 0) return 'H(' + d + ')';
    const z = itemName(a);
    if (z) return z;
    return '(' + showShort(a) + ')';
  }
  function safeWidth(t, k = 30) {
    return t.length <= k ? t : t.slice(0, Math.floor(k / 2)) + '…' + t.slice(-Math.floor(k / 2));
  }
  function basisColumns(x, data = {}) {
    if (!x.length) return;
    const raw = asBase(x);
    if (runOf(raw)?.large) return;
    const p = prepare(raw);
    const { G, q } = p;
    if (G.reduce((n, c) => n + c.length, 0) > 6000) return;
    const key = data.current_equiv,
      cut = limitFlag(x) ? pivot(G) : null;
    const shape = G.map((c, i) => {
      let j = q < 0 ? i - 1 : i === 0 ? 0 : i + q;
      let title = j < 0 ? '○' : key === '纯嵌套' ? fmt(x[j]) : names.text(readTerm(x[j]));
      const col = [{ vertical: [], text: '<b>' + safeWidth(title) + '</b>' }];
      for (const a of c.slice(1)) {
        const l = a.left;
        let text = l?.j ? '(' + [l.i + 1, l.j].join(',') + ')' : '·';
        if (a === cut?.p) text = '<b><u>' + text + '</u></b>';
        const target = l?.j ? [l.i, l.j] : undefined;
        col.push({ vertical: a.r, text, leg_target: target });
      }
      return col;
    });
    return {
      shape,
      layout: {
        vertical_compare: placeCmp,
        vertical_display: r => 'r' + r.join(','),
        row_label: r => (r.length ? fmt(r) : '项'),
        separator_count: (a, b) => (b.length ? gap(a, b) + 1 : 0),
        row_height: 38,
      },
      display_html_entry: true,
    };
  }
  function mountain(x, data = {}) {
    if (!x.length) return;
    if (isTop(x))
      return {
        shape: [0, 1, 2, 3, 4].map(i => [
          { vertical: 0, text: '[' + i + ']' },
          { vertical: 1, text: 'H(' + i + ')', leg_target: i ? [i - 1, 0] : undefined },
        ]),
        layout: {
          vertical_compare: sgn,
          vertical_display: String,
          row_label: j => ['下标', '前缀'][j],
          separator_count: () => 0,
          row_height: 38,
        },
      };
    if (!above(x)) return basisColumns(x, data);
    if (x.length > 350) return;
    let info = limitFlag(x) ? shapeOf(x) : null;
    const stack = [];
    const shape = x.map((a, i) => {
      while (stack.length && itemCompare(x[end(stack)], a) >= 0) stack.pop();
      const j = end(stack);
      stack.push(i);
      let title = safeWidth(compactEntry(a));
      if (i === info?.r) title = '<u>' + title + '</u>';
      const role =
        i === info?.r
          ? '根'
          : i === x.length - 1
            ? info
              ? '剪枝'
              : '删去'
            : i === info?.source
              ? '首枝来源'
              : info && info.source >= 0 && i === info.r + 1
                ? '末位下降'
                : info && i > info.r
                  ? info.source < 0
                    ? '原样复制'
                    : '检查继承'
                  : '·';
      return [
        { vertical: 0, text: '<b>' + title + '</b>' },
        { vertical: 1, text: String(i + 1) },
        {
          vertical: 2,
          text: j === undefined ? '·' : String(j + 1),
          leg_target: j === undefined ? undefined : [j, 1],
        },
        { vertical: 3, text: role },
      ];
    });
    return {
      shape,
      layout: {
        vertical_compare: sgn,
        vertical_display: r => 'r' + r,
        row_label: r => ['内项', '列号', '较小左项', '传递'][r],
        separator_count: () => 0,
        row_height: 38,
      },
      display_html_entry: true,
    };
  }
  function draw(x, data) {
    const s = mountain(x, data);
    if (!s || typeof draw_mountain_diagram !== 'function') return;
    let col = 1,
      row = 4;
    for (const a of s.shape)
      for (const e of a) {
        row = Math.max(row, fmt(e.vertical).length);
        col = Math.max(col, e.text.replace(/<[^>]+>/g, '').length);
      }
    const width = Math.max(65, 22 + 9 * col);
    if (width * s.shape.length > 30000) return;
    return draw_mountain_diagram(s.shape, s.layout, {
      column_width: width,
      row_label_width: Math.max(85, 12 + 9 * row),
      outer_padding: 20,
      connector_offset: 12,
      display_html_entry: true,
      invert_vertical: !!data?.invert_vertical,
    });
  }
  function roleText(x) {
    if (isTop(x)) return 'Λ[n] = H(n)';
    if (!x.length) return '空序列';
    if (!limitFlag(x)) return '后继，去掉末项';
    if (isDoubleLayer(x)) return '整层末项的两倍 · 第一份沿用原复制 · 从第二份起系数逐份加一 · 每份 2 项';
    const bl = atBlock(x);
    if (bl)
      return (
        '第 ' +
        (bl.r + 1) +
        ' 项为根 · 每块 ' +
        bl.w +
        ' 项 · 末组 ' +
        bl.d +
        ' 个标记 · 内层从 [' +
        (bl.offset + 1) +
        '] 起' +
        (bl.d > 1 ? '，各删尾 ' + (bl.d - 1) + ' 项' : '') +
        (bl.w > 1 ? (above(x) ? ' · 首枝接枝' : ' · 逐份复制旁枝') : '')
      );
    if (above(x) || isPrincipalStep(x)) {
      const f = shapeOf(x),
        c = openFan(f, { count: 0 });
      const steps = [
        '第 ' + (f.r + 1) + ' 项为根',
        '每块 ' + f.w + ' 项',
        c.repeat ? '复制前驱' : '从内部 [' + c.index + '] 起',
      ];
      if (f.w > 1) {
        if (f.source < 0) steps.push('无可用来源，原样复制');
        else if (f.source === f.r + 1) steps.push('第 ' + (f.source + 1) + ' 项为首枝来源');
        else steps.push('第 ' + (f.r + 2) + ' 项继承第 ' + (f.source + 1) + ' 项，内项末位下降');
      }
      return steps.join(' · ');
    }
    const u = asBase(x);
    if (runOf(u)?.large) return '单枝压缩，按内部基本列取项';
    const q = pivot(prepare(u).G);
    return q ? '根格 (' + [q.p.i + 1, q.p.j] + ') · 每块 ' + q.width + ' 项 · 分隔级 ' + q.d : '去掉末项';
  }
  function auditTerms(x) {
    if (isTop(x)) return [];
    return x.map((t, i) => {
      const v = unpack(t),
        high = above(x) && i >= 3;
      const result = {
        index: i + 1,
        term: Array.isArray(t) ? showNested(v) : String(t),
        ordinal: high ? itemName(t) || compactEntry(t) : names.text(readTerm(t)),
      };
      if (!high || overall(v, BB) <= 0) {
        try {
          const b = classic.matrix(v);
          if (b) result.matrix = b;
        } catch {}
      }
      return result;
    });
  }
  function inspectLevel(x) {
    const rec = { sequence: showOrd(x), nested: showNested(x), short: showShort(x), rule: roleText(x) };
    const b = atBlock(x);
    if (b)
      rec.block = {
        root: b.r + 1,
        width: b.w,
        markers: b.d,
        cutBack: b.d - 1,
        firstInner: b.offset + 1,
        first: compactEntry(squeeze(blockRoot(b.y, b.d, b.offset + 1, { count: 0 }))),
      };
    if (!isTop(x) && x.length < 100) rec.items = auditTerms(x);
    if (limitFlag(x) && !isTop(x) && (above(x) || isPrincipalStep(x))) {
      const tr = {};
      upperFS(x, 2, false, { count: 0 }, tr);
      tr.copies = tr.copies.map(t => ({
        index: t.index,
        term: compactEntry(t.term),
        copied: t.copied.map(compactEntry),
      }));
      rec.fan = tr;
    }
    return rec;
  }
  // NER 会直接把 latex 的返回值交给 KaTeX，公式外不能再包美元符号。
  function sequenceView(mode, plainFn) {
    return {
      plain: plainFn,
      html: x => render(x, mode, 'html'),
      latex: x => render(x, mode, 'tex'),
      from_display: parseMixed,
    };
  }
  function oldYTex(x) {
    const s = classic.oldY(x);
    return /^[0-9,]+$/.test(s) ? s : '\\text{' + s + '}';
  }
  function roleTex(x) {
    if (isTop(x)) return '\\Lambda[n]=H(n)';
    return roleText(x)
      .split(' · ')
      .map(s => '\\text{' + s + '}')
      .join('\\;\\cdot\\;');
  }
  function makeNotation() {
    const input = parseMixed;
    const arg = s => (typeof s === 'string' ? input(s) : s);
    return {
      id: 'fos-ladder-step-tex',
      name: 'FOS · 不动点后继 · 系数逐份加一（LaTeX）',
      simple_name: 'FOS · 系数逐份加一（LaTeX）',
      description: [
        '从 ζ0 起，整层前缀后接末项的两倍时，系数逐份加一。ζ0×2 的第二份为 ζ0×2+εε0,ζ0×3。',
        '对照输入 1,ω,ε0,ζ0,ζ0×2。切换 NER 的展示模式到 LaTeX，取短基本列 [2] 即可比较。',
        '只有初始上界 Λ。Λ[n] 取 H(n)，H(0) 是 1,ω,ε0，每层末尾接上前一层本身。',
        '输入 Λ[1][1][1][2] 可逐步取短基本列。也可输入序数序列、纯嵌套或 H(3)[2]。',
        '允许试算可解析的非标准串，初始树不预置中间节点。序数名仅用于读写。',
        '若末项由一棵足够高的单根树多接一组 d 个标记得到，从这棵树起，第 i 个根取末项的短 [i] 后删尾 d−1 次。左父若已是第 k 个根，就从 k+1 继续。例子为 1,ω,ε0,ζ0,ζ1。',
        '在有限层逐份把新根加一列底单位，再用原山脉规则复制一份旁枝。山脉图展示输入，展开位置注明截去的项数。',
        '按最近较小左项连边，首枝从根起总取第一个孩子。上层复制先核对根的第一个孩子和末项。',
        '回落后要对应首枝上的整条父链。若要再传递，同一内部前缀下的末位必须比此前每一次都小。',
        '接枝只取严格升高的单根。在较浅层取整列及整项都同值的实际写法，否则这一项原样复制。',
        '山脉图下划线表示复制根。可在“展开位置”查看继承源。',
      ],
      init: () => [infinity],
      is_limit: limitFlag,
      compare: overall,
      FS: (x, n) => basic(x, n),
      FS_alter: (x, n) => basic(x, n, true),
      FS_equiv: {
        '内项递归（短）': (x, n) => basic(x, n, false, { count: 0, mode: 'inner' }),
        '旧段逐格核对（短）': (x, n) => basic(x, n, false, { count: 0, mode: 'graph' }),
      },
      display: { name: '序数序列', ...sequenceView('ordinal', showOrd) },
      display_equiv: {
        纯嵌套: sequenceView('nested', showNested),
        层缩写: sequenceView('short', showShort),
        '整串作为一项（只读）': {
          plain: x => asOneTerm(x),
          html: x => asOneTerm(x, 'html'),
          latex: x => asOneTerm(x, 'tex'),
        },
        '旧列坐标（只读）': { plain: classic.oldY, latex: oldYTex },
        '展开位置（只读）': { plain: roleText, latex: roleTex },
      },
      mountain_view: mountain,
      draw_diagram: {
        default_data: { invert_vertical: false },
        draw_diagram: draw,
        handle_action: (s, a) =>
          a.type === 'scroll' && ['up', 'down'].includes(a.direction)
            ? { ...s, invert_vertical: a.direction === 'down' }
            : null,
      },
      debug: {
        parse: input,
        nested: x => showNested(arg(x)),
        ordinal: x => showOrd(arg(x)),
        expandText: (x, n = 1, long = false) => showOrd(basic(arg(x), n, long)),
        expandNested: (x, n = 1, long = false) => showNested(basic(arg(x), n, long)),
        inspect: x => inspectLevel(arg(x)),
        asTerm: x =>
          asOneTerm(typeof x === 'string' && /^[1-9]\d{0,4}$/.test(x) ? unpack(Number(x)) : arg(x)),
        oldY: x => classic.oldY(arg(x)),
        byGraph: (x, n = 1, long = false) => basic(arg(x), n, long, { count: 0, mode: 'graph' }),
        byInner: (x, n = 1, long = false) => basic(arg(x), n, long, { count: 0, mode: 'inner' }),
        ladder: d => publicBase(seed(d)),
        tower,
      },
    };
  }
  // NER 保存批注时用普通 JSON，不保留共享引用。大词在接口处写成可逆的输入串，
  // 需要比较或展开时还原为内序列。数学核心不依赖这层转换。
  function forStorage(nt) {
    const costs = new WeakMap(),
      recentWords = new Map(),
      max = 24000;
    function cost(x) {
      if (!Array.isArray(x)) return 1;
      if (costs.has(x)) return costs.get(x);
      let n = 1;
      for (const a of x) {
        n += cost(a);
        if (n > max) break;
      }
      costs.set(x, n);
      return n;
    }
    function rememberWord(s, x) {
      if (recentWords.size >= 12) recentWords.delete(recentWords.keys().next().value);
      recentWords.set(s, x);
      return x;
    }
    function receive(v) {
      if (typeof v !== 'string') return v;
      if (recentWords.has(v)) return recentWords.get(v);
      return rememberWord(v, nt.display.from_display(v));
    }
    function send(x) {
      if (!above(x) || cost(x) <= max) return x;
      const s = showNested(x);
      if (s.length > 2000000) fail('大式子的缩写仍超过输入长度上限');
      // 日常计算和手工串接仍然得到原生数组。只有 JSON 序列化时才写短串。
      if (!Object.hasOwn(x, 'toJSON'))
        Object.defineProperty(x, 'toJSON', { enumerable: false, value: () => s });
      return x;
    }
    const wrap =
      f =>
      (v, ...args) =>
        f(receive(v), ...args);
    const stepWith = f => (v, n) => send(f(receive(v), n));
    const view = d => ({
      ...d,
      plain: wrap(d.plain),
      ...(d.html ? { html: wrap(d.html) } : {}),
      ...(d.latex ? { latex: wrap(d.latex) } : {}),
      ...(d.from_display ? { from_display: s => send(d.from_display(s)) } : {}),
    });
    const map = (o, f) => Object.fromEntries(Object.entries(o).map(([k, v]) => [k, f(v)]));
    return {
      ...nt,
      compare: (u, v) => nt.compare(receive(u), receive(v)),
      is_limit: wrap(nt.is_limit),
      FS: stepWith(nt.FS),
      FS_alter: stepWith(nt.FS_alter),
      FS_equiv: map(nt.FS_equiv, stepWith),
      display: view(nt.display),
      display_equiv: map(nt.display_equiv, view),
      mountain_view: wrap(nt.mountain_view),
      draw_diagram: { ...nt.draw_diagram, draw_diagram: wrap(nt.draw_diagram.draw_diagram) },
    };
  }
  register_notation(forStorage(makeNotation()));
})();
