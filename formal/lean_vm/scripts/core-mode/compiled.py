"""What the core route's generators read of the guest beyond its core IR (`coreir.py`): the powers of `g` its
constants name; and the Lean literals the generators print and read back. The packs' one reader is
`scripts/bridge-cert/data.py` (`BD`)."""
import re, os, sys, functools
HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_VM = os.path.normpath(os.path.join(HERE, '..', '..'))
ROOT = os.path.join(LEAN_VM, 'LeanVM', 'Guest')
BRIDGE = os.path.join(os.path.dirname(HERE), 'bridge-cert')
if BRIDGE not in sys.path:
    sys.path.append(BRIDGE)
import data as BD  # noqa: E402


def load():
    ins_re=re.compile(r'\(\.(\w+) ([^()]*)\)')
    fns={}
    for name, (pack, blk) in BD.bundle_blocks().items():
        ds=BD.defs(blk)
        nm,entry,cnt,cl=BD.code_of(blk)
        code=[(im.group(1),im.group(2).split()) for c in cl for im in ins_re.finditer(ds[c])]
        assert len(code)==cnt,(nm,len(code),cnt)
        fns[nm]=dict(name=nm,entry=entry,count=cnt,code=code,pack=pack,ns=name)
    for b in sorted(glob.glob(ROOT+'/Pack/*/Sig.lean')):
        s=open(b).read()
        # each signature by its function's index (`Check.Sig.id`)
        for m in re.finditer(r'def sig : Check.Sig :=\s*⟨(\d+), (\d+|Fn\.«[^»]+»\.entry), (\d+), (\d+),',s):
            nm=BD.fn_name(int(m.group(1)))
            fns[nm]['nargs']=int(m.group(3)); fns[nm]['nret']=int(m.group(4))
    # the hints by pc, as the bridge reads them (`data.isa_hint`)
    hints = {pc: hs for A in BD.advice().values() for pc, hs in A['hints']}
    g = open(os.path.join(ROOT, 'Data', 'Pows.lean')).read()
    pows = {int(k): int(e) for k, e in re.findall(r'\.node (\d+) (\d+)', g)}
    t = open(os.path.join(STATEMENT, 'Data', 'Bytecode00.lean')).read()
    blk = t[t.index('def f0c0'):]
    t0 = open(os.path.join(ROOT, 'Data', 'Functions.lean')).read()
    n0 = int(re.search(r'def f0 : CompiledFunction :=\s*⟨"[^"]*", \d+, (\d+)', t0).group(1))
    f0 = [(int(a), int(b)) for a, b, _ in re.findall(r'\.setConstant \(a (\d+)\) \(k (\d+) (\d+)\)', blk)][:n0]
    assert len(f0) == n0, 'the jump table is not the first %d instructions of Bytecode00 as SETs' % n0
    jt = {s: pows.get(k) for s, k in f0}
    return dict(fns=fns, hints=hints, pows=pows, jt=jt)


def gmul2(x):
    """`x · g` in `K` (`g` the field's `X`, reduced by `X^64 + X^4 + X^3 + X + 1`, `Core/Pow.lean`'s `reduceN`)."""
    x <<= 1
    return x ^ ((1 << 64) | 0x1B) if x >> 64 else x


@functools.cache
def dlog():
    """`{K.ofBits k: e}` for every `g^e`, `e < POW_BOUND`."""
    out, x = {}, 1
    for e in range(POW_BOUND):
        out.setdefault(x, e)
        x = gmul2(x)
    return out


@functools.cache
def fn_pows():
    """Each function's constants that are powers of `g` (`word k 0`, `K.ofBits k = g^e`), `{key: {k: e}}`, and the
    pack holding its core (`{key: pack}`)."""
    L = dlog()
    out, home = {}, {}
    for k, bs in BD.core_blocks().items():
        home[k] = bs[0][0]
        out[k] = {x: L[x] for _, _, text in bs for x in map(int, WORD.findall(text)) if x in L}
    return out, home


def pows():
    """The powers of `g` the guest's constants name, `{k: e}`."""
    return {x: e for ps in fn_pows()[0].values() for x, e in ps.items()}


# ---- Lean literals, and printed ones read back

def tokens(s):
    return re.findall(r'⟨|⟩|\[|\]|\(|\)|,|[A-Za-z_.][A-Za-z_.0-9]*|\d+', s)


def parse(s):
    """A printed Lean term of `Mode.Sig`'s parts as Python: anonymous constructors as tuples, lists as
    lists, `.c a b` as `('c', a, b)`, `List.flatten l` flattened."""
    ts = tokens(s); pos = [0]

    def term():
        t = ts[pos[0]]
        if t == '⟨':
            pos[0] += 1; out = []
            while ts[pos[0]] != '⟩':
                out.append(app())
                if ts[pos[0]] == ',': pos[0] += 1
            pos[0] += 1
            return tuple(out)
        if t == '[':
            pos[0] += 1; out = []
            while ts[pos[0]] != ']':
                out.append(app())
                if ts[pos[0]] == ',': pos[0] += 1
            pos[0] += 1
            return out
        if t == '(':
            pos[0] += 1; vs = [app()]
            while ts[pos[0]] == ',':
                pos[0] += 1; vs.append(app())
            assert ts[pos[0]] == ')', (s, pos[0]); pos[0] += 1
            return vs[0] if len(vs) == 1 else tuple(vs)
        pos[0] += 1
        if t.isdigit(): return int(t)
        return ('id', t)

    def app():
        head = term()
        args = []
        while pos[0] < len(ts) and ts[pos[0]] not in (',', ')', ']', '⟩'):
            args.append(term())
        if not args: return head
        h = head[1]
        if h == 'List.flatten': return [x for l in args[0] for x in l]
        return (h.lstrip('.'),) + tuple(args)

    return app()


def split_top(s):
    out = []; depth = 0; cur = ''
    for ch in s:
        if ch in '⟨([{': depth += 1
        if ch in '⟩)]}': depth -= 1
        if ch == ',' and depth == 0: out.append(cur.strip()); cur = ''
        else: cur += ch
    out.append(cur.strip())
    return out


LONG = 16


def nat(n): return str(n)


def base(b): return '(.fr %d)' % b[1] if b[0] == 'fr' else '(.hp %d %d)' % (b[1], b[2])


def mono(m): return '⟨%d, %d, [%s]⟩' % (m[0], m[1], ', '.join('(%s, %d)' % (base(b), e) for b, e in m[2]))


def idx(i): return '(.num %d)' % i[1] if i[0] == 'num' else '(.ex %s %d)' % (base(i[1]), i[2])


def rng(r): return '⟨%s, %s, %s, %d, %d⟩' % (mono(r[0]), idx(r[1]), idx(r[2]), r[3], r[4])


def lst(xs, f=nat):
    """A list literal, a long one as `List.flatten` of lists of at most `LONG`, nested."""
    xs = list(xs)
    if len(xs) <= LONG: return '[%s]' % ', '.join(f(x) for x in xs)
    parts = [xs[i:i + LONG] for i in range(0, len(xs), LONG)]

    def tree(ps):
        if len(ps) == 1: return '[%s]' % ', '.join(f(x) for x in ps[0])
        step = LONG
        while len(ps) > step * LONG: step *= LONG
        groups = [ps[i:i + step] for i in range(0, len(ps), step)] if len(ps) > LONG else [[p] for p in ps]
        return '(List.flatten [%s])' % ', '.join(tree(g) for g in groups)
    return tree(parts)


def res(r):
    """A residual (`Mode.Res`)."""
    if r[0] == 'lt': return '(.lt %s %s)' % (idx(r[1]), idx(r[2]))
    if r[0] == 'sub': return '(.sub %s %s)' % (rng(r[1]), lst(r[2], rng))
    if r[0] == 'name': return '(.name %d)' % r[1]
    return '(.nz %d)' % r[1]


def trie(entries, val):
    """A literal `Exec.Trie`: key `0` at the root, `2m+1` at key `m` of the left child, `2m+2` at the
    right one's."""
    return bigTrie(None, None, entries, val, None)


# a literal trie's subtree longer than this is a definition of its own (`bigTrie`)
BIG = 40000


def bigTrie(name, typ, entries, val, defs):
    """`trie`, each subtree longer than `BIG` a definition `{name}{k}` of its own, written to `defs` (none if `defs` is
    None)."""
    def build(es):
        if not es: return '.nil'
        here = None; left = []; right = []
        for k, v in es:
            if k == 0: here = v
            elif k % 2 == 1: left.append((k // 2, v))
            else: right.append((k // 2 - 1, v))
        t = '(.node %s %s %s)' % ('none' if here is None else '(some %s)' % val(here), build(left), build(right))
        if defs is not None and len(t) > BIG:
            d = '%s%d' % (name, len(defs))
            defs.append('noncomputable def %s : Exec.Trie (%s) :=\n  %s\n\n' % (d, typ, t))
            return d
        return t
    return build(sorted(entries.items()))


def wrap(text, width=100):
    """Long lines broken at spaces (no generated string literal holds one), the rest indented: Lean's
    positions are slow to compute on very long lines. Linear in the line's length."""
    out = []
    for line in text.split('\n'):
        p, pre = 0, ''
        while len(pre) + len(line) - p > width:
            d = p - len(pre)  # the piece's column 0 in the line
            k = line.rfind(' ', p, d + width)
            if k < 0 or k - d <= 4: k = line.find(' ', d + width)
            if k < 0: break
            out.append(pre + line[p:k]); p, pre = k + 1, '    '
        out.append(pre + line[p:])
    return '\n'.join(out)
