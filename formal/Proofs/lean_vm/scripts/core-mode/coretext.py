"""The guest's core IR as the generators read it: each function's body, parsed from its pack's Lean text
(`Pack/*/Core*.lean`)."""
import collections
import re, glob, os, functools
HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_VM = os.path.normpath(os.path.join(HERE, '..', '..'))
ROOT = os.path.join(LEAN_VM, 'LeanVM', 'Guest')
TOK = re.compile(r'\s*(?:("(?:[^"\\]|\\.)*")|(::|:=|\+\+|[()\[\],⟨⟩{}])|([A-Za-z_.][A-Za-z0-9_.!?\']*)|(0x[0-9a-fA-F]+|\d+))')


def tokens(s):
    """`s`'s tokens, `(kind, value)`: every character but whitespace in one."""
    out = []
    append = out.append
    match = TOK.match
    i, n = 0, len(s)
    while i < n:
        m = match(s, i)
        if not m:
            if s[i:].strip() == '':
                break
            raise ValueError(s[i:i + 60])
        i = m.end()
        # the one alternative that matched
        g = m.lastindex
        v = m.group(g)
        if g == 1:
            append(('s', v[1:-1]))
        elif g == 2:
            append(('p', v))
        elif g == 3:
            append(('i', v))
        else:
            append(('n', int(v, 0)))
    return out


_END = ('e', None)


class P:
    """A term: `expr := cons ('++' cons)*`, `cons := app ('::' cons)?`, `app := atom+`. The tokens end with `_END`, which
    `peek` gives past the last."""

    def __init__(self, toks):
        self.t, self.k, self.n = toks + [_END], 0, len(toks)

    def peek(self):
        return self.t[self.k]

    def eat(self, v):
        assert self.t[self.k] == ('p', v), (self.t[self.k], v, self.t[max(0, self.k - 5):self.k + 5])
        self.k += 1

    def expr(self):
        xs = [self.cons()]
        while self.t[self.k] == ('p', '++'):
            self.k += 1
            xs.append(self.cons())
        return xs[0] if len(xs) == 1 else ('++', xs)

    def cons(self):
        hs = [self.app()]
        while self.t[self.k] == ('p', '::'):
            self.k += 1
            hs.append(self.app())
        if len(hs) == 1:
            return hs[0]
        if hs[-1] == ('list', []):
            return ('list', hs[:-1])
        return ('++', [('list', hs[:-1]), hs[-1]])

    def app(self):
        xs = [self.atom()]
        t = self.t
        while True:
            k, v = t[self.k]
            if k == 's' or k == 'i' or k == 'n' or (k == 'p' and v in ('(', '[', '⟨', '{')):
                xs.append(self.atom())
            else:
                break
        return xs[0] if len(xs) == 1 else ('app', xs[0], xs[1:])

    def seq(self, close):
        xs = []
        t = self.t
        if t[self.k] == ('p', close):
            self.k += 1
            return xs
        while True:
            xs.append(self.expr())
            if t[self.k] == ('p', ','):
                self.k += 1
                continue
            self.eat(close)
            return xs

    def fields(self):
        """A structure instance's `field := term` pairs, after its `{`."""
        xs = []
        t = self.t
        if t[self.k] == ('p', '}'):
            self.k += 1
            return xs
        while True:
            k, v = t[self.k]
            assert k == 'i', t[self.k]
            self.k += 1
            self.eat(':=')
            xs.append((v, self.expr()))
            if t[self.k] == ('p', ','):
                self.k += 1
                continue
            self.eat('}')
            return xs

    def atom(self):
        k, v = self.t[self.k]
        self.k += 1
        if k == 'p':
            if v == '(':
                xs = self.seq(')')
                return xs[0] if len(xs) == 1 else ('tuple', xs)
            if v == '[':
                return ('list', self.seq(']'))
            if v == '⟨':
                return ('tuple', self.seq('⟩'))
            if v == '{':
                return ('struct', self.fields())
            raise ValueError((k, v))
        if k == 's':
            return ('str', v)
        if k == 'n':
            return v
        if k == 'i':
            return ('id', v)
        raise ValueError((k, v))


def parse(s):
    p = P(tokens(s))
    e = p.expr()
    assert p.k == p.n, p.t[p.k:p.k + 10]
    return e


def as_list(e, env):
    """A list term, its named parts resolved in `env`."""
    if isinstance(e, tuple) and e[0] == 'list':
        return e[1]
    if isinstance(e, tuple) and e[0] == '++':
        out = []
        for x in e[1]:
            out += as_list(x, env)
        return out
    if isinstance(e, tuple) and e[0] == 'id':
        return as_list(env(e[1]), env)
    if isinstance(e, tuple) and e[0] == 'app' and e[1] == ('id', 'Core.flatR') and len(e[2]) == 1:
        return as_list(('++', as_list(e[2][0], env)), env)
    raise ValueError(e)


def head(e):
    """The constructor of an application or a bare constructor, and its arguments."""
    if isinstance(e, tuple) and e[0] == 'app':
        return e[1][1], e[2]
    if isinstance(e, tuple) and e[0] == 'id':
        return e[1], []
    raise ValueError(e)


def val(e):
    """A value's index: `.n i` or `⟨path, tag, idx⟩`."""
    h, a = head(e) if not (isinstance(e, tuple) and e[0] == 'tuple') else ('tuple', e[1])
    if h == '.n':
        return a[0]
    if h == 'tuple':
        return a[2]
    raise ValueError(e)


def vals(e, env):
    return [val(x) for x in as_list(e, env)]


def dest(e, env):
    h, a = head(e)
    if h == '.stack':
        return ('stack', vals(a[0], env))
    if h == '.heap':
        return ('heap', val(a[0]), a[1], a[2])
    raise ValueError(e)


def core_hint(e, env):
    h, a = head(e)
    if h == '.witness':
        return ('witness', a[0][1], dest(a[1], env))
    if h == '.bits':
        return ('bits', val(a[0]), a[1], a[2], dest(a[3], env))
    if h == '.bitsExp':
        return ('bitsExp', val(a[0]), a[1], dest(a[2], env))
    if h == '.digitsExp':
        sc = a[5]
        if sc == ('id', 'none'):
            sc = None
        else:
            sh, sa = head(sc)
            assert sh == 'some'
            sc = val(sa[0])
        return ('digitsExp', val(a[0]), a[1], a[2], a[3], a[4], sc, dest(a[6], env))
    if h == '.windowsExp':
        return ('windowsExp', val(a[0]), a[1], a[2], a[3], dest(a[4], env))
    if h == '.limbs':
        return ('limbs', val(a[0]), vals(a[1], env))
    if h == '.log2Ceil':
        return ('log2Ceil', dest(a[0], env), a[1], a[2], val(a[3]))
    if h == '.inverse':
        return ('inverse', val(a[0]), val(a[1]))
    if h == '.alloc':
        return ('alloc', val(a[0]), a[1])
    if h == '.allocDyn':
        return ('allocDyn', val(a[0]), val(a[1]))
    raise ValueError(h)


# ---- the core IR, parsed once: `core_fn`

def _bool(e):
    return e == ('id', 'true')


def _word(e):
    """A word `(word c0 c1)` or `(word c0 c1 c2)` as `(c0, c1 + 2^64·c2)`: in `K` exactly when the second is `0`."""
    h, a = head(e)
    assert h == 'word', e
    return (a[0], a[1] | (a[2] << 64 if len(a) > 2 else 0))


KF_BITS = ('odd', 'outOdd', 'val', 'state', 'two')


class KF(collections.namedtuple('KF', KF_BITS + ('place',))):
    """A `KECCAK`'s flags (`KeccakFlagBits`): the five bits, then `place`, `None` or `0..7`."""


def kf(**bits):
    """The flags with the bits `bits` set, the others clear."""
    d = {k: False for k in KF_BITS}
    d.update(place=None)
    d.update(bits)
    return KF(**d)


def keccak_flags(e):
    """A `KECCAK`'s flags term `(.mk { val := true, place := some 3, ... })` (or `KeccakFlags.mk`) as a
    `KF`."""
    h, a = head(e)
    # the generated data's validity proof, rfl, after the bits
    if len(a) == 2 and a[1] == ('id', 'rfl'):
        a = a[:1]
    assert h in ('.mk', 'KeccakFlags.mk') and len(a) == 1 and a[0][0] == 'struct', e
    d = {}
    for k, v in a[0][1]:
        if k == 'place':
            hs, av = head(v)
            assert hs == 'some' and len(av) == 1, v
            d[k] = av[0]
        else:
            assert k in KF_BITS, k
            d[k] = _bool(v)
    return kf(**d)


def core_atom(e, env):
    """An atom as `Core.Atom`, values by number: `('const', x, word)`, `('add'|'mul', x, a, b)`, `('copy', x, a)`,
    `('load', p, o, w)`, `('assertEq', a, b)`, `('assertNe', a, b, c)`, `('rangeCheck', ...)`, `('assertInK', a, b)`,
    `('keccak', ins, outs, flags)` (`keccak_flags`; `ins` the seventeen read values, `outs` the cells written),
    `('frameAddr', x, xs)`,
    `('hint', core_hint)`, `('touch', p, o)`."""
    h, a = head(e)
    k = h[1:]
    if k == 'const':
        return ('const', val(a[0]), _word(a[1]))
    if k in ('add', 'mul'):
        return (k, val(a[0]), val(a[1]), val(a[2]))
    if k == 'copy':
        return ('copy', val(a[0]), val(a[1]))
    if k == 'load':
        return ('load', val(a[0]), val(a[1]), a[2])
    if k == 'assertEq':
        return ('assertEq', val(a[0]), val(a[1]))
    if k == 'assertNe':
        return ('assertNe', val(a[0]), val(a[1]), val(a[2]))
    if k == 'rangeCheck':
        return ('rangeCheck',) + tuple(val(x) for x in a[:5])
    if k == 'assertInK':
        return ('assertInK', val(a[0]), val(a[1]))
    if k == 'keccak':
        return ('keccak', vals(a[0], env), vals(a[1], env), keccak_flags(a[2]))
    if k == 'frameAddr':
        return ('frameAddr', val(a[0]), vals(a[1], env))
    if k == 'hint':
        return ('hint', core_hint(a[0], env))
    if k == 'touch':
        return ('touch', val(a[0]), val(a[1]))
    raise ValueError(k)


@functools.cache
def id_names():
    """The compiler's name of each function by its index (`Core.FnId`, from `1`), in `NameStrings.lean`'s order."""
    return [None] + re.findall(r'abbrev «[^»]+» : String := "([^"]*)"', read_text(ROOT + '/Data/NameStrings.lean'))


def fn_name(i):
    """The compiler's name of the function of index `i`."""
    return id_names()[i]


@functools.cache
def name_ids():
    """Each function's index (`Core.FnId`) by its compiler's name."""
    return {n: i for i, n in enumerate(id_names()) if n is not None}


def fn_id(name):
    """The index (`Core.FnId`) of the function of the compiler's name `name`."""
    return name_ids()[name]


def core_stmt(e, env):
    """A statement: `('a', atom)`, `('ite', c, zero, nonzero)`, `('match', x, arms)`, `('call', f, args, rets)`,
    `('callIf', c, f, args)`, `('dispatch', x, fs, args, rets)`, `('ret', vs)`, its callees by the compiler's name
    (`fn_name` of their index)."""
    h, a = head(e)
    if h == '.atom':
        return ('a', core_atom(a[0], env))
    if h == '.ite':
        return ('ite', val(a[0]), core_block(a[1], env), core_block(a[2], env))
    if h == '.match_':
        return ('match', val(a[0]), [core_block(x, env) for x in as_list(a[1], env)])
    if h == '.call':
        return ('call', fn_name(a[0]), vals(a[1], env), vals(a[2], env))
    if h == '.callIf':
        return ('callIf', val(a[0]), fn_name(a[1]), vals(a[2], env))
    if h == '.dispatch':
        return ('dispatch', val(a[0]), [fn_name(x) for x in as_list(a[1], env)], vals(a[2], env), vals(a[3], env))
    if h == '.ret':
        return ('ret', vals(a[0], env))
    raise ValueError(h)


def core_block(e, env):
    return [core_stmt(x, env) for x in as_list(e, env)]


def core_fn(text):
    """A function's core text (`core_texts`) parsed: its parameters, body and compiled name."""
    i = text.index('namespace core')
    ds = defs(text[i:])
    cache = {}

    def env(n):
        if n not in cache:
            cache[n] = parse(ds[n])
        return cache[n]
    params = vals(parse(re.search(r'params := (.*)', text).group(1)), env)
    name = fn_name(int(re.search(r'id := (\d+)', text).group(1)))
    return params, core_block(env('body'), env), name


DEF = re.compile(r'^(?:noncomputable )?def (\w+) : ([^\n]*?) :=', re.M)


def defs(text):
    """The definitions of a namespace's text, by name: their terms' text."""
    ms = list(DEF.finditer(text))
    out = {}
    for i, m in enumerate(ms):
        end = ms[i + 1].start() if i + 1 < len(ms) else len(text)
        body = text[m.end():end]
        body = re.split(r'\n/--|\nend\b|\nnamespace |\n@\[|\nopen ', body)[0]
        # `data% t` (`Guest/DataLit.lean`) is the literal `t`
        out[m.group(1)] = re.sub(r'^\s*data% ', ' ', body)
    return out


# ---- the generated packs, read once

_TEXTS = {}


def read_text(p):
    if p not in _TEXTS:
        with open(p, encoding='utf-8') as fh:
            _TEXTS[p] = fh.read().replace('data% ', '')  # the data literals' `data%` (`Guest/DataLit.lean`)
    return _TEXTS[p]


def core_paths():
    """The packs' core modules, by pack and module number (`Core`, `Core1`, `Core2`, ...)."""
    return sorted(glob.glob(ROOT + '/Pack/*/Core*.lean'),
                  key=lambda p: (p.split('/')[-2], int(os.path.basename(p)[4:-5] or 0)))


CORE_NS = re.compile(r'^namespace LeanVM\.Guest\.Fn\.«([^»]+)»\n(.*?)^end LeanVM\.Guest\.Fn\.«\1»$', re.M | re.S)


def core_blocks():
    """Each function's namespace blocks in the packs' core modules, by stable name: `[(pack, module, text)]`, in
    module order."""
    out = {}
    for p in core_paths():
        pack, mod = p.split('/')[-2], os.path.basename(p)[:-5]
        for m in CORE_NS.finditer(read_text(p)):
            out.setdefault(m.group(1), []).append((pack, mod, m.group(2)))
    return out


def own_packs():
    """The functions with a pack of their own (`Pack/<key>/`), their core over its `Core*.lean`."""
    return {os.path.basename(os.path.dirname(d)) for d in glob.glob(ROOT + '/Pack/*/')
            if not re.fullmatch(r'P\d+', os.path.basename(os.path.dirname(d)))}


@functools.cache
def core_texts():
    """Each function's core text, by stable name: its block of its pack's `Core.lean`, or, with a pack of its own,
    all its pack's core modules."""
    out = {}
    own = own_packs()
    paths = core_paths()
    for p in paths:
        if p.split('/')[-2] not in own and os.path.basename(p) == 'Core.lean':
            for m in CORE_NS.finditer(read_text(p)):
                out[m.group(1)] = m.group(2)
    for p in paths:
        pack = p.split('/')[-2]
        if pack in own:
            out[pack] = out.get(pack, '') + read_text(p)
    return out
