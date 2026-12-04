# `liveness.py` with each call's argument registers narrowed to those its callee reads: a callee's arity is the set of
# `a0`..`a7` live at its own template's entry, computed the same way bottom-up over the call graph (a callee in a cycle,
# or without a template, reads all eight). A callee that never returns (a panic, `halt`) reads none for the caller's
# purposes: its arguments only shape the panic, never a post.
#
#   python3 -I liveness_arity.py TEMPLATE.lean [LABEL ...]
#
# Calls given a frame address use the `SRET` and `PTRIN` tables below. A callee's name resolves through its caller's
# own `Link` instance (`«name» := ⟨Idx.Mod.Path, ...⟩` in `Rv64mc/GenF/Link/*.lean`, in the caller's namespace) to
# `Rv64mc/GenF/Tmpl/Mod/Path.lean`. Standard library only.
import glob, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import liveness  # noqa: E402

NORETURN = {'panicBoundsCheck', 'sliceIndexFail', 'capacityOverflow', 'halt', 'panicFmt', 'handleError'}
liveness.NORET.extend(sorted(f for f in NORETURN if f not in liveness.NORET))

# Frame bytes a callee touches through a pointer argument, when the argument is `sp + c` at the call: `SRET` the bytes
# it writes at `a0` before the caller reads them (its result: a `Vec` 24, a `Result` with a `Vec` and an `E` 40, a
# `WhirConfig` 64), `PTRIN` the bytes it reads through an argument register (`Subspace` 48, a moved `Vec` 24, an
# `Option<E>` 24, two slices 32, a closure's environment 24, a `RawVec` 16). From the callees' Rust signatures and
# templates.
SRET = {'allocateFirstFit': 24, 'powers': 24, 'deriveConfig': 64, 'subspaceRoots': 24, 'nextScalars': 24,
        'readOod': 40, 'sampleQueries': 24, 'merkle': 24, 'at': 24, 'closure0': 24, 'fromElemGlobal': 24,
        'sumcheck': 40, 'concat': 24, 'evaluate': 24, 'multilinearEvalE': 24}
PTRIN = {'at': {'x11': 48}, 'foldRow': {'x10': 24}, 'fromElemGlobal': {'x11': 24}, 'concat': {'x11': 32},
         'closure1': {'x10': 24}, 'rawVecE_GrowOne': {'x10': 16}, 'rawVecFoldRound_GrowOne': {'x10': 16},
         'rawVecGluedClaim_GrowOne': {'x10': 16}}


def frame_args(ins, lab):
    """Each call's argument registers that hold `sp + c`, from the straight-line code before it (up to the previous
    call or a branch target); a register set otherwise there is not `sp + c`."""
    targets = {lab[x[1]] for x in ins if x[0] == 'goto'} | {lab[x[2]] for x in ins if x[0] == 'cond'}
    out = {}
    for k, x in enumerate(ins):
        if x[0] != 'call':
            continue
        m = re.search(r'\[L\.«?(\w+?)»?\.idx\]', x[1])
        regs, j = {}, k - 1
        while j >= 0 and ins[j][0] != 'call':
            y = ins[j]
            if y[0] in ('set', 'load') and y[1] in liveness.ARGS and y[1] not in regs:
                c = liveness.sp_off(y[2]) if y[0] == 'set' else None
                regs[y[1]] = c
            if j in targets:
                break
            j -= 1
        out[k] = (m.group(1) if m else None, {r: c for r, c in regs.items() if c is not None})
    return out


def callmem_of(ins, lab):
    cm, unknown = {}, []
    for k, (name, regs) in frame_args(ins, lab).items():
        kill = [(regs['x10'], SRET[name])] if name in SRET and 'x10' in regs else []
        gen = []
        for r, w in PTRIN.get(name, {}).items():
            if r in regs:
                gen.append((regs[r], w))
            else:
                unknown.append((k, name, r))
        for r, c in regs.items():
            if not ((r == 'x10' and name in SRET) or r in PTRIN.get(name, {})):
                unknown.append((k, name, r))
        cm[k] = (kill, gen)
    return cm, unknown


def opts_of(arity, frame=False, obj=None):
    """`liveness.analyse`'s options from callee arities (each a set of `a`-registers, given as the count up to the
    highest: a superset where the set has a gap) and, with `frame`, the `SRET` and `PTRIN` tables as `--out` and
    `--arg` declarations, `obj` the objects at `sp + c` read through a frame pointer stored in another."""
    o = {'arity': {n: max([int(r[1:]) - 10 for r in s] or [-1]) + 1 for n, s in arity.items()}}
    if frame:
        o.update(frame=True, obj=dict(obj or {}), out={(n, 0): b for n, b in SRET.items()},
                 arg={(n, int(r[1:]) - 10): b for n, d in PTRIN.items() for r, b in d.items()})
    return o


def link_map(gen, path):
    """The `Link` instance of `path`'s template: its callees' names to their modules (each caller has its own, and one
    name can name different functions in different callers)."""
    ns = re.search(r'^namespace (\S+)$', open(path).read(), re.M).group(1)
    for f in glob.glob(os.path.join(gen, 'Link', '**', '*.lean'), recursive=True):
        text = open(f).read()
        m = re.search(r'^namespace %s$(.*?)^end %s$' % (re.escape(ns), re.escape(ns)), text, re.M | re.S)
        if m:
            return {n: i for n, i in re.findall(r'«?(\w+)»? := ⟨Idx\.([\w.]+),', m.group(1))}
    return {}


def callees(path):
    return sorted(set(re.findall(r'\[L\.«?(\w+?)»?\.idx\]', open(path).read())))


def tmpl_of(gen, path, c):
    mod = link_map(gen, path).get(c)
    t = os.path.join(gen, 'Tmpl', *mod.split('.')) + '.lean' if mod else None
    return t if t and os.path.exists(t) else None


def arities(gen, path, memo, busy):
    """The arity of every callee of `path`, each from its own template's entry liveness under its callees' arities."""
    out = {}
    for c in callees(path):
        if c in NORETURN:
            out[c] = set()
            continue
        t = tmpl_of(gen, path, c)
        key = t or c
        if key not in memo:
            if t is None or t in busy:
                memo[key] = set(liveness.ARGS)
            else:
                busy.add(t)
                sub = arities(gen, t, memo, busy)
                busy.discard(t)
                ins, lab = liveness.parse(t)
                live = liveness.analyse(ins, lab, opts_of(sub))[0]
                memo[key] = live[lab[min(lab)]][0] & set(liveness.ARGS)
        out[c] = memo[key]
    return out


def main():
    path, want = sys.argv[1], [int(a) for a in sys.argv[2:]]
    gen = os.path.join(os.path.dirname(os.path.abspath(path)).split('/Tmpl/')[0])
    arity = arities(gen, path, {}, {os.path.abspath(path)})
    key = lambda r: int(r[1:])
    print('callee arities (a-registers live at the callee entry): %s' % '; '.join(
        '%s %s' % (c, ' '.join(sorted(arity[c], key=key)) or '-')
        for c in callees(path)))
    ins, lab = liveness.parse(path)
    cm, unknown = callmem_of(ins, lab)
    print('frame pointers passed to callees and not modelled (none means every one is in SRET or PTRIN): %s' % (
        ', '.join('%s at %d (%s)' % (n, k, r) for k, n, r in unknown) or 'none'))
    live, delta, esc, _ = liveness.analyse(ins, lab, opts_of(arity, frame=True))
    for l in want or sorted(lab):
        k = lab[l]
        r, s = live[k]
        print('label %d: regs %s; frame slots (sp + off, bytes) %s' % (
            l, ' '.join('%s/%s' % (x, liveness.NAMES.get(x, x)) for x in sorted(r, key=key)) or '-',
            ' '.join('0x%x:%d%s' % (o - delta[k], w, '*' if any(e <= o < e + liveness.ESC for e in esc) else '')
                     for o, w in sorted(s)) or '-'))


if __name__ == '__main__':
    main()
