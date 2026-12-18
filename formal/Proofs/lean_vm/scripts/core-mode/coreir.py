"""The guest's core IR, read back from the generated data (`Pack/*/Core*.lean`) for the core route's generators
(`LeanVM/Guest/CoreMode/Assemble.lean`).

`load()` returns a dict: `core`, each core function by stable name, `(params, body)`, statements as tuples
  ('a', atom)              atom = (kind, operands...) as `Core.Atom`, values by number
  ('ite', c, zero, nonzero) ('match', x, arms) ('call', f, args, rets) ('callIf', c, f, args)
  ('dispatch', x, fs, args, rets) ('ret', vs);
`stable`, the stable name of each function's name; `pows`, the powers of `g` its constants name, by their `K` bits
(`compiled.pows`). Parsed once and cached at `$CORE_MODE_CACHE` (default
this tree's `.lake/core-mode-cache.pkl`), with the digest of what the parse reads (`_inputs`): a cache of other inputs
is parsed again.
"""
import os, sys, re, pickle, glob, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import memo  # noqa: E402,F401  (first: it records what the process reads, `memo.py`)
import compiled  # noqa: E402
BD = compiled.BD
CACHE = os.environ.get('CORE_MODE_CACHE', os.path.join(HERE, '..', '..', '.lake', 'core-mode-cache.pkl'))
sys.setrecursionlimit(1000000)


_GUEST = os.path.join(HERE, '..', '..', 'LeanVM', 'Guest')
# what the parse reads: the packs' cores (`data.core_texts`, `compiled.fn_pows`), and the parsing scripts
INPUTS = [os.path.join(_GUEST, 'Pack', '*', 'Core*.lean'), os.path.join(HERE, 'coreir.py'),
          os.path.join(HERE, 'compiled.py'), os.path.join(HERE, '..', 'bridge-cert', 'data.py')]


def _inputs():
    """The digest of what the parse reads (`INPUTS`)."""
    h = hashlib.sha256()
    for p in sorted(f for pat in INPUTS for f in glob.glob(pat)):
        h.update(os.path.relpath(p, HERE).encode() + b'\0')
        with open(p, 'rb') as fh:
            h.update(hashlib.sha256(fh.read()).digest())
    return h.hexdigest()


def load():
    key = _inputs()
    if os.path.exists(CACHE):
        with open(CACHE, 'rb') as f:
            cached = pickle.load(f)
        if cached.get('key') == key:
            return cached
    texts = BD.core_texts()
    fns, names = {}, {}
    # each function's text parsed on its own, in worker processes (`pmap.py`)
    from pmap import pmap
    for (k, _), (params, body, nm) in zip(texts.items(), pmap(BD.core_fn, list(texts.values()))):
        fns[k] = (params, body)
        names[nm] = k
    out = dict(key=key, core=fns, stable=names, pows=compiled.pows(),
               core_text_lines={k: t.count('\n') for k, t in texts.items()})
    # written whole, then renamed: generators running at once read a complete cache or none
    tmp = '%s.%d' % (CACHE, os.getpid())
    os.makedirs(os.path.dirname(os.path.abspath(CACHE)), exist_ok=True)
    with open(tmp, 'wb') as f:
        pickle.dump(out, f)
    os.replace(tmp, CACHE)
    return out


def pack_of():
    """Each function's pack and the module of it that defines its `core` (`Pack/<pack>/Core*.lean`: a split body's
    parts come first, in no order), `(pack, module)`."""
    out = {}
    for k, bs in BD.core_blocks().items():
        has = [(pack, mod) for pack, mod, text in bs if re.search(r'^noncomputable def core : Core\.Fn', text, re.M)]
        out[k] = has[0] if has else bs[0][:2]
    return out


def frame_runs(body):
    """A `frameAddr` atom in the body, nested statements included: a function whose frame walk the core route checks
    itself, with the frame run cells the walk's states hold at its returns or its tail call (`frameCoreK`)."""
    for s in body:
        if s[0] == 'a' and s[1][0] == 'frameAddr':
            return True
        if s[0] == 'ite' and (frame_runs(s[2]) or frame_runs(s[3])):
            return True
        if s[0] == 'match' and any(frame_runs(a) for a in s[2]):
            return True
    return False
