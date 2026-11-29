"""The Lean emitter's check of the choices `gen.py` writes, test-only and outside the build: for each pack, a file
stating `Emit.emitOk` (and `tablesOk`) of each of its functions at its choices, decided by the kernel
(`decide +kernel`), compiled by `lean` against an existing build of `aggregation` (`LEAN_PATH`, with
`Aggregation.Guest.Emit.*` built). Prints the functions whose check fails. A function `conform.py` puts on the local pass
(a selector `Emit.selOk` does not bound) is left out and counted apart.

Callees are written by their index (`Core.FnId`).

Usage: python3 -I scripts/emit/lean_check.py OUT_DIR [--jobs N] [--only F ...] [--packs P ...]"""
import collections
import concurrent.futures
import glob
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen as G  # noqa: E402

LEAN_VM = os.path.normpath(os.path.join(HERE, '..', '..'))


def lit_list(xs):
    return '[' + ', '.join(xs) + ']'


def plumb_lit(p):
    return '(.%s %s)' % (p[0], ' '.join(str(x) for x in p[1:]))


def site_lit(s):
    fs = []
    if s['pre']:
        fs.append('pre := %s' % lit_list(plumb_lit(p) for p in s['pre']))
    if s['mid']:
        fs.append('mid := %s' % lit_list(plumb_lit(p) for p in s['mid']))
    for f in ('cells', 'tgts', 'chain', 'sel'):
        if s.get(f):
            fs.append('%s := %s' % (f, lit_list(str(x) for x in s[f])))
    if s['form']:
        fs.append('form := %d' % s['form'])
    if s['tbl']:
        fs.append('tbl := %d' % s['tbl'])
    return '{ %s }' % ', '.join(fs) if fs else '{}'


def callees(body, out):
    for s in body:
        if s[0] == 'call':
            out.add(s[1])
        elif s[0] == 'callIf':
            out.add(s[2])
        elif s[0] == 'dispatch':
            out.update(s[2])
        elif s[0] == 'ite':
            callees(s[2], out), callees(s[3], out)
        elif s[0] == 'match':
            for a in s[2]:
                callees(a, out)
    return out


def theorem(prog, k, i):
    D = prog.D
    params, body = D['core'][k]
    c = D['comp'][k]
    X = prog.ctx(k)
    sites, fp0 = G.choices(prog, k)
    ents = lit_list('(%d, %d)' % (G.BD.fn_id(f), X.entries[f]) for f in sorted(callees(body, set())))
    pre = lit_list('(%d, %d)' % p for p in X.pre)
    ctx = '⟨%d, %s, Data.powTree, %s, %d, %d, %s⟩' % (
        X.entry, 'true' if X.main else 'false', ents, X.halt, X.tbl_base, pre)
    ch = '⟨%s, %s, %d, %d⟩' % (lit_list(str(x) for x in c['locs']), lit_list(site_lit(s) for s in sites),
                              D['fs'][k], fp0)
    return ('theorem emit_%d : emitOk %s Fn.«%s».core %s Fn.«%s».code.chunks.flatten = true := by decide +kernel\n'
            % (i, ctx, k, ch, k))


def core_modules():
    """The module stating each function's `core`, by stable name."""
    out = {}
    for p in glob.glob(os.path.join(LEAN_VM, 'Aggregation', 'Guest', 'Pack', '*', 'Core*.lean')):
        mod = 'Aggregation.Guest.Pack.«%s».%s' % (os.path.basename(os.path.dirname(p)), os.path.basename(p)[:-5])
        t = open(p).read()
        parts = re.split(r'^namespace LeanVM\.Guest\.Fn\.«([^»]+)»$', t, flags=re.M)
        for k, seg in zip(parts[1::2], parts[2::2]):
            if 'def core : Core.Fn' in seg:
                out[k] = mod
    return out


def pack_file(prog, pack, fns, cores):
    mods = ['Aggregation.Guest.Emit.Check', 'Aggregation.Guest.Data.Pows', 'Aggregation.Guest.Pack.«%s».Bundle' % pack]
    mods += sorted(set(cores[k] for k in fns))
    hdr = (''.join('import %s\n' % m for m in mods) +
           '\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
           'open LeanVM.Guest LeanVM.Guest.Emit LeanVM.Guest.Exec\n\n')
    return hdr + ''.join('-- %s\n%s' % (k, theorem(prog, k, i)) for i, k in enumerate(fns))


def run(path):
    p = subprocess.run(['lean', path], capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def main(argv):
    out = argv[0]
    jobs = int(argv[argv.index('--jobs') + 1]) if '--jobs' in argv else 8
    only = None
    if '--only' in argv:
        only = set(a for a in argv[argv.index('--only') + 1:] if not a.startswith('--'))
    packs_only = None
    if '--packs' in argv:
        packs_only = set(a for a in argv[argv.index('--packs') + 1:] if not a.startswith('--'))
    os.makedirs(out, exist_ok=True)
    prog = G.Prog(G.load())
    sys.path.insert(0, os.path.join(LEAN_VM, 'scripts', 'core-mode'))
    import compiled
    md = compiled.load()
    import conform
    packs = collections.defaultdict(list)
    local = []
    for m in md['fns'].values():
        if (only is None or m['ns'] in only) and (packs_only is None or m['pack'] in packs_only):
            ok, _, det = conform.check(prog, m['ns'])
            if ok and det[1]:
                local.append(m['ns'])
                continue
            packs[m['pack']].append(m['ns'])
    files = {}
    cores = core_modules()
    for pack, fns in packs.items():
        fns.sort(key=lambda k: prog.D['comp'][k]['entry'])
        path = os.path.join(out, 'Emit_%s.lean' % re.sub(r'\W', '_', pack))
        with open(path, 'w') as f:
            f.write(pack_file(prog, pack, fns, cores))
        files[path] = fns
    bad = []
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        for path, (rc, log) in zip(files, ex.map(run, files)):
            fns = files[path]
            failed = set(int(i) for i in re.findall(r'emit_(\d+)', log))
            if rc != 0 and not failed:
                print('== %s: lean failed\n%s' % (path, log[-2000:]))
                bad += fns
                continue
            for i in sorted(failed):
                print('== %s: %s fails' % (path, fns[i]))
                bad.append(fns[i])
    n = sum(len(v) for v in files.values())
    print('lean: %d of %d functions pass emitOk, %d on the local pass' % (n - len(bad), n, len(local)))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
