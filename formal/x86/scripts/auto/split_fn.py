#!/usr/bin/env python3
"""Split a function's proof into independent steps (`X86/Auto/Split.lean`).

Input: a JSON interface (`--spec`) naming the function, its contract, its interface cuts (by label or directive,
each with its parameter type and measure) and the callees' contract hypotheses. The script reads the function's
generated code (`X86/Code/F/<fn>.lean`), computes each cut's step (the directives it runs, its targets: the cuts it
reaches without passing another one, or the return; its calls and inner loops) and writes:

- `<P>O<c>.lean` per cut: the step's obligation `S<c> k : Prop` (a `StepOk` from cut `c` to its targets), importing
  only the invariant modules of `c` and its targets, so a revision of one invariant rebuilds only the steps that
  name it;
- `<P>Asm.lean`: the table (`Ix`, `cs`, `succ`, `ent`) and the contract from the steps by `spec_of_cuts`;
- step stubs `<P>S<c>.lean` in `--stubs DIR` (outside the tree: they do not build until proved);
- `--inv`: the invariant modules' templates `<P>Inv<c>.lean` (never overwritten);
- the step queue (`--queue FILE`, Markdown): span, calls, inner loops, targets, status.

Spec fields: fn, prefix, ns, code (path of the generated code, default X86/Code/F/<fn>.lean), opens, variables
(section binders), pre, post (the contract's Pre and Post as functions, `ADDefs.Pre K Kc`, `Post K`), params (extra
binders of the steps and the assembly, e.g. `(K Kc : Nat)`), cutargs (a cut's arguments, default `k m`), hyps
(hypotheses every step takes, e.g. `(hlibc : Alloc.Libc)`), imports (modules every obligation imports: the contract,
the callees' hypotheses), callees ({symbol substring: [name, type]}: the hypothesis a step takes when its span calls
that callee), cuts ([{name, at (label `.L_n` or directive), P, inv_import (default `<P>Inv<name>`), targets
(optional, overriding the computed ones)}]). Cut `E` is the entry (directive 0). Example:
`scripts/auto/split/ADS.json`. Run it on a build copy (it reads the generated code).
"""
import argparse
import json
import os
import re
import sys

LINE = 120


def die(msg):
    print('split_fn: ' + msg, file=sys.stderr)
    sys.exit(1)


def parse_code(path):
    """The directives of a generated code module, in order: (kind, text)."""
    ds = []
    for line in open(path):
        s = line.lstrip()
        if not s.startswith('@Kraken.Directive'):
            continue
        c = line.rfind('  -- ')
        t = line[c + 5:].strip() if c >= 0 else ''
        if s.startswith('@Kraken.Directive.label'):
            ds.append(('label', t.rstrip(':')))
        else:
            ds.append(('instr', t))
    if not ds:
        die('no directives in ' + path)
    return ds


def short_label(lab, fn):
    """`.L<fn>_5` as `.L_5`."""
    return lab.replace('.L' + fn + '_', '.L_')


def cfg(ds):
    """Successors of each directive, the calls (callee symbol) and the exits (`ret`, `trap`)."""
    labels = {t: i for i, (k, t) in enumerate(ds) if k == 'label'}
    succ, call, ext = {}, {}, {}
    for i, (k, t) in enumerate(ds):
        nxt = [i + 1] if i + 1 < len(ds) else []
        if k == 'label':
            succ[i] = nxt
            continue
        op = t.split()[0] if t else ''
        arg = t.split()[1] if len(t.split()) > 1 else ''
        if op in ('retq', 'ret'):
            succ[i], ext[i] = [], 'ret'
        elif op == 'ud2':
            succ[i], ext[i] = [], 'trap'
        elif op in ('jmp', 'jmpq'):
            if arg.startswith('*'):
                die(f'directive {i}: indirect jump ({t}); give the cut successors by hand')
            succ[i] = [labels[arg]]
        elif op.startswith('j'):
            succ[i] = [labels[arg]] + nxt
        elif op in ('callq', 'call'):
            call[i] = arg
            succ[i] = nxt
        else:
            succ[i] = nxt
    return labels, succ, call, ext


def step_of(src, cut_at, succ, call, ext):
    """The step from directive `src`: directives run, targets (cut directives or 'ret'), calls, back edges."""
    seen, tg, calls, traps = set(), [], [], 0
    stack = [src]
    order = []
    while stack:
        i = stack.pop()
        if i in seen:
            continue
        seen.add(i)
        order.append(i)
        if i in call:
            calls.append((i, call[i]))
        if ext.get(i) == 'ret' and 'ret' not in tg:
            tg.append('ret')
        if ext.get(i) == 'trap':
            traps += 1
        for j in succ.get(i, []):
            if j in cut_at:
                if j not in tg:
                    tg.append(j)
            else:
                stack.append(j)
    inner = sum(1 for i in seen for j in succ.get(i, []) if j in seen and j <= i and j != src)
    return {'dirs': sorted(seen), 'targets': tg, 'calls': sorted(calls), 'traps': traps, 'inner': inner}


def resolve(at, labels, fn, ds):
    if isinstance(at, int):
        return at
    full = at if at.startswith('.L' + fn) else at.replace('.L_', '.L' + fn + '_', 1)
    if full not in labels:
        die('no label ' + at)
    return labels[full]


def squeeze(s):
    """Single spaces inside each line, its indentation kept."""
    out = []
    for line in s.split('\n'):
        ind = len(line) - len(line.lstrip(' '))
        out.append(line[:ind] + re.sub(r' {2,}', ' ', line[ind:]))
    return '\n'.join(out)


def wrap(s, ind='    '):
    """Wrap a long Lean line, preferring a break before a binder `(`."""
    out = []
    for line in s.split('\n'):
        while len(line) > LINE:
            k = line.rfind(' (', 0, LINE)
            if k <= len(ind):
                k = line.rfind(' ', 0, LINE)
            if k <= len(ind):
                break
            out.append(line[:k])
            line = ind + line[k + 1:].lstrip()
        out.append(line)
    return '\n'.join(out)


def callee_hyps(spec, calls):
    hs = []
    for _, sym in calls:
        for key, (name, ty) in spec.get('callees', {}).items():
            if key in sym and (name, ty) not in hs:
                hs.append((name, ty))
    return hs


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--spec', required=True)
    ap.add_argument('--root', default='.', help='formal/x86')
    ap.add_argument('--out', default=None, help='directory of the generated modules (default X86/Auto)')
    ap.add_argument('--stubs', default=None, help='directory of the step stubs (not built)')
    ap.add_argument('--inv', action='store_true', help='write the invariant templates that do not exist')
    ap.add_argument('--queue', default=None, help='the step queue (Markdown)')
    ap.add_argument('--print', action='store_true', help='print the steps only')
    a = ap.parse_args()
    spec = json.load(open(a.spec))
    fn, P, ns = spec['fn'], spec['prefix'], spec['ns']
    code = os.path.join(a.root, spec.get('code', f'X86/Code/F/{fn}.lean'))
    ds = parse_code(code)
    labels, succ, call, ext = cfg(ds)
    cuts = [{'name': 'E', 'at': 0, 'P': 'Unit', 'entry': True}] + spec['cuts']
    for c in cuts:
        c['dir'] = resolve(c['at'], labels, fn, ds)
        c.setdefault('inv_import', f'X86.Auto.{P}Inv{c["name"]}')
    cut_at = {c['dir']: c for c in cuts if not c.get('entry')}
    for c in cuts:
        st = step_of(c['dir'], cut_at, succ, call, ext)
        if c.get('targets'):
            st['targets'] = [x if x == 'ret' else resolve(x, labels, fn, ds) for x in c['targets']]
        c['step'] = st
        c['tg'] = [t for t in st['targets'] if t != 'ret']
        c['ret'] = 'ret' in st['targets']
    by_dir = {c['dir']: c for c in cuts}
    if a.print or not (a.out or a.stubs or a.queue):
        for c in cuts:
            st = c['step']
            tg = ', '.join('ret' if t == 'ret' else by_dir[t]['name'] for t in st['targets'])
            cs = ', '.join(sorted({re.sub(r'^_R.*?(\d+[a-z_]+)$', r'\1', s)[-30:] for _, s in st['calls']}))
            ins = sum(1 for i in st['dirs'] if ds[i][0] == 'instr')
            print(f'{c["name"]:>6} @{c["dir"]:<4} -> {tg:<24} {ins:4} instr, {len(st["calls"]):2} calls, '
                  f'{st["inner"]} inner back edges, {st["traps"]} traps; {cs}')
        if not (a.out or a.stubs or a.queue):
            return
    out = a.out or os.path.join(a.root, 'X86/Auto')
    opens = spec.get('opens', 'X86 X86.Sym X86.Auto.Split')
    var = spec.get('variables', 'variable [XHostV] [AllocModel]')
    params = spec.get('params', '')
    hyps = spec.get('hyps', '')
    pre, post = spec['pre'], spec['post']
    ca = spec.get('cutargs', 'k m')
    imports = spec.get('imports', [])
    code_mod = f'X86.Code.F.{fn}'
    head = ('module\n\n' + '{imports}\n\n/-!\n{doc}\n-/\n\nnamespace ' + ns + '\n\nopen ' + opens +
            '\n\n@[expose] public section\n\nsection\n' + var + '\n\n')
    tail = '\nend\n\nend\n\nend ' + ns + '\n'

    def imp(ms):
        seen = []
        for x in ms:
            if x not in seen:
                seen.append(x)
        return '\n'.join('public import ' + x for x in seen)

    def tgt_list(c):
        return '[' + ', '.join(f'cut{by_dir[t]["name"]} {ca}' for t in c['tg']) + ']'

    def span(c):
        st = c['step']
        ins = sum(1 for i in st['dirs'] if ds[i][0] == 'instr')
        lo, hi = st['dirs'][0], st['dirs'][-1]
        return ins, lo, hi
    files = {}
    for c in cuts:
        st = c['step']
        ins, lo, hi = span(c)
        hs = callee_hyps(spec, st['calls'])
        c['hyps'] = hs
        hb = ' '.join(f'({n} : {t})' for n, t in hs)
        tgs = ', '.join('the return' if t == 'ret' else f'`{by_dir[t]["name"]}`' for t in st['targets'])
        callees = sorted({s for _, s in st['calls']})
        doc = (f'`{fn}`: the step from cut `{c["name"]}` (directive {c["dir"]}) to {tgs}: {ins} instructions '
               f'(directives {lo} to {hi}), {len(st["calls"])} calls, {st["inner"]} inner back edges.')
        mods = imports + ['X86.Auto.Split', code_mod] + \
            ([] if c.get('entry') else [c['inv_import']]) + [by_dir[t]['inv_import'] for t in c['tg']]
        if c.get('entry'):
            names = ", ".join("`" + s[-40:] + "`" for s in callees) or "none"
            body = (f'/-- **The entry\'s step.** Calls: {names}. -/\n'
                    f'def S{c["name"]} (k : Nat) {params} : Prop :=\n'
                    f'  Placed code k → {hyps + " → " if hyps else ""}'
                    f'{"".join(f"{t} → " for _, t in hs)}∀ m, {pre} m →\n'
                    f'    Eventually stepX (fun st => RetQ ({post}) m st ∨ AnyHit {tgt_list(c)} st) '
                    f'⟨m, Host.addrOf k⟩\n')
        else:
            body = (f'/-- **The step from `{c["name"]}`.** Calls: '
                    f'{", ".join("`" + s[-40:] + "`" for s in callees) or "none"}. -/\n'
                    f'def S{c["name"]} (k : Nat) {params} : Prop :=\n'
                    f'  Placed code k → {hyps + " → " if hyps else ""}'
                    f'{"".join(f"{t} → " for _, t in hs)}∀ m, {pre} m →\n'
                    f'    StepOk stepX (RetQ ({post}) m) (cut{c["name"]} {ca}) {tgt_list(c)}\n')
        body = body.replace('  ', ' ').replace('\n ', '\n  ') if False else body
        text = head.format(imports=imp(mods), doc=wrap(doc, '')) + wrap(squeeze(body)) + tail
        files[f'{P}O{c["name"]}.lean'] = text
    # the assembly
    names = [c['name'] for c in cuts if not c.get('entry')]
    allh = []
    for c in cuts:
        for h in c['hyps']:
            if h not in allh:
                allh.append(h)
    pnames = ' '.join(re.findall(r'\((\w+(?: \w+)*) :', params)).split()
    pargs = ' '.join(pnames)
    hnames = re.findall(r'\((\w+) :', hyps)
    ix = '\n'.join(f'  | {n}' for n in names)
    csd = '\n'.join(f'  | .{n} => cut{n} {ca}' for n in names)
    sud = '\n'.join(f'  | .{c["name"]} => [{", ".join("." + by_dir[t]["name"] for t in c["tg"])}]'
                    for c in cuts if not c.get('entry'))
    ent = '[' + ', '.join('.' + by_dir[t]['name'] for t in cuts[0]['tg']) + ']'

    def app(c):
        return ' '.join(['hp'] + hnames + [n for n, _ in c['hyps']])
    steps_b = ' '.join(f'(h{c["name"]} : S{c["name"]} k {pargs})'.replace(' )', ')') for c in cuts)
    match = '\n'.join(f'    | .{c["name"]} => h{c["name"]} {app(c)} m hm' for c in cuts if not c.get('entry'))
    asm = (f'/-- The interface cuts. -/\ninductive Ix where\n{ix}\n\n'
           f'/-- The table. -/\ndef cs (k : Nat) {params} (m : MachineData) : Ix → CutP MachineState\n{csd}\n\n'
           f'/-- Each cut\'s targets. -/\ndef succ : Ix → List Ix\n{sud}\n\n'
           f'/-- The entry\'s targets. -/\ndef ent : List Ix := {ent}\n\n'
           f'/-- **The contract from the steps.** -/\n'
           f'theorem spec_of_steps {{k : Nat}} {params} {steps_b} (hp : Placed code k) {hyps} '
           f'{" ".join(f"({n} : {t})" for n, t in allh)} :\n'
           f'    Spec (Host.addrOf k) ({pre}) ({post}) :=\n'
           f'  spec_of_cuts (cs k {pargs}) succ ent (fun m hm => h{cuts[0]["name"]} {app(cuts[0])} m hm)\n'
           f'    fun m hm i => match i with\n{match}\n')
    asm = squeeze(asm)
    mods = imports + ['X86.Auto.Split', code_mod] + [f'X86.Auto.{P}O{c["name"]}' for c in cuts] + \
        [c['inv_import'] for c in cuts if not c.get('entry')]
    files[f'{P}Asm.lean'] = head.format(imports=imp(mods), doc=f'`{fn}`: the contract from its steps (`{P}O*`).') + \
        '\n'.join(wrap(l) for l in asm.split('\n')) + tail
    if a.out:
        os.makedirs(out, exist_ok=True)
        for f, s in files.items():
            open(os.path.join(out, f), 'w').write(s)
            print('wrote', os.path.join(out, f))
    if a.inv:
        for c in cuts:
            if c.get('entry'):
                continue
            f = os.path.join(out, f'{P}Inv{c["name"]}.lean')
            if os.path.exists(f):
                continue
            ins, lo, hi = span(c)
            mods = imports + ['X86.Auto.Split']
            body = (f'/-- **Cut `{c["name"]}`** (directive {c["dir"]}): fill the parameters, the measure (decreasing '
                    f'along every step out of it) and the invariant. -/\n'
                    f'def cut{c["name"]} (k : Nat) (m : MachineData) : CutP MachineState where\n'
                    f'  P := {c.get("P", "Nat")}\n  μ := fun _ => 0\n  inv := fun _ _ => False\n')
            open(f, 'w').write(head.format(imports=imp(mods), doc=f'`{fn}`: cut `{c["name"]}`\'s invariant.') +
                               body + tail)
            print('wrote', f)
    if a.stubs:
        os.makedirs(a.stubs, exist_ok=True)
        for c in cuts:
            st = c['step']
            ins, lo, hi = span(c)
            hn = ' '.join([n for n in hnames] + [n for n, _ in c['hyps']])
            intro = (f'  intro hp {hn} m hpre' + ('' if c.get('entry') else '\n  unfold StepOk\n  intro p st h'))
            reach = ('-- the return: `.inl ⟨pc, rsp, post⟩`; a target: `.inr (AnyHit.at0 p h)`, '
                     '`.inr (AnyHit.next (AnyHit.at0 p h))`' if c.get('entry') else
                     '-- the return: `.inl ⟨pc, rsp, post⟩`; target j: `.inr (Tgt.at0 p\' (by omega) h)`, '
                     '`.inr (Tgt.next (Tgt.at0 ..))`')
            calls = '\n'.join(f'call at {i}: `{s[-60:]}`' for i, s in st['calls'])
            mods = [f'X86.Auto.{P}O{c["name"]}'] + spec.get('step_imports', [])
            body = (f'theorem s{c["name"]} {{k : Nat}} {params} : S{c["name"]} k {pargs} := by\n{intro}\n'
                    f'  {reach}\n  stop\n')
            doc = f'`{fn}`: step `{c["name"]}` (directives {lo} to {hi}, {ins} instructions).\n\n{calls}'
            s = head.format(imports=imp(mods), doc=wrap(doc, '')) + wrap(squeeze(body)) + tail
            open(os.path.join(a.stubs, f'{P}S{c["name"]}.lean'), 'w').write(s)
    if a.queue:
        rows = []
        for c in cuts:
            st = c['step']
            ins, lo, hi = span(c)
            tg = ', '.join('ret' if t == 'ret' else by_dir[t]['name'] for t in st['targets'])
            cl = sorted({re.sub(r'^.*?(\d+)([a-z_]+)$', r'\2', s) if s.startswith('_R') else s for _, s in st['calls']})
            rows.append(f'| `S{c["name"]}` | {c["dir"]} | {tg} | {ins} | {lo}-{hi} | {len(st["calls"])} '
                        f'({", ".join(cl)}) | {st["inner"]} | {", ".join(n for n, _ in c["hyps"]) or "-"} | open |')
        hdr = ('| step | at | targets | instr | directives | calls | inner back edges | callee hyps | status |\n'
               '|---|---|---|---|---|---|---|---|---|\n')
        with open(a.queue, 'w') as f:
            f.write(f'# {fn}: step queue (`split_fn.py --spec {os.path.basename(a.spec)}`)\n\n' + hdr +
                    '\n'.join(rows) + '\n')
        print('wrote', a.queue)


if __name__ == '__main__':
    main()
