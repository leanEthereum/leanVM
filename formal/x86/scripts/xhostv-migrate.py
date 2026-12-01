#!/usr/bin/env python3
"""Moves the x86 proofs to the view host `XHostV` (`X86/ExtLocal.lean`). Idempotent; run from anywhere.

Program theorems take `[XHostV]`: a host whose `ext` may take `dispatch`'s place. A host of traps is one
(`XHostV.ofTrap`), so every theorem still applies there. What needs `XHost.ext_trap` itself stays on `[XHost]`: the
files in KEEP (end-statement gates, `dispatch`'s own segments, the families whose wrappers apply `dispatch`'s inline
contract). The declarations in OVERRIDE (`dispatch`'s inline path, `SpecW.spec`) stay on the view host and also take
`[TrapHost]`, the view host a host of traps, which a host of traps has (`TrapHost.ofTrap`).

The hand-written core (`X86/Basic.lean`, `X86/ExtLocal.lean`, `X86/Spec/Alloc.lean`, the executor's soundness in
`X86/Sym`, `SpecWWalk`, `SpecWX`, `CopyHost`, `CopySwap`, `TransportHost`) comes from its patch; this script skips it.

Rewrites, in every migrated file:
* `[XHost]` and `[h : XHost]` binders to `XHostV`;
* `XHost.ext` to `XHost0.ext` (every file, the bridge's included);
* `X86.eventually_of_interp hdp` to `X86.eventually_of_interpL (.of_instr hdp rfl) hdp`, `rep_movsb_ok hdp` and
  `rep_stosb_ok hdp` given `(.of_instr hdp rfl)`: one directive other than a push;
* a host of traps given to a view theorem (`noExt H`): through `XHostV.ofTrap`;
* a renamed host: `letI := XHost.relabel π` to `XHostV.relabel π (by decide +kernel)`, `renHost ρ` given to a view
  theorem to `renHostV ρ (by decide +kernel)` (`π`, `ρ` keep `dispatch`'s label);
* the inference's own walks (`Auto.retOf`, `Skel.leaves`, `WrCutsP*.rax40`, oracles the elaborator evaluates) and
  `dispatch`'s inline walks: `run` to `runU`, `run_reaches` to `run_reachesU` (unchecked, host of traps);
* a walk's soundness (`walk_ok*`) applied to a checked `run`: its walk by `run_eq`;
* `gen_mc.py`'s templates of the migrated `X86/Auto/MC*.lean`.
A line the rename pushes past 120 characters is wrapped before a binder; a long line in `lint-baseline.txt` keeps its
entry.
"""
import fnmatch, hashlib, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
X86 = os.path.dirname(HERE)
FORMAL = os.path.dirname(X86)
BASELINE = os.path.join(HERE, 'lint-baseline.txt')

CORE = {'X86/Basic.lean', 'X86/ExtLocal.lean', 'X86/Spec/Alloc.lean', 'X86/Sym/Sound.lean', 'X86/Sym/Run.lean',
        'X86/Sym/Walk.lean', 'X86/Sym/String.lean', 'X86/Sym/Div.lean', 'X86/Sym/Jump.lean', 'X86/Sym/FsOps.lean',
        'X86/Sym/FsBase.lean', 'X86/Cfg/SpecWWalk.lean', 'X86/Cfg/SpecWX.lean', 'X86/Cfg/CopyHost.lean',
        'X86/Cfg/CopySwap.lean', 'X86/Auto/TransportHost.lean', 'X86/Pilot/ViewHost.lean'}

# Files that stay on `[XHost]` (module globs).
KEEP = ['X86.Cfg.EndStatement', 'X86.Cfg.PoolSeg*', 'X86.Cfg.PoolRun*', 'X86.Cfg.PoolCtxOk',
        'X86.Pilot.AutoFoldReduceMCPProgram', 'X86.Pilot.AutoFoldReduceMCPwProgram', 'X86.Pilot.AutoMC*Program',
        'X86.Pilot.EndAssume', 'X86.Pilot.EndGate', 'X86.Pilot.EndGateAssume', 'X86.Pilot.MTGate',
        'X86.Pilot.NonVacuity', 'X86.Pilot.EndOracleGate', 'X86.Pilot.GMigImgProgram', 'X86.Pilot.SweepBSProgram',
        'X86.Pilot.SweepCPProgram', 'X86.Pilot.SweepGF2Program', 'X86.Pilot.SweepPWProgram',
        'X86.Pilot.SweepWPProgram', 'X86.Pilot.WhirCommitPDTLProgram',
        'X86.Pilot.AutoWCommitProgram']

# Declarations of migrated files that take `[XHostV] [TrapHost]` (equivalent to `[XHost]`): module, then the name
# as the file declares it.
OVERRIDE = {
    'X86.Cfg.SpecW': ['SpecW.spec'],
    'X86.Cfg.SpecWGPowers': ["spec'"],
    'X86.Pilot.DispatchInline': ['dispatchSpecI_of', 'adispatchSpecI_of'],
    'X86.Pilot.PoolInline': ['callSeg', 'from27'],
    'X86.Pilot.PoolInlineA': ['specA', 'dispatchInlineA'],
    'X86.Pilot.PoolInlineFin': ['fin'],
    'X86.Pilot.PoolInlineKit': ['walk_then_fs'],
    'X86.Pilot.PoolInlineMid': ['mid'],
    'X86.Pilot.PoolInlineStart': ['start'],
    'X86.Pilot.PoolInlineRg': ['specRg', 'dispatchInlineRg', 'adispatchSpecRgI_of'],
    'X86.Pilot.PoolInlineSpec': ['spec', 'dispatchInline'],
}

# File-specific rewrites (module, regex, replacement).
SPECIFIC = [
    ('X86.Pilot.PoolInlineWalks', r'(sym_walk \w+ := )run ', r'\1runU '),
    ('X86.Pilot.PoolInlineKit', r'\(hw : run code', '(hw : runU code'),
    ('X86.Pilot.PoolInlineKit', r'\brun_reaches hp hw', 'run_reachesU hp hw'),
    ('X86.Cfg.SpecW', r'\bEventually\.lift \(', 'Eventually.liftT ('),
    ('X86.Auto.Infer', r'match run code jt cuts c\.i', 'match runU code jt cuts c.i'),
    ('X86.Auto.Cuts', r'\(\(run sk\.code', '((runU sk.code'),
    ('X86.Auto.WrCutsP', r'\(\(\(\(run code', '((((runU code'),
    ('X86.Auto.WrCutsP824', r'\(\(\(\(run code', '((((runU code'),
]

ARG = r'(\w[\w.\']*(?![\w.\'])|\((?:[^()]|\([^()]*\))*\))'
KW = re.compile(r'^\s*(@\[[^\]]*\]\s*)?(private |protected |noncomputable |nonrec )*(theorem|lemma|def|abbrev|instance|'
                r'structure|class|inductive|variable|omit|example)\b')


def module(rel):
    return rel[:-5].replace('/', '.')


def kept(rel):
    return any(fnmatch.fnmatchcase(module(rel), p) for p in KEEP)


def wrap(line):
    """Splits a line over 120 characters before its last binder that leaves the head at most 120."""
    if len(line) <= 120:
        return [line]
    ind = len(line) - len(line.lstrip(' '))
    cont = ind + 4 if KW.match(line) else ind
    best = None
    for m in re.finditer(r' [({\[]', line):
        if ind + 10 < m.start() <= 120 and cont + len(line) - m.start() - 1 <= 120:
            best = m.start()
    if best is None:
        return [line]
    return [line[:best], ' ' * cont + line[best + 1:]]


def override(text, name):
    """`name`'s declaration also on `[TrapHost]` (a host of traps): its own binder `[XHost]` is kept."""
    pat = re.compile(r'^((?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev) )(' + re.escape(name) +
                     r')(?=[\s:({\[])', re.M)
    m = pat.search(text)
    if not m:
        print(f'  override: {name} not found', file=sys.stderr)
        return text
    ends = [e for e in (text.find(':=', m.end()), text.find('\n\n', m.end())) if e >= 0]
    head_end = min(ends) if ends else len(text)
    head = text[m.start():head_end]
    if '[XHostV]' in head:
        return text[:m.start()] + head.replace('[XHostV]', '[XHost]', 1) + text[head_end:]
    if '[XHost]' in head or '[TrapHost]' in head:
        return text
    return text[:m.end()] + ' [TrapHost]' + text[m.end():]


def migrate(text, rel):
    mod = module(rel)
    text = re.sub(r'\bXHost\.ext\b(?!_)', 'XHost0.ext', text)
    for m, a, b in SPECIFIC:
        if m == mod:
            text = re.sub(a, b, text)
    if kept(rel) or rel.startswith('../'):
        return text
    text = re.sub(r'\[XHost\]', '[XHostV]', text)
    text = re.sub(r'\[(\w+) : XHost\]', r'[\1 : XHostV]', text)
    text = re.sub(r'X86\.eventually_of_interp ' + ARG, r'X86.eventually_of_interpL (.of_instr \1 rfl) \1', text)
    text = re.sub(r'\b(rep_(?:movsb|stosb)_ok) ' + ARG + r'(?! \(\.of_instr)', r'\1 \2 (.of_instr \2 rfl)', text)
    text = re.sub(r'(\bwalk_ok\w* hp hwf _ \[\] i _ S lv) hw rfl', r'\1 (run_eq hw).2 rfl', text)
    text = re.sub(r'letI := XHost\.relabel (\w+);', r'letI := XHostV.relabel \1 (by decide +kernel);', text)
    text = re.sub(r'letI := renHost (\w+)\n', r'letI := renHostV \1 (by decide +kernel)\n', text)
    text = re.sub(r'(@[\w.]+) \(noExt (\w+)\)', r'\1 (@XHostV.ofTrap (noExt \2))', text)
    text = re.sub(r'(@[\w.]+) \(renHost (\w+)\)', r'\1 (renHostV \2 (by decide +kernel))', text)
    for name in OVERRIDE.get(mod, []):
        text = override(text, name)
    return text


def main():
    base = open(BASELINE).read().split('\n') if os.path.exists(BASELINE) else []
    baseset = set(base)
    edits = {}
    files = []
    for root in (os.path.join(X86, 'X86'), os.path.join(FORMAL, 'x86_bridge', 'X86Bridge')):
        for dp, _, fs in os.walk(root):
            for f in fs:
                if f.endswith('.lean'):
                    files.append(os.path.join(dp, f))
    changed = 0
    for path in sorted(files):
        rel = os.path.relpath(path, X86)
        if rel.startswith('X86/Code/') or rel == 'X86/Code.lean' or rel in CORE:
            continue
        old = open(path, encoding='utf-8').read()
        new = migrate(old, rel)
        if new == old:
            continue
        lrel = os.path.relpath(path, FORMAL)
        olines, out = set(old.split('\n')), []
        for line in new.split('\n'):
            if line in olines or len(line) <= 120:
                out.append(line)
                continue
            out.extend(wrap(line))
        new = '\n'.join(out)
        # long lines that were in the baseline keep their entry
        nlines = set(new.split('\n'))
        oldlong = [l for l in old.split('\n') if l not in nlines and f'{lrel}\t{sha(l)}' in baseset]
        newlong = [l for l in new.split('\n') if len(l) > 120 and l not in olines]
        for a, b in zip(oldlong, newlong):
            edits[f'{lrel}\t{sha(a)}'] = f'{lrel}\t{sha(b)}'
        open(path, 'w', encoding='utf-8').write(new)
        changed += 1
    if edits:
        base = sorted({edits.get(l, l) for l in base if l.strip()})
        open(BASELINE, 'w').write('\n'.join(base) + '\n')
    gen = os.path.join(HERE, 'auto', 'gen_mc.py')
    if os.path.exists(gen):
        g = open(gen).read()
        g2 = re.sub(r'theorem (specT|specI) \[XHost\]', r'theorem \1 [XHostV]', g)
        if g2 != g:
            open(gen, 'w').write(g2)
            changed += 1
    print(f'xhostv-migrate: {changed} files changed')


def sha(s):
    return hashlib.sha1(s.encode()).hexdigest()[:12]


if __name__ == '__main__':
    main()
