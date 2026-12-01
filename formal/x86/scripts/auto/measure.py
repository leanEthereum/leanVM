#!/usr/bin/env python3
"""Lines per piece of every view-native function proof in formal/x86/X86/Auto.

Usage: measure.py [--decls FN] [--csv] [--tsv OUT] [--check BASE]
Counts non-blank, non-comment lines, no module/import/open/namespace/section/end/variable.
--tsv OUT writes each finished function's total; --check BASE fails (exit 1) when a function's total grew by more
than 10% over BASE (scripts/auto/measure-baseline.tsv; rewrite it with --tsv after a deliberate change). Splits each file into top-level items (a declaration with its docstring/attributes/omit prefix, a
command such as auto_cuts/auto_walk/per_turn) and classifies each item into one piece by file, name and statement.
Heuristic: --decls FN prints every item with its piece so a misclassification can be spotted and the RULES fixed.
"""
import os, re, sys, collections

HERE = os.path.dirname(os.path.abspath(__file__))
AUTO = os.path.normpath(os.path.join(HERE, "../../X86/Auto"))
PILOT = os.path.normpath(os.path.join(HERE, "../../X86/Pilot"))

# function -> (instructions, own files (globs by prefix), program files, shared callee-bridge files it introduced)
FUNCS = {
    "FindFirst": (55, ["FindFirst"], ["AutoFindFirstProgram.lean"], ["FirstNonceV.lean"]),
    "GrindFrom": (162, ["GrindFrom"], ["AutoGrindFromProgram.lean"], ["CalleesV.lean", "CalleeKits.lean"]),
    "DedupBy": (61, ["DedupBy"], ["AutoDedupByProgram.lean"], []),
    "PfF": (101, ["PfF"], ["AutoPathFoldFProgram.lean"], ["HintsPushV.lean", "ThSV.lean"]),
    "ARP": (30, ["ARP"], ["AutoARPProgram.lean"], ["AddScalarV.lean", "AddScalarsV.lean", "SampleV.lean"]),
    "WCommit": (24, ["WCommit"], ["AutoWCommitProgram.lean"], []),
    "Link": (76, ["Link"], ["AutoLinkProgram.lean"], []),
    "GrindZ": (25, ["GrindZ"], ["AutoGrindZProgram.lean"], []),
    "Pfx": (53, ["Pfx", "ViewBytesPfx"], ["AutoPathFoldXmssProgram.lean"], ["ThV.lean"]),
    "ETabV": (42, ["ETabVDefs", "ViewETab"], ["AutoViewProgram.lean"], ["ETSV.lean", "ETWV.lean"]),
    "WSplit*": (70, ["WSplit"], [], []),
    "Round*": (82, ["Round"], [], []),
}
EXCLUDE = {"LinkProbe.lean", "LinkProbeWalks.lean", "LinkCuts.lean", "RoundProbe.lean"}  # probes, not the proof

PIECES = ["contract", "model", "model-lemma", "skeleton", "walks+decisions", "invariant", "entry", "step", "return/tail",
          "spec+program", "callee-bridge", "call-site-kit", "values/arith", "leaf-bytes", "carve/heap", "memory-kit",
          "generic-in-fn", "other-kit"]
FILE_OVR = {"WCommitPre.lean": "callee-bridge", "WCommitPost.lean": "callee-bridge", "PfxMem.lean": "leaf-bytes",
            "PfxLeaf.lean": "leaf-bytes", "PfxLeaf2.lean": "leaf-bytes", "ViewBytesPfx.lean": "leaf-bytes"}
DECL_OVR = [(r"^At2H\.", "generic-in-fn"), (r"^(HintsV\.leafM|HintsV\.freshM|HintsV\.toS|sepH_symm|inLim_one|inLim_two|"
             r"inRange_within|Kp\.mono|frameSplit\w*)$", "generic-in-fn"),
            (r"^(geoV|PreV\.pre|PreV\.toClassic|PostV\.toClassic|movOf)$", "callee-bridge"),
            (r"^(callF|thRegs|pushRegs|ffCaps|regM|keyₜ|ciV|edV)$", "call-site-kit"),
            (r"^(thMsg|thAdr|be32\w*|knownW'|payloadV|byte_of_word_one)$", "leaf-bytes"),
            (r"(?i)^(carve\w*|heap\w*|H_heap|place2|apart2|facts2|cells8|slotIn\d?|slotAp\d?|slotOK|slotU32)$|^carveL", "carve/heap"),
            (r"^(Core\.\w+|Kp_store|out_cons|eqK_\w+)$", "model-lemma")]

def loc_lines(lines):
    """Per line: 1 if counted."""
    out = []; inblk = False
    for l in lines:
        s = l.strip()
        if inblk:
            if '-/' in s: inblk = False
            out.append(0); continue
        if s.startswith('/-'):
            if '-/' not in s: inblk = True
            out.append(0); continue
        if not s or s.startswith('--'): out.append(0); continue
        if re.match(r'^(module|public import|public meta import|meta import|import|open |namespace |end\b|section\b|'
                    r'variable |@\[expose\]|public section|noncomputable section)', s):
            out.append(0); continue
        out.append(1)
    return out

START = re.compile(r'^(@\[|/--|omit |private |protected |public |theorem |lemma |def |abbrev |structure |instance |'
                   r'inductive |macro |macro_rules|syntax |elab |example|attribute |per_turn|auto_cuts|auto_walk|'
                   r'auto_cut |local |notation|scoped |noncomputable def|set_option|class )')
DECL = re.compile(r'\b(theorem|lemma|def|abbrev|structure|instance|inductive|macro|syntax|elab|example|class)\s+([^\s:({\[]*)')

def items(path):
    lines = open(path, encoding='utf-8').read().split('\n')
    cnt = loc_lines(lines)
    starts = []
    prev_attach = False
    for i, l in enumerate(lines):
        if START.match(l) and not (l.startswith(' ')):
            if prev_attach:   # docstring/attribute/omit line attaches to the next item
                prev_attach = l.startswith(('@[', '/--', 'omit ')) and not DECL.search(l)
                continue
            starts.append(i)
            prev_attach = l.startswith(('@[', '/--', 'omit ')) and not DECL.search(l)
        elif l.startswith('end ') or l == 'end' or l.startswith('namespace ') or l.startswith('section'):
            starts.append(i); prev_attach = False
    starts.append(len(lines))
    res = []
    for a, b in zip(starts, starts[1:]):
        body = '\n'.join(lines[a:b])
        n = sum(cnt[a:b])
        if n == 0: continue
        m = DECL.search(body)
        kind, name = (m.group(1), m.group(2)) if m else (body.split()[0], '')
        if body.startswith('per_turn'):
            m2 = re.search(r'\bin\s+(?:theorem|def|abbrev)\s+(\S+)', body)
            kind, name = 'per_turn', (m2.group(1) if m2 else '')
        if body.startswith('auto_cuts') or body.startswith('auto_walk') or body.startswith('auto_cut '):
            kind = body.split()[0]
        # statement: up to the first ':=' that starts the proof/body
        mm = re.search(r':=\s*(by\b|fun\b|\n|⟨|$)', body)
        stmt = body[:mm.start()] if mm else body
        res.append(dict(kind=kind, name=name, n=n, stmt=stmt, body=body, line=a + 1))
    return res

BRIDGE_NAMES = re.compile(r'(^|[._])(pre[A-Z]\w*|post[A-Z]\w*|preV|postV|preC|postC|preOf|postOf|toClassic|ofClassic|'
                          r'\w*Pre[SV]?|\w*PostFr|\w*Post[SV]?|pushIn|pushRegs|pushEq|callPre\w*|callPost\w*|callEff|'
                          r'fnPre\w*|ffPre\w*|thPre\w*|preTh|postTh|outRetV|PreV\.pre\w*|specV)$')
ENTRY_NAMES = re.compile(r'(?i)(entry|sepE|allocWin|winOut|^inX|^xbOut|^E0$|^XB$|heapAt|ev_cap|H_heap|ownS)')
RET_NAMES = re.compile(r'(?i)(ret|tail|out_small|^fin)')
SPEC_NAMES = re.compile(r'^(spec\w*|phase\d|least|loopSpec|specE|specT)$')
INV_NAMES = re.compile(r'^(Inv\w*|I[A-Z]|I[A-Z]\w*|Keep|Kp|Wr|Core|Ps|N0|Nm|VE|InvH|SK|Cont|Q\d|P\d|Ret|Fin)$')
MEM = re.compile(r'\b(Sep|SameOn|SameOutside|Wi|Ap|NoWrap|InLim|HintsMov|HintsV|VecMov|PSV|MemV|Ef|J1|Live|Eff|PostN|'
                 r'PostB|Fresh|Adds|bytesOf|wordN|word|dmem|Mapped|Apart|InRange|limOf|LeafFoot|FrLocal|FrP|In|Views|VecV|'
                 r'cells|blkCells|Within|SepH|Kept)\b')
MACH = re.compile(r'\b(MachineData|MachineState|dmem|At2H|Match|Sym\.|envAt|st\.data|regs|rspOf)\b')
BV = re.compile(r'\b(BitVec|toNat|ofNat|<<<|>>>|allOnes|\.eval)\b|#64')

def classify(fn, fname, it):
    k, name, s = it['kind'], it['name'], it['stmt']
    base = name.split('.')[-1]
    if fname in FILE_OVR: return FILE_OVR[fname]
    if not (fname.endswith('Cuts.lean') or fname.endswith('Walks.lean')):
        for rx, c in DECL_OVR:
            if re.search(rx, name) or re.search(rx, base): return c
    if fname.startswith('Auto') and fname.endswith('Program.lean'): return 'spec+program'
    if fname.endswith('Cuts.lean') or k in ('auto_cuts', 'auto_cut'): return 'skeleton'
    if fname.endswith('Walks.lean') or fname in ('PfFCalls.lean', 'PfFW.lean') or k == 'auto_walk': return 'walks+decisions'
    if re.search(r'=\s*true\s*$', s.strip()) and 'decide +kernel' in it['body'] and it['n'] <= 3: return 'walks+decisions'
    if k in ('macro', 'syntax', 'macro_rules', 'elab'): return 'call-site-kit'
    if SPEC_NAMES.match(base): return 'spec+program'
    is_defs = fname.endswith('Defs.lean')
    if k in ('def', 'abbrev', 'structure', 'inductive', 'class', 'instance'):
        if base in ('PreV', 'PostV', 'Pre', 'Post', 'PreH', 'own', 'ro', 'ownP', 'roP', 'ownE', 'roS', 'RetV', 'Fw') or \
           re.match(r'^(own|ro)[A-Z0-9]?\w*$', base):
            return 'contract'
        if INV_NAMES.match(base): return 'invariant'
        if ENTRY_NAMES.search(base): return 'entry'
        if not MACH.search(s) and not MEM.search(s): return 'model'
        if is_defs: return 'contract'
        if re.search(r'\bProp\b', s) and MACH.search(s): return 'invariant'
        if BV.search(s) and not MEM.search(s): return 'values/arith'
        return 'other-kit'
    # theorems
    if 'Eventually' in s:
        if RET_NAMES.search(base): return 'return/tail'
        if ENTRY_NAMES.search(base): return 'entry'
        return 'step'
    if BRIDGE_NAMES.search(base) or re.search(r'\b(WhirCommit|FirstNonce|HintsPush|ThS|Th|AddScalar|AddScalars|Sample|'
                                             r'Memcpy|Absorb|Permute|RoundPoly|GrindZero|ETS|ETW|HashTh|STHLv|'
                                             r'NewCall0XPacked|GrindN|GFr)\.(Pre|Post|PreV|PostV|PreImg)\b', s):
        return 'callee-bridge'
    if ENTRY_NAMES.search(base): return 'entry'
    if RET_NAMES.search(base): return 'return/tail'
    if not MACH.search(s) and not MEM.search(s) and not BV.search(s): return 'model-lemma'
    if not MACH.search(s) and not MEM.search(s): return 'values/arith'
    if re.search(r'\b(At2H|Match|envAt)\b', s) and (re.search(r'\b(reg|regs|get64|rspOf|load|eval)\b', s)) \
            and not MEM.search(s):
        return 'call-site-kit' if re.search(r'(?i)call|arg|res', base) else 'values/arith'
    if MEM.search(s): return 'memory-kit'
    return 'other-kit'

def files_of(fn):
    _, prefixes, progs, shared = FUNCS[fn]
    fs = []
    for f in sorted(os.listdir(AUTO)):
        if f.endswith('.lean') and f not in EXCLUDE and any(f.startswith(p) for p in prefixes):
            if fn == 'Pfx' and not (f.startswith('Pfx') or f == 'ViewBytesPfx.lean'): continue
            fs.append((AUTO, f, False))
    for p in progs: fs.append((PILOT, p, False))
    for s in shared: fs.append((AUTO, s, True))
    return [x for x in fs if os.path.exists(os.path.join(x[0], x[1]))]

def measure(fn, show=False):
    tot = collections.Counter(); shared = collections.Counter()
    for d, f, sh in files_of(fn):
        for it in items(os.path.join(d, f)):
            c = classify(fn, f, it)
            (shared if sh else tot)[c] += it['n']
            if show:
                print(f"{it['n']:5d} {c:16s} {'S ' if sh else '  '}{f}:{it['line']} {it['kind']} {it['name']}")
    return tot, shared

if __name__ == '__main__':
    if '--decls' in sys.argv:
        measure(sys.argv[sys.argv.index('--decls') + 1], show=True); sys.exit()
    if '--tsv' in sys.argv or '--check' in sys.argv:
        tot = {fn: sum(measure(fn)[0].values()) for fn in FUNCS if not fn.endswith('*')}
        if '--tsv' in sys.argv:
            with open(sys.argv[sys.argv.index('--tsv') + 1], 'w') as f:
                for fn, n in tot.items(): f.write(f"{fn}\t{n}\n")
        if '--check' in sys.argv:
            base = dict(l.split('\t') for l in open(sys.argv[sys.argv.index('--check') + 1]).read().split('\n') if l)
            bad = [(fn, int(b), tot.get(fn, 0)) for fn, b in base.items() if tot.get(fn, 0) > 1.1 * int(b)]
            for fn, b, n in bad: print(f"measure: {fn} {b} -> {n} lines (more than 10%)")
            print(f"measure: {len(base) - len(bad)}/{len(base)} functions within 10% of the baseline")
            sys.exit(1 if bad else 0)
        sys.exit()
    hdr = ['fn', 'instr'] + PIECES + ['total', '/instr', 'shared-bridges']
    rows = []
    agg = collections.Counter(); aggI = 0
    for fn in FUNCS:
        t, sh = measure(fn)
        n = FUNCS[fn][0]
        tot = sum(t.values())
        rows.append([fn, n] + [t[p] for p in PIECES] + [tot, round(tot / n, 1), sum(sh.values())])
        if not fn.endswith('*'):
            agg.update(t); aggI += n
    if '--csv' in sys.argv:
        print(','.join(hdr))
        for r in rows: print(','.join(map(str, r)))
    else:
        w = [max(len(str(x)) for x in col) for col in zip(hdr, *rows)]
        print(' '.join(h.rjust(x) for h, x in zip(hdr, w)))
        for r in rows: print(' '.join(str(v).rjust(x) for v, x in zip(r, w)))
    T = sum(agg.values())
    print(f"\nall finished view-native functions ({aggI} instr, {T} lines, {T / aggI:.1f}/instr), by piece:")
    for p, v in agg.most_common():
        print(f"  {p:16s} {v:5d}  {100 * v / T:5.1f}%  {v / aggI:5.2f}/instr")
