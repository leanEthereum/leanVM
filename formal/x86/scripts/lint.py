#!/usr/bin/env python3
"""Strict lint of the x86 proofs' Lean sources, run by check.sh.

Over every Lean file under formal/x86 and formal/x86_bridge outside the generated X86/Code (and .lake):
- no `sorry`, `admit`, `native_decide`, `bv_decide`, `axiom`, `set_option` (but `hygiene false in`), `implemented_by`, `extern`, `unsafe`,
  `csimp`, and no kernel-bypass or trust primitive (`skipKernelTC`, `ofReduceBool`, `addDeclWithoutChecking`,
  `addDeclCore`, `withOptions`, `modifyEnv`, `setEnv`, `evalExpr`, `evalDecl`, `unsafe*IO`);
- no `#eval`, `#print`, `#check`, `#reduce`, `#synth`, `#exit`, `run_cmd`, `run_elab`, `run_meta`, `initialize` at
  the start of a line: a generator is a named command (`auto_cuts_from`, `auto_cuts`, ...);
- `addDecl` and `liftTermElabM` (which add declarations from meta code) only in the files that define the commands,
  where each theorem goes through the kernel;
- no em or en dash;
- lines of at most 120 characters, except those recorded in lint-baseline.txt (path and the line's sha1).

Checks on code only: comments and string literals are skipped. Usage: lint.py [--update-baseline] [FILE...]
"""
import hashlib, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOTS = [os.path.normpath(os.path.join(HERE, '..')), os.path.normpath(os.path.join(HERE, '../../x86_bridge'))]
FORMAL = os.path.normpath(os.path.join(HERE, '../..'))
BASELINE = os.path.join(HERE, 'lint-baseline.txt')
BANNED = ['sorry', 'admit', 'native_decide', 'bv_decide', 'axiom', 'set_option', 'implemented_by', 'extern',
          'unsafe', 'csimp', 'skipKernelTC', 'ofReduceBool', 'addDeclWithoutChecking', 'addDeclCore', 'withOptions',
          'modifyEnv', 'setEnv', 'evalExpr', 'evalDecl', 'unsafeBaseIO', 'unsafeIO', 'unsafeEIO', 'unsafeCast']
ADDERS = ['addDecl', 'liftTermElabM']
ADDER_FILES = {'x86/X86/Auto/Cmd.lean', 'x86/X86/Auto/Cuts.lean', 'x86/X86/Sym/WalkCmd.lean',
               'x86/X86/Sym/Tactic.lean', 'x86/X86/Auto/ViewContract.lean'}
LINE_START = re.compile(r'\s*(#eval|#print|#check|#reduce|#synth|#exit|run_cmd|run_elab|run_meta|initialize)\b')
WORD = re.compile(r'[A-Za-z_][A-Za-z_0-9.!?]*')


def files():
    out = []
    for r in ROOTS:
        for d, ds, fs in os.walk(r):
            ds[:] = [x for x in ds if x not in ('.lake', '__pycache__')]
            if os.path.relpath(d, r) == 'X86':
                ds[:] = [x for x in ds if x != 'Code']
                fs = [f for f in fs if f != 'Code.lean']
            out += [os.path.join(d, f) for f in fs if f.endswith('.lean')]
    return sorted(out)


def code_lines(text):
    """The lines with comments and string literals blanked."""
    res, depth, i, n, cur = [], 0, 0, len(text), []
    instr = False
    while i < n:
        c = text[i]
        if depth:
            if text.startswith('/-', i): depth += 1; i += 2; continue
            if text.startswith('-/', i): depth -= 1; i += 2; continue
            if c == '\n': res.append(''.join(cur)); cur = []
            i += 1; continue
        if instr:
            if c == '\\': i += 2; continue
            if c == '"': instr = False
            if c == '\n': res.append(''.join(cur)); cur = []
            i += 1; continue
        if text.startswith('/-', i): depth = 1; i += 2; continue
        if text.startswith('--', i):
            while i < n and text[i] != '\n': i += 1
            continue
        if c == '"': instr = True; i += 1; continue
        if c == "'" and i + 2 < n and text[i + 2] == "'" : cur.append(' '); i += 3; continue
        if c == '\n': res.append(''.join(cur)); cur = []
        else: cur.append(c)
        i += 1
    res.append(''.join(cur))
    return res


def sha(s): return hashlib.sha1(s.encode()).hexdigest()[:12]


def main():
    args = sys.argv[1:]
    update = '--update-baseline' in args
    args = [a for a in args if a != '--update-baseline']
    fl = [os.path.abspath(a) for a in args] if args else files()
    base = set()
    if os.path.exists(BASELINE) and not update:
        base = {l.rstrip('\n') for l in open(BASELINE) if l.strip()}
    newbase, bad = [], 0
    for f in fl:
        rel = os.path.relpath(f, FORMAL)
        raw = open(f, encoding='utf-8').read()
        rawl = raw.split('\n')
        codel = code_lines(raw)
        for i, s in enumerate(rawl, 1):
            if len(s) > 120 and not (s.strip().startswith('"') and ' ' not in s.strip()):
                key = f'{rel}\t{sha(s)}'
                newbase.append(key)
                if key not in base and not update:
                    print(f'{rel}:{i}: line of {len(s)} characters'); bad += 1
            for d in ('—', '–'):
                if d in s: print(f'{rel}:{i}: em or en dash'); bad += 1
        for i, s in enumerate(codel, 1):
            if LINE_START.match(s):
                print(f'{rel}:{i}: raw command {s.strip().split()[0]} (use a named generator command)'); bad += 1
            s = re.sub(r'\bset_option\s+hygiene\s+false\s+in\b', '', s)
            for w in WORD.findall(s):
                last = w.split('.')[-1]
                names = {w, last}
                for b in BANNED:
                    if b in names:
                        print(f'{rel}:{i}: banned `{b}`'); bad += 1
                if names & set(ADDERS) and rel not in ADDER_FILES:
                    print(f'{rel}:{i}: `{(names & set(ADDERS)).pop()}` outside the command files'); bad += 1
    if update:
        open(BASELINE, 'w').write('\n'.join(sorted(set(newbase))) + '\n')
        print(f'baseline: {len(set(newbase))} long lines')
        return 0
    print(f'lint: {len(fl)} files, {bad} problems')
    return 1 if bad else 0


sys.exit(main())
