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

Over every Lean file of formal/x86, formal/x86_bridge and formal/lean_vm given (the merge queue's packages), code that
runs outside the kernel's check, at a build or an import (META): `initialize`, `builtin_initialize`, an `init` or
elaborator attribute, `sorryAx`, `run_cmd`, `run_elab`, `run_meta`, `run_tac`, `#eval`, `#exit`, `evalConst`, the
`Process`, `FS` and `System` namespaces, and `elab`, `elab_rules`, `macro`, `macro_rules`, `syntax`,
`declare_syntax_cat`: only in the files of lint-meta-allow.txt, at most as often as it records (`--update-meta`
rewrites it from the tracked files, a lead-only change). A lean_vm file gets only these and the escape hatches.

Checks on code only: comments and string literals are skipped.
Usage: lint.py [--update-baseline | --update-meta] [FILE | SRC=PATH ...]
"""
import hashlib, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOTS = [os.path.normpath(os.path.join(HERE, '..')), os.path.normpath(os.path.join(HERE, '../../x86_bridge'))]
META_ROOTS = ['x86', 'x86_bridge', 'lean_vm']
FORMAL = os.path.normpath(os.path.join(HERE, '../..'))
BASELINE = os.path.join(HERE, 'lint-baseline.txt')
META_ALLOW = os.path.join(HERE, 'lint-meta-allow.txt')
# Tokens (a whole word or a component of a dotted name) of code that runs outside the kernel's check.
META = ['initialize', 'builtin_initialize', 'sorryAx', 'run_cmd', 'run_elab', 'run_meta', 'run_tac', '#eval', '#exit',
        'evalConst', 'Process', 'FS', 'System', 'elab', 'elab_rules', 'macro', 'macro_rules', 'syntax',
        'declare_syntax_cat']
# Attributes that register code to run (`@[init f]`, an elaborator for existing syntax): counted as `@attr`.
META_ATTR = re.compile(r'(?:@\[|\battribute\s*\[)([^\]]*)')
META_ATTRS = {'init', 'builtin_init', 'command_elab', 'term_elab', 'tactic', 'macro', 'builtin_command_elab',
              'builtin_term_elab', 'builtin_tactic', 'builtin_macro', 'command_parser', 'term_parser', 'env_linter',
              'builtin_doc', 'code_action', 'hole_code_action', 'command_code_action', 'delab', 'app_unexpander'}
# The escape hatches a lean_vm file is held to (it may use set_option, csimp, its generators' long lines).
LV_BANNED = ['sorry', 'admit', 'native_decide', 'bv_decide', 'axiom', 'implemented_by', 'extern', 'unsafe',
             'skipKernelTC', 'ofReduceBool', 'addDeclWithoutChecking', 'addDeclCore', 'evalExpr', 'evalDecl',
             'unsafeBaseIO', 'unsafeIO', 'unsafeEIO', 'unsafeCast']
META_WORD = re.compile(r'#?[A-Za-z_][A-Za-z_0-9.!?]*')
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


def meta_counts(codel):
    """{token: occurrences} of META and META_ATTRS (as `@attr`) in a file's code lines."""
    out = {}
    for s in codel:
        for w in META_WORD.findall(s):
            comps = set(w.split('.')) | {w}
            for t in META:
                if t in comps:
                    out[t] = out.get(t, 0) + 1
    for m in META_ATTR.finditer('\n'.join(codel)):
        for w in re.findall(r'[A-Za-z_][A-Za-z_0-9]*', m.group(1)):
            if w in META_ATTRS:
                out['@' + w] = out.get('@' + w, 0) + 1
    return out


def tracked_meta():
    """META's counts over the tracked Lean files of META_ROOTS (for --update-meta)."""
    r = subprocess.run(['git', '-C', FORMAL, 'ls-files', '--', *META_ROOTS], capture_output=True, text=True,
                       check=True)
    rows = []
    for rel in r.stdout.split():
        if not rel.endswith('.lean') or rel.startswith('x86/X86/Code/'):
            continue
        f = os.path.join(FORMAL, rel)
        if os.path.isfile(f):
            for t, n in sorted(meta_counts(code_lines(open(f, encoding='utf-8').read())).items()):
                rows.append(f'{rel}\t{t}\t{n}')
    return rows


def main():
    args = sys.argv[1:]
    if args == ['--update-meta']:
        rows = tracked_meta()
        open(META_ALLOW, 'w').write('# lint.py --update-meta: PATH TOKEN COUNT, the code outside the kernel a file may '
                                    'hold (lead-only)\n' + '\n'.join(rows) + '\n')
        print(f'meta allowances: {len(rows)}')
        return 0
    update = '--update-baseline' in args
    args = [a for a in args if a != '--update-baseline']
    # FILE, or SRC=PATH: lint SRC as the file at PATH (relative to formal/; fv-submit's private copies).
    fl = [(os.path.abspath(a.split('=', 1)[0]), a.split('=', 1)[1] if '=' in a else None) for a in args] \
        if args else [(f, None) for f in files()]
    allow = {}
    if os.path.exists(META_ALLOW):
        for l in open(META_ALLOW):
            w = l.rstrip('\n').split('\t')
            if len(w) == 3 and not l.startswith('#'):
                allow[(w[0], w[1])] = int(w[2])
    base = set()
    if os.path.exists(BASELINE) and not update:
        base = {l.rstrip('\n') for l in open(BASELINE) if l.strip()}
    newbase, bad = [], 0
    for f, as_rel in fl:
        rel = os.path.normpath(as_rel) if as_rel else os.path.relpath(f, FORMAL)
        raw = open(f, encoding='utf-8').read()
        rawl = raw.split('\n')
        codel = code_lines(raw)
        if rel.split('/')[0] not in META_ROOTS or not rel.endswith('.lean'):
            print(f'{rel}: not a Lean file of {", ".join(META_ROOTS)}'); bad += 1
            continue
        for t, n in sorted(meta_counts(codel).items()):
            if n > allow.get((rel, t), 0):
                print(f'{rel}: `{t.lstrip("@")}` {n} times, {allow.get((rel, t), 0)} allowed (code outside the kernel: '
                      'lint-meta-allow.txt, lead-only)'); bad += 1
        if rel.startswith('lean_vm/'):
            for i, s in enumerate(codel, 1):
                for w in WORD.findall(s):
                    hit = set(w.split('.')) & set(LV_BANNED)
                    if hit:
                        print(f'{rel}:{i}: banned `{hit.pop()}`'); bad += 1
            continue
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
