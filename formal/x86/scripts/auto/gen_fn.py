#!/usr/bin/env python3
"""Generate the mechanical parts of an X86/Auto proof of an ingested function, and its census.

Run from formal/x86 on a build copy (X86/Code is generated there), with `python3 -I`. Phases, each followed by a
lake build of the modules it prints (`X86.Auto.Census` must be built):

  gen_fn.py disc FN...              writes <dir>/<P>Disc.lean: the base skeleton (frame size, caller regions, stack
                                    arguments, label regions, written ranges, named arguments) and `auto_discover`,
                                    which grows the cuts from the entry (heads, `.stop`s, a `.callFrom` per call leaf).
  gen_fn.py census FN... --log L    from the discovery's output in the build log L: <P>Cuts.lean (the skeleton and
                                    `auto_cuts`) and <P>Census.lean (`auto_census`: every walk and edge evaluated).
  gen_fn.py emit FN... --log L      from the census's output: <P>Walks.lean (every walk by `auto_walk`, every edge
                                    decision that holds by `decide +kernel`, the others as holes with the failing
                                    conjuncts), the stubs <P>Defs.lean (contract), <P>Steps.lean, <P>Spec.lean, the
                                    program file, and <dir>/census/<FN>.json.
  gen_fn.py report                  <dir>/census/*.json aggregated: census.json and census.md (gap categories ranked
                                    by instructions blocked).

<dir> is X86/Auto/Gen (option --dir); <P> is `G` + the function's short name (option --prefix for one function).
Everything generated is untrusted: each edge is a kernel decision, and the stubs are holes for the agent.
"""
import argparse
import collections
import glob
import json
import os
import re
import sys

CODE = 'X86/Code/F'
LOC = 'X86/Code/Loc'
DATA = 'X86/Code/Data.lean'
QUEUE = os.environ.get('GEN_QUEUE', '')

REG64 = ['rax', 'rbx', 'rcx', 'rdx', 'rsi', 'rdi', 'rsp', 'rbp', 'r8', 'r9', 'r10', 'r11', 'r12', 'r13', 'r14',
         'r15']
ARGS = ['rdi', 'rsi', 'rdx', 'rcx', 'r8', 'r9']
CALLER_SAVED = ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11']
ALIAS = {}
for r in ['rax', 'rbx', 'rcx', 'rdx']:
    x = r[1]
    ALIAS.update({r: r, 'e' + x + 'x': r, x + 'x': r, x + 'l': r, x + 'h': r})
for r, (e, w, b) in {'rsi': ('esi', 'si', 'sil'), 'rdi': ('edi', 'di', 'dil'), 'rsp': ('esp', 'sp', 'spl'),
                     'rbp': ('ebp', 'bp', 'bpl')}.items():
    ALIAS.update({r: r, e: r, w: r, b: r})
for k in range(8, 16):
    r = f'r{k}'
    ALIAS.update({r: r, r + 'd': r, r + 'w': r, r + 'b': r})
GHOST = {r: i for i, r in enumerate(REG64)}
WBYTES = {'8': 1, '16': 2, '32': 4, '64': 8, '128': 16, '256': 32, '512': 64}
WRITE_ONLY = ('mov', 'vmov', 'lea', 'set', 'popq', 'cvt', 'vcvt', 'vbroadcast', 'vpbroadcast', 'lzcnt', 'tzcnt',
              'popcnt', 'bzhi', 'shlx', 'shrx', 'sarx', 'rorx', 'andn', 'blsr', 'mulx', 'cmov')
NO_WRITE = ('cmp', 'test', 'bt', 'push', 'jmp', 'call', 'ret', 'ucomi', 'vucomi', 'vptest', 'prefetch')


# ---------------------------------------------------------------- parsing

def short(fn):
    parts = fn.split('_')
    h = parts[-1]
    return 'G' + ''.join(p[:1].upper() + p[1:] for p in parts[:-1]) + h[:4]


def parse_code(fn):
    """Directives of `code` in order: dict(kind, text, lean, label), and `jumps`."""
    src = open(f'{CODE}/{fn}.lean').read()
    blocks = {}
    for m in re.finditer(r'^def (b\d+) : List Directive := \[\n(.*?)\n\]', src, re.S | re.M):
        blocks[m.group(1)] = m.group(2).split('\n')
    offs = {m.group(1): int(m.group(2)) for m in re.finditer(r'abbrev (b\d+)Offset : Nat := (\d+)', src)}
    dirs = [None] * sum(len(v) for v in blocks.values())
    for b, lines in blocks.items():
        for k, l in enumerate(lines):
            lean, _, text = l.partition('  -- ')
            d = {'lean': lean.strip(), 'text': text.strip()}
            if '.Directive.label' in lean:
                d['kind'] = 'label'
                d['label'] = re.search(r'ConstExpr "([^"]*)"', lean).group(1)
            elif '.Directive.instr' in lean:
                d['kind'] = 'instr'
            else:
                d['kind'] = 'other'
            dirs[offs[b] + k] = d
    jm = re.search(r'def jumps : List \(Nat × Nat\) := \[(.*?)\]', src, re.S)
    jumps = [tuple(map(int, p)) for p in re.findall(r'\((\d+), (\d+)\)', jm.group(1))] if jm else []
    sym = re.search(r'def sym : String := "([^"]*)"', src).group(1)
    return dirs, jumps, sym


def parse_loc(fn):
    p = f'{LOC}/{fn}.lean'
    if not os.path.exists(p):
        return [], []
    src = open(p).read()
    files = re.findall(r'"([^"]*)"', re.search(r'def locFiles : List String :=\s*\[(.*?)\]', src, re.S).group(1))
    locs = [tuple(map(int, q)) for q in re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', src)]
    return files, sorted(locs)


def line_of(files, locs, i):
    best = None
    for q in locs:
        if q[0] <= i:
            best = q
        else:
            break
    return (files[best[1]], best[2]) if best and best[2] else None


SYMS = None


def sym_table():
    """Symbol to function name over X86/Code/F."""
    global SYMS
    if SYMS is None:
        SYMS = {}
        for p in glob.glob(f'{CODE}/*.lean'):
            with open(p) as f:
                head = f.read(4000)
            m = re.search(r'def sym : String := "([^"]*)"', head)
            if m:
                SYMS[m.group(1)] = os.path.basename(p)[:-5]
    return SYMS


def split_ops(s):
    ops, depth, cur = [], 0, ''
    for ch in s:
        if ch in '([':
            depth += 1
        elif ch in ')]':
            depth -= 1
        if ch == ',' and depth == 0:
            ops.append(cur.strip())
            cur = ''
        else:
            cur += ch
    if cur.strip():
        ops.append(cur.strip())
    return ops


MEM_RE = re.compile(r'^(-?[\w.$+-]*)\((%\w+)?(?:,(%\w+)(?:,(\d+))?)?\)$')


def parse_instr(d):
    """mnemonic, operands (each dict), mem width in bytes."""
    t = d['text']
    if t.startswith('lock ') or t.startswith('rep '):
        t = t.split(' ', 1)[1]
    mn, _, rest = t.partition(' ')
    ops = []
    for o in split_ops(rest.strip()):
        if o.startswith('%'):
            ops.append({'k': 'reg', 'r': ALIAS.get(o[1:]), 'raw': o[1:]})
        elif o.startswith('$'):
            v = o[1:]
            try:
                v = int(v, 0)
            except ValueError:
                pass
            ops.append({'k': 'imm', 'v': v})
        else:
            m = MEM_RE.match(o)
            if m:
                disp = m.group(1) or '0'
                try:
                    dv = int(disp, 0)
                except ValueError:
                    dv = None
                ops.append({'k': 'mem', 'disp': dv, 'sym': None if dv is not None else disp,
                            'base': ALIAS.get((m.group(2) or '%')[1:]) if m.group(2) and m.group(2) != '%rip'
                            else ('rip' if m.group(2) == '%rip' else None),
                            'idx': ALIAS.get(m.group(3)[1:]) if m.group(3) else None,
                            'sc': int(m.group(4) or 1)})
            else:
                ops.append({'k': 'lab', 'v': o})
    w = re.search(r'mem (?:Avx)?Width\.W(\d+)', d['lean'])
    return mn, ops, WBYTES.get(w.group(1), 8) if w else 8


def reads_writes(mn, ops):
    """Registers read and written (64-bit names), roughly."""
    rd, wr = set(), set()
    for o in ops:
        if o['k'] == 'mem':
            for r in (o['base'], o['idx']):
                if r and r != 'rip':
                    rd.add(r)
    regs = [o for o in ops if o['k'] == 'reg']
    if not ops:
        return rd, wr
    dst = ops[-1]
    zero = mn.startswith('xor') and len(ops) == 2 and ops[0].get('r') and ops[0].get('r') == dst.get('r')
    for o in ops[:-1]:
        if o['k'] == 'reg' and o['r'] and not zero:
            rd.add(o['r'])
    if dst['k'] == 'reg' and dst['r']:
        if mn.startswith(NO_WRITE) or mn.startswith('j'):
            rd.add(dst['r'])
        else:
            if not mn.startswith(WRITE_ONLY) and not zero:
                rd.add(dst['r'])
            if mn.startswith('cmov'):
                rd.add(dst['r'])
            wr.add(dst['r'])
    if mn.startswith(('mul', 'div', 'idiv', 'cqto', 'cltq', 'cqo')):
        rd |= {'rax', 'rdx'}
        wr |= {'rax', 'rdx'}
    if mn in ('pushq', 'popq', 'push', 'pop') or mn.startswith(('call', 'ret')):
        rd.add('rsp')
        wr.add('rsp')
    del regs
    return rd, wr


# ---------------------------------------------------------------- control flow and dataflow

def cfg(dirs, jumps):
    jt = collections.defaultdict(list)
    for a, b in jumps:
        jt[a].append(b)
    succ = []
    for i, d in enumerate(dirs):
        if d['kind'] != 'instr':
            succ.append([i + 1] if i + 1 < len(dirs) else [])
            continue
        mn = d['text'].split(' ')[0]
        nxt = [i + 1] if i + 1 < len(dirs) else []
        if mn.startswith('ret') or mn == 'ud2':
            succ.append([])
        elif mn.startswith('jmp'):
            succ.append(jt.get(i, []))
        elif mn.startswith('j'):
            succ.append(nxt + jt.get(i, []))
        else:
            succ.append(nxt)
    return succ


ALIGNED = ('vmovaps', 'vmovdqa', 'movaps', 'movdqa', 'vmovapd', 'movapd')


def analyze(fn):
    dirs, jumps, sym = parse_code(fn)
    succ = cfg(dirs, jumps)
    n = len(dirs)
    # state: depth (bytes below the entry RSP; None when unknown), regs: reg -> ('arg', r, k) | ('sp', depth at the
    # copy), slots: entry-relative offset -> value
    INIT = {'depth': 0, 'regs': {r: ('arg', r, 0) for r in ARGS}, 'slots': {}}
    states = [None] * n
    states[0] = INIT
    work = [0]
    acc = collections.defaultdict(list)       # arg reg -> [(off, width, store, i)]
    idxacc = collections.defaultdict(list)    # arg reg -> [i]
    stackw = set()
    labels = collections.defaultdict(int)     # label -> max end
    calls = []
    used = set()
    realign = 0
    realign_stop = None
    aligned = False
    probes = []
    divs = []
    escapes = set()
    maxcall = None
    maxdepth = 0

    def join(a, b):
        if a is None:
            return b
        regs = {k: v for k, v in a['regs'].items() if b['regs'].get(k) == v}
        slots = {k: v for k, v in a['slots'].items() if b['slots'].get(k) == v}
        return {'depth': a['depth'] if a['depth'] == b['depth'] else None, 'regs': regs, 'slots': slots}

    visits = collections.Counter()
    pending_stop = False
    while work:
        i = work.pop()
        visits[i] += 1
        if visits[i] > 50:
            continue
        st = states[i]
        d = dirs[i]
        regs = dict(st['regs'])
        slots = dict(st['slots'])
        depth = st['depth']
        fall = None
        if d['kind'] == 'instr':
            mn, ops, w = parse_instr(d)
            rd, wr = reads_writes(mn, ops)
            for r in rd:
                v = regs.get(r)
                if v and v[0] == 'arg' and v[1] == r and v[2] == 0:
                    used.add(r)
            # memory accesses
            for k, o in enumerate(ops):
                if o['k'] != 'mem' or mn.startswith(('lea', 'nop', 'prefetch')):
                    continue
                store = (k == len(ops) - 1) and not mn.startswith(NO_WRITE)
                if o['base'] == 'rip':
                    lab = o['sym'] or ''
                    m = re.match(r'([.\w]+?)(?:\+(\d+))?$', lab)
                    if m:
                        labels[m.group(1)] = max(labels[m.group(1)], int(m.group(2) or 0) + w)
                    continue
                bv = regs.get(o['base']) if o['base'] else None
                if o['base'] == 'rsp' or (bv and bv[0] == 'sp'):
                    if mn.startswith(ALIGNED):
                        aligned = True
                    base_d = depth if o['base'] == 'rsp' else bv[1]
                    if base_d is not None and o['disp'] is not None and o['idx'] is None:
                        rel = o['disp'] - base_d
                        if rel >= 8:
                            stackw.add((rel - 8) // 8)
                    continue
                if bv and bv[0] == 'arg' and o['disp'] is not None:
                    if o['idx'] is None:
                        acc[bv[1]].append((bv[2] + o['disp'], w, store, i))
                    else:
                        idxacc[bv[1]].append(i)
            # transfer
            nregs = dict(regs)
            for r in wr:
                nregs.pop(r, None)
            dst = ops[-1] if ops else None
            src = ops[0] if ops else None
            if mn in ('pushq', 'push'):
                if depth is not None:
                    depth += 8
                    if src and src['k'] == 'reg':
                        slots[-depth] = regs.get(src['r'])
            elif mn in ('popq', 'pop'):
                if depth is not None:
                    if dst and dst['k'] == 'reg':
                        v = slots.get(-depth)
                        if v:
                            nregs[dst['r']] = v
                    depth -= 8
            elif mn in ('subq', 'addq') and dst and dst.get('r') == 'rsp' and src['k'] == 'imm':
                if depth is not None and isinstance(src['v'], int):
                    depth += src['v'] if mn == 'subq' else -src['v']
                if pending_stop and mn == 'subq':
                    realign_stop = i + 1
                    pending_stop = False
            elif mn.startswith('and') and dst and dst.get('r') == 'rsp' and src['k'] == 'imm':
                al = -src['v'] if isinstance(src['v'], int) and src['v'] < 0 else 16
                realign = max(realign, al.bit_length() - 1)
                if depth is not None:
                    depth += (8 - depth) % al
                pending_stop = True
            elif mn in ('subq', 'addq') and dst and dst['k'] == 'reg' and src['k'] == 'imm' and \
                    isinstance(src['v'], int) and regs.get(dst['r'], ('',))[0] in ('sp', 'arg'):
                v = regs[dst['r']]
                if v[0] == 'sp' and v[1] is not None:
                    nregs[dst['r']] = ('sp', v[1] + (src['v'] if mn == 'subq' else -src['v']))
                elif v[0] == 'arg':
                    nregs[dst['r']] = ('arg', v[1], v[2] + (src['v'] if mn == 'addq' else -src['v']))
            elif mn == 'movq' and dst and dst['k'] == 'reg' and src['k'] == 'reg':
                if src['r'] == 'rsp':
                    nregs[dst['r']] = ('sp', depth)
                elif dst['r'] == 'rsp':
                    v = regs.get(src['r'])
                    depth = v[1] if v and v[0] == 'sp' else None
                else:
                    v = regs.get(src['r'])
                    if v:
                        nregs[dst['r']] = v
            elif mn == 'movq' and dst and dst['k'] == 'reg' and src['k'] == 'mem' and src['base'] == 'rsp' \
                    and src['idx'] is None and depth is not None and src['disp'] is not None:
                v = slots.get(src['disp'] - depth)
                if v:
                    nregs[dst['r']] = v
            elif mn == 'movq' and dst and dst['k'] == 'mem' and dst['base'] == 'rsp' and dst['idx'] is None \
                    and depth is not None and dst['disp'] is not None and src['k'] == 'reg':
                slots[dst['disp'] - depth] = regs.get(src['r'])
            elif mn == 'leaq' and dst and dst['k'] == 'reg' and src['k'] == 'mem' and src['idx'] is None \
                    and src['disp'] is not None:
                v = ('sp', depth) if src['base'] == 'rsp' else regs.get(src['base'])
                if v and v[0] == 'arg':
                    nregs[dst['r']] = ('arg', v[1], v[2] + src['disp'])
                elif v and v[0] == 'sp' and v[1] is not None:
                    if dst['r'] == 'rsp':
                        depth = v[1] - src['disp']
                    else:
                        nregs[dst['r']] = ('sp', v[1] - src['disp'])
            elif mn.startswith('div') and len(ops) == 1 and src['k'] == 'reg' and mn in ('divq', 'divl'):
                divs.append((i, 'W64' if mn == 'divq' else 'W32', src['r']))
            if mn.startswith('j') and not mn.startswith('jmp') and i > 0:
                p = dirs[i - 1]
                if p['kind'] == 'instr' and p['text'].startswith('cmpq %') and p['text'].endswith(', %rsp'):
                    x = ALIAS.get(p['text'].split()[1].rstrip(',')[1:])
                    v = regs.get(x)
                    if v and v[0] == 'sp' and v[1] is not None:
                        fall = v[1]
                        probes += [b for a2, b in jumps if a2 == i]
            if mn.startswith('call'):
                tgt = src.get('v') if src and src['k'] == 'lab' else None
                calls.append((i, tgt))
                for a2 in ARGS:
                    v = regs.get(a2)
                    if v and v[0] == 'arg':
                        escapes.add(v[1])
                if depth is not None:
                    maxcall = max(maxcall or 0, depth + 8)
                for r in CALLER_SAVED:
                    nregs.pop(r, None)
            if depth is not None:
                maxdepth = max(maxdepth, depth)
            regs = nregs
        ns = {'depth': depth, 'regs': regs, 'slots': slots}
        for j in succ[i]:
            if j >= n:
                continue
            nsj = ns
            if fall is not None and j == i + 1:
                nsj = dict(ns)
                nsj['depth'] = fall
                maxdepth = max(maxdepth, fall)
            nj = join(states[j], nsj)
            if nj != states[j]:
                states[j] = nj
                work.append(j)
    need = max(maxcall or 0, maxdepth)
    if realign:
        al = 1 << realign
        fsz = need + (8 - need) % al
        align = realign
    elif aligned:
        fsz = need + (8 - need) % 16
        align = 4
    else:
        fsz = need
        align = 0
    # caller regions: arguments read or written at fixed offsets
    regions = []
    for r in ARGS:
        a2 = [q for q in acc.get(r, []) if q[0] >= 0]
        if a2:
            regions.append({'reg': r, 'ghost': GHOST[r], 'size': max(q[0] + q[1] for q in a2),
                            'stores': sorted({(q[0], q[0] + q[1]) for q in a2 if q[2]}),
                            'neg': any(q[0] < 0 for q in acc.get(r, [])), 'idx': len(idxacc.get(r, []))})
    region_regs = {g['reg'] for g in regions}
    named = [r for r in ARGS if r in used and r not in region_regs]
    # results of each call: registers read before written after its return
    res = {}
    for (i, tgt) in calls:
        out = []
        for want in ('rax', 'rdx'):
            j = i + 1
            ok = False
            while j < n:
                d = dirs[j]
                if d['kind'] != 'instr':
                    j += 1
                    continue
                mn, ops, _ = parse_instr(d)
                rd, wr = reads_writes(mn, ops)
                if want in rd:
                    ok = True
                    break
                if want in wr or mn.startswith(('call', 'ret', 'jmp', 'ud2')):
                    break
                j += 1
            if ok:
                out.append(want)
        res[i + 1] = out
    heads = sorted({b for a2, b in jumps if b <= a2 and not trap_at(dirs, b)})
    ninstr = sum(1 for d in dirs if d['kind'] == 'instr')
    syms = sym_table()
    callees = sorted({syms.get(t, t) for _, t in calls if t})
    return {'fn': fn, 'sym': sym, 'n': ninstr, 'fsz': fsz, 'align': align, 'realign': bool(realign),
            'realign_stop': realign_stop, 'probes': sorted(set(probes)), 'divs': divs, 'regions': regions,
            'named': named, 'stack': (max(stackw) + 1) if stackw else 0, 'labels': dict(labels),
            'calls': len(calls), 'res': res, 'heads': heads, 'escapes': sorted(escapes), 'callees': callees,
            'idxargs': {r: len(v) for r, v in idxacc.items()}}


def trap_at(dirs, t):
    return t + 1 < len(dirs) and dirs[t + 1]['kind'] == 'instr' and dirs[t + 1]['text'].startswith('ud2')


# ---------------------------------------------------------------- label data

DATAC = None


def data_labels():
    """Label -> (size in bytes, little-endian 8-byte words or None where a word holds a label)."""
    global DATAC
    if DATAC is not None:
        return DATAC
    DATAC = {}
    if not os.path.exists(DATA):
        return DATAC
    src = open(DATA).read()
    for m in re.finditer(r'^def \w+ : List Directive := \[\n(.*?)\n\]', src, re.S | re.M):
        lab, bs, ok = None, bytearray(), True
        for l in m.group(1).split('\n'):
            if '.Directive.label' in l:
                if lab is not None:
                    DATAC[lab] = (len(bs), bytes(bs) if ok else None)
                lab = re.search(r'ConstExpr "([^"]*)"', l).group(1)
                bs, ok = bytearray(), True
            elif '.byteArray' in l:
                bs += bytes(int(x) for x in re.findall(r'\((\d+) : UInt8\)', l))
            elif '.Directive.word' in l:
                k = int(re.search(r'\((\d+) : Nat\)', l).group(1))
                v = re.search(r'ConstExpr.int64 \((-?\d+) : Int64\)', l)
                if v:
                    bs += (int(v.group(1)) % (1 << (8 * k))).to_bytes(k, 'little')
                else:
                    bs += bytes(k)
                    ok = False
            elif '.Directive.zero' in l or '.Directive.space' in l:
                k = re.search(r'\((\d+) : Nat\)', l)
                bs += bytes(int(k.group(1)) if k else 0)
        if lab is not None:
            DATAC[lab] = (len(bs), bytes(bs) if ok else None)
    return DATAC


# ---------------------------------------------------------------- files

HEAD = """module

{imports}

/-!
{doc}
-/

namespace {ns}

open X86 X86.Sym X86.Cfg X86.Code.F.{fn}

@[expose] public section

"""
TAIL = """
end

end {ns}
"""
LABEL_GHOST = 900


def symL(t):
    return t


def base_defs(a, extra_stops=None):
    """The base skeleton's Lean definitions: named, entry, base."""
    fn = a['fn']
    named = [(18 + k, GHOST[r]) for k, r in enumerate(a['named'])]
    rs = [(g['ghost'], g['size']) for g in a['regions']]
    dirty = []
    for k, g in enumerate(a['regions']):
        if g['stores']:
            dirty.append((k + 1, min(s[0] for s in g['stores']), max(s[1] for s in g['stores'])))
    labs = []
    dl = data_labels()
    for lab, need in sorted(a['labels'].items()):
        size = dl.get(lab, (need, None))[0] or need
        labs.append((lab, max(size, need), dl.get(lab, (0, None))[1]))
    stops = 'stopsL' if extra_stops is not None else '[]'
    opt = (' (stops := some stopsW)' if a.get('stoplist') else '') + \
        (f' (align := {a["align"]})' if a['align'] else '')
    stops += opt
    L = []
    L.append(f'/-- The named values: the arguments read as values ({", ".join(a["named"]) or "none"}). -/')
    L.append('def named : List (Nat × Sym) := [' + ', '.join(f'({g}, .var {v})' for g, v in named) + ']')
    if extra_stops is not None:
        L.append('')
        L.append('/-- The `.stop` directives (calls of walks reaching two calls, joins). -/')
        L.append('def stopsL : List Nat := [' + ', '.join(map(str, extra_stops)) + ']')
    if a.get('stoplist'):
        L.append('')
        L.append('/-- The directives walks stop at: the loop heads but the stack probe\'s, the `.stop`s. -/')
        L.append('def stopsW : List Nat := [' + ', '.join(map(str, a['stoplist'])) + ']')
    L.append('')
    rsL = '[' + ', '.join(f'({g}, {s})' for g, s in rs) + ']'
    fsz = a['fsz']
    if a['stack']:
        sa = 40 if not named else max(g for g, _ in named) + 1
        sa = max(sa, 40)
        a['stack_ghost'] = sa
        rsL = '[' + ', '.join([f'({g}, {s})' for g, s in rs] + [f'({sa}, {8 * a["stack"]})']) + ']'
        L.append(f'def cE : Cut2H := entryCutS code jumps {fsz} {rsL} {sa} {a["stack"]} {stops}')
    elif labs:
        kn = []
        for j, (lab, size, bs) in enumerate(labs):
            if bs is not None:
                for o in range(0, len(bs) - 7, 8):
                    kn.append((1 + len(rs) + j, o, int.from_bytes(bs[o:o + 8], 'little')))
        labsL = '[' + ', '.join(f'("{lab}", {size})' for lab, size, _ in labs) + ']'
        L.append(f'def labs : List (Label × Nat) := {labsL}')
        L.append('def lw : List Write := [' + ', '.join(f'⟨{r}, {o}, 8, .lit {v}⟩' for r, o, v in kn) + ']')
        L.append(f'def cE : Cut2H := entryCutL code jumps {fsz} {rsL} labs {LABEL_GHOST} lw {stops}')
    else:
        L.append(f'def cE : Cut2H := entryCut code jumps {fsz} {rsL} {stops}')
    L.append('')
    L.append('def base : Skel where')
    L.append('  code := code')
    L.append('  jumps := jumps')
    L.append(f'  fsz := {fsz}')
    L.append('  entry := cE')
    L.append('  named := named')
    regs = [f'({g}, {s})' for g, s in rs]
    if a['stack']:
        regs.append(f'({a["stack_ghost"]}, {8 * a["stack"]})')
        L.append(f'  stack := some ({a["stack_ghost"]}, {a["stack"]})')
    if labs and not a['stack']:
        regs += [f'({LABEL_GHOST + j}, {size})' for j, (lab, size, _) in enumerate(labs)]
        L.append('  labels := [' + ', '.join(f'({LABEL_GHOST + j}, "{lab}")' for j, (lab, _, _) in
                                             enumerate(labs)) + ']')
        kn = []
        for j, (lab, size, bs) in enumerate(labs):
            if bs is not None:
                for o in range(0, len(bs) - 7, 8):
                    kn.append(f'({LABEL_GHOST + j}, {o}, 8, .lit {int.from_bytes(bs[o:o + 8], "little")})')
        if kn:
            L.append('  known := [' + ', '.join(kn) + ']')
    L.append('  regions := [' + ', '.join(regs) + ']')
    if dirty:
        L.append('  dirty := [' + ', '.join(f'({r}, {lo}, {hi})' for r, lo, hi in dirty) + ']')
    if a['align']:
        L.append(f'  align := {a["align"]}')
    if a.get('stoplist'):
        L.append('  stopList := some stopsW')
    L.append('  joins := true')
    return L, named


def ctx_def(a):
    """The census context: results, `DIV`s, excluded heads."""
    resOf = '[' + ', '.join(f'({i}, [' + ', '.join('.' + r for r in rs) + '])'
                            for i, rs in sorted(a['res'].items()) if rs) + ']'
    divs = '[' + ', '.join(f'({i}, .{w}, .{r})' for i, w, r in a['divs']) + ']'
    excl = '[' + ', '.join(map(str, a['probes'])) + ']'
    return f'def ctx : Census.Ctx := {{ resOf := {resOf}, divs := {divs}, excl := {excl}, allSrcs := true }}'


def imports(fn, extra, meta_extra=()):
    lines = []
    for m in extra:
        lines.append(f'public import {m}')
    lines.append(f'public import X86.Code.F.{fn}')
    for m in list(meta_extra) + [f'X86.Code.F.{fn}', 'X86.Sym']:
        lines.append(f'public meta import {m}')
    return '\n'.join(lines)


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        f.write(text)


def mod_of(path):
    return path[:-5].replace('/', '.')


def cmd_disc(args):
    mods = []
    for fn in args.fns:
        a = analyze(fn)
        P = args.prefix or short(fn)
        ns = f'X86.Auto.{P}'
        L, named = base_defs(a)
        g = 18 + len(named)
        if a['stack']:
            g = max(g, a['stack_ghost'] + 1)
        extra = [a['realign_stop']] if a['realign_stop'] else []
        body = '\n'.join(L) + '\n  cuts := []\n\n' + ctx_def(a) + '\n\n' + \
            f'auto_discover ctx base {g} {extra}\n'
        doc = f'Discovery probe for `{fn}` (generated by `scripts/auto/gen_fn.py disc`).'
        path = f'{args.dir}/{P}Disc.lean'
        write(path, HEAD.format(imports=imports(fn, ['X86.Auto.Census'], ['X86.Auto.Census']), doc=doc, ns=ns,
                                fn=fn) + body + TAIL.format(ns=ns))
        os.makedirs(f'{args.dir}/census', exist_ok=True)
        a['gb'] = g
        json.dump(a, open(f'{args.dir}/census/{fn}.analysis.json', 'w'), indent=1, default=list)
        mods.append(mod_of(path))
    print(' '.join(mods))


def census_blocks(log):
    """Per probe file (by path), the lines between CENSUS-BEGIN and CENSUS-END."""
    out = {}
    txt = open(log).read()
    for m in re.finditer(r'(X86/Auto/\S+?\.lean):\d+:\d+: CENSUS-BEGIN\n(.*?)\nCENSUS-END', txt, re.S):
        out[m.group(1)] = m.group(2).split('\n')
    return out


def cmd_census(args):
    blocks = census_blocks(args.log)
    mods = []
    for fn in args.fns:
        P = args.prefix or short(fn)
        ns = f'X86.Auto.{P}'
        b = blocks.get(f'{args.dir}/{P}Disc.lean')
        if b is None:
            print(f'# {fn}: no discovery output', file=sys.stderr)
            continue
        sk0 = next(l[4:] for l in b if l.startswith('SK0 '))
        a = json.load(open(f'{args.dir}/census/{fn}.analysis.json'))
        g0 = a['gb']
        stl = next((l[6:] for l in b if l.startswith('STOPS ')), 'none')
        a['stoplist'] = [int(x) for x in re.findall(r'\d+', stl)] if 'some' in stl else None
        a['res'] = {int(k): v for k, v in a['res'].items()}
        cuts = split_ops(sk0[1:-1]) if sk0 != '[]' else []
        dirs, jumps, _ = parse_code(fn)
        files, locs = parse_loc(fn)
        stops = sorted({int(c.split()[1]) for c in cuts if c.startswith('.stop ')})
        L, named = base_defs(a, stops)
        cl = []
        hs = sorted({bb for aa, bb in jumps if bb <= aa and not trap_at(dirs, bb)})
        for j, c in enumerate(cuts):
            note = ''
            m = re.match(r'\.head (\d+)', c)
            if m:
                k = int(m.group(1))
                ln = line_of(files, locs, hs[k] + 1) if k < len(hs) else None
                note = f'head {k} at {hs[k] if k < len(hs) else "?"}' + (f' ({ln[0].split("/")[-1]}:{ln[1]})'
                                                                       if ln else '')
            m = re.match(r'\.stop (\d+)', c)
            if m:
                i = int(m.group(1))
                note = f'stop at {i}: {dirs[i]["text"] if i < len(dirs) else ""}'
            m = re.match(r'\.callFrom (\d+) (\d+)', c)
            if m:
                i = int(m.group(2))
                note = f'back from {dirs[i - 1]["text"][:90]}' if 0 < i <= len(dirs) else ''
            cl.append(f'    {c}' + (',' if j + 1 < len(cuts) else '') + f'  -- {j + 1}: {note}')
        g1 = g0
        skel = '\n'.join(L) + '\n  cuts := [\n' + '\n'.join(cl) + '\n  ]\n'
        names = ', '.join(f'c{j + 1}' for j in range(len(cuts)))
        doc = (f'`{fn}`: the skeleton (generated by `scripts/auto/gen_fn.py census`).\n\nEvery cut a walk reaches: '
               f'the loop heads, a `.stop` at each call of a walk reaching two calls, a `.callFrom` per call leaf. '
               f'Named values the templates drop are named by `autoBorn` (fresh ghosts from {g1}). Add heap ranges, '
               f'carves and element regions where a walk is stuck on a heap access (see the census).')
        body = skel.replace('def base : Skel where', 'def sk0 : Skel where') + \
            f'\ndef sk : Skel := sk0.autoBorn {g1}\n\n' + \
            (f'auto_cuts [{names}] := sk\n' if cuts else '')
        path = f'{args.dir}/{P}Cuts.lean'
        write(path, HEAD.format(imports=imports(fn, ['X86.Auto.Cuts', 'X86.Auto.BornInfer'],
                                                ['X86.Auto.Cuts', 'X86.Auto.BornInfer']), doc=doc, ns=ns, fn=fn) +
              body + TAIL.format(ns=ns))
        cbody = skel.replace('def base : Skel where', 'def sk0 : Skel where') + '\n' + ctx_def(a) + \
            f'\n\nauto_census ctx sk0 {g1}\n'
        doc = f'Census probe for `{fn}` (generated by `scripts/auto/gen_fn.py census`).'
        cpath = f'{args.dir}/{P}Census.lean'
        write(cpath, HEAD.format(imports=imports(fn, ['X86.Auto.Census'], ['X86.Auto.Census']), doc=doc,
                                 ns=ns + 'C', fn=fn) + cbody + TAIL.format(ns=ns + 'C'))
        a['cuts'] = cuts
        a['g0'] = g1
        a['stops'] = stops
        json.dump(a, open(f'{args.dir}/census/{fn}.analysis.json', 'w'), indent=1, default=list)
        mods.append(mod_of(cpath))
    print(' '.join(mods))


# ---------------------------------------------------------------- census parsing and classification

LEAF_RE = re.compile(r'^LEAF (\d+) (\d+) (\S+) ?(.*)$')


def parse_census(lines):
    cuts, walks, leaves = {}, {}, []
    for l in lines:
        if l.startswith('CUT '):
            m = re.match(r'CUT (\d+) i=(\d+) fb=(\w+) (.*)', l)
            cuts[int(m.group(1))] = {'i': int(m.group(2)), 'fb': m.group(3) == 'true', 'kind': m.group(4)}
        elif l.startswith('WALK '):
            p = l.split()
            walks[int(p[1])] = p[2]
        elif l.startswith('LEAF '):
            m = LEAF_RE.match(l)
            j, p, kind, rest = int(m.group(1)), int(m.group(2)), m.group(3), m.group(4)
            lf = {'cut': j, 'pos': p, 'kind': kind, 'raw': rest}
            ok = re.search(r'\bok=(\w+)', rest)
            lf['ok'] = ok.group(1) == 'true' if ok else None
            dm = re.search(r'dec=(.*?)( WHY |$)', rest)
            lf['dec'] = dm.group(1).strip() if dm else None
            wm = re.search(r' WHY (.*)$', rest)
            lf['why'] = wm.group(1) if wm else ''
            tm = re.search(r'-> (\w+)', rest)
            lf['target'] = tm.group(1) if tm else None
            if kind in ('stuck', 'trap'):
                lf['dir'] = int(rest.split()[0])
                rm = re.search(r'REGS (.*)$', rest)
                lf['regs'] = rm.group(1) if rm else ''
            if kind == 'at':
                lf['dir'] = int(rest.split()[0])
            if kind == 'call':
                lf['dir'] = int(rest.split()[0])
                lf['callee'] = rest.split()[1]
            leaves.append(lf)
    return cuts, walks, leaves


def reg_term(regs, r):
    m = re.search(rf'(?:^| ){r}=(.*?)(?= \w+=\(|$)', regs)
    return m.group(1) if m else None


def classify_stuck(dirs, lf):
    """Gap category of a stuck leaf, with a detail string."""
    i = lf['dir']
    d = dirs[i] if i < len(dirs) else {'text': '?', 'lean': '', 'kind': 'instr'}
    if d['kind'] != 'instr':
        return 'stuck-nondirective', d['text']
    mn, ops, w = parse_instr(d)
    mem = [o for o in ops if o['k'] == 'mem']
    if mn.startswith(('lea',)):
        mem = []
    if mem:
        o = mem[0]
        if o['base'] == 'rip':
            return 'mem-label (rip-relative data, needs a label region)', d['text']
        bt = reg_term(lf['regs'], o['base']) if o['base'] else None
        it = reg_term(lf['regs'], o['idx']) if o['idx'] else None
        if o['base'] == 'rsp':
            if o['idx']:
                return 'mem-frame-indexed (frame array at a symbolic index: Skel.bounds)', d['text']
            return 'mem-frame-out (frame access outside region 0: fsz/stack args)', d['text']
        if bt is None:
            return 'mem-base-unknown (base register not in the template: autoBorn/locs)', d['text']
        if bt.startswith('(.reg'):
            return 'mem-base-dropped (base register dropped by the template: autoBorn/locs)', d['text']
        if bt.startswith('(.ptr 0'):
            return 'mem-frame-indexed (frame array at a symbolic index: Skel.bounds)', d['text']
        if bt.startswith('(.ptr'):
            if o['idx']:
                return 'mem-region-indexed (indexed access into a fixed region: bounds or heap range)', d['text']
            return 'mem-region-out (offset beyond the inferred region size)', d['text']
        if '.load' in bt or '.loadx' in bt:
            return 'mem-loaded-ptr (pointer loaded from memory: heap range + carve, or a region)', d['text']
        if o['idx']:
            return 'mem-indexed-heap (base + index into a symbolic-size block: heap range + carve)', \
                d['text'] + f'  base={bt} idx={it}'
        return 'mem-ptr-value (pointer value not a region: heap range + carve or a region)', \
            d['text'] + f'  base={bt}'
    if mn.startswith('j'):
        return 'branch-unknown-flags (flags lost)', d['text']
    if mn.startswith('ret'):
        return 'ret-unknown', d['text']
    if mn.startswith(('push', 'pop')):
        return 'stack-op (push/pop outside the frame model)', d['text']
    return f'unsupported-instr ({mn})', d['text']


def classify_fail(lf):
    why = lf['why']
    k = lf['kind']
    if k == 'at':
        if lf['target'] == 'none':
            return 'edge-no-target (walk reaches a directive with no cut)'
        if 'heap:' in why:
            return 'edge-heap (heap ranges differ)'
        if 'register' in why:
            return 'edge-reg (template register not matched by the leaf)'
        if 'word' in why:
            return 'edge-word (template word not matched)'
        if 'range' in why:
            return 'edge-dirty (leaf writes a range the target does not mark dirty)'
        if 'alias' in why:
            return 'edge-alias'
        if 'infer binds' in why:
            return 'edge-infer-fixed-ghost'
        return 'edge-other'
    if k == 'call':
        if lf['target'] == 'none':
            return 'call-no-target (call leaf without a call cut)'
        if 'register' in why:
            return 'call-reg (template register not callee-saved or result)'
        if 'word' in why:
            return 'call-word (template word not matched)'
        if 'range' in why:
            return 'call-dirty'
        if 'heap' in why:
            return 'call-heap'
        if 'element regions' in why or 'B has element' in why:
            return 'call-elem'
        return 'call-other'
    if k == 'ret':
        r = lf['raw']
        if 'exit=false' in r:
            return 'ret-exit (RSP/return address/saved registers at the ret)'
        if 'foot=false' in r:
            return 'ret-foot (writes outside frame and written regions)'
        if 'r0=false' in r:
            return 'ret-frame'
        return 'ret-other'
    if k == 'out':
        return 'tail (tail jump: TailKit, not from the entry state)'
    return 'other'


def cmd_emit(args):
    blocks = census_blocks(args.log)
    for fn in args.fns:
        P = args.prefix or short(fn)
        ns = f'X86.Auto.{P}'
        b = blocks.get(f'{args.dir}/{P}Census.lean')
        a = json.load(open(f'{args.dir}/census/{fn}.analysis.json'))
        dirs, jumps, _ = parse_code(fn)
        files, locs = parse_loc(fn)
        if b is None:
            rec = {'fn': fn, 'n': a['n'], 'status': 'no-census', 'gaps': [{'cat': 'census-failed (build error or '
                                                                                  'timeout)', 'n': a['n']}]}
            json.dump(rec, open(f'{args.dir}/census/{fn}.json', 'w'), indent=1)
            continue
        cuts, walks, leaves = parse_census(b)
        W, E, holes = [], [], []
        fbs = {j for j, c in cuts.items() if c['fb']}
        leaves = [lf for lf in leaves if lf['cut'] not in fbs]
        walked = sorted(j for j, w in walks.items() if w.startswith('leaves=') and j not in fbs)
        divs = {d[0]: d for d in a['divs']}
        for j in walked:
            c = 'cE' if j == 0 else f'c{j}'
            wn = 'wE' if j == 0 else f'w{j}'
            ci = cuts[j]['i'] if j in cuts else 0
            if ci in divs:
                _, wd, rd = divs[ci]
                W.append(f'/-- After the `DIV` at {ci} (`At2H.div`). -/')
                W.append(f'def S{j}d : SState := (divState .{wd} .{rd} {c}.toCut2.S).getD {c}.toCut2.S')
                W.append(f'theorem div{j} : divState .{wd} .{rd} {c}.toCut2.S = some S{j}d := by decide +kernel')
                W.append(f'auto_walk {wn} := run code jumps sk0.stops ({c}.i + 1) S{j}d')
            else:
                W.append(f'auto_walk {wn} := run code jumps sk0.stops {c}.i (sk0.startS {c})')
        seen = set()
        gaps = []
        for lf in leaves:
            j = lf['cut']
            tag = f'{j}_{lf["pos"]}'
            if lf['kind'] in ('at', 'call', 'ret'):
                if lf['ok'] and lf['dec']:
                    if lf['dec'] in seen:
                        continue
                    seen.add(lf['dec'])
                    pre = {'at': 'e', 'call': 'k', 'ret': 'r'}[lf['kind']]
                    E.append(f'theorem {pre}{tag} : {lf["dec"]} = true := by decide +kernel')
                else:
                    cat = classify_fail(lf)
                    gaps.append({'cat': cat, 'cut': j, 'leaf': lf['pos'], 'detail': (lf['why'] or lf['raw'])[:300]})
                    holes.append(f'-- HOLE {cat}: cut {j} leaf {lf["pos"]}: ' +
                                 (lf['dec'] or lf['raw'])[:200] + (f'\n--   why: {lf["why"][:400]}' if lf['why']
                                                                  else ''))
            elif lf['kind'] == 'out':
                if lf['ok']:
                    st = re.search(r'(w\w+\.S\d+)', lf['raw'])
                    E.append(f'-- tail from cut {j} leaf {lf["pos"]}: At2H.tailAt\'s decisions hold')
                else:
                    cat = classify_fail(lf)
                    gaps.append({'cat': cat, 'cut': j, 'leaf': lf['pos'], 'detail': lf['raw'][:300]})
                    holes.append(f'-- HOLE {cat}: cut {j} leaf {lf["pos"]}: {lf["raw"][:200]}')
            elif lf['kind'] == 'stuck':
                cat, det = classify_stuck(dirs, lf)
                ln = line_of(files, locs, lf['dir'])
                gaps.append({'cat': cat, 'cut': j, 'leaf': lf['pos'], 'dir': lf['dir'], 'detail': det,
                             'src': f'{ln[0].split("/")[-1]}:{ln[1]}' if ln else ''})
                holes.append(f'-- HOLE {cat}: cut {j} leaf {lf["pos"]} stuck at {lf["dir"]}: {det}')
        for j, w in walks.items():
            if not w.startswith('leaves=') and w != 'unwalked':
                gaps.append({'cat': 'walk-fails (run returns none)', 'cut': j})
                holes.append(f'-- HOLE walk-fails: cut {j}')
        divdirs = {d[0] for d in a['divs']}
        for j, c in cuts.items():
            if c['fb']:
                m = re.match(r'\.callFrom (\d+)', c['kind'])
                src = int(m.group(1)) if m else None
                if src is not None and src in cuts and cuts[src]['i'] in divdirs:
                    cat = 'div-cut (Skel.leaves walks a cut at a DIV from the DIV: stuck, no template after it)'
                elif src is not None and src in fbs:
                    cat = 'cut-fallback-secondary (its source has no template)'
                else:
                    cat = 'cut-fallback (template not inferred: the entry\'s)'
                gaps.append({'cat': cat, 'cut': j, 'detail': c['kind']})
        # instructions blocked: those reachable from a gap's cut (approximation: the cut's walk and all after)
        doc = (f'`{fn}`: the walks and every edge decision (generated by `scripts/auto/gen_fn.py emit`).\n\n'
               f'Holes (decisions that do not hold or walks stuck), with the failing conjuncts, are listed at the end.')
        body = '\n'.join(W) + '\n\n' + '\n'.join(E) + '\n' + ('\n' + '\n'.join(holes) + '\n' if holes else '')
        path = f'{args.dir}/{P}Walks.lean'
        cm = mod_of(args.dir + '/' + P + 'Cuts.lean')
        deps = [cm, 'X86.Auto.Leaf', 'X86.Auto.RulesHD', 'X86.Auto.RulesK', 'X86.Auto.AlignJ', 'X86.Sym.Div']
        write(path, HEAD.format(imports=imports(fn, deps, [cm, 'X86.Sym.Div']),
                                doc=doc, ns=ns, fn=fn) + body + TAIL.format(ns=ns))
        nleaves = len(leaves)
        nok = sum(1 for lf in leaves if lf['kind'] in ('at', 'call', 'ret') and lf['ok'])
        ndec = sum(1 for lf in leaves if lf['kind'] in ('at', 'call', 'ret'))
        stuck = sum(1 for lf in leaves if lf['kind'] == 'stuck')
        traps = sum(1 for lf in leaves if lf['kind'] == 'trap')
        blocked = blocked_instrs(dirs, jumps, gaps, cuts)
        for g in gaps:
            g['blocked'] = blocked.get((g.get('cut'), g.get('dir')), 0)
        rec = {'fn': fn, 'n': a['n'], 'cuts': len(cuts), 'walks': len(walked), 'leaves': nleaves, 'decisions': ndec,
               'decide': nok, 'stuck': stuck, 'traps': traps, 'gaps': gaps,
               'full': not gaps, 'status': 'ok', 'realign': a['realign'], 'stack': a['stack'],
               'labels': len(a['labels']), 'regions': len(a['regions'])}
        json.dump(rec, open(f'{args.dir}/census/{fn}.json', 'w'), indent=1)
        write_stubs(args, fn, P, ns, a, a.get('cuts', []))
        print(f'{fn}: cuts {len(cuts)} walks {len(walked)} decisions {nok}/{ndec} stuck {stuck} gaps {len(gaps)}')


def blocked_instrs(dirs, jumps, gaps, cuts):
    """Instructions reachable from each gap's point (a stuck directive, or the cut's directive), as a rough measure
    of what the gap blocks."""
    succ = cfg(dirs, jumps)
    out = {}
    for g in gaps:
        start = g.get('dir')
        if start is None:
            c = cuts.get(g.get('cut'))
            start = c['i'] if c else 0
        key = (g.get('cut'), g.get('dir'))
        seen, work = set(), [start]
        while work:
            i = work.pop()
            if i in seen or i >= len(dirs):
                continue
            seen.add(i)
            work.extend(succ[i])
        out[key] = sum(1 for i in seen if dirs[i]['kind'] == 'instr')
    return out


# ---------------------------------------------------------------- stubs

def callee_contracts(callee):
    """Program theorems concluding `Spec (Host.addrOf X86.Code.F.<callee>.offset) Pre Post`: (file, name, Pre, Post)."""
    out = []
    key = f'Spec (Host.addrOf X86.Code.F.{callee}.offset)'
    for p in sorted(glob.glob('X86/Pilot/*Program.lean')):
        src = open(p).read()
        for m in re.finditer(re.escape(key) + r'\s+(\(.*?\)|\S+)\s+(\(.*?\)|\S+?)\s*:=', src):
            line = src.rfind('\n', 0, m.start())
            if not re.match(r'\s*$', src[line + 1:m.start()]) and 'theorem' not in src[line + 1:m.start()]:
                continue
            th = list(re.finditer(r'theorem (\S+)', src[:m.start()]))
            if th:
                out.append((os.path.basename(p), th[-1].group(1), m.group(1), m.group(2)))
    return out


def queue_row(fn):
    if not QUEUE or not os.path.exists(QUEUE):
        return {}
    import csv
    for r in csv.DictReader(open(QUEUE), delimiter='\t'):
        if r['fn'] == fn:
            return r
    return {}


def write_stubs(args, fn, P, ns, a, cuts):
    row = queue_row(fn)
    calls = [c for c in cuts if c.startswith('.callFrom')]
    cl = []
    for c in a['callees']:
        cs = callee_contracts(c) if c in sym_table().values() else []
        if cs:
            f, t, pre, post = cs[0]
            cl.append(f'-- callee {c}: X86.Pilot.{t} ({f}): Pre {pre}, Post {post}')
        else:
            cl.append(f'-- callee {c}: no program theorem found (library call or unproved)')
    own = [f'(W m, {a["fsz"]} + 8)'] + [f'(arg{g["reg"].capitalize()} m, {g["size"]})' for g in a['regions']
                                         if g['stores']]
    ro = [f'(arg{g["reg"].capitalize()} m, {g["size"]})' for g in a['regions'] if not g['stores']]
    accs = '\n'.join(f'def arg{r.capitalize()} (m : MachineData) : BitVec 64 := reg m .{r}'
                     for r in ARGS if any(g['reg'] == r for g in a['regions']) or r in a['named'])
    defs = f"""section

variable [XHostV] [AllocModel]

-- The Rust signature (queue): `{row.get('dem', '?')}`, `{row.get('src', '?')}`.
{accs}

/-- The frame window, from the return slot down (`fsz` {a['fsz']}; add the callees' window if one runs inside). -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 {a['fsz']}

/-- HOLE: the owned cells (the frame, each `&mut` cell; the generator lists the caller regions the code writes). -/
def own (m : MachineData) : List Rng := [{', '.join(own)}]
/-- HOLE: the read-only cells (each `&` cell the code reads, tables). -/
def ro ({'m' if ro else '_'} : MachineData) : List Rng := [{', '.join(ro)}]

/-- HOLE: the precondition: `Sep` over the cells, then the pure facts that exclude every trap. -/
structure PreV (m : MachineData) : Prop where
  sep : Sep m.dmem (own m) (ro m)
  df : m.df = false

/-- HOLE: the postcondition (`PostN`/`PostB` over the written cells, `Saved`, the model's values). -/
def PostV (m m' : MachineData) : Prop := PostN m m' (own m)

{chr(10).join(cl)}

end
"""
    doc = (f'`{fn}`: contract stub (generated by `scripts/auto/gen_fn.py emit`). Every `HOLE` is the agent\'s: '
           f'read the Rust, write the model, state the cells.')
    path = f'{args.dir}/{P}Defs.lean'
    head = HEAD.format(imports='public import X86.Auto.ViewSpec\npublic import X86.Auto.ViewInv', doc=doc, ns=ns,
                       fn=fn).replace(f'open X86 X86.Sym X86.Cfg X86.Code.F.{fn}',
                                      'open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V')
    write(path, head + defs + TAIL.format(ns=ns))
    steps = [f'/- HOLE: one theorem per walked cut (README section 4): `refine hA.walk hp wX (by walk_ret) ?_` then '
             f'`auto_leaves`. The cuts: -/']
    for j, c in enumerate(cuts):
        steps.append(f'-- c{j + 1}: {c}')
    path2 = f'{args.dir}/{P}Steps.lean'
    write(path2, HEAD.format(imports=f'public import {mod_of(args.dir + "/" + P + "Walks.lean")}\n'
                                     f'public import {mod_of(args.dir + "/" + P + "Defs.lean")}',
                             doc=f'`{fn}`: steps stub (generated).', ns=ns, fn=fn) + '\n'.join(steps) + '\n' +
          TAIL.format(ns=ns))
    prog = f"""/- HOLE: the spec (README section 6: `Eventually.bind`, `Sym.loop` per head on a Rust measure) and the
program theorem, its callees' contracts discharged by their program theorems:

theorem {P[1:2].lower() + P[2:]}V [XHostV] (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.{fn}.offset) {ns}.PreV {ns}.PostV := by
  exact HOLE
-/
"""
    path3 = f'{args.dir}/{P}Program.lean'
    write(path3, HEAD.format(imports=f'public import {mod_of(args.dir + "/" + P + "Steps.lean")}', doc=f'`{fn}`: '
                             f'spec and program theorem stub (generated).', ns=ns, fn=fn) + prog + TAIL.format(ns=ns))


# ---------------------------------------------------------------- report

def cmd_report(args):
    recs = []
    for p in sorted(glob.glob(f'{args.dir}/census/*.json')):
        if p.endswith('.analysis.json'):
            continue
        recs.append(json.load(open(p)))
    cats = collections.defaultdict(lambda: {'fns': set(), 'leaves': 0, 'blocked': 0, 'ex': None})
    for r in recs:
        per = collections.defaultdict(int)
        for g in r.get('gaps', []):
            c = cats[g['cat']]
            c['fns'].add(r['fn'])
            c['leaves'] += 1
            per[g['cat']] = max(per[g['cat']], g.get('blocked', r['n']))
            if c['ex'] is None or r['n'] < c['ex'][0]:
                c['ex'] = (r['n'], r['fn'], g)
        for k, v in per.items():
            cats[k]['blocked'] += v
    full = [r for r in recs if r.get('full')]
    out = {'functions': len(recs), 'full': len(full), 'full_fns': [r['fn'] for r in full],
           'instr': sum(r['n'] for r in recs), 'full_instr': sum(r['n'] for r in full),
           'categories': sorted(({'cat': k, 'fns': len(v['fns']), 'leaves': v['leaves'], 'blocked': v['blocked'],
                                  'example': {'fn': v['ex'][1], 'n': v['ex'][0], 'gap': v['ex'][2]}}
                                 for k, v in cats.items()), key=lambda x: -x['blocked']),
           'per_function': recs}
    json.dump(out, open(args.json, 'w'), indent=1)
    L = [f'# Census of the remaining functions (gen_fn.py)', '',
         f'{len(recs)} functions, {out["instr"]} instructions. Fully deciding skeleton out of the generator, no hand '
         f'hints: **{len(full)} functions ({out["full_instr"]} instructions)**.', '',
         '## Gap categories, ranked by instructions blocked', '',
         '| category | functions | leaves | instr blocked | smallest example |', '|---|---|---|---|---|']
    for c in out['categories']:
        g = c['example']['gap']
        ex = f'{c["example"]["fn"]} ({c["example"]["n"]}): cut {g.get("cut")} ' + \
            (f'dir {g["dir"]} ' if 'dir' in g else '') + (g.get('detail', '') or '')[:120].replace('|', '/')
        L.append(f'| {c["cat"]} | {c["fns"]} | {c["leaves"]} | {c["blocked"]} | {ex} |')
    L += ['', '## Per function', '', '| fn | instr | cuts | walks | decide | stuck | traps | gaps (category: count) |',
          '|---|---|---|---|---|---|---|---|']
    for r in sorted(recs, key=lambda r: -r['n']):
        cc = collections.Counter(g['cat'].split(' ')[0] for g in r.get('gaps', []))
        L.append(f'| {r["fn"]} | {r["n"]} | {r.get("cuts", "-")} | {r.get("walks", "-")} | '
                 f'{r.get("decide", "-")}/{r.get("decisions", "-")} | {r.get("stuck", "-")} | {r.get("traps", "-")} | '
                 + ', '.join(f'{k}: {v}' for k, v in cc.most_common()) + ' |')
    open(args.md, 'w').write('\n'.join(L) + '\n')
    print(f'{len(recs)} functions, full {len(full)}')


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('cmd', choices=['analyze', 'disc', 'census', 'emit', 'report'])
    ap.add_argument('fns', nargs='*')
    ap.add_argument('--dir', default='X86/Auto/Gen')
    ap.add_argument('--prefix')
    ap.add_argument('--log')
    ap.add_argument('--json', default='census.json')
    ap.add_argument('--md', default='census.md')
    args = ap.parse_args()
    if args.cmd == 'analyze':
        for fn in args.fns:
            print(json.dumps(analyze(fn), indent=1, default=list))
    else:
        {'disc': cmd_disc, 'census': cmd_census, 'emit': cmd_emit, 'report': cmd_report}[args.cmd](args)


if __name__ == '__main__':
    main()
