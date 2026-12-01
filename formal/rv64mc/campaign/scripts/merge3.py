#!/usr/bin/env python3
"""Resolve merge conflicts in README.md and notes/total-status.md when resolve.py stops (both sides edited one long
line). Run from formal/rv64mc during a merge (MERGE_HEAD set): `python3 campaign/scripts/merge3.py`.

Per conflicting line, matched between the two sides by its key (a status row by its index, a bullet by its start):
* a status row (total-status' `| height | idx |`, status' `| idx | `name` |`): the side whose row says `yes`
  (ours when both or neither); in status.md the side whose row changed from the base;
* README's `Table/` list: ours, with theirs' new backticked names appended before the closing text;
* any other line: a three-way merge by sentences against the merge base, keeping ours' sentences and inserting
  theirs' new ones after their predecessor (a sentence both sides struck or rewrote stays ours').
Lines only one side has are kept. Check the result: rows that went backwards, README names, the summary counts.
"""
import re, subprocess, sys

def sh(*a):
    return subprocess.run(a, capture_output=True, text=True, check=True).stdout

mb = sh('git', 'merge-base', 'HEAD', 'MERGE_HEAD').strip()

def base(p):
    try:
        return sh('git', 'show', f'{mb}:formal/rv64mc/{p}').split('\n')
    except subprocess.CalledProcessError:
        return []

def key(l):
    m = re.match(r'\| \d+ \| (\d+) \|', l) or re.match(r'\| (\d+) \| `', l)
    if m:
        # total-status has two tables keyed by index: the total one and the no-abort one (`BoolB…` theorems)
        return ('row', m.group(1), 'B' if re.search(r'BoolB\d', l) else 'T')
    return ('b', l.replace('~~', '')[:70])

def sents(l):
    return re.split(r'(?<=[.)])\s+(?=[A-Z~`(*0-9])', l)

def norm(s):
    return s.replace('~~', '')

def merge_line(b, o, t):
    if o == t or b is None or t == b:
        return o
    if o == b:
        return t
    if o.startswith('* `Rv64mc/Table/`'):
        mods = set(subprocess.run(['git', 'ls-files', 'Rv64mc/Table'], capture_output=True, text=True).stdout.split())
        mods = {'`' + m.split('/')[-1][:-5] + '`' for m in mods if m.endswith('.lean')}
        names_o = re.findall(r'`[A-Za-z0-9]+`', o)
        new = [n for n in re.findall(r'`[A-Za-z0-9]+`', t) if n not in names_o and n in mods]
        names_o = [n for n in names_o if n in mods] or names_o
        if not new:
            return o
        last = names_o[-1]
        k = o.rindex(last) + len(last)
        return o[:k] + ''.join(', ' + n for n in new) + o[k:]
    B, O, T = sents(b), sents(o), sents(t)
    bs, os_ = {norm(s) for s in B}, {norm(s) for s in O}
    res = list(O)
    for i, s in enumerate(T):
        if norm(s) in bs or norm(s) in os_:
            continue
        j = len(res)
        for pi in range(i - 1, -1, -1):
            hit = [k for k, r in enumerate(res) if norm(r) == norm(T[pi])]
            if hit:
                j = hit[0] + 1
                break
        res.insert(j, s)
    return ' '.join(res)

def resolve(p):
    s = open(p).read()
    bk = {key(l): l for l in base(p)}
    def fix(m):
        O = m.group(1).rstrip('\n').split('\n')
        T = m.group(2).rstrip('\n').split('\n')
        tk = {key(l): l for l in T}
        ok = {key(l) for l in O}
        out = []
        for l in O:
            k = key(l)
            t = tk.get(k, l)
            if k[0] == 'row':
                b = bk.get(k)
                if '| yes |' in t and '| yes |' not in l:
                    out.append(t)
                elif b is not None and l == b:
                    out.append(t)
                else:
                    out.append(l)
            else:
                out.append(merge_line(bk.get(k), l, t))
        out += [l for l in T if key(l) not in ok]
        return '\n'.join(out) + '\n'
    s2, n = re.subn(r'<<<<<<< HEAD\n(.*?)=======\n(.*?)>>>>>>> [^\n]*\n', fix, s, flags=re.S)
    open(p, 'w').write(s2)
    print(f'{p}: {n} conflict(s) resolved')

for p in sys.argv[1:] or ['README.md', 'notes/total-status.md']:
    resolve(p)
