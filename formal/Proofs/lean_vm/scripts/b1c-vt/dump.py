# usage: python3 -I dump.py <lean_vm>/LeanVM/Guest/Data vt_ir.txt
# Writes verify_tables' parameters (`params: …`, the first line) and its body (its namespace `core{j}`, chunks c0, c1,
# …) one statement a line, indexed, each callee (an index, `FnId`, in the core IR) written `fn_idx% «stable name»`;
# the function is found by its name (`Data/NameStrings.lean`, `scripts/coredata.py`).
import re, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import coredata
data = Path(sys.argv[1])
data = data if data.is_dir() else data.parent
pairs, _ = coredata.name_strings(data)
names = [c for _, c in pairs]
if 'verify_tables' not in names:
    sys.exit(f'dump.py: no verify_tables in the core IR of {data}')
jv = names.index('verify_tables')
src = coredata.indexed_texts(data)[jv]
m = re.search(rf'^noncomputable def (core{jv}) : Core\.Fn where\n  id := \d+\n  params := \[(.*)\]$', src, re.M)


def ref(f):
    """The callee of index `f` by its stable name."""
    return f'fn_idx% «{pairs[int(f) - 1][0]}»'


def callees(s):
    """A statement's text, its callees by stable name."""
    s = re.sub(r'\.call (\d+) ', lambda m: f'.call {ref(m.group(1))} ', s)
    s = re.sub(r'(\.callIf \(\.n \d+\)) (\d+) ', lambda m: f'{m.group(1)} {ref(m.group(2))} ', s)
    return re.sub(r'(\.dispatch \(\.n \d+\)) (\[[\d, ]*\]|\((?:\d+ :: )+\[\]\))',
                  lambda m: m.group(1) + ' ' + re.sub(r'\d+', lambda d: ref(d.group(0)), m.group(2)), s)


i = src.index(f'namespace {m.group(1)}\n')
j = src.index(f'end {m.group(1)}', i)
params = m.group(2)
sec = src[i:j]
chunks = {}
for m in re.finditer(r'noncomputable def (c\d+) : List Core.Stmt := \(\n(.*?)\n  \[\]\)', sec, re.S):
    chunks[m.group(1)] = m.group(2)
# a chunk written as a list literal, its statements separated by commas (the body's last chunk)
for m in re.finditer(r'noncomputable def (c\d+) : List Core.Stmt := \[\n(.*?)\]\n\n', sec, re.S):
    body = m.group(2)
    depth = 0; out = ''
    for k, ch in enumerate(body):
        if ch in '([': depth += 1
        elif ch in ')]': depth -= 1
        out += ' ::' if depth == 0 and ch == ',' and body.startswith(',\n', k) else ch
    chunks[m.group(1)] = out
stmts = []
for c in sorted(chunks, key=lambda c: int(c[1:])):
    body = chunks[c]
    depth = 0; cur = ''; k = 0
    while k < len(body):
        ch = body[k]
        if ch in '([': depth += 1
        elif ch in ')]': depth -= 1
        if depth == 0 and body.startswith(' ::\n', k):
            stmts.append(cur.strip()); cur = ''; k += 4; continue
        cur += ch; k += 1
    if cur.strip(): stmts.append(cur.strip())
with open(sys.argv[2], 'w') as out:
    out.write(f'params: {params}\n')
    for k, s in enumerate(stmts):
        out.write(f'{k}: {callees(re.sub(chr(92)+"s+", " ", s))}\n')
print(len(stmts))
