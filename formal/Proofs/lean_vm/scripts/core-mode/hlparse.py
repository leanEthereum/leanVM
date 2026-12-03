"""Parse the heap check's generated GenHL modules: per function its tables (lanes) and its stream."""
import re
TABS = ['W', 'P', 'R', 'F', 'M', 'E', 'B', 'BE', 'A', 'K', 'PF', 'Q', 'QR', 'EQ']
CNTS = ['nW', 'nP', 'nR', 'nF', 'nE', 'nM', 'nA', 'nK', 'nPF', 'nQ', 'nQR', 'nEQ']
WIDTH = {'W': 3, 'P': 1, 'R': 5, 'F': 4, 'M': 4, 'E': 3, 'A': 2, 'K': 1, 'PF': 3, 'Q': 6, 'QR': 2, 'EQ': 3}

def tok(s):
    return re.findall(r'\.node|\.leaf|nat_hex% "[0-9a-f]*"|\(|\)|,|⟨|⟩|[0-9]+', s)

class P:
    def __init__(self, ts): self.ts = ts; self.i = 0
    def peek(self): return self.ts[self.i]
    def nxt(self): t = self.ts[self.i]; self.i += 1; return t
    def eat(self, t): assert self.nxt() == t, (t, self.ts[self.i - 1:self.i + 5])
    def lt(self):
        t = self.nxt()
        if t == '(':
            v = self.lt(); self.eat(')'); return v
        if t == '.leaf': return ('leaf', self.num())
        assert t == '.node', t
        return ('node', self.lt(), self.lt())
    def num(self):
        t = self.nxt()
        if t == '(':
            v = self.num(); self.eat(')'); return v
        if t.startswith('nat_hex'): return int(t[10:-1] or '0', 16)
        return int(t)

def leaves(t, k=0, step=1, out=None):
    """Leaves by chunk index: a node routes chunk k by its low bit (even left, k / 2)."""
    if out is None: out = {}
    if t[0] == 'leaf': out[k] = t[1]; return out
    leaves(t[1], k, step * 2, out); leaves(t[2], k + step, step * 2, out); return out

def lanes(t, n):
    ch = leaves(t); return [(ch.get(i // 128, 0) >> (64 * (i % 128))) & ((1 << 64) - 1) for i in range(n)]

def parse_tabs(s):
    p = P(tok(s)); p.eat('⟨'); lts = []
    for k in range(14):
        lts.append(p.lt()); p.eat(',')
    cn = []
    for k in range(12):
        cn.append(p.num())
        if k < 11: p.eat(',')
    p.eat('⟩')
    return dict(zip(TABS, lts)), dict(zip(CNTS, cn))

def glue(ps):
    out = []
    for j, P_ in enumerate(ps):
        out += P_ if j == len(ps) - 1 else P_[:-1]
    return out

def functions(path):
    src = open(path).read(); res = []
    for ns in re.split(r'\nnamespace ', src)[1:]:
        name = ns.split('\n', 1)[0]
        m = re.search(r'def tabs : HLoc\.Tabs := data% (⟨.*?⟩)\n', ns)
        if not m: continue
        lts, cn = parse_tabs(m.group(1))
        parts = {}
        for mi in re.finditer(r'def items(\d+) : List ℕ := data% \[(.*?)\]\n', ns):
            parts[int(mi.group(1))] = [int(h, 16) for h in re.findall(r'nat_hex% "([0-9a-f]+)"', mi.group(2))]
        ps = [parts[k] for k in sorted(parts)]
        res.append(dict(name=name, lts=lts, cn=cn, I=glue(ps), parts=ps))
    return res
