# usage: python3 -I genbtwin.py > ../../Guest/Functions/Tables/VerifyTablesComplete/BTwin.lean
# Replays the soundness's algebraic lemmas of the bus sides (stated on VtH) on VtP: the theorems of
# VerifyTables/{PushFw,PushPad,PullTotal,PullSels,CountTotal}.lean, renamed vt_ -> vtP_, vtPullSels -> vtPPullSels.
import re, os
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../Guest/Functions/Tables/VerifyTables/')
files = ['PushFw', 'PushPad', 'PullTotal', 'PullSels', 'CountTotal']
out = []
for f in files:
    src = open(D + f + '.lean').read()
    body = src[src.index('@[expose] public section') + len('@[expose] public section'):src.rindex('end\nend LeanVM')]
    # split into top-level chunks starting at a line beginning a declaration-ish token
    lines = body.split('\n')
    chunks = []; cur = []
    for ln in lines:
        if re.match(r'(theorem|def|abbrev|set_option|/--|noncomputable def)\b', ln) and cur and not re.match(r'(set_option|/--)', cur[-1] if cur else ''):
            # start a new chunk unless the previous line was a set_option/doc prefix
            if not (cur and (cur[-1].startswith('set_option') or cur[-1].startswith('/--') or cur[-1].endswith('-/') and cur[-1].startswith('/--'))):
                chunks.append(cur); cur = []
        cur.append(ln)
    chunks.append(cur)
    for ch in chunks:
        txt = '\n'.join(ch).strip('\n')
        if not re.search(r'^theorem ', txt, re.M): continue
        if 'VtH' not in txt: continue
        txt = txt.replace('VtH rd σ', 'VtP rd σ')
        txt = re.sub(r'^theorem vt_', 'theorem vtP_', txt, flags=re.M)
        txt = re.sub(r'^theorem vtPullSels', 'theorem vtPPullSels', txt, flags=re.M)
        out.append(txt)
names = set()
for t in out:
    names.update(re.findall(r'^theorem (vtP_\w+)', t, re.M))
out = [re.sub(r'\bvt_(\w+)', lambda m: 'vtP_' + m.group(1) if 'vtP_' + m.group(1) in names else m.group(0), t) for t in out]
print('''/-
  Guest.Functions.Tables.VerifyTablesComplete.BTwin

  The soundness's algebra of the bus sides, replayed on `VtP` (generated:
  scripts/b1c-vt/genbtwin.py from VerifyTables/{PushFw,PushPad,PullTotal,PullSels,CountTotal}.lean).
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.BBase
public import Guest.Functions.Tables.VerifyTables.AsmTotals

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Verifier Common.Parameters

@[expose] public section
''')
print('\n\n'.join(out))
print('''
end
end LeanVM.Guest.Functions.Tables''')
