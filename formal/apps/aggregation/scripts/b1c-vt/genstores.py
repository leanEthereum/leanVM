# usage: python3 -I genstores.py > ../../Guest/Functions/Tables/VerifyTablesComplete/Stores.lean
# Writes vtSL, the stores (loads into older values) of verify_tables' evaluation list, in order.
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtflat
top, flat, ctr, cend, nparams = vtflat.load()
# the checker's counter at the end past every value the body names
assert all(v < cend for _, s in flat for v in vtflat.vs(s)), cend
st = []
for (k, s), c in zip(flat, ctr):
    m = re.match(r'\.atom \(\.load \(\.n (\d+)\) \(\.n (\d+)\) (\d+)\)$', s)
    if m and int(m.group(1)) < c: st.append(m.groups())
items = ',\n'.join(f'  .load (.n {d}) (.n {p}) {o}' for d, p, o in st)
print(f'''/-
  Guest.Functions.Tables.VerifyTablesComplete.Stores

  The stores of `verify_tables`' evaluation list (generated: scripts/b1c-vt/genstores.py).
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.Flat

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

/-- The {len(st)} stores of `vtEvL`, in order. -/
def vtSL : List Atom := [
{items}]

set_option maxRecDepth 100000 in
/-- The counter `storesOf` carries stays unevaluated over long runs without loads: the kernel's
recursion goes deep (as `CoreNames`' checks). -/
theorem vt_stores : storesOf {nparams} vtEvL = vtSL := by decide +kernel

end
end LeanVM.Guest.Functions.Tables''')
