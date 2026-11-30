module

public import LeanVM.Cost.Bounds.Decoder.PreTestDefs
public import LeanVM.Guest.Fast.PreTable

/-!
# The preconditions' table, the shape the decoder's prices use, by evaluation

A module of its own, importing the table (`Guest.Fast.preTable`) and the shape alone, as
`Cost/Bounds/Decoder/PreTableShape.lean` does: **`preTable_shape8`**, every entry has at most one
entry check and at most `8` bounds and memory cells (`preTable_shape` proves `99`), its offsets
and exponents below `2^7`, its logarithms' bounds at most `34`.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Guest.Fast LeanVM.Cost.Bounds

@[expose] public section

/-- The shape the precondition's prices hold at: at most one entry check, at most `8` bounds and
memory cells, the offsets and exponents below `2^7`, the logarithms' bounds at most `34`. -/
def preShape8 (t : FnPre) : Bool :=
  decide (t.env.length ≤ 1) && decide (t.pre.length + t.mem.length ≤ 8) &&
    t.env.all (fun p ↦ decide (p.1 < 128) && decide (symExp p.2 < 128)) &&
    t.pre.all (fun p ↦ decide (p.1 < 128) && decide (p.2 ≤ 34)) &&
    t.mem.all (fun m ↦ decide (m.1 < 128) && decide (m.2.1 < 128) && decide (m.2.2 ≤ 34))

/-- **Every entry of the deployed table has that shape**, evaluated by the kernel. -/
theorem preTable_shape8 : preTable.toList.all (fun o ↦ o.all preShape8) = true := by
  decide +kernel

end

end LeanVM.Guest.DecodeR
