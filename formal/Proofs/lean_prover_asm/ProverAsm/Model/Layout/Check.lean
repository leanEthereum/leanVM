import ProverAsm.Model.Layout.LayoutOf
import ProverAsm.Fast
-- The verifier models' copies, which this module's copy keeps.
import ProverAsm.Model.Layout.Verifier.Check

/-!
# `layout_of` on concrete sizes

The layout of a few announced sizes against `buildLayout`'s: the heights, the bus blocks (the
framework's, then `buildLayout`'s made the prover's), the placements and the stack's shape; and every
table block's coordinates, at a row of `K` words, against its forms. Each runs on the copies of
`buildLayout` and of the model compiled with the fields' fast forms.
-/

fast_copy_modules_complete ProverAsm.Model.Layout

namespace ProverAsm.Model.Layout.Check

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- The global column `i` of a test row. -/
def row (i : Nat) : K := K.ofBits (i * 0x9e3779b97f4a7c15 + 7)

/-- `layoutOf` against `buildLayout` on a bytecode of `2^logBc` instructions, `2^logMem` cells and
the row counts `rows`. -/
def check (logBc logMem : Nat) (rows : Vector Nat 6) : Bool :=
  match buildLayout (List.replicate (2 ^ (logBc + busBits)) 0) logMem rows.toList with
  | none => false
  | some L =>
    let R := layoutOf L.logBytecode logMem rows
    let base := fun (b : BusBlock) ↦ globalColumnBases.getD b.owner 0
    L.logBytecode == logBc &&
    R.taus.toList == L.tableLogHeights &&
    R.push == frameworkPush logBc logMem ++ L.push.map blockOf &&
    R.pull == frameworkPull logBc logMem ++ L.pull.map blockOf &&
    R.count == L.count.map blockOf &&
    R.placements ==
      L.placements.zipIdx.map (fun (p, c) ↦ if (keccakSlot c).isSome then none else p) &&
    R.shape == ⟨L.stackLog, L.stackLanes⟩ &&
    (L.push ++ L.pull ++ L.count).all fun b ↦
      (blockOf b).coords.map (fun c ↦ ofK (c.value row)) ==
        b.coordinates.map fun f ↦ f.evaluate fun i ↦ ofK (row (base b + i))

#guard check 5 20 #v[3, 0, 17, 1000, 5, 600]
#guard check 0 1 #v[0, 0, 0, 0, 0, 0]
#guard check 12 24 #v[1, 2, 4, 4097, 65536, 1025]

end ProverAsm.Model.Layout.Check
