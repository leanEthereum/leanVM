module

public import ProverAsm.Layout.X64.Build.Link4

/-!
# The memory's four windows at D4's start

S4's last table ends (`cRf 5` or `cFl 5`, to D4's start `c5`) by checking that the first four windows (the memory's
columns: the cells' three limbs and their `g_powers` entry) each have the memory's length (`jne .LBB325_1073`, a
stop otherwise) and storing their addresses at `960(%rsp)` to `984(%rsp)`, ghosts 227 to 230 at `c5`. `Win5` states
both of the model: window `c < 4`'s length is the memory's, and ghost `227 + c` its address.
-/

namespace ProverAsm.Layout.X64.Build

open ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (Win)

@[expose] public section

/-- **The memory's four windows at `c5`**: window `c < 4` of the model has the memory's length, its address at ghost
`227 + c`. -/
def Win5 (a : BuildArgs) (M : Model4) (g : Nat → BitVec 64) : Prop :=
  ∀ c < 4, (M.wins.getD c Win.empty).len = a.run.mem.len ∧
    g (227 + c) = M.ba.at (M.wins.getD c Win.empty).buf + BitVec.ofNat 64 (8 * (M.wins.getD c Win.empty).off)

end

end ProverAsm.Layout.X64.Build
