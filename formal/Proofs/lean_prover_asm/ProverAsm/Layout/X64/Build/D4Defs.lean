module

public import ProverAsm.Layout.X64.Build.EndModel
public import ProverAsm.Layout.X64.Build.Win5

/-!
# The facts after the memory image (D4's end)

D4 ends at S5's start (`c6`) with S4's buffers holding `build`'s memory image (`memFillB`, `EndModel`) on the
buffers after the six tables' fills, for some positive chunk (`P6`): below a block of cells the small fill, else the
large one in chunks of blocks. What D4's start holds besides S4's buffers is kept: the model's links (`X4`), `TABLES`
(`TabKeep`) and the memory's four windows (`Win5`).
-/

namespace ProverAsm.Layout.X64.Build

open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout

@[expose] public section

section
variable [Host]

/-- **The facts at S5's start** (`c6`): S3's facts and S4's buffers holding the memory image for some positive chunk,
the model's links (`X4`), `TABLES` kept (`TabKeep`) and the memory's four windows (`Win5`). -/
def P6 (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64) (k : Nat)
    (tb : BitVec 64) (m0 : MachineData) (M : Model4) (a : BuildArgs) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  (∃ chunk, 0 < chunk ∧
    P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M (memFillB chunk (fillsTo M.b M.wins M.fill 6) M.wins a) g d) ∧
    X4 a M g d ∧ TabKeep m0 d ∧ Win5 a M g

end

end

end ProverAsm.Layout.X64.Build
