module

public import ProverAsm.Layout.X64.Build.S4Bufs
public import ProverAsm.Layout.X64.Build.S2Post

/-!
# S4's buffers linked to `build`'s model, and `g_powers`' buffer

What the segments before S4 (S1 to D3) give at S4's start `c4` besides `PD4`:

- `Link4 a M`: S4's model buffers `M` are `Columns.build`'s up to `place`: `split_stack`'s on `bufs0` (S2 and D2,
  `WinsS3`), the windows redirected to the `KECCAK` words' buffers (`virtualWindows`) and to `q_keccak`'s spare slots
  (`spareWindows`), the committed states placed (`place`, `write_committed`), the tables' columns `a.fill`;
- `GPowAt a g d`: `g_powers`' buffer (ghost 22, its length ghost 26) holds `gPowers a.run.span`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (Win committedLen splitStack virtualWindows spareWindows place gPowers)
open LeanVM.Protocol.Verifier (qkeccak qkeccakSlots)

@[expose] public section

/-- **S4's model buffers are `build`'s** up to `place`, the tables' columns `a.fill`. -/
def Link4 (a : BuildArgs) (M : Model4) : Prop :=
  M.fill = a.fill ∧ ∃ qLen b wins, committedLen a.stackLayout.mu a.stackLayout.nLanes = some qLen ∧
    splitStack (bufs0 qLen (stepsOf a)) a.stackLayout.placements = some (b, wins) ∧
    let vw := virtualWindows wins (stepsOf a)
    let qk := vw.getD qkeccak Win.empty
    qkeccakSlots * stepsOf a ≤ qk.len ∧
    M.wins = spareWindows (vw.set! qkeccak Win.empty) qk (stepsOf a) ∧
    place b ⟨qk.buf, qk.off, qkeccakSlots * stepsOf a⟩ a.run.blocks a.run.keccakRows = some M.b

/-- **`g_powers`' buffer** (ghost 22, ghost 26 its length) holds `gPowers a.run.span`. -/
def GPowAt (a : BuildArgs) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 26).toNat = a.run.span ∧ KsAt d.dmem (g 22) (gPowers a.run.span).toList

end

end ProverAsm.Layout.X64.Build
