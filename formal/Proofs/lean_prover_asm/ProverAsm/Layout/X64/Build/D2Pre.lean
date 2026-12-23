module

public import ProverAsm.Layout.X64.Build.S2Post
public import ProverAsm.Layout.X64.Build.S2BCuts
public import ProverAsm.Layout.X64.Build.S3Step
public import ProverAsm.Layout.X64.Build.D1End

/-!
# What `split_stack` (S2) leaves at the pad tail's dispatch (D2)

At `c1038` S2 has carved `q` into the placed columns' windows (`carve` on `placedOrder`, `placed` slots taken) and
written nothing in the buffers: the memory holds `bufs0` and the windows (`S2Bufs`), `q`'s block at ghost 95 (S2's
numbering; `S2Bufs` reads it at ghost 67, S3's), `q`'s rest at ghosts 182 (its address) and 183 (its length in
words); the output and input words' `Vec` buffers and the windows are blocks handed out along the fragment
(`Blocks3`). D2 zeroes that rest, which is `splitStack`'s `zeroTail`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (Win committedLen carve placedOrder)

@[expose] public section

section
variable [Kraken.Labels]

/-- **What S2 leaves at `c1038`**: `q`'s length (ghost 94) `committed_len`, `carve`'s windows `wins` after `placed`
slots, `q`'s rest (ghosts 182, 183) its slots past `placed`, the memory `bufs0` and the windows (`S2Bufs`), `q`'s
block at ghost 95, the placements' count (ghost 41) `210`, S2's three blocks (`Blocks3`), and
`g_powers`' buffer still holding D1's words (`GBuf`). -/
def X1038 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64)
    (σ : RtState) (d : MachineData) : Prop :=
  ∃ wins placed, committedLen a.stackLayout.mu a.stackLayout.nLanes = some (g 94).toNat ∧
    carve (g 94).toNat (placedOrder a.stackLayout.placements)
      (Array.replicate a.stackLayout.placements.length Win.empty) 0 = some (wins, placed) ∧
    g 182 = g 95 + BitVec.ofNat 64 (8 * placed) ∧ (g 183).toNat = (g 94).toNat - placed ∧ g 41 = 210#64 ∧
    S2Bufs σs T sc m0 a (Function.update g 67 (g 95)) (bufs0 (g 94).toNat (stepsOf a)) wins σ d ∧
    Blocks3 σs T sc m0 g σ d ∧ GBuf g d

end

end

end ProverAsm.Layout.X64.Build
