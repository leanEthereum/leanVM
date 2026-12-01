/-
  Rv64mc.Proof.Layout.KeccakCellLanesB

  `keccak_cell_lanes` (208) never aborts nor allocates: its functional total contract
  (`KeccakCellLanesW.CellLanesF`) has no stopping set. What a caller's heap accounting needs is its `within`
  corollary, `NEXT` kept, which `HoldsT.within` gives from a precondition it can lower: `PreBP`, `PreF` with the
  returned array `Placed` (below `NEXT` or on the stack). `totalP`, `preBP_lower`.

  ## Main definitions

  * `PreBP`

  ## Main results

  * `totalP`, `preBP_lower`
-/

import Rv64mc.Proof.Layout.KeccakCellLanesW
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Layout.KeccakCellLanesB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Layout.KeccakCellLanesT (cellBytes CellOut)
open Rv64mc.Proof.Layout.KeccakCellLanesW (PreF PostF CellLanesF)

variable {env : Env}

/-- `PreF` with the returned array `Placed`. -/
def PreBP (env : Env) (odd : Bool) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env odd regs m ∧ Placed env m (regs .x10) cellBytes

/-- **`keccak_cell_lanes` from `PreBP`**: `CellLanesF`, its precondition strengthened. -/
theorem totalP {p : Lprog (Op Reg) Reg} {i need : Nat} (h : CellLanesF env p i need) (odd : Bool) :
    HoldsT env p i need (PreBP env odd) (PostF odd) CellOut :=
  Isa.TContract.mono (h odd) (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, _⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- `PreBP` at a heap end no lower than `NEXT`. -/
theorem preBP_lower {odd : Bool} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreBP env odd) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    PreBP (env.lowerHeap hE) odd regs m := by
  obtain ⟨⟨-, -, -, hn, ⟨⟨⟨hal, hw⟩, hodd⟩, hpl⟩, -⟩, -⟩ := h
  have hw' : InWin env (regs .x10) cellBytes := hw
  exact ⟨⟨⟨hal, Runtime.WinB.InWin.lower hw' hpl hn hle⟩, hodd⟩, hpl⟩

end Rv64mc.Proof.Layout.KeccakCellLanesB
