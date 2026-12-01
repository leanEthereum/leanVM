/-
  Rv64mc.Proof.Runtime.MemsetKeccakB

  `memset` and `keccak_f` never abort (`MemsetT.MemsetSafeT` and `KeccakFT.KeccakFSafeT` have no stopping set) nor
  allocate; what a caller's heap accounting needs is their `within` corollary, `NEXT` kept, which `HoldsT.within` gives
  from a precondition it can lower: the destination (the state) `Placed`, below `NEXT` or on the stack.

  ## Main definitions

  * `MemsetPreBP`, `KeccakPreBP`

  ## Main results

  * `memsetP`, `memsetP_lower`, `keccakP`, `keccakP_lower`
-/

import Rv64mc.Proof.Hash.KeccakFT
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Runtime.MemsetKeccakB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin MemsetPreT MemsetPostT MemsetSafeT)
open Rv64mc.Proof.Hash.KeccakFT (KeccakPreT KeccakFSafeT)
open Rv64mc.Proof.Runtime.WinB (Placed)

variable {env : Env}

/-- `MemsetPreT` with the destination `Placed`, unless there are no bytes. -/
def MemsetPreBP (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  MemsetPreT env regs m ∧ ((regs .x12).toNat = 0 ∨ Placed env m (regs .x10) (regs .x12).toNat)

/-- **`memset` from `MemsetPreBP`**: `MemsetSafeT`, its precondition strengthened. -/
theorem memsetP {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MemsetSafeT env p i need) :
    HoldsT env p i need (MemsetPreBP env) MemsetPostT CopyOut :=
  Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, _⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- `MemsetPreBP` at a heap end no lower than `NEXT`. -/
theorem memsetP_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (MemsetPreBP env) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    MemsetPreBP (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, -, -, hn, ⟨⟨hs, hw⟩, hpl⟩, -⟩, -⟩ := h
  refine ⟨⟨hs, ?_⟩, hpl⟩
  rcases hw with h0 | hw
  · exact .inl h0
  · rcases hpl with h0 | hp
    · exact .inl h0
    · exact .inr (WinB.InWin.lower hw hp hn hle)

/-- `KeccakPreT` with the state `Placed`. -/
def KeccakPreBP (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  KeccakPreT env regs m ∧ Placed env m (regs .x10) Spec.Hash.KeccakF.stateBytes

/-- **`keccak_f` from `KeccakPreBP`**: `KeccakFSafeT`, its precondition strengthened. -/
theorem keccakP {p : Lprog (Op Reg) Reg} {i need : Nat} (h : KeccakFSafeT env p i need) :
    HoldsT env p i need (KeccakPreBP env) (fun _ _ _ _ => True) Spec.Hash.KeccakF.Out :=
  Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, _⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- `KeccakPreBP` at a heap end no lower than `NEXT`. -/
theorem keccakP_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (KeccakPreBP env) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    KeccakPreBP (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, -, -, hn, ⟨⟨hal, hw, ho⟩, hpl⟩, -⟩, -⟩ := h
  have hw' : InWin env (regs .x10) Spec.Hash.KeccakF.stateBytes := hw
  exact ⟨⟨hal, WinB.InWin.lower hw' hpl hn hle, ho⟩, hpl⟩

end Rv64mc.Proof.Runtime.MemsetKeccakB
