/-
  Rv64mc.Proof.Runtime.MemcmpB

  `memcmp` never aborts (`MemcmpT.MemcmpSpecT` has no stopping set) nor allocates; what a caller's heap accounting
  needs is its `within` corollary, `NEXT` kept, which `HoldsT.within` gives from a precondition it can lower: `PreBP`,
  `MemcmpT.CmpPreT` with both buffers `Placed` (below `NEXT` or on the stack). `totalP`, `preBP_lower`.

  ## Main definitions

  * `PreBP`

  ## Main results

  * `totalP`, `preBP_lower`
-/

import Rv64mc.Proof.Runtime.MemcmpT
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Runtime.MemcmpB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemcmpT (CmpPreT MemcmpSpecT)
open Rv64mc.Proof.Runtime.WinB (Placed)

variable {env : Env}

/-- `CmpPreT` with both buffers `Placed`. -/
def PreBP (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  CmpPreT env regs m ∧ ((regs .x12).toNat = 0 ∨
    (Placed env m (regs .x10) (regs .x12).toNat ∧ Placed env m (regs .x11) (regs .x12).toNat))

/-- **`memcmp` from `PreBP`**: `MemcmpSpecT`, its precondition strengthened. -/
theorem totalP {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MemcmpSpecT env p i need) :
    HoldsT env p i need (PreBP env) CmpPost :=
  Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, _⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- `PreBP` at a heap end no lower than `NEXT`. -/
theorem preBP_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreBP env) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    PreBP (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, -, -, hn, ⟨hc, hpl⟩, -⟩, -⟩ := h
  refine ⟨?_, hpl⟩
  rcases hc with h0 | ⟨h1, h2⟩
  · exact .inl h0
  · rcases hpl with h0 | ⟨p1, p2⟩
    · exact .inl h0
    · exact .inr ⟨WinB.InWin.lower h1 p1 hn hle, WinB.InWin.lower h2 p2 hn hle⟩

end Rv64mc.Proof.Runtime.MemcmpB
