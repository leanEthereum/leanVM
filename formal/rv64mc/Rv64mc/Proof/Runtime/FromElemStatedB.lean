/-
  Rv64mc.Proof.Runtime.FromElemStatedB

  `from_elem::<E>`'s (58) second contract, **stated, not proved here**: track B1a owes it (with the other
  `from_elem`s, over `alloc` under `Fits` and `ReserveB.ReserveSpecB`). Track B1b's `Scaled::new` and `eq_kernel`
  take it as a hypothesis, as B0's `NovelBasisB` takes `ReserveSpecB`. It is `FromElemT.FromElemSpecT` with no
  abort, where the heap holds the buffer of `n` elements and `reserve`'s budget for `n` more (`fromElemBudget`, loose:
  `16 n + 7` for the block, `(3 n + 8) 16 + 7` for `ReserveB.reserveBudget` at capacity `n`, length `0`). `Fits`
  bounds `16 n` far below `2^63`, so the capacity-overflow `handle_error` is refuted.

  ## Main definitions

  * `fromElemBudget`, `FromElemPreB`, `FromElemSpecB`, `FromElemSpecBW`

  ## Main results

  * `preB_lower`
-/

import Rv64mc.Proof.Runtime.FromElemT
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Runtime.FromElemStatedB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.FromElemT (FromElemPreT)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)

/-- `n` elements of `E` and `reserve`'s budget for them, with room. -/
def fromElemBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  64 * (regs .x12).toNat + 160

/-- `from_elem::<E>`'s precondition with no abort: `FromElemPreT` and `Fits`. -/
def FromElemPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  FromElemPreT env regs m ∧ Fits env fromElemBudget regs m

/-- **`from_elem::<E>` with no abort**, stated. -/
def FromElemSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (FromElemPreB env) (ClonePostT env 16) SretVecOut

/-- `FromElemSpecB` with its heap use (`HoldsT.within`'s postcondition), as a caller that allocates afterwards
    takes it. -/
def FromElemSpecBW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (FromElemPreB env)
    (fun regs m r' m' => ClonePostT env 16 regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + fromElemBudget regs m) SretVecOut

/-- `FromElemPreB` at the heap end `NEXT + fromElemBudget`: the slot is the caller's (`SretPre`), so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (FromElemPreB env) ret top regs m)
    (hE' : (env.next m).toNat + fromElemBudget regs m = hE.toNat) : FromElemPreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨ho, hw, ha⟩, hf⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  have hpl : WinB.Placed env m (regs .x10) Layouts.Vec.byteSize := by
    rcases ho.1 with h | h
    · exact .inl h
    · exact .inr (by omega)
  unfold Fits at hf
  refine ⟨⟨ho, WinB.InWin.lower hw hpl hn (by omega), ha⟩, ?_⟩
  show (env.next m).toNat + _ ≤ _
  rw [Env.lowerHeap_heapEnd (by omega)]
  omega

end Rv64mc.Proof.Runtime.FromElemStatedB
