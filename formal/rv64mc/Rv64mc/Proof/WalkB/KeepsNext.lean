/-
  Rv64mc.Proof.WalkB.KeepsNext

  The preconditions under which `walk`'s callees that neither allocate nor abort keep `NEXT` (`HoldsT.within` at
  budget `0`, the `Table` theorems `BoolB3b.*W`): `Transcript::new` (43), `Digest::halves` (56, `WalkT.hvSafe`'s
  contract), `Layout::committed` (57, `WalkT.cmSafe`'s), `grinding_bits` (50), `Transcript::finish` (67,
  `WalkT.finishSafe`'s) and the drop glues of `Vec<StackClaim>` (68), `Vec<Vec<Form>>` (69) and `Layout` (70). Each
  contract holds at every heap end and needs its precondition at `env.lowerHeap (NEXT)`: the windows of objects the
  caller owns (`Owned`: below `NEXT` or at or above its stack top) lower as they are, those of objects it does not
  own lower when `Placed` (below `NEXT` or on the stack), which the `...PreB` add.

  ## Main definitions

  * `TnPreB`, `CmPreB`, `FinPreB`

  ## Main results

  * `HoldsT.pre_mono`, `pre_facts`, `tnPreB_lower`, `hvPre_lower`, `cmPreB_lower`, `finPreB_lower`,
    `dropLayout_lower`
-/

import Rv64mc.Proof.Transcript.TranscriptNewT
import Rv64mc.Proof.WalkT.S5Halves
import Rv64mc.Proof.WalkT.S7Committed
import Rv64mc.Proof.WalkT.S10Finish
import Rv64mc.Proof.Runtime.DropLayoutT
import Rv64mc.Proof.Runtime.WinB
import Rv64mc.Core.HoldsB

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **A total contract under a stronger precondition.** -/
theorem HoldsT.pre_mono {env : Env} {p : Lprog (Op Reg) Reg} {f need : Nat}
    {Pre Pre' : (Reg → Word) → MachineState → Prop}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : HoldsT env p f need Pre Post Out Stop) (hp : ∀ regs m, Pre' regs m → Pre regs m) :
    HoldsT env p f need Pre' Post Out Stop :=
  Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, hp _ _ hP, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Runtime.WinB.InWin (lower)

variable {env : Env} {need : Nat} {ret top hE : Word} {regs : Reg → Word} {m : MachineState}

/-- What every `HoldsT` precondition gives a lowering: the stack pointer at least the stack's limit, `NEXT` within
    the heap, the precondition. -/
theorem pre_facts {P : (Reg → Word) → MachineState → Prop} (h : HoldsT.pre env need P ret top regs m) :
    env.stackLimit.toNat ≤ (regs .x2).toNat ∧ (env.next m).toNat ≤ env.heapEnd.toNat ∧ P regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, hP, -⟩, -⟩ := h
  exact ⟨by rw [ht]; omega, hn, hP⟩

/-- An object a caller owns is `Placed`. -/
theorem placed_of_owned {a : Word} {n : Nat} (h : env.Owned m (regs .x2) a n)
    (hlim : env.stackLimit.toNat ≤ (regs .x2).toNat) : Placed env m a n := by
  rcases h.1 with h | h
  · exact .inl h
  · exact .inr (by omega)

/-! ### `Transcript::new` (43) -/

/-- `Transcript::new`'s precondition with the proof's stream `Placed` (decoded by `main` before `walk`). -/
def TnPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Transcript.TranscriptNewT.PreT env regs m ∧
    ((m.getMem (regs .x11 + 0x10#64)).toNat = 0 ∨
      Placed env m (m.getMem (regs .x11 + 8#64)) (16 * (m.getMem (regs .x11 + 0x10#64)).toNat))

theorem tnPreB_lower (h : HoldsT.pre env need (TnPreB env) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    TnPreB (env.lowerHeap hE) regs m := by
  obtain ⟨hlim, hn, ⟨a8, w10, o10, ⟨q8, qw, qs⟩, o11, ap, i12, s12, i13, s13⟩, hsp⟩ := pre_facts h
  refine ⟨⟨a8, lower w10 (placed_of_owned o10 hlim) hn hle, o10,
    ⟨q8, lower qw (placed_of_owned o11 hlim) hn hle, ?_⟩, o11, ap, i12, s12, i13, s13⟩, hsp⟩
  rcases qs with h0 | ⟨hw, ha⟩
  · exact .inl h0
  · rcases hsp with h0 | hp
    · exact .inl h0
    · exact .inr ⟨lower hw hp hn hle, ha⟩

/-! ### `Digest::halves` (56) -/

theorem hvPre_lower (h : HoldsT.pre env need (WalkT.HvSafePre env) ret top regs m)
    (hle : (env.next m).toNat ≤ hE.toNat) : WalkT.HvSafePre (env.lowerHeap hE) regs m := by
  obtain ⟨hlim, hn, o10, w10, a10, i11, s11⟩ := pre_facts h
  exact ⟨o10, lower w10 (placed_of_owned o10 hlim) hn hle, a10, i11, s11⟩

/-! ### `Layout::committed` (57) -/

/-- `WalkT.CmPre` with the placements (`a1`, `a2` of them) and the slot (`a0`) `Placed`. -/
def CmPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  WalkT.CmPre env regs m ∧ ((regs .x12).toNat = 0 ∨ Placed env m (regs .x11) (24 * (regs .x12).toNat)) ∧
    Placed env m (regs .x10) 24

theorem cmPreB_lower (h : HoldsT.pre env need (CmPreB env) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    CmPreB (env.lowerHeap hE) regs m := by
  obtain ⟨-, hn, ⟨hs, w10, a10⟩, hp, p10⟩ := pre_facts h
  refine ⟨⟨?_, lower w10 p10 hn hle, a10⟩, hp, p10⟩
  rcases hs with h0 | ⟨hw, ha⟩
  · exact .inl h0
  · rcases hp with h0 | hq
    · exact .inl h0
    · exact .inr ⟨lower hw hq hn hle, ha⟩

/-! ### `Transcript::finish` (67) -/

/-- `WalkT.FinPre` with the transcript (`a0`) and its proof `Placed`. -/
def FinPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  WalkT.FinPre env regs m ∧ Placed env m (regs .x10) Layouts.Transcript.byteSize ∧
    Placed env m (m.getMem (regs .x10 + 0x148#64)) Layouts.Proof.byteSize

theorem finPreB_lower (h : HoldsT.pre env need (FinPreB env) ret top regs m)
    (hle : (env.next m).toNat ≤ hE.toNat) : FinPreB (env.lowerHeap hE) regs m := by
  obtain ⟨-, hn, ⟨w10, a10, wq, aq⟩, p10, pq⟩ := pre_facts h
  exact ⟨⟨lower w10 p10 hn hle, a10, lower wq pq hn hle, aq⟩, p10, pq⟩

/-! ### The drop glue of `Layout` (70) -/

theorem dropLayout_lower (h : HoldsT.pre env need (Runtime.DropLayoutT.PreT env) ret top regs m)
    (hle : (env.next m).toNat ≤ hE.toNat) : Runtime.DropLayoutT.PreT (env.lowerHeap hE) regs m := by
  obtain ⟨hlim, hn, o10, w10, rest⟩ := pre_facts h
  exact ⟨o10, lower w10 (placed_of_owned o10 hlim) hn hle, rest⟩

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.tnPreB_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.tnPreB_lower
