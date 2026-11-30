/-
  Rv64mc.Proof.Layout.TablesBudB

  The budget of `tables` (175) with no abort, and its callees' no-abort contracts restated for its executor runs.

  `tBud XK X0 X1 XS XD XJ` is the sum of its callees' budgets in call order: `flushes_keccak`'s `XK`, `from_elem`'s
  at `92` (`64 * 92 + 160`), `alloc(480)`'s `487`, `flushes_arith`'s `X0` (opcode `0`), `from_elem`'s at `13`,
  `flushes_arith`'s `X1` (opcode `1`), `from_elem`'s at `13`, `flushes_set`'s `XS`, `from_elem`'s at `7`,
  `flushes_deref`'s `XD`, `from_elem`'s at `14`, `flushes_jump`'s `XJ` and `from_elem`'s at `14`; `memset`,
  `keccak_f` and `memcpy` keep `NEXT`. Each builder makes its own `Flushes`, so no `pair` term enters. The parts take
  the atoms as variables; `tB` closes them at the builders' budgets.

  Each callee's contract is restated with its `Fits` sealed (`FitsK` of a variable budget, `FitsA` with
  `flushes_arith`'s opcode, `BytecodeB.FitsS` of a register-dependent one) and its heap bound sealed beside the post
  the T proof reads (`KPostK`, `EPostB`, `BPostK`), so that the executor leaves each as one goal or hypothesis.

  ## Main definitions

  * `tBud`, `tB`, `FitsK`, `FitsA`, `KPostK`, `EPostB`, `BPostK`

  ## Main results

  * `kC`, `feB`, `arB`, `bldB`, `ePostB_next`, `kPostK`, `bPostK`, `fitsK_of`, `fitsA_of`, `fe_fits`
-/

import Rv64mc.Proof.Layout.TablesT.Mid
import Rv64mc.Proof.Layout.FlushesKeccakC
import Rv64mc.Proof.Layout.FlushesArithB
import Rv64mc.Proof.Layout.FlushesSetB
import Rv64mc.Proof.Layout.FlushesDerefB
import Rv64mc.Proof.Layout.FlushesJumpB
import Rv64mc.Proof.Runtime.FromElemB
import Rv64mc.Proof.Runtime.MemcpyNextB

namespace Rv64mc.Proof.Layout.TablesBudB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.TablesT (KPost EPost BPost)

variable {env : Env}

/-- **The budget of `tables`**, over its builders' budgets. -/
def tBud (XK X0 X1 XS XD XJ : Nat) : Nat :=
  XK + 6048 + (487 + X0 + 992) + (X1 + 992) + (XS + 608) + (XD + 1056) + (XJ + 1056)

/-- **The closed budget of `tables`**: `tBud` at the builders' budgets. -/
def tB : Nat :=
  tBud (FlushesKeccakBudC.kTC FlushesKeccakBudB.bcK) (FlushesArithB.arT (FlushesArithB.bcA 0#64))
    (FlushesArithB.arT (FlushesArithB.bcA 1#64)) (FlushesSetB.setB FlushesSetB.bcR FlushesSetB.mcR)
    (FlushesDerefTailB.DT (FlushesDerefB.dJ FlushesDerefB.cD FlushesDerefB.sD))
    (FlushesJumpTailB.JT (FlushesJumpB.jJ FlushesJumpB.aN1 FlushesJumpB.aN2 FlushesJumpB.aF1 FlushesJumpB.aF2))

/-- The heap holds `X` bytes, sealed. -/
@[irreducible] def FitsK (env : Env) (X : Nat) (_regs : Reg → Word) (m : MachineState) : Prop :=
  (env.next m).toNat + X ≤ env.heapEnd.toNat

theorem fitsK_of {X : Nat} {R : Reg → Word} {M : MachineState} (h : (env.next M).toNat + X ≤ env.heapEnd.toNat) :
    FitsK env X R M := by unfold FitsK; exact h

/-- `flushes_arith`'s opcode `w` and the heap holding `X` bytes, sealed. -/
@[irreducible] def FitsA (env : Env) (w : Word) (X : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  regs .x11 = w ∧ (env.next m).toNat + X ≤ env.heapEnd.toNat

theorem fitsA_of {w : Word} {X : Nat} {R : Reg → Word} {M : MachineState} (hw : R .x11 = w)
    (h : (env.next M).toNat + X ≤ env.heapEnd.toNat) : FitsA env w X R M := by unfold FitsA; exact ⟨hw, h⟩

/-- `flushes_keccak`'s postcondition and heap use, sealed. -/
@[irreducible] def KPostK (env : Env) (X : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  KPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + X

theorem kPostK {X : Nat} {R R' : Reg → Word} {M M' : MachineState} (h : KPostK env X R M R' M') :
    KPost env R M R' M' ∧ (env.next M').toNat ≤ (env.next M).toNat + X := by unfold KPostK at h; exact h

/-- `from_elem`'s postcondition and heap use, sealed. -/
@[irreducible] def EPostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  EPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromElemB.feBudget regs m

theorem ePostB_next {R R' : Reg → Word} {M M' : MachineState} {n : Nat} (h : EPostB env R M R' M')
    (hn : R .x12 = BitVec.ofNat 64 n) (hn' : n < 2 ^ 64) :
    EPost env R M R' M' ∧ (env.next M').toNat ≤ (env.next M).toNat + (64 * n + 160) := by
  unfold EPostB Runtime.FromElemB.feBudget at h
  rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn'] at h
  exact h

/-- A builder's postcondition and heap use, sealed. -/
@[irreducible] def BPostK (env : Env) (X : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  BPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + X

theorem bPostK {X : Nat} {R R' : Reg → Word} {M M' : MachineState} (h : BPostK env X R M R' M') :
    BPost env R M R' M' ∧ (env.next M').toNat ≤ (env.next M).toNat + X := by unfold BPostK at h; exact h

/-- `from_elem`'s `Fits` at `n` elements. -/
theorem fe_fits {R : Reg → Word} {M : MachineState} {n : Nat} (hn : R .x12 = BitVec.ofNat 64 n) (hn' : n < 2 ^ 64)
    (h : (env.next M).toNat + (64 * n + 160) ≤ env.heapEnd.toNat) :
    BytecodeB.FitsS env Runtime.FromElemB.feBudget R M := by
  rw [BytecodeB.fitsS_eq]; unfold Fits Runtime.FromElemB.feBudget
  rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn']; exact h

/-- **`flushes_keccak` restated**: its `Fits` and heap bound sealed. -/
theorem kC {p : Lprog (Op Reg) Reg} {i need : Nat} {X : Nat}
    (h : HoldsT env p i need (FlushesKeccakC.PreC env)
      (fun regs m r' m' => FlushesKeccakF.PostF env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + X)
      FlushesSetT.OutT) (hX : X = FlushesKeccakBudC.kTC FlushesKeccakBudB.bcK) :
    HoldsT env p i need (fun regs m => FlushesSetT.PreT env regs m ∧ FitsK env X regs m) (KPostK env X)
      FlushesSetT.OutT := by
  refine Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hF⟩, hal⟩, hW⟩ =>
    ⟨⟨he, hs, hst, hn, ⟨hP, by unfold FitsK at hF; unfold Fits; rw [← hX]; exact hF⟩, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, ?_⟩, hc⟩) fun _ _ _ _ _ _ _ h => h
  unfold KPostK KPost; exact ⟨hq.1.1, hq.2⟩

/-- **`from_elem` restated**: its `Fits` and heap bound sealed. -/
theorem feB {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : HoldsT env p i need (Runtime.FromElemB.FromElemPreB env)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromElemB.feBudget regs m) SretVecOut) :
    HoldsT env p i need (fun regs m => Runtime.FromElemT.FromElemPreT env regs m ∧
      BytecodeB.FitsS env Runtime.FromElemB.feBudget regs m) (EPostB env) SretVecOut := by
  refine Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hF⟩, hal⟩, hW⟩ =>
    ⟨⟨he, hs, hst, hn, ⟨hP, by rw [BytecodeB.fitsS_eq] at hF; exact hF⟩, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, ?_⟩, hc⟩) fun _ _ _ _ _ _ _ h => h
  unfold EPostB EPost; exact hq

/-- **`flushes_arith` restated at opcode `w`**: its `Fits` and heap bound sealed. -/
theorem arB {p : Lprog (Op Reg) Reg} {i need : Nat} {w : Word} {X : Nat}
    (h : HoldsT env p i need (FlushesArithB.PreB env)
      (fun regs m r' m' => FlushesArithF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FlushesArithB.arT (FlushesArithB.bcA (regs .x11)))
      FlushesArithPartsT.OutT) (hX : X = FlushesArithB.arT (FlushesArithB.bcA w)) :
    HoldsT env p i need (fun regs m => FlushesArithPartsT.PreT env regs m ∧ FitsA env w X regs m) (BPostK env X)
      FlushesArithPartsT.OutT := by
  have h1 : HoldsT env p i need (fun regs m => FlushesArithPartsT.PreT env regs m ∧ FitsA env w X regs m)
      (fun regs m r' m' => FlushesArithF.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + FlushesArithB.arT (FlushesArithB.bcA (regs .x11)))
      FlushesArithPartsT.OutT :=
    Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hF⟩, hal⟩, hW⟩ =>
      ⟨⟨he, hs, hst, hn, ⟨hP, by
        unfold FitsA at hF; obtain ⟨hw, hF⟩ := hF; unfold Fits; simp only [hw]; rw [← hX]; exact hF⟩, hal⟩, hW⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
  refine Isa.TContract.mono h1.with_pre (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨⟨_, _, ⟨⟨_, _, _, _, ⟨_, hF⟩, _⟩, _⟩⟩, hq⟩⟩, hc⟩ => ⟨⟨ha, hf, hs, ?_⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h
  unfold BPostK BPost
  unfold FitsA at hF
  rw [hF.1, ← hX] at hq
  exact ⟨hq.1.1, hq.2⟩

/-- **A builder restated** (`flushes_set`, `flushes_deref`, `flushes_jump`): its `Fits` of the constant `X` and its
    heap bound sealed. -/
theorem bldB {p : Lprog (Op Reg) Reg} {i need : Nat} {X : Nat} {PreT : Env → (Reg → Word) → MachineState → Prop}
    {PostF : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    (h : HoldsT env p i need (fun regs m => PreT env regs m ∧ Fits env (fun _ _ => X) regs m)
      (fun regs m r' m' => PostF regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + X) Out)
    (hP : ∀ regs m r' m', PostF regs m r' m' → FlushesSetT.PostT env regs m r' m') :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ FitsK env X regs m) (BPostK env X) Out := by
  refine Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hF⟩, hal⟩, hW⟩ =>
    ⟨⟨he, hs, hst, hn, ⟨hP, by unfold FitsK at hF; exact hF⟩, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, ?_⟩, hc⟩) fun _ _ _ _ _ _ _ h => h
  unfold BPostK BPost; exact ⟨hP _ _ _ _ hq.1, hq.2⟩

end Rv64mc.Proof.Layout.TablesBudB
