/-
  Rv64mc.Proof.Multilinear.ScalerMulB

  `Scaler::mul` never aborts on a scaler `Scaler::new` left (`safeB`): `ScalerMulSafeT.safeT` with no stopping set,
  under `SafePreB`, `SafePre` and the scaler's slot allocated before the entry or on the stack (`Placed`, for
  `HoldsT.within`). A `Plain` scaler multiplies by `E::mul`; a table scaler's table has `1408` entries (`ScalerOk`),
  where `Scaled::mul` never aborts (`ScaledMulB.mulSpecB`). The proof is `ScalerMulT`'s, one case of the scaler at a
  time (`total_plain`, `total_table`, under `MulPreB`: `MulPreT` and a table of `1408` entries), then
  `ScalerMulSafeT.safe`'s step from `SafePre` to some scaler. It does not allocate.

  ## Main definitions

  * `TabLen`, `MulPreB`, `mulSpecB`, `SafePreB`, `safeB`

  ## Main results

  * `total_plain`, `total_table`, `total`, `safePreB_lower`, `safe`
-/

import Rv64mc.Proof.Multilinear.ScalerMulSafeT
import Rv64mc.Proof.Field.ScaledMulB

namespace Rv64mc.Proof.Multilinear.ScalerMulB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.Scaler
open Rv64mc.Proof.Multilinear.ScalerMul
open Rv64mc.Proof.Multilinear.ScalerMulT (MulPreT)
open Rv64mc.Proof.Multilinear.ScalerMulSafeT (ScalerOk SafePre)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Multilinear.ReadSliceT (rdList length_rdList)
open Rv64mc.Gen.Verifier.Multilinear.Scaler.Mul (Link tmpl)

/-- A table scaler's table has `1408` entries. -/
def TabLen : Model.Scaler → Prop
  | .plain _ => True
  | .table tabs => tabs.length = 1408

/-- The first contract's precondition with no abort: `MulPreT` and `TabLen`. -/
def MulPreB (env : Env) (s : Model.Scaler) (v : E) (regs : Reg → Word) (m : MachineState) : Prop :=
  MulPreT env s v regs m ∧ TabLen s

/-- **`Scaler::mul` with no abort**, for every scaler with `TabLen`. -/
def mulSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ s v, HoldsT env p i need (MulPreB env s v) (MulPost s v)

/-- The safety precondition with no abort: `SafePre` and the scaler's slot `Placed`. -/
def SafePreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  SafePre env regs m ∧ Placed env m (regs .x10) 24

/-- **`Scaler::mul`'s safety contract with no abort**: from `SafePreB` it returns. -/
def safeB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SafePreB env) (fun _ _ _ _ => True)

section
variable (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
  {need needS needM : Nat} (hnS : needS ≤ need) (hnM : needM ≤ need)
  (hsm : Field.ScaledMulB.mulSpecB env p L.scaled_Mul.idx needS)
  (hmul : Field.EMulT.specT env p L.asMul_Mul.idx needM)
include hp hL hnS hnM hsm hmul

omit hnS hsm in
theorem total_plain (r v : E) : HoldsT env p i need (MulPreB env (.plain r) v) (MulPost (.plain r) v) := by
  rv_autoT hp with [hL] using [hmul]
  · omega
  · rw [hpre_6.2.1, hpre_6.2.2, Model.eMul_eq]; rfl
  · rw [hpre_6.2.1, hpre_6.2.2, Model.eMul_eq]; rfl
  · exact absurd hpre_6.1 hc

omit hnM hmul in
theorem total_table (tabs : List Model.Limbs) (v : E) :
    HoldsT env p i need (MulPreB env (.table tabs) v) (MulPost (.table tabs) v) := by
  rv_autoT hp with [hL] using [hsm tabs]
  all_goals obtain ⟨ptr, cap, hv, hl⟩ := hpre_6
  all_goals have hp8 : m.getMem (regs .x10 + 8#64) = ptr := hv.ptr_eq
  · have hc0 := hv.cap_eq
    simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero] at hc0
    rw [hc0, ← BitVec.toNat_inj] at hc
    have := hv.cap_lt
    simp at hc; omega
  · omega
  · exact hv.len_eq
  · rw [hp8]; exact hv.elems
  · rw [hp8]; exact hl
  · show _ = (Model.limbs (Model.scaledMulE tabs v)).1; rw [Model.scaledMulE, limbs_ofLimbsW]
  · show _ = (Model.limbs (Model.scaledMulE tabs v)).2; rw [Model.scaledMulE, limbs_ofLimbsW]

/-- **`Scaler::mul` never aborts on a scaler with `TabLen`.** -/
theorem total : mulSpecB env p i need := by
  intro s v
  cases s with
  | plain r => exact total_plain env p i L hp hL hnM hmul r v
  | table tabs => exact total_table env p i L hp hL hnS hsm tabs v

end

variable {env : Env}

/-- `SafePreB` at a heap end no lower than `NEXT`: the slot `Placed`, the table live. -/
theorem safePreB_lower {regs : Reg → Word} {m : MachineState} {hE : Word} (h : SafePreB env regs m)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    SafePreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨hw, hal, hok⟩, hpl⟩ := h
  refine ⟨⟨Runtime.WinB.InWin.lower hw hpl hn hle, hal, ?_⟩, hpl⟩
  rcases hok with h | ⟨hv, hl⟩
  · exact .inl h
  · exact .inr ⟨Runtime.WinB.VecT.lower hv hpl hn hle, hl⟩

/-- `SafePre` gives the first contract's precondition with `TabLen` at some scaler (`mulPreT_of_safePre`'s, the
    table's length the vector's `1408`). -/
theorem mulPreB_of_safePre {regs : Reg → Word} {m : MachineState} (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (h : SafePre env regs m) : ∃ s, MulPreB env s (Model.ofLimbsW (regs .x11, regs .x12)) regs m := by
  obtain ⟨hw, hal, hok⟩ := h
  have hv := limbs_ofLimbsW (regs .x11, regs .x12)
  rcases hok with hp | ⟨hvec, hlen⟩
  · refine ⟨.plain (Model.ofLimbsW (m.getMem (regs .x10 + 8#64), m.getMem (regs .x10 + 16#64))),
      ⟨⟨⟨hp, ?_, ?_⟩, by rw [hv], by rw [hv]⟩, hw, hal, trivial⟩, trivial⟩ <;> rw [limbs_ofLimbsW]
  · obtain ⟨hbuf, hle, hcap⟩ := Layout.FormReprT.vecT_buf hvec
    rcases hbuf with h0 | ⟨hge, hlive, hal8⟩
    · omega
    have := env.layout
    have := env.stackLimit.isLt
    unfold Env.Live at hlive
    have hb : (vecPtr m (regs .x10)).toNat + 16 * (vecLen m (regs .x10)).toNat < 2 ^ 64 := by omega
    have hsa := ReadSliceT.sliceArgs_rdList (m := m) hb
    have hl : ((rdList m (vecPtr m (regs .x10)) (vecLen m (regs .x10)).toNat).map Model.limbs).length =
        (vecLen m (regs .x10)).toNat := by simp [length_rdList]
    refine ⟨.table ((rdList m (vecPtr m (regs .x10)) (vecLen m (regs .x10)).toNat).map Model.limbs),
      ⟨⟨⟨vecPtr m (regs .x10), (vecCap m (regs .x10)).toNat, ⟨rfl, by simp, hsa.1, by rw [hl]; exact hle,
        by omega, hsa.2⟩, ?_⟩, by rw [hv], by rw [hv]⟩, hw, hal, .inr ⟨?_, ?_⟩⟩, by
          show List.length _ = 1408; rw [hl, hlen]⟩
    · unfold Env.Live; rw [hl]; simp only [Layouts.E.byteSize]; omega
    · rw [hl, ← Runtime.VecHdrT.vecPtr_eq]; exact .inl ⟨hge, by omega⟩
    · rw [← Runtime.VecHdrT.vecPtr_eq]; exact hal8

/-- **`Scaler::mul` never aborts** from `SafePreB`. -/
theorem safe {p : Lprog (Op Reg) Reg} {i need : Nat} (h : mulSpecB env p i need) : safeB env p i need :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨hpre, _⟩, ha⟩, hW⟩ hstop hk =>
    have ⟨s, hs'⟩ := mulPreB_of_safePre hn hpre
    h s _ Q ret top rest regs m ⟨⟨he, hs, hst, hn, hs', ha⟩, hW⟩ hstop
      fun r' m' ⟨⟨h1, h2, h3, _⟩, h5⟩ => hk r' m' ⟨⟨h1, h2, h3, trivial⟩, h5⟩

end Rv64mc.Proof.Multilinear.ScalerMulB

/-- info: 'Rv64mc.Proof.Multilinear.ScalerMulB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.ScalerMulB.total

/-- info: 'Rv64mc.Proof.Multilinear.ScalerMulB.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.ScalerMulB.safe
