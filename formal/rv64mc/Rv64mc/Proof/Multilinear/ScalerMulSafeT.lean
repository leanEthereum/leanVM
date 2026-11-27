/-
  Rv64mc.Proof.Multilinear.ScalerMulSafeT

  A second, safety-only total contract of `Scaler::mul` (`safeT`), from the scaler `Scaler::new`'s safety contract
  (`ScalerNewT.safeT`) leaves in its slot: `Plain` (the niche `usize::MAX` in the first word), or a vector of `1408`
  `E`s (`ScaledNewT.PostT`'s `VecT`), with no model value (`ScalerOk`). It follows from the first contract
  (`ScalerMulT.mulSpecT`), which holds for every scaler: the `Plain` scaler of the limbs memory holds, or the table of
  the entries memory holds (`ReadSliceT.rdList`), whose `ScalerAt` and `TabWin` the vector's `VecT` gives (its buffer
  allocated and in a window since its length is not `0`). A caller chains `ScalerNewT.safeT`'s pre and post to `safeT`'s
  pre by `safePre_of_new` (`scalerOk_of_postS`), and carries it across later stores and calls by `ScalerOk.keep`.

  ## Main definitions

  * `ScalerOk`, `SafePre`, `safeT`

  ## Main results

  * `scalerOk_of_postS`, `safePre_of_new`, `ScalerOk.keep`, `safe`
-/

import Rv64mc.Proof.Multilinear.ScalerMulT
import Rv64mc.Proof.Multilinear.ScalerNewT
import Rv64mc.Proof.Multilinear.ReadSliceT
import Rv64mc.Proof.Layout.FormReprT

namespace Rv64mc.Proof.Multilinear.ScalerMulSafeT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.Scaler
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq)
open Rv64mc.Proof.Multilinear.ReadSliceT (rdList length_rdList sliceArgs_rdList)
open Rv64mc.Proof.Multilinear.ScalerMul (limbs_ofLimbsW)

/-- **The scaler at `a` as `Scaler::new` leaves it**: `Plain` (the niche in its first word), or a vector of `1408`
    `E`s. -/
def ScalerOk (env : Env) (m : MachineState) (a : Word) : Prop :=
  m.getMem a = 0xffffffffffffffff#64 ∨ (VecT env m a 16 ∧ (vecLen m a).toNat = 1408)

/-- The safety precondition: the scaler's 24 bytes (`a0`) in a window, 8-byte aligned, and `ScalerOk`; the value
    (`a1`, `a2`) any. -/
def SafePre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  InWin env (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0 ∧ ScalerOk env m (regs .x10)

/-- **`Scaler::mul`'s safety contract**: from `SafePre` it returns, or ends the run with `a0 = 2` where `Scaled::mul`
    does. -/
def safeT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SafePre env) (fun _ _ _ _ => True) (Stop := AbortStop)

variable {env : Env}

/-- **`Scaler::new`'s safety post gives `ScalerOk`** of its slot. -/
theorem scalerOk_of_postS {regs r' : Reg → Word} {m m' : MachineState} (h : ScalerNewT.PostS env regs m r' m') :
    ScalerOk env m' (regs .x10) := by
  by_cases hu : (regs .x13).toNat ≤ 255
  · exact .inl (h.1 hu).1
  · exact .inr ⟨(h.2 (by omega)).1, (h.2 (by omega)).2.1⟩

/-- **`Scaler::new`'s safety contract's pre and post give `SafePre`** at a call whose scaler is the slot `Scaler::new`
    wrote, in the memory it returned with. -/
theorem safePre_of_new {regs r' R : Reg → Word} {m m' : MachineState} (hpre : ScalerNewT.PreS env regs m)
    (h : ScalerNewT.PostS env regs m r' m') (hR : R .x10 = regs .x10) : SafePre env R m' := by
  rw [SafePre, hR]; exact ⟨hpre.1, hpre.2.1, scalerOk_of_postS h⟩

/-- **`ScalerOk` is kept** by a memory agreeing on the scaler's 24 bytes, `NEXT` no lower. -/
theorem ScalerOk.keep {m m' : MachineState} {a : Word} (h : ScalerOk env m a) (ha : a.toNat + 24 < 2 ^ 64)
    (hn : (env.next m).toNat ≤ (env.next m').toNat)
    (hk : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 24 → m'.getMem b = m.getMem b) :
    ScalerOk env m' a := by
  rcases h with h | ⟨hv, hl⟩
  · exact .inl (by rw [hk a (Nat.le_refl _) (by omega), h])
  · refine .inr ⟨Layout.FormReprT.vecT_keep hv hn hk, ?_⟩
    have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
    rw [vecLen_eq, hk _ (by omega) (by omega), ← vecLen_eq, hl]

/-- The first contract's precondition at some scaler, from `SafePre`, at the value the registers name. -/
theorem mulPreT_of_safePre {regs : Reg → Word} {m : MachineState} (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (h : SafePre env regs m) :
    ∃ s, ScalerMulT.MulPreT env s (Model.ofLimbsW (regs .x11, regs .x12)) regs m := by
  obtain ⟨hw, hal, hok⟩ := h
  have hv := limbs_ofLimbsW (regs .x11, regs .x12)
  rcases hok with hp | ⟨hvec, hlen⟩
  · refine ⟨.plain (Model.ofLimbsW (m.getMem (regs .x10 + 8#64), m.getMem (regs .x10 + 16#64))),
      ⟨⟨⟨hp, ?_, ?_⟩, by rw [hv], by rw [hv]⟩, hw, hal, trivial⟩⟩ <;> rw [limbs_ofLimbsW]
  · obtain ⟨hbuf, hle, hcap⟩ := Layout.FormReprT.vecT_buf hvec
    rcases hbuf with h0 | ⟨hge, hlive, hal8⟩
    · omega
    have := env.layout
    have := env.stackLimit.isLt
    unfold Env.Live at hlive
    have hb : (vecPtr m (regs .x10)).toNat + 16 * (vecLen m (regs .x10)).toNat < 2 ^ 64 := by omega
    have hsa := sliceArgs_rdList (m := m) hb
    have hl : ((rdList m (vecPtr m (regs .x10)) (vecLen m (regs .x10)).toNat).map Model.limbs).length =
        (vecLen m (regs .x10)).toNat := by simp [length_rdList]
    refine ⟨.table ((rdList m (vecPtr m (regs .x10)) (vecLen m (regs .x10)).toNat).map Model.limbs),
      ⟨⟨⟨vecPtr m (regs .x10), (vecCap m (regs .x10)).toNat, ⟨rfl, by simp, hsa.1, by rw [hl]; exact hle,
        by omega, hsa.2⟩, ?_⟩, by rw [hv], by rw [hv]⟩, hw, hal, .inr ⟨?_, ?_⟩⟩⟩
    · unfold Env.Live; rw [hl]; simp only [Layouts.E.byteSize]; omega
    · rw [hl, ← vecPtr_eq]; exact .inl ⟨hge, by omega⟩
    · rw [← vecPtr_eq]; exact hal8

/-- **`Scaler::mul` is safe** from `ScalerOk`: the first contract at the scaler memory holds. -/
theorem safe {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ScalerMulT.mulSpecT env p i need) : safeT env p i need :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, hpre, ha⟩, hW⟩ hstop hk =>
    have ⟨s, hs'⟩ := mulPreT_of_safePre hn hpre
    h s _ Q ret top rest regs m ⟨⟨he, hs, hst, hn, hs', ha⟩, hW⟩ hstop
      fun r' m' ⟨⟨h1, h2, h3, _⟩, h5⟩ => hk r' m' ⟨⟨h1, h2, h3, trivial⟩, h5⟩

end Rv64mc.Proof.Multilinear.ScalerMulSafeT
