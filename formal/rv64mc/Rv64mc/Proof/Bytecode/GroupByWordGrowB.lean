/-
  Rv64mc.Proof.Bytecode.GroupByWordGrowB

  The grows of `group_by_word`'s vectors with no abort and the new capacity at least twice the old one: what a push
  loop's heap accounting needs, since a grow's heap use (`gaBudget`, `growOneBudget`) is linear in the old capacity
  and only the doubling makes the grows' total linear in the final one. `GrowAmortizedB`, `DoReserveB` and `GrowOneB`
  bound the new capacity from above (`CapBound`); these restate them with `2 cap ≤ cap'` added to the
  postcondition, which `grow_amortized`'s choice `max(2 cap, len + additional)` gives (`gaAfter`, `gaTotal`). The
  proofs are theirs, with the extra conjunct carried.

  ## Main definitions

  * `GrowPostD`, `GrowAmortizedSpecD`, `DoReservePostD`, `DoReserveSpecD`, `GrowOnePostD`, `GrowOneSpecD`

  ## Main results

  * `gaAfter`, `gaTotal`, `gaWithin`, `drTotal`, `drWithin`, `goTotal`, `goWithin`, `u16_total`, `kVecU16_total`
-/

import Rv64mc.Proof.Runtime.GrowOneB
import Rv64mc.Proof.Runtime.DoReserveB

namespace Rv64mc.Proof.Bytecode.GroupByWordGrowB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT)
open Rv64mc.Proof.Runtime.GrowAmortizedB (GrowPreB GrowPostB CapBound gaBudget nc_bytes)
open Rv64mc.Proof.Runtime.DoReserveB (DoReservePostB)
open Rv64mc.Proof.Runtime.GrowOneB (GrowOnePreB GrowOnePostB growOneBudget)

/-- `grow_amortized`'s postcondition with no abort, and the new capacity at least twice the old one. -/
def GrowPostD (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  GrowPostB env regs m r' m' ∧ 2 * (m.getMem (rvCapAt (regs .x10))).toNat ≤ (m'.getMem (rvCapAt (regs .x10))).toNat

/-- **`grow_amortized` with no abort, doubling.** -/
def GrowAmortizedSpecD (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (GrowPreB env) (GrowPostD env) GrowOut

/-- `do_reserve_and_handle`'s postcondition with no abort, and the new capacity at least twice the old one. -/
def DoReservePostD (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  DoReservePostB env regs m r' m' ∧
    2 * (m.getMem (rvCapAt (regs .x10))).toNat ≤ (m'.getMem (rvCapAt (regs .x10))).toNat

/-- **`do_reserve_and_handle` with no abort, doubling.** -/
def DoReserveSpecD (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (GrowPreB env) (DoReservePostD env) GrowOut

/-- `grow_one`'s postcondition with no abort, and the new capacity at least twice the old one. -/
def GrowOnePostD (env : Env) (size : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  GrowOnePostB env size regs m r' m' ∧
    2 * (m.getMem (rvCapAt (regs .x10))).toNat ≤ (m'.getMem (rvCapAt (regs .x10))).toNat

/-- **`RawVec<T>::grow_one` with no abort, doubling**, `T` of `size` bytes aligned to `align`. -/
def GrowOneSpecD (env : Env) (align size : Nat) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (GrowOnePreB env align size) (GrowOnePostD env size) GrowOut

section GrowAmortized

open Rv64mc.Proof.Runtime.GrowAmortized
open Rv64mc.Proof.Runtime.FinishGrowB (FinishGrowSpecB fgBudget)
open Rv64mc.Gen.Alloc.RawVec.RawVecInner.GrowAmortized (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

-- `GrowAmortizedT.after`'s proof with the budget's two goals exceeds the default heartbeats.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **From the choice of the new capacity `nc` to the return.** -/
theorem gaAfter (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {nfg : Nat}
    (hfg : FinishGrowSpecB env p L.finishGrow.idx nfg) {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (GrowPostD env) GrowOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + (48 + nfg) ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hpre : GrowPre env (regs .x13).toNat (regs .x14).toNat regs m)
    (hW : InWin env (regs .x10) 16) (hW8 : (regs .x10).toNat % 8 = 0)
    (hbuf : BufT env m (m.getMem (rvCapAt (regs .x10))) (m.getMem (rvPtrAt (regs .x10))) (regs .x14).toNat)
    (hwin : Windows env top m)
    (hsp : regs .x2 = top) (hal : top.toNat % 16 = 0) {nc : Word}
    (hnc1 : (regs .x11).toNat + (regs .x12).toNat ≤ nc.toNat)
    (hnc2 : (m.getMem (regs .x10)).toNat ≤ nc.toNat) (hnc3 : 0 < nc.toNat)
    (hnc4 : CapBound (m.getMem (regs .x10)).toNat ((regs .x11).toNat + (regs .x12).toNat) nc.toNat)
    (hnc5 : 2 * (m.getMem (regs .x10)).toNat ≤ nc.toNat)
    (hbd : (2 * (m.getMem (regs .x10)).toNat + (regs .x11).toNat + (regs .x12).toNat + 8) * (regs .x14).toNat < 2 ^ 63)
    (hag : (regs .x13).toNat ≤ (regs .x14).toNat) (hpos : 0 < (regs .x11).toNat + (regs .x12).toNat)
    (hfit : (env.next m).toNat + ((2 * (m.getMem (regs .x10)).toNat + (regs .x11).toNat + (regs .x12).toNat + 8) *
      (regs .x14).toNat + 7) ≤ env.heapEnd.toNat) (R : Reg → Word)
    (hR2 : R .x2 = top + 0xffffffffffffffd0#64) (hR8 : R .x8 = nc) (hR10 : R .x10 = regs .x10)
    (hR11 : R .x11 = m.getMem (regs .x10)) (hR14 : R .x14 = regs .x13)
    (hR15 : R .x15 = regs .x14)
    (hRs : R .x18 = regs .x18 ∧ R .x19 = regs .x19 ∧ R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧
      R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 42, ret, top⟩ :: rest, R,
      ((m.setMem (top + 0xfffffffffffffff8#64) ret).setMem (top + 0xfffffffffffffff0#64) (regs .x8)).setMem
        (top + 0xffffffffffffffe8#64) (regs .x9)⟩ := by
  have hnb := nc_bytes hnc4 hbd hag hpos
  have hnb1 := hnb.1
  have hft : (env.next m).toNat + (nc.toNat * (regs .x14).toNat + 7) ≤ env.heapEnd.toNat := by
    have := hnb.2; omega
  clear hnb hbd hag hpos hfit
  have hlay := env.layout
  rw [rvCapAt_eq, rvPtrAt_eq] at hbuf
  obtain ⟨hown, hsz, hal0, hal1, hlive, hcs⟩ := hpre
  rw [hsp] at hown
  simp only [Env.Owned, Layouts.RawVecInner.byteSize] at hown
  rw [rvCapAt_eq, rvPtrAt_eq] at hlive
  rw [rvCapAt_eq] at hcs
  have hwr : (regs .x10).toNat + 16 < 2 ^ 64 := hown.2
  have hlim : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
  have hl24 : env.stackLimit.toNat + 24 ≤ top.toNat := by omega
  have h48 : (top + 0xffffffffffffffd0#64).toNat = top.toNat - 48 := off hlim (k := 48) (by decide) (by decide)
  have h8 : (top + 0xfffffffffffffff8#64).toNat = top.toNat - 8 := off hlim (k := 8) (by decide) (by decide)
  have h16 : (top + 0xfffffffffffffff0#64).toNat = top.toNat - 16 := off hlim (k := 16) (by decide) (by decide)
  have h24 : (top + 0xffffffffffffffe8#64).toNat = top.toNat - 24 := off hlim (k := 24) (by decide) (by decide)
  have hs8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have hnM : env.next (((m.setMem (top + 0xfffffffffffffff8#64) ret).setMem (top + 0xfffffffffffffff0#64)
      (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9)) = env.next m := next_saved3 hl24
  have hptrM : (((m.setMem (top + 0xfffffffffffffff8#64) ret).setMem (top + 0xfffffffffffffff0#64)
      (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9)).getMem (regs .x10 + 8#64) =
      m.getMem (regs .x10 + 8#64) :=
    saved3_getMem hl24 (by rcases hown.1 with h | h <;> omega)
  rv_symT hp with [hR2, hR8, hR10, hR11, hR14, hR15, hL] using [hfg]
  -- `finish_grow(sp, cap, ptr, nc, align, size)`'s precondition
  · rw [hR8, hR15]; exact Nat.mul_pos hnc3 hsz
  · rw [hR11, hR10, hR15]; unfold Env.Live; rw [hnM]; exact hlive
  · rw [hR11, hR15]; exact hcs
  · rw [hR11, hR10]
    rcases hbuf with h | ⟨h1, -, -⟩
    · exact .inl h
    · exact .inr h1
  · rw [hR8, hR15, hR14]; exact hnb1
  · simp only [fgBudget, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte, hR8, hR15]
    exact hft
  -- after `finish_grow`: the frame's saved words are kept, and its result read
  all_goals
    rw [hR2] at hret1_14 ⊢
    simp only [FinishGrowOut, updReg_apply, reduceCtorEq, ite_true, ite_false,
      Layouts.ResultBlockTryReserve.byteSize] at hret1_14
    have hnx' := hret1_14.2.1
    have hF := hret1_14
    rw [show ((m.setMem (top + 0xfffffffffffffff8#64) ret).setMem (top + 0xfffffffffffffff0#64)
      (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9) = saved3 m top ret (regs .x8) (regs .x9) from rfl]
      at hF
    have hkeep : ∀ b : Word, top.toNat - 24 ≤ b.toNat → b.toNat < top.toNat →
        m1.getMem b = (saved3 m top ret (regs .x8) (regs .x9)).getMem b := fun b hb hb' =>
      hret1_14.2.2 b fun hw => by
        unfold Env.MayWrite InRange at hw
        rcases hw with hw | hw | hw | hw
        · rw [h48] at hw; omega
        · omega
        · rw [hw] at hb; omega
        · rw [h48] at hw; omega
    have hra' : m1.getMem (top + 0xfffffffffffffff8#64) = ret :=
      (hkeep _ (by rw [h8]; omega) (by rw [h8]; omega)).trans (saved3_ra hl24)
    have hs0' : m1.getMem (top + 0xfffffffffffffff0#64) = regs .x8 :=
      (hkeep _ (by rw [h16]; omega) (by rw [h16]; omega)).trans (saved3_s0 hl24)
    have hs1' : m1.getMem (top + 0xffffffffffffffe8#64) = regs .x9 :=
      (hkeep _ (Nat.le_of_eq h24.symm) (by rw [h24]; omega)).trans saved3_s1
    have F1 : env.Frame top (GrowOut regs m) m m1 :=
      (frame_saved3 hl24 hnx).trans hret1_14 (by rw [h48]; omega) fun a h => Or.inl (by
        unfold InRange at h; rw [h48] at h; omega)
    simp only [BitVec.add_assoc, show (0xffffffffffffffd0#64 + 40#64 : Word) = 0xfffffffffffffff8#64 by decide,
      show (0xffffffffffffffd0#64 + 32#64 : Word) = 0xfffffffffffffff0#64 by decide,
      show (0xffffffffffffffd0#64 + 24#64 : Word) = 0xffffffffffffffe8#64 by decide,
      show (0xffffffffffffffd0#64 + 8#64 : Word) = 0xffffffffffffffd8#64 by decide] at hret1_16 hret1_17 hret1_18 ⊢
    simp only [fgTagAt_eq, fgPtrAt_eq, BitVec.add_assoc,
      show (0xffffffffffffffd0#64 + 8#64 : Word) = 0xffffffffffffffd8#64 by decide,
      hR2, hR8, hR11, hR15, hR10] at hret1_16 hret1_17 hret1_18 hret1_19 hc ⊢
    have hin0 : InRange (regs .x10) 16 (regs .x10) := ⟨Nat.le_refl _, by omega⟩
    have hin8 : InRange (regs .x10) 16 (regs .x10 + 8#64) := ⟨by omega, by omega⟩
    have hn0 : regs .x10 ≠ env.nextAddr := Env.Owned.not_next (n := 16) hown hnx (by omega) hin0
    have hn8 : regs .x10 + 8#64 ≠ env.nextAddr := Env.Owned.not_next (n := 16) hown hnx (by omega) hin8
    have h08 : regs .x10 ≠ regs .x10 + 8#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [hs8] at this; omega
    have hsp0 : top + (0xffffffffffffffd0#64 + 48#64) = top := by
      rw [show (0xffffffffffffffd0#64 + 48#64 : Word) = 0#64 by decide, BitVec.add_zero]
    have hge := hwin.next_ge
    have hhe := hwin.heapEnd_le
  -- `Ok`: the header takes the new capacity and block, and `-1` is returned
  · exact hra'
  · have hok := hret1_16 (hc.trans rfl)
    have hal8 := hret1_18 (hc.trans rfl)
    have G1 := Env.Frame.setMem_out (top := top) (out := GrowOut regs m) (v := nc) hnx'
      (Or.inl (rvCapAt_eq _).symm) hn0
    have G2 := Env.Frame.setMem_out (top := top) (out := GrowOut regs m)
      (v := m1.getMem (top + 0xffffffffffffffd8#64)) G1.2.1 (Or.inr (rvPtrAt_eq _).symm) hn8
    have hnext : env.next ((m1.setMem (regs .x10) nc).setMem (regs .x10 + 8#64)
        (m1.getMem (top + 0xffffffffffffffd8#64))) = env.next m1 := by
      unfold Env.next
      rw [MachineState.getMem_setMem_ne (Ne.symm hn8), MachineState.getMem_setMem_ne (Ne.symm hn0)]
    have hq1 := hok.1.1
    have hq2 := hok.1.2
    rw [hnM] at hq1
    have hcap2 : ((m1.setMem (regs .x10) nc).setMem (regs .x10 + 8#64)
        (m1.getMem (top + 0xffffffffffffffd8#64))).getMem (rvCapAt (regs .x10)) = nc := by
      rw [rvCapAt_eq, MachineState.getMem_setMem_ne h08, MachineState.getMem_setMem_eq]
    have hptr2 : ((m1.setMem (regs .x10) nc).setMem (regs .x10 + 8#64)
        (m1.getMem (top + 0xffffffffffffffd8#64))).getMem (rvPtrAt (regs .x10)) =
        m1.getMem (top + 0xffffffffffffffd8#64) := by
      rw [rvPtrAt_eq, MachineState.getMem_setMem_eq]
    refine ⟨⟨hsp0, hs0', hs1', hRs.1, hRs.2.1, hRs.2.2.1, hRs.2.2.2.1, hRs.2.2.2.2.1, hRs.2.2.2.2.2.1,
      hRs.2.2.2.2.2.2.1, hRs.2.2.2.2.2.2.2.1, hRs.2.2.2.2.2.2.2.2.1, hRs.2.2.2.2.2.2.2.2.2⟩,
      (F1.trans G1 (Nat.le_refl _) fun a h => Or.inr (Or.inr (Or.inr h))).trans G2 (Nat.le_refl _)
        (fun a h => Or.inr (Or.inr (Or.inr h))),
      Env.static_setMem (Env.static_setMem hret1_15 (Env.Owned.not_static (n := 16) hown hnx (by omega) hin0))
        (Env.Owned.not_static (n := 16) hown hnx (by omega) hin8), ⟨⟨fun _ => ?_, ?_⟩, rfl, ?_⟩, ?_⟩
    · simp only [Grown, hcap2, hptr2]
      refine ⟨hnc1, ⟨hq1, by rw [hnext]; exact hq2⟩, fun k hk => ?_⟩
      have hcap0 : (m.getMem (regs .x10)).toNat ≠ 0 := fun h => by rw [rvCapAt_eq, h] at hk; omega
      have hl := hlive.resolve_left hcap0
      unfold Env.Live at hl
      rw [rvCapAt_eq] at hk
      have hk' : k < nc.toNat * (regs .x14).toNat := Nat.lt_of_lt_of_le hk (Nat.mul_le_mul_right _ hnc2)
      have hqk : (m1.getMem (top + 0xffffffffffffffd8#64) + BitVec.ofNat 64 k).toNat =
          (m1.getMem (top + 0xffffffffffffffd8#64)).toNat + k := toNat_add_ofNat (by omega)
      have hpk : (m.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 k).toNat =
          (m.getMem (regs .x10 + 8#64)).toNat + k := toNat_add_ofNat (by omega)
      have a1 := toNat_alignToDword (m1.getMem (top + 0xffffffffffffffd8#64) + BitVec.ofNat 64 k)
      have a2 := toNat_alignToDword (m.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 k)
      rw [hqk] at a1
      rw [hpk] at a2
      rw [getByte_setMem_ne (fun h => by rw [← h, hs8] at a1; rcases hown.1 with h | h <;> omega),
        getByte_setMem_ne (fun h => by rw [← h] at a1; rcases hown.1 with h | h <;> omega), hok.2 k hk, rvPtrAt_eq]
      exact getByte_congr (saved3_getMem hl24 (Or.inl (by omega)))
    · refine ⟨hW, hW8, ?_, ?_⟩
      · rw [hcap2, hptr2]
        exact BufT.of_fresh ⟨hq1, by rw [hnext]; exact hq2⟩ hge hal8
      · rw [hcap2]
        omega
    · show CapBound _ _ _
      rw [hcap2, rvCapAt_eq]
      exact hnc4
    · rw [hcap2, rvCapAt_eq]
      exact hnc5
  -- `Err`: not reached, `finish_grow` returns `Ok`
  all_goals exact absurd (hret1_19.trans rfl) hc


set_option rv_sym.heap true in
/-- **`grow_amortized` with no abort**, with 48 bytes of stack beyond `finish_grow`'s. -/
theorem gaTotal (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {nfg : Nat}
    (hfg : FinishGrowSpecB env p L.finishGrow.idx nfg) : GrowAmortizedSpecD env p i (48 + nfg) := by
  rv_autoT hp stop [42] with [hL]
  all_goals
    have hcs := hpre_12
    rw [rvCapAt_eq] at hcs
    have hcle : (m.getMem (regs .x10)).toNat ≤ (m.getMem (regs .x10)).toNat * (regs .x14).toNat :=
      Nat.le_mul_of_pos_right _ hpre_8
    have h2c : (m.getMem (regs .x10) <<< 1).toNat = 2 * (m.getMem (regs .x10)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hbd := hpre_17
    rw [rvCapAt_eq] at hbd
    have hft := hpre_20
    unfold Fits gaBudget at hft
    rw [rvCapAt_eq] at hft
  -- the four choices of the new capacity, each at the cut
  iterate 8
    · have hreq : (regs .x12 + regs .x11).toNat = (regs .x11).toNat + (regs .x12).toNat := by
        rw [BitVec.le_def] at hc_1; rw [BitVec.toNat_add] at hc_1 ⊢; omega
      refine gaAfter (nc := _) hp hL hfg hk hpre_3 hpre_4 hpre_5
        ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, hpre_11, hpre_12⟩ hpre_13 hpre_14 hpre_15 hpre_22 hpre_2 hpre_21
        ?_ ?_ ?_ ?_ ?_ hbd hpre_18 hpre_19 hft _ rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
        simp only [Tactic.rf, CapBound] <;>
        simp only [BitVec.lt_def, BitVec.le_def, h2c, hreq] at hc hc_2 ⊢ <;>
        first | omega | (simp only [BitVec.toNat_ofNat] at hc ⊢; omega)
  -- `len + additional` overflows: not reached, it is below `2^63`
  all_goals
    exfalso
    have hle := Nat.le_mul_of_pos_right
      (2 * (m.getMem (regs .x10)).toNat + (regs .x11).toNat + (regs .x12).toNat + 8) hpre_8
    rw [BitVec.lt_def, BitVec.toNat_add] at hc
    omega

/-- **`grow_amortized`'s heap use**, doubling (`HoldsT.within`). -/
theorem gaWithin {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : GrowAmortizedSpecD env p i need)
    (hl : ∀ hE, GrowAmortizedSpecD (env.lowerHeap hE) p i need) :
    HoldsT env p i need (GrowPreB env)
      (fun regs m r' m' => GrowPostD env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + gaBudget regs m)
      GrowOut :=
  HoldsT.within (Pre := GrowPreB) h hl fun _ _ _ _ _ h hE => GrowAmortizedB.preB_lower h hE

end GrowAmortized

section DoReserve

open Rv64mc.Gen.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal (Link tmpl)

set_option rv_sym.heap true in
/-- **`do_reserve_and_handle` with no abort**, with 16 bytes of stack beyond its callees'. -/
theorem drTotal (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need nga : Nat} (hn : 16 + nga ≤ need) (hga : GrowAmortizedSpecD env p L.growAmortized.idx nga)
    (hhe : Aborts env p L.handleError.idx nga) : DoReserveSpecD env p i need := by
  rv_autoT hp with [hL] using [hga, hhe]
  all_goals
    have hlay := env.layout
    have hown : env.Owned m top (regs .x10) 16 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have hlim : env.stackLimit.toNat + 16 ≤ top.toNat := by omega
    have hslot := GrowOne.slot_notin hown hpre_5 hlim
    obtain ⟨h8, h16, hb8, hcap1, hptr1, hout⟩ := GrowOneT.ra_store (ret := ret) hown hpre_5 hlim
    have hnx1 : env.next (m.setMem (top + 0xfffffffffffffff8#64) ret) = env.next m := Env.next_setMem_stack hb8
  -- `grow_amortized`'s precondition, after `ra`'s store
  · rw [hcap1, hptr1]; unfold Env.Live; rw [hnx1]; exact hpre_11
  · rw [hcap1]; exact hpre_12
  · rw [hcap1, hptr1]; exact VecReprT.BufT.mono hpre_15 (by rw [hnx1])
  · rw [hcap1]; exact hpre_12
  · rw [hcap1]; exact hpre_17
  · have := hpre_20
    unfold Fits gaBudget at this
    simp only [gaBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hcap1]
    exact this
  -- `handle_error`: not reached, `grow_amortized` returns `Ok`
  · exact hc rfl
  -- `ra`, read back
  · rw [hret1_14.getMem_above (by rw [h16]; omega) (by rw [h16, h8]; omega) hout]
    exact MachineState.getMem_setMem_eq
  -- the return
  · rw [hcap1] at hret1_22 hret1_23
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      (Env.Frame.setMem_stack hpre_5 hb8 (by rw [h8]; omega)).trans hret1_14 (by rw [h16]; omega)
        fun a h => Or.inr (Or.inr (Or.inr h)), hret1_15,
      ⟨⟨GrowOne.grown_of_store hown hpre_11 hslot hb8 hpre_5 (hret1_16 hret1_21), hret1_17, hret1_18, hret1_19,
        hret1_20⟩, hret1_22⟩, hret1_23⟩

/-- **`do_reserve_and_handle`'s heap use**, doubling (`HoldsT.within`). -/
theorem drWithin {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : DoReserveSpecD env p i need)
    (hl : ∀ hE, DoReserveSpecD (env.lowerHeap hE) p i need) :
    HoldsT env p i need (GrowPreB env)
      (fun regs m r' m' => DoReservePostD env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + gaBudget regs m) GrowOut :=
  HoldsT.within (Pre := GrowPreB) h hl fun _ _ _ _ _ h hE => GrowAmortizedB.preB_lower h hE

end DoReserve

section GrowOne

open Rv64mc.Proof.Runtime.GrowOne
open Rv64mc.Proof.Runtime.GrowAmortizedT (GrowPreT)
open Rv64mc.Proof.Runtime.GrowOneT (ra_store)


set_option rv_sym.heap true in
/-- **`grow_one` with no abort**, with 16 bytes of stack beyond its callees'. -/
theorem goTotal {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {fd : Lfundef (Op Reg) Reg} (hp : p[i]? = some fd)
    {base : Word} {s0 s1 : Site} {ga he : Callee} {align size : Nat}
    (hb : fd.body = growOneBody base s0 s1 ga he align size) (hga : ga.WF p) (hhe : he.WF p) (hs0 : s0.WF ga)
    (hs1 : s1.WF he) (halign : align < 2 ^ 63) (hsize : size < 2 ^ 63) {nga : Nat}
    (hGa : GrowAmortizedSpecD env p ga.idx nga) (hHe : Aborts env p he.idx nga) :
    GrowOneSpecD env align size p i (16 + nga) := by
  obtain ⟨name, addr, depth, body⟩ := fd
  simp only at hb
  subst hb
  simp only [Callee.WF] at hga hhe
  simp only [Site.WF] at hs0 hs1
  rv_autoT hp with [Lprog.Isa.addrAt, hga, hhe, hs0, hs1, growOneBody] using [hGa, hHe]
  all_goals
    have hlay := env.layout
    have hown : env.Owned m top (regs .x10) 16 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have hlim : env.stackLimit.toNat + 16 ≤ top.toNat := by omega
    have hslot := slot_notin hown hpre_5 hlim
    obtain ⟨h8, h16, hb8, hcap1, hptr1, hout⟩ := ra_store (ret := ret) hown hpre_5 hlim
    have hnx1 := Env.next_setMem_stack (env := env) (m := m) (v := ret) hb8
    have hal' : (BitVec.ofNat 64 align).toNat = align := by rw [BitVec.toNat_ofNat]; omega
    have hsz' : (BitVec.ofNat 64 size).toNat = size := by rw [BitVec.toNat_ofNat]; omega
  -- `grow_amortized(self, cap, 1, align, size)`'s precondition, after `ra`'s store
  -- `grow_amortized(self, cap, 1, align, size)`'s precondition, after `ra`'s store
  all_goals
    have e1 : (1#64 : Word).toNat = 1 := rfl
    have e3 : ∀ c : Nat, 2 * c + c + 1 + 8 = 3 * c + 9 := fun c => by omega
  · rw [hsz']; exact hpre_8
  · rw [hal']; exact hpre_9
  · rw [hal']; exact hpre_10
  · rw [hcap1, hptr1, hsz']; unfold Env.Live; rw [hnx1]; exact hpre_11
  · rw [hcap1, hsz']; exact hpre_12
  · rw [hcap1, hptr1, hsz']; exact VecReprT.BufT.mono hpre_15 (by rw [hnx1])
  · rw [hcap1, hsz']; exact hpre_12
  · have h17 := hpre_17
    rw [rvCapAt_eq] at h17
    rw [hcap1, hsz', rvCapAt_eq, e1, e3]
    exact h17
  · rw [hal', hsz']; exact hpre_18
  · have h19 := hpre_19
    unfold Fits growOneBudget at h19
    rw [rvCapAt_eq] at h19
    simp only [gaBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hcap1, hsz', e1]
    rw [rvCapAt_eq, e3]
    exact h19
  -- `handle_error`: not reached, `grow_amortized` returns `Ok`
  · exact hc rfl
  -- `ra`, read back from its slot, which `grow_amortized` keeps
  · rw [hret1_14.getMem_above (by rw [h16]; omega) (by rw [h16, h8]; omega) hout]
    exact MachineState.getMem_setMem_eq
  -- the return
  · have hok := hret1_16 hret1_21
    rw [hsz', e1] at hok
    rw [hcap1, e1] at hret1_22
    rw [hcap1] at hret1_23
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      (Env.Frame.setMem_stack hpre_5 hb8 (by rw [h8]; omega)).trans hret1_14
        (by rw [h16]; omega) fun a h => Or.inr (Or.inr (Or.inr h)), hret1_15,
      ⟨⟨grown_of_store hown hpre_11 hslot hb8 hpre_5 (by simpa only [rvCapAt_eq] using hok),
        hret1_17, hret1_18, by rw [← hsz']; exact hret1_19, by rw [← hsz']; exact hret1_20⟩,
      by unfold CapBound; simpa only [rvCapAt_eq] using hret1_22⟩, by simpa only [rvCapAt_eq] using hret1_23⟩

/-- **`grow_one`'s heap use**, doubling (`HoldsT.within`). -/
theorem goWithin {env : Env} {align size : Nat} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : GrowOneSpecD env align size p i need) (hl : ∀ hE, GrowOneSpecD (env.lowerHeap hE) align size p i need) :
    HoldsT env p i need (GrowOnePreB env align size)
      (fun regs m r' m' => GrowOnePostD env size regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget size regs m) GrowOut :=
  HoldsT.within (Pre := fun e => GrowOnePreB e align size) h hl fun _ _ _ _ _ h hE => GrowOneB.preB_lower h hE

open Rv64mc.Gen.Alloc.RawVec

variable {env : Env} {p : Lprog (Op Reg) Reg} {i nga : Nat}

theorem kVecU16_total (L : RawVecTKVecU16E.GrowOne.Link)
    (hp : p[i]? = some (RawVecTKVecU16E.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecD env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecD env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize p i (16 + nga) :=
  goTotal hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

theorem u16_total (L : RawVecU16.GrowOne.Link) (hp : p[i]? = some (RawVecU16.GrowOne.tmpl L)) (hL : L.WF p)
    (hGa : GrowAmortizedSpecD env p L.growAmortized.idx nga) (hHe : Aborts env p L.handleError.idx nga) :
    GrowOneSpecD env 2 2 p i (16 + nga) :=
  goTotal hp rfl hL.growAmortized hL.handleError hL.s0 hL.s1 (by decide) (by decide) hGa hHe

end GrowOne

end Rv64mc.Proof.Bytecode.GroupByWordGrowB

/-- info: 'Rv64mc.Proof.Bytecode.GroupByWordGrowB.gaTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.GroupByWordGrowB.gaTotal

/-- info: 'Rv64mc.Proof.Bytecode.GroupByWordGrowB.drTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.GroupByWordGrowB.drTotal

/-- info: 'Rv64mc.Proof.Bytecode.GroupByWordGrowB.goTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.GroupByWordGrowB.goTotal
