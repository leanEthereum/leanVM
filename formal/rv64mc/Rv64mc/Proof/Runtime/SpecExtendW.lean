/-
  Rv64mc.Proof.Runtime.SpecExtendW

  `<Vec<E> as SpecExtend<&E, slice::Iter<E>>>::spec_extend` appends the source's elements (`FnT`): from
  `SpecExtendT.PreT` and `Vals` (the vector's elements `old`, the source's `xs`, aligned, a caller's object apart from
  the header), it ends with `SpecExtendT.PostT` and `ValQ` (the buffer holding `old ++ xs`), writing at most the
  header and the buffer at entry, or the run ends with `a0 = 2`. `SpecExtendT.total` again, with the values carried:
  `reserve` keeps the buffer in place or grows it by copying the old capacity's bytes (`buf_reserve`), `memcpy`
  copies the source past the length (`copy_vals`), the length's store keeps both (`val_store`).

  ## Main definitions

  * `PreF`, `PostW`, `FnT`

  ## Main results

  * `total_raw`, `total`
-/

import Rv64mc.Proof.Runtime.SpecExtendW.Vals

namespace Rv64mc.Proof.Runtime.SpecExtendW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Runtime.SpecExtendT
open Rv64mc.Gen.Alloc.Vec.SpecExtend.VecE.AsSpecExtendRefEIterE.SpecExtend (Link tmpl)

/-- The precondition: `SpecExtendT.PreT` and `Vals`. -/
def PreF (env : Env) (old xs : List (Word × Word)) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Vals env old xs regs m

/-- The postcondition: `SpecExtendT.PostT` and `ValQ`. -/
def PostW (env : Env) (old xs : List (Word × Word)) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ ValQ old xs regs m r' m'

/-- **`spec_extend`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ old xs, HoldsT env p i need (PreF env old xs) (PostW env old xs) OutT (Stop := AbortStop)

/-- The buffer at entry, `BufT` over the header's words as the code reads them. -/
theorem buf0 {env : Env} {m : MachineState} {a : Word}
    (h : BufT env m (m.getMem (rvCapAt a)) (m.getMem (rvPtrAt a)) 16) :
    BufT env m (m.getMem a) (m.getMem (a + 8#64)) 16 := by
  simpa only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero] using h

/-- The elements at entry, at most the capacity. -/
theorem len_le {m : MachineState} {a : Word} {old : List (Word × Word)}
    (h : (vecLen m a).toNat ≤ (vecCap m a).toNat) (hl : (vecLen m a).toNat = old.length) :
    old.length ≤ (m.getMem a).toNat := by
  rw [ReserveT.vecCap_eq] at h; omega

-- `SpecExtendT.total`'s one executor run, which takes the same raised budget there.
set_option maxHeartbeats 1000000 in
set_option rv_sym.heap true in
/-- The steps, over `PreT` and `ValsS`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR needM : Nat} (hnR : 48 + needR ≤ need) (hnM : 48 + needM ≤ need)
    (hres : ReserveSpecT env 8 16 p L.reserve.idx needR) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (old xs : List (Word × Word)) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ValsS env old xs regs m)
      (fun regs m r' m' => PostT env regs m r' m' ∧ ValQS old xs regs m r' m') OutT (Stop := AbortStop) := by
  rv_autoT hp with [hL, own_top hpre_2 ⟨hpre_12, hpre_13⟩] using [hres, hcp]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
    have hHS : env.heapEnd.toNat ≤ env.stackLimit.toNat := by omega
    have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := CloneT.toNat_add_neg rfl (by omega)
    have hnx0 := hpre_20.next_ge
    have hS : ∀ b : Word, (b.toNat + 8 ≤ top.toNat - 48 ∨ top.toNat ≤ b.toNat) →
        (saved m top ret regs).getMem b = m.getMem b := fun b hb => saved_get (by omega) hb
    have hSn : env.next (saved m top ret regs) = env.next m := saved_next hlim
    have hx0 : rvCapAt (regs .x10) = regs .x10 := by simp [rvCapAt, Layouts.RawVecInner.cap]
    have hx8 : (rvPtrAt (regs .x10)).toNat = (regs .x10).toNat + 8 := by
      simp only [rvPtrAt, Layouts.RawVecInner.ptr]; exact toNat_add_ofNat (by omega)
    have hx16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    simp only [saved] at hS hSn
    have hcap := hS (rvCapAt (regs .x10)) (by rw [hx0]; omega)
    have hptr := hS (rvPtrAt (regs .x10)) (by rw [hx8]; omega)
  -- `reserve`'s precondition, read through the prologue's stores
  all_goals try
    try simp only [hcap, hptr, Env.Live, hSn]
    first
    | exact hpre_9
    | exact hpre_10
    | exact hpre_9.imp id fun h => h.2.1
    | (rwa [ReserveT.vecCap_eq, ReserveT.vecLen_eq] at hpre_11)
  -- after `reserve`: the frame's slots kept, the header's words as numbers
  all_goals
    have hown := hwith_1
    have hR10 : ∀ v : Word, (updReg (Tactic.rf (regs .x0) L.s0.hi (top + 18446744073709551568#64) (regs .x3)
        (regs .x4) (regs .x5) (regs .x6) (regs .x7) (regs .x10) ((regs .x12 - regs .x11) >>> 4) (regs .x10)
        ((regs .x12 - regs .x11) >>> 4) (regs .x12) (regs .x13) (regs .x14) (regs .x15) (regs .x16) (regs .x17)
        (regs .x12 - regs .x11) (regs .x12) (regs .x11) (regs .x21) (regs .x22) (regs .x23) (regs .x24) (regs .x25)
        (regs .x26) (regs .x27) (regs .x28) (regs .x29) (regs .x30) (regs .x31)) .x1 v) .x10 = regs .x10 :=
      fun _ => rfl
    have hk1 : ∀ c : Word, 0xffffffffffffffd0#64 ≤ c →
        m1.getMem (top + c) = (saved m top ret regs).getMem (top + c) := fun c hc => by
      obtain ⟨hle, hlo, hhi⟩ := slot_bounds hlim hc
      exact keep1_1 _ hle (not_grow (hR10 _) hwith_2 hown hpre_5 hlo hhi)
    simp only [saved] at hk1
    have hF1 : env.Frame top (OutT regs m) m m1 :=
      (Tactic.frame_weaken (saved_frame hlim hpre_5)).trans hret1_14 (slot_bounds hlim (BitVec.le_refl _)).2.2.le
        fun b hb => Or.inr (Or.inr (Or.inr (Or.inl (grow_in (hR10 _) hwith_2 hb))))
    have hr1 : RawVecT env m1 (regs .x10) 16 := ⟨hret1_20, hret1_21, hret1_22, hret1_23⟩
    have hA16 : InRange (regs .x10) 24 (regs .x10 + 16#64) := by unfold InRange; rw [hx16]; omega
    have hst16 := Env.Owned.not_static (m := m) (top := top) ⟨hwith_1, hwith_2⟩ hpre_5 (by omega) hA16
    have hnn16 : regs .x10 + 16#64 ≠ env.nextAddr :=
      Env.Owned.not_next (m := m) (top := top) ⟨hwith_1, hwith_2⟩ hpre_5 (by omega) hA16
    have hl0 : (saved m top ret regs).getMem (regs .x10 + 16#64) = m.getMem (regs .x10 + 16#64) :=
      saved_get (by omega) (by rw [hx16]; omega)
    simp only [saved] at hl0
    have hlen1 : (m1.getMem (regs .x10 + 16#64)).toNat = (m.getMem (regs .x10 + 16#64)).toNat := by
      rw [ReserveT.vecLen_eq, ReserveT.vecLen_eq, hl0] at hret1_16
      rw [hret1_16]
    have hle1 : (m1.getMem (regs .x10 + 16#64)).toNat ≤ (m1.getMem (regs .x10)).toNat := by
      rwa [ReserveT.vecLen_eq, ReserveT.vecCap_eq] at hret1_24
  -- `begin = end`: nothing to copy
  · show m1.getMem (top + 18446744073709551608#64) = ret
    rw [hk1 _ (by decide)]
    rv_closeT
  · have hz : (regs .x12 - regs .x11) >>> 4 = 0#64 := by rw [hc, BitVec.sub_self]; rfl
    rw [hz, BitVec.add_zero]
    obtain ⟨hv, hl, hvc, hvp⟩ := vecT_setLen hpre_6 hr1 rfl rfl (Nat.le_refl _) hle1
    have hsame := hret1_17 (by rw [hz]; exact Nat.zero_le _)
    rw [ReserveT.vecCap_eq, ReserveT.vecCap_eq, vecPtr_eq, vecPtr_eq] at hsame
    refine ⟨?_, hF1.trans (Env.Frame.setMem_out hret1_14.2.1 (Or.inl hA16) hnn16) (Nat.le_refl _)
      fun b h => Or.inr (Or.inr (Or.inr h)), Env.static_setMem hret1_15 hst16, ⟨hv, ?_, Or.inl ⟨?_, ?_⟩⟩, ?_⟩
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
        (show m1.getMem _ = _
         rw [hk1 _ (by decide)]
         rv_closeT)
    · rw [hl, hlen1, ReserveT.vecLen_eq, hc, Nat.sub_self, Nat.zero_div, Nat.add_zero]
    · rw [hvc, hsame.1, ReserveT.vecCap_eq, ← hx0, hcap]
    · rw [hvp, hsame.2, vecPtr_eq]
      exact hptr
    · rw [valQS]
      unfold ValQ
      rw [show vecPtr _ (regs .x10) = m.getMem (regs .x10 + 8#64) by rw [hvp, hsame.2, ← vecPtr_eq]; exact hptr]
      obtain ⟨hE0, hL0, -, hn16, -⟩ := valsS.mp hpre_18
      rw [hc, Nat.sub_self] at hn16
      rw [List.eq_nil_of_length_eq_zero (by omega : xs.length = 0), List.append_nil]
      have hlc := len_le hpre_11 hL0
      rw [vecPtr_eq] at hE0
      have hap := hpre_14
      simp only [ReserveT.vecCap_eq, vecPtr_eq] at hap
      exact val_empty hlim hpre_5 hwith_2 hE0 hlc (buf0 hpre_9) hap hret1_14 fun b hg => grow_in (hR10 _) hwith_2 hg
  -- `begin < end`: the copy into the buffer's spare room
  all_goals
    have hn : (regs .x12 - regs .x11).toNat = (regs .x12).toNat - (regs .x11).toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.2 hpre_15)
    have hn0 : (regs .x12).toNat - (regs .x11).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by omega))
    have hk : ((regs .x12 - regs .x11) >>> 4).toNat = ((regs .x12).toNat - (regs .x11).toNat) / 16 := by
      rw [ushr4_toNat, hn]
    obtain ⟨hsw, hsoff, hsrc, hsrc2⟩ := hpre_17.resolve_left hn0
    simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero, Grown,
      Env.Fresh] at hcap hptr hret1_18 hret1_22
    simp only [ReserveT.vecCap_eq, ReserveT.vecLen_eq, vecPtr_eq, hcap, hptr, hl0, hSn] at hret1_17 hret1_18
    simp only [ReserveT.vecCap_eq, vecPtr_eq] at hpre_14 hsrc2
    have hHT : env.heapEnd.toNat < top.toNat := by omega
    have hkpos : 0 < ((regs .x12 - regs .x11) >>> 4).toNat := by rw [hk]; omega
    have key := room (k := ((regs .x12 - regs .x11) >>> 4).toNat) (n := (regs .x12).toNat - (regs .x11).toNat)
      hkpos hlen1
      (fun h => ⟨congrArg BitVec.toNat (hret1_17 h).1, congrArg BitVec.toNat (hret1_17 h).2⟩)
      (fun h => ⟨(hret1_18 h).1, (hret1_18 h).2.1.1, (hret1_18 h).2.1.2⟩)
      (hret1_22.imp id fun h => ⟨h.1, h.2.1⟩) hpre_14 hwith_1 hsrc hsrc2 hret1_14.2.1 hHT
    obtain ⟨key1, key2, key3, key4, key5, key6⟩ := key
    have hHe := env.heapEnd.isLt
    have hP16 : (m1.getMem (regs .x10 + 8#64)).toNat + 2 ^ 4 * (m1.getMem (regs .x10 + 16#64)).toNat < 2 ^ 64 := by
      clear hpre_6 hpre_7 hpre_9 hpre_12 hpre_14 hpre_17 hret1_19 hret1_20 hret1_22 hsrc hsrc2 hwith_1 key4 key5 key6
      omega
    have hD : (m1.getMem (regs .x10 + 8#64) + m1.getMem (regs .x10 + 16#64) <<< 4).toNat =
        (m1.getMem (regs .x10 + 8#64)).toNat + 16 * (m1.getMem (regs .x10 + 16#64)).toNat :=
      WinT.elem_toNat hP16
    have hdst := dst_ok hD key1 key3 hret1_14.2.1 hk hpre_16
    have hal1 : (m1.getMem (regs .x10 + 8#64)).toNat % 8 = 0 :=
      (hret1_22.resolve_left fun h => by rw [h] at key1; exact absurd key1 (by omega)).2.2
    have hPD : (m1.getMem (regs .x10 + 8#64)).toNat ≤
        (m1.getMem (regs .x10 + 8#64) + m1.getMem (regs .x10 + 16#64) <<< 4).toNat := by
      rw [hD]; exact Nat.le_add_right _ _
  -- `memcpy(dst, begin, end - begin)`'s precondition
  · rw [hn]; exact Nat.lt_of_le_of_lt hdst.2 hHe
  · rw [hn]; exact src_nowrap hsw
  · intro _ b h1 h2
    rw [hn] at h1 h2
    exact disj h1 h2 hPD hdst.1 key5
  · refine Or.inr ⟨Or.inl ⟨Nat.le_trans key2 hPD, by rw [hn]; exact hdst.2⟩,
      Or.inl (by rw [hn]; exact Nat.le_trans hdst.2 hHS), by rw [hn]; exact hsw, ?_⟩
    unfold OffStack at hsoff ⊢
    rw [hpre_2] at hsoff
    rw [hn, e48]
    exact hsoff.imp id fun h => Nat.le_trans (Nat.sub_le _ _) h
  -- after `memcpy`: the frame's slots and the header kept
  all_goals
    have hdstD : (m1.getMem (regs .x10 + 8#64)).toNat + 16 * (m1.getMem (regs .x10 + 16#64)).toNat +
          (regs .x12 - regs .x11).toNat ≤
        (m1.getMem (regs .x10 + 8#64)).toNat + (m1.getMem (regs .x10)).toNat * 16 ∧
        (m1.getMem (regs .x10 + 8#64)).toNat + 16 * (m1.getMem (regs .x10 + 16#64)).toNat +
          (regs .x12 - regs .x11).toNat ≤ env.heapEnd.toNat := by
      rw [hn, ← hD]; exact hdst
    have hk2 : ∀ c : Word, 0xffffffffffffffd0#64 ≤ c → m2.getMem (top + c) = m1.getMem (top + c) := fun c hc => by
      obtain ⟨hle, hlo, hhi⟩ := slot_bounds hlim hc
      exact keep2_1 _ hle fun hb =>
        not_slot (dwords_in (n := (regs .x12 - regs .x11).toNat) hal1 hD hb) hdstD.2 hHS hlo
  · show m2.getMem (top + 18446744073709551608#64) = ret
    rw [hk2 _ (by decide), hk1 _ (by decide)]
    rv_closeT
  · have hN01 : (env.next m).toNat ≤ (env.next m1).toNat := by have := hret1_14.1; rwa [hSn] at this
    have hkeep : ∀ j : Nat, j < 24 → j % 8 = 0 →
        m2.getMem (regs .x10 + BitVec.ofNat 64 j) = m1.getMem (regs .x10 + BitVec.ofNat 64 j) := fun j hj _ => by
      have hj' : (regs .x10 + BitVec.ofNat 64 j).toNat = (regs .x10).toNat + j := toNat_add_ofNat (by omega)
      refine keep2_2 _ ?_ fun hb => ?_
      · rw [hj', e48]; exact hdr_word hwith_1 hN01 hj
      · have := dwords_in (n := (regs .x12 - regs .x11).toNat) hal1 hD hb
        rw [hj'] at this
        exact not_hdr this (by rw [← hD]; exact hPD) hdstD.1 key4 hj
    have hc2 : m2.getMem (regs .x10) = m1.getMem (regs .x10) := by
      simpa using hkeep 0 (by decide) rfl
    have hval : (m1.getMem (regs .x10 + 16#64) + (regs .x12 - regs .x11) >>> 4).toNat =
        (m1.getMem (regs .x10 + 16#64)).toNat + ((regs .x12 - regs .x11) >>> 4).toNat :=
      add_toNat key1 (BitVec.isLt _)
    obtain ⟨hv, hl, hvc, hvp⟩ :=
      vecT_setLen hpre_6 hr1 hc2 (hkeep 8 (by decide) rfl) hret2_14.1 (by rw [hval]; exact key1)
    refine ⟨?_, (hF1.trans hret2_14 (slot_bounds hlim (BitVec.le_refl _)).2.2.le fun b hb => ?_).trans
      (Env.Frame.setMem_out hret2_14.2.1 (Or.inl hA16) hnn16) (Nat.le_refl _)
      fun b h => Or.inr (Or.inr (Or.inr h)), Env.static_setMem hret2_15 hst16, ⟨hv, ?_, ?_⟩, ?_⟩
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
        (show m2.getMem _ = _
         rw [hk2 _ (by decide), hk1 _ (by decide)]
         rv_closeT)
    · have hin := dwords_in (n := (regs .x12 - regs .x11).toNat) hal1 hD hb
      rcases copy_out_ok hin hdstD.1 key6 key3 with h | h
      · exact Or.inr (Or.inl ⟨h.1, Nat.lt_of_lt_of_le h.2 hret2_14.1⟩)
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        unfold InRange
        rw [vecPtr_eq, ReserveT.vecCap_eq]
        exact h
    · rw [hl, hval, hlen1, hk, ReserveT.vecLen_eq]
    · rw [hvc, hvp, ReserveT.vecCap_eq, vecPtr_eq]
      by_cases hg : ((regs .x12 - regs .x11) >>> 4).toNat ≤
          (m.getMem (regs .x10)).toNat - (m.getMem (regs .x10 + 16#64)).toNat
      · exact Or.inl (hret1_17 hg)
      · refine Or.inr ⟨(hret1_18 hg).2.1.1, ?_⟩
        rw [Tactic.next_setMem hnn16]
        exact Nat.le_trans (hret1_18 hg).2.1.2 hret2_14.1
    · rw [valQS]
      unfold ValQ
      rw [hvp]
      obtain ⟨hE0, hL0, hX0, hn16, hxs⟩ := valsS.mp hpre_18
      obtain ⟨hSal, hSown, hSap⟩ := hxs.resolve_left fun h => hn0 (by rw [hn16, h]; rfl)
      rw [hpre_2] at hSown
      have hlc := len_le hpre_11 hL0
      rw [vecPtr_eq] at hE0
      rw [ReserveT.vecLen_eq] at hL0
      have h10 : (m.getMem (regs .x10)).toNat * 16 < 2 ^ 63 := by
        simpa only [rvCapAt, Layouts.RawVecInner.cap, BitVec.add_zero] using hpre_10
      have hcase : m1.getMem (regs .x10 + 8#64) = m.getMem (regs .x10 + 8#64) ∨
          ∀ k, k < (m.getMem (regs .x10)).toNat * 16 → m1.getByte (m1.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 k) =
            (saved m top ret regs).getByte (m.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 k) := by
        by_cases hg : ((regs .x12 - regs .x11) >>> 4).toNat ≤
            (m.getMem (regs .x10)).toNat - (m.getMem (regs .x10 + 16#64)).toNat
        · exact .inl (hret1_17 hg).2
        · exact .inr (hret1_18 hg).2.2
      exact val_copy hlim hpre_5 hpre_20.heapEnd_le hwith_2 hE0 hlc (buf0 hpre_9) h10 hpre_14 hX0 hSal hSown hSap
        hret1_14 (fun b hg => grow_in (hR10 _) hwith_2 hg) hcase hal1 key3 (hn.trans hn16) hD (hlen1.trans hL0)
        hret2_17 keep2_2 (fun b hb => (dwords_in (n := _) hal1 hD hb).1) hdstD.1 key4

/-- **`spec_extend` appends the source's elements**, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR needM : Nat} (hnR : 48 + needR ≤ need) (hnM : 48 + needM ≤ need)
    (hres : ReserveSpecT env 8 16 p L.reserve.idx needR) (hcp : MemcpySpecT env p L.memcpy.idx needM) :
    FnT env p i need := fun old xs =>
  Isa.TContract.mono (total_raw env p i L hp hL hnR hnM hres hcp old xs)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, valsS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨a, f, st, q, v⟩, c⟩ => ⟨⟨a, f, st, q, valQS.mp v⟩, c⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Runtime.SpecExtendW

/-- info: 'Rv64mc.Proof.Runtime.SpecExtendW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.SpecExtendW.total
