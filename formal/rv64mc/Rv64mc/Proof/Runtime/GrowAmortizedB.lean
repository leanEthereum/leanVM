/-
  Rv64mc.Proof.Runtime.GrowAmortizedB

  `RawVecInner::grow_amortized` never aborts and returns `Ok` (`GrowAmortizedSpecB`) where `len + additional` is
  positive, the bytes of `2 cap + len + additional + 8` elements fit below `2^63`, the alignment is at most the
  element's size, and the heap at entry holds that many bytes and `alloc`'s rounding (`gaBudget`). The new capacity
  is `max(2 cap, len + additional)`, raised to the element's minimum non-zero capacity (at most `8`), so its block
  and the alignment fit below `2^63` (no `CapacityOverflow`) and in the budget, and `finish_grow` returns `Ok`
  (`FinishGrowB`). The postcondition adds `Ok` and the new capacity's bound (`CapBound`), which a caller's heap
  accounting through a loop needs. The proof is `GrowAmortizedT`'s, with `finish_grow` through `FinishGrowSpecB`.

  ## Main definitions

  * `gaBudget`, `CapBound`, `GrowPreB`, `GrowPostB`, `GrowAmortizedSpecB`

  ## Main results

  * `after`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Runtime.GrowAmortizedT
import Rv64mc.Proof.Runtime.FinishGrowB

namespace Rv64mc.Proof.Runtime.GrowAmortizedB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime.GrowAmortized
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT)
open Rv64mc.Proof.Runtime.GrowAmortizedT (GrowPreT GrowAmortizedPostT)
open Rv64mc.Proof.Runtime.FinishGrowB (FinishGrowSpecB fgBudget)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Gen.Alloc.RawVec.RawVecInner.GrowAmortized (Link tmpl)

/-- The bytes of `2 cap + len + additional + 8` elements, the most a new block takes, and `alloc`'s rounding. -/
def gaBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  (2 * (m.getMem (rvCapAt (regs .x10))).toNat + (regs .x11).toNat + (regs .x12).toNat + 8) * (regs .x14).toNat + 7

/-- A new capacity `c'` at most `max(2 cap, need, 8)`. -/
def CapBound (cap need c' : Nat) : Prop := c' ≤ 2 * cap ∨ c' ≤ need ∨ c' ≤ 8

/-- `grow_amortized`'s precondition with no abort: `GrowPreT`, the bytes of `2 cap + len + additional + 8`
    elements below `2^63`, the alignment at most the size, `len + additional` positive, `Fits`. -/
def GrowPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  GrowPreT env (regs .x13).toNat (regs .x14).toNat regs m ∧
    (2 * (m.getMem (rvCapAt (regs .x10))).toNat + (regs .x11).toNat + (regs .x12).toNat + 8) * (regs .x14).toNat <
      2 ^ 63 ∧
    (regs .x13).toNat ≤ (regs .x14).toNat ∧ 0 < (regs .x11).toNat + (regs .x12).toNat ∧ Fits env gaBudget regs m

/-- `grow_amortized`'s postcondition with no abort: `GrowAmortizedPostT`, `Ok`, and the new capacity bounded. -/
def GrowPostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  GrowAmortizedPostT env regs m r' m' ∧ r' .x10 = BitVec.ofNat 64 Layouts.ResultUnitTryReserve.Ok.tag ∧
    CapBound (m.getMem (rvCapAt (regs .x10))).toNat ((regs .x11).toNat + (regs .x12).toNat)
      (m'.getMem (rvCapAt (regs .x10))).toNat

/-- **`grow_amortized` with no abort.** -/
def GrowAmortizedSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (GrowPreB env) (GrowPostB env) GrowOut

/-- The new block's bytes: with the alignment below `2^63`, and within the budget. -/
theorem nc_bytes {c l d nc s a : Nat} (h4 : CapBound c (l + d) nc) (hb : (2 * c + l + d + 8) * s < 2 ^ 63)
    (ha : a ≤ s) (hp : 0 < l + d) : nc * s + a ≤ 2 ^ 63 ∧ nc * s ≤ (2 * c + l + d + 8) * s := by
  have h1 : nc + 1 ≤ 2 * c + l + d + 8 := by unfold CapBound at h4; omega
  have h2 := Nat.mul_le_mul_right s h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  exact ⟨by omega, by omega⟩

/-- `GrowPreB` at the heap end `hE = NEXT + gaBudget`: the header `Owned` (below `NEXT` or above the stack
    pointer), so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (GrowPreB env) ret top regs m) (hle : (env.next m).toNat + gaBudget regs m = hE.toNat) :
    GrowPreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hg, hr⟩, hb, ha, hp, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hg, Runtime.WinB.RawVecT.lower hr ?_ hn hge⟩, hb, ha, hp, ?_⟩
  · rcases hg.1.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

-- `GrowAmortizedT.after`'s proof with the budget's two goals exceeds the default heartbeats.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **From the choice of the new capacity `nc` to the return.** -/
theorem after (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {nfg : Nat}
    (hfg : FinishGrowSpecB env p L.finishGrow.idx nfg) {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (GrowPostB env) GrowOut ret top regs m r' m' →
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
        (Env.Owned.not_static (n := 16) hown hnx (by omega) hin8), ⟨fun _ => ?_, ?_⟩, rfl, ?_⟩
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
  -- `Err`: not reached, `finish_grow` returns `Ok`
  all_goals exact absurd (hret1_19.trans rfl) hc

set_option rv_sym.heap true in
/-- **`grow_amortized` with no abort**, with 48 bytes of stack beyond `finish_grow`'s. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {nfg : Nat}
    (hfg : FinishGrowSpecB env p L.finishGrow.idx nfg) : GrowAmortizedSpecB env p i (48 + nfg) := by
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
      refine after (nc := _) hp hL hfg hk hpre_3 hpre_4 hpre_5
        ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, hpre_11, hpre_12⟩ hpre_13 hpre_14 hpre_15 hpre_22 hpre_2 hpre_21
        ?_ ?_ ?_ ?_ hbd hpre_18 hpre_19 hft _ rfl rfl rfl rfl rfl rfl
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

/-- **`grow_amortized`'s heap use**: `NEXT` at most `gaBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : GrowAmortizedSpecB env p i need)
    (hl : ∀ hE, GrowAmortizedSpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (GrowPreB env)
      (fun regs m r' m' => GrowPostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + gaBudget regs m)
      GrowOut :=
  HoldsT.within (Pre := GrowPreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Runtime.GrowAmortizedB

/-- info: 'Rv64mc.Proof.Runtime.GrowAmortizedB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.GrowAmortizedB.total
