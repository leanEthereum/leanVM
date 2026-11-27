/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidI

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6a9: after `merkle` (template steps 352 to 373,
  program counters 704 to 748): its `Err` to the exit, `alphas`' length and the queries' slice spilled at
  `sp + 0x130`, `sp + 0x18`, `sp + 0x10`, then with no query past the query loop (step 518, pc 1036, `QE`), else the
  three slices' ends spilled at `sp + 0x60`, `sp + 0x90`, `sp + 0x88` and the query loop's head (step 374, pc 748)
  at query `0` (`QL`).

  ## Main definitions

  * `QM`: what memory keeps through the query loop; `WK`: the opened rows; `QL`, `QE`

  ## Main results

  * `qs_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidH

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (SliceKT)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **What memory keeps through the query loop and to the level's end**: `NM`, `HS`, `OP`, `WS`, the queries'
    capacity at `sp + 0x30` not the niche, the queries' slice at `sp + 0x18`, `sp + 0x10` (`SliceN` of words),
    `alphas`' length at `sp + 0x130`. -/
def QM (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (X : MachineState) : Prop :=
  NM env ret top regs m lv X ∧ HS env top X ∧ OP env top X ∧ WS env top X ∧
    X.getMem (top + 18446744073709550960#64) ≠ 18446744073709551615#64 ∧
    InducedWeightT.SliceN env (X.getMem (top + 18446744073709550936#64)) (X.getMem (top + 18446744073709550928#64))
      8 ∧
    X.getMem (top + 18446744073709551216#64) = vecLen X (top + 18446744073709551296#64)

/-- **The opened rows** `merkle` returned: `n` 16-byte `(ptr, len)` slices at `w`, in a window, aligned and allocated
    unless none, each a `SliceKT`. -/
def WK (env : Env) (X : MachineState) (w : Word) (n : Nat) : Prop :=
  (n = 0 ∨ InWin env w (16 * n) ∧ w.toNat % 8 = 0 ∧ env.Live X w (16 * n)) ∧
    ∀ k < n, SliceKT env X (w + BitVec.ofNat 64 (16 * k))

/-- **The query loop's head** (step 374), at query `j`: the stack pointer, the niche `x19`, the rounds' pointer
    `x26` and length `x22`; the three cursors `x9` (queries), `x18` (rows), `x27` (weights) at element `j`, below the
    queries' count, at most the rows' and weights'; the three ends at `sp + 0x60`, `sp + 0x90`, `sp + 0x88`; `WK` of
    the rows; `QM`. -/
def QL (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  ∃ j nw : Nat, ∃ wp : Word,
    R .x2 = top + 18446744073709550912#64 ∧ R .x19 = 18446744073709551615#64 ∧
    R .x26 = vecPtr X (top + 18446744073709551344#64) ∧ R .x22 = vecLen X (top + 18446744073709551344#64) ∧
    R .x9 = X.getMem (top + 18446744073709550936#64) + BitVec.ofNat 64 (8 * j) ∧
    R .x18 = wp + BitVec.ofNat 64 (16 * j) ∧
    R .x27 = X.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j) ∧
    j < (X.getMem (top + 18446744073709550928#64)).toNat ∧ j ≤ nw ∧
    j ≤ (X.getMem (top + 18446744073709551504#64)).toNat ∧
    X.getMem (top + 18446744073709551008#64) = X.getMem (top + 18446744073709550936#64) +
      BitVec.ofNat 64 (8 * (X.getMem (top + 18446744073709550928#64)).toNat) ∧
    X.getMem (top + 18446744073709551056#64) = wp + BitVec.ofNat 64 (16 * nw) ∧
    X.getMem (top + 18446744073709551048#64) = X.getMem (top + 18446744073709551496#64) +
      BitVec.ofNat 64 (16 * (X.getMem (top + 18446744073709551504#64)).toNat) ∧
    WK env X wp nw ∧ QM env ret top regs m lv X

/-- **Past the query loop** (step 518): the stack pointer, the niche `x19`, `QM`. -/
def QE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x19 = 18446744073709551615#64 ∧ QM env ret top regs m lv X

/-- **`NM` across a store** into the frame below the slots at `top + c`, outside the words it reads. -/
theorem nm_st0 {env : Env} {ret top c v : Word} {regs : Reg → Word} {m M : MachineState} {lv : Nat}
    (h : NM env ret top regs m lv M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (h1 : 18446744073709550912 ≤ c.toNat)
    (h2 : c.toNat + 112 ≤ 18446744073709551616)
    (hc : c.toNat < 18446744073709551016 ∨ NX c.toNat ∨ 18446744073709551368 ≤ c.toNat) :
    NM env ret top regs m lv (M.setMem (top + c) v) ∧ env.next (M.setMem (top + c) v) = env.next M := by
  have hlay := env.layout
  have hn0 := h.lv.base.1.1.1
  have hnM := h.lv.base.1.1.2.1
  have e := fr_toNat (top := top) h1 (by omega)
  obtain ⟨b1, n1⟩ := base_slot (a := top + c) (v := v) h.lv.base hO0 hlim (le_trans hn0 hnM) (by omega)
    (by omega)
  refine ⟨nm_keep_m h b1 (by rw [n1]) (fun c' h1' h2' h3' => ?_) (glued_st_m h.lv (by omega)), n1⟩
  have e' := fr_toNat (top := top) (c := c') (by omega) (by omega)
  refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat fun hh => ?_)
  have hcc : c'.toNat = c.toNat := by omega
  rw [hcc] at h2' h1' h3'
  rcases hc with hc | hc | hc
  · omega
  · exact h3' hc
  · omega

/-- A shift left as a product. -/
theorem shl_m (x : Word) (k : Nat) : x <<< k = BitVec.ofNat 64 (2 ^ k * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mul_comm]

/-- `SliceKT` reads memory at its two words and through `NEXT`. -/
theorem sliceKT_keep {env : Env} {M X : MachineState} {s : Word} (h : SliceKT env M s)
    (k0 : X.getMem s = M.getMem s) (k8 : X.getMem (s + 8#64) = M.getMem (s + 8#64))
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : SliceKT env X s := by
  unfold SliceKT at h ⊢
  rw [k0, k8]
  exact h.imp_right fun ⟨hl, hw, ha⟩ => ⟨by unfold Env.Live at hl ⊢; omega, hw, ha⟩

set_option hygiene false in
/-- A frame word of the spilled memory, read through the stores. -/
local macro "rd" : tactic =>
  `(tactic| simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off, MachineState.getMem_setMem_eq])

set_option rv_sym.heap true in
/-- **The query loop's setup** (steps 352 to 373): `merkle`'s `Err` to the exit, the spills, no query past the
    loop, else the loop's head at query `0`. -/
theorem qs_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hql : ∀ R X, QL env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 748, ret, top⟩ :: rest, R, X⟩)
    (hqe : ∀ R X, QE env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N8 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 704, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h19, h26, h22, h27⟩, hq, hRd, hN, hS, hOP, hWS, hT30, hV⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h19
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hS (And.intro hOP (And.intro hWS (And.intro hT30 (And.intro hq hV))))))))))
  clear hN hRd h26 h22 h27 hS hOP hWS hT30 hq hV hB
  rv_symT hp stop [1250, 748, 1036] with [hlim]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hS, hOP, hWS, hT30, hq, hV⟩ := hX.down
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  · exact hexit _ _ ⟨rfl, hN.lv.base⟩
  all_goals
    obtain ⟨n1, x1⟩ := nm_st0 (c := 18446744073709551216#64) (v := R Reg.x27) hN hO0 hlim (by decide) (by decide)
      (.inr (.inl (by decide)))
    obtain ⟨n2, x2⟩ := nm_st0 (c := 18446744073709550936#64) (v := R Reg.x20) n1 hO0 hlim (by decide) (by decide)
      (.inl (by decide))
    obtain ⟨n3, x3⟩ := nm_st0 (c := 18446744073709550928#64) (v := R Reg.x23) n2 hO0 hlim (by decide) (by decide)
      (.inl (by decide))
    obtain ⟨-, -, cA, pA, lA⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
    obtain ⟨-, -, cR, pR, lR⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
    simp only [BitVec.reduceAdd] at cA pA lA cR pR lR
  · refine hqe _ _ ⟨rfl, rfl, n3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold HS at hS ⊢; rd; exact hS
    · unfold OP at hOP ⊢; rd; exact ownSlice_mono hOP (by rw [x3, x2, x1])
    · unfold WS at hWS ⊢; rd; exact hWS
    · rd; exact hT30
    · rd; exact hq
    · obtain ⟨-, -, -, -, lA'⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64
        (((M.setMem (top + 18446744073709551216#64) (R Reg.x27)).setMem (top + 18446744073709550936#64)
          (R Reg.x20)).setMem (top + 18446744073709550928#64) (R Reg.x23))
      simp only [BitVec.reduceAdd] at lA'
      rw [lA']; rd; rw [h27, lA]
  obtain ⟨n4, x4⟩ := nm_st0 (c := 18446744073709551008#64) (v := R Reg.x20 + R Reg.x23 <<< 3) n3 hO0 hlim
    (by decide) (by decide) (.inl (by decide))
  obtain ⟨n5, x5⟩ := nm_st0 (c := 18446744073709551056#64)
    (v := M.getMem (top + 18446744073709551408#64) + M.getMem (top + 18446744073709551416#64) <<< 4) n4 hO0 hlim
    (by decide) (by decide) (.inr (.inl (by decide)))
  obtain ⟨n6, x6⟩ := nm_st0 (c := 18446744073709551048#64)
    (v := M.getMem (top + 18446744073709551496#64) + M.getMem (top + 18446744073709551504#64) <<< 4) n5 hO0 hlim
    (by decide) (by decide) (.inr (.inl (by decide)))
  gen_mem
  have hxn : env.next X = env.next M := by rw [← hXe, x6, x5, x4, x3, x2, x1]
  obtain ⟨-, -, -, pR', lR'⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  obtain ⟨-, -, -, -, lA'⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  simp only [BitVec.reduceAdd] at pR' lR' lA'
  obtain ⟨hv, hk⟩ := hV hc_1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hk
  obtain ⟨-, -, -, pW, lW⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  simp only [BitVec.reduceAdd] at pW lW
  have hsl := sl_of_vecT (by omega) hv hnM
  have hlv : (vecLen M (top + 18446744073709551400#64)).toNat = 0 ∨ env.Live M
      (vecPtr M (top + 18446744073709551400#64)) (16 * (vecLen M (top + 18446744073709551400#64)).toNat) := by
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hv
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rcases hb with hb | ⟨-, hb, -⟩
    · exact .inl (by omega)
    · refine .inr ?_
      unfold Env.Live at hb ⊢
      have := Nat.mul_le_mul_left 16 hl
      omega
  rw [pW, lW] at hsl hlv
  have hw0 : ∀ a : Word, a.toNat + 8 ≤ (env.next M).toNat → X.getMem a = M.getMem a := fun a ha => by
    rw [← hXe]
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  have e0 : ∀ x : Word, x + BitVec.ofNat 64 (8 * 0) = x := fun x => by simp
  have e0' : ∀ x : Word, x + BitVec.ofNat 64 (16 * 0) = x := fun x => by simp
  have hlA : vecLen X (top + 18446744073709551296#64) = vecLen M (top + 18446744073709551296#64) := by
    rw [lA', lA, ← hXe]; rd
  refine hql _ _ ⟨0, (M.getMem (top + 18446744073709551416#64)).toNat, M.getMem (top + 18446744073709551408#64), rfl,
    rfl, h26.trans (by rw [pR', pR, ← hXe]; rd), h22.trans (by rw [lR', lR, ← hXe]; rd),
    by show R Reg.x20 = _; rw [← hXe]; rd; rw [e0], by show M.getMem (top + 18446744073709551408#64) = _; rw [e0'],
    by show M.getMem (top + 18446744073709551496#64) = _; rw [← hXe]; rd; rw [e0'], ?_, Nat.zero_le _,
    Nat.zero_le _, ?_, ?_, ?_, ⟨?_, fun k hk' => ?_⟩, by rw [← hXe]; exact n6, ?_, ?_, ?_, ?_, ?_,
    by rw [hlA, ← hXe]; rd; rw [h27, lA]⟩
  all_goals rw [← hXe]
  all_goals try rd
  · exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  · rw [shl_m]; rfl
  · rw [shl_m]; rfl
  · rw [shl_m]; rfl
  · rcases hlv with h | hlv
    · exact .inl h
    rcases hsl with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨h1, h2, by unfold Env.Live at hlv ⊢; rw [x6, x5, x4, x3, x2, x1]; exact hlv⟩
  · rw [hXe]
    have hlay := env.layout
    rcases hlv with h | hlv
    · omega
    rcases hsl with h | ⟨h1, -⟩
    · omega
    unfold Env.Live at hlv
    unfold InWin at h1
    have es : (M.getMem (top + 18446744073709551408#64) + BitVec.ofNat 64 (16 * k)).toNat =
        (M.getMem (top + 18446744073709551408#64)).toNat + 16 * k := toNat_add_ofNat (by omega)
    have es8 : (M.getMem (top + 18446744073709551408#64) + BitVec.ofNat 64 (16 * k) + 8#64).toNat =
        (M.getMem (top + 18446744073709551408#64)).toNat + 16 * k + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), es]
    exact sliceKT_keep (hk k hk') (hw0 _ (by omega)) (hw0 _ (by omega)) (by rw [hxn])
  · unfold HS at hS ⊢; rd; exact hS
  · unfold OP at hOP ⊢; rd; exact ownSlice_mono hOP (by rw [x6, x5, x4, x3, x2, x1])
  · unfold WS at hWS ⊢; rd; exact hWS
  · exact hT30
  · exact hq

end Rv64mc.Proof.Whir.VerifyWhirT
