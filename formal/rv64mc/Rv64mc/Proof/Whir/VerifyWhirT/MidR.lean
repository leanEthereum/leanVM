/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidR

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6b6: the row at level `0`, the inline `lanes_of`'s copy
  (template steps 456 to 494, program counters 912 to 990): an empty row's header moved to `sp + 0x228`, else the
  copy loop's setup (`cp_ok`), the copy loop (`cl_loop`: `Total.loop` on the words left; each word stored, with a
  high word `0`, into the block allocated in this iteration, `cl_step`), the header moved to `sp + 0x228` with the
  row's length (`ex_ok`, `hdr_copy`), to `fold_row`'s setup (`A5`).

  ## Main definitions

  * `LM`, `LL`, `LE`

  ## Main results

  * `hdr_copy`, `cnt_eq`, `cp_ok`, `cl_step`, `x15_step`, `x14_step`, `cl_loop`, `ex_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidQ

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word of the spilled memory, read through the stores. -/
local macro "rd" : tactic =>
  `(tactic| simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off, MachineState.getMem_setMem_eq])

/-- **The header copied** to `sp + 0x228` with a length `l` at most the capacity: a vector of `E`s there,
    allocated in this iteration unless it has no capacity, and `IT`. -/
theorem hdr_copy {env : Env} {ret top : Word} {regs : Reg → Word} {m X0 M X : MachineState} {l : Word}
    (hI : IT env ret top regs m X0 M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0)
    (hV : VecT env M (top + 18446744073709551400#64) 16)
    (hfr : vecCap M (top + 18446744073709551400#64) = 0#64 ∨
      (env.next X0).toNat ≤ (vecPtr M (top + 18446744073709551400#64)).toNat)
    (hl : l.toNat ≤ (vecCap M (top + 18446744073709551400#64)).toNat)
    {a b : Word} (ha : a = M.getMem (top + 18446744073709551400#64))
    (hb : b = M.getMem (top + 18446744073709551408#64))
    (hX : X = ((M.setMem (top + 18446744073709551464#64) a).setMem (top + 18446744073709551472#64) b).setMem
      (top + 18446744073709551480#64) l) :
    IT env ret top regs m X0 X ∧ VecT env X (top + 18446744073709551464#64) 16 ∧
      (vecCap X (top + 18446744073709551464#64) = 0#64 ∨
        (env.next X0).toNat ≤ (vecPtr X (top + 18446744073709551464#64)).toNat) := by
  have hlay := env.layout
  have I3 := it_st (c := 18446744073709551480#64) (v := l) (it_st (c := 18446744073709551472#64)
    (v := b) (it_st (c := 18446744073709551464#64) (v := a) hI hO0 hlim (by decide) (by decide)) hO0 hlim (by decide)
      (by decide)) hO0 hlim (by decide) (by decide)
  rw [← hX] at I3
  have hnx : env.next X = env.next M := by
    rw [hX]
    repeat (rw [Env.next_setMem_stack]; rotate_left; tn)
  obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551464#64 X
  simp only [BitVec.reduceAdd] at cM pM lM cX pX lX
  have ec : vecCap X (top + 18446744073709551464#64) = vecCap M (top + 18446744073709551400#64) := by
    rw [cX, cM, hX, ha]; rd
  have ep : vecPtr X (top + 18446744073709551464#64) = vecPtr M (top + 18446744073709551400#64) := by
    rw [pX, pM, hX, hb]; rd
  have el : vecLen X (top + 18446744073709551464#64) = l := by rw [lX, hX]; rd
  obtain ⟨-, ⟨-, -, hb, hc⟩, -⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq] at hc
  refine ⟨I3, hdr_vecT hlim htop (by tn) (by tn) (by tn) ?_ (by rw [ec]; exact hc) (by rw [el, ec]; exact hl),
    by rw [ec, ep]; exact hfr⟩
  rw [ec, ep]
  exact hb.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, by unfold Env.Live at h2 ⊢; rw [hnx]; exact h2, h3⟩


/-- The copy loop's count: `((n <<< 3) - 8) >>> 3 + 1 = n` for `0 < n < 2^60`, as the code computes it. -/
theorem cnt_eq (n : Word) (h0 : n ≠ 0#64) (h : 16 * n.toNat < 2 ^ 63) :
    0#64 + (n <<< 3 + 18446744073709551608#64) >>> 3 + 1#64 = n := by
  have hn : 0 < n.toNat := Nat.pos_of_ne_zero fun h' => h0 (BitVec.eq_of_toNat_eq (by rw [h']; rfl))
  have s3 : (n <<< 3).toNat = 8 * n.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have s8 : (n <<< 3 + 18446744073709551608#64).toNat = 8 * n.toNat - 8 := by
    rw [BitVec.toNat_add, s3, BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ushiftRight, s8, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_ofNat]
  omega

/-- What the copy loop keeps: `j` below the rows' and weights' counts, `QD` at `X0`, `IT`, the row's length `x23`
    below `2^59`, the header at `sp + 0x1e8` a vector of `E`s of capacity `x23` and length `0`, its buffer allocated
    in this iteration unless it has no capacity. -/
def LM (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv j nw : Nat) (wp : Word)
    (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  j < nw ∧ j < (X0.getMem (top + 18446744073709551504#64)).toNat ∧ QD env ret top regs m lv j nw wp X0 ∧
    IT env ret top regs m X0 X ∧ 16 * (R .x23).toNat < 2 ^ 63 ∧
    VecT env X (top + 18446744073709551400#64) 16 ∧ vecCap X (top + 18446744073709551400#64) = R .x23 ∧
    vecLen X (top + 18446744073709551400#64) = 0#64 ∧
    (vecCap X (top + 18446744073709551400#64) = 0#64 ∨
      (env.next X0).toNat ≤ (vecPtr X (top + 18446744073709551400#64)).toNat)

/-- **The copy loop's head** (step 472), `k` words left, at least one: the stack pointer, the cursors, the rounds,
    the row's length `x23` and its last word's address `x15` at the `k`-th word, its start less `8` in `x25`, the
    destination `x14` past the `n - k` elements copied, the final length in `x10`, `LM`. -/
def LL (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv j nw : Nat) (wp : Word)
    (X0 : MachineState) (k : Nat) (R : Reg → Word) (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧
    R .x9 = X0.getMem (top + 18446744073709550936#64) + BitVec.ofNat 64 (8 * j) ∧
    R .x18 = wp + BitVec.ofNat 64 (16 * j) ∧
    R .x27 = X0.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j) ∧
    R .x26 = vecPtr X0 (top + 18446744073709551344#64) ∧ R .x22 = vecLen X0 (top + 18446744073709551344#64) ∧
    R .x12 = vecPtr X0 (top + 18446744073709551344#64) ∧
    R .x23 = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) ∧ R .x10 = R .x23 ∧
    R .x25 = X0.getMem (wp + BitVec.ofNat 64 (16 * j)) + 18446744073709551608#64 ∧
    (R .x15).toNat + 8 = (X0.getMem (wp + BitVec.ofNat 64 (16 * j))).toNat + 8 * k ∧
    (R .x14).toNat + 16 * k = (vecPtr X (top + 18446744073709551400#64)).toNat + 8 + 16 * (R .x23).toNat ∧
    1 ≤ k ∧ k ≤ (R .x23).toNat ∧
    InWin env (X0.getMem (wp + BitVec.ofNat 64 (16 * j))) (8 * (R .x23).toNat) ∧
    (X0.getMem (wp + BitVec.ofNat 64 (16 * j))).toNat % 8 = 0 ∧ LM env ret top regs m lv j nw wp X0 R X

/-- **Past the copy loop** (step 478): the stack pointer, the cursors, the rounds, the final length `x10 = x23`,
    `LM`. -/
def LE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv j nw : Nat) (wp : Word)
    (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧
    R .x9 = X0.getMem (top + 18446744073709550936#64) + BitVec.ofNat 64 (8 * j) ∧
    R .x18 = wp + BitVec.ofNat 64 (16 * j) ∧
    R .x27 = X0.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j) ∧
    R .x26 = vecPtr X0 (top + 18446744073709551344#64) ∧ R .x22 = vecLen X0 (top + 18446744073709551344#64) ∧
    R .x12 = vecPtr X0 (top + 18446744073709551344#64) ∧ R .x10 = R .x23 ∧ LM env ret top regs m lv j nw wp X0 R X

set_option rv_sym.heap true in
/-- **The copy's setup** (steps 456 to 471, or 483 to 494 for an empty row). -/
theorem cp_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : PreT env regs m) {lv j nw : Nat} {wp : Word}
    {X0 : MachineState}
    (hlp : ∀ R X, LL env ret top regs m lv j nw wp X0 (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 944, ret, top⟩ :: rest, R, X⟩)
    (hok : ∀ R X, A5 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 990, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, L2 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 912, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI, h63, hV, hcap, hlen, hfr⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  obtain ⟨-, -, -, pV, lV⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  simp only [BitVec.reduceAdd] at pV lV
  have hl0 : M.getMem (top + 18446744073709551416#64) = 0#64 := lV ▸ hlen
  have hR := And.intro h2 (And.intro h25 (And.intro h23 hl0))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h63 (And.intro hV (And.intro hcap (And.intro hlen hfr)))))))))))
  clear hD hI h26 h22 h9 h18 h27 h63 hV hcap hlen hfr
  rv_symT hp stop [944, 990] with [hlim]
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h63, hV, hcap, hlen, hfr⟩ := hX.down
    have hlay := env.layout
    have I1 := it_st (c := 18446744073709551088#64) (v := R .x8) hI hO0 hlim (by decide) (by decide)
    have k0 : ∀ c : Word, (c = 18446744073709551400#64 ∨ c = 18446744073709551408#64 ∨
        c = 18446744073709551416#64) →
        (M.setMem (top + 18446744073709551088#64) (R .x8)).getMem (top + c) = M.getMem (top + c) := by
      rintro c (rfl | rfl | rfl) <;> rd
    have hn1 : (env.next M).toNat ≤ (env.next (M.setMem (top + 18446744073709551088#64) (R .x8))).toNat := by
      rw [Env.next_setMem_stack (by tn)]
    have hV1 := vecT_of3 hV hn1 (k0 _ (.inl rfl)) (k0 _ (.inr (.inl rfl))) (k0 _ (.inr (.inr rfl)))
    obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
    obtain ⟨-, -, cM1, pM1, lM1⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64
      (M.setMem (top + 18446744073709551088#64) (R .x8))
    simp only [BitVec.reduceAdd] at cM pM lM cM1 pM1 lM1
    have ec : vecCap (M.setMem (top + 18446744073709551088#64) (R .x8)) (top + 18446744073709551400#64) =
        vecCap M (top + 18446744073709551400#64) := by rw [cM1, cM, k0 _ (.inl rfl)]
    have ep : vecPtr (M.setMem (top + 18446744073709551088#64) (R .x8)) (top + 18446744073709551400#64) =
        vecPtr M (top + 18446744073709551400#64) := by rw [pM1, pM, k0 _ (.inr (.inl rfl))]
    have el : vecLen (M.setMem (top + 18446744073709551088#64) (R .x8)) (top + 18446744073709551400#64) =
        vecLen M (top + 18446744073709551400#64) := by rw [lM1, lM, k0 _ (.inr (.inr rfl))]
  · obtain ⟨I4, V4, F4⟩ := hdr_copy I1 hO0 hlim hW.top_le h16 hV1 (by rw [ec, ep]; exact hfr)
      (l := M.getMem (top + 18446744073709551416#64)) (by rw [hl0]; simp) (k0 _ (.inl rfl)).symm
      (k0 _ (.inr (.inl rfl))).symm rfl
    exact hok _ _ ⟨rfl, rfl, h9, h18, h27, h26, h22, h26, hjw, hjg, hD, I4, V4, F4⟩
  · obtain ⟨-, -, -, -, -, -, ⟨-, w2⟩, -⟩ := id hD
    have hn0 : (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat ≠ 0 := fun h =>
      hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    obtain ⟨-, hrw, hra⟩ := (w2 j hjw).resolve_left hn0
    have hrl := hrw.lt
    have hr0 : 0x10000000 ≤ (X0.getMem (wp + BitVec.ofNat 64 (16 * j))).toNat := by
      have := hW.nextAddr_ge; unfold InWin at hrw; omega
    rw [h23] at h63 hcap
    obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hV
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq, hcap] at hb
    obtain ⟨-, hbl, -⟩ := hb.resolve_left hn0
    unfold Env.Live at hbl
    rw [pM] at hbl
    have s3 : (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) <<< 3).toNat =
        8 * (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    refine hlp _ _ ⟨rfl, h9, h18, h27, h26, h22, h26, rfl, ?_, rfl, ?_, ?_, Nat.pos_of_ne_zero hn0, Nat.le_refl _,
      hrw, hra, hjw, hjg, hD, I1, h63, hV1, by rw [ec]; exact hcap, by rw [el]; exact hlen,
      by rw [ec, ep]; exact hfr⟩
    · show _ = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)
      rw [hl0]; exact cnt_eq _ hc h63
    · show (X0.getMem (wp + BitVec.ofNat 64 (16 * j)) + 18446744073709551608#64 +
        X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) <<< 3).toNat + 8 = _
      rw [BitVec.toNat_add, BitVec.toNat_add, s3, BitVec.toNat_ofNat]; omega
    · show (M.getMem (top + 18446744073709551408#64) + M.getMem (top + 18446744073709551416#64) <<< 4 +
        8#64).toNat + _ = _
      simp only [Tactic.rf]
      rw [ep, pM, hl0, show (0#64 : Word) <<< 4 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      have := hI.1.1.1.2.1
      omega

/-- **One word copied**: `LM` across the two stores of the element `n - k`, the header's pointer kept. -/
theorem cl_step {env : Env} {ret top : Word} {regs : Reg → Word} {m X0 M X : MachineState} {lv j nw k : Nat}
    {wp : Word} {R : Reg → Word} {v : Word} (hL : LL env ret top regs m lv j nw wp X0 k R M)
    (hO0 : OwnedT env m top (regs .x10)) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (hX : X = (M.setMem (R .x14 + 18446744073709551608#64) v).setMem (R .x14) 0#64) :
    LM env ret top regs m lv j nw wp X0 R X ∧
      vecPtr X (top + 18446744073709551400#64) = vecPtr M (top + 18446744073709551400#64) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h14, hk1, hkn, -, -, hjw, hjg, hD, hI, h63, hV, hcap, hlen, hfr⟩ := hL
  have hlay := env.layout
  have hn0' : (R .x23).toNat ≠ 0 := by omega
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := id hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq, hcap] at hb
  obtain ⟨hp0, hbl, -⟩ := hb.resolve_left hn0'
  unfold Env.Live at hbl
  have hfr' : (env.next X0).toNat ≤ (vecPtr M (top + 18446744073709551400#64)).toNat := by
    rcases hfr with h | h
    · rw [hcap] at h; exact absurd (by rw [h]; rfl) hn0'
    · exact h
  have hnM := hI.1.1.1.2.1
  have ed : (R .x14 + 18446744073709551608#64).toNat =
      (vecPtr M (top + 18446744073709551400#64)).toNat + 16 * ((R .x23).toNat - k) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn1 : env.next (M.setMem (R .x14 + 18446744073709551608#64) v) = env.next M :=
    Tactic.next_setMem (Tactic.ne_of_toNat (by omega))
  have I2 := it_heap (a := R .x14) (v := 0#64) (it_heap (a := R .x14 + 18446744073709551608#64)
    (v := v) hI hO0 hlim (by omega) (by omega)) hO0 hlim (by omega) (by rw [hn1]; omega)
  rw [← hX] at I2
  have hnx : env.next X = env.next M := by
    rw [hX, Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), hn1]
  have kh : ∀ c : Word, 18446744073709550912 ≤ c.toNat → X.getMem (top + c) = M.getMem (top + c) := by
    intro c hc'
    have e := fr_toNat' (top := top) hc' (by omega)
    rw [hX, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 X
  simp only [BitVec.reduceAdd] at cM pM lM cX pX lX
  have ec : vecCap X (top + 18446744073709551400#64) = vecCap M (top + 18446744073709551400#64) := by
    rw [cX, cM, kh _ (by decide)]
  have ep : vecPtr X (top + 18446744073709551400#64) = vecPtr M (top + 18446744073709551400#64) := by
    rw [pX, pM, kh _ (by decide)]
  have el : vecLen X (top + 18446744073709551400#64) = vecLen M (top + 18446744073709551400#64) := by
    rw [lX, lM, kh _ (by decide)]
  exact ⟨⟨hjw, hjg, hD, I2, h63, vecT_of3 hV (by rw [hnx]) (kh _ (by decide)) (kh _ (by decide))
    (kh _ (by decide)), by rw [ec]; exact hcap, by rw [el]; exact hlen, by rw [ec, ep]; exact hfr⟩, ep⟩

/-- The source cursor moved back one word. -/
theorem x15_step {x r : Word} {k : Nat} (h : x.toNat + 8 = r.toNat + 8 * k) (hr : 8 ≤ r.toNat) (hk : 2 ≤ k) :
    (x + 18446744073709551608#64).toNat + 8 = r.toNat + 8 * (k - 1) := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The destination cursor moved on one element. -/
theorem x14_step {x p : Word} {k n : Nat} (h : x.toNat + 16 * k = p.toNat + 8 + 16 * n)
    (hb : p.toNat + 16 * n + 8 < 2 ^ 64) (hk : 1 ≤ k) :
    (x + 16#64).toNat + 16 * (k - 1) = p.toNat + 8 + 16 * n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

set_option rv_sym.heap true in
/-- **The copy loop** (steps 472 to 477): one word copied, then back to the head or past the loop. -/
theorem cl_loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : PreT env regs m) {lv j nw : Nat} {wp : Word}
    {X0 : MachineState}
    (hfin : ∀ R X, LE env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 956, ret, top⟩ :: rest, R, X⟩) :
    ∀ k R X, LL env ret top regs m lv j nw wp X0 k R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 944, ret, top⟩ :: rest, R, X⟩ := by
  refine Total.loop (I := rvIsa) (LL env ret top regs m lv j nw wp X0) fun k R M hL ih => ?_
  have hL0 := PLift.up hL
  obtain ⟨h2, h9, h18, h27, h26, h22, h12, h23, h10, h25, h15, h14, hk1, hkn, hrw, hra, hjw, hjg, hD, hI, h63, hV,
    hcap, hlen, hfr⟩ := hL
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hrl := hrw.lt
  have hr0 : 0x10000000 ≤ (X0.getMem (wp + BitVec.ofNat 64 (16 * j))).toNat := by
    have := hW.nextAddr_ge; unfold InWin at hrw; omega
  have hn0' : (R .x23).toNat ≠ 0 := by omega
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := id hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq, hcap] at hb
  obtain ⟨hp0, hbl, hpa⟩ := hb.resolve_left hn0'
  unfold Env.Live at hbl
  have hpw : InWin env (vecPtr M (top + 18446744073709551400#64)) (16 * (R .x23).toNat) :=
    .inl ⟨hp0, by omega⟩
  have hfr' : (env.next X0).toNat ≤ (vecPtr M (top + 18446744073709551400#64)).toNat := by
    rcases hfr with h | h
    · rw [hcap] at h; exact absurd (by rw [h]; rfl) hn0'
    · exact h
  -- the source word and the two destination words
  have es : (R .x15).toNat = (X0.getMem (wp + BitVec.ofNat 64 (16 * j))).toNat + 8 * (k - 1) := by omega
  have ed : (R .x14 + 18446744073709551608#64).toNat =
      (vecPtr M (top + 18446744073709551400#64)).toNat + 16 * ((R .x23).toNat - k) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have Ls := (hrw.sub (x := R .x15) (w := 8) (by omega) (by omega)).inWindow hW
  have Ld := (hpw.sub (x := R .x14 + 18446744073709551608#64) (w := 8) (by omega) (by omega)).inWindow hW
  have Ld8 := (hpw.sub (x := R .x14) (w := 8) (by omega) (by omega)).inWindow hW
  have hR := And.intro h2 (And.intro h25 h12)
  rv_introT hR
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h63 (And.intro hV (And.intro hcap (And.intro hlen hfr)))))))))))
  clear hD hI h26 h22 h9 h18 h27 h63 hV hcap hlen hfr
  rv_symT hp stop [944, 956] with [hlim]
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h63, hV, hcap, hlen, hfr⟩ := hX.down
    gen_mem
    obtain ⟨LM', ep⟩ := cl_step hL0.down hO0 hlim hXe.symm
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (by
      rw [show R .x15 = X0.getMem (wp + BitVec.ofNat 64 (16 * j)) from BitVec.eq_of_toNat_eq (by omega)])
    refine ih (k - 1) _ _ (by omega) ⟨rfl, h9, h18, h27, h26, h22, rfl, h23, h10, rfl, ?_, ?_, ?_, ?_, hrw, hra,
      LM'⟩
    all_goals try simp only [Tactic.rf]
    · exact x15_step h15 (by omega) hk2
    · rw [ep]; exact x14_step h14 (by omega) hk1
    · omega
    · omega
  · exact hfin _ _ ⟨rfl, h9, h18, h27, h26, h22, rfl, h10, LM'⟩

set_option rv_sym.heap true in
/-- **Past the copy loop** (steps 478 to 494): the reloads, the header moved to `sp + 0x228`. -/
theorem ex_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : PreT env regs m) {lv j nw : Nat} {wp : Word}
    {X0 : MachineState}
    (hok : ∀ R X, A5 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 990, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, LE env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 956, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨h2, h9, h18, h27, h26, h22, h12, h10, hjw, hjg, hD, hI, h63, hV, hcap, hlen, hfr⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hR := And.intro h2 (And.intro h12 h10)
  rv_introT hR
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro hV (And.intro hcap hfr)))))))))
  clear hD hI h26 h22 h9 h18 h27 hV hcap hfr
  rv_symT hp stop [990] with [hlim]
  obtain ⟨hD, hI, h26, h22, h9, h18, h27, hV, hcap, hfr⟩ := hX.down
  obtain ⟨I4, V4, F4⟩ := hdr_copy hI hO0 hlim hW.top_le h16 hV hfr (l := R .x23) (by rw [hcap]) rfl rfl rfl
  exact hok _ _ ⟨rfl, rfl, h9, h18, h27, h26, h22, rfl, hjw, hjg, hD, I4, V4, F4⟩

end Rv64mc.Proof.Whir.VerifyWhirT
