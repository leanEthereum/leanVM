/-
  Rv64mc.Proof.Whir.RingCoefficientsW.Frobs

  `RingCoefficientsT.frobs` with values: each pass of the powers' loop reads power `t` (`w[t]`, `getElem_frobsPart`),
  calls `frobenius_8` through its value contract (`RingTargetW.frobVal`) and stores the image in place
  (`frobsPart_set`); the coefficients' buffer, apart from the powers' block (`Sep`), and `Ins` are kept. After the
  last power the passes' head holds `cacc f g (9 - k)` (`cacc_succ`), or the exit the whole coefficients.

  ## Main results

  * `elist_store2`, `frobsW`
-/

import Rv64mc.Proof.Whir.RingCoefficientsW.Inv

namespace Rv64mc.Proof.Whir.RingCoefficientsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Whir.RingCoefficientsT (OInv MInv FInv FinInv Mem CV PW call_ok heap_ok)
open Rv64mc.Proof.Whir.RingTargetW (elist_call elist_store frobVal frobQ)
open Rv64mc.Gen.Verifier.RingSwitch.RingCoefficients (Link tmpl)

/-- **A buffer across a store outside it.** -/
theorem elist_store2 {M : MachineState} {a b v : Word} {es : List (Word × Word)} (h : EListAt M a es)
    (hb : b.toNat < a.toNat ∨ a.toNat + 16 * es.length ≤ b.toNat) : EListAt (M.setMem b v) a es :=
  h.keep (Keeps.setMem fun hc => by unfold InRange at hc; simp only [Layouts.E.byteSize] at hc; omega)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

-- Raised: `RingCoefficientsT.frobs`'s run with the values' bookkeeping added exceeds the default budget.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The powers' loop with values**, from its head: power `g.len - j` raised in place, then back to the head, or on
    to the passes' head (one pass fewer) or the exit. -/
theorem frobsW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 144 + needF ≤ need)
    (hfr : Frobenius8T.specT env p L.frobenius8.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q : Word} {k : Nat} (hn16 : 16 * (regs .x13).toNat < 2 ^ 32) {f g : List E} (hfl : f.length = 8)
    (hgn : g.length = (regs .x13).toNat) (hfm : (regs .x11).toNat + 128 ≤ (env.next m).toNat)
    (hgm : (regs .x12).toNat + 16 * (regs .x13).toNat ≤ (env.next m).toNat)
    (hfin : ∀ R M, FinInvW env ret top regs m f g R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, 2 ≤ k → OInvW env ret top regs m f g q (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, FInvW env ret top regs m f g q k j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (FInvW env ret top regs m f g q k) fun j R M hIW ih => ?_
  obtain ⟨hI, hIn, hS, hco, hpw⟩ := hIW
  have hlay := env.layout
  obtain ⟨-, -, -, -, h22, h23, h25, -, hk1, hk8, h480, h504, hP, hM, hB, hj1, hjn, h8⟩ := id hI
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hP.resolve_left (by omega)
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := id hB
  have hnM := hM.1.2.1
  have hnx := hM.next_le
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  -- the power read, hidden from the executor
  have hwl : (cacc f g (8 - k)).2.length = (regs .x13).toNat := by rw [length_cacc2, hgn]
  have ht : (regs .x13).toNat - j < (cacc f g (8 - k)).2.length := by omega
  have hpl : ((frobsPart (cacc f g (8 - k)).2 ((regs .x13).toNat - j)).map Model.limbs).length =
      (regs .x13).toNat := by rw [List.length_map, length_frobsPart, hwl]
  have hv0 : M.getMem (R .x8) = (Model.limbs ((cacc f g (8 - k)).2[(regs .x13).toNat - j]'ht)).1 := by
    rw [Runtime.EBufW.get0 hpw (k := (regs .x13).toNat - j) (by rw [hpl]; omega) (by omega), List.getElem_map,
      getElem_frobsPart]
  have hv1 : M.getMem (R .x8 + 8#64) = (Model.limbs ((cacc f g (8 - k)).2[(regs .x13).toNat - j]'ht)).2 := by
    rw [Runtime.EBufW.get1 hpw (k := (regs .x13).toNat - j) (by rw [hpl]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega), List.getElem_map, getElem_frobsPart]
  have hX : True → _ := fun _ => And.intro hIn (And.intro hS (And.intro hco (And.intro hpw (And.intro hv0 hv1))))
  clear hIn hS hco hpw hv0 hv1
  rv_introT hI
  rv_symT hp stop [152, 96, 172] through [92] with [hL, hlim] using [frobVal hfr]
  all_goals
    obtain ⟨hM1, hB1, hP1, rd1⟩ := call_ok hlim hM hB hP hret1_14 keep1_1 hret1_17 hret1_15
    have hn1 := hret1_14.1
    have e8 : (R .x8 + 8#64).toNat = (R .x8).toNat + 8 := toNat_add_ofNat (by omega)
    obtain ⟨hM2, hB2, hP2, hn2, rd2⟩ := heap_ok (a := R .x8) hlim hM1 hB1 hP1 (by omega) (by omega) (r1 .x10)
    obtain ⟨hM3, hB3, hP3, hn3, rd3⟩ := heap_ok (a := R .x8 + 8#64) hlim hM2 hB2 hP2 (by omega)
      (by rw [hn2]; omega) (r1 .x11)
    have r : ∀ c : Word, ∀ d, c.toNat + d = 2 ^ 64 → d ≤ 144 →
        ((m1.setMem (R .x8) (r1 .x10)).setMem (R .x8 + 8#64) (r1 .x11)).getMem (top + c) = M.getMem (top + c) :=
      fun c d hc' hd => by
        have e : (top + c).toNat = top.toNat - d := by rw [BitVec.toNat_add]; omega
        rw [rd3 c (by omega), rd2 c (by omega), rd1 c (by omega)]
    obtain ⟨hIn, hS, hco, hpw, hv0, hv1⟩ := hX trivial
    have e1 := frobQ hret1_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at e1
    rw [hv0, hv1, Prod.mk.eta, Model.ofLimbsW_limbs, show (1#64 : Word).toNat = 1 from rfl] at e1
    have hcp : cptr top ((m1.setMem (R .x8) (r1 .x10)).setMem (R .x8 + 8#64) (r1 .x11)) = cptr top M :=
      r _ 120 rfl (by omega)
    have hcap : ((m1.setMem (R .x8) (r1 .x10)).setMem (R .x8 + 8#64) (r1 .x11)).getMem
        (top + 18446744073709551488#64) = M.getMem (top + 18446744073709551488#64) := r _ 128 rfl (by omega)
    have hcl : ((cacc f g (9 - k)).1.map Model.limbs).length = (9 - k) * (regs .x13).toNat := by
      rw [List.length_map, length_cacc1 f g _ (by omega), hgn]
    have hS' : (cptr top M).toNat + 16 * (M.getMem (top + 18446744073709551488#64)).toNat ≤ q.toNat ∨
        q.toNat + 16 * (regs .x13).toNat ≤ (cptr top M).toNat := hS.resolve_left (by omega)
    have hco3 : EListAt ((m1.setMem (R .x8) (r1 .x10)).setMem (R .x8 + 8#64) (r1 .x11))
        (cptr top ((m1.setMem (R .x8) (r1 .x10)).setMem (R .x8 + 8#64) (r1 .x11)))
        ((cacc f g (9 - k)).1.map Model.limbs) := by
      rw [hcp]
      refine elist_store2 (elist_store2 (elist_call hco hret1_14 hnM (by rw [hcl]; unfold cptr; omega)) ?_) ?_
      · rw [hcl]; unfold cptr at hS' ⊢; omega
      · rw [hcl, e8]; unfold cptr at hS' ⊢; omega
    have hpw3 : EListAt ((m1.setMem (R .x8) (r1 .x10)).setMem (R .x8 + 8#64) (r1 .x11)) q
        ((frobsPart (cacc f g (8 - k)).2 ((regs .x13).toNat - j + 1)).map Model.limbs) := by
      have := Runtime.EBufW.store (elist_call hpw hret1_14 hnM (by rw [hpl]; omega)) (i := (regs .x13).toNat - j)
        (by rw [hpl]; omega) (r1 .x10, r1 .x11) (b0 := R .x8) (b1 := R .x8 + 8#64) (by omega) (by omega)
      have hlist : ((frobsPart (cacc f g (8 - k)).2 ((regs .x13).toNat - j)).map Model.limbs).set
          ((regs .x13).toNat - j) (r1 .x10, r1 .x11) =
          (frobsPart (cacc f g (8 - k)).2 ((regs .x13).toNat - j + 1)).map Model.limbs := by
        rw [e1.1, e1.2, Prod.mk.eta, ← List.map_set, frobsPart_set _ ht]
      rw [hlist] at this; exact this
    have hIn3 : Ins regs f g ((m1.setMem (R .x8) (r1 .x10)).setMem (R .x8 + 8#64) (r1 .x11)) :=
      ins_store (ins_store (ins_call hIn hret1_14 hnM hfl hgn (by omega) (by omega)) hfl hgn (by omega) (by omega))
        hfl hgn (by omega) (by omega)
    have hS3 : Sep top (regs .x13).toNat q ((m1.setMem (R .x8) (r1 .x10)).setMem (R .x8 + 8#64) (r1 .x11)) := by
      unfold Sep; rw [hcp, hcap]; exact .inr hS'
    have hY : True → _ := fun _ => And.intro hco3 (And.intro hpw3 (And.intro hIn3 hS3))
    clear hco3 hpw3 hIn3 hS3 hIn hS hco hpw hv0 hv1 e1 hcl hS' hcp hcap
  -- back to the head
  · have hj2 : 2 ≤ j := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; omega))
    obtain ⟨hco3, hpw3, hIn3, hS3⟩ := hY trivial
    refine ih (j - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, h22, h23, h25, rfl, hk1, hk8, ?_, ?_, hP3, hM3, hB3,
      by omega, by omega, ?_⟩, hIn3, hS3, hco3, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [r _ 136 rfl (by omega)]; exact h480
    · rw [r _ 112 rfl (by omega)]; exact h504
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [show (regs .x13).toNat - (j - 1) = (regs .x13).toNat - j + 1 by omega]; exact hpw3
  -- the last pass: the exit
  · have h := congrArg BitVec.toNat hc
    rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat] at h
    have hk : k = 1 := by omega
    subst hk
    obtain ⟨hco3, -, -, -⟩ := hY trivial
    refine hfin _ _ ⟨⟨rfl, ?_, ?_, hM3, hB3⟩, ?_⟩
    · rw [r _ 136 rfl (by omega)]; exact h480
    · rw [r _ 112 rfl (by omega), h504]
    · rw [coeffs_eq g hfl]; exact hco3
  -- the passes' head, one pass fewer
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat]; omega))
    have hj : j = 1 := by
      have := congrArg BitVec.toNat hc_1; rw [toNat_add_ofNat (by omega)] at this; omega
    subst hj
    obtain ⟨hco3, hpw3, hIn3, hS3⟩ := hY trivial
    have h9k : 8 - (k - 1) = 8 - k + 1 := by omega
    refine hloop _ _ hk2 ⟨⟨rfl, rfl, rfl, rfl, ?_, h23, h25, rfl, by omega, by omega, ?_, ?_, hP3, hM3, hB3⟩, hIn3,
      hS3, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [r 18446744073709551480#64 136 rfl (by omega)]; exact h480
    · rw [r 18446744073709551504#64 112 rfl (by omega), h504]
      congr 1; omega
    · rw [h9k, show 8 - k + 1 = 9 - k by omega]; exact hco3
    · rw [h9k, cacc_succ g (by omega), step, ← frobsPart_full, hwl, show (regs .x13).toNat = (regs .x13).toNat - 1 + 1
        by omega]
      exact hpw3

end Rv64mc.Proof.Whir.RingCoefficientsW
