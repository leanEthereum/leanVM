/-
  Rv64mc.Proof.Whir.RingCoefficientsW.Prods

  `RingCoefficientsT.prods` with values: each pass of the products' loop reads power `t`, multiplies it by `f_p`
  (`x20`, `x21`) through `E::mul`'s total contract and pushes the product after the coefficients
  (`prodsPart_succ`); the powers' block, apart from the coefficients' buffer (`Sep`), and `Ins` are kept. After the
  last product the coefficients are `cacc f g (9 - k)`'s (`cacc_succ`, `prodsPart_full`), the powers' loop starting
  with none raised (`frobsPart_zero`).

  ## Main results

  * `prodsW`
-/

import Rv64mc.Proof.Whir.RingCoefficientsW.Frobs

namespace Rv64mc.Proof.Whir.RingCoefficientsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Whir.RingCoefficientsT (OInv MInv FInv FinInv Mem CV PW call_ok heap_ok len_ok)
open Rv64mc.Proof.Whir.RingTargetW (elist_call elist_store)
open Rv64mc.Gen.Verifier.RingSwitch.RingCoefficients (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

-- Raised: `RingCoefficientsT.prods`'s run with the values' bookkeeping added needs more than half of this, even with
-- both exits left out.
set_option maxHeartbeats 800000 in
set_option rv_sym.heap true in
/-- **The products' loop with values**, from its head: `f_p * w[t]` pushed after the coefficients, then back to the
    head, or the length stored and on to the powers' loop. -/
theorem prodsW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needU : Nat} (hnU : 144 + needU ≤ need) (hmul : Field.EMulT.specT env p L.mul.idx needU)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q : Word} {k : Nat} (hn16 : 16 * (regs .x13).toNat < 2 ^ 32) {f g : List E} (hfl : f.length = 8)
    (hgn : g.length = (regs .x13).toNat) (hfm : (regs .x11).toNat + 128 ≤ (env.next m).toNat)
    (hgm : (regs .x12).toNat + 16 * (regs .x13).toNat ≤ (env.next m).toNat)
    (hfr : ∀ j R M, FInvW env ret top regs m f g q k j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, MInvW env ret top regs m f g q k j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (MInvW env ret top regs m f g q k) fun j R M hIW ih => ?_
  obtain ⟨hI, hIn, hS, h20, h21, hco, hpw⟩ := hIW
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, h22, h23, h25, -, hk1, hk8, h480, h504, hP, hM, hB⟩, h27, hj1, hjn, h24, h8, hroom⟩ := id hI
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hP.resolve_left (by omega)
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := id hB
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  -- the power read, hidden from the executor
  have hwl : (cacc f g (8 - k)).2.length = (regs .x13).toNat := by rw [length_cacc2, hgn]
  have ht : (regs .x13).toNat - j < (cacc f g (8 - k)).2.length := by omega
  have hpl : ((cacc f g (8 - k)).2.map Model.limbs).length = (regs .x13).toNat := by rw [List.length_map, hwl]
  have e24 : (R .x24 + 18446744073709551608#64).toNat = (R .x24).toNat - 8 := by tn
  have hv0 : M.getMem (R .x24 + 18446744073709551608#64) =
      (Model.limbs ((cacc f g (8 - k)).2[(regs .x13).toNat - j]'ht)).1 := by
    rw [Runtime.EBufW.get0 hpw (k := (regs .x13).toNat - j) (by rw [hpl]; omega) (by rw [e24]; omega),
      List.getElem_map]
  have hv1 : M.getMem (R .x24) = (Model.limbs ((cacc f g (8 - k)).2[(regs .x13).toNat - j]'ht)).2 := by
    rw [Runtime.EBufW.get1 hpw (k := (regs .x13).toNat - j) (by rw [hpl]; omega) (by omega), List.getElem_map]
  have hX : True → _ := fun _ => And.intro hIn (And.intro hS (And.intro hco (And.intro hpw (And.intro hv0
    (And.intro hv1 (And.intro h20 h21))))))
  clear hIn hS hco hpw hv0 hv1 h20 h21
  rv_introT hI
  have hrn : (regs .x13).toNat ≤ (9 - k) * (regs .x13).toNat := Nat.le_mul_of_pos_left _ (by omega)
  rv_symT hp stop [126, 152] with [hL, hlim] using [hmul]
  all_goals
    have hhe := hW.heapEnd_le
    have e8 : (R .x8 + 18446744073709551608#64).toNat = (R .x8).toNat - 8 := by tn
  all_goals
    obtain ⟨hIn, hS, hco, hpw, hv0, hv1, h20, h21⟩ := hX trivial
    have hval : (r1 .x10, r1 .x11) =
        Model.limbs (f.getD (8 - k) 0 * (cacc f g (8 - k)).2[(regs .x13).toNat - j]'ht) := by
      rw [hret1_16, hret1_17, Prod.mk.eta, h20, h21, hv0, hv1, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq]
    rw [← hret1_16, ← hret1_17]
    obtain ⟨hM1, hB1, hP1, rd1⟩ := call_ok hlim hM hB hP hret1_14 keep1_1 hret1_18 hret1_15
    have hn1 := hret1_14.1
    have g496 := rd1 18446744073709551496#64 (by tn)
    obtain ⟨hM2, hB2, hP2, hn2, rd2⟩ := heap_ok (a := R .x8 + 18446744073709551608#64) hlim hM1 hB1 hP1
      (by rw [e8]; omega) (by rw [e8]; omega) (r1 .x10)
    obtain ⟨hM3, hB3, hP3, hn3, rd3⟩ := heap_ok (a := R .x8) hlim hM2 hB2 hP2 (by omega)
      (by rw [hn2]; omega) (r1 .x11)
    have r : ∀ c : Word, ∀ d, c.toNat + d = 2 ^ 64 → d ≤ 144 →
        ((m1.setMem (R .x8 + 18446744073709551608#64) (r1 .x10)).setMem (R .x8) (r1 .x11)).getMem (top + c) =
          M.getMem (top + c) :=
      fun c d hc' hd => by
        have e : (top + c).toNat = top.toNat - d := by rw [BitVec.toNat_add]; omega
        rw [rd3 c (by omega), rd2 c (by omega), rd1 c (by omega)]
    have hcp : cptr top ((m1.setMem (R .x8 + 18446744073709551608#64) (r1 .x10)).setMem (R .x8) (r1 .x11)) =
        cptr top M := r _ 120 rfl (by omega)
    have hcap : ((m1.setMem (R .x8 + 18446744073709551608#64) (r1 .x10)).setMem (R .x8) (r1 .x11)).getMem
        (top + 18446744073709551488#64) = M.getMem (top + 18446744073709551488#64) := r _ 128 rfl (by omega)
    have hcl : ((prodsPart (cacc f g (8 - k)) (f.getD (8 - k) 0) ((regs .x13).toNat - j)).map Model.limbs).length =
        (8 - k) * (regs .x13).toNat + ((regs .x13).toNat - j) := by
      rw [List.length_map, length_prodsPart _ _ (by omega), length_cacc1 f g _ (by omega), hgn]
    have hS' : (cptr top M).toNat + 16 * (M.getMem (top + 18446744073709551488#64)).toNat ≤ q.toNat ∨
        q.toNat + 16 * (regs .x13).toNat ≤ (cptr top M).toNat := hS.resolve_left (by omega)
    have e9 : (9 - k) * (regs .x13).toNat = (8 - k) * (regs .x13).toNat + (regs .x13).toNat := by
      rw [show 9 - k = (8 - k) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hco3 : EListAt ((m1.setMem (R .x8 + 18446744073709551608#64) (r1 .x10)).setMem (R .x8) (r1 .x11))
        (cptr top M) ((prodsPart (cacc f g (8 - k)) (f.getD (8 - k) 0) ((regs .x13).toNat - j + 1)).map
          Model.limbs) := by
      have := Runtime.EBufW.push (elist_call hco hret1_14 hnM (by rw [hcl]; unfold cptr; omega)) (r1 .x10, r1 .x11)
        (b0 := R .x8 + 18446744073709551608#64) (b1 := R .x8) (by rw [e8, hcl]; unfold cptr; omega)
        (by rw [hcl]; unfold cptr; omega) (by rw [hcl]; unfold cptr; omega)
      have hlist : (prodsPart (cacc f g (8 - k)) (f.getD (8 - k) 0) ((regs .x13).toNat - j)).map Model.limbs ++
          [(r1 .x10, r1 .x11)] =
          (prodsPart (cacc f g (8 - k)) (f.getD (8 - k) 0) ((regs .x13).toNat - j + 1)).map Model.limbs := by
        rw [hval, prodsPart_succ _ _ ht, List.map_append, List.map_singleton]
      rw [hlist] at this; exact this
    have hpw3 : EListAt ((m1.setMem (R .x8 + 18446744073709551608#64) (r1 .x10)).setMem (R .x8) (r1 .x11)) q
        ((cacc f g (8 - k)).2.map Model.limbs) :=
      elist_store2 (elist_store2 (elist_call hpw hret1_14 hnM (by rw [hpl]; omega))
        (by rw [hpl, e8]; unfold cptr at hS'; omega)) (by rw [hpl]; unfold cptr at hS'; omega)
    have hIn3 : Ins regs f g ((m1.setMem (R .x8 + 18446744073709551608#64) (r1 .x10)).setMem (R .x8) (r1 .x11)) :=
      ins_store (ins_store (ins_call hIn hret1_14 hnM hfl hgn (by omega) (by omega)) hfl hgn
        (by rw [e8]; omega) (by rw [e8]; omega)) hfl hgn (by omega) (by omega)
    have hS3 : Sep top (regs .x13).toNat q
        ((m1.setMem (R .x8 + 18446744073709551608#64) (r1 .x10)).setMem (R .x8) (r1 .x11)) := by
      unfold Sep; rw [hcp, hcap]; exact .inr hS'
    have hY : True → _ := fun _ => And.intro hco3 (And.intro hpw3 (And.intro hIn3 (And.intro hS3
      (And.intro h20 (And.intro h21 hS')))))
    clear hco3 hpw3 hIn3 hS3 hIn hS hco hpw hv0 hv1 hval hcl hS' h20 h21
  -- back to the head
  · have hj2 : 2 ≤ j := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; omega))
    obtain ⟨hco3, hpw3, hIn3, hS3, h20, h21, -⟩ := hY trivial
    refine ih (j - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, h22, h23, h25, rfl, hk1, hk8, ?_, ?_, hP3, hM3, hB3⟩,
      h27, by omega, by omega, ?_, ?_, ?_⟩, hIn3, hS3, h20, h21, ?_, hpw3⟩
    all_goals try simp only [Tactic.rf]
    · rw [r _ 136 rfl (by omega)]; exact h480
    · rw [r _ 112 rfl (by omega)]; exact h504
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega), r _ 120 rfl (by omega)]; omega
    · rw [r _ 128 rfl (by omega)]; exact hroom
    · rw [hcp, show (regs .x13).toNat - (j - 1) = (regs .x13).toNat - j + 1 by omega]; exact hco3
  -- the products done: the length stored, on to the powers' loop
  · have hjj : j = 1 := Nat.le_antisymm (Nat.le_of_not_lt fun h => by
      have := congrArg BitVec.toNat hc; rw [toNat_add_ofNat (by omega)] at this; omega) hj1
    subst hjj
    obtain ⟨hco3, hpw3, hIn3, -, -, -, hS'⟩ := hY trivial
    obtain ⟨hM4, hB4, hP4, hn4, rd4⟩ := len_ok (v := R .x27) hlim hM3 hB3 hP3
      (by rw [r _ 128 rfl (by omega)]; omega)
    have hk4 : ∀ {a : Word} {es : List (Word × Word)}, EListAt ((m1.setMem (R .x8 + 18446744073709551608#64)
        (r1 .x10)).setMem (R .x8) (r1 .x11)) a es → a.toNat + 16 * es.length ≤ env.heapEnd.toNat →
        EListAt (((m1.setMem (R .x8 + 18446744073709551608#64) (r1 .x10)).setMem (R .x8) (r1 .x11)).setMem
          (top + 18446744073709551504#64) (R .x27)) a es :=
      fun h hb => elist_store h (by tn)
    have hc4 : cptr top (((m1.setMem (R .x8 + 18446744073709551608#64) (r1 .x10)).setMem (R .x8)
        (r1 .x11)).setMem (top + 18446744073709551504#64) (R .x27)) = cptr top M := by
      rw [cptr, rd4 _ (by decide), ← cptr, hcp]
    have hcap4 : (((m1.setMem (R .x8 + 18446744073709551608#64) (r1 .x10)).setMem (R .x8)
        (r1 .x11)).setMem (top + 18446744073709551504#64) (R .x27)).getMem (top + 18446744073709551488#64) =
        M.getMem (top + 18446744073709551488#64) := by rw [rd4 _ (by decide), hcap]
    refine hfr (regs .x13).toNat _ _ ⟨⟨rfl, rfl, rfl, rfl, h22, h23, h25, rfl, hk1, hk8, ?_, ?_, hP4, hM4, hB4,
      by omega, Nat.le_refl _, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [rd4 _ (by decide), r _ 136 rfl (by omega)]; exact h480
    · rw [MachineState.getMem_setMem_eq]; exact h27
    · exact ⟨hk4 hIn3.1 (by rw [List.length_map, hfl]; omega), hk4 hIn3.2 (by rw [List.length_map, hgn]; omega)⟩
    · unfold Sep; rw [hc4, hcap4]; exact .inr hS'
    · rw [hc4, show 9 - k = 8 - k + 1 by omega, cacc_succ g (by omega : 8 - k < f.length), ← prodsPart_full, hwl,
        ← List.getD_eq_getElem _ 0 (by omega : 8 - k < f.length)]
      refine hk4 ?_ ?_
      · rw [show (regs .x13).toNat = (regs .x13).toNat - 1 + 1 by omega]; exact hco3
      · rw [List.length_map, length_prodsPart _ _ (by omega), length_cacc1 f g _ (by omega), hgn]
        unfold cptr; omega
    · rw [Nat.sub_self, frobsPart_zero]
      exact hk4 hpw3 (by rw [hpl]; omega)

end Rv64mc.Proof.Whir.RingCoefficientsW
