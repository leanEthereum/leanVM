/-
  Rv64mc.Proof.Whir.NovelBasisW.Inner

  `novel_basis`'s products' loop with values (`innerW`): each pass stores `basis[t] * value` (`base_mul`) after the
  first `t` products (`prod_c`), keeping `what` and the basis, both below the products' buffer.

  ## Main results

  * `prod_c`, `innerW`
-/

import Rv64mc.Proof.Whir.NovelBasisW.Inv

namespace Rv64mc.Proof.Whir.NovelBasisW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Whir.NovelBasisT
open Rv64mc.Gen.Verifier.Whir.NovelBasis (Link tmpl)

/-- **A product stored, with values**: across `base_mul` (`m1`) and the store at `a`, the `t`-th word of the
    products' buffer `q`, `what` and the basis kept, the products one more. -/
theorem prod_c {env : Env} {ret top q a w : Word} {regs : Reg → Word} {m M m1 : MachineState} {what bs P : List K}
    {k t : Nat} (hM : MemOk env ret top regs m M) (hB : BV env m top M) (hT : Tmp env top q M)
    (hf : env.Frame (top + 18446744073709551472#64) (fun _ => False) M m1)
    (hwl : (regs .x11).toNat + 8 * what.length ≤ (env.next m).toNat)
    (hC : Cts regs top what k bs M) (hP : WordsAt M q (kWords P)) (hPl : P.length = t) (ht : t < bs.length)
    (ha : a.toNat = q.toNat + 8 * t)
    (g496 : (m1.setMem a w).getMem (top + 18446744073709551496#64) = M.getMem (top + 18446744073709551496#64))
    (g488 : (m1.setMem a w).getMem (top + 18446744073709551488#64) = M.getMem (top + 18446744073709551488#64)) :
    Cts regs top what k bs (m1.setMem a w) ∧ WordsAt (m1.setMem a w) q (kWords P ++ [w]) := by
  obtain ⟨hw, hb, hbl, he⟩ := hC
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hB
  obtain ⟨ht1, ht2, ht3⟩ := hT
  have hnm := hM.1.1
  have hnM := hM.1.2.1
  have hlt := (env.next M).isLt
  refine ⟨⟨words_store (words_call hw hf hnM (by rw [kWords_length]; omega) fun _ _ h => h)
    (.inr (by rw [kWords_length]; omega)), ?_, by rw [g496]; exact hbl, he⟩, ?_⟩
  · rw [g488]
    exact words_store (words_call hb hf hnM (by rw [kWords_length]; omega) fun _ _ h => h)
      (.inr (by rw [kWords_length]; omega))
  · exact Runtime.WBufW.push (words_call hP hf hnM (by rw [kWords_length]; omega) fun _ _ h => h) w
      (by rw [kWords_length]; omega) (by rw [kWords_length]; omega)

set_option rv_sym.heap true in
/-- **The products' loop with values**, from its head: `basis[n - j] * value` stored, then back to the head or on
    to `app` with all the products. -/
theorem innerW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB : Nat} (hnB : 144 + needB ≤ need) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {what : List K} (hwl : (regs .x11).toNat + 8 * what.length ≤ (env.next m).toNat) {k : Nat}
    (happ : ∀ R M, AInvW env ret top regs m what k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, IInvW env ret top regs m what k j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInvW env ret top regs m what k) fun j R M hIW ih => ?_
  obtain ⟨hI, bs, v, hC, hv, h20, hnc, hP⟩ := hIW
  have hlay := env.layout
  obtain ⟨⟨hBase, h21, hT⟩, hj1, hjn, h25, h23, h19⟩ := id hI
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hM, hB⟩ := id hBase
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hB
  obtain ⟨ht1, ht2, ht3⟩ := id hT
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hbl := hC.2.2.1
  have hrd : M.getMem (R .x25) = (bs[bs.length - j]'(by omega)).toBitVec := by
    have := Runtime.WBufW.get hC.2.1 (k := bs.length - j) (by rw [kWords_length]; omega) (b := R .x25) (by omega)
    simpa [kWords] using this
  have hX : True → _ := fun _ => And.intro hC (And.intro hP (And.intro hrd (And.intro hv (And.intro h20 hnc))))
  clear hC hP hrd hv h20 hnc
  rv_introT hI
  obtain ⟨-, -, -, h18, h24, hk1, hkw, hw, hwa, -, -, -, -⟩ := id hBase
  rv_symT hp stop [118, 134] with [hL, hlim] using [hbm]
  all_goals
    obtain ⟨hM1, hB1, hT1, g496, g488⟩ := prod_step (a := R .x19)
      (v := Model.baseMul (M.getMem (R .x25)) (R .x20)) hlim hM hB hT hret1_14 keep1_1 hret1_17 hret1_15
      (by omega) (by omega)
    obtain ⟨hC, hP, hrd, hv, h20, hnc⟩ := hX trivial
    obtain ⟨hC1, hP1⟩ := prod_c (a := R .x19) (w := Model.baseMul (M.getMem (R .x25)) (R .x20)) hM hB hT
      hret1_14 hwl hC hP (t := bs.length - j) (by simp only [List.length_map, List.length_take]; omega)
      (by omega) (by omega) g496 g488
    have hP2 : WordsAt (m1.setMem (R .x19) (Model.baseMul (M.getMem (R .x25)) (R .x20))) (R .x22)
        (kWords ((bs.take (bs.length - j + 1)).map (· * v))) := by
      rw [prod_succ bs v _ (by omega), ← Model.baseMul_eq, ← h20, ← hrd]; exact hP1
    clear hP1
  -- back to the head
  · have hj2 : 2 ≤ j := by
      refine Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega)]; omega
    refine ih (j - 1) _ _ (by omega) ⟨⟨⟨⟨rfl, rfl, rfl, h18, h24, hk1, hkw, hw, hwa, rfl, rfl, hM1, hB1⟩, ?_, hT1⟩,
      by omega, by rw [g496]; omega, ?_, ?_, ?_⟩, bs, v, hC1, hv, ?_, hnc, ?_⟩
    all_goals simp only [Tactic.rf]
    · exact g496.symm
    · rw [g496, g488, toNat_add_ofNat (by omega)]; omega
    · rw [g496, g488]; exact h23
    · rw [g496, toNat_add_ofNat (by omega)]; omega
    · exact h20
    · rw [show bs.length - (j - 1) = bs.length - j + 1 by omega]; exact hP2
  -- the last product: on to `app`
  · have hj : j = 1 := by
      have := congrArg BitVec.toNat hc; rw [toNat_add_ofNat (by omega)] at this; omega
    rw [show bs.length - j + 1 = bs.length by omega, List.take_length] at hP2
    refine happ _ _ ⟨⟨⟨rfl, rfl, rfl, h18, h24, hk1, hkw, hw, hwa, rfl, rfl, hM1, hB1⟩, g496.symm, hT1⟩,
      bs, v, hC1, hv, hnc, ?_⟩
    simp only [Tactic.rf]; exact hP2

end Rv64mc.Proof.Whir.NovelBasisW
