/-
  Rv64mc.Proof.Whir.NovelBasisW.App

  `novel_basis`'s products appended with values (`appW`): `reserve(n)` on the basis keeps its words, where it was or
  copied into the grown block (`basis_res`); `memcpy` copies the products after them (`app_c`); the basis is
  `bs ++ bs.map (· * v)`, one more pass of `Model.novelBasisLoop`.

  ## Main results

  * `basis_res`, `app_c`, `appW`
-/

import Rv64mc.Proof.Whir.NovelBasisW.Inv

namespace Rv64mc.Proof.Whir.NovelBasisW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.NovelBasisT
open Rv64mc.Proof.Whir.VecWordT (shl3)
open Rv64mc.Gen.Verifier.Whir.NovelBasis (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The basis's words across `reserve(n)`**: kept where they were, or copied into the grown block. -/
theorem basis_res {env : Env} {ret top : Word} {regs : Reg → Word} {m M m1 : MachineState} {out : Word → Prop}
    {bs : List K} (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hM : MemOk env ret top regs m M)
    (hB : BV env m top M) (hw : WordsAt M (M.getMem (top + 18446744073709551488#64)) (kWords bs))
    (hbl : bs.length = (M.getMem (top + 18446744073709551496#64)).toNat)
    (hf : env.Frame (top + 18446744073709551472#64) out M m1)
    (hout : ∀ a, out a → a = top + 18446744073709551480#64 ∨ a = top + 18446744073709551488#64)
    (hroom : (M.getMem (top + 18446744073709551496#64)).toNat ≤
      (vecCap M (top + 18446744073709551480#64)).toNat - (vecLen M (top + 18446744073709551480#64)).toNat →
      vecCap m1 (top + 18446744073709551480#64) = vecCap M (top + 18446744073709551480#64) ∧
        vecPtr m1 (top + 18446744073709551480#64) = vecPtr M (top + 18446744073709551480#64))
    (hgrow : ¬ (M.getMem (top + 18446744073709551496#64)).toNat ≤
      (vecCap M (top + 18446744073709551480#64)).toNat - (vecLen M (top + 18446744073709551480#64)).toNat →
      Grown env M m1 (top + 18446744073709551480#64)
        ((vecLen M (top + 18446744073709551480#64)).toNat + (M.getMem (top + 18446744073709551496#64)).toNat) 8)
    (hp4 : (m1.getMem (top + 18446744073709551488#64)).toNat % 8 = 0) :
    WordsAt m1 (m1.getMem (top + 18446744073709551488#64)) (kWords bs) := by
  have hlay := env.layout
  have hnM := hM.1.2.1
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, bC', bP', bL'⟩ := hdr_eq top M
  obtain ⟨-, -, -, -, -, bc, bp, -, bP, -⟩ := hdr_eq top m1
  rw [bC', bL'] at hroom hgrow
  rw [bP, bP'] at hroom
  by_cases hr : (M.getMem (top + 18446744073709551496#64)).toNat ≤
    (M.getMem (top + 18446744073709551480#64)).toNat - (M.getMem (top + 18446744073709551496#64)).toNat
  · rw [(hroom hr).2]
    refine words_call hw hf hnM (by rw [kWords_length]; omega) fun b hb ho => ?_
    unfold InRange at hb
    rw [kWords_length] at hb
    rcases hout b ho with h | h <;> rw [h] at hb <;>
      (have := hb.2; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)
  · obtain ⟨-, -, g3⟩ := hgrow hr
    rw [bc, bp] at g3
    have := (env.next m1).isLt
    refine Runtime.WBufW.of_copy hw hp4 hb7 ?_ fun k hk => g3 k (by rw [kWords_length] at hk; omega)
    rw [kWords_length]
    obtain ⟨g1, ⟨-, g2⟩, -⟩ := hgrow hr
    rw [bc] at g1
    rw [bc, bp] at g2
    omega

/-- **The products appended, with values**: after `reserve(n)` (`m1`, its outputs as `after_basis` gives them),
    `memcpy` (`m2`) of the products to `d`, after the basis's `n` words, and the length `w = 2 n` stored: `what`
    kept, the basis `bs ++ bs.map (· * v)`, one more pass of the loop. -/
theorem app_c {env : Env} {ret top q d l w : Word} {regs : Reg → Word} {m M m1 m2 : MachineState}
    {out out2 : Word → Prop} {what bs : List K} {v : K} {k : Nat} (hlim : env.stackLimit.toNat + 144 ≤ top.toNat)
    (hM : MemOk env ret top regs m M) (hB : BV env m top M) (hT : Tmp env top q M)
    (hwl : (regs .x11).toNat + 8 * what.length ≤ (env.next m).toNat)
    (hC : Cts regs top what k bs M) (hv : what[what.length - k]? = some v) (hnc : ¬ (regs .x13).toNat ≤ bs.length)
    (hP : WordsAt M q (kWords (bs.map (· * v))))
    (hf : env.Frame (top + 18446744073709551472#64) out M m1)
    (hout : ∀ a, out a → a = top + 18446744073709551480#64 ∨ a = top + 18446744073709551488#64)
    (hbw : WordsAt m1 (m1.getMem (top + 18446744073709551488#64)) (kWords bs))
    (gc1 : 2 * (M.getMem (top + 18446744073709551496#64)).toNat ≤ (m1.getMem (top + 18446744073709551480#64)).toNat)
    (gp1 : (env.next m).toNat ≤ (m1.getMem (top + 18446744073709551488#64)).toNat)
    (gp3 : (m1.getMem (top + 18446744073709551488#64)).toNat + 8 * (m1.getMem (top + 18446744073709551480#64)).toNat ≤
      (env.next m1).toNat)
    (gp4 : (m1.getMem (top + 18446744073709551488#64)).toNat % 8 = 0)
    (hf2 : env.Frame (top + 18446744073709551472#64) out2 m1 m2)
    (hout2 : ∀ a, out2 a → (m1.getMem (top + 18446744073709551488#64)).toNat +
        8 * (M.getMem (top + 18446744073709551496#64)).toNat ≤ a.toNat ∧
      a.toNat < (m1.getMem (top + 18446744073709551488#64)).toNat +
        16 * (M.getMem (top + 18446744073709551496#64)).toNat)
    (hk2 : ∀ a : Word, top + 18446744073709551472#64 ≤ a → ¬ out2 a → m2.getMem a = m1.getMem a)
    (hd : d.toNat = (m1.getMem (top + 18446744073709551488#64)).toNat +
      8 * (M.getMem (top + 18446744073709551496#64)).toNat)
    (hl : l.toNat = 8 * (M.getMem (top + 18446744073709551496#64)).toNat)
    (hbytes : ∀ k, k < l.toNat → m2.getByte (d + BitVec.ofNat 64 k) = m1.getByte (q + BitVec.ofNat 64 k))
    (hw : w.toNat = 2 * (M.getMem (top + 18446744073709551496#64)).toNat) :
    WordsAt (m2.setMem (top + 18446744073709551496#64) w) (regs .x11) (kWords what) ∧
      WordsAt (m2.setMem (top + 18446744073709551496#64) w)
        ((m2.setMem (top + 18446744073709551496#64) w).getMem (top + 18446744073709551488#64))
        (kWords (bs ++ bs.map (· * v))) ∧
      (bs ++ bs.map (· * v)).length =
        ((m2.setMem (top + 18446744073709551496#64) w).getMem (top + 18446744073709551496#64)).toNat ∧
      Model.novelBasisLoop (regs .x13).toNat what [1] =
        Model.novelBasisLoop (regs .x13).toNat (what.drop (what.length - k + 1)) (bs ++ bs.map (· * v)) := by
  have hlay := env.layout
  obtain ⟨hwh, hb, hbl, he⟩ := hC
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hB
  obtain ⟨ht1, ht2, ht3⟩ := hT
  have hnm := hM.1.1
  have hnM := hM.1.2.1
  have hn1 := hf.1
  have hnm1 := hf.2.1
  have hnm2 := hf2.2.1
  have hn2 := hf2.1
  have e472 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
  have e480 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
  have e488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have e496 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by tn
  have hout' : ∀ a, out a → top.toNat - 136 ≤ a.toNat := fun a ha => by
    rcases hout a ha with h | h <;> rw [h] <;> omega
  have hlt2 := (env.next m2).isLt
  -- the store into the frame
  have hst : ∀ a ws, WordsAt m2 a ws → a.toNat + 8 * ws.length ≤ (env.next m2).toNat →
      WordsAt (m2.setMem (top + 18446744073709551496#64) w) a ws := fun a ws h hl =>
    words_store h (.inr (by omega))
  have r488 : (m2.setMem (top + 18446744073709551496#64) w).getMem (top + 18446744073709551488#64) =
      m1.getMem (top + 18446744073709551488#64) := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact hk2 _ (Tactic.le_of_toNat (by omega)) fun ho => by have := hout2 _ ho; omega
  -- `what`
  have hw1 : WordsAt m1 (regs .x11) (kWords what) := words_call hwh hf hnM (by rw [kWords_length]; omega)
    fun b hb ho => by unfold InRange at hb; rw [kWords_length] at hb; have := hout' b ho; omega
  have hw2 : WordsAt m2 (regs .x11) (kWords what) := words_call hw1 hf2 hnm1 (by rw [kWords_length]; omega)
    fun b hb ho => by unfold InRange at hb; rw [kWords_length] at hb; have := hout2 b ho; omega
  -- the products, at `q` in `m1`, at `d` in `m2`
  have hq1 : WordsAt m1 q (kWords (bs.map (· * v))) := words_call hP hf hnM
    (by rw [kWords_length, List.length_map]; omega)
    fun b hb ho => by unfold InRange at hb; rw [kWords_length, List.length_map] at hb; have := hout' b ho; omega
  have hq2 : WordsAt m2 d (kWords (bs.map (· * v))) :=
    Runtime.WBufW.of_copy hq1 (by omega) ht3 (by rw [kWords_length, List.length_map]; omega)
      fun k hk => hbytes k (by rw [kWords_length, List.length_map] at hk; omega)
  -- the basis's first `n` words in `m2`
  have hb2' : WordsAt m2 (m1.getMem (top + 18446744073709551488#64)) (kWords bs) := words_call hbw hf2 hnm1
    (by rw [kWords_length]; omega)
    fun b hb ho => by unfold InRange at hb; rw [kWords_length] at hb; have := hout2 b ho; omega
  have hcat : WordsAt m2 (m1.getMem (top + 18446744073709551488#64)) (kWords (bs ++ bs.map (· * v))) := by
    rw [kWords_append]; exact words_append hb2' hq2 (by rw [kWords_length]; omega)
  refine ⟨hst _ _ hw2 (by rw [kWords_length]; omega), ?_, ?_, ?_⟩
  · rw [r488]; exact hst _ _ hcat (by rw [kWords_length]; simp only [List.length_append, List.length_map]; omega)
  · rw [MachineState.getMem_setMem_eq]; simp only [List.length_append, List.length_map]; omega
  · rw [he]; exact loop_step _ _ what bs v hv hnc

end Rv64mc.Proof.Whir.NovelBasisW

namespace Rv64mc.Proof.Whir.NovelBasisW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.NovelBasisT
open Rv64mc.Proof.Whir.VecWordT (shl3)
open Rv64mc.Gen.Verifier.Whir.NovelBasis (Link tmpl)

set_option rv_sym.heap true in
/-- **The products appended, with values** (instruction 67): `app`'s steps, the basis one pass further; then the
    outer loop's head, one value fewer, or the exit. -/
theorem appW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needM : Nat} (hnR : 144 + needR ≤ need) (hnM : 144 + needM ≤ need)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 8 p L.reserve.idx needR)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {what : List K} (hwl : (regs .x11).toNat + 8 * what.length ≤ (env.next m).toNat)
    (hwn : what.length = (regs .x12).toNat) {k : Nat}
    (hfin : ∀ R M, FinInvW env ret top regs m what R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, 2 ≤ k → OInvW env ret top regs m what (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, AInvW env ret top regs m what k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hIW
  obtain ⟨hI, bs, v, hC, hv, hnc, hP⟩ := hIW
  have hlay := env.layout
  obtain ⟨hBase, h21, hT⟩ := id hI
  obtain ⟨-, -, -, h18, h24, hk1, hkw, hw, hwa, -, -, hM, hB⟩ := id hBase
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hB
  obtain ⟨ht1, ht2, ht3⟩ := id hT
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hX : True → _ := fun _ => And.intro hC (And.intro hP (And.intro hv hnc))
  clear hC hP hv hnc
  rv_introT hI
  have hwl' := hw.lt
  have hhe := hW.heapEnd_le
  obtain ⟨-, -, -, -, -, bc, bp, -, -, -⟩ := hdr_eq top M
  rv_symT hp stop [68, 162] through [60] with [hL, hlim] using [hres, hcp]
  -- `reserve`'s precondition
  · rw [bc, bp]; exact .inr (by unfold Env.Live; omega)
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [bc]; exact hb3
  · rw [bc, bp]; exact .inr ⟨hb5, by unfold Env.Live; omega, hb7⟩
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [bc]; exact hb3
  -- no products: never, the basis has an element
  · exfalso; have h0 := congrArg BitVec.toNat hc_1; rw [BitVec.toNat_ofNat] at h0; omega
  · exfalso; have h0 := congrArg BitVec.toNat hc_1; rw [BitVec.toNat_ofNat] at h0; omega
  all_goals
    obtain ⟨hM1, g496, gc1, gc2, gp1, gp2, gp3, gp4, gdis, gq⟩ := after_basis hlim hM hB hT hret1_14
      (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) keep1_1 hret1_25 hret1_15 hret1_16 hret1_17 hret1_18 hret1_22 hret1_23
    have hs3 : (M.getMem (top + 18446744073709551496#64) <<< 3).toNat =
        8 * (M.getMem (top + 18446744073709551496#64)).toNat := shl3 (by omega)
    have hd : (m1.getMem (top + 18446744073709551488#64) + m1.getMem (top + 18446744073709551496#64) <<< 3).toNat =
        (m1.getMem (top + 18446744073709551488#64)).toNat + 8 * (M.getMem (top + 18446744073709551496#64)).toNat := by
      rw [g496, BitVec.toNat_add, hs3]; omega
    have hn1 := hM1.1.2.1
  -- `memcpy`'s precondition
  · rw [hd, hs3]; omega
  · rw [hs3]; omega
  · intro _ b h1 h2
    unfold InRange at h1 h2
    rw [hd, hs3] at h1
    rw [hs3] at h2
    omega
  · rw [hs3, hd]
    refine .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), ?_, .inl (by omega)⟩
    rw [inWindow_iff]; exact .inl ⟨by omega, by omega⟩
  all_goals
    have hcopy := copy_ok (n := (M.getMem (top + 18446744073709551496#64)).toNat)
      (v := m1.getMem (top + 18446744073709551496#64) + M.getMem (top + 18446744073709551496#64)) hlim hM1 hb1 gc1
      gc2 gp1 gp2 gp3 gp4 hret2_14 (fun a ha => by
        simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
        rw [toNat_alignToDword, hd, hs3] at ha
        omega) keep2_1 hret2_19 hret2_15 (by rw [g496, BitVec.toNat_add]; omega)
    obtain ⟨hC, hP, hv, hnc⟩ := hX trivial
    have hbw := basis_res hlim hM hB hC.2.1 hC.2.2.1 hret1_14 (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) hret1_17 hret1_18 gp4
    have hA := app_c (d := m1.getMem (top + 18446744073709551488#64) + m1.getMem (top + 18446744073709551496#64) <<< 3)
      (l := M.getMem (top + 18446744073709551496#64) <<< 3)
      (w := m1.getMem (top + 18446744073709551496#64) + M.getMem (top + 18446744073709551496#64)) hlim hM hB hT hwl
      hC hv hnc hP hret1_14 (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) hbw gc1 gp1 gp3 gp4 hret2_14 (fun a ha => by
        simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
        rw [toNat_alignToDword, hd, hs3] at ha
        omega) keep2_1 hd hs3 (by simpa only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using hret2_17)
      (by rw [g496, BitVec.toNat_add]; omega)
  -- the last value: the exit
  · have hk : k = 1 := by
      have := congrArg BitVec.toNat hc; rw [toNat_add_ofNat (by omega)] at this; omega
    obtain ⟨a1, a2, a3, a4⟩ := hA
    rw [show what.length - k + 1 = what.length by omega, List.drop_eq_nil_of_le (Nat.le_refl _)] at a4
    exact hfin _ _ ⟨⟨rfl, rfl, rfl, MachineState.getMem_setMem_eq.symm, rfl, rfl, hcopy.1, hcopy.2⟩, _, a2, a3, a4⟩
  -- the outer loop's head
  · have hk2 : 2 ≤ k := by
      refine Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega)]; omega
    obtain ⟨a1, a2, a3, a4⟩ := hA
    rw [show what.length - k + 1 = what.length - (k - 1) by omega] at a4
    refine hloop _ _ hk2 ⟨⟨⟨rfl, rfl, rfl, ?_, h24, by omega, by omega, hw, hwa, rfl, rfl, hcopy.1, hcopy.2⟩,
      MachineState.getMem_setMem_eq.symm⟩, _, a1, a2, a3, a4⟩
    simp only [Tactic.rf]
    rw [toNat_add_ofNat (by omega)]; omega

end Rv64mc.Proof.Whir.NovelBasisW
