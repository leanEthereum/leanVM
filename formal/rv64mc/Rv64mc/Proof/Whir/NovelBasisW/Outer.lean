/-
  Rv64mc.Proof.Whir.NovelBasisW.Outer

  `novel_basis`'s outer loop with values (`outerW`): at its head the exit, the basis long enough (`loop_stop`), or
  `what`'s next value read, the products' buffer allocated and `reserve`d empty, `what` and the basis kept
  (`tmp_c`), then the products' loop.

  ## Main results

  * `tmp_c`, `outerW`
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
/-- A length of at least `1` that a branch says is `0`. -/
local macro "zlen" h:ident : tactic =>
  `(tactic| (have h0 := congrArg BitVec.toNat $h; rw [BitVec.toNat_ofNat] at h0; omega))

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`what` and the basis kept** across the products' buffer's `alloc` (`m2`), its header's three stores and
    `reserve` on it (`m3`). -/
theorem tmp_c {env : Env} {ret top c q : Word} {regs : Reg → Word} {m M m2 m3 : MachineState} {out : Word → Prop}
    {what bs : List K} {k : Nat} (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hM : MemOk env ret top regs m M)
    (hB : BV env m top M) (hwl : (regs .x11).toNat + 8 * what.length ≤ (env.next m).toNat)
    (hC : Cts regs top what k bs M) (hf2 : env.Frame (top + 18446744073709551472#64) (fun _ => False) M m2)
    (hf3 : env.Frame (top + 18446744073709551472#64) out (((m2.setMem (top + 18446744073709551504#64) c).setMem
      (top + 18446744073709551512#64) q).setMem (top + 18446744073709551520#64) 0#64) m3)
    (hout : ∀ a, out a → a = top + 18446744073709551504#64 ∨ a = top + 18446744073709551512#64)
    (g496 : m3.getMem (top + 18446744073709551496#64) = M.getMem (top + 18446744073709551496#64))
    (g488 : m3.getMem (top + 18446744073709551488#64) = M.getMem (top + 18446744073709551488#64)) :
    Cts regs top what k bs m3 := by
  have hlay := env.layout
  obtain ⟨hw, hb, hbl, he⟩ := hC
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hB
  have hnm := hM.1.1
  have hnM := hM.1.2.1
  have hn2 := hf2.1
  have hnm2 := hf2.2.1
  obtain ⟨-, -, hnS⟩ := tmp_reads (top := top) (c := c) (q := q) (X := m2) hlim
  have e504 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
  have e512 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by tn
  have e520 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := by tn
  have hout' : ∀ a, out a → top.toNat - 112 ≤ a.toNat := fun a ha => by
    rcases hout a ha with h | h <;> rw [h] <;> omega
  -- a buffer below `NEXT` of `M` through the four steps
  have keep : ∀ a ws, WordsAt M a ws → a.toNat + 8 * ws.length ≤ (env.next M).toNat → WordsAt m3 a ws := by
    intro a ws h hl
    have h2 := words_call h hf2 hnM hl fun _ _ h => h
    have hS := words_store (words_store (words_store h2 (c := top + 18446744073709551504#64) (v := c)
      (.inr (by omega))) (c := top + 18446744073709551512#64) (v := q) (.inr (by omega)))
      (c := top + 18446744073709551520#64) (v := 0#64) (.inr (by omega))
    exact words_call hS hf3 (by rw [hnS]; omega) (by rw [hnS]; omega)
      fun b hb ho => by unfold InRange at hb; have := hout' b ho; omega
  refine ⟨keep _ _ hw (by rw [kWords_length]; omega), ?_, by rw [g496]; exact hbl, he⟩
  rw [g488]
  exact keep _ _ hb (by rw [kWords_length]; omega)

set_option rv_sym.heap true in
/-- **The outer loop with values**, from its head: the exit when the basis is long enough, else `what`'s next value
    read, the products' buffer allocated and `reserve`d, then the products' loop; one value fewer left. -/
theorem outerW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needA needH : Nat} (hnR : 144 + needR ≤ need) (hnA : 144 + needA ≤ need)
    (hnH : 144 + needH ≤ need) (hres : Runtime.ReserveT.ReserveSpecT env 8 8 p L.reserve.idx needR)
    (hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {what : List K} (hwl : (regs .x11).toNat + 8 * what.length ≤ (env.next m).toNat)
    (hwn : what.length = (regs .x12).toNat)
    (hfin : ∀ R M, FinInvW env ret top regs m what R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩)
    (hin : ∀ k, (∀ R M, 2 ≤ k → OInvW env ret top regs m what (k - 1) R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩) →
      ∀ j R M, IInvW env ret top regs m what k j R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, OInvW env ret top regs m what k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvW env ret top regs m what) fun k R M hIW ih => ?_
  obtain ⟨hI, bs, hC⟩ := hIW
  have hlay := env.layout
  obtain ⟨⟨-, -, -, h18, h24, hk1, hkw, hw, hwa, -, -, hM, hB⟩, h19⟩ := id hI
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hB
  have hwl' := hw.lt
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hbl := hC.2.2.1
  have hik : what.length - k < what.length := by omega
  have hrd : M.getMem (R .x18) = (what[what.length - k]'hik).toBitVec := by
    have := Runtime.WBufW.get hC.1 (k := what.length - k) (by rw [kWords_length]; omega) (b := R .x18) (by omega)
    simpa [kWords] using this
  have hX : True → _ := fun _ => And.intro hC hrd
  clear hC hrd
  rv_introT hI
  rv_symT hp stop [118, 134, 162] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
    using [hac, hhe, hres]
  · obtain ⟨hC, -⟩ := hX trivial
    have hge : (regs .x13).toNat ≤ bs.length := by rw [hbl]; exact BitVec.le_def.1 hc
    refine hfin _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, hM, hB⟩,
      bs, hC.2.1, hbl, ?_⟩
    rw [hC.2.2.2]; exact loop_stop _ _ _ hge
  -- the basis empty: never
  · exfalso; zlen hc
  · exfalso; zlen hc
  · exfalso; zlen hc
  · exfalso; zlen hc_2
  · rw [shl3 (by omega)]; omega
  all_goals
    have hq : (r2 .x10).toNat + 8 * (M.getMem (top + 18446744073709551496#64)).toNat = (env.next m2).toNat := by
      have := hret2_18; rw [shl3 (by omega)] at this; exact this
    have hn2 := hret2_14.1
    have hge := hW.next_ge
    have hnm := hM.1.1
    obtain ⟨tc, tp, tnx⟩ := tmp_reads (top := top) (c := M.getMem (top + 18446744073709551496#64)) (q := r2 .x10)
      (X := m2) hlim
  all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  · rw [tc, tp]; exact .inr (by unfold Env.Live; rw [tnx]; omega)
  · rw [tc]; omega
  · rw [tc, tp]; exact .inr ⟨by omega, by unfold Env.Live; rw [tnx]; omega, hret2_17⟩
  · rw [tc]; omega
  · exfalso; zlen hc
  · obtain ⟨hM3, hB3, g496, g488, g512, g520, hT3⟩ := after_tmp (q := r2 .x10) hlim hM hB hret2_14 keep2_1
      hret2_19 hret2_15 hret2_16 hret2_17 hq hret3_14 (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_eq top m3).1,
          (hdr_eq top m3).2.1] at ha
        exact ha) keep3_1 hret3_25 hret3_15 hret3_16 hret3_17
    obtain ⟨hC, hrd⟩ := hX trivial
    have hC3 := tmp_c hlim hM hB hwl hC hret2_14 hret3_14 (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_eq top m3).1,
          (hdr_eq top m3).2.1] at ha
        exact ha) g496 g488
    have hnc : ¬ (regs .x13).toNat ≤ bs.length := by
      rw [hbl]; have := BitVec.lt_def.1 hc_1; omega
    refine hin k (fun R' M' h2 h' => ih (k - 1) R' M' (by omega) h')
      (m3.getMem (top + 18446744073709551496#64)).toNat _ _ ⟨⟨⟨⟨rfl, rfl, rfl, h18, h24, hk1, hkw, hw, hwa, rfl, rfl,
        hM3, hB3⟩, ?_, ?_⟩, by rw [g496]; exact hB.1, Nat.le_refl _, ?_, ?_, ?_⟩, bs, what[what.length - k]'hik, hC3,
        List.getElem?_eq_getElem hik, ?_, hnc, ?_⟩
    all_goals simp only [Tactic.rf]
    · rw [g520, g496, BitVec.add_zero]
    · rw [g512]; exact hT3
    · rw [g488]
    · rw [g488, g496, BitVec.toNat_add, shl3 (by omega)]; omega
    · rw [g520, g512]; simp
    · exact hrd
    · rw [g512, g496, ← hbl, Nat.sub_self, List.take_zero, List.map_nil]
      exact Runtime.WBufW.nil (BitVec.isLt _)

end Rv64mc.Proof.Whir.NovelBasisW
