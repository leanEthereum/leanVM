/-
  Rv64mc.Proof.Multilinear.MultilinearEvalEW.Inner

  `multilinear_eval::<E>`'s inner loop with values (`inner_okW`): `MultilinearEvalET.inner_ok`'s run, its invariant
  `IInv` the first conjunct of `IInvW`, which adds the heap kept from the entry, the pass `h - t` pairs in
  (`stepJ`) in the buffer, and the scaler `Scaler::new` left (`SV`, its tables above the buffer); each pair's fold is
  `Scaler::mul`'s functional contract (`mulVal`) and two stores (`elist_set2`, `step_pair`).

  ## Main definitions

  * `IInvW`

  ## Main results

  * `inner_okW`
-/

import Rv64mc.Proof.Multilinear.MultilinearEvalEW.Vals
import Rv64mc.Proof.Multilinear.MultilinearEvalET
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Proof.Whir.Mem

namespace Rv64mc.Proof.Multilinear.MultilinearEvalEW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Spec.Transcript (HeapKept)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Multilinear.MultilinearEvalET
open Rv64mc.Gen.Verifier.Multilinear.MultilinearEvalE (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The inner loop's head with values: `IInv`, the point's cursor `a9`, the heap kept from the entry, the pass
    `h - t` pairs into `cur` (of length `2 h`) in the buffer, the scaler `s` at `top - 128` with its tables above
    the buffer. -/
def IInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N k h : Nat)
    (cur : List E) (s : Model.Scaler) (a9 : Word) (t : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  IInv env ret top regs m q N k h t R M ∧ R .x9 = a9 ∧ HeapKept env m M ∧ cur.length = 2 * h ∧
    EListAt M q ((stepJ s cur (h - t)).map Model.limbs) ∧
    SV env M (top + 18446744073709551488#64) s (q.toNat + 16 * N)

set_option rv_sym.heap true in
/-- **The inner loop with values**, from its head: each pair folded in place, then the point loop's head with the
    pass done. -/
theorem inner_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hnM : 160 + needM ≤ need) (hnP : 160 + needP ≤ need)
    (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q : Word} {N k h : Nat} {cur : List E} {s : Model.Scaler} {a9 : Word} (hB : Buf env m q N)
    (hnext : ∀ R M, OInv env ret top regs m q N k R M → R .x9 = a9 → (R .x19).toNat = h → HeapKept env m M →
      EListAt M q (((stepJ s cur h).take h).map Model.limbs) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩) :
    ∀ t R M, IInvW env ret top regs m q N k h cur s a9 t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInvW env ret top regs m q N k h cur s a9) fun t R M ⟨hI, h9, hV⟩ ih => ?_
  have hlay := env.layout
  obtain ⟨-, h19, h2h, hPt, h24, hFr, hM, hnx, h25, ht1, hth, h27, h23, hS⟩ := id hI
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hpack : PLift (IInv env ret top regs m q N k h t R M) := ⟨hI⟩
  have hR : R .x2 = top + 18446744073709551456#64 ∧ R .x24 = q + 16#64 := ⟨hI.1, h24⟩
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hX : True → _ := fun _ => hV
  clear hI hPt hFr hM hV
  rv_introT hR
  rv_symT hp stop [168, 124] with [hL, hlim, hS] using [mulVal hmul s, hpanic]
  -- the scaler, at `Scaler::mul`'s call
  · have e : top + 18446744073709551488#64 + 16#64 = top + 18446744073709551504#64 := by rw [BitVec.add_assoc]; rfl
    rcases hS with h | ⟨hv, hl⟩
    · exact .inl h
    · exact .inr ⟨hv, by rw [Runtime.VecHdrT.vecLen_eq, e] at hl; exact hl⟩
  · refine sAtS.mpr ?_
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact (hX trivial).2.2.2.1
  all_goals
    obtain ⟨-, -, -, hPt, -, hFr, hM, -⟩ := hpack.down
    obtain ⟨hHK, hlen, hE, hSV⟩ := hX trivial
    have hw := hB.2.1.lt
    obtain ⟨hM1, hk1⟩ := call_back hret2_14 keep2_1 hret2_18 hret2_15 hlim hM
    have hnx1 : q.toNat + 16 * N ≤ (env.next m2).toNat := by have := hret2_14.1; omega
    have hb8 : q.toNat + 8 ≤ (R .x23).toNat := by omega
    have hb : (R .x23).toNat + 8 ≤ q.toNat + 16 * N := by omega
    have hst2 := fun v w => store2 (v := v) (w := w) hM1 hlim hB hnx1 hb8 hb
    have hfq := hB.1
    have hLl : (stepJ s cur (h - t)).length = 2 * h := by rw [length_stepJ, hlen]
    have hw' := hB.2.1
    unfold InWin at hw'
    have g0 := elist_get hE (i := 2 * (h - t)) (x := R .x27 + 18446744073709551600#64)
      (y := R .x27 + 18446744073709551608#64) (by omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have g1 := elist_get hE (i := 2 * (h - t) + 1) (x := R .x27) (y := R .x27 + 8#64) (by omega) (by omega)
      (by rw [toNat_add_ofNat (by omega)]; omega)
    have hpair := step_pair (s := s) g0.1 g0.2 g1.1 g1.2 rfl rfl
    have hLv : env.Live M q (Layouts.E.byteSize * ((stepJ s cur (h - t)).map Model.limbs).length) := by
      unfold Env.Live; simp only [List.length_map, hLl, Layouts.E.byteSize]; omega
    have hE2 : EListAt m2 q ((stepJ s cur (h - t)).map Model.limbs) :=
      hE.keep (Env.Frame.keeps_live hret2_14 hnxM hLv fun _ _ h => h)
    have hE3 := elist_step s hE2 (j := h - t) (b := R .x23) (by omega) (by omega)
    rw [← stepJ_succ, ← hpair.1, ← hpair.2] at hE3
    clear hE2 g0 g1 hpair
    have e8 : (R .x23 + 18446744073709551608#64).toNat = (R .x23).toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
    have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
    have hHK1 := Rv64mc.Proof.Transcript.HeapKept.trans hHK
      (Rv64mc.Spec.Transcript.HeapKept.of_frame hret2_14 hnxM fun _ h => h.elim)
    have hsv : ∀ v w, SV env ((m2.setMem (R .x23 + 18446744073709551608#64) v).setMem (R .x23) w)
        (top + 18446744073709551488#64) s (q.toNat + 16 * N) := fun v w =>
      hSV.keep (by tn) (by rw [(hst2 v w).2.1]; exact hret2_14.1) fun c hc => by
        rcases hc with hc | hc
        · rw [(hst2 v w).2.2 c (by omega)]
          exact keep2_1 c (by rw [BitVec.le_def]; omega)
        · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
            MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
          exact Env.Frame.getMem_below_next hret2_14 hnxM hc.2 id
    have hhk : ∀ v w, HeapKept env m ((m2.setMem (R .x23 + 18446744073709551608#64) v).setMem (R .x23) w) :=
      fun v w => hk_fresh (hk_fresh hHK1 (by omega) (by omega)) (by omega) (by omega)
  -- back to the head, one pair fewer
  · have hx25 : (R .x25 + 18446744073709551615#64).toNat = (R .x25).toNat - 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ht2 : t ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [hx25]; omega))
    obtain ⟨f1, f2, f3⟩ := hFr
    refine ih (t - 1) _ _ (by omega) ⟨⟨rfl, h19, h2h, hPt, rfl, ⟨((hst2 _ _).2.2 _ (by tn)).trans
      ((hk1 _ (by tn)).trans f1), ((hst2 _ _).2.2 _ (by tn)).trans ((hk1 _ (by tn)).trans f2),
      ((hst2 _ _).2.2 _ (by tn)).trans ((hk1 _ (by tn)).trans f3)⟩, (hst2 _ _).1,
      by rw [(hst2 _ _).2.1]; exact hnx1, ?_, by omega, by omega, ?_, ?_, ?_⟩, h9, hhk _ _, hlen, ?_, hsv _ _⟩
    all_goals try simp only [Tactic.rf]
    · omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · exact hS.keep (by tn) (by rw [(hst2 _ _).2.1]; exact hret2_14.1) fun b h1 h2 => by
        have e : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
        rw [(hst2 _ _).2.2 _ (by omega), hk1 _ (by omega)]
    · rw [show h - (t - 1) = h - t + 1 by omega]; exact hE3
  -- the last pair: the point loop's head
  · obtain ⟨f1, f2, f3⟩ := hFr
    have ht1' : t = 1 := by
      have hx25 : (R .x25 + 18446744073709551615#64).toNat = (R .x25).toNat - 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have := congrArg BitVec.toNat hc; rw [hx25] at this; omega
    subst ht1'
    refine hnext _ _ ⟨rfl, by simp only [Tactic.rf]; omega, hPt, rfl, ⟨((hst2 _ _).2.2 _ (by tn)).trans
      ((hk1 _ (by tn)).trans f1), ((hst2 _ _).2.2 _ (by tn)).trans ((hk1 _ (by tn)).trans f2),
      ((hst2 _ _).2.2 _ (by tn)).trans ((hk1 _ (by tn)).trans f3)⟩, (hst2 _ _).1,
      by rw [(hst2 _ _).2.1]; exact hnx1⟩ h9 (by simp only [Tactic.rf]; omega) (hhk _ _) ?_
    rw [List.map_take]
    rw [show h - 1 + 1 = h by omega] at hE3
    exact Rv64mc.Proof.Whir.EListAt.take hE3 _

end Rv64mc.Proof.Multilinear.MultilinearEvalEW
