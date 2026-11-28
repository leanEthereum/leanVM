/-
  Rv64mc.Proof.Whir.RingTargetW.Pass

  `RingTargetT.fpass` with values: at the passes' head the target and `z` are `acc images f (8 - k)`'s limbs
  (`x19`, `x20` and `x21`, `x22`), `f`'s and the images' limbs held in memory, both live, so each call keeps them
  (`elist_call`). A pass calls `frobenius_8`, `poly_eval` and `frobenius_8` through their value contracts
  (`frobVal`, `polyVal`) and `E::mul` through its total contract, and the target becomes `acc images f (9 - k)`'s
  (`acc_succ_limbs`); the last returns it.

  ## Main definitions

  * `FInvW`

  ## Main results

  * `elist_call`, `fpassW`
-/

import Rv64mc.Proof.Whir.RingTargetW.Model
import Rv64mc.Proof.Whir.RingTargetT
import Rv64mc.Spec.Whir.RingSwitchR
import Rv64mc.Proof.Runtime.EBufW

namespace Rv64mc.Proof.Whir.RingTargetW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.RingTargetT (FInv Mem Img call_ok)
open Rv64mc.Proof.Multilinear.ReadSliceT (rdList)
open Rv64mc.Gen.Verifier.RingSwitch.RingTarget (Link tmpl)

/-- **A live buffer across a callee writing nothing of the caller's.** -/
theorem elist_call {env : Env} {M M' : MachineState} {a t : Word} {es : List (Word × Word)}
    (h : EListAt M a es) (hf : env.Frame t (fun _ => False) M M') (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hl : a.toNat + 16 * es.length ≤ (env.next M).toNat) : EListAt M' a es :=
  h.keep (hf.keeps_live hnx (by unfold Env.Live; simpa [Layouts.E.byteSize] using hl) fun _ _ h => h)

/-- The passes' head with values, `k` passes left: `FInv`; `f`'s eight elements and the images held in memory, live;
    the target in `x19`, `x20` and `z` in `x21`, `x22`, those of `acc images f (8 - k)`. -/
def FInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (images f : List E) (q : Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  FInv env ret top regs m q k R M ∧ f.length = 8 ∧ EListAt M (regs .x12) (f.map Model.limbs) ∧
    (regs .x12).toNat + 128 ≤ (env.next M).toNat ∧ images.length = (regs .x11).toNat ∧
    EListAt M q (images.map Model.limbs) ∧
    R .x19 = (Model.limbs (acc images f (8 - k)).1).1 ∧ R .x20 = (Model.limbs (acc images f (8 - k)).1).2 ∧
    R .x21 = (Model.limbs (acc images f (8 - k)).2).1 ∧ R .x22 = (Model.limbs (acc images f (8 - k)).2).2

set_option rv_sym.heap true in
/-- **The passes with values**, from their head: one pass, then back to the head or the return of the target. -/
theorem fpassW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF needP needU : Nat} (hnF : 128 + needF ≤ need) (hnP : 128 + needP ≤ need)
    (hnU : 128 + needU ≤ need) (hfr : Frobenius8T.specT env p L.frobenius8.idx needF)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    (hmul : Field.EMulT.specT env p L.mul.idx needU)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {s f g : List E}
    (hk : ∀ r' m', HoldsT.post env (RingSwitch.TargetPost s f g) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q : Word} (hwf : InWin env (regs .x12) 128) (haf : (regs .x12).toNat % 8 = 0) :
    ∀ k R M, FInvW env ret top regs m (ims s g) f q k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 128, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (FInvW env ret top regs m (ims s g) f q) fun k R M hIW ih => ?_
  obtain ⟨hI, hfl, hfe, hfL, himl, hime, t1, t2, z1, z2⟩ := hIW
  have hlay := env.layout
  obtain ⟨-, -, h9, h18, h25, -, -, hk1, hk8, hM, hI1, hI2⟩ := id hI
  have hnM := hM.1.2.1
  have hhe := hW.heapEnd_le
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have hwl := hwf.lt
  have hfa : (R .x25 + 18446744073709551608#64).toNat = (regs .x12).toNat + 16 * (k - 1) := by
    rw [BitVec.toNat_add, h25, BitVec.toNat_ofNat]; omega
  have hd0 := hwf.dword hW haf hfa (by omega) (by omega)
  have hd8 := hwf.dword (x := R .x25) (o := 8 + 16 * (k - 1)) hW haf (by rw [h25]; omega) (by omega) (by omega)
  have hX : True → _ := fun _ => And.intro hfe (And.intro hime (And.intro t1 (And.intro t2 (And.intro z1 z2))))
  clear hfe hime t1 t2 z1 z2
  rv_introT hI
  rv_symT hp stop [128] with [hL, hlim] using [frobVal hfr, polyVal hpe, hmul]
  all_goals
    obtain ⟨hM1, hI1', hn1⟩ := call_ok hlim hM ⟨hI1, hI2⟩ hret1_14 keep1_1 hret1_17 hret1_15
    obtain ⟨hM2, hI2', hn2⟩ := call_ok hlim hM1 hI1' hret2_14 keep2_1 hret2_17 hret2_15
    obtain ⟨hM3, hI3', hn3⟩ := call_ok hlim hM2 hI2' hret3_14 keep3_1 hret3_17 hret3_15
    obtain ⟨hM4, hI4', hn4⟩ := call_ok hlim hM3 hI3' hret4_14 keep4_1 hret4_18 hret4_15
  all_goals
    obtain ⟨hfe, hime, t1, t2, z1, z2⟩ := hX trivial
    have hM1x := hM1.1.2.1
    have hM2x := hM2.1.2.1
    have hM3x := hM3.1.2.1
    have hil : 16 * (List.map Model.limbs (ims s g)).length = 16 * (regs .x11).toNat := by
      rw [List.length_map, himl]
    have hfl' : 16 * (List.map Model.limbs f).length = 128 := by rw [List.length_map, hfl]
    have hime1 := elist_call hime hret1_14 hnM (by omega)
    have hime4 := elist_call (elist_call (elist_call hime1 hret2_14 hM1x (by omega)) hret3_14 hM2x (by omega))
      hret4_14 hM3x (by omega)
    have hfe4 := elist_call (elist_call (elist_call (elist_call hfe hret1_14 hnM (by omega)) hret2_14 hM1x
      (by omega)) hret3_14 hM2x (by omega)) hret4_14 hM3x (by omega)
    have hp7 : 7 - (8 - k) < f.length := by omega
    have hpk : (R .x18).toNat = 7 - (8 - k) := by omega
    have hz := acc_succ_limbs (ims s g) f (8 - k) hp7
    have hf0 : M.getMem (R .x25 + 18446744073709551608#64) = (Model.limbs f[7 - (8 - k)]).1 := by
      rw [Runtime.EBufW.get0 hfe (k := 7 - (8 - k)) (by rw [List.length_map]; omega) (by rw [hfa]; omega),
        List.getElem_map]
    have hf1 : M.getMem (R .x25) = (Model.limbs f[7 - (8 - k)]).2 := by
      rw [Runtime.EBufW.get1 hfe (k := 7 - (8 - k)) (by rw [List.length_map]; omega) (by rw [h25]; omega),
        List.getElem_map]
    have e1 := frobQ hret1_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at e1
    rw [z1, z2, Model.ofLimbsW_limbs, show (1#64 : Word).toNat = 1 from rfl] at e1
    have e2 := polyQ hret2_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at e2
    rw [e1.1, e1.2, Prod.mk.eta, Model.ofLimbsW_limbs, h9, ← himl, rdList_eq hime1] at e2
    have e3 := frobQ hret3_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at e3
    rw [e2.1, e2.2, Prod.mk.eta, Model.ofLimbsW_limbs, hpk] at e3
    rw [hf0, hf1, Prod.mk.eta, e3.1, e3.2, Prod.mk.eta, t1, t2]
  -- back to the head, one pass fewer
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega))
    have hd : 8 - (k - 1) = 8 - k + 1 := by omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, h9, ?_, ?_, rfl, rfl, by omega, by omega, hM4, hI4'⟩, hfl, hfe4,
      by omega, himl, hime4, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Tactic.rf]
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_add, h25, BitVec.toNat_ofNat]; omega
    · rw [hd, hz.2.1]
    · rw [hd, hz.2.2]
    · rw [hd, hz.1, e1.1]
    · rw [hd, hz.1, e1.2]
  -- the return
  · have hk1' : k = 1 := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this
      omega
    subst hk1'
    obtain ⟨-, -, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, -⟩ := hM
    refine ⟨?_, hM4.1, hM4.2.2.1, ?_⟩
    · simp only [AbiRegs, Tactic.rf]
      exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, trivial⟩
    · simp only [RingSwitch.TargetPost, Tactic.rf]
      rw [target_eq]
      exact ⟨hz.2.1.symm, hz.2.2.symm⟩

end Rv64mc.Proof.Whir.RingTargetW
