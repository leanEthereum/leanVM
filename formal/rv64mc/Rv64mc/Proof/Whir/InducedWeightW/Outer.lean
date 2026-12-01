/-
  Rv64mc.Proof.Whir.InducedWeightW.Outer

  `InducedWeightT`'s outer loop with values: query `k`'s weight and word read (`elist_load`, `WBufW.get`),
  `Subspace::at` through its functional total contract (`SubspaceAtW.FnT`, whose precondition `Vals` gives) into
  `what`'s slot, then the inner loop over `min(point.len, what.len)` pairs from the weight (`IInvW`), or for none the
  weight added to the total.

  ## Main results

  * `outerW`
-/

import Rv64mc.Proof.Whir.InducedWeightW.Inner
import Rv64mc.Proof.Whir.SubspaceAtW

namespace Rv64mc.Proof.Whir.InducedWeightW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Spec.Transcript (HeapKept keepWords)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Whir.InducedWeightT (SliceN Mem Frm IInv OInv FinInv keep_call)
open Rv64mc.Gen.Verifier.Whir.InducedWeight (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `Subspace::at`'s partial precondition, sealed for the executor. -/
@[irreducible] def AtS (env : Env) (s : Model.SubspaceRust) (regs : Reg → Word) (m : MachineState) : Prop :=
  Subspace.AtPre env s regs m

/-- `Subspace::at`'s partial postcondition, sealed for the executor. -/
@[irreducible] def AtQ (env : Env) (s : Model.SubspaceRust) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Subspace.AtPost env s regs m r' m'

theorem atS {env : Env} {s : Model.SubspaceRust} {regs : Reg → Word} {m : MachineState} :
    AtS env s regs m ↔ Subspace.AtPre env s regs m := by
  unfold AtS; rfl

theorem atQ {env : Env} {s : Model.SubspaceRust} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} : AtQ env s regs m r' m' ↔ Subspace.AtPost env s regs m r' m' := by
  unfold AtQ; rfl

/-- **`Subspace::at`'s functional total contract with `SubspaceAtT.PostT` kept** (`SubspaceAtW.FnT` drops it; the
    inner loop needs the buffer's window and alignment). -/
def AtFT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ s, HoldsT env p i need (SubspaceAtW.PreF env s)
    (fun regs m r' m' => SubspaceAtT.PostT env regs m r' m' ∧ Subspace.AtPost env s regs m r' m')
    (SretOut Layouts.Vec.byteSize) (Stop := AbortStop)

/-- **`AtFT` holds**, from `SubspaceAtW.total_raw`. -/
theorem atFT (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Verifier.Whir.Subspace.At.Link)
    (hp : p[i]? = some (Gen.Verifier.Whir.Subspace.At.tmpl L)) (hL : L.WF p)
    {need needB needS needR needA needH : Nat} (hnB : 128 + needB ≤ need) (hnS : 128 + needS ≤ need)
    (hnR : 128 + needR ≤ need) (hnA : 128 + needA ≤ need) (hnH : 128 + needH ≤ need)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB) (hsp : Field.SpreadT.specT env p L.spread.idx needS)
    (hrd : Field.ReduceT.specT env p L.reduce.idx needR) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH) : AtFT env p i need := fun s =>
  Isa.TContract.mono (SubspaceAtW.total_raw env p i L hp hL hnB hnS hnR hnA hnH hbm hsp hrd hal hhe s)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, SubspaceAtW.extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ ⟨⟨_, _, _, _, hP, _⟩, _⟩ ⟨⟨ha, hf, hs, hq⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, ⟨hq.1, SubspaceAtW.post_of hP.2 hq⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- `AtFT` with its value facts sealed, for the executor. -/
theorem at_sealed {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : AtFT env p i need)
    (s : Model.SubspaceRust) :
    HoldsT env p i need (fun regs m => SubspaceAtT.PreT env regs m ∧ AtS env s regs m)
      (fun regs m r' m' => SubspaceAtT.PostT env regs m r' m' ∧ AtQ env s regs m r' m')
      (SretOut Layouts.Vec.byteSize) (Stop := AbortStop) :=
  Isa.TContract.mono (h s)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, atS.mp hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, ⟨hq.1, atQ.mpr hq.2⟩⟩, hc⟩) fun _ _ _ _ _ _ _ h => h

-- Raised: one executor run from the outer head through `Subspace::at` to three stops on six paths.
set_option maxHeartbeats 1000000 in
set_option rv_sym.heap true in
/-- **The outer loop with values**, from its head: query `c - d`'s weight and word read, `Subspace::at` into
    `what`'s slot, then the inner loop, or for no pair the weight added to the total and the next query or the
    exit; one query fewer left. -/
theorem outerW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 224 + needA ≤ need) (hat : AtFT env p L.«at».idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hsq : SliceN env (regs .x12) (regs .x13) 8) (hsw : SliceN env (regs .x14) (regs .x15) 16)
    (hsp : SliceN env (regs .x16) (regs .x17) 16) {qs : List Word} {qw point : List E} {s : Model.SubspaceRust}
    (hlq : qs.length = (regs .x13).toNat) (hlw : qw.length = (regs .x15).toNat)
    (hlp : point.length = (regs .x17).toNat) {c : Nat} (hcm : c = min qw.length qs.length)
    (hfin : ∀ R M, FinInvW env ret top regs m qs qw point s R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩)
    (hin : ∀ d, (∀ R M, 2 ≤ d → OInvW env ret top regs m qs qw point s c (d - 1) R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩) →
      ∀ n W e R M, IInvW env ret top regs m qs qw point s c d n W e R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, OInvW env ret top regs m qs qw point s c d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvW env ret top regs m qs qw point s c) fun d R M ⟨hI, hV, hT⟩ ih => ?_
  obtain ⟨-, -, h18, h9, hd1, hdc, hcq, hcw, hM, hF⟩ := id hI
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := id hF
  have hlay := env.layout
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  have hs0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 224 ≤ top.toNat := by omega
  obtain ⟨hwq, hqa⟩ := hsq.resolve_left (by omega)
  obtain ⟨hww, hwa⟩ := hsw.resolve_left (by omega)
  have hql := hwq.lt
  have hwl := hww.lt
  have e3 : (regs .x12 + BitVec.ofNat 64 (c - d) <<< 3).toNat = (regs .x12).toNat + 8 * (c - d) := by
    rw [Runtime.WinT.elem_toNat (s := 3) (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; rfl
  have e4 : (regs .x14 + BitVec.ofNat 64 (c - d) <<< 4).toNat = (regs .x14).toNat + 16 * (c - d) := by
    rw [Runtime.WinT.elem_toNat (s := 4) (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; rfl
  have hkw : c - d < qw.length := by omega
  have hkq : c - d < qs.length := by omega
  have hqv : M.getMem (regs .x12 + BitVec.ofNat 64 (c - d) <<< 3) = qs.getD (c - d) 0 := by
    rw [Runtime.WBufW.get hV.1.1 hkq e3, List.getD_eq_getElem _ _ hkq]
  have hwv := elist_load hV.1.2.2.1 hkw e4
  have hS := tot_succ_limbs (s := s) (point := point) hkw hkq
  obtain ⟨dq, dqa⟩ := hwq.dword hW hqa e3 (by omega) (by omega)
  obtain ⟨dw0, dw0a⟩ := hww.dword hW hwa e4 (by omega) (by omega)
  obtain ⟨dw8, dw8a⟩ := hww.dword_add (k := 8) hW hwa e4 (by omega) (by omega)
  have hV2 : VecT env M (top + 18446744073709551440#64 + 24#64) 8 := by
    rw [BitVec.add_assoc]; exact f7
  have hR : R .x2 = top + 18446744073709551392#64 ∧ R .x8 = BitVec.ofNat 64 (c - d) := ⟨hI.1, hI.2.1⟩
  have hX := PLift.up (And.intro hI (And.intro hM (And.intro hF hV)))
  have hY : True → _ := fun _ => And.intro hqv (And.intro hwv (And.intro hS (And.intro hT
    (And.intro hlq (And.intro hlw (And.intro hlp (And.intro hcm (And.intro hkw hkq))))))))
  clear hM hF hI hwq hww hsq hsw f7 hV hqv hwv hS hT hlq hlw hlp hcm hkw hkq
  rv_introT hR
  rv_symT hp stop [84, 130, 192] through [72] with [hL, hlim] using [at_sealed hat s]
  · rw [f5]; exact dw0
  · rw [f5]; exact dw0a
  · rw [f5]; exact dw8
  · rw [f5]; exact dw8a
  · rw [f4]; exact dq
  · rw [f4]; exact dqa
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact f6.2.2
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hV2.2.2
  · refine atS.mpr ⟨⟨.inr ?_, ?_⟩, ?_⟩
    all_goals simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    · have e1 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := by tn
      have e2 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
      omega
    · simp only [Layouts.Vec.byteSize]; tn
    · exact hX.down.2.2.2.2
  all_goals
    obtain ⟨hI, hM, hF, hV⟩ := hX.down
    obtain ⟨hqv, hwv, hS, hT, hlq, hlw, hlp, hcm, hkw, hkq⟩ := hY trivial
    have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
    obtain ⟨hM1, hF1, rd1⟩ := keep_call hM hF hlim hret1_14 (fun a ha => by
      simp only [SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e128,
        Layouts.Vec.byteSize] at ha
      omega) keep1_1 hret1_25 hret1_15
    have hc9 : (R .x9).toNat < 2 ^ 64 := (R .x9).isLt
    obtain ⟨bc, bp, -, -, bL⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 m1
    simp only [BitVec.reduceAdd] at bp bL
    rw [bc, bp] at hret1_19
    rw [bc] at hret1_20
    have hcl := hret1_21
    simp only [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_zero] at hcl
    rw [show top + 18446744073709551488#64 + BitVec.ofNat 64 16 = top + 18446744073709551504#64 by
      rw [BitVec.add_assoc]; rfl] at hcl
    have hnm1 := hM1.1.2.1
    have hpl := hsp
    have hV1 := vals_call hV hlim hret1_14 hnM (fun a ha => by
      simp only [SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e128,
        Layouts.Vec.byteSize] at ha
      omega) rd1
    have hAQ := atQ.mp hret1_24
    simp only [Subspace.AtPost, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, f4, hqv] at hAQ
    obtain ⟨wp, wc, hvw, -⟩ := hAQ
    have hwl : (m1.getMem (top + 18446744073709551504#64)).toNat = (whatAt s qs (c - d)).length := by
      rw [← bL, hvw.len_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hvw.len_le; have := hvw.cap_lt; omega)]
      simp [kWords, whatAt]
    have hwp : m1.getMem (top + 18446744073709551496#64) = wp := by rw [← bp]; exact hvw.ptr_eq
    have hww : WordsAt m1 (m1.getMem (top + 18446744073709551496#64)) (kWords (whatAt s qs (c - d))) := by
      rw [hwp]; exact hvw.elems
  -- no pair, the last query: the exit
  · have hd1' : d = 1 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h18] at this; omega
    have hp0 : (regs .x17).toNat = 0 := by rw [← h9, hc_2]; rfl
    refine hfin _ _ ⟨⟨rfl, hM1, hF1.1⟩, ?_⟩
    simp only [TotR, Tactic.rf]
    rw [show min qw.length qs.length = c - d + 1 by omega, hS,
      show min point.length (whatAt s qs (c - d)).length = 0 by omega, prod_zero]
    simp only [f5, hwv.1, hwv.2, hT.1, hT.2, and_self]
  -- no pair: the next query
  · have hp0 : (regs .x17).toNat = 0 := by rw [← h9, hc_2]; rfl
    have hd2 : 2 ≤ d := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h18]; omega))
    refine ih (d - 1) _ _ (by omega) ⟨⟨rfl, ?_, ?_, ?_, by omega, by omega, hcq, hcw, hM1, hF1⟩, hV1, ?_⟩
    all_goals try simp only [Tactic.rf]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · exact h18
    · exact hF.2.2.1
    simp only [TotR, Tactic.rf]
    rw [show c - (d - 1) = c - d + 1 by omega, hS,
      show min point.length (whatAt s qs (c - d)).length = 0 by omega, prod_zero]
    simp only [f5, hwv.1, hwv.2, hT.1, hT.2, and_self]
  -- the inner loop over `point.len` pairs
  · have hn0 : (regs .x17).toNat ≠ 0 := fun h => hc (by rw [h9]; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    obtain ⟨hwp', hpa⟩ := hpl.resolve_left hn0
    have hpl' := hwp'.lt
    have hlt : (regs .x17).toNat < (m1.getMem (top + 18446744073709551504#64)).toNat := by
      rw [← h9]; exact hc_1
    obtain ⟨hW1, hW2, hW3⟩ := hret1_19.resolve_left (by omega)
    unfold Env.Live at hW2
    refine hin d (fun R' M' h hO => ih (d - 1) R' M' (by omega) hO) (regs .x17).toNat
      (m1.getMem (top + 18446744073709551496#64)) (regs .x17).toNat _ _ ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, by omega,
      Nat.le_refl _, Nat.le_refl _, .inl ⟨hW1, by omega⟩, hW3, hd1, hdc, hcq, hcw, hM1, hF1⟩, hV1, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    all_goals try simp only [Tactic.rf]
    · exact h18
    · rw [h9, Runtime.WinT.elem_toNat (s := 3) (by omega)]; rfl
    · rw [f2, toNat_add_ofNat (by omega)]
    · exact hT
    · rw [← hwl]; omega
    · simpa only [kWords, List.map_take] using Runtime.WBufW.take hww _
    · unfold Env.Live; omega
    · simp only [Nat.sub_self, prod_zero, f5, hwv.1]
    · simp only [Nat.sub_self, prod_zero, f5, hwv.2]
  -- no pair, the last query: the exit
  · have hw0 : (whatAt s qs (c - d)).length = 0 := by rw [← hwl, hc_2]; rfl
    have hd1' : d = 1 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h18] at this; omega
    refine hfin _ _ ⟨⟨rfl, hM1, hF1.1⟩, ?_⟩
    simp only [TotR, Tactic.rf]
    rw [show min qw.length qs.length = c - d + 1 by omega, hS,
      show min point.length (whatAt s qs (c - d)).length = 0 by omega, prod_zero]
    simp only [f5, hwv.1, hwv.2, hT.1, hT.2, and_self]
  -- no pair: the next query
  · have hw0 : (whatAt s qs (c - d)).length = 0 := by rw [← hwl, hc_2]; rfl
    have hd2 : 2 ≤ d := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h18]; omega))
    refine ih (d - 1) _ _ (by omega) ⟨⟨rfl, ?_, ?_, ?_, by omega, by omega, hcq, hcw, hM1, hF1⟩, hV1, ?_⟩
    all_goals try simp only [Tactic.rf]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · exact h18
    · exact hF.2.2.1
    simp only [TotR, Tactic.rf]
    rw [show c - (d - 1) = c - d + 1 by omega, hS,
      show min point.length (whatAt s qs (c - d)).length = 0 by omega, prod_zero]
    simp only [f5, hwv.1, hwv.2, hT.1, hT.2, and_self]
  -- the inner loop over `what.len` pairs
  · have hn0 : (m1.getMem (top + 18446744073709551504#64)).toNat ≠ 0 := fun h =>
      hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have hle : (m1.getMem (top + 18446744073709551504#64)).toNat ≤ (regs .x17).toNat := by
      rw [← h9]; exact hc_1
    obtain ⟨hwp', hpa⟩ := hpl.resolve_left (by omega)
    have hpl' := hwp'.lt
    obtain ⟨hW1, hW2, hW3⟩ := hret1_19.resolve_left (by omega)
    unfold Env.Live at hW2
    refine hin d (fun R' M' h hO => ih (d - 1) R' M' (by omega) hO) (m1.getMem (top + 18446744073709551504#64)).toNat
      (m1.getMem (top + 18446744073709551496#64)) (m1.getMem (top + 18446744073709551504#64)).toNat _ _
      ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, by omega, Nat.le_refl _, hle, .inl ⟨hW1, by omega⟩, hW3, hd1, hdc, hcq, hcw, hM1,
        hF1⟩, hV1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · exact h18
    · rw [Runtime.WinT.elem_toNat (s := 3) (by omega)]; rfl
    · rw [f2, toNat_add_ofNat (by omega)]
    · exact hT
    · rw [← hwl]; omega
    · simpa only [kWords, List.map_take] using Runtime.WBufW.take hww _
    · unfold Env.Live; omega
    · simp only [Nat.sub_self, prod_zero, f5, hwv.1]
    · simp only [Nat.sub_self, prod_zero, f5, hwv.2]

end Rv64mc.Proof.Whir.InducedWeightW
