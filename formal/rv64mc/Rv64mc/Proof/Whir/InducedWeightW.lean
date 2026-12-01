/-
  Rv64mc.Proof.Whir.InducedWeightW

  `verifier::whir::induced_weight` computes `Model.inducedWeightRust` (`FnT`): from `InducedWeightT.PreT` and the
  partial contract's `InducedWeight.Pre`, it writes `Ok(total)` at `sret` when the point has `message_log`
  coordinates and `Err` otherwise (`InducedWeight.Post`), writing at most the slot, or the run ends with `a0 = 2`;
  and so its windowed partial contract (`specW`, by `holds_abort_code`). `InducedWeightT`'s parts re-run with values:
  `Subspace::new` through its functional total contract (`SubspaceNewW.FnT`) gives the subspace at `top - 176`
  (`new_okW`), the loops carry the slices, the subspace, the total and the product (`outerW`, `innerW`), and the
  exit stores the total (`finW`).

  ## Main definitions

  * `PreF`, `FnT`, `specW`

  ## Main results

  * `finW`, `new_okW`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.InducedWeightW.Outer
import Rv64mc.Proof.Whir.SubspaceNewW

namespace Rv64mc.Proof.Whir.InducedWeightW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Spec.Transcript (HeapKept keepWords)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Whir.InducedWeightT (SliceN PreT Mem Frm IInv OInv FinInv NRegs NWords keep_call slots frm_init)
open Rv64mc.Gen.Verifier.Whir.InducedWeight (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The exit with values** (instruction 192): `Ok(total)` into the slot, the epilogue, the return. -/
theorem finW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {qs : List Word} {qw point : List E} {s : Model.SubspaceRust}
    (hk : ∀ r' m', HoldsT.post env (InducedWeight.Post qs qw point) (SretOut Layouts.ResultE.byteSize) ret top regs
      m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 224 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0)
    (hoS : env.Owned m top (regs .x10) 24) (hl : point.length = (regs .x11).toNat)
    (hs : Model.SubspaceRust.new (regs .x11).toNat = some s) :
    ∀ R M, FinInvW env ret top regs m qs qw point s R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, hT⟩
  have hF := hinv.2.1.1
  have hlS := hwS.lt
  have hv := rust_eq (qs := qs) (qw := qw) hl hs
  have hY : True → _ := fun _ => And.intro hT hv
  clear hT hv
  rv_introT hinv
  rv_symT hp with [(by omega : env.stackLimit.toNat + 224 ≤ top.toNat)]
  all_goals rw [hinv_18]
  · have o : ∀ k : Nat, k < 24 → SretOut Layouts.ResultE.byteSize regs m (regs .x10 + BitVec.ofNat 64 k) :=
      fun k hk => ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.ResultE.byteSize]; omega⟩
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF (by simpa using o 0 (by omega))
      (hwS.ne_next (Nat.le_refl _) (by omega))) (o 8 (by omega)) (hwS.ne_next_add (o := 8) (by omega)))
      (o 16 (by omega)) (hwS.ne_next_add (o := 16) (by omega))
  · obtain ⟨hT, hv⟩ := hY trivial
    have a0 : regs .x10 + BitVec.ofNat 64 Layouts.ResultE.Ok.f0 + BitVec.ofNat 64 Layouts.E.c0 = regs .x10 + 8#64 :=
      BitVec.add_zero _
    have a8 : regs .x10 + BitVec.ofNat 64 Layouts.ResultE.Ok.f0 + BitVec.ofNat 64 Layouts.E.c1 =
        regs .x10 + 16#64 := by rw [BitVec.add_assoc]; rfl
    have n816 : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := Proof.Whir.off_ne (i := 8) (j := 16) (by omega) (by omega)
      (by decide)
    simp only [hv, EAt, a0, a8, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne n816]
    exact ⟨trivial, hT.1, hT.2⟩

/-- **A fresh vector of at least one word is a live one.** -/
theorem wvec_of_fresh {env : Env} {m m' : MachineState} {a : Word} {ws : List Word} (h : FreshVecW env m m' a ws)
    (hne : 0 < ws.length) : WVecAt env m' a ws := by
  obtain ⟨ptr, cap, hv, hf⟩ := h
  have := hv.len_le
  refine ⟨ptr, cap, hv, ?_⟩
  rcases hf with h0 | ⟨-, h2⟩
  · omega
  · unfold Env.Live; simp only [Layouts.K.byteSize] at h2 ⊢; omega

/-- **A fresh subspace is a live one**, its two vectors not empty. -/
theorem sub_of_fresh {env : Env} {m m' : MachineState} {a : Word} {s : Model.SubspaceRust}
    (h : Subspace.FreshSubspaceAt env m m' a s) (hr : 0 < s.roots.length) (hi : 0 < s.inverses.length) :
    Subspace.SubspaceAt env m' a s :=
  ⟨wvec_of_fresh h.1 (by simpa [kWords] using hr), wvec_of_fresh h.2 (by simpa [kWords] using hi)⟩

set_option rv_sym.heap true in
/-- **`Subspace::new(message_log)` with values** (instruction 48): the subspace at `top - 176`, the count
    `min(query_weights.len, queries.len)`, then the exit for none or the outer loop's head, the total `0`. -/
theorem new_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 224 + needN ≤ need) (hnw : SubspaceNewW.FnT env p L.new.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {qs : List Word} {qw point : List E} {s : Model.SubspaceRust}
    (hlq : qs.length = (regs .x13).toNat) (hlw : qw.length = (regs .x15).toNat)
    (hs : Model.SubspaceRust.new (regs .x17).toNat = some s)
    (hfin : ∀ R M, FinInvW env ret top regs m qs qw point s R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ d R M, OInvW env ret top regs m qs qw point s (min qw.length qs.length) d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, NRegs top regs R ∧ R .x11 = regs .x17 ∧ Mem env ret top regs m M ∧ NWords top regs M ∧
        Ins env regs qs qw point M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 48, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h11, hM, hw, hIn⟩
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  have hs0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 224 ≤ top.toNat := by omega
  obtain ⟨hr1, hi1⟩ := new_len hs
  have hX := PLift.up (And.intro hM hw)
  have hY : True → _ := fun _ =>
    And.intro hIn (And.intro hlq (And.intro hlw (And.intro hs (And.intro hr1 (And.intro hi1 h11)))))
  clear hM hw hIn hlq hlw hs hr1 hi1 h11
  rv_introT hR
  rv_symT hp stop [84, 192] with [hL, hlim] using [hnw]
  all_goals
    obtain ⟨hM, w1, w2, w3⟩ := hX.down
    obtain ⟨hIn, hlq, hlw, hs, hr1, hi1, h11⟩ := hY trivial
    have hV1 : VecT env m1 (top + 18446744073709551440#64) 8 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have hV2 : VecT env m1 (top + 18446744073709551464#64) 8 := by
      have h : VecT env m1 (top + 18446744073709551440#64 + 24#64) 8 :=
        ⟨hret1_24, ⟨hret1_25, hret1_26, hret1_27, hret1_28⟩, hret1_29⟩
      rwa [BitVec.add_assoc] at h
    have e176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
    obtain ⟨hM1, rd⟩ := hM.call_at slots (by omega) hlim (by tn) hret1_14 (fun a ha => by
      simp only [SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e176,
        Layouts.Subspace.byteSize] at ha
      omega) keep1_1 hret1_33 hret1_15
    have hk1 := Spec.Transcript.HeapKept.of_frame hret1_14 hnM fun a ha => by
      simp only [SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e176,
        Layouts.Subspace.byteSize] at ha
      omega
    have rw : ∀ c : Word, ∀ d, c.toNat + d = 2 ^ 64 → 176 < d → d ≤ 224 → m1.getMem (top + c) = M.getMem (top + c) :=
      fun c d hc' hd hd' => rd _ (by rw [BitVec.toNat_add]; omega) fun h => by
        simp only [SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e176,
          Layouts.Subspace.byteSize] at h
        rw [BitVec.toNat_add] at h; omega
    have v1 := (rw _ 216 rfl (by omega) (by omega)).trans w1
    have hF := fun (hsl : env.stackLimit.toNat + 224 ≤ top.toNat) => frm_init (regs := regs) hsl hV1 hV2 v1
      ((rw _ 192 rfl (by omega) (by omega)).trans w2) ((rw _ 184 rfl (by omega) (by omega)).trans w3)
    obtain ⟨hM2, -⟩ := hM1.slot (a := top + 18446744073709551408#64) (v := regs .x16 + 8#64) slots (F := 224) hlim
      (by tn) (by tn)
    obtain ⟨hM3, -⟩ := hM2.slot (a := top + 18446744073709551416#64) (v := regs .x17) slots (F := 224) hlim
      (by tn) (by tn)
    have hnm1 := hret1_14.2.1
    have hk2 : HeapKept env m1 ((m1.setMem (top + 18446744073709551408#64) (regs .x16 + 8#64)).setMem
        (top + 18446744073709551416#64) (regs .x17)) :=
      heapKept_stores (heapKept_stores Proof.Transcript.heapKept_refl (by tn) hnm1) (by tn) hnm1
    have hsub := sub_of_fresh (hret1_32 s (by rw [h11]; exact hs)) hr1 hi1
    have hVs : Vals env top regs qs qw point s ((m1.setMem (top + 18446744073709551408#64) (regs .x16 + 8#64)).setMem
        (top + 18446744073709551416#64) (regs .x17)) := by
      refine ⟨(hIn.keep hk1).keep hk2, sub_keep hsub hk2 (by rw [e176]; omega) fun b h1 h2 => ?_⟩
      rw [e176] at h1 h2
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  -- no query: the exit
  · refine hfin _ _ ⟨⟨rfl, hM1, v1⟩, ?_⟩
    simp only [TotR, Tactic.rf]
    rw [show min qw.length qs.length = 0 by have := congrArg BitVec.toNat hc; simp at this; omega, tot_zero,
      Model.limbs_zero]
    exact ⟨rfl, rfl⟩
  -- `query_weights.len` queries
  · rw [show min qw.length qs.length = (regs .x15).toNat by have := BitVec.lt_def.1 hc_1; omega] at hout
    refine hout (regs .x15).toNat _ _ ⟨⟨rfl, ?_, rfl, rfl, ?_, Nat.le_refl _, ?_, Nat.le_refl _, hM3, hF hlim⟩, hVs,
      ?_⟩
    · simp only [Tactic.rf, Nat.sub_self]
    · exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    · exact Nat.le_of_lt (BitVec.lt_def.1 hc_1)
    · simp only [TotR, Tactic.rf]
      rw [Nat.sub_self, tot_zero, Model.limbs_zero]
      exact ⟨rfl, rfl⟩
  · refine hfin _ _ ⟨⟨rfl, hM1, v1⟩, ?_⟩
    simp only [TotR, Tactic.rf]
    rw [show min qw.length qs.length = 0 by have := congrArg BitVec.toNat hc; simp at this; omega, tot_zero,
      Model.limbs_zero]
    exact ⟨rfl, rfl⟩
  -- `queries.len` queries
  · rw [show min qw.length qs.length = (regs .x13).toNat by have := BitVec.le_def.1 hc_1; omega] at hout
    refine hout (regs .x13).toNat _ _ ⟨⟨rfl, ?_, rfl, rfl, ?_, Nat.le_refl _, Nat.le_refl _, ?_, hM3, hF hlim⟩, hVs,
      ?_⟩
    · simp only [Tactic.rf, Nat.sub_self]
    · exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    · exact BitVec.le_def.1 hc_1
    · simp only [TotR, Tactic.rf]
      rw [Nat.sub_self, tot_zero, Model.limbs_zero]
      exact ⟨rfl, rfl⟩

/-- `induced_weight`'s partial precondition, sealed for the executor. -/
@[irreducible] def ExtraS (env : Env) (qs : List Word) (qw point : List E) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  InducedWeight.Pre env qs qw point regs m

theorem extraS {env : Env} {qs : List Word} {qw point : List E} {regs : Reg → Word} {m : MachineState} :
    ExtraS env qs qw point regs m ↔ InducedWeight.Pre env qs qw point regs m := by
  unfold ExtraS; rfl

set_option rv_sym.heap true in
/-- The steps, over `PreT` and `ExtraS`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needA needB needU : Nat} (hnN : 224 + needN ≤ need) (hnA : 224 + needA ≤ need)
    (hnB : 224 + needB ≤ need) (hnU : 224 + needU ≤ need) (hnw : SubspaceNewW.FnT env p L.new.idx needN)
    (hat : AtFT env p L.«at».idx needA) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    (hmul : Field.EMulT.specT env p L.mul.idx needU) (qs : List Word) (qw point : List E) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env qs qw point regs m)
      (InducedWeight.Post qs qw point) (SretOut Layouts.ResultE.byteSize) (Stop := AbortStop) := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 224 ≤ top.toNat)]
  obtain ⟨-, hml, ⟨hql, hqw⟩, hqL, ⟨hwl, hww⟩, hwL, ⟨hpl, hpw⟩, hpL⟩ := extraS.mp hpre_13
  have hlq : qs.length = (regs .x13).toNat := by
    have := hqw.1; rw [hql, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlw : qw.length = (regs .x15).toNat := by
    have := hww.1; simp only [List.length_map, Layouts.E.byteSize] at this
    rw [hwl, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by omega)]
  have hlp : point.length = (regs .x17).toNat := by
    have := hpw.1; simp only [List.length_map, Layouts.E.byteSize] at this
    rw [hpl, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by omega)]
  have hIn : Ins env regs qs qw point m := ⟨hqw, hqL, hww, hwL, hpw, hpL⟩
  obtain ⟨s, hs⟩ : ∃ s, Model.SubspaceRust.new (regs .x11).toNat = some s := ⟨_, Model.SubspaceRust.new_eq hml⟩
  have hfin := fun (hl : point.length = (regs .x11).toNat) => finW env p i L hp hk hpre_3 (by omega) hpre_14 hpre_15
    hpre_6 hpre_7 (hpre_2 ▸ ⟨hpre_8, hpre_9⟩) hl hs
  have hnew := fun (hl : point.length = (regs .x11).toNat) => new_okW env p i L hp hL hnN hnw hstop hpre_3 hpre_14
    hpre_15 hlq hlw (by rw [← hlp, hl]; exact hs) (hfin hl)
    (outerW env p i L hp hL hnA hat hstop hpre_3 hpre_14 hpre_15 hpre_10 hpre_11 hpre_12 hlq hlw hlp rfl (hfin hl)
      fun _ hl' _ _ => innerW env p i L hp hL hnB hnU hbm hmul hpre_3 hpre_14 hpre_15 hpre_12 rfl (hfin hl) hl')
  have hY : True → _ := fun _ => And.intro hIn (And.intro hlp hpl)
  clear hpre_10 hpre_11 hpre_12 hfin hIn hlp hpl hqw hqL hww hwL hpw hpL hql hwl hlq hlw
  rv_symT hp stop [48] with [hL, (by omega : env.stackLimit.toNat + 224 ≤ top.toNat)]
  all_goals obtain ⟨hIn, hlp, hpl⟩ := hY trivial
  -- `point.len != message_log`: `Err`
  · have hne : point.length ≠ (regs .x11).toNat := fun h => hc (by
      rw [hpl, List.length_map, h, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    simp only [Model.inducedWeightRust, hne, ↓reduceIte]
    exact ⟨trivial, by decide⟩
  -- `Subspace::new` and the loops
  · have hl : point.length = (regs .x11).toNat := by rw [hlp, hc]
    refine hnew hl _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
      hIn.keep ?hk⟩
    case hk =>
      iterate 16 refine heapKept_stores ?_ (by tn) hpre_5
      exact Proof.Transcript.heapKept_refl
    iterate 3 rv_closeT

/-- The precondition: `InducedWeightT.PreT` and `InducedWeight.Pre`. -/
def PreF (env : Env) (qs : List Word) (qw point : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ InducedWeight.Pre env qs qw point regs m

/-- **`induced_weight`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ qs qw point, HoldsT env p i need (PreF env qs qw point) (InducedWeight.Post qs qw point)
    (SretOut Layouts.ResultE.byteSize) (Stop := AbortStop)

/-- **`induced_weight`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ qs qw point, HoldsW env p i need (PreF env qs qw point) (InducedWeight.Post qs qw point)
    (SretOut Layouts.ResultE.byteSize)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun qs qw point => (h qs qw point).holds_abort_code

/-- **`induced_weight` computes `Model.inducedWeightRust`** into the slot, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needA needB needU : Nat} (hnN : 224 + needN ≤ need) (hnA : 224 + needA ≤ need)
    (hnB : 224 + needB ≤ need) (hnU : 224 + needU ≤ need) (hnw : SubspaceNewW.FnT env p L.new.idx needN)
    (hat : AtFT env p L.«at».idx needA) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    (hmul : Field.EMulT.specT env p L.mul.idx needU) : FnT env p i need := fun qs qw point =>
  Isa.TContract.mono (total_raw env p i L hp hL hnN hnA hnB hnU hnw hat hbm hmul qs qw point)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.InducedWeightW

/-- info: 'Rv64mc.Proof.Whir.InducedWeightW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.InducedWeightW.total
