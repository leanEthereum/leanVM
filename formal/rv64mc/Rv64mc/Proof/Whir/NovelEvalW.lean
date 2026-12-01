/-
  Rv64mc.Proof.Whir.NovelEvalW

  `verifier::whir::novel_eval(coefficients, what)` computes `Model.novelEvalRust` (`FnT`): from `NovelEvalT.PreT` and
  `Subspace.EvalPre` (the coefficients and `what` live slices), it returns the value's limbs in `a0`, `a1` wherever
  the model has one (`Subspace.EvalPost`), or the run ends with `a0 = 2`; and so its windowed partial contract
  (`specW`, by `holds_abort_code`). `NovelEvalT`'s one run of the executor, with the functional callees:
  `novel_basis` (`NovelBasisW.FnT`, its answer exists on a return) and the sum (`ESumNovelW.SumFnT` over the
  coefficients' limbs and the basis's words, both kept from the call into the zip's slots).

  ## Main definitions

  * `ExtraS`, `PreF`, `FnT`, `specW`

  ## Main results

  * `eval_eq`, `post_of`, `next_pro`, `getMem_pro`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.NovelBasisW
import Rv64mc.Proof.Whir.NovelEvalT
import Rv64mc.Proof.Field.ESumNovelW
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.Proof.Whir.NovelEvalW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Whir.NovelEvalT
open Rv64mc.Gen.Verifier.Whir.NovelEval (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `novel_eval`'s partial precondition, sealed for the executor. -/
@[irreducible] def ExtraS (env : Env) (cs : List E) (what : List K) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Whir.Subspace.EvalPre env cs what regs m

theorem extraS {env : Env} {cs : List E} {what : List K} {regs : Reg → Word} {m : MachineState} :
    ExtraS env cs what regs m ↔ Spec.Whir.Subspace.EvalPre env cs what regs m := by
  unfold ExtraS; rfl

/-- **The value**: the sum's limbs over the coefficients and the basis's words are `Model.novelEvalRust`'s. -/
theorem eval_eq {cs : List E} {what b : List K} (hb : Model.novelBasisRust what cs.length = some b) {v : E}
    (hv : Model.novelEvalRust cs what = some v) :
    Model.limbs v = Model.eSum (Field.ESumNovelW.terms (cs.map Model.limbs) (kWords b)) := by
  simp only [Model.novelEvalRust, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq] at hv
  subst hv
  rw [Model.sumRust, Model.limbs_ofLimbsW]
  simp [Field.ESumNovelW.terms, kWords, List.zip_map, List.map_map, Function.comp_def, Model.mulKE,
    Model.limbs_ofLimbsW]

/-- **The registers' post gives `Subspace.EvalPost`.** -/
theorem post_of {cs : List E} {what : List K} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState}
    (h : r' .x10 = (Model.eSum (Field.ESumNovelW.terms (cs.map Model.limbs)
        (kWords ((Model.novelBasisRust what cs.length).getD [])))).1 ∧
      r' .x11 = (Model.eSum (Field.ESumNovelW.terms (cs.map Model.limbs)
        (kWords ((Model.novelBasisRust what cs.length).getD [])))).2) :
    Spec.Whir.Subspace.EvalPost cs what regs m r' m' := by
  intro v hv
  cases hb : Model.novelBasisRust what cs.length with
  | none => simp [Model.novelEvalRust, hb] at hv
  | some b =>
    rw [hb, Option.getD_some] at h
    rw [eval_eq hb hv]; exact h

/-- `NEXT` across the prologue's three stores. -/
theorem next_pro {env : Env} {m : MachineState} {top v1 v2 v3 : Word}
    (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) :
    env.next (((m.setMem (top + 18446744073709551608#64) v1).setMem (top + 18446744073709551600#64) v2).setMem
      (top + 18446744073709551592#64) v3) = env.next m := by
  have hlay := env.layout
  repeat rw [Tactic.next_setMem (Tactic.ne_of_toNat (by tn))]

/-- A word below the heap's end across the prologue's three stores. -/
theorem getMem_pro {env : Env} {m : MachineState} {top v1 v2 v3 x : Word}
    (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) (hx : x.toNat < env.heapEnd.toNat) :
    (((m.setMem (top + 18446744073709551608#64) v1).setMem (top + 18446744073709551600#64) v2).setMem
      (top + 18446744073709551592#64) v3).getMem x = m.getMem x := by
  have hlay := env.layout
  repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]

set_option rv_sym.heap true in
/-- The steps, over `PreT` and `ExtraS`, the value in the registers. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needS : Nat} (hnB : 112 + needB ≤ need) (hnS : 112 + needS ≤ need)
    (hnb : NovelBasisW.FnT env p L.novelBasis.idx needB)
    (hsum : Field.ESumNovelW.SumFnT env p L.sumMapZipIterEIntoIterKNovelEvalClosure0.idx needS)
    (cs : List E) (what : List K) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env cs what regs m)
      (fun _ _ r' _ => r' .x10 = (Model.eSum (Field.ESumNovelW.terms (cs.map Model.limbs)
        (kWords ((Model.novelBasisRust what cs.length).getD [])))).1 ∧
        r' .x11 = (Model.eSum (Field.ESumNovelW.terms (cs.map Model.limbs)
        (kWords ((Model.novelBasisRust what cs.length).getD [])))).2) (Stop := AbortStop) := by
  rv_autoT hp with [hL] using [hnb what,
    hsum (cs.map Model.limbs) (kWords ((Model.novelBasisRust what cs.length).getD []))]
  all_goals
    have hlay := env.layout
    obtain ⟨⟨hcl, hce⟩, hcL, ⟨hwl, hww⟩, hwL⟩ := extraS.mp hpre_8
    have hnx0 := hpre_5
    unfold Env.Live at hcL hwL
    simp only [Layouts.K.byteSize, Layouts.E.byteSize] at hcL hwL
  · exact hwl
  · exact NovelBasisW.words_store (NovelBasisW.words_store (NovelBasisW.words_store hww
      (.inr (by rw [NovelBasisW.kWords_length]; tn))) (.inr (by rw [NovelBasisW.kWords_length]; tn)))
      (.inr (by rw [NovelBasisW.kWords_length]; tn))
  · unfold Env.Live
    repeat rw [Tactic.next_setMem (Tactic.ne_of_toNat (by tn))]
    simp only [Layouts.K.byteSize]; omega
  · exact (eslice hpre_6).1
  · exact (eslice hpre_6).2
  all_goals
    obtain ⟨hcA, hpA, hcV, hpV, hlV⟩ := Runtime.SavedT.hdr_at top 18446744073709551504#64 m1
    simp only [BitVec.reduceAdd] at hpA hpV hlV
    rw [hcA, hpA] at hret1_19
    rw [hcV, hlV] at hret1_21
    have hk := kslice hret1_19 hret1_21 (Nat.le_trans (by unfold Env.Live at *; omega) hret1_14.2.1)
  all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_assoc,
    BitVec.reduceAdd]
  all_goals try simp only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, ne_eq,
    BitVec.add_right_inj, BitVec.reduceEq, not_false_eq_true]
  all_goals
    have hcn : cs.length = (regs .x11).toNat := by
      have := hce.1; rw [hcl, BitVec.toNat_ofNat, List.length_map]; simp only [Layouts.E.byteSize] at this; omega
    obtain ⟨b, hb⟩ := hret1_25
    have hgd : (Model.novelBasisRust what cs.length).getD [] = b := by rw [hcn, hb]; rfl
    have hbn : b.length = cs.length := by rw [hcn]; exact NovelBasisW.rust_length hb
    obtain ⟨ptr, cap, hv, hfr⟩ := hret1_24 b hb
    have hp1 : m1.getMem (top + 18446744073709551512#64) = ptr := by rw [← hpV]; exact hv.ptr_eq
    have hcap1 : (m1.getMem (top + 18446744073709551504#64)).toNat ≠ 0 := by rw [← hcV]; omega
    have hbuf := hret1_19.resolve_left hcap1
    rw [hp1] at hbuf
    obtain ⟨hb0, hbL, -⟩ := hbuf
    unfold Env.Live at hbL
    have hc1 : (m1.getMem (top + 18446744073709551504#64)).toNat = cap := by
      rw [← hcV, hv.cap_eq, BitVec.toNat_ofNat]; have := hv.cap_lt; omega
    have hbc := hv.len_le
    rw [NovelBasisW.kWords_length] at hbc
    have hl1 : m1.getMem (top + 18446744073709551520#64) = regs .x11 := by rw [← hlV]; exact hret1_22
    have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
    have hnP := hret1_14.1
    rw [next_pro hlim] at hnP
    have hnm1 := hret1_14.2.1
    -- what the caller owns below `NEXT` at the entry, kept to `m1`
    have hm1 : ∀ x : Word, x.toNat < (env.next m).toNat → m1.getMem x = m.getMem x := fun x hx => by
      rw [hret1_14.getMem_below_next (by rw [next_pro hlim]; omega) (by rw [next_pro hlim]; omega) (fun h => by
          simp only [SretOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
            Layouts.Vec.byteSize] at h
          have h1 := h.1; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega)]
      exact getMem_pro hlim (by omega)
  · exact hk.2.1
  · exact hk.2.2
  · refine hce.keep fun x hx => ?_
    unfold InRange at hx
    simp only [Layouts.E.byteSize, List.length_map] at hx
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
    exact hm1 x (by omega)
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, List.length_map, hcn]
    have := hce.1; simp only [Layouts.E.byteSize, List.length_map] at this; omega
  · exact .inl (by rw [List.length_map]; omega)
  · have := hce.1; simpa only [Layouts.E.byteSize] using this
  · rw [hgd, hp1]
    refine hv.elems.keep fun x hx => ?_
    unfold InRange at hx
    rw [NovelBasisW.kWords_length] at hx
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  · apply BitVec.eq_of_toNat_eq
    rw [hl1, hgd, NovelBasisW.kWords_length, hbn, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hcn]
    have := hce.1; simp only [Layouts.E.byteSize, List.length_map] at this; omega
  · rw [hgd, hp1, NovelBasisW.kWords_length]; exact .inl (by omega)
  · rw [hgd, hp1, NovelBasisW.kWords_length]; omega

/-- The precondition: `NovelEvalT.PreT` and `Subspace.EvalPre`. -/
def PreF (env : Env) (cs : List E) (what : List K) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Spec.Whir.Subspace.EvalPre env cs what regs m

/-- **`novel_eval`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs what, HoldsT env p i need (PreF env cs what) (Spec.Whir.Subspace.EvalPost cs what) (Stop := AbortStop)

/-- **`novel_eval`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs what, HoldsW env p i need (PreF env cs what) (Spec.Whir.Subspace.EvalPost cs what)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun cs what => (h cs what).holds_abort_code

/-- **`novel_eval` computes `Model.novelEvalRust`**, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needS : Nat} (hnB : 112 + needB ≤ need) (hnS : 112 + needS ≤ need)
    (hnb : NovelBasisW.FnT env p L.novelBasis.idx needB)
    (hsum : Field.ESumNovelW.SumFnT env p L.sumMapZipIterEIntoIterKNovelEvalClosure0.idx needS) :
    FnT env p i need := fun cs what =>
  Isa.TContract.mono (total_raw env p i L hp hL hnB hnS hnb hsum cs what)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, post_of hq⟩, hc⟩) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.NovelEvalW

/-- info: 'Rv64mc.Proof.Whir.NovelEvalW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.NovelEvalW.total
