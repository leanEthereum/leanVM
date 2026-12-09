/-
  LeanVM.Guest.B1.Main.VsDeployedE

  Each child's `verify_sub` call at the deployed instance by a tree popping its hints and exact at every node, given
  `verify_sub`'s callees with computed hints exact (`verifySubGoalsTBR_deployedE`).
-/

module

import LeanVM.Guest.Budget.ClosedP
public import LeanVM.Guest.B1.Whir.CRecHosPE
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.VerifySubGoals
public import LeanVM.Guest.B1.Main.MainGoalsL5TBR
public import LeanVM.Guest.Budget.ClosedDefs
import LeanVM.Guest.B2C.RunsConsec
import LeanVM.Guest.B2C.RunsFit
import LeanVM.Guest.Budget.BoundedR
import LeanVM.Guest.ChildShape
import LeanVM.Guest.Start

/-!
# `verify_sub` at the deployed instance, every node exact

`vs_completeRE`: `verify_sub` on a child `VsChildOk` holds of, at its announced stack log and rate, by a tree popping its
hints and exact on the memory, given `VsKidsExact` (`child_segments_steps`, `verify_sub_completeBTSE`).
`verifySubGoalsTBR_deployedX`: so for each child at the deployed instance (`VerifySubGoalsTBR`, `pvH`), with any fact
of the trees `vs_completeRE`'s conclusion carries; `verifySubGoalsTBR_deployedE`: with none.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (DeployedLimits ChildrenOk)
open LeanVM.Guest.B1 (CompleteAtDTBR Returns RunsConsec)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vsTsAny vkBound vsExpLin vsArgs VsWordsOs VsKidsExact)
open LeanVM.Guest.End (bytecode bytecode_length)
open LeanVM.Guest.Budget (deployedVsT)

@[expose] public section

/-- **`verify_sub` on a child `VsChildOk` holds of**, at its announced stack log (in `[20, 30]`) and rate, by a tree
popping the child's hints, stream by stream, every node exact, given `VsKidsExact`. -/
theorem vs_completeRE {bc : List K} (hbl : bc.length = 2 ^ 23) {fs : FnId → ℕ} {cert : FnId → V → ℕ}
    (hrf : Lift.RunsFit fs cert) (hcons : RunsConsec cert) (W : VsWordsOs fs)
    {Bvk κ : ℕ} (hκ : 16 ≤ κ) (hK : VsKidsExact fs cert κ W Bvk) (iv : Digest256) (c : Child)
    (sqE outE : ℕ) (Lin : Layout) (hok : VsChildOk bc iv c) (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin)
    (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE) (Returns [])
      (fun rd t ↦ ((20 ≤ (childShape bc c).1 ∧ (childShape bc c).1 ≤ 30 ∧
        vsTsAny fs W Bvk (childShape bc c).1 (childShape bc c).2 t) ∧
        SameStreams (t.pops coreProgram rd) (Hints.childHints bc iv c)) ∧
        t.Every (ExactAt coreProgram rd))
      (vsBoundAt W Bvk (childShape bc c).1 (childShape bc c).2) := by
  obtain ⟨S, hS⟩ := B1.VerifySub.child_segments_steps hbl iv c hok.1 hok.2.2.1 hok.2.2.2
  rw [childShape_of S.hann]
  exact (B1.VerifySub.verify_sub_completeBTSE hbl hrf hcons W hκ hK S hS hok.2.2.1 sqE outE Lin hok.2.1 hexp
    hout).mono le_rfl fun _ _ h ↦ ⟨⟨⟨S.hmu20, S.hmu30, h.1.1⟩, h.1.2⟩, h.2⟩

/-- **Each child's `verify_sub` call at the deployed instance, exact at every node, its tree with a fact `X`**,
within `vsBoundAt Count.vsWordsOs vkBound` at its announced stack log and rate, by a tree of `deployedVsT` popping its
hints, given `vs_completeRE`'s conclusion with `X` for every child. -/
theorem verifySubGoalsTBR_deployedX {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hr : NodeRelation bytecode iv s w) (hok : ChildrenOk bytecode iv w) {X : Reader → Tree → Prop}
    (hV : ∀ (c : Child) (sqE outE : ℕ) (Lin : Layout), VsChildOk bytecode iv c → (∀ q ∈ vsExpLin sqE, q ∈ Lin) →
      (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin →
      CompleteAtDTBR LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE)
        (Returns [])
        (fun rd t ↦ (((20 ≤ (childShape bytecode c).1 ∧ (childShape bytecode c).1 ≤ 30 ∧
          vsTsAny LeanVM.Guest.B2C.fs LeanVM.Guest.Count.vsWordsOs vkBound (childShape bytecode c).1
            (childShape bytecode c).2 t) ∧
          SameStreams (t.pops coreProgram rd) (Hints.childHints bytecode iv c)) ∧
          t.Every (ExactAt coreProgram rd)) ∧ X rd t)
        (vsBoundAt LeanVM.Guest.Count.vsWordsOs vkBound (childShape bytecode c).1 (childShape bytecode c).2)) :
    VerifySubGoalsTBR LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 0 iv s w
      (fun rd c t ↦ ((deployedVsT w c t ∧ SameStreams (t.pops coreProgram rd) (pvH bytecode iv w c)) ∧
        t.Every (ExactAt coreProgram rd)) ∧ X rd t)
      (childBv (vsBoundAt LeanVM.Guest.Count.vsWordsOs vkBound) w) := by
  intro c hc
  have hmem := List.getElem_mem hc
  set e := etB LeanVM.Guest.B2C.fs (mK0 (hData iv s w) LeanVM.Guest.B2C.fs 0) with he
  set outE := hP LeanVM.Guest.B2C.fs 0 iv s w 6 + 24 * c with hout
  have h := hV w.children[c] e outE
    (vsExpLin e ++ [(outE, BytecodeClaim.toWords w.children[c].freshClaim)])
    ⟨(hok _ hmem).stackLogAtLeastMinimum, (hok _ hmem).streamWithinCap,
      (hok _ hmem).verifies, (hok _ hmem).openingsAgree⟩
    (fun q hq => List.mem_append_left _ hq) (List.mem_append_right _ (List.mem_singleton_self _))
  have hB : vsBoundAt LeanVM.Guest.Count.vsWordsOs vkBound (childShape bytecode w.children[c]).1
      (childShape bytecode w.children[c]).2 = childBv (vsBoundAt LeanVM.Guest.Count.vsWordsOs vkBound) w c := by
    rw [childBv, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc, Option.map_some,
      Option.getD_some]
  rw [hB] at h
  replace h := h.mono (T' := fun rd t ↦ ((deployedVsT w c t ∧ SameStreams (t.pops coreProgram rd)
      (pvH bytecode iv w c)) ∧ t.Every (ExactAt coreProgram rd)) ∧ X rd t) le_rfl fun rd t ht ↦ ⟨⟨⟨fun _ ↦ ⟨by
        have := ht.1.1.1.1; have := ht.1.1.1.2.1; unfold B1.Whir.minOpenLog B1.Whir.openArms; omega, ht.1.1.1⟩, by
      rw [pvH, List.getElem?_eq_getElem hc, Option.map_some, Option.getD_some]; exact ht.1.1.2⟩, ht.1.2⟩, ht.2⟩
  have hbc := bytecode_length
  have hlen : ∀ a ∈ w.children, (BytecodeClaim.toWords a.freshClaim).length = 24 := fun a ha => by
    simp [BytecodeClaim.toWords, (kid_shapes hbc hr a ha).1, bytecodeVars]
  have e1 : (hm LeanVM.Guest.B2C.fs 0 iv s w).et = ofK (addressOfIndex e) := gen_pow_eq_ofK _
  have e3 : (hm LeanVM.Guest.B2C.fs 0 iv s w).a400 * gen ^ (24 * c) = ofK (addressOfIndex outE) := by
    rw [hout, ← gen_pow_eq_ofK, pow_add]; rfl
  show CompleteAtDTBR _ _ _ _ _ [_, _, _, _, (hm LeanVM.Guest.B2C.fs 0 iv s w).et,
    (hm LeanVM.Guest.B2C.fs 0 iv s w).a400 * gen ^ (24 * c)] _ _ _
  rw [e1, e3]
  refine completeAtDTBR_lin_mono (fun rd hM q hq => ?_) (fun i hi => ?_) (h.lowMono (by norm_num))
  · rcases List.mem_append.mp hq with hq | hq
    · rw [etL_eq] at hq
      exact hM q (List.mem_append_right _ hq)
    · rw [List.mem_singleton] at hq
      subst hq
      have r7 := reads_hLmain LeanVM.Guest.B2C.fs 0 iv s w hM (i := 6) (by omega)
      simp only [hOwn, List.getD_cons_succ, List.getD_cons_zero] at r7
      have := B1.Main.readsAt_flatMap_of w.children hlen r7 c hc
      rw [← gen_pow_eq_ofK, pow_add]
      exact this
  · obtain ⟨q, hq, h1, h2⟩ := hi
    rcases List.mem_append.mp hq with hq | hq
    · rw [etL_eq] at hq
      exact ⟨q, List.mem_append_right _ hq, h1, h2⟩
    · rw [List.mem_singleton] at hq
      subst hq
      simp only [hlen _ hmem] at h2
      have hk : 24 * c + (i - outE) < ((hOwn iv s w).getD 6 []).length := by
        simp only [hOwn, List.getD_cons_succ, List.getD_cons_zero]
        rw [length_flatMap_const _ _ 24 hlen]
        have : c + 1 ≤ w.children.length := hc
        omega
      have := region_buf LeanVM.Guest.B2C.fs 0 iv s w (i := 6) (by omega) hk
      rwa [show hP LeanVM.Guest.B2C.fs 0 iv s w 6 + (24 * c + (i - outE)) = i by omega] at this

/-- **Each child's `verify_sub` call at the deployed instance, exact at every node**, within
`vsBoundAt Count.vsWordsOs vkBound` at its announced stack log and rate, by a tree of `deployedVsT` popping its hints,
given `VsKidsExact` at `B2C.fs`. -/
theorem verifySubGoalsTBR_deployedE {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hK : VsKidsExact LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 LeanVM.Guest.Count.vsWordsOs vkBound)
    (hr : NodeRelation bytecode iv s w) (hok : ChildrenOk bytecode iv w) :
    VerifySubGoalsTBR LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 0 iv s w
      (fun rd c t ↦ (deployedVsT w c t ∧ SameStreams (t.pops coreProgram rd) (pvH bytecode iv w c)) ∧
        t.Every (ExactAt coreProgram rd))
      (childBv (vsBoundAt LeanVM.Guest.Count.vsWordsOs vkBound) w) := fun c hc =>
  (verifySubGoalsTBR_deployedX hr hok (X := fun _ _ => True) (fun c sqE outE Lin hok' hexp hout =>
    (vs_completeRE bytecode_length LeanVM.Guest.B2C.runsFit LeanVM.Guest.B2C.runsConsec
      LeanVM.Guest.Count.vsWordsOs le_rfl hK iv c sqE outE Lin hok' hexp hout).mono le_rfl fun _ _ h => ⟨h, trivial⟩)
    c hc).mono le_rfl fun _ _ h => h.1
end
end LeanVM.Guest.B1.Main
