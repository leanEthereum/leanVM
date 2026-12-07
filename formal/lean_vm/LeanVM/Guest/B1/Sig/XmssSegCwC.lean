/-
  LeanVM.Guest.B1.Sig.XmssSegCwC

  The dispatches of leanXMSS's codeword inline in `main_loop2` complete: a group's dispatch
  completes by the arm of its honest digits.
-/

module

import LeanVM.Guest.B1.Sig.WotsGroupComplete
public import LeanVM.Guest.B1.Sig.XmssSegArms
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
public import LeanVM.Guest.B1.Sig.CwKeep
import LeanVM.Guest.B1.Sig.CwComplete

/-!
# The codeword's dispatches, complete

* `matchArm_complete`: a dispatch on `d` whose arm `k` is `armT`'s from `armB … k`, its chains'
  starts `vals` loaded: the arm's atoms and its starts kept, the step's reads
  (`good`) kept;
* `sgMatch`, `sGroupsT_fst`: the groups' dispatches, each over `groupArmsT`'s arms;
* `sSt_succ_end`, `groupArmsT_getElem`: a group's end and its arm `k`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value

@[expose] public section

variable {C : CallRel} {rd : Reader}

/-! ## A group's dispatch -/

/-- **A group's dispatch completes** by arm `k`, `armT`'s from `armB … k`, its starts `vals`
loaded, the dispatch's end `Ee` past the arms. -/
theorem matchArm_complete {W : WotsT} {B : Nat} {good : Val → Prop} (hW : StepShape W B)
    (hc : GoodStable B good) (hWa : StepAtoms W) {first n : Nat} {fold : Bool} {prodIn encIn : V}
    {b k d Ee : Nat} {arms : List (List Stmt)} (hk : k < 4 ^ n) (hB : B ≤ b + 6) (hpi : NBv B prodIn)
    (hei : NBv B encIn) (hpw : NBv B (W.power (digitSum k n))) (hkl : k < arms.length)
    (harm : arms[k] = (armT W (slotsT W first fold b) first n fold prodIn encIn (prodT W first fold n b)
      (encT W first fold n b) k (armB W first n fold prodIn encIn b k)).1)
    (hE : armB W first n fold prodIn encIn b (4 ^ n) ≤ Ee) (hd : d < b + 6) (vals : Nat → E)
    (σ : Val) (hg : good σ)
    (hx : σ (.n d) = ofK (addressOfIndex k)) :
    Completes C rd (b + 6) Ee [.match_ (.n d) arms] σ
      (fun σ' => good σ' ∧ (∀ t < n, σ' (grpPos W first n fold prodIn encIn b k t) = vals t) ∧
        AtomsHold rd σ' (armT W (slotsT W first fold b) first n fold prodIn encIn (prodT W first fold n b)
          (encT W first fold n b) k (armB W first n fold prodIn encIn b k)).1) := by
  set σr := sLoad (grpPos W first n fold prodIn encIn b k) vals σ n with hσr
  have hpos : ∀ t < n, ∃ j, grpPos W first n fold prodIn encIn b k t = .n j ∧ b + 6 ≤ j ∧
      j < armB W first n fold prodIn encIn b (4 ^ n) := fun t ht => by
    obtain ⟨j, e, h1, h2, -⟩ := grpPos_spec W first n fold prodIn encIn b k t hk ht
    exact ⟨j, e, h1, h2⟩
  have hext : Ext (b + 6) (armB W first n fold prodIn encIn b (4 ^ n)) σ σr := fun v hv =>
    sLoad_other _ _ σ n fun t ht e => by
      obtain ⟨j, ej, h1, h2⟩ := hpos t ht
      rw [ej] at e
      exact hv j h1 h2 e
  have hat : ∀ t < n, σr (grpPos W first n fold prodIn encIn b k t) = vals t :=
    sLoad_at _ vals σ n (fun a c h1 h2 => grpPos_ne hk h1 h2)
  have hgr : good σr := hc _ _ (fun j hj => (hext.apply (Or.inl (by omega))).symm) hg
  have hxr : σr (.n d) = ofK (addressOfIndex k) := by rw [hext.apply (Or.inl hd)]; exact hx
  refine Completes.reload (hext.mono le_rfl hE) (match_complete hkl ⟨d, hd, rfl⟩ hxr ?_)
  rw [harm]
  obtain ⟨σ', he', hp', hh'⟩ := groupArm_complete (C := C) (rd := rd) (first := first) (n := n)
    (fold := fold) (prodIn := prodIn) (encIn := encIn) (b := b) (k := k) hW hk hB hpi hei hpw σr
  refine ⟨σ', he'.mono le_rfl hE, ⟨hc _ _ (fun j hj => (he'.apply (Or.inl (by omega))).symm) hgr,
    fun t ht => ?_, atomsHold_of_holdsList (armT_atoms hWa ..)
      (hh' True (fun _ => True) trivial)⟩, hh'⟩
  obtain ⟨j, ej, -⟩ := hpos t ht
  rw [hp'.1, ej, fwd_hint_keep _ σr hp'.2
    (armStart_mem W (slotsT W first fold b) first n fold prodIn encIn (prodT W first fold n b) (encT W first fold n b) k
      (armB W first n fold prodIn encIn b k) ht) (.n j) (by rw [← ej]; exact List.mem_singleton_self _),
    ← ej, hat t ht]

/-! ## The groups' state -/

/-- Group `p`'s dispatch. -/
def sgMatch (W : WotsT) (dg v0 p : Nat) : Stmt :=
  .match_ (.n (dg + p))
    (groupArmsT W (4 * p) 4 (p == 0) (sSt W v0 p).1 (sSt W v0 p).2.1 (sSt W v0 p).2.2).1

theorem sGroupsT_fst (W : WotsT) (dg v0 : Nat) : ∀ m p,
    (sGroupsT W dg m p (sSt W v0 p).1 (sSt W v0 p).2.1 (sSt W v0 p).2.2).1 =
      (List.range m).map (fun q => sgMatch W dg v0 (p + q))
  | 0, _ => rfl
  | m + 1, p => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [sGroupsT]
      have := sGroupsT_fst W dg v0 m (p + 1)
      simp only [sSt] at this ⊢
      rw [this]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp_apply, show p + 1 + q = p + (q + 1) by omega]

theorem groupArmsT_snd (W : WotsT) (first n : Nat) (fold : Bool) (prodIn encIn : V) (b : Nat) :
    (groupArmsT W first n fold prodIn encIn b).2 = armB W first n fold prodIn encIn b (4 ^ n) := by
  simp only [groupArmsT]
  rw [armsT_snd]
  rfl

theorem armB_ge (W : WotsT) (first n : Nat) (fold : Bool) (prodIn encIn : V) (b k : Nat) :
    b + 6 ≤ armB W first n fold prodIn encIn b k := by
  rw [← armB_zero W first n fold prodIn encIn b]
  exact armB_mono W first n fold prodIn encIn b (Nat.zero_le _)

/-- Group `p + 1`'s base: group `p`'s arms' end. -/
theorem sSt_succ_end (W : WotsT) (v0 p : Nat) :
    (sSt W v0 (p + 1)).2.2 + 6 =
      armB W (4 * p) 4 (p == 0) (sSt W v0 p).1 (sSt W v0 p).2.1 (sSt W v0 p).2.2 (4 ^ 4) := by
  have := armB_ge W (4 * p) 4 (p == 0) (sSt W v0 p).1 (sSt W v0 p).2.1 (sSt W v0 p).2.2 (4 ^ 4)
  simp only [sSt, groupArmsT_snd]
  omega

/-- Arm `k` of a group's dispatch is `armT`'s from `armB … k`. -/
theorem groupArmsT_getElem (W : WotsT) {first n k : Nat} (fold : Bool) (prodIn encIn : V) (b : Nat)
    (hk : k < 4 ^ n) :
    ∃ h : k < (groupArmsT W first n fold prodIn encIn b).1.length,
      (groupArmsT W first n fold prodIn encIn b).1[k] =
        (armT W (slotsT W first fold b) first n fold prodIn encIn (prodT W first fold n b) (encT W first fold n b) k
          (armB W first n fold prodIn encIn b k)).1 := by
  have hl : k < (groupArmsT W first n fold prodIn encIn b).1.length := by
    simp only [groupArmsT, armsT_length]; exact hk
  refine ⟨hl, ?_⟩
  simp only [groupArmsT]
  rw [armsT_getElem]
  simp only [Nat.zero_add]
  rfl

end
end LeanVM.Guest.B1.Sig
