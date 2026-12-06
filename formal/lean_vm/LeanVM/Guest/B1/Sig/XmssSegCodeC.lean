/-
  LeanVM.Guest.B1.Sig.XmssSegCodeC

  The codeword of leanXMSS's check inline in `main_loop2` completes: its `16` digit words hinted at
  the honest digits, their range checks, the `16` dispatches back to back, the digest's first cell
  their encoding and the target their sum.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSegCwC
public import LeanVM.Guest.B1.Sig.XmssSegArms
import LeanVM.Guest.B1.Sig.XmssBound
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
public import LeanVM.Guest.B1.Sig.XmssSegStepC
import LeanVM.Guest.B1.Sig.XmssStep
import LeanVM.Guest.B1.Sig.CodewordComplete
import LeanVM.Guest.B1.Sig.CwComplete
import LeanVM.Guest.B1.Sig.WotsGroupComplete
import LeanVM.Guest.Value.Bits

/-!
# The codeword in `main_loop2`, complete

* `armT_c` … `sCodewordT_c`, `sSt_c`, `sStart_c`, `sTip_c`: the codeword with `sW` is the one with
  the clamped step `sWc` (the chains `< 64`, the steps `< 3`, the powers `≤ 12` it uses);
* `groupArmsT_numBelow`, `sGroupMatch_numBelow`: a dispatch's values are numbered below its end;
* `sGroups_complete`: the dispatches complete in sequence, each by the arm of its honest digits;
* `sCodewordT_complete`: the codeword completes.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {C : CallRel} {rd : Reader}

/-! ## The clamped step -/

section clamp

variable (b : Nat)

theorem armT_c (slots : Nat → Nat → Nat) (first n : Nat) (fold : Bool) (prodIn encIn prodOut encOut : V)
    (k b' : Nat) (hn : first + n ≤ 64) (hd : n ≤ 4) :
    armT (sW b) slots first n fold prodIn encIn prodOut encOut k b' =
      armT (sWc b) slots first n fold prodIn encIn prodOut encOut k b' := by
  have h := sW_weq b
  have hp := sW_power b (j := digitSum k n) (by have := lx_digitSum_le k n; omega)
  have he : (sW b).enc = (sWc b).enc := rfl
  simp only [armT, armStride_weq h, hp, he]
  rw [walksT_weq h slots first k _ n 0 _ (by omega)]

theorem armsT_c (slots : Nat → Nat → Nat) (first n : Nat) (fold : Bool) (prodIn encIn prodOut encOut : V)
    (hn : first + n ≤ 64) (hd : n ≤ 4) : ∀ m k b',
    armsT (sW b) slots first n fold prodIn encIn prodOut encOut m k b' =
      armsT (sWc b) slots first n fold prodIn encIn prodOut encOut m k b'
  | 0, _, _ => rfl
  | m + 1, k, b' => by
      simp only [armsT]
      rw [armT_c b slots first n fold prodIn encIn prodOut encOut k b' hn hd,
        armsT_c slots first n fold prodIn encIn prodOut encOut hn hd m (k + 1)]

theorem armBase_c (slots : Nat → Nat → Nat) (first n : Nat) (fold : Bool) (prodIn encIn prodOut encOut : V)
    (hn : first + n ≤ 64) (hd : n ≤ 4) : ∀ k j b',
    armBase (sW b) slots first n fold prodIn encIn prodOut encOut k j b' =
      armBase (sWc b) slots first n fold prodIn encIn prodOut encOut k j b'
  | _, 0, _ => rfl
  | k, j + 1, b' => by
      simp only [armBase]
      rw [armT_c b slots first n fold prodIn encIn prodOut encOut k b' hn hd,
        armBase_c slots first n fold prodIn encIn prodOut encOut hn hd (k + 1) j]

theorem groupArmsT_c {p : Nat} (hp : p ≤ 15) (prodIn encIn : V) (vb : Nat) :
    groupArmsT (sW b) (4 * p) 4 (p == 0) prodIn encIn vb =
      groupArmsT (sWc b) (4 * p) 4 (p == 0) prodIn encIn vb := by
  have h := sW_weq b
  unfold groupArmsT
  rw [slotsT_weq h, prodT_weq h, encT_weq h, armsT_c b _ _ _ _ _ _ _ _ (by omega) le_rfl]

theorem sGroupsT_c (dg : Nat) : ∀ m p prod enc vb, p + m ≤ 16 →
    sGroupsT (sW b) dg m p prod enc vb = sGroupsT (sWc b) dg m p prod enc vb
  | 0, _, _, _, _, _ => rfl
  | m + 1, p, prod, enc, vb, hm => by
      have h := sW_weq b
      simp only [sGroupsT]
      rw [groupArmsT_c b (by omega), prodT_weq h, encT_weq h, slotsT_weq h,
        sGroupsT_c dg m (p + 1) _ _ _ (by omega)]

theorem sCodewordT_c (target : E) (d0 : V) (dg : Nat) :
    sCodewordT (sW b) target d0 dg = sCodewordT (sWc b) target d0 dg := by
  unfold sCodewordT
  rw [sGroupsT_c b dg 16 0 _ _ _ (by omega)]

theorem sSt_c (vb0 : Nat) : ∀ p, p ≤ 16 → sSt (sW b) vb0 p = sSt (sWc b) vb0 p
  | 0, _ => rfl
  | p + 1, hp => by
      have h := sW_weq b
      simp only [sSt]
      rw [sSt_c vb0 p (by omega), prodT_weq h, encT_weq h, groupArmsT_c b (by omega)]

theorem sStart_c (σ : Val) (dg vb0 : Nat) {i : Nat} (hi : i < 64) :
    sStart (sW b) σ dg vb0 i = sStart (sWc b) σ dg vb0 i := by
  have h := sW_weq b
  unfold sStart
  rw [sSt_c b vb0 (i / 4) (by omega), armStart_weq h, slotsT_weq h, prodT_weq h, encT_weq h,
    armBase_c b _ _ _ _ _ _ _ _ (by omega) le_rfl]

theorem sTip_c (vb0 : Nat) {i : Nat} (hi : i < 64) : sTip (sW b) vb0 i = sTip (sWc b) vb0 i := by
  unfold sTip
  rw [sSt_c b vb0 (i / 4) (by omega), slotsT_weq (sW_weq b)]

end clamp

/-! ## A dispatch's values, numbered below its end -/

/-- The arms of a group's dispatch are numbered below its end. -/
theorem groupArmsT_numBelow {W : WotsT} {B : Nat} (hW : StepShape W B) {first n : Nat} {fold : Bool}
    {prodIn encIn : V} {b : Nat} (hB : B ≤ b + 6) (hpi : NBv (b + 6) prodIn) (hei : NBv (b + 6) encIn)
    (hpw : ∀ j, NBv (b + 6) (W.power j)) :
    NumBelow (armB W first n fold prodIn encIn b (4 ^ n))
      (Stmt.valsArms (groupArmsT W first n fold prodIn encIn b).1) := by
  have h := groupD_numBelow (pre := []) (d := b) (first := first) (n := n) (fold := fold) hW hB le_rfl
    (.nil _) hpi hei (fun _ _ => hpw _)
  have hend : (groupD W first n fold prodIn encIn b [] b).2 = armB W first n fold prodIn encIn b (4 ^ n) := by
    simp only [groupD, groupArmsT]; rw [armsT_snd]; rfl
  rw [hend] at h
  intro v hv
  refine h v (mem_valsList_of_mem (s := .match_ (.n b) (groupArmsT W first n fold prodIn encIn b).1)
    (by simp [groupD]) (List.mem_cons_of_mem _ hv))

/-- A group's arms end past arm `0`'s outputs. -/
theorem groupArms_end_one (W : WotsT) (p : Nat) (prodIn encIn : V) (vb : Nat) :
    groupStart (p == 0) vb + chainOff W (4 * p) 4 + 2 ≤ armB W (4 * p) 4 (p == 0) prodIn encIn vb (4 ^ 4) := by
  rw [← armB_one W (4 * p) 4 (p == 0) prodIn encIn vb]
  exact armB_mono W _ _ _ _ _ _ (Nat.one_le_two_pow.trans (Nat.pow_le_pow_left (by norm_num) _))

/-- **A group's dispatch is numbered below its end.** -/
theorem sGroupMatch_numBelow {W : WotsT} {B : Nat} (hW : StepShape W B) {p vb d : Nat} {prodIn encIn : V}
    (hB : B ≤ vb + 6) (hd : d < vb + 6) (hpi : NBv (vb + 6) prodIn) (hei : NBv (vb + 6) encIn)
    (hpw : ∀ j, NBv (vb + 6) (W.power j)) :
    NumBelow (armB W (4 * p) 4 (p == 0) prodIn encIn vb (4 ^ 4))
      (Stmt.valsList [.match_ (.n d) (groupArmsT W (4 * p) 4 (p == 0) prodIn encIn vb).1]) := by
  have hge := armB_ge W (4 * p) 4 (p == 0) prodIn encIn vb (4 ^ 4)
  simp only [valsList_cons, valsList_nil, List.append_nil, Stmt.vals]
  exact NumBelow.cons ⟨d, by omega, rfl⟩
    (groupArmsT_numBelow (first := 4 * p) (n := 4) (fold := p == 0) hW hB hpi hei hpw)

/-! ## The groups' state -/

theorem sSt_step (W : WotsT) (v0 p : Nat) :
    (sSt W v0 p).2.2 + 6 + chainOff W (4 * p) 4 + 2 ≤ (sSt W v0 (p + 1)).2.2 + 6 := by
  rw [sSt_succ_end]
  have := groupArms_end_one W p (sSt W v0 p).1 (sSt W v0 p).2.1 (sSt W v0 p).2.2
  rw [groupStart_eq] at this
  omega

theorem sSt_mono (W : WotsT) (v0 p : Nat) : ∀ m, (sSt W v0 p).2.2 ≤ (sSt W v0 (p + m)).2.2
  | 0 => le_rfl
  | m + 1 => by
      have := sSt_mono W v0 p m
      have := sSt_step W v0 (p + m)
      rw [show p + (m + 1) = p + m + 1 by omega]
      omega

theorem sSt_in (W : WotsT) (v0 : Nat) : ∀ p,
    NBv ((sSt W v0 p).2.2 + 6) (sSt W v0 p).1 ∧ NBv ((sSt W v0 p).2.2 + 6) (sSt W v0 p).2.1
  | 0 => ⟨⟨0, by simp [sSt], rfl⟩, ⟨0, by simp [sSt], rfl⟩⟩
  | p + 1 => by
      have := sSt_step W v0 p
      refine ⟨⟨_, ?_, rfl⟩, ⟨_, ?_, rfl⟩⟩ <;> simp only [groupStart_eq] <;> omega

/-! ## The dispatches, in sequence -/

section groups

variable {W : WotsT} {B : Nat} {good : Val → Prop} (hW : StepShape W B) (hc : GoodStable B good)
  (hWa : StepAtoms W) {dg v0 : Nat} (hB : B ≤ v0 + 6) (hdg : dg + 16 ≤ v0 + 6) (hpw : ∀ j, NBv B (W.power j))
  (K : Nat → Nat) (hK : ∀ p < 16, K p < 256) (vals : Nat → E)
include hW hc hWa hB hdg hpw hK

/-- Chain `4q + t`'s start, in the arm of group `q`'s digits. -/
def sgPos (W : WotsT) (v0 : Nat) (K : Nat → Nat) (q t : Nat) : V :=
  grpPos W (4 * q) 4 (q == 0) (sSt W v0 q).1 (sSt W v0 q).2.1 (sSt W v0 q).2.2 (K q) t

omit hW hc hWa hB hdg hpw hK in
theorem sgPos_lt {W : WotsT} {v0 : Nat} {K : Nat → Nat} {q t : Nat} (hk : K q < 256) (ht : t < 4) :
    ∃ j, sgPos W v0 K q t = .n j ∧ (sSt W v0 q).2.2 + 6 ≤ j ∧ j < (sSt W v0 (q + 1)).2.2 + 6 := by
  obtain ⟨j, e, h1, h2, -⟩ := grpPos_spec W (4 * q) 4 (q == 0) (sSt W v0 q).1 (sSt W v0 q).2.1
    (sSt W v0 q).2.2 (K q) t hk ht
  rw [← sSt_succ_end] at h2
  exact ⟨j, e, h1, h2⟩

omit hW hc hWa hB hdg hpw hK in
theorem sgTip_lt (W : WotsT) (v0 : Nat) {q t : Nat} (ht : t < 4) :
    (sSt W v0 q).2.2 + 6 ≤ slotsT W (4 * q) (q == 0) (sSt W v0 q).2.2 t 2 ∧
      slotsT W (4 * q) (q == 0) (sSt W v0 q).2.2 t 2 < (sSt W v0 (q + 1)).2.2 + 6 := by
  have hs := slot_bounds W (4 * q) (q == 0) (sSt W v0 q).2.2 t 2 (by norm_num)
  have h3 : chainOff W (4 * q) (t + 1) ≤ chainOff W (4 * q) 4 := chainOff_mono W _ (by omega)
  have := sSt_step W v0 q
  rw [groupStart_eq] at hs
  constructor <;> simp_all <;> omega

/-- What the dispatches `p ..< p + m` establish: the step's reads, and per group its chains' starts
loaded. -/
def SgPost (W : WotsT) (good : Val → Prop) (v0 : Nat) (K : Nat → Nat) (vals : Nat → E) (p m : Nat) (σ : Val) :
    Prop :=
  good σ ∧ ∀ q, p ≤ q → q < p + m → ∀ t < 4, σ (sgPos W v0 K q t) = vals (4 * q + t)

/-- **The dispatches `p ..< p + m` complete**, each by the arm of its digits `K q`, the digit words
loaded. -/
theorem sGroups_complete : ∀ m p, p + m ≤ 16 → ∀ σ, good σ →
    (∀ q < 16, σ (.n (dg + q)) = ofK (addressOfIndex (K q))) →
    Completes C rd ((sSt W v0 p).2.2 + 6) ((sSt W v0 (p + m)).2.2 + 6)
      ((List.range m).map fun q => sgMatch W dg v0 (p + q)) σ (SgPost W good v0 K vals p m)
  | 0, p, _, σ, hg, _ => ⟨σ, Ext.refl _ _ _, ⟨hg, fun q h1 h2 => by omega⟩, fun _ _ hn => hn⟩
  | m + 1, p, hpm, σ, hg, hx => by
      have hvp := sSt_mono W v0 0 p
      simp only [Nat.zero_add, sSt] at hvp
      have hBp : B ≤ (sSt W v0 p).2.2 + 6 := by omega
      obtain ⟨hpi, hei⟩ := sSt_in W v0 p
      have hpwp : ∀ j, NBv ((sSt W v0 p).2.2 + 6) (W.power j) := fun j => (hpw j).mono' hBp
      have hkp : K p < 4 ^ 4 := hK p (by omega)
      obtain ⟨hkl, harm⟩ := groupArmsT_getElem W (p == 0) (sSt W v0 p).1 (sSt W v0 p).2.1
        (sSt W v0 p).2.2 (first := 4 * p) hkp
      have hend := sSt_succ_end W v0 p
      have hhead := matchArm_complete (C := C) (rd := rd) (hW.mono hBp) (hc.mono hBp) hWa
        (first := 4 * p) (Ee := (sSt W v0 (p + 1)).2.2 + 6) (d := dg + p) hkp le_rfl hpi hei (hpwp _) hkl harm
        (le_of_eq hend.symm) (by omega) (fun t => vals (4 * p + t)) σ hg (hx p (by omega))
      have hnb := sGroupMatch_numBelow hW (p := p) (d := dg + p) hBp (by omega) hpi hei hpwp
      rw [← hend] at hnb
      have hl : (List.range (m + 1)).map (fun q => sgMatch W dg v0 (p + q)) =
          [sgMatch W dg v0 p] ++ (List.range m).map (fun q => sgMatch W dg v0 (p + 1 + q)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, List.singleton_append]
        congr 1
        exact List.map_congr_left fun q _ => by
          simp only [Function.comp_apply, show p + (q + 1) = p + 1 + q by omega]
      have hm1 := sSt_mono W v0 (p + 1) m
      have hp1 := sSt_mono W v0 p 1
      rw [hl, show p + (m + 1) = p + 1 + m by omega]
      refine Completes.append (m := (sSt W v0 (p + 1)).2.2 + 6) (by omega) (by omega) hnb hhead
        (fun σ1 he1 hq1 => ?_)
      have hx1 : ∀ q < 16, σ1 (.n (dg + q)) = ofK (addressOfIndex (K q)) := fun q hq => by
        rw [he1.apply (Or.inl (by omega))]; exact hx q hq
      have ih := sGroups_complete m (p + 1) (by omega) σ1 hq1.1 hx1
      refine (ih.keep (Q := fun σ => ∀ t < 4, σ (sgPos W v0 K p t) = vals (4 * p + t))
        (Q' := fun σ => ∀ t < 4, σ (sgPos W v0 K p t) = vals (4 * p + t))
        hq1.2.1 (fun σ' he' hq t ht => ?_)).mono le_rfl le_rfl
        (fun σ' ⟨⟨hg', hr⟩, hq'⟩ => ⟨hg', fun q h1 h2 => ?_⟩)
      · obtain ⟨j, ej, -, hj⟩ := sgPos_lt (W := W) (v0 := v0) (K := K) (q := p) (hK p (by omega)) ht
        rw [ej, he'.apply (Or.inl hj), ← ej]
        exact hq t ht
      · rcases Nat.lt_or_ge q (p + 1) with hq | hq
        · obtain rfl : q = p := by omega
          exact hq'
        · exact hr q hq (by omega)

omit hc hWa hK in
theorem sGroups_numBelow : ∀ m p, p + m ≤ 16 →
    NumBelow ((sSt W v0 (p + m)).2.2 + 6)
      (Stmt.valsList ((List.range m).map fun q => sgMatch W dg v0 (p + q)))
  | 0, _, _ => NumBelow.nil _
  | m + 1, p, hpm => by
      have hvp := sSt_mono W v0 0 p
      simp only [Nat.zero_add, sSt] at hvp
      have hBp : B ≤ (sSt W v0 p).2.2 + 6 := by omega
      obtain ⟨hpi, hei⟩ := sSt_in W v0 p
      have hnb := sGroupMatch_numBelow hW (p := p) (d := dg + p) hBp (by omega) hpi hei
        (fun j => (hpw j).mono' hBp)
      rw [← sSt_succ_end] at hnb
      have hm1 := sSt_mono W v0 (p + 1) m
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, valsList_cons]
      have ih := sGroups_numBelow m (p + 1) (by omega)
      rw [show p + 1 + m = p + (m + 1) by omega] at ih hm1
      have h' : NumBelow ((sSt W v0 (p + (m + 1))).2.2 + 6) (sgMatch W dg v0 p).vals := by
        have := hnb.mono (show (sSt W v0 (p + 1)).2.2 + 6 ≤ (sSt W v0 (p + (m + 1))).2.2 + 6 by omega)
        rwa [valsList_cons, valsList_nil, List.append_nil] at this
      refine h'.append ?_
      refine (List.map_congr_left fun q _ => ?_) ▸ ih
      simp only [Function.comp_apply, show p + 1 + q = p + (q + 1) by omega]

end groups

/-! ## The digit words' range checks -/

theorem digitChecks_numBelow {dg : Nat} : ∀ m, NumBelow (dg + 16 + 4 * m)
    (Stmt.valsList ((List.range m).flatMap fun p => rangeS (.n (dg + p)) bound255 (dg + 16 + 4 * p)))
  | 0 => NumBelow.nil _
  | m + 1 => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, valsList_append]
      refine ((digitChecks_numBelow m).mono (by omega)).append ?_
      intro v hv
      revert hv
      simp only [rangeS, cst, valsList_cons, valsList_nil, Stmt.vals, Atom.vals, List.append_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, by omega, rfl⟩

theorem digitChecks_complete {dg : Nat} {K : Nat → Nat} (hm : MemOK rd 256) (hK : ∀ p < 16, K p < 256) :
    ∀ m, m ≤ 16 → ∀ σ : Val, (∀ q < 16, σ (.n (dg + q)) = ofK (addressOfIndex (K q))) →
    Completes C rd (dg + 16) (dg + 16 + 4 * m) ((List.range m).flatMap fun p =>
      rangeS (.n (dg + p)) bound255 (dg + 16 + 4 * p)) σ (fun _ => True)
  | 0, _, σ, _ => ⟨σ, Ext.refl _ _ _, trivial, fun _ _ hn => hn⟩
  | m + 1, hm16, σ, hx => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hnb := digitChecks_numBelow (dg := dg) m
      refine Completes.append (m := dg + 16 + 4 * m) (by omega) (by omega) hnb
        (digitChecks_complete hm hK m (by omega) σ hx) (fun σ1 he1 _ => ?_)
      have hx1 : σ1 (.n (dg + m)) = ofK (addressOfIndex (K m)) := by
        rw [he1.apply (Or.inl (by omega))]; exact hx m (by omega)
      rw [show dg + 16 + 4 * (m + 1) = dg + 16 + 4 * m + 4 by omega, bound255_eq]
      exact rangeS_complete (K := 256) hm le_rfl (hK m (by omega)) σ1 (.n (dg + m))
        ⟨dg + m, by omega, rfl⟩ hx1

/-! ## The codeword's values -/

/-- Chain `i`'s start, read with the honest digits, is its start in the arm of those digits. -/
theorem sStart_eq_sgPos (W : WotsT) (σ : Val) {dg v0 : Nat} {K : Nat → Nat} (hK : ∀ p < 16, K p < 256)
    (hx : ∀ q < 16, σ (.n (dg + q)) = ofK (addressOfIndex (K q))) {i : Nat} (hi : i < 64) :
    sStart W σ dg v0 i = sgPos W v0 K (i / 4) (i % 4) := by
  have hq : i / 4 < 16 := by omega
  have hk : sK σ dg (i / 4) = K (i / 4) := logG_eq (bound := 256) (hK _ hq) (by norm_num) (hx _ hq)
  unfold sStart sgPos grpPos armB
  rw [hk]

/-! ## The codeword -/

theorem sCodewordT_fst (W : WotsT) (target : E) (d0 : V) (dg : Nat) :
    (sCodewordT W target d0 dg).1 = [hintW "lx_digits" (runV dg 16)] ++ (sDigitChecks dg ++
      ([cst (dg + 80) closeLane] ++ ((List.range 16).map (fun q => sgMatch W dg (dg + 75) q) ++
        [copyS d0 (sSt W (dg + 75) 16).2.1, cst ((sSt W (dg + 75) 16).2.2 + 6) target,
          .atom (.assertEq (sSt W (dg + 75) 16).1 (.n ((sSt W (dg + 75) 16).2.2 + 6)))]))) := by
  have hgs := sGroupsT_eq W dg (dg + 75) 16 0
  simp only [Nat.zero_add] at hgs
  have hgs' : (sGroupsT W dg 16 0 (.n (val% «main_loop2» "xi")) (.n (val% «main_loop2» "xi")) (dg + 75)).2 = _ := hgs
  have hf := sGroupsT_fst W dg (dg + 75) 16 0
  simp only [Nat.zero_add] at hf
  have hf' : (sGroupsT W dg 16 0 (.n (val% «main_loop2» "xi")) (.n (val% «main_loop2» "xi")) (dg + 75)).1 = _ := hf
  unfold sCodewordT
  simp only [List.append_assoc]
  rw [hgs', hf']

theorem sCodewordT_snd (W : WotsT) (target : E) (d0 : V) (dg : Nat) :
    (sCodewordT W target d0 dg).2.1 = (sSt W (dg + 75) 16).2.2 + 6 + 1 := by
  have hgs := sGroupsT_eq W dg (dg + 75) 16 0
  simp only [Nat.zero_add] at hgs
  have hgs' : (sGroupsT W dg 16 0 (.n (val% «main_loop2» "xi")) (.n (val% «main_loop2» "xi")) (dg + 75)).2 = _ := hgs
  unfold sCodewordT
  simp only
  rw [hgs']

/-- **The codeword of `main_loop2` completes**: its digit words hinted at the honest digits `K`, its
dispatches taking their arms, the chains' starts `vals` loaded, the digest's first cell `d0` the
digits' base-4 number and the target `g` to their sum. -/
theorem sCodewordT_complete {W : WotsT} {B : Nat} {good : Val → Prop} (hW : StepShape W B)
    (hc : GoodStable B good) (hWa : StepAtoms W) {F : Val → Nat → Nat → E → E}
    (hss : ∀ σ, good σ → StepSound rd σ W (F σ)) (hpow : ∀ σ, good σ → ∀ s < 13, σ (W.power s) = gen ^ s)
    {target : E} {d0 : V} {dg : Nat} (hB : B ≤ dg) (hpw : ∀ j, NBv B (W.power j)) (hm : MemOK rd 256)
    (K : Nat → Nat) (hK : ∀ p < 16, K p < 256) (vals : Nat → E) (hd0 : NBv dg d0) (σ : Val) (hg : good σ)
    (hsum : gen ^ (∑ i ∈ Finset.range 64, lxDigit K i) = target)
    (hd0v : σ d0 = lit (∑ i ∈ Finset.range 64, lxDigit K i * 4 ^ i))
    (hE : ∀ first n k, W.enc first n k = k * 4 ^ first := by intros; rfl) :
    Completes C rd dg (sCodewordT W target d0 dg).2.1 (sCodewordT W target d0 dg).1 σ
      (fun σ' => good σ' ∧ (∀ q < 16, σ' (.n (dg + q)) = ofK (addressOfIndex (K q))) ∧
        ∀ i < 64, σ' (sStart W σ' dg (dg + 75) i) = vals i) := by
  rw [sCodewordT_fst, sCodewordT_snd]
  have h16 : dg + 75 ≤ (sSt W (dg + 75) 16).2.2 := sSt_mono W (dg + 75) 0 16
  set c := (sSt W (dg + 75) 16).2.2 + 6 with hcdef
  set σr := updRun σ dg 16 (fun p => ofK (addressOfIndex (K p))) with hσr
  have her : Ext dg (dg + 16) σ σr := updRun_ext σ dg 16 _
  have hxr : ∀ q < 16, σr (.n (dg + q)) = ofK (addressOfIndex (K q)) := fun q hq => updRun_at σ dg 16 _ hq
  have hgr : good σr := hc σ σr (fun j hj => (her.agree j (by omega))) hg
  have hd0r : σr d0 = σ d0 := by obtain ⟨j, hj, rfl⟩ := hd0; exact her.apply (Or.inl hj)
  refine Completes.reload (her.mono le_rfl (by omega)) ?_
  -- the hint
  refine Completes.append (m := dg + 16) (by omega) (by omega)
    (by
      rw [valsList_hint]
      intro v hv
      obtain ⟨j, hj, rfl⟩ := mem_runV.mp hv
      exact ⟨_, by omega, rfl⟩)
    (hintKeep_complete σr "lx_digits" (runV dg 16) dg (dg + 16)) (fun σ1 _ e1 => ?_)
  subst e1
  -- the range checks
  refine Completes.append (m := dg + 80) (by omega) (by omega) (digitChecks_numBelow (dg := dg) 16)
    (digitChecks_complete (C := C) hm hK 16 le_rfl σr hxr) (fun σ2 he2 _ => ?_)
  have hx2 : ∀ q < 16, σ2 (.n (dg + q)) = ofK (addressOfIndex (K q)) := fun q hq => by
    rw [he2.apply (Or.inl (by omega))]; exact hxr q hq
  have hg2 : good σ2 := hc σr σ2 (fun j hj => he2.agree j (by omega)) hgr
  have hd02 : σ2 d0 = σ d0 := by
    obtain ⟨j, hj, rfl⟩ := hd0; rw [he2.apply (Or.inl (by omega))]; exact hd0r
  -- the hoisted constant
  refine Completes.append (m := dg + 81) (by omega) (by omega)
    (by intro v hv; simp only [cst, valsList_cons, valsList_nil, Stmt.vals, Atom.vals, List.append_nil,
      List.mem_singleton] at hv; exact ⟨_, by omega, hv⟩)
    (cst_complete σ2 (dg + 80) closeLane) (fun σ3 he3 _ => ?_)
  have hx3 : ∀ q < 16, σ3 (.n (dg + q)) = ofK (addressOfIndex (K q)) := fun q hq => by
    rw [he3.apply (Or.inl (by omega))]; exact hx2 q hq
  have hg3 : good σ3 := hc σ2 σ3 (fun j hj => he3.agree j (by omega)) hg2
  have hd03 : σ3 d0 = σ d0 := by
    obtain ⟨j, hj, rfl⟩ := hd0; rw [he3.apply (Or.inl (by omega))]; exact hd02
  -- the dispatches
  have hgc : Completes C rd (dg + 81) c ((List.range 16).map fun q => sgMatch W dg (dg + 75) q) σ3 _ :=
    (sGroups_complete (C := C) (rd := rd) hW hc hWa (dg := dg) (v0 := dg + 75) (by omega) (by omega)
      hpw K hK vals 16 0 (by omega) σ3 hg3 hx3).withHolds
  have hnbg : NumBelow c (Stmt.valsList ((List.range 16).map fun q => sgMatch W dg (dg + 75) q)) :=
    sGroups_numBelow hW (dg := dg) (v0 := dg + 75) (by omega) (by omega) hpw 16 0 (by omega)
  refine Completes.append (m := c) (by omega) (by omega) hnbg hgc (fun σ4 he4 hp4 => ?_)
  obtain ⟨⟨hg4, hpost⟩, hh4⟩ := hp4
  have hx4 : ∀ q < 16, σ4 (.n (dg + q)) = ofK (addressOfIndex (K q)) := fun q hq => by
    rw [he4.apply (Or.inl (by omega))]; exact hx3 q hq
  have hd04 : σ4 d0 = σ d0 := by
    obtain ⟨j, hj, rfl⟩ := hd0; rw [he4.apply (Or.inl (by omega))]; exact hd03
  -- the values the dispatches fold
  have hgs := sGroupsT_fst W dg (dg + 75) 16 0
  simp only [Nat.zero_add] at hgs
  have hgok := (sGroupsT_sound (rd := rd) (σ := σ4) (C := C) (kret := fun _ => True) (rest := []) hWa dg
    (dg + 75) 16 0 (by rw [List.append_nil, hgs]; exact hh4)).2
  obtain ⟨hprod, henc⟩ := sGroups_vals (hss σ4 hg4) (hpow σ4 hg4) (fun p hp => by simpa using hgok p hp) hE
  have hk4 : ∀ i < 64, lxDigit (sK σ4 dg) i = lxDigit K i := fun i hi => by
    unfold lxDigit sK
    rw [logG_eq (bound := 256) (hK _ (by omega)) (by norm_num) (hx4 _ (by omega))]
  rw [Finset.sum_congr rfl fun i hi => hk4 i (Finset.mem_range.mp hi), hsum] at hprod
  rw [Finset.sum_congr rfl fun i hi => by rw [hk4 i (Finset.mem_range.mp hi)], ← hd0v, ← hd04] at henc
  -- the checks
  obtain ⟨hpi16, hei16⟩ := sSt_in W (dg + 75) 16
  have hext : Ext c (c + 1) σ4 (upds σ4 [(c, target)]) := upds_ext σ4 _ (by simp)
  have hpv : upds σ4 [(c, target)] (sSt W (dg + 75) 16).1 = target := by
    obtain ⟨j, hj, e⟩ := hpi16; rw [e, hext.apply (Or.inl hj), ← e, hprod]
  have hev : upds σ4 [(c, target)] (sSt W (dg + 75) 16).2.1 = σ4 d0 := by
    obtain ⟨j, hj, e⟩ := hei16; rw [e, hext.apply (Or.inl hj), ← e, henc]
  have hdv : upds σ4 [(c, target)] d0 = σ4 d0 := by
    obtain ⟨j, hj, rfl⟩ := hd0; exact hext.apply (Or.inl (by omega))
  have hx5 : ∀ q < 16, upds σ4 [(c, target)] (.n (dg + q)) = ofK (addressOfIndex (K q)) := fun q hq => by
    rw [hext.apply (Or.inl (by omega))]; exact hx4 q hq
  refine completes_atoms rfl hext ⟨hc _ _ (fun j hj => hext.agree j (by omega)) hg4,
    hx5, fun i hi => ?_⟩ (fun a ha => ?_)
  · have ht : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hle := sSt_mono W (dg + 75) (i / 4 + 1) (16 - (i / 4 + 1))
    rw [show i / 4 + 1 + (16 - (i / 4 + 1)) = 16 by omega] at hle
    have hst := hpost (i / 4) (by omega) (by omega)
    rw [sStart_eq_sgPos W _ hK hx5 hi]
    obtain ⟨j, ej, -, hj⟩ := sgPos_lt (W := W) (v0 := dg + 75) (K := K) (q := i / 4) (hK _ (by omega)) ht
    rw [ej, hext.apply (Or.inl (by omega)), ← ej, hst _ ht, show 4 * (i / 4) + i % 4 = i by omega]
  · simp only [copyS, cst, List.mem_cons, Stmt.atom.injEq, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · show upds σ4 [(c, target)] d0 = upds σ4 [(c, target)] (sSt W (dg + 75) 16).2.1
      rw [hdv, hev]
    · exact upds_cons_self σ4 c target []
    · show upds σ4 [(c, target)] _ + upds σ4 [(c, target)] (.n c) = 0
      rw [hpv, upds_cons_self]
      exact e_add_self _

end
end LeanVM.Guest.B1.Sig
