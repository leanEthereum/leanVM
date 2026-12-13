/-
  Guest.Functions.VerifySub.FsMono

  From `verify_sub`'s honest callees' names, bounds and predicates (`vsNamesA`, `vsBsE`, `vsPsE`) to its
  callees' trees at one stack log (`vsTsAny`) within `vsBoundAt`.
-/

module

public import Guest.Functions.VerifySub.KidsV
public import Guest.Functions.VerifySub.KidsA
public import Guest.Functions.VerifySub.BoundsB
public import Guest.Functions.Exact.FlatShape
import Mathlib.Tactic.IntervalCases

/-!
# `verify_sub`'s callees, at the deployed bounds

`namedP_monoB`: named trees within larger bounds and weaker predicates. `vs_namesA_eq`: the honest callees'
names are `vsNames`. `vsBsE_le`: their bounds within `vsBsAt`. `vsPsE_le`: their predicates imply `vsPs`.
`vs_tsAny_of`: so a flat node of them is a `vsTsAny` node, and `vs_bound_le` its frame within `vsBoundAt`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-- **Named trees within larger bounds, of weaker predicates.** -/
theorem namedP_monoB {fs : FnId → ℕ} : ∀ (ns : List FnId) (Bs Bs' : List ℕ) (Ps Ps' : List (Tree → Prop)),
    List.Forall₂ (· ≤ ·) Bs Bs' → List.Forall₂ (fun P P' ↦ ∀ t, P t → P' t) Ps Ps' →
    List.Forall₂ (fun T T' ↦ ∀ t, T t → T' t) (namedP fs ns Bs Ps) (namedP fs ns Bs' Ps')
  | n :: ns, b :: Bs, b' :: Bs', P :: Ps, P' :: Ps', .cons hb hbs, .cons h hs =>
    .cons (fun t ht ↦ ⟨⟨ht.1.1, ht.1.2.trans hb⟩, h t ht.2⟩) (namedP_monoB ns Bs Bs' Ps Ps' hbs hs)
  | [], _, _, _, _, _, _ => by simp [namedP]
  | _ :: _, [], [], _, _, _, _ => by simp [namedP]
  | _ :: _, _ :: _, _ :: _, [], [], _, _ => by simp [namedP]

theorem forall₂_sum_le : ∀ {l l' : List ℕ}, List.Forall₂ (· ≤ ·) l l' → l.sum ≤ l'.sum
  | [], [], .nil => le_rfl
  | _ :: _, _ :: _, .cons h hs => by
    simp only [List.sum_cons]; exact Nat.add_le_add h (forall₂_sum_le hs)

/-- `squeeze_point_from`'s arm at the stack log `μ`. -/
theorem spfName_getD {μ : ℕ} (h1 : 20 ≤ μ) (h2 : μ ≤ 30) : spfName μ = squeezeNames.getD (μ - 20) 0 := by
  interval_cases μ <;> rfl

/-- **The honest callees' names are `vsNames`.** -/
theorem vs_namesA_eq {μ d : ℕ} (r : ℕ) (h1 : 20 ≤ μ) (h2 : μ ≤ 30) :
    vsNamesA μ d fn_idx% «certify_placement» fn_idx% «verify_tables» (Whir.openName μ)
      fn_idx% «check_opening_terminal» = vsNames μ r (d - 20) := by
  simp only [vsNamesA, vsNames, spfName_getD h1 h2]
  rfl

section
variable {fs : FnId → ℕ} (W : VsWordsOs fs) {Bvk μ r d τ : ℕ} {b : ℕ → ℕ}

/-- **The honest callees' bounds within `vsBsAt`**: the slots' and `verify_keccak`'s `b j` within theirs, the
squeeze's, the opening message's and `keccak_claims`' frames within their words, the point copy's iterations at
most `32`, the bus grind's arm one of the fourteen. -/
theorem vsBsE_le (hb3 : b 3 ≤ fs fn_idx% «certify_placement» + Tables.cpSizes.sum)
    (hb9 : b 9 ≤ Tables.vtMax fs W.vt) (hb12 : b 12 ≤ Bvk) (hb14 : b 14 ≤ osBosAt fs W.Bnd μ)
    (hb15 : b 15 ≤ termBound fs W.Beqc W.K15 W.Bcs W.Brs)
    (hspf : fs (spfName μ) ≤ armMax W.Kst squeezeNames)
    (hom : fs fn_idx% «opening_message__L1_L1» ≤ W.Kst fn_idx% «opening_message__L1_L1»)
    (hkc : fs fn_idx% «keccak_claims» + 7 ≤ W.Kst fn_idx% «keccak_claims») (hd : d - 20 < 14) (hτ : τ ≤ 32) :
    List.Forall₂ (· ≤ ·) (vsBsE fs μ d τ W.Krho W.Bg W.B14 W.vbg b) (vsBsAt W Bvk μ r) := by
  have hbus : fs (busGrindName (d - 20)) ≤ busGrindMax fs :=
    le_lmax (List.mem_map.2 ⟨d - 20, List.mem_range.2 hd, rfl⟩)
  have hrho : τ * W.Krho + fs fn_idx% «verify_sub_loop0» ≤ 32 * W.Krho + fs fn_idx% «verify_sub_loop0» :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hτ) _
  exact .cons le_rfl <| .cons le_rfl <| .cons le_rfl <| .cons hb3 <| .cons le_rfl <| .cons hspf <| .cons hom <|
    .cons hbus <| .cons le_rfl <| .cons hb9 <| .cons hrho <| .cons hkc <| .cons hb12 <| .cons le_rfl <|
    .cons hb14 <| .cons hb15 .nil

/-- **The honest callees' predicates imply `vsPs`**: `verify_tables`' and the terminal's weights, `open_stacked`'s
callees within their bounds. -/
theorem vsPsE_le {P : ℕ → Reader → Tree → Prop} (rd : Reader)
    (hP9 : ∀ t, P 9 rd t → ∀ op, Budget.WeighsLe coreProgram (W.ωv op) (vtWB W.toVsWords op) t)
    (hP14 : ∀ t, P 14 rd t → OsWithin fs W.Bnd (μ - Whir.minOpenLog) t)
    (hP15 : ∀ t, P 15 rd t → ∀ op, Budget.WeighsLe coreProgram (W.ωv op) (termWB W.toVsWords op) t) :
    List.Forall₂ (fun P P' ↦ ∀ t, P t → P' t) ((vsPsE P).map (· rd)) (vsPs W μ) := by
  have T : ∀ {Q : Tree → Prop}, ∀ t, Q t → True := fun _ _ ↦ trivial
  exact .cons T <| .cons T <| .cons T <| .cons T <| .cons T <| .cons T <| .cons T <| .cons T <| .cons T <|
    .cons hP9 <| .cons T <| .cons T <| .cons T <| .cons T <| .cons hP14 <| .cons hP15 .nil

/-- **A flat node of the honest callees is a `vsTsAny` node.** -/
theorem vs_tsAny_of {P : ℕ → Reader → Tree → Prop} {rd : Reader} {t : Tree} (h1 : 20 ≤ μ) (h2 : μ ≤ 30)
    (hb3 : b 3 ≤ fs fn_idx% «certify_placement» + Tables.cpSizes.sum)
    (hb9 : b 9 ≤ Tables.vtMax fs W.vt) (hb12 : b 12 ≤ Bvk) (hb14 : b 14 ≤ osBosAt fs W.Bnd μ)
    (hb15 : b 15 ≤ termBound fs W.Beqc W.K15 W.Bcs W.Brs)
    (hspf : fs (spfName μ) ≤ armMax W.Kst squeezeNames)
    (hom : fs fn_idx% «opening_message__L1_L1» ≤ W.Kst fn_idx% «opening_message__L1_L1»)
    (hkc : fs fn_idx% «keccak_claims» + 7 ≤ W.Kst fn_idx% «keccak_claims») (hd : d - 20 < 14) (hτ : τ ≤ 32)
    (hP9 : ∀ t, P 9 rd t → ∀ op, Budget.WeighsLe coreProgram (W.ωv op) (vtWB W.toVsWords op) t)
    (hP14 : ∀ t, P 14 rd t → OsWithin fs W.Bnd (μ - Whir.minOpenLog) t)
    (hP15 : ∀ t, P 15 rd t → ∀ op, Budget.WeighsLe coreProgram (W.ωv op) (termWB W.toVsWords op) t)
    (h : Budget.FlatShape coreProgram fn_idx% «verify_sub»
      (namedP fs (vsNamesA μ d fn_idx% «certify_placement» fn_idx% «verify_tables» (Whir.openName μ)
        fn_idx% «check_opening_terminal») (vsBsE fs μ d τ W.Krho W.Bg W.B14 W.vbg b) ((vsPsE P).map (· rd))) t) :
    vsTsAny fs W Bvk μ r t := by
  refine ⟨d - 20, hd, flatShape_mono h ?_⟩
  rw [vs_namesA_eq r h1 h2]
  exact namedP_monoB _ _ _ _ _ (vsBsE_le W hb3 hb9 hb12 hb14 hb15 hspf hom hkc hd hτ) (vsPsE_le W rd hP9 hP14 hP15)

/-- **The honest frame within `vsBoundAt`.** -/
theorem vs_bound_le (hb3 : b 3 ≤ fs fn_idx% «certify_placement» + Tables.cpSizes.sum)
    (hb9 : b 9 ≤ Tables.vtMax fs W.vt) (hb12 : b 12 ≤ Bvk) (hb14 : b 14 ≤ osBosAt fs W.Bnd μ)
    (hb15 : b 15 ≤ termBound fs W.Beqc W.K15 W.Bcs W.Brs)
    (hspf : fs (spfName μ) ≤ armMax W.Kst squeezeNames)
    (hom : fs fn_idx% «opening_message__L1_L1» ≤ W.Kst fn_idx% «opening_message__L1_L1»)
    (hkc : fs fn_idx% «keccak_claims» + 7 ≤ W.Kst fn_idx% «keccak_claims») (hd : d - 20 < 14) (hτ : τ ≤ 32) :
    fs fn_idx% «verify_sub» + vsSizes.sum + (vsBsE fs μ d τ W.Krho W.Bg W.B14 W.vbg b).sum ≤
      vsBoundAt W Bvk μ r := by
  have hs : vsSizes.sum ≤ vsOwnBufs := by decide
  have := forall₂_sum_le (vsBsE_le W (Bvk := Bvk) (r := r) hb3 hb9 hb12 hb14 hb15 hspf hom hkc hd hτ)
  unfold vsBoundAt
  omega

end

end
end LeanVM.Guest.Functions.VerifySub
