/-
  Snark.Compiler.Ood

  The root's out-of-domain sample binds it: after the grind and the point `z₀`, the root word's
  candidates are separated at `z₀` except with probability `C(L, 2)·μ/|E|`, and then at most one
  of them answers the prover's `y₀`. The specification of `oodSample`.
-/

module

import Iop.Proximity.Ood
import Iop.RoundByRound.Prob
import Common.Field
public import Theory.Snark.Compiler.Iop
public import Iop.Bridges.ToCompPoly.Multilinear
public import Iop.RoundByRound.SpecRules.Frame
import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Data.Set.Card

/-!
# The root's OOD binding

`oodSample bits μ` (the compiler's, as `Pcs.Verifier.readOod` reads the stack's; Annex B, the
Commit step) grinds `bits` bits, draws `z₀ ∈ E^μ`, reads `y₀` and returns the claim
`(eq(z₀, ·), y₀)` (`oodClaim`), which joins the opening's claims last. Annex B: "The commitment's
list is `Lst(f^(0); a_0, d_0)`, of size at most `L_0`. Its members' multilinears are pairwise
distinct at `z_0` except with probability at most `C(L_0, 2)·ν/|E|` (Lemma `lem:sz`), which `b_ood`
grinds. Then at most one member answers the OOD claim, so the commitment is binding, and every
challenge drawn after it and before the opening faces a single candidate." The argument needs of
the candidates only that they are distinct stacks: distinct tables have distinct multilinear
extensions.

* `eqEval_boolPoint`: `eq_eval(z, x)` at the cube point of index `x` is the Lagrange basis of `z`
  at `x`; `stackAt_eq_evalMle`: the stack's extension at `z` (`stackAt`, what the OOD claim reads)
  is CompPoly's `evalMle` of the stack's table in `E`.
* `OodSep S z`: distinct members of `S` have distinct extensions at `z`;
  `card_not_oodSep_le`: for a finite `S` of at most `L` stacks, at most `C(L, 2)·μ·|E|^(μ-1)` of the
  `|E|^μ` points are not separating (`card_ood_collision_image_le`, Schwartz-Zippel for
  multilinears), so `escRet_oodSep_le`: the group of the point escapes separation with probability
  at most `C(L, 2)·μ/|E|`.
* `oodCands S z y`: the member of `S` answering `y` at `z`, when it is the only one. At most one
  stack (`oodCands_ncard_le`) whatever `z` and `y`, so a phase specification charged per candidate
  is charged once; under separation it is every member answering `y`
  (`mem_oodCands_of_sep`), so a member outside it violates the OOD claim
  (`not_holds_of_not_mem`).
* `oodSpec`: the specification of `oodSample bits μ` from any invalid-state predicate `D` on the
  commitments that carries a finite candidate set of at most `L` stacks, to `OodPost`: the
  returned claim is `oodClaim z₀ y₀`, `D` still holds, and the candidates are separated at `z₀`.
  Its one group, the point, is charged `C(L, 2)·μ/|E|`, discounted by the grind before it.
* `commitOodSpec`: `oodSpec` on the candidates of the first commitment (`firstCands`).
-/

namespace Snark

open Common.Parameters Iop Iop.VerifierProgram
open Iop.PolyCommitment (oodError)
open CompPoly CMlPolynomialEval
open scoped ENNReal

@[expose] public section

/-! ## The cube and the equality kernel -/

/-- The cube point of `n` has `len` coordinates. -/
@[simp] theorem length_boolPoint (len n : ℕ) : (boolPoint len n).length = len := by
  simp [boolPoint]

/-- Coordinate `i` of the cube point of `n` is bit `i` of `n`. -/
theorem getElem_boolPoint (len n i : ℕ) (h : i < (boolPoint len n).length) :
    (boolPoint len n)[i] = if n.testBit i then 1 else 0 := by
  simp [boolPoint]

/-- `eq_eval` is a product over the zipped coordinates. -/
theorem eqEval_eq_list_prod (left right : List E) :
    eqEval left right = (List.zipWith (fun x z ↦ 1 + x + z) left right).prod := by
  rw [eqEval, List.prod_eq_foldl]

/-- **`eq_eval` at a cube point is the Lagrange basis**: `eq_eval(z, x)`, `x` the cube point of
index `x`, is the Lagrange basis of `z` at `x`. -/
theorem eqEval_boolPoint {n : ℕ} (z : Vector E n) (x : Fin (2 ^ n)) :
    eqEval z.toList (boolPoint n x) = (lagrangeBasis z)[x] := by
  rw [eqEval_eq_list_prod, Fin.getElem_fin, Iop.lagrangeBasis_getElem_nat]
  have hl : List.zipWith (fun x z ↦ 1 + x + z) z.toList (boolPoint n x) =
      List.ofFn fun b : Fin n ↦ if x.val.testBit b then z[b] else 1 - z[b] := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_zipWith, Vector.getElem_toList, getElem_boolPoint, List.getElem_ofFn]
    simp only [Fin.getElem_fin]
    split_ifs
    · linear_combination CharTwo.add_self_eq_zero (1 : E)
    · rw [add_zero, CharTwo.sub_eq_add, add_comm]
  rw [hl, List.prod_ofFn]

/-! ## The claim -/

/-- `oodSample` is the grind, the point, the answer and the claim. -/
theorem oodSample_eq (bits μ : ℕ) :
    Snark.oodSample bits μ = (grindProofOfWork bits).bind fun _ ↦
      (sampleChallenges μ).bind fun z ↦ readScalar.bind fun y ↦ ret (oodClaim z y) := rfl

/-- The OOD sample reads the prover's value: it does not return at once. -/
theorem oodSample_ne_ret (bits μ : ℕ) (c : StackClaim) : Snark.oodSample bits μ ≠ .ret c := by
  intro h
  rw [oodSample_eq] at h
  obtain ⟨_, -, h⟩ := VerifierProgram.bind_eq_ret_iff h
  obtain ⟨_, -, h⟩ := VerifierProgram.bind_eq_ret_iff h
  obtain ⟨_, hy, -⟩ := VerifierProgram.bind_eq_ret_iff h
  simp [VerifierProgram.readScalar] at hy

variable {μ : ℕ}

/-- A stack's table in `E`. -/
def tableE (q : Column μ) : CMlPolynomialEval E μ := Vector.map ofK q.values

theorem tableE_injective : Function.Injective (tableE (μ := μ)) := by
  rintro ⟨a⟩ ⟨b⟩ h
  congr 1
  refine Vector.ext fun i hi ↦ ?_
  have := congrArg (·[i]) h
  simp only [tableE, Vector.getElem_map] at this
  exact ofK_injective this

/-- The extension at a point is CompPoly's `evalMle` of the table. -/
theorem stackAt_eq_evalMle (q : Column μ) (z : Vector E μ) :
    stackAt q z.toList = evalMle (tableE q) z := by
  rw [stackAt, Iop.evalMle_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eqEval_boolPoint, mul_comm]
  congr 1
  simp [tableE, Vector.getD, x.isLt]

/-! ## Separation -/

/-- Distinct members of `S` have distinct extensions at `z`. -/
def OodSep (S : Set (Column μ)) (z : List E) : Prop :=
  ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → stackAt q z ≠ stackAt q' z

/-- The member of `S` answering `y` at `z`, when it is the only one. -/
def oodCands (S : Set (Column μ)) (z : List E) (y : E) : Set (Column μ) :=
  {q | q ∈ S ∧ stackAt q z = y ∧ ∀ q' ∈ S, stackAt q' z = y → q' = q}

theorem oodCands_subset (S : Set (Column μ)) (z : List E) (y : E) : oodCands S z y ⊆ S :=
  fun _ hq ↦ hq.1

/-- **At most one candidate is left**, whatever the point and the answer. -/
theorem oodCands_ncard_le (S : Set (Column μ)) (z : List E) (y : E) :
    (oodCands S z y).ncard ≤ 1 := by
  have hsub : (oodCands S z y).Subsingleton := fun _ ha _ hb ↦ hb.2.2 _ ha.1 ha.2.1
  exact (Set.ncard_le_one hsub.finite).2 hsub

/-- Under separation, every member answering `y` is the one left. -/
theorem mem_oodCands_of_sep {S : Set (Column μ)} {z : List E} {y : E} (hs : OodSep S z)
    {q : Column μ} (hq : q ∈ S) (hy : stackAt q z = y) : q ∈ oodCands S z y := by
  refine ⟨hq, hy, fun q' hq' hy' ↦ ?_⟩
  by_contra hne
  exact hs q' hq' q hq hne (hy'.trans hy.symm)

/-- **Under separation, a member not left violates the OOD claim.** -/
theorem not_holds_of_not_mem {S : Set (Column μ)} {z : List E} {y : E} (hs : OodSep S z)
    {q : Column μ} (hq : q ∈ S) (hn : q ∉ oodCands S z y) :
    ¬ StackClaim.Holds μ (oodClaim z y) q :=
  fun h ↦ hn (mem_oodCands_of_sep hs hq h)

/-- **The opening's relation from the one candidate left**: if no stack left by the OOD sample
meets all of the claims `cl`, then under separation every member of `S` violates one of
`cl ++ [oodClaim z y]`, the opening's claims with the OOD claim last (`StackedPre`'s second
part). -/
theorem exists_violated_of_ood {S : Set (Column μ)} {z : List E} {y : E} (hs : OodSep S z)
    (cl : List StackClaim)
    (hd : ∀ q ∈ oodCands S z y, ¬ ∀ c ∈ cl, StackClaim.Holds μ c q) :
    ∀ q ∈ S, ∃ c ∈ cl ++ [oodClaim z y], ¬ StackClaim.Holds μ c q := by
  intro q hq
  by_cases hm : q ∈ oodCands S z y
  · obtain ⟨c, hn⟩ := not_forall.1 (hd q hm)
    exact ⟨c, List.mem_append_left _ (not_imp.1 hn).1, (not_imp.1 hn).2⟩
  · exact ⟨_, List.mem_append_right _ List.mem_cons_self, not_holds_of_not_mem hs hq hm⟩

/-- Separation of a set gives separation of a subset. -/
theorem OodSep.mono {S S' : Set (Column μ)} {z : List E} (hs : OodSep S z) (h : S' ⊆ S) :
    OodSep S' z :=
  fun q hq q' hq' ↦ hs q (h hq) q' (h hq')

open Classical in
/-- **The non-separating points are few**: for a finite set of at most `L` stacks, at most
`C(L, 2)·μ·|E|^(μ-1)` of the points of `E^μ`. -/
theorem card_not_oodSep_le {S : Set (Column μ)} (hS : S.Finite) {L : ℕ} (hL : S.ncard ≤ L) :
    (Finset.univ.filter fun f : Fin μ → E ↦ ¬ OodSep S (List.ofFn f)).card ≤
      L.choose 2 * (μ * Fintype.card E ^ (μ - 1)) := by
  set T := hS.toFinset
  have hT : T.card ≤ L := by rw [← Set.ncard_eq_toFinset_card S hS]; exact hL
  have hc := Iop.card_ood_collision_image_le T tableE (tableE_injective.injOn)
  calc (Finset.univ.filter fun f : Fin μ → E ↦ ¬ OodSep S (List.ofFn f)).card
      = (Finset.univ.filter fun z : Vector E μ ↦
          ∃ U ∈ T, ∃ U' ∈ T, U ≠ U' ∧ evalMle (tableE U) z = evalMle (tableE U') z).card := by
        refine Finset.card_bij' (fun f _ ↦ Vector.ofFn f) (fun v _ ↦ fun j : Fin μ ↦ v[j.val])
          ?_ ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, OodSep, not_forall,
            not_not, exists_prop, T, Set.Finite.mem_toFinset] at hf ⊢
          obtain ⟨q, hq, q', hq', hne, heq⟩ := hf
          refine ⟨q, hq, q', hq', hne, ?_⟩
          rw [← stackAt_eq_evalMle, ← stackAt_eq_evalMle, Vector.toList_ofFn]
          exact heq
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, OodSep, not_forall,
            not_not, exists_prop, T, Set.Finite.mem_toFinset] at hv ⊢
          obtain ⟨q, hq, q', hq', hne, heq⟩ := hv
          refine ⟨q, hq, q', hq', hne, ?_⟩
          have hv' : List.ofFn (fun j : Fin μ ↦ v[j.val]) = v.toList := by
            rw [← Vector.toList_ofFn, Vector.ofFn_getElem]
          rw [hv', stackAt_eq_evalMle, stackAt_eq_evalMle]
          exact heq
        · intro f _; funext j; simp
        · intro v _; exact Vector.ofFn_getElem
    _ ≤ T.card.choose 2 * (μ * Fintype.card E ^ (μ - 1)) := hc
    _ ≤ L.choose 2 * (μ * Fintype.card E ^ (μ - 1)) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hT)

/-! ## The group of the point -/

/-- Every node of the program is a sample, a return or a rejection. -/
inductive SamplesOnly {α : Type} : VerifierProgram α → Prop where
  | ret (a : α) : SamplesOnly (VerifierProgram.ret a)
  | sample {k : E → VerifierProgram α} : (∀ c, SamplesOnly (k c)) →
      SamplesOnly (VerifierProgram.sample k)

theorem SamplesOnly.after {α : Type} {p q : VerifierProgram α} (hp : SamplesOnly p) :
    ∀ {l : List Ev}, p.after l = some q → SamplesOnly q := by
  intro l
  induction l generalizing p with
  | nil => intro h; simp [VerifierProgram.after] at h; exact h ▸ hp
  | cons e l ih =>
    intro h
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | sample hk =>
      cases e <;> simp [VerifierProgram.after] at h
      exact ih (hk _) h

theorem SamplesOnly.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : SamplesOnly p) (hf : ∀ a, SamplesOnly (f a)) : SamplesOnly (p.bind f) := by
  induction hp with
  | ret a => exact hf a
  | sample _ ih => exact SamplesOnly.sample ih

theorem samplesOnly_sampleN : ∀ n, SamplesOnly (sampleChallenges n)
  | 0 => SamplesOnly.ret []
  | n + 1 => (SamplesOnly.sample fun c ↦ SamplesOnly.ret c).bind fun _ ↦
      (samplesOnly_sampleN n).bind fun _ ↦ SamplesOnly.ret _

/-- A program of samples makes no prover move: the hypothesis of `Spec.ofNoMove`. -/
theorem SamplesOnly.noMove {α : Type} {p : VerifierProgram α} (hp : SamplesOnly p) {h₀ l : List Ev}
    {q : VerifierProgram α} (_ : p.Reach h₀ l) (ha : p.after l = some q) : ¬ q.IsMove := by
  cases hp.after ha <;> simp [VerifierProgram.IsMove]

/-- The point's draw makes no prover move. -/
theorem sampleN_noMove (n : ℕ) {h₀ l : List Ev} {q : VerifierProgram (List E)}
    (hl : (sampleChallenges n).Reach h₀ l) (ha : (sampleChallenges n).after l = some q) :
    ¬ q.IsMove :=
  (samplesOnly_sampleN n).noMove hl ha

open Classical in
/-- **The point's group**: for any predicate `J` of the point and the commitments that holds of
every separating point of length `μ`, the point escapes `J` with probability at most
`C(L, 2)·μ/|E|`. -/
theorem escRet_oodSep_le {S : Set (Column μ)} (hS : S.Finite) {L : ℕ} (hL : S.ncard ≤ L)
    (J : List E → List (ℕ × ℕ × Word) → Prop) (h₀ : List Ev)
    (hJ : ∀ z : List E, z.length = μ → OodSep S z → J z (commits h₀)) :
    escRet (fun z h ↦ J z (commits h)) h₀ [] (sampleChallenges μ) ≤ oodError L μ := by
  unfold escRet
  rw [Iop.retExp_commits (fun z cs ↦ if J z cs then 0 else 1), List.append_nil,
    Iop.retExp_sampleN]
  have hsum : ∑ f : Fin μ → E, (if J (List.ofFn f) (commits h₀) then 0 else 1 : ℝ≥0∞) ≤
      ((L.choose 2 * (μ * Fintype.card E ^ (μ - 1)) : ℕ) : ℝ≥0∞) := by
    calc ∑ f : Fin μ → E, (if J (List.ofFn f) (commits h₀) then 0 else 1 : ℝ≥0∞)
        ≤ ∑ f : Fin μ → E, (if OodSep S (List.ofFn f) then 0 else 1 : ℝ≥0∞) := by
          gcongr with f
          by_cases hs : OodSep S (List.ofFn f)
          · simp [hs, hJ _ (List.length_ofFn) hs]
          · split_ifs <;> simp
      _ = ((Finset.univ.filter fun f : Fin μ → E ↦ ¬ OodSep S (List.ofFn f)).card : ℝ≥0∞) := by
          rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun f _ ↦ by
            by_cases h : OodSep S (List.ofFn f) <;> simp [h]
      _ ≤ _ := by exact_mod_cast card_not_oodSep_le hS hL
  rcases μ with _ | k
  · -- No coordinate: the one point separates (`C(L, 2)·0 = 0` points do not).
    simp only [zero_mul, mul_zero, Nat.cast_zero, nonpos_iff_eq_zero] at hsum
    rw [hsum, mul_zero]
    exact zero_le
  have hE : (Fintype.card E : ℝ≥0∞) ≠ 0 := by simp
  have hT : (Fintype.card E : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h1 : (Fintype.card E : ℝ≥0∞)⁻¹ ^ k * (Fintype.card E : ℝ≥0∞) ^ k = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel hE hT, one_pow]
  calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ (k + 1) * ∑ f : Fin (k + 1) → E, _
      ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ (k + 1) *
          ((L.choose 2 * ((k + 1) * Fintype.card E ^ (k + 1 - 1)) : ℕ) : ℝ≥0∞) := by
        gcongr
    _ = oodError L (k + 1) := by
        rw [oodError, ENNReal.div_eq_inv_mul, Nat.add_sub_cancel]
        push_cast
        calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ (k + 1) *
              ((L.choose 2 : ℝ≥0∞) * ((k + 1 : ℝ≥0∞) * (Fintype.card E : ℝ≥0∞) ^ k))
            = (Fintype.card E : ℝ≥0∞)⁻¹ * ((L.choose 2 : ℝ≥0∞) * (k + 1)) *
              ((Fintype.card E : ℝ≥0∞)⁻¹ ^ k * (Fintype.card E : ℝ≥0∞) ^ k) := by ring
          _ = _ := by rw [h1, mul_one]

/-! ## The specification of `oodSample` -/

section Spec

variable (cands : List (ℕ × ℕ × Word) → Set (Column μ)) (D : List (ℕ × ℕ × Word) → Prop)

/-- After the point: the invalid state on the commitments, and the candidates separated at the
point. -/
def OodPointPost (z : List E) (h : List Ev) : Prop :=
  z.length = μ ∧ D (commits h) ∧ OodSep (cands (commits h)) z

/-- **After `oodSample`**: the returned claim is `oodClaim z y` at a point of `μ` coordinates
separating the candidates, and the invalid state on the commitments still holds. -/
def OodPost (claim : StackClaim) (h : List Ev) : Prop :=
  ∃ z y, claim = oodClaim z y ∧ OodPointPost cands D z h

theorem commits_grindEvs (h : List Ev) (b : ℕ) : commits (h ++ Spec.grindEvs b) = commits h := by
  unfold Spec.grindEvs
  split_ifs <;> simp [commits_append, commits]

variable {εmax T : ℝ≥0∞}

/-- The entry error of the OOD sample: none behind a proof of work, the point's error without
one. -/
noncomputable def oodEntry (bits L μ : ℕ) : ℝ≥0∞ := if bits = 0 then oodError L μ + 0 else 0

/-- The OOD sample's entry error is within any bound its group is held to. -/
theorem oodEntry_le {bits L : ℕ} (hε : (2 : ℝ≥0∞)⁻¹ ^ bits * (oodError L μ + 0) ≤ εmax) :
    oodEntry bits L μ ≤ εmax := by
  unfold oodEntry
  split_ifs with hb
  · simpa [hb] using hε
  · exact zero_le

/-- **The specification of the root's OOD sample.** From the invalid state `D` on the commitments,
under which the candidates are finite and at most `L`: the grind of `bits` bits, then the point's
group, charged `C(L, 2)·μ/|E|` (`hε`, discounted by the grind), then the answer, ending in
`OodPost`. Entry error `oodEntry bits L μ` (`0` behind a proof of work); the continuation error
`T` is carried at the answer's boundary. -/
noncomputable def oodSpec (bits : ℕ) {L : ℕ}
    (hfin : ∀ cs, D cs → (cands cs).Finite) (hcard : ∀ cs, D cs → (cands cs).ncard ≤ L)
    (he : oodError L μ < 1)
    (hε : (2 : ℝ≥0∞)⁻¹ ^ bits * (oodError L μ + 0) ≤ εmax) (hT : T ≤ εmax) :
    Spec (Snark.oodSample bits μ) (fun h ↦ D (commits h)) (OodPost cands D) εmax
      (oodEntry bits L μ) T :=
  Spec.congr (oodSample_eq bits μ).symm <|
    (Spec.grindP (Post := fun _ h ↦ D (commits h)) bits
      (fun h₀ hd ↦ by rwa [commits_grindEvs]) hε).bind fun _ ↦
    (Spec.ofNoMove (Post := fun z h ↦ OodPointPost cands D z h) (T := 0)
      (fun hl ha ↦ sampleN_noMove μ hl ha) he fun h₀ hd ↦
        escRet_oodSep_le (hfin _ hd) (hcard _ hd)
          (fun z cs ↦ z.length = μ ∧ D cs ∧ OodSep (cands cs) z) h₀
          fun _ hz hs ↦ ⟨hz, hd, hs⟩).bind fun z ↦
    (Spec.readE (Post := fun y h ↦ OodPost cands D (oodClaim z y) h)
      (fun h₀ y hp ↦ ⟨z, y, rfl, by
        simpa only [OodPointPost, commits_append, commits, List.append_nil] using hp⟩) hT).bind
      fun y ↦ Spec.ret (Post := OodPost cands D) (oodClaim z y)

end Spec

/-! ## The OOD sample after the root -/

/-- The word of the first commitment of a history. -/
def firstWord (h : List Ev) : Option Word := (commits h).head?.map (·.2.2)

/-- The commitments of a concatenation. -/
theorem commits_append_hist (h l : List Ev) : commits (h ++ l) = commits h ++ commits l := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]

/-- The first commitment of a history extended past it is unchanged. -/
theorem firstWord_append {h : List Ev} {W : Word} (hW : firstWord h = some W) (l : List Ev) :
    firstWord (h ++ l) = some W := by
  unfold firstWord at hW ⊢
  rw [commits_append_hist]
  rcases hc : commits h with _ | ⟨c, cs⟩
  · simp [hc] at hW
  · simpa [hc] using hW

/-- The candidates `cands W` of the word `W` of the first commitment of a list. -/
def firstCands {μ : ℕ} (cands : Word → Set (Column μ)) (cs : List (ℕ × ℕ × Word)) :
    Set (Column μ) :=
  {q | ∃ W, firstWordC cs = some W ∧ q ∈ cands W}

theorem firstCands_eq {μ : ℕ} {cands : Word → Set (Column μ)} {cs : List (ℕ × ℕ × Word)}
    {W : Word} (hW : firstWordC cs = some W) : firstCands cands cs = cands W := by
  ext q
  simp only [firstCands, hW, Option.some.injEq, exists_eq_left', Set.mem_ofPred_eq]

theorem firstCands_bound {μ L : ℕ} {cands : Word → Set (Column μ)}
    (hL : ∀ W, (cands W).Finite ∧ (cands W).ncard ≤ L)
    (cs : List (ℕ × ℕ × Word)) : (firstCands cands cs).Finite ∧ (firstCands cands cs).ncard ≤ L := by
  rcases hW : firstWordC cs with _ | W
  · have : firstCands cands cs = ∅ := by ext q; simp [firstCands, hW]
    rw [this]
    exact ⟨Set.finite_empty, by simp⟩
  · rw [firstCands_eq hW]
    exact hL W

/-- **The root's OOD sample**, from any invalid state `J` on the commitments: `oodSample bits μ`,
with the candidates `cands W` of the root's word `W`, of which there are at most `L` (`hL`, the
list bound). Its group is charged `C(L, 2)·μ/|E|`, discounted by the grind (`hε`). -/
noncomputable def commitOodSpec {εmax T : ENNReal} {μ L : ℕ} (bits : ℕ)
    (cands : Word → Set (Column μ)) (hL : ∀ W, (cands W).Finite ∧ (cands W).ncard ≤ L)
    (J : List (ℕ × ℕ × Word) → Prop) (he : oodError L μ < 1)
    (hε : (2 : ENNReal)⁻¹ ^ bits * (oodError L μ + 0) ≤ εmax) (hT : T ≤ εmax) :
    Spec (Snark.oodSample bits μ) (fun h ↦ J (commits h)) (OodPost (firstCands cands) J) εmax
      (oodEntry bits L μ) T :=
  oodSpec (firstCands cands) J bits (fun cs _ ↦ (firstCands_bound hL cs).1)
    (fun cs _ ↦ (firstCands_bound hL cs).2) he hε hT

end
end Snark
