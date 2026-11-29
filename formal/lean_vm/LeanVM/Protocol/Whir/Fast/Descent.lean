/-
  LeanVM.Protocol.Whir.Fast.Descent

  The descent with each level's folds computed once, `Ŵ` from a table built once and the decoder
  an argument.
-/

module

public import LeanVM.Protocol.Whir.Sound.DescentC
public import LeanVM.Protocol.Whir.Fast.Additive
public import LeanVM.Protocol.Whir.Fast.SubsetsCheck
import LeanVM.ToMathlib.Array

/-!
# The descent, fast form

`descendTraceC` without its repeated work, the decoder an argument:

* A level's folds are computed once. `descRevC` folds the word through every round before the
  current one, at every round; `foldsRev` keeps the prefix folds `P_0, …, P_k` (`P_{j+1}` is
  `P_j` folded by round `j`, `foldsAC_concat`), round `j` decodes `P_j` and its agreement set
  reads `P_{j+1}` (`agreeF_foldStep`).
* `Ŵ` on the domain by additivity, from `hatTable` built once (`Fast.Additive`).
* The decoder `dec` is any function with one-error decoding's answers on the descent's calls
  (`DecSpec`), `newtonDecC` among them.

`descendTraceF_eq`: `descendTraceF dec = descendTraceC` for such a decoder.
-/

namespace LeanVM.Protocol.Whir.Fast

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound

@[expose] public section

/-- A decoder `dec n d m QA cols`: the word `QA` of `2^(m+1)` lanes on `n` columns decoded at
degree `d` on the agreement set `cols`, as `newtonDecC`. -/
abbrev Decoder := (n d m : ℕ) → AV → List (Fin n) → Option AV

/-- **The decoder's contract**: `newtonDecC`'s answer where the descent calls it, on
`2^(κ+R) < 2^64` columns, a word of `2^(κ+R)` columns and increasing columns. -/
def DecSpec (dec : Decoder) : Prop :=
  ∀ κ R d m (QA : AV) (cols : List (Fin (2 ^ (κ + R)))), κ + R < 64 → QA.size = 2 ^ (κ + R) →
    cols.Pairwise (· < ·) → dec (2 ^ (κ + R)) d m QA cols = newtonDecC (2 ^ (κ + R)) d m QA cols

theorem decSpec_newtonDecC : DecSpec newtonDecC := fun _ _ _ _ _ _ _ _ _ ↦ rfl

/-! ## Within a level -/

/-- One fold of every column. -/
def foldStep (n : ℕ) (r : FoldRound) (QA : AV) : AV :=
  Array.ofFn fun x : Fin n ↦ foldCA (ptE x) r (QA.getD x #[])

theorem foldsAC_concat (n : ℕ) (rs : List FoldRound) (r : FoldRound) (OA : AV) :
    foldsAC n (rs ++ [r]) OA = foldStep n r (foldsAC n rs OA) := by
  unfold foldsAC foldStep
  refine congrArg Array.ofFn (funext fun x ↦ ?_)
  rw [Array.getD_ofFn _ x.isLt, foldsCA, foldsCA, List.foldl_append]
  rfl

/-- The prefix folds, last first: `[P_k, …, P_0]` for the rounds `[r_{k-1}, …, r_0]`, `P_0` the
word's `n` columns. -/
def foldsRev (n : ℕ) (OA : AV) : List FoldRound → List AV
  | [] => [Array.ofFn fun x : Fin n ↦ OA.getD x #[]]
  | r :: rrev =>
    let Ps := foldsRev n OA rrev
    foldStep n r (Ps.headD #[]) :: Ps

theorem foldsRev_eq (n : ℕ) (OA : AV) : ∀ rrev : List FoldRound,
    ∃ Ps : List AV, foldsRev n OA rrev = foldsAC n rrev.reverse OA :: Ps ∧
      Ps.length = rrev.length
  | [] => ⟨[], rfl, rfl⟩
  | r :: rrev => by
    obtain ⟨Ps, h, hl⟩ := foldsRev_eq n OA rrev
    refine ⟨foldsRev n OA rrev, ?_, by rw [h, List.length_cons, hl, List.length_cons]⟩
    rw [foldsRev, List.reverse_cons, foldsAC_concat, h, List.headD_cons]

/-- The columns where the tuple `VA` of `2^m` lanes agrees with the folded word `P`. -/
def agreeF (n m : ℕ) (VA P : AV) : List (Fin n) :=
  (List.finRange n).filter fun (x : Fin n) ↦
    let vx := VA.getD x #[]
    let px := P.getD x #[]
    (List.finRange (2 ^ m)).all fun k ↦
      let a := vx.getD k 0
      let b := px.getD k 0
      decide (a = b)

theorem agreeF_foldStep (n m : ℕ) (r : FoldRound) (VA QA : AV) :
    agreeF n m VA (foldStep n r QA) = agreeC n m r VA QA := by
  unfold agreeF agreeC foldStep
  refine congrArg (List.filter · _) (funext fun x ↦ ?_)
  rw [Array.getD_ofFn _ x.isLt]

theorem size_foldsAC (n : ℕ) (rs : List FoldRound) (OA : AV) : (foldsAC n rs OA).size = n :=
  Array.size_ofFn

theorem pairwise_agreeC (n m : ℕ) (r : FoldRound) (VA QA : AV) :
    (agreeC n m r VA QA).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _

/-- **The descent within a level, fast form** (`descRevC`), on the prefix folds
`[P_{j+1}, P_j, …, P_0]`. -/
def descRevF (dec : Decoder) (n d A ℓ : ℕ) : List AV → ℕ → AV → Option (ℕ × AV)
  | P :: QA :: Ps, m, VA =>
    let cols := agreeF n m VA P
    if A - (ℓ - (Ps.length + 1)) ≤ cols.length then
      (dec n d m QA cols).bind fun TA ↦ descRevF dec n d A ℓ (QA :: Ps) (m + 1) TA
    else none
  | _, m, VA => some (m, VA)

theorem descRevF_eq {dec : Decoder} (hdec : DecSpec dec) {κ R : ℕ} (h : κ + R < 64)
    (d A ℓ : ℕ) (OA : AV) : ∀ (rrev : List FoldRound) (m : ℕ) (VA : AV),
      descRevF dec (2 ^ (κ + R)) d A ℓ (foldsRev (2 ^ (κ + R)) OA rrev) m VA =
        descRevC (2 ^ (κ + R)) d A ℓ OA rrev m VA
  | [], m, VA => rfl
  | r :: rrev, m, VA => by
    obtain ⟨Ps, hP, hl⟩ := foldsRev_eq (2 ^ (κ + R)) OA rrev
    have hr : foldsRev (2 ^ (κ + R)) OA (r :: rrev) =
        foldStep (2 ^ (κ + R)) r (foldsAC (2 ^ (κ + R)) rrev.reverse OA) ::
          foldsAC (2 ^ (κ + R)) rrev.reverse OA :: Ps := by
      rw [foldsRev, hP, List.headD_cons]
    rw [hr, descRevF, descRevC, agreeF_foldStep, hl,
      hdec κ R d m _ _ h (size_foldsAC _ _ _) (pairwise_agreeC _ _ _ _ _)]
    refine ite_congr rfl (fun _ ↦ ?_) fun _ ↦ rfl
    refine congrArg (Option.bind _) (funext fun TA ↦ ?_)
    rw [← hP]
    exact descRevF_eq hdec h d A ℓ OA rrev (m + 1) TA

/-! ## Across levels -/

theorem lvC_le (μ R i : ℕ) : (lvC μ R i).1 + (lvC μ R i).2.1 ≤ 64 := by
  unfold lvC
  dsimp only
  split_ifs with h
  · exact h.1
  · decide

/-- **The descent across levels, fast form**, with the table `ht` of `Ŵ_c(e_m)`
(`descendTraceC`). -/
def descTraceF (dec : Decoder) (ht : Array (Array K)) (μ R : ℕ) (OAs : List AV) :
    WhirTrace → ℕ → Option (ℕ × AV)
  | .final rounds folded, i =>
    let s := lvC μ R i
    let n := 2 ^ (s.1 + s.2.1)
    let pv := polyDom ht (s.1 + s.2.1) folded
    descRevF dec n (2 ^ s.1 - 1 + s.2.2.1) s.2.2.2 s.2.2.1
      (foldsRev n (OAs.getD i #[]) rounds.reverse) 0
      (Array.ofFn fun x : Fin n ↦ #[pv.getD x 0])
  | .mid rounds high rest, i => (descTraceF dec ht μ R OAs rest (i + 1)).bind fun T' ↦
    let s := lvC μ R i
    let s' := lvC μ R (i + 1)
    let n := 2 ^ (s.1 + s.2.1)
    if T'.1 = s'.2.2.1 ∧ s.1 = s'.2.2.1 + s'.1 then
      descRevF dec n (2 ^ s.1 - 1 + s.2.2.1) s.2.2.2 s.2.2.1
        (foldsRev n (OAs.getD i #[]) rounds.reverse) 0
        (upAtF ht s.1 s'.1 s'.2.2.1 s.2.1 T'.2 high)
    else none

/-- **The descent across levels, fast form**: the table `hatTable` built once. -/
def descendTraceF (dec : Decoder) (μ R : ℕ) (OAs : List AV) (tr : WhirTrace) (i : ℕ) :
    Option (ℕ × AV) :=
  let ht := hatTable
  descTraceF dec ht μ R OAs tr i

theorem descTraceF_eq {dec : Decoder} (hdec : DecSpec dec) {μ R : ℕ}
    (hlt : ∀ i, (lvC μ R i).1 + (lvC μ R i).2.1 < 64) (OAs : List AV) :
    ∀ (tr : WhirTrace) (i : ℕ),
      descTraceF dec hatTable μ R OAs tr i = descendTraceC μ R OAs tr i
  | .final rounds folded, i => by
    have h := lvC_le μ R i
    rw [descTraceF, descendTraceC, descRevF_eq hdec (hlt i)]
    refine congrArg _ (congrArg Array.ofFn (funext fun x ↦ ?_))
    rw [polyDom_getD h _ x.isLt]
  | .mid rounds high rest, i => by
    have h := lvC_le μ R i
    rw [descTraceF, descendTraceC, descTraceF_eq hdec hlt OAs rest (i + 1)]
    refine congrArg _ (funext fun T' ↦ ?_)
    dsimp only
    refine ite_congr rfl (fun _ ↦ ?_) fun _ ↦ rfl
    rw [descRevF_eq hdec (hlt i), upAtF_eq h]

/-- **The fast descent is the compiled one**, for any decoder meeting the contract, at an
admissible shape. -/
theorem descendTraceF_eq {dec : Decoder} (hdec : DecSpec dec) {μ R : ℕ}
    (h : Parameters.Whir.Admissible μ R) (OAs : List AV) (tr : WhirTrace) (i : ℕ) :
    descendTraceF dec μ R OAs tr i = descendTraceC μ R OAs tr i :=
  descTraceF_eq hdec (Params.lvC_lt64 h) OAs tr i

end

end LeanVM.Protocol.Whir.Fast
