/-
  LeanVM.Protocol.Whir.Fast.Descent

  The descent with each level's folds computed once, `Ŵ` from a table built once and the decoder
  an argument.
-/

module

public import LeanVM.Protocol.Whir.Sound.DescentC
import LeanVM.ToMathlib.Array

/-!
# The descent, fast form

A level's compiled descent (`descRevC`) without its repeated work, the decoder an argument:

* A level's folds are computed once. `descRevC` folds the word through every round before the
  current one, at every round; `foldsRev` keeps the prefix folds `P_0, …, P_k` (`P_{j+1}` is
  `P_j` folded by round `j`, `foldsAC_concat`), round `j` decodes `P_j` and its agreement set
  reads `P_{j+1}` (`agreeF_foldStep`).
* `Ŵ` on the domain by additivity, from `hatTable` built once (`Fast.Additive`).
* The decoder `dec` is any function with decoding by interpolation's answers on the descent's
  calls (`DecSpec`), `interpDecC` among them.

`descRevF_eq`: a level's fast descent is `descRevC`'s for such a decoder. The levels are chained
in `Extraction/AS/Lift.lean` (`descTraceFL`).
-/

namespace LeanVM.Protocol.Whir.Fast

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound

@[expose] public section

/-- A decoder `dec n d m QA cols`: the word `QA` of `2^(m+1)` lanes on `n` columns decoded at
degree `d` on the agreement set `cols`, as `interpDecC`. -/
abbrev Decoder := (n d m : ℕ) → AV → List (Fin n) → Option AV

/-- **The decoder's contract**: `interpDecC`'s answer where the descent calls it, on
`2^(κ+R) < 2^64` columns, below `d + 1`, a word of `2^(κ+R)` columns and increasing columns. -/
def DecSpec (dec : Decoder) : Prop :=
  ∀ κ R d m (QA : AV) (cols : List (Fin (2 ^ (κ + R)))), κ + R < 64 → d + 1 < 2 ^ (κ + R) →
    QA.size = 2 ^ (κ + R) → cols.Pairwise (· < ·) →
    dec (2 ^ (κ + R)) d m QA cols = interpDecC (2 ^ (κ + R)) d m QA cols

/-! ## Within a level -/

/-- One fold of every column. -/
def foldStep (n : ℕ) (r : E) (QA : AV) : AV :=
  Array.ofFn fun x : Fin n ↦ foldCA r (QA.getD x #[])

theorem foldsAC_concat (n : ℕ) (rs : List E) (r : E) (OA : AV) :
    foldsAC n (rs ++ [r]) OA = foldStep n r (foldsAC n rs OA) := by
  unfold foldsAC foldStep
  refine congrArg Array.ofFn (funext fun x ↦ ?_)
  rw [Array.getD_ofFn _ x.isLt, foldsCA, foldsCA, List.foldl_append]
  rfl

/-- The prefix folds, last first: `[P_k, …, P_0]` for the rounds `[r_{k-1}, …, r_0]`, `P_0` the
word's `n` columns. -/
def foldsRev (n : ℕ) (OA : AV) : List E → List AV
  | [] => [Array.ofFn fun x : Fin n ↦ OA.getD x #[]]
  | r :: rrev =>
    let Ps := foldsRev n OA rrev
    foldStep n r (Ps.headD #[]) :: Ps

theorem foldsRev_eq (n : ℕ) (OA : AV) : ∀ rrev : List E,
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

theorem agreeF_foldStep (n m : ℕ) (r : E) (VA QA : AV) :
    agreeF n m VA (foldStep n r QA) = agreeC n m r VA QA := by
  unfold agreeF agreeC foldStep
  refine congrArg (List.filter · _) (funext fun x ↦ ?_)
  rw [Array.getD_ofFn _ x.isLt]

theorem size_foldsAC (n : ℕ) (rs : List E) (OA : AV) : (foldsAC n rs OA).size = n :=
  Array.size_ofFn

theorem pairwise_agreeC (n m : ℕ) (r : E) (VA QA : AV) :
    (agreeC n m r VA QA).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _

/-- **The descent within a level, fast form** (`descRevC`), on the prefix folds
`[P_{j+1}, P_j, …, P_0]`. -/
def descRevF (dec : Decoder) (n d A : ℕ) : List AV → ℕ → AV → Option (ℕ × AV)
  | P :: QA :: Ps, m, VA =>
    let cols := agreeF n m VA P
    if A ≤ cols.length then
      (dec n d m QA cols).bind fun TA ↦ descRevF dec n d A (QA :: Ps) (m + 1) TA
    else none
  | _, m, VA => some (m, VA)

theorem descRevF_eq {dec : Decoder} (hdec : DecSpec dec) {κ R : ℕ} (h : κ + R < 64)
    (d A : ℕ) (hd : d + 1 < 2 ^ (κ + R)) (OA : AV) : ∀ (rrev : List E) (m : ℕ) (VA : AV),
      descRevF dec (2 ^ (κ + R)) d A (foldsRev (2 ^ (κ + R)) OA rrev) m VA =
        descRevC (2 ^ (κ + R)) d A OA rrev m VA
  | [], m, VA => rfl
  | r :: rrev, m, VA => by
    obtain ⟨Ps, hP, hl⟩ := foldsRev_eq (2 ^ (κ + R)) OA rrev
    have hr : foldsRev (2 ^ (κ + R)) OA (r :: rrev) =
        foldStep (2 ^ (κ + R)) r (foldsAC (2 ^ (κ + R)) rrev.reverse OA) ::
          foldsAC (2 ^ (κ + R)) rrev.reverse OA :: Ps := by
      rw [foldsRev, hP, List.headD_cons]
    rw [hr, descRevF, descRevC, agreeF_foldStep,
      hdec κ R d m _ _ h hd (size_foldsAC _ _ _) (pairwise_agreeC _ _ _ _ _)]
    refine ite_congr rfl (fun _ ↦ ?_) fun _ ↦ rfl
    refine congrArg (Option.bind _) (funext fun TA ↦ ?_)
    rw [← hP]
    exact descRevF_eq hdec h d A hd OA rrev (m + 1) TA

/-! ## The levels' shapes -/

theorem lvC_le (μ R i : ℕ) : (lvC μ R i).1 + (lvC μ R i).2.1 ≤ 64 :=
  (LeanVM.Protocol.Whir.Params.codesOf μ R i).h64

end

end LeanVM.Protocol.Whir.Fast
