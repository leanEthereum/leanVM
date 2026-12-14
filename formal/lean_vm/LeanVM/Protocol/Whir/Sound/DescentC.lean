/-
  LeanVM.Protocol.Whir.Sound.DescentC

  The descent over arrays, in the form the cost machine compiles.

  Newton interpolation with its nodes in `K`.
-/

module

public import LeanVM.Protocol.Whir.Sound.DescentT
public import LeanVM.Protocol.Whir.Params.Deployed
public import Common.FieldLaws
public import LeanVM.Protocol.Whir.Sound.Newton
import LeanVM.Parameters.Field
public import Statement.Field
import Mathlib.Algebra.CharP.Two

/-!
# Newton interpolation with nodes in `K`

The decoder's nodes are domain points, in `K`: the Newton form evaluated with products in `E × K`
(`nEvalK`), the nodal values and their inverses in `K` (`nodalK`). Each is the interpolation over
`E` on the nodes lifted (`nEvalK_eq`, `nFormK_eq`).
-/

namespace LeanVM.Protocol.Whir.Sound.Newton

open LeanVM.Parameters

@[expose] public section

theorem ofK_inv (a : K) : ofK a⁻¹ = (ofK a)⁻¹ := map_inv₀ (algebraMap K E) a

theorem ofK_listProd (l : List K) : ofK l.prod = (l.map ofK).prod := map_list_prod (algebraMap K E) l

/-- The Newton form evaluated, nodes and point in `K`. -/
def nEvalK : List K → List E → K → E
  | x :: xs, a :: as, z =>
    let r := nEvalK xs as z
    let t := ofK (z - x) * r
    a + t
  | [], a :: _, _ => a
  | _, [], _ => 0

/-- `∏ (z − x_i)` in `K`. -/
def nodalK (xs : List K) (z : K) : K := (xs.map fun x ↦ z - x).prod

/-- One point added, its node in `K` (`E` has characteristic two: `y − P(x) = y + P(x)`). -/
def nStepK (st : List K × List E) (p : K × E) : List K × List E :=
  let e := nEvalK st.1 st.2 p.1
  let y := p.2 + e
  let c := ofK (nodalK st.1 p.1)⁻¹
  (st.1 ++ [p.1], st.2 ++ [y * c])

/-- The Newton coefficients, nodes in `K`. -/
def nFormK (pts : List (K × E)) : List K × List E := pts.foldl nStepK ([], [])

/-- The points with their nodes lifted to `E`. -/
def liftPts (pts : List (K × E)) : List (E × E) := pts.map fun p ↦ (ofK p.1, p.2)

theorem nEvalK_eq : ∀ (xs : List K) (as : List E) (z : K),
    nEvalK xs as z = nEval (xs.map ofK) as (ofK z)
  | x :: xs, a :: as, z => by
    rw [nEvalK, List.map_cons, nEval, nEvalK_eq xs as z, ofK_sub]
  | [], a :: _, _ => rfl
  | [], [], _ => rfl
  | _ :: _, [], _ => rfl

theorem nodalK_eq (xs : List K) (z : K) : ofK (nodalK xs z) = nodal (xs.map ofK) (ofK z) := by
  unfold nodalK nodal
  rw [ofK_listProd, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ ↦ ?_
  simp [ofK_sub]

theorem nFormK_eq (pts : List (K × E)) :
    nForm (liftPts pts) = ((nFormK pts).1.map ofK, (nFormK pts).2) := by
  unfold nForm nFormK liftPts
  induction pts using List.reverseRecOn with
  | nil => rfl
  | append_singleton pts p ih =>
    rw [List.map_append, List.foldl_append, List.foldl_append, ih]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, nStep, nStepK,
      List.map_append, nEvalK_eq, ofK_inv, nodalK_eq, CharTwo.sub_eq_add]

end
end LeanVM.Protocol.Whir.Sound.Newton

/-!
# The descent, compiled form

The descent over arrays with no embedding and no structure carrying proofs: a domain point is
`ofK (K.ofBits x)` (`ptE`), interpolation has its nodes in `K` (`interpDecC`), a level's shape is
four numbers (`lvC`), the rounds are walked from the last by structural recursion on their
reversal (`descRevC`). Each is the array descent's (`interpDecC_eq`, `descRevC_eq`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open LeanVM.Protocol.Whir.Params Newton

@[expose] public section

/-- The domain point `x_x`. -/
def ptE (x : ℕ) : E := ofK (K.ofBits x)

/-- A level's shape `(κ, R, ℓ, A)`. -/
def lvC (μ R i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ((codesOf μ R i).κ, (codesOf μ R i).R, (codesOf μ R i).ℓ, (codesOf μ R i).A)

/-- The folds of every column. -/
def foldsAC (n : ℕ) (rounds : List E) (OA : AV) : AV :=
  Array.ofFn fun x : Fin n ↦ foldsCA rounds (OA.getD x #[])

/-- The agreement set's columns. -/
def agreeC (n m : ℕ) (α : E) (VA QA : AV) : List (Fin n) :=
  (List.finRange n).filter fun (x : Fin n) ↦
    let f := foldCA α (QA.getD x #[])
    let vx := VA.getD x #[]
    (List.finRange (2 ^ m)).all fun k ↦
      let a := vx.getD k 0
      let b := f.getD k 0
      decide (a = b)

/-- Lane `k`'s points on the window, nodes in `K`. -/
def winPtsC {n : ℕ} (d : ℕ) (QA : AV) (cols : List (Fin n)) (k : ℕ) : List (K × E) :=
  (cols.take (d + 1)).map fun (x : Fin n) ↦ (K.ofBits x, (QA.getD x #[]).getD k 0)

/-- Every lane's Newton form on the window. -/
def interpFs {n : ℕ} (d m : ℕ) (QA : AV) (cols : List (Fin n)) : Array (List K × List E) :=
  Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦ nFormK (winPtsC d QA cols k)

/-- The interpolated lanes' values on the `n` columns. -/
def valsOf (n m : ℕ) (fs : Array (List K × List E)) : AV :=
  Array.ofFn fun x : Fin n ↦ Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
    nEvalK (fs.getD k ([], [])).1 (fs.getD k ([], [])).2 (K.ofBits x)

/-- The values agree with the word on every column of `cols`. -/
def agreeAll {n : ℕ} (m : ℕ) (QA : AV) (cols : List (Fin n)) (V : AV) : Bool :=
  cols.all fun (x : Fin n) ↦
    let vx := V.getD x #[]
    let qx := QA.getD x #[]
    (List.finRange (2 ^ (m + 1))).all fun k ↦
      let a := vx.getD k 0
      let b := qx.getD k 0
      decide (a = b)

/-- **Decoding by interpolation over arrays, nodes in `K`.** -/
def interpDecC (n d m : ℕ) (QA : AV) (cols : List (Fin n)) : Option AV :=
  if d + 1 ≤ cols.length then
    let V := valsOf n m (interpFs d m QA cols)
    if agreeAll m QA cols V then some V else none
  else none

theorem winPtsA_domain {κ R : ℕ} (h : κ + R ≤ 64) (d : ℕ) (QA : AV)
    (cols : List (Fin (2 ^ (κ + R)))) (k : ℕ) :
    winPtsA (domain κ R h) d QA cols k = liftPts (winPtsC d QA cols k) := by
  unfold winPtsA winPtsC liftPts
  rw [List.map_map]
  rfl

theorem interpDecC_eq {κ R : ℕ} (h : κ + R ≤ 64) (d m : ℕ) (QA : AV)
    (cols : List (Fin (2 ^ (κ + R)))) :
    interpDecC (2 ^ (κ + R)) d m QA cols = interpDecA (domain κ R h) d m QA cols := by
  unfold interpDecC interpDecA agreeAll valsOf interpFs
  have hV : (Array.ofFn fun x : Fin (2 ^ (κ + R)) ↦ Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
      nEval ((Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
        nForm (winPtsA (domain κ R h) d QA cols k)).getD k ([], [])).1
      ((Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
        nForm (winPtsA (domain κ R h) d QA cols k)).getD k ([], [])).2 (domain κ R h x)) =
      Array.ofFn fun x : Fin (2 ^ (κ + R)) ↦ Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
        nEvalK ((Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦ nFormK (winPtsC d QA cols k)).getD k
          ([], [])).1 ((Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
            nFormK (winPtsC d QA cols k)).getD k ([], [])).2 (K.ofBits x) := by
    congr 1
    funext x
    congr 1
    funext k
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some,
      Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some,
      winPtsA_domain h, nFormK_eq, nEvalK_eq]
    rfl
  dsimp only
  rw [hV]
  simp only [beq_eq_decide]

/-- **The descent within a level, compiled form**: the rounds reversed, the last first. -/
def descRevC (n d A : ℕ) (OA : AV) : List E → ℕ → AV → Option (ℕ × AV)
  | [], m, VA => some (m, VA)
  | α :: rrev, m, VA =>
    let QA := foldsAC n rrev.reverse OA
    let cols := agreeC n m α VA QA
    if A ≤ cols.length then
      (interpDecC n d m QA cols).bind fun TA ↦ descRevC n d A OA rrev (m + 1) TA
    else none

theorem foldsAC_eq (n : ℕ) (rounds : List E) (OA : AV) :
    foldsAC n rounds OA = foldsAA n rounds OA := rfl

theorem agreeC_eq (n m : ℕ) (α : E) (VA QA : AV) : agreeC n m α VA QA = agreeA n m α VA QA := by
  unfold agreeC agreeA
  simp only [beq_eq_decide]

theorem descRevC_eq {κ R : ℕ} (h : κ + R ≤ 64) (d A : ℕ) (OA : AV) :
    ∀ (rs : List E) (m : ℕ) (VA : AV),
      descRevC (2 ^ (κ + R)) d A OA rs.reverse m VA =
        descendRoundsA (domain κ R h) d A OA rs m VA := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil => intro m VA; rw [descendRoundsA_nil]; rfl
  | append_singleton rs α ih =>
    intro m VA
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, descendRoundsA_concat,
      descRevC]
    rw [List.reverse_reverse, foldsAC_eq, agreeC_eq, interpDecC_eq h]
    split_ifs
    · rcases interpDecA (domain κ R h) d m (foldsAA (2 ^ (κ + R)) rs OA)
        (agreeA (2 ^ (κ + R)) m α VA (foldsAA (2 ^ (κ + R)) rs OA)) with _ | TA
      · rfl
      · exact ih (m + 1) TA
    · rfl

end
end LeanVM.Protocol.Whir.Sound
