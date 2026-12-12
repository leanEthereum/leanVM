/-
  LeanVM.Protocol.Whir.Sound.DescentC

  The descent over arrays, in the form the cost machine compiles.

  One-error Newton decoding with its nodes in `K`.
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
# Newton decoding with nodes in `K`

The decoder's nodes are domain points, in `K`: the Newton form evaluated with products in `E × K`
(`nEvalK`), the nodal values and their inverses in `K` (`nodalK`), the error's node located with
a product by a `K` element (`decode1K`). Each is the decoder over `E` on the nodes lifted
(`nEvalK_eq`, `nFormK_eq`, `decode1K_eq`).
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

/-- The points but the first at the node `x` with `a_{d+2}·(x − x_{d+2}) = a_{d+1}`. -/
def dropLoc (d : ℕ) (f : List K × List E) (pts : List (K × E)) : List (K × E) :=
  let a2 := f.2.getD (d + 2) 0
  let a1 := f.2.getD (d + 1) 0
  let x2 := (pts.getD (d + 2) (0, 0)).1
  pts.eraseIdx (pts.findIdx fun p ↦
    let u := ofK (p.1 - x2)
    let v := a2 * u
    decide (v = a1))

/-- **One-error decoding, nodes in `K`.** -/
def decode1K (d : ℕ) (pts : List (K × E)) : Option (List K × List E) :=
  let f := nFormK pts
  let a2 := f.2.getD (d + 2) 0
  let a1 := f.2.getD (d + 1) 0
  if a2 = 0 then
    if a1 = 0 then some f else none
  else
    let pts' := dropLoc d f pts
    let f' := nFormK pts'
    if pts'.length = d + 2 ∧ f'.2.getD (d + 1) 0 = 0 then some f' else none

theorem length_liftPts (pts : List (K × E)) : (liftPts pts).length = pts.length := by
  simp [liftPts]

theorem decode1K_eq (d : ℕ) (pts : List (K × E)) :
    decode1 d (liftPts pts) = (decode1K d pts).map fun f ↦ (f.1.map ofK, f.2) := by
  have hx2 : ((liftPts pts).getD (d + 2) (0, 0)).1 = ofK ((pts.getD (d + 2) (0, 0)).1) := by
    unfold liftPts
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases pts[d + 2]? with
    | none => exact (map_zero (algebraMap K E)).symm
    | some q => rfl
  have hfind : ∀ (a2 a1 : E), (liftPts pts).findIdx (fun p ↦
      decide (a2 * (p.1 - ofK ((pts.getD (d + 2) (0, 0)).1)) = a1)) =
      pts.findIdx (fun p ↦ decide (a2 * ofK (p.1 - (pts.getD (d + 2) (0, 0)).1) = a1)) := by
    intro a2 a1
    unfold liftPts
    rw [List.findIdx_map]
    refine congrArg (List.findIdx · pts) (funext fun p ↦ ?_)
    simp only [Function.comp_apply, ofK_sub]
  have herase : ∀ i, (liftPts pts).eraseIdx i = liftPts (pts.eraseIdx i) := fun i ↦ by
    unfold liftPts
    rw [List.eraseIdx_map]
  set a2 := (nFormK pts).2.getD (d + 2) 0
  set a1 := (nFormK pts).2.getD (d + 1) 0
  have hf := nFormK_eq pts
  unfold decode1 decode1K dropLoc
  dsimp only
  rw [hf]
  dsimp only
  by_cases h2 : a2 = 0
  · rw [ite_eq_left h2, ite_eq_left h2]
    by_cases h1 : a1 = 0
    · rw [ite_eq_left h1, ite_eq_left h1]
      rfl
    · rw [ite_eq_right h1, ite_eq_right h1]
      rfl
  · rw [ite_eq_right h2, ite_eq_right h2, hx2, hfind, herase, nFormK_eq, length_liftPts]
    by_cases h3 : (pts.eraseIdx (pts.findIdx fun p ↦ decide (a2 * ofK (p.1 -
        (pts.getD (d + 2) (0, 0)).1) = a1))).length = d + 2 ∧ (nFormK (pts.eraseIdx
          (pts.findIdx fun p ↦ decide (a2 * ofK (p.1 - (pts.getD (d + 2) (0, 0)).1) = a1)))).2.getD
          (d + 1) 0 = 0
    · rw [ite_eq_left h3, ite_eq_left h3]
      rfl
    · rw [ite_eq_right h3, ite_eq_right h3]
      rfl

end
end LeanVM.Protocol.Whir.Sound.Newton

/-!
# The descent, compiled form

The descent over arrays with no embedding and no structure carrying proofs: a domain point is
`ofK (K.ofBits x)` (`ptE`), one-error decoding has its nodes in `K` (`newtonDecC`), a level's shape
is four numbers (`lvC`), the rounds are walked from the last by structural recursion on their
reversal (`descRevC`). Each is the array descent's (`newtonDecC_eq`, `descRevC_eq`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open LeanVM.Protocol.Whir.Params Newton

@[expose] public section

/-- The domain point `x_x`. -/
def ptE (x : ℕ) : E := ofK (K.ofBits x)

/-- A level's shape `(κ, R, ℓ, A)`. -/
def lvC (μ R i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let lv := (levelsOf μ R).getD i junkLv
  if lv.1 + lv.2.1 ≤ 64 ∧ 1 ≤ lv.2.1 then (lv.1, lv.2.1, lv.2.2.1, lv.2.2.2.1) else (0, 1, 0, 1)

theorem lvC_eq (μ R i : ℕ) : lvC μ R i =
    ((codesOf μ R i).κ, (codesOf μ R i).R, (codesOf μ R i).ℓ, (codesOf μ R i).A) := by
  unfold lvC codesOf mkCode
  dsimp only
  split_ifs <;> rfl

/-- The folds of every column. -/
def foldsAC (n : ℕ) (rounds : List FoldRound) (OA : AV) : AV :=
  Array.ofFn fun x : Fin n ↦ foldsCA (ptE x) rounds (OA.getD x #[])

/-- The agreement set's columns. -/
def agreeC (n m : ℕ) (r : FoldRound) (VA QA : AV) : List (Fin n) :=
  (List.finRange n).filter fun (x : Fin n) ↦
    let f := foldCA (ptE x) r (QA.getD x #[])
    let vx := VA.getD x #[]
    (List.finRange (2 ^ m)).all fun k ↦
      let a := vx.getD k 0
      let b := f.getD k 0
      decide (a = b)

/-- Lane `k`'s points on the window, nodes in `K`. -/
def winPtsC {n : ℕ} (d : ℕ) (QA : AV) (cols : List (Fin n)) (k : ℕ) : List (K × E) :=
  (cols.take (d + 3)).map fun (x : Fin n) ↦ (K.ofBits x, (QA.getD x #[]).getD k 0)

/-- Every lane's one-error decoding on the window. -/
def decFs {n : ℕ} (d m : ℕ) (QA : AV) (cols : List (Fin n)) : Array (Option (List K × List E)) :=
  Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦ decode1K d (winPtsC d QA cols k)

/-- The decoded lanes' values on the `n` columns. -/
def valsOf (n m : ℕ) (fs : Array (Option (List K × List E))) : AV :=
  Array.ofFn fun x : Fin n ↦ Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
    nEvalK ((fs.getD k none).getD ([], [])).1 ((fs.getD k none).getD ([], [])).2 (K.ofBits x)

/-- The columns of `cols` where the values disagree with the word. -/
def badCols {n : ℕ} (m : ℕ) (QA : AV) (cols : List (Fin n)) (V : AV) : List (Fin n) :=
  cols.filter fun (x : Fin n) ↦
    let vx := V.getD x #[]
    let qx := QA.getD x #[]
    (List.finRange (2 ^ (m + 1))).any fun k ↦
      let a := vx.getD k 0
      let b := qx.getD k 0
      !decide (a = b)

/-- The values kept if they disagree with the word on one column at most. -/
def checkStage {n : ℕ} (m : ℕ) (QA : AV) (cols : List (Fin n)) (V : AV) : Option AV :=
  if (badCols m QA cols V).length ≤ 1 then some V else none

/-- The decoded lanes' values, if every lane decodes. -/
def decStage (n m : ℕ) (QA : AV) (cols : List (Fin n)) (fs : Array (Option (List K × List E))) :
    Option AV :=
  if fs.all (·.isSome) then checkStage m QA cols (valsOf n m fs) else none

/-- **One-error decoding over arrays, nodes in `K`.** -/
def newtonDecC (n d m : ℕ) (QA : AV) (cols : List (Fin n)) : Option AV :=
  if d + 3 ≤ cols.length then decStage n m QA cols (decFs d m QA cols) else none

theorem bne_eq_not_decide (a b : E) : (a != b) = !decide (a = b) := by
  rw [bne, beq_eq_decide]

theorem winPtsA_domain {κ R : ℕ} (h : κ + R ≤ 64) (d : ℕ) (QA : AV)
    (cols : List (Fin (2 ^ (κ + R)))) (k : ℕ) :
    winPtsA (domain κ R h) d QA cols k = liftPts (winPtsC d QA cols k) := by
  unfold winPtsA winPtsC liftPts
  rw [List.map_map]
  rfl

theorem newtonDecC_eq {κ R : ℕ} (h : κ + R ≤ 64) (d m : ℕ) (QA : AV)
    (cols : List (Fin (2 ^ (κ + R)))) :
    newtonDecC (2 ^ (κ + R)) d m QA cols = newtonDecA (domain κ R h) d m QA cols := by
  unfold newtonDecC newtonDecA decStage checkStage badCols valsOf decFs
  have hfs : (Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦ decode1 d (winPtsA (domain κ R h) d QA cols k)) =
      (Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦ decode1K d (winPtsC d QA cols k)).map
        (Option.map fun f ↦ (f.1.map ofK, f.2)) := by
    rw [Array.map_ofFn]
    congr 1
    funext k
    rw [winPtsA_domain h, decode1K_eq]
    rfl
  rw [hfs]
  set A := Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦ decode1K d (winPtsC d QA cols k)
  have hall : (A.map (Option.map fun f : List K × List E ↦ (f.1.map ofK, f.2))).all (·.isSome) =
      A.all (·.isSome) := by
    rw [Array.all_map]
    congr 1
    funext o
    simp
  have hget : ∀ k : ℕ, ((A.map (Option.map fun f : List K × List E ↦ (f.1.map ofK, f.2))).getD k
      none).getD ([], []) = (((A.getD k none).getD ([], [])).1.map ofK,
        ((A.getD k none).getD ([], [])).2) := fun k ↦ by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    rcases A[k]? with _ | o
    · rfl
    · rcases o with _ | f <;> rfl
  have hV : (Array.ofFn fun x : Fin (2 ^ (κ + R)) ↦ Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
      nEval (((A.map (Option.map fun f : List K × List E ↦ (f.1.map ofK, f.2))).getD k none).getD
        ([], [])).1 (((A.map (Option.map fun f : List K × List E ↦ (f.1.map ofK, f.2))).getD k
          none).getD ([], [])).2 (domain κ R h x)) =
      Array.ofFn fun x : Fin (2 ^ (κ + R)) ↦ Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
        nEvalK ((A.getD k none).getD ([], [])).1 ((A.getD k none).getD ([], [])).2 (K.ofBits x) := by
    congr 1
    funext x
    congr 1
    funext k
    rw [hget, nEvalK_eq]
    rfl
  dsimp only
  rw [hall, hV]
  simp only [bne_eq_not_decide]

/-- **The descent within a level, compiled form**: the rounds reversed, the last first. -/
def descRevC (n d A ℓ : ℕ) (OA : AV) : List FoldRound → ℕ → AV → Option (ℕ × AV)
  | [], m, VA => some (m, VA)
  | r :: rrev, m, VA =>
    let QA := foldsAC n rrev.reverse OA
    let cols := agreeC n m r VA QA
    if A - (ℓ - (rrev.length + 1)) ≤ cols.length then
      (newtonDecC n d m QA cols).bind fun TA ↦ descRevC n d A ℓ OA rrev (m + 1) TA
    else none

theorem foldsAC_eq {κ R : ℕ} (h : κ + R ≤ 64) (rounds : List FoldRound) (OA : AV) :
    foldsAC (2 ^ (κ + R)) rounds OA = foldsAA (domain κ R h) rounds OA := rfl

theorem agreeC_eq {κ R : ℕ} (h : κ + R ≤ 64) (m : ℕ) (r : FoldRound) (VA QA : AV) :
    agreeC (2 ^ (κ + R)) m r VA QA = agreeA (domain κ R h) m r VA QA := by
  unfold agreeC agreeA
  simp only [beq_eq_decide]
  rfl

theorem descRevC_eq {κ R : ℕ} (h : κ + R ≤ 64) (d A ℓ : ℕ) (OA : AV) :
    ∀ (rs : List FoldRound) (m : ℕ) (VA : AV),
      descRevC (2 ^ (κ + R)) d A ℓ OA rs.reverse m VA =
        descendRoundsA (domain κ R h) d (fun j ↦ A - (ℓ - j)) OA rs m VA := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil => intro m VA; rw [descendRoundsA_nil]; rfl
  | append_singleton rs r ih =>
    intro m VA
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, descendRoundsA_concat,
      descRevC]
    rw [List.reverse_reverse, List.length_reverse, foldsAC_eq h, agreeC_eq h, newtonDecC_eq h]
    split_ifs
    · rcases newtonDecA (domain κ R h) d m (foldsAA (domain κ R h) rs OA)
        (agreeA (domain κ R h) m r VA (foldsAA (domain κ R h) rs OA)) with _ | TA
      · rfl
      · exact ih (m + 1) TA
    · rfl

end
end LeanVM.Protocol.Whir.Sound
