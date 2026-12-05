module

public import LeanVM.Protocol.Whir.Sound.Descent
public import LeanVM.Protocol.Whir.Sound.Newton
public import LeanVM.Protocol.Whir.Sound.DescentV
import LeanVM.Prover.Ntt
public import Statement.Prover.Ntt
import LeanVM.ToMathlib.Finset
import LeanVM.ToMathlib.Array

-- LeanVM/Protocol/Whir/Sound/NewtonDecoder.lean
section

/-!
# The near-tuple decoder of one error

`newtonNearDecoder`: on a set `S` of at least `d + 3` columns, each lane is decoded with one error
(`Newton.decode1`) on the first `d + 3` columns of `S`; if every lane decodes and the tuple is near
on all of `S` (`NearT`), it is the output. A near tuple disagrees with each lane on at most one
column of the window, so one-error decoding returns it (`Newton.decode1_eq`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters Polynomial Newton

@[expose] public section

variable {n m : ℕ}

/-- The columns of `S`, in increasing order. -/
def colsOf (S : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter (· ∈ S)

theorem nodup_colsOf (S : Finset (Fin n)) : (colsOf S).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_colsOf {S : Finset (Fin n)} {x : Fin n} : x ∈ colsOf S ↔ x ∈ S := by
  simp [colsOf]

theorem length_colsOf (S : Finset (Fin n)) : (colsOf S).length = S.card := by
  rw [← List.toFinset_card_of_nodup (nodup_colsOf S)]
  congr 1
  ext x
  simp [mem_colsOf]

/-- The window: the first `d + 3` columns of `S`, in increasing order. -/
def window (d : ℕ) (S : Finset (Fin n)) : List (Fin n) := (colsOf S).take (d + 3)

/-- Lane `v`'s points on the window. -/
def winPts (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E) (S : Finset (Fin n))
    (v : Fin (m + 1) → Bool) : List (E × E) :=
  (window d S).map fun x ↦ (dom x, Q v x)

open Classical in
/-- **One-error near-tuple decoding**: every lane decoded on the window, the tuple kept if
near. -/
noncomputable def newtonDec (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (S : Finset (Fin n)) : Option ((Fin (m + 1) → Bool) → E[X]) :=
  if d + 3 ≤ S.card then
    if h : ∀ v, (decode1 d (winPts dom d Q S v)).isSome then
      if NearT dom Q d S (fun v ↦ nP ((decode1 d (winPts dom d Q S v)).get (h v)).1
          ((decode1 d (winPts dom d Q S v)).get (h v)).2) then
        some fun v ↦ nP ((decode1 d (winPts dom d Q S v)).get (h v)).1
          ((decode1 d (winPts dom d Q S v)).get (h v)).2
      else none
    else none
  else none

theorem length_window {d : ℕ} {S : Finset (Fin n)} (hS : d + 3 ≤ S.card) :
    (window d S).length = d + 3 := by
  rw [window, List.length_take, length_colsOf]; omega

theorem nodup_winPts (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (S : Finset (Fin n)) (v : Fin (m + 1) → Bool) : ((winPts dom d Q S v).map (·.1)).Nodup := by
  rw [winPts, List.map_map]
  exact ((nodup_colsOf S).sublist (List.take_sublist _ _)).map dom.injective

/-- A near tuple's lane disagrees with the window's points at one index at most. -/
theorem exists_err {dom : Fin n ↪ E} {d : ℕ} {Q : (Fin (m + 1) → Bool) → Fin n → E}
    {S : Finset (Fin n)} (hS : d + 3 ≤ S.card) {T : (Fin (m + 1) → Bool) → E[X]}
    (hT : NearT dom Q d S T) (v : Fin (m + 1) → Bool) :
    ∃ e < d + 3, ∀ i (hi : i < (winPts dom d Q S v).length), i ≠ e →
      (T v).eval (winPts dom d Q S v)[i].1 = (winPts dom d Q S v)[i].2 := by
  classical
  have hlen : (winPts dom d Q S v).length = d + 3 := by rw [winPts, List.length_map, length_window hS]
  by_cases hex : ∃ e, ∃ he : e < (window d S).length, (T v).eval (dom (window d S)[e]) ≠
      Q v (window d S)[e]
  · obtain ⟨e, he, hbad⟩ := hex
    refine ⟨e, by rw [length_window hS] at he; exact he, fun i hi hie ↦ ?_⟩
    have hi' : i < (window d S).length := by simpa [winPts] using hi
    simp only [winPts, List.getElem_map]
    by_contra hbad'
    have hnd : (window d S).Nodup := (nodup_colsOf S).sublist (List.take_sublist _ _)
    have hmem : ∀ j (hj : j < (window d S).length), (window d S)[j] ∈ S := fun j hj ↦
      mem_colsOf.mp (List.mem_of_mem_take (List.getElem_mem hj))
    have hsub : ({(window d S)[e], (window d S)[i]} : Finset (Fin n)) ⊆
        S.filter fun x ↦ ∃ v, (T v).eval (dom x) ≠ Q v x := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hmem e he, v, hbad⟩
      · exact Finset.mem_filter.mpr ⟨hmem i hi', v, hbad'⟩
    have hne : (window d S)[e] ≠ (window d S)[i] := fun h ↦
      hie ((List.Nodup.getElem_inj_iff hnd).mp h).symm
    have := (Finset.card_le_card hsub).trans hT.2
    rw [Finset.card_pair hne] at this
    omega
  · refine ⟨0, by omega, fun i hi _ ↦ ?_⟩
    have hi' : i < (window d S).length := by simpa [winPts] using hi
    simp only [winPts, List.getElem_map]
    by_contra hbad
    exact hex ⟨i, hi', hbad⟩

/-- **The one-error near-tuple decoder.** -/
noncomputable def newtonNearDecoder : NearDecoder where
  dec dom d Q S := newtonDec dom d Q S
  sound dom d Q S T h := by
    unfold newtonDec at h
    split_ifs at h with h0 h1 h2
    · rw [Option.some.injEq] at h
      exact h ▸ h2
  complete dom d Q S T hS hT := by
    have hlane : ∀ v, ∃ f, decode1 d (winPts dom d Q S v) = some f ∧ nP f.1 f.2 = T v := fun v ↦ by
      obtain ⟨e, he, hag⟩ := exists_err hS hT v
      exact decode1_eq (by rw [winPts, List.length_map, length_window hS])
        (nodup_winPts dom d Q S v) (hT.1 v) he hag
    have hall : ∀ v, (decode1 d (winPts dom d Q S v)).isSome := fun v ↦ by
      obtain ⟨f, hf, -⟩ := hlane v; rw [hf]; rfl
    have hTeq : (fun v ↦ nP ((decode1 d (winPts dom d Q S v)).get (hall v)).1
        ((decode1 d (winPts dom d Q S v)).get (hall v)).2) = T := by
      funext v
      obtain ⟨f, hf, hfT⟩ := hlane v
      simp only [hf, Option.get_some, hfT]
    unfold newtonDec
    rw [ite_eq_left hS, dite_eq_left hall, hTeq, ite_eq_left hT]
    rfl

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/NewtonV.lean
section

/-!
# One-error decoding over values

`newtonDecV`: `newtonDec`, each decoded lane evaluated on the domain from its Newton form
(`Newton.nEval`), the tuple kept if it disagrees with the word on at most one column of `S`; its
degree needs no check, one-error decoding returns degree at most `d` (`natDegree_decode1`). It is
`newtonDec`, evaluated (`newtonDecV_eq`), so a decoder over values (`newtonValsDecoder`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters Polynomial Newton

@[expose] public section

variable {n m : ℕ}

theorem decode1_len {d : ℕ} {pts : List (E × E)} {f : List E × List E}
    (h : decode1 d pts = some f) : f.1.length = f.2.length := by
  unfold decode1 at h
  simp only at h
  split_ifs at h <;> rw [Option.some.injEq] at h <;> subst h <;>
    · obtain ⟨h1, h2⟩ := nForm_fst (F := E) _
      rw [h1, h2, List.length_map]

/-- **One-error decoding over values.** -/
def newtonDecV (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (S : Finset (Fin n)) : Option ((Fin (m + 1) → Bool) → Fin n → E) :=
  if d + 3 ≤ S.card then
    if h : ∀ v, (decode1 d (winPts dom d Q S v)).isSome then
      if (S.filter fun x ↦ ∃ v, nEval ((decode1 d (winPts dom d Q S v)).get (h v)).1
          ((decode1 d (winPts dom d Q S v)).get (h v)).2 (dom x) ≠ Q v x).card ≤ 1 then
        some fun v x ↦ nEval ((decode1 d (winPts dom d Q S v)).get (h v)).1
          ((decode1 d (winPts dom d Q S v)).get (h v)).2 (dom x)
      else none
    else none
  else none

theorem newtonDecV_eq (dom : Fin n ↪ E) (d : ℕ) (Q : (Fin (m + 1) → Bool) → Fin n → E)
    (S : Finset (Fin n)) : newtonDecV dom d Q S = (newtonDec dom d Q S).map (valsT dom) := by
  unfold newtonDecV newtonDec
  by_cases hS : d + 3 ≤ S.card
  · rw [ite_eq_left hS, ite_eq_left hS]
    by_cases h : ∀ v, (decode1 d (winPts dom d Q S v)).isSome
    · rw [dite_eq_left h, dite_eq_left h]
      have hev : ∀ v x, nEval ((decode1 d (winPts dom d Q S v)).get (h v)).1
          ((decode1 d (winPts dom d Q S v)).get (h v)).2 (dom x) =
          (nP ((decode1 d (winPts dom d Q S v)).get (h v)).1
            ((decode1 d (winPts dom d Q S v)).get (h v)).2).eval (dom x) := fun v x ↦
        (nEval_eq _ _ _ (by rw [decode1_len (Option.some_get (h v)).symm]; omega)).symm
      simp only [hev]
      have hdeg : DegLE d fun v ↦ nP ((decode1 d (winPts dom d Q S v)).get (h v)).1
          ((decode1 d (winPts dom d Q S v)).get (h v)).2 := fun v ↦
        natDegree_decode1 (by rw [winPts, List.length_map, length_window hS])
          (Option.some_get (h v)).symm
      by_cases hc : (S.filter fun x ↦ ∃ v, (nP ((decode1 d (winPts dom d Q S v)).get (h v)).1
          ((decode1 d (winPts dom d Q S v)).get (h v)).2).eval (dom x) ≠ Q v x).card ≤ 1
      · rw [ite_eq_left hc, ite_eq_left ⟨hdeg, hc⟩]
        rfl
      · rw [ite_eq_right hc, ite_eq_right fun hn ↦ hc hn.2]
        rfl
    · rw [dite_eq_right h, dite_eq_right h]
      rfl
  · rw [ite_eq_right hS, ite_eq_right hS]
    rfl

/-- **One-error decoding over values**, a decoder over values. -/
def newtonValsDecoder : ValsDecoder newtonNearDecoder := ⟨newtonDecV, newtonDecV_eq⟩

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/DescentA.lean
section

/-!
# The descent over arrays

A tuple of `2^m` lanes on `n` columns is held as an array of columns, each the array of its lanes'
values (`toAV`); the level's word and its folds are read through `getD` (`Rep`). On these:
the fold of a column (`foldCA`), the agreement set's columns (`agreeA`), one-error decoding of a
tuple (`newtonDecA`), each equal to the function's (`foldsCA_getD`, `agreeA_eq`,
`newtonDecA_eq`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir Polynomial
open Newton

@[expose] public section

/-- Values held column by column. -/
abbrev AV := Array (Array E)

/-- A tuple's values, column by column, lane `k` the tuple's `(bitsEquiv m).symm k`. -/
def toAV (n m : ℕ) (f : (Fin m → Bool) → Fin n → E) : AV :=
  Array.ofFn fun x : Fin n ↦ Array.ofFn fun k : Fin (2 ^ m) ↦ f ((bitsEquiv m).symm k) x

/-- The array `A` holds `Q`: lane `u` of column `x` is `A[x][⟨u⟩]`. -/
def Rep {n m : ℕ} (A : AV) (Q : (Fin m → Bool) → Fin n → E) : Prop :=
  ∀ u x, Q u x = (A.getD x #[]).getD (bitsToNat u) 0

theorem bitsEquiv_symm_bitsToNat {m : ℕ} (u : Fin m → Bool) (h : bitsToNat u < 2 ^ m) :
    (bitsEquiv m).symm ⟨bitsToNat u, h⟩ = u := by
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (bitsEquiv_val u).symm

theorem rep_toAV {n m : ℕ} (f : (Fin m → Bool) → Fin n → E) : Rep (toAV n m f) f := by
  intro u x
  simp only [toAV, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
    Option.getD_some, bitsToNat_lt u]
  rw [bitsEquiv_symm_bitsToNat]

/-! ## Folds -/

/-- One fold of a column's lanes at the domain point `y`. -/
def foldCA (y : E) (r : FoldRound) (o : Array E) : Array E :=
  let b := r.beta * y
  let c := r.alpha + b
  Array.ofFn fun k : Fin ((o.size + 1) / 2) ↦
    let g := o.getD (2 * k) 0
    let h := o.getD (2 * k + 1) 0
    let t := c * g
    h + t

/-- The folds of a column. -/
def foldsCA (y : E) (rounds : List FoldRound) (o : Array E) : Array E :=
  rounds.foldl (fun o r ↦ foldCA y r o) o

theorem foldCA_getD (y : E) (r : FoldRound) (o : Array E) (k : ℕ) :
    (foldCA y r o).getD k 0 = foldC y r (o.getD · 0) k := by
  unfold foldCA foldC
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split_ifs with hk
  · rfl
  · simp only [Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
    simp

theorem foldsCA_getD (y : E) : ∀ (rounds : List FoldRound) (o : Array E) (k : ℕ),
    (foldsCA y rounds o).getD k 0 = foldsC y rounds (o.getD · 0) k
  | [], o, k => rfl
  | r :: rounds, o, k => by
    unfold foldsCA foldsC
    rw [List.foldl_cons, List.foldl_cons]
    have := foldsCA_getD y rounds (foldCA y r o) k
    unfold foldsCA foldsC at this
    rw [this, show (fun x ↦ (foldCA y r o).getD x 0) = foldC y r (fun x ↦ o.getD x 0) from
      funext (foldCA_getD y r o)]

/-- The folds of every column. -/
def foldsAA {n : ℕ} (dom : Fin n ↪ E) (rounds : List FoldRound) (O : AV) : AV :=
  Array.ofFn fun x : Fin n ↦ foldsCA (dom x) rounds (O.getD x #[])

theorem rep_foldsAA {n m : ℕ} (dom : Fin n ↪ E) (rounds : List FoldRound) {O : AV}
    {Ofun : ℕ → Fin n → E} (hO : ∀ j x, Ofun j x = (O.getD x #[]).getD j 0) :
    Rep (m := m) (foldsAA dom rounds O) (rowsOf m (foldsA dom rounds Ofun)) := by
  intro u x
  simp only [rowsOf, foldsA, foldsAA, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, Fin.is_lt,
    ↓reduceDIte, Option.getD_some, Fin.eta]
  rw [← Array.getD_eq_getD_getElem?, foldsCA_getD]
  congr 1
  funext j
  rw [hO]
  simp [Array.getD_eq_getD_getElem?]

theorem bitsToNat_symm {m : ℕ} (k : Fin (2 ^ m)) : bitsToNat ((bitsEquiv m).symm k) = k := by
  rw [← bitsEquiv_val, Equiv.apply_symm_apply]

/-! ## The agreement set -/

/-- The columns where the tuple `VA` of `2^m` lanes agrees with the fold of the word `QA`. -/
def agreeA {n : ℕ} (dom : Fin n ↪ E) (m : ℕ) (r : FoldRound) (VA QA : AV) : List (Fin n) :=
  (List.finRange n).filter fun (x : Fin n) ↦ (List.finRange (2 ^ m)).all fun k ↦
    (VA.getD x #[]).getD k 0 == (foldCA (dom x) r (QA.getD x #[])).getD k 0

theorem foldQ_rep {n m : ℕ} (dom : Fin n ↪ E) (r : FoldRound) {QA : AV}
    {Q : (Fin (m + 1) → Bool) → Fin n → E} (hQ : Rep QA Q) (u : Fin m → Bool) (x : Fin n) :
    foldQ dom r.alpha r.beta Q u x = (foldCA (dom x) r (QA.getD x #[])).getD (bitsToNat u) 0 := by
  rw [foldCA_getD, foldQ, foldC, hQ, hQ, bitsToNat_cons, bitsToNat_cons]
  simp only [Bool.toNat_true, Bool.toNat_false]
  congr 2 <;> ring_nf

theorem agreeA_eq {n m : ℕ} (dom : Fin n ↪ E) (r : FoldRound) {VA QA : AV}
    {V : (Fin m → Bool) → Fin n → E} {Q : (Fin (m + 1) → Bool) → Fin n → E} (hV : Rep VA V)
    (hQ : Rep QA Q) : agreeA dom m r VA QA = colsOf (agreeV V (foldQ dom r.alpha r.beta Q)) := by
  unfold agreeA colsOf
  refine List.filter_congr fun x _ ↦ ?_
  simp only [agreeV, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  constructor
  · intro h u
    have := h ⟨bitsToNat u, bitsToNat_lt u⟩ (List.mem_finRange _)
    rw [beq_iff_eq] at this
    rw [hV, foldQ_rep dom r hQ]
    exact this
  · intro h k _
    have := h ((bitsEquiv m).symm k)
    rw [hV, foldQ_rep dom r hQ, bitsToNat_symm] at this
    exact beq_iff_eq.mpr this

/-! ## One-error decoding over arrays -/

theorem getD_eq_get' {α : Type} (o : Option α) (h : o.isSome) (d : α) : o.getD d = o.get h := by
  cases o with
  | none => simp at h
  | some a => rfl

/-- Lane `k`'s points on the window, from the array. -/
def winPtsA {n : ℕ} (dom : Fin n ↪ E) (d : ℕ) (QA : AV) (cols : List (Fin n)) (k : ℕ) :
    List (E × E) :=
  (cols.take (d + 3)).map fun x ↦ (dom x, (QA.getD x #[]).getD k 0)

/-- **One-error decoding over arrays**, of a word `QA` of `2^(m+1)` lanes on the columns `cols`
of the agreement set. -/
def newtonDecA {n : ℕ} (dom : Fin n ↪ E) (d m : ℕ) (QA : AV) (cols : List (Fin n)) :
    Option AV :=
  if d + 3 ≤ cols.length then
    let fs := Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦ decode1 d (winPtsA dom d QA cols k)
    if fs.all (·.isSome) then
      let V := Array.ofFn fun x : Fin n ↦ Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
        nEval ((fs.getD k none).getD ([], [])).1 ((fs.getD k none).getD ([], [])).2 (dom x)
      if (cols.filter fun (x : Fin n) ↦ (List.finRange (2 ^ (m + 1))).any fun k ↦
          (V.getD x #[]).getD k 0 != (QA.getD x #[]).getD k 0).length ≤ 1 then some V else none
    else none
  else none

theorem winPtsA_eq {n m : ℕ} (dom : Fin n ↪ E) (d : ℕ) {QA : AV}
    {Q : (Fin (m + 1) → Bool) → Fin n → E} (hQ : Rep QA Q) (S : Finset (Fin n))
    (v : Fin (m + 1) → Bool) : winPtsA dom d QA (colsOf S) (bitsToNat v) = winPts dom d Q S v := by
  unfold winPtsA winPts window
  refine List.map_congr_left fun x _ ↦ ?_
  rw [hQ]

theorem length_filter_colsOf {n : ℕ} (S : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    ((colsOf S).filter fun x ↦ decide (p x)).length = (S.filter p).card := by
  rw [← length_colsOf]
  unfold colsOf
  rw [List.filter_filter]
  congr 1
  refine List.filter_congr fun x _ ↦ ?_
  simp [and_comm]

theorem newtonDecA_eq {n m : ℕ} (dom : Fin n ↪ E) (d : ℕ) {QA : AV}
    {Q : (Fin (m + 1) → Bool) → Fin n → E} (hQ : Rep QA Q) (S : Finset (Fin n)) :
    newtonDecA dom d m QA (colsOf S) = (newtonDecV dom d Q S).map (toAV n (m + 1)) := by
  have hfs : ∀ k : Fin (2 ^ (m + 1)), decode1 d (winPtsA dom d QA (colsOf S) k) =
      decode1 d (winPts dom d Q S ((bitsEquiv (m + 1)).symm k)) := fun k ↦ by
    rw [← winPtsA_eq dom d hQ S, bitsToNat_symm]
  unfold newtonDecA newtonDecV
  rw [length_colsOf]
  by_cases hS : d + 3 ≤ S.card
  · rw [ite_eq_left hS, ite_eq_left hS]
    have hall : (Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
        decode1 d (winPtsA dom d QA (colsOf S) k)).all (·.isSome) = true ↔
        ∀ v, (decode1 d (winPts dom d Q S v)).isSome := by
      rw [Array.all_eq_true]
      simp only [Array.size_ofFn, Array.getElem_ofFn]
      constructor
      · intro h v
        have := h (bitsToNat v) (bitsToNat_lt v)
        rwa [show bitsToNat v = ((⟨bitsToNat v, bitsToNat_lt v⟩ : Fin (2 ^ (m + 1))) : ℕ) from rfl,
          hfs, bitsEquiv_symm_bitsToNat] at this
      · intro h k hk
        rw [show k = ((⟨k, hk⟩ : Fin (2 ^ (m + 1))) : ℕ) from rfl, hfs]
        exact h _
    by_cases h : ∀ v, (decode1 d (winPts dom d Q S v)).isSome
    · rw [dite_eq_left h]
      simp only [hall.mpr h, ↓reduceIte]
      have hV : (Array.ofFn fun x : Fin n ↦ Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
          nEval (((Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
            decode1 d (winPtsA dom d QA (colsOf S) k)).getD k none).getD ([], [])).1
          (((Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
            decode1 d (winPtsA dom d QA (colsOf S) k)).getD k none).getD ([], [])).2 (dom x)) =
          toAV n (m + 1) fun v x ↦ nEval ((decode1 d (winPts dom d Q S v)).get (h v)).1
            ((decode1 d (winPts dom d Q S v)).get (h v)).2 (dom x) := by
        unfold toAV
        congr 1
        funext x
        congr 1
        funext k
        have hk : ((Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
            decode1 d (winPtsA dom d QA (colsOf S) k)).getD k none) =
            decode1 d (winPts dom d Q S ((bitsEquiv (m + 1)).symm k)) := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some,
            hfs]
        rw [hk, getD_eq_get' _ (h ((bitsEquiv (m + 1)).symm k))]
      rw [hV]
      have hrepV := rep_toAV (fun v x ↦ nEval ((decode1 d (winPts dom d Q S v)).get (h v)).1
        ((decode1 d (winPts dom d Q S v)).get (h v)).2 (dom x))
      have hcnt : ((colsOf S).filter fun (x : Fin n) ↦ (List.finRange (2 ^ (m + 1))).any fun k ↦
          ((toAV n (m + 1) fun v x ↦ nEval ((decode1 d (winPts dom d Q S v)).get (h v)).1
            ((decode1 d (winPts dom d Q S v)).get (h v)).2 (dom x)).getD x #[]).getD k 0 !=
            (QA.getD x #[]).getD k 0).length =
          (S.filter fun x ↦ ∃ v, nEval ((decode1 d (winPts dom d Q S v)).get (h v)).1
            ((decode1 d (winPts dom d Q S v)).get (h v)).2 (dom x) ≠ Q v x).card := by
        refine (congrArg List.length (List.filter_congr fun x _ ↦ ?_)).trans
          (length_filter_colsOf S _)
        rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
        constructor
        · rintro ⟨k, -, hk⟩
          refine ⟨(bitsEquiv (m + 1)).symm k, fun he ↦ ?_⟩
          rw [bne_iff_ne, ne_eq] at hk
          apply hk
          have h1 := hrepV ((bitsEquiv (m + 1)).symm k) x
          have h2 := hQ ((bitsEquiv (m + 1)).symm k) x
          beta_reduce at h1
          rw [bitsToNat_symm] at h1 h2
          rw [← h1, ← h2]
          exact he
        · rintro ⟨v, hv⟩
          refine ⟨⟨bitsToNat v, bitsToNat_lt v⟩, List.mem_finRange _, ?_⟩
          rw [bne_iff_ne]
          intro he
          apply hv
          have h1 := hrepV v x
          beta_reduce at h1
          rw [h1, hQ v x]
          exact he
      rw [hcnt]
      split_ifs <;> rfl
    · rw [dite_eq_right h]
      simp only [show ¬ ((Array.ofFn fun k : Fin (2 ^ (m + 1)) ↦
        decode1 d (winPtsA dom d QA (colsOf S) k)).all (·.isSome) = true) from fun h' ↦
          h (hall.mp h'), Bool.false_eq_true, ↓reduceIte, Option.map_none]
  · rw [ite_eq_right hS, ite_eq_right hS]
    rfl

/-! ## Within a level -/

/-- **The descent within a level, over arrays.** -/
def descendRoundsA {n : ℕ} (dom : Fin n ↪ E) (d : ℕ) (thr : ℕ → ℕ) (OA : AV)
    (rs : List FoldRound) (m : ℕ) (VA : AV) : Option (ℕ × AV) :=
  match _h : rs.getLast? with
  | none => some (m, VA)
  | some r =>
    let QA := foldsAA dom rs.dropLast OA
    let cols := agreeA dom m r VA QA
    if thr (rs.dropLast.length + 1) ≤ cols.length then
      (newtonDecA dom d m QA cols).bind fun TA ↦ descendRoundsA dom d thr OA rs.dropLast (m + 1) TA
    else none
termination_by rs.length
decreasing_by
  have : rs ≠ [] := fun h0 ↦ by simp [h0] at _h
  simp only [List.length_dropLast]
  have := List.length_pos_of_ne_nil this
  omega

theorem descendRoundsA_nil {n : ℕ} (dom : Fin n ↪ E) (d : ℕ) (thr : ℕ → ℕ) (OA : AV) (m : ℕ)
    (VA : AV) : descendRoundsA dom d thr OA [] m VA = some (m, VA) := by
  rw [descendRoundsA]; rfl

theorem descendRoundsA_concat {n : ℕ} (dom : Fin n ↪ E) (d : ℕ) (thr : ℕ → ℕ) (OA : AV)
    (rs : List FoldRound) (r : FoldRound) (m : ℕ) (VA : AV) :
    descendRoundsA dom d thr OA (rs ++ [r]) m VA =
      if thr (rs.length + 1) ≤ (agreeA dom m r VA (foldsAA dom rs OA)).length then
        (newtonDecA dom d m (foldsAA dom rs OA) (agreeA dom m r VA (foldsAA dom rs OA))).bind
          fun TA ↦ descendRoundsA dom d thr OA rs (m + 1) TA
      else none := by
  rw [descendRoundsA]
  split
  · rename_i h; simp at h
  · rename_i r' h
    simp only [List.getLast?_concat, Option.some.injEq] at h
    subst h
    simp only [List.dropLast_concat]

/-- A tuple's values as arrays, with its lane count. -/
def toAVS {n : ℕ} (T : Σ k, (Fin k → Bool) → Fin n → E) : ℕ × AV := (T.1, toAV n T.1 T.2)

/-- **The descent within a level over arrays is the descent over values**, with one-error
decoding. -/
theorem descendRoundsA_eq {n : ℕ} (dom : Fin n ↪ E) (d : ℕ) (thr : ℕ → ℕ) {OA : AV}
    {O : ℕ → Fin n → E} (hO : ∀ j x, O j x = (OA.getD x #[]).getD j 0) :
    ∀ (rs : List FoldRound) (m : ℕ) (V : (Fin m → Bool) → Fin n → E),
      descendRoundsA dom d thr OA rs m (toAV n m V) =
        (descendRoundsV newtonValsDecoder dom d thr O rs m V).map toAVS := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil =>
    intro m V
    rw [descendRoundsA_nil, descendRoundsV_nil]
    rfl
  | append_singleton rs r ih =>
    intro m V
    have hQ := rep_foldsAA (m := m + 1) dom rs hO
    rw [descendRoundsA_concat, descendRoundsV_concat, agreeA_eq dom r (rep_toAV V) hQ,
      length_colsOf]
    split_ifs
    · rw [newtonDecA_eq dom d hQ]
      show (Option.map _ (newtonDecV dom d _ _)).bind _ = Option.map toAVS ((newtonDecV dom d _ _).bind _)
      rcases newtonDecV dom d (rowsOf (m + 1) (foldsA dom rs O))
        (agreeV V (foldQ dom r.alpha r.beta (rowsOf (m + 1) (foldsA dom rs O)))) with _ | T
      · rfl
      · exact ih (m + 1) T
    · rfl

end
end LeanVM.Protocol.Whir.Sound

end

-- LeanVM/Protocol/Whir/Sound/DescentT.lean
section

/-!
# The descent across levels over arrays

The step up a level (`upAt`) evaluates, on the level's domain, the message whose block `u` is
the next level's lane `u`'s low part, plus `Ŵ_κ` times the high part. Over arrays (`upAtA`): the
low parts by the inverse transform (`novelInvE`), the message (`msgA`) evaluated by the additive
NTT limb by limb (`Prover.ntt`, `Prover.Enc.ntt_getD`), `Ŵ_κ(x)` and the novel basis at `x` from
the table of `Ŵ_c` on the basis (`Prover.hatAt`). The final polynomial is evaluated from the same
table (`polyOfAtH`). So the descent across levels over arrays (`descendTraceA`) is the descent over
values with one-error decoding (`descendTraceA_eq`).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open LeanVM.Prover Polynomial Finset

@[expose] public section

/-- `X_c(x_x)` from the table of `Ŵ_i` on the basis. -/
def novelAtH (c x : ℕ) : K := ∏ i ∈ range 64, if c.testBit i then hatAt i x else 1

/-- The polynomial of novel coefficients `cs` at `x_x`, from the table. -/
def polyOfAtH (cs : List E) (x : ℕ) : E :=
  ((List.range cs.length).map fun c ↦
    let a := cs.getD c 0
    let v := ofK (novelAtH c x)
    a * v).sum

theorem novelAtH_eq (c x : ℕ) : novelAtH c x = novelAt c (K.ofBits x) := by
  unfold novelAtH novelAt
  refine prod_congr rfl fun i hi ↦ ?_
  rw [Enc.hatAt_eq (mem_range.mp hi)]

theorem polyOfAtH_eq (cs : List E) (x : ℕ) : polyOfAtH cs x = polyOfAt cs (K.ofBits x) := by
  unfold polyOfAtH polyOfAt
  rw [Finset.sum_range_eq_sum_map_range]
  simp only [novelAtH_eq]

/-- The message of the step up: entry `u + 2^m w` is entry `w` of the low part of lane `u` of the
next level's tuple `VA'`, read off its first `2^κ'` columns. -/
def msgA (κ κ' m : ℕ) (VA' : AV) : Array E :=
  let inv := Array.ofFn fun u : Fin (2 ^ m) ↦
    novelInvE κ' (Array.ofFn fun v : Fin (2 ^ κ') ↦ (VA'.getD v #[]).getD u 0)
  Array.ofFn fun j : Fin (2 ^ κ) ↦ (inv.getD (j % 2 ^ m) #[]).getD (j / 2 ^ m) 0

/-- **The step up a level over arrays**: one lane on the `2^(κ+R)` columns. -/
def upAtA (κ κ' m R : ℕ) (VA' : AV) (high : List E) : AV :=
  let g := msgA κ κ' m VA'
  let tw := nttTwiddles (κ + R) κ
  let l0 := ntt tw κ R (g.map fun e ↦ e.limb 0)
  let l1 := ntt tw κ R (g.map fun e ↦ e.limb 1)
  Array.ofFn fun x : Fin (2 ^ (κ + R)) ↦
    let lo := E.ofLimbs (l0.getD x 0) (l1.getD x 0)
    let hv := ofK (hatAt κ x)
    let p := polyOfAtH high x
    let t := hv * p
    #[lo + t]

theorem toAV_zero {n : ℕ} (f : (Fin 0 → Bool) → Fin n → E) :
    toAV n 0 f = Array.ofFn fun x : Fin n ↦ #[f (fun i ↦ i.elim0) x] := by
  unfold toAV
  congr 1
  funext x
  have hc : ∀ k, (bitsEquiv 0).symm k = (fun i : Fin 0 ↦ i.elim0) := fun k ↦ funext fun i ↦ i.elim0
  simp only [hc]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp

theorem limbArr_getD (i : Fin 2) (y : Array E) (j : ℕ) :
    (limbArr i y).getD j 0 = (y.getD j 0).limb i := by
  unfold limbArr
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases y[j]? <;> simp [limb_zero]

theorem msgA_getD {κ' m : ℕ} {n' : ℕ} (hn' : 2 ^ κ' ≤ n') (V' : (Fin m → Bool) → Fin n' → E)
    (p : Fin (m + κ') → Bool) :
    (msgA (m + κ') κ' m (toAV n' m V')).getD (bitsToNat p) 0 =
      joinMsg rfl (fun u w ↦ (novelInvE κ' (Array.ofFn fun v : Fin (2 ^ κ') ↦
        V' u (Fin.castLE hn' v))).getD (bitsToNat w) 0) p := by
  set u : Fin m → Bool := fun i ↦ p (Fin.castAdd κ' i)
  set w : Fin κ' → Bool := fun i ↦ p (Fin.natAdd m i)
  have hp : bitsToNat p = bitsToNat u + 2 ^ m * bitsToNat w := by
    rw [← bitsToNat_append]
    congr 1
    exact (Fin.append_castAdd_natAdd).symm
  have hu := bitsToNat_lt u
  have hmod : bitsToNat p % 2 ^ m = bitsToNat u := by
    rw [hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have hdiv : bitsToNat p / 2 ^ m = bitsToNat w := by
    rw [hp, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hu, zero_add]
  unfold msgA joinMsg
  simp only [Fin.cast_eq_self]
  rw [Array.getD_ofFn _ (bitsToNat_lt p)]
  simp only [hmod, hdiv]
  rw [Array.getD_ofFn _ hu]
  congr 2
  congr 1
  funext v
  have := rep_toAV V' u (Fin.castLE hn' v)
  rw [this]
  rfl

/-- **The step up a level over arrays is `upAt`.** -/
theorem upAtA_eq {κ' m R : ℕ} {n' : ℕ} (hn' : 2 ^ κ' ≤ n') (h64 : m + κ' + R ≤ 64) (hR : 1 ≤ R)
    (V' : (Fin m → Bool) → Fin n' → E) (high : List E) :
    upAtA (m + κ') κ' m R (toAV n' m V') high =
      toAV (2 ^ (m + κ' + R)) 0 fun _ x ↦ upAt κ' m hn' rfl V' high (K.ofBits x) := by
  rw [toAV_zero]
  dsimp only [upAtA]
  refine congrArg Array.ofFn (funext fun x ↦ ?_)
  refine congrArg (fun z : E ↦ #[z]) ?_
  rw [upAt, Enc.hatAt_eq (by omega), polyOfAtH_eq]
  refine congrArg (fun z : E ↦ z + ofK (normVanishingAt (m + κ') (K.ofBits x)) *
    polyOfAt high (K.ofBits x)) ?_
  rw [Enc.ntt_getD (by omega) _ x.isLt, Enc.ntt_getD (by omega) _ x.isLt]
  symm
  refine (ofLimbs_limb _).symm.trans ?_
  refine congrArg₂ E.ofLimbs ?_ ?_ <;>
  · rw [limb_sum, Complete.encKAt]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [limb_mul_ofK, ← limbArr, limbArr_getD, msgA_getD hn' V' p]

theorem upAtA_eq' {κ κ' m R : ℕ} {n' : ℕ} (hn' : 2 ^ κ' ≤ n') (hκ : κ = m + κ')
    (h64 : κ + R ≤ 64) (hR : 1 ≤ R) (V' : (Fin m → Bool) → Fin n' → E) (high : List E) :
    upAtA κ κ' m R (toAV n' m V') high =
      toAV (2 ^ (κ + R)) 0 fun _ x ↦ upAt κ' m hn' hκ V' high (K.ofBits x) := by
  subst hκ
  exact upAtA_eq hn' h64 hR V' high

/-! ## Across levels -/

/-- **The descent across levels, over arrays.** -/
def descendTraceA (codes : ℕ → LevelCode) (OAs : List AV) :
    WhirTrace → ℕ → Option (ℕ × AV)
  | .final rounds folded, i => descendRoundsA (codes i).dom (codes i).deg (codes i).thr
      (OAs.getD i #[]) rounds 0
      (Array.ofFn fun x : Fin (codes i).n ↦ #[polyOfAtH folded x])
  | .mid rounds high rest, i => (descendTraceA codes OAs rest (i + 1)).bind fun T' ↦
      if T'.1 = (codes (i + 1)).ℓ ∧ (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ then
        descendRoundsA (codes i).dom (codes i).deg (codes i).thr (OAs.getD i #[])
          rounds 0 (upAtA (codes i).κ (codes (i + 1)).κ (codes (i + 1)).ℓ (codes i).R T'.2 high)
      else none

/-- **The descent across levels over arrays is the descent over values**, with one-error
decoding. -/
theorem descendTraceA_eq (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word)) {OAs : List AV}
    (hO : ∀ i j (v : Fin (codes i).n), laneO i cs (codes i).n j v =
      ((OAs.getD i #[]).getD v #[]).getD j 0) :
    ∀ (tr : WhirTrace) (i : ℕ), descendTraceA codes OAs tr i =
      (descendTraceV newtonValsDecoder codes cs tr i).map toAVS
  | .final rounds folded, i => by
    have hV : (Array.ofFn fun x : Fin (codes i).n ↦ #[polyOfAtH folded x]) =
        toAV (codes i).n 0 fun _ x ↦ polyOfAt folded (K.ofBits x) := by
      rw [toAV_zero]
      simp only [polyOfAtH_eq]
    rw [descendTraceA, descendTraceV, hV,
      descendRoundsA_eq _ _ _ (hO i)]
  | .mid rounds high rest, i => by
    rw [descendTraceA, descendTraceV, descendTraceA_eq codes cs hO rest (i + 1)]
    rcases descendTraceV newtonValsDecoder codes cs rest (i + 1) with _ | ⟨k, V'⟩
    · rfl
    · simp only [Option.map_some, Option.bind_some, toAVS]
      by_cases h1 : k = (codes (i + 1)).ℓ
      · subst h1
        by_cases h2 : (codes i).κ = (codes (i + 1)).ℓ + (codes (i + 1)).κ
        · rw [ite_eq_left ⟨rfl, h2⟩, dite_eq_left ⟨rfl, h2⟩,
            upAtA_eq' (two_pow_le_n (codes (i + 1))) h2 (codes i).h64 (codes i).hR V' high]
          exact descendRoundsA_eq _ _ _ (hO i) rounds 0 _
        · rw [ite_eq_right fun h ↦ h2 h.2, dite_eq_right fun h ↦ h2 h.2]
          rfl
      · rw [ite_eq_right fun h ↦ h1 h.1, dite_eq_right fun h ↦ h1 h.1]
        rfl

end
end LeanVM.Protocol.Whir.Sound

end
