module

public import LeanVM.Privacy.Live

/-!
# Restoring the live state and evaluation after three position rounds

The three low folds leave 200 live entries. Recreate the full prover state from
these and the public weights and challenges. Summing the verifier's expression
at this state then gives the claim required for backwards reconstruction.
-/

@[expose] public section

namespace LeanVM.Privacy.Coordinates

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr

noncomputable section

/-- Three folds leave eight values in each of the 25 live lanes. -/
theorem Tracks.three {a b : Array E} {k : ℕ} (h : Tracks 64 k a b) (x y z : E) :
    expand (live (foldPairsA z (foldPairsA y (foldPairsA x a)))) k =
      foldPairsA z (foldPairsA y (foldPairsA x b)) :=
  (((h.fold (n := 32) x).fold (n := 16) y).fold (n := 8) z).expand_live

/-- Public reconstruction of a position state. Its weights use a zero input row. -/
def rebuild (w : Array E) (ys : List E) (y : Live) : PosState :=
  ⟨expand y 0, expand y 1, expand y 2,
    (ys.foldl posFold (posStart (fun _ ↦ 0) w)).wt⟩

/-- Keeping just `t0` on its first 200 entries suffices at the third fold. -/
theorem rebuild_eq (row : ℕ → E) (w : Array E) (ys : List E) (hy : ys.length = 3) :
    let st := ys.foldl posFold (posStart row w)
    rebuild w ys (live st.t0) = st := by
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hy
  have expand_start (f : ℕ → E) : posStart f w =
      ⟨padded f, padded (fun j ↦ f (keccakAlong j 1)), padded (fun j ↦ f (keccakAlong j 2)),
        padded (fun j ↦ w.getD j 0)⟩ := rfl
  dsimp only [rebuild, List.foldl_cons, List.foldl_nil, posFold]
  rw [PosState.mk.injEq, expand_start row, expand_start]
  dsimp only
  exact ⟨(tracks_self row).three x y z,
    (tracks_start row 1).three x y z, (tracks_start row 2).three x y z, rfl⟩

/-- The position claim as a sum over the actual arrays. -/
def evaluation (κ : E) (st : PosState) : E :=
  ∑ u ∈ Finset.range st.t0.size, st.wt.getD u 0 *
    (κ * st.t0.getD u 0 + (κ + st.t1.getD u 0) * st.t2.getD u 0)

/-- The equality with the existing position family at any stage. -/
theorem evaluation_eq {T : States} {P : ℕ} {s : E} {w c pre : List E} {st : PosState}
    (h : PosInv T P s w c pre st) :
    evaluation (kappaAt s) st = FX T P s w c pre := by
  rw [evaluation, h.1.2.1, FX]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [phi, h.1.2.2 i hi', h.2.1.2.2 i hi', h.2.2.1.2.2 i hi', h.2.2.2.2.2 i hi']

/-- Folding once for each challenge maintains the prover's position invariant. -/
theorem pos_fold_all {T : States} {P : ℕ} {s : E} {w c pre : List E} {st : PosState}
    (ys : List E) (h : PosInv T P s w c pre st) (hlen : pre.length + ys.length ≤ 11) :
    PosInv T P s w c (pre ++ ys) (ys.foldl posFold st) := by
  induction ys generalizing pre st with
  | nil => simpa using h
  | cons y ys ih =>
    rw [List.length_cons] at hlen
    simpa using ih (posInv_fold h (by omega) y) (by simp; omega)

/-- The retained array at the cut after the pack challenges and three position draws. -/
def retained (w : List E) (st : PackState) (xs ys : List E) : Live :=
  live (ys.foldl posFold (boundary w st xs)).t0

/-- Rebuilding from the cut gives the exact state for the remaining position rounds. -/
theorem rebuild_retained (w : List E) (st : PackState) (xs ys : List E) (hy : ys.length = 3) :
    rebuild w.toArray ys (retained w st xs ys) = ys.foldl posFold (boundary w st xs) :=
  rebuild_eq _ _ _ hy

/-- Reading only the actual product evaluation, the retained packets and the
200 live entries recovers every scalar up to the cut. -/
theorem recover_cut (col : ℕ → K) {P d : ℕ} (hd : d < 12) (s : E)
    (r w xs : List E) (ds : List (E × Option E)) (hr : r.length = P + 1)
    (hn : r.headD 0 ≠ 0) (hx : xs.length = P + 1) (hi : ∀ x ∈ xs, x * (1 + x) ≠ 0)
    (hlen : ds.length = 3)
    (hz : Roots (kappaAt s) (boundary w (initial col P d s r) xs) ds) :
    let v := productValue col P d s r w
    let st := initial col P d s r
    let κ := kappaAt s
    let ys := ds.map Prod.fst
    let y := retained w st xs ys
    recover (packets κ w st v xs ds) (evaluation κ (rebuild w.toArray ys y)) =
      (v, scalars κ w st xs ys) := by
  have hc : ColAgree P col col := fun _ _ ↦ rfl
  have inv := boundary_inv w xs hr (packInv_start hc hd s r) hx
  have hy : (ds.map Prod.fst).length = 3 := by simp [hlen]
  have h := evaluation_eq (pos_fold_all (ds.map Prod.fst) inv (by rw [hy]; decide))
  rw [List.nil_append] at h
  dsimp only
  rw [rebuild_retained w _ _ _ hy]
  unfold initial
  rw [h]
  exact recover_layer col hd s r w xs ds hr hn hx hi (by omega) hz

end

end LeanVM.Privacy.Coordinates
