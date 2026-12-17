module

public import LeanVM.Privacy.PositionTrace

/-!
# Pack and segment splits in one layer

On a fixed tape, the product evaluation determines the first odd endpoint. All
the other splits keep both endpoints. Restore the transmitted scalar sequence in
reverse order, using the incoming evaluation of the position sumcheck at the end.
-/

@[expose] public section

namespace LeanVM.Privacy.Coordinates

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr

noncomputable section

/-- Retain both endpoints at each old coordinate, including the segment. -/
def packPackets (κ : E) (w : Array E) : PackState → List E → List Packet
  | _, [] => []
  | st, x :: xs => endpoints (st.rest.headD 0) x (packRound κ w st) ::
      packPackets κ w (packFold st x) xs

/-- Retain only the even endpoint at the first split, using the product evaluation `v`. -/
def withProduct (κ : E) (w : Array E) (st : PackState) (v : E) : List E → List Packet
  | [] => []
  | x :: xs => start (st.rest.headD 0) x v (polyEval (packRound κ w st) 0) ::
      packPackets κ w (packFold st x) xs

/-- The scalars sent before each pack or segment challenge by the prover. -/
def packWires (κ : E) (w : Array E) : PackState → List E → List E
  | _, [] => []
  | st, x :: xs => wire (some (st.rest.headD 0)) (packRound κ w st) ++
      packWires κ w (packFold st x) xs

variable {T : States} {P : ℕ} {s : E} {r acc : List E} {st : PackState}

/-- The old coordinate in the honest state is exactly the next equality weight. -/
theorem pack_claim (w : List E) (hr : r.length = P + 1)
    (h : Prover.KeccakGkr.PackInv T P s r acc st) (hl : acc.length < P + 1) :
    let p := packRound (kappaAt s) w.toArray st
    weighted (st.rest.headD 0) (polyEval p 0) (polyEval p 1) = FP T P s w r acc := by
  have ha : acc.length < r.length := by omega
  have split := (FP_eqFamily P s w (fun _ : Unit ↦ T) r hr () acc ha).2
  dsimp only
  rw [weighted, packRound_eval hr h hl, packRound_eval hr h hl, h.2.1,
    List.drop_eq_getElem_cons ha, List.headD_cons]
  exact split.symm

/-- Given the product evaluation, omitting the first odd endpoint loses nothing. -/
theorem withProduct_eq (w : List E) (hr : r.length = P + 1)
    (h : Prover.KeccakGkr.PackInv T P s r acc st) (hl : acc.length < P + 1)
    (hn : st.rest.headD 0 ≠ 0) (xs : List E) :
    withProduct (kappaAt s) w.toArray st (FP T P s w r acc) xs =
      packPackets (kappaAt s) w.toArray st xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [withProduct, ← pack_claim w hr h hl, start_eq hn, packPackets]

/-- Reconstruct the scalar sequence and the incoming claim for a run of equality rounds. -/
theorem recover_pack (w xs : List E) (hr : r.length = P + 1)
    (h : Prover.KeccakGkr.PackInv T P s r acc st) (hlen : acc.length + xs.length ≤ P + 1)
    (hx : ∀ x ∈ xs, x * (1 + x) ≠ 0) :
    recover (packPackets (kappaAt s) w.toArray st xs) (FP T P s w r (acc ++ xs)) =
      (FP T P s w r acc, packWires (kappaAt s) w.toArray st xs) := by
  induction xs generalizing acc st with
  | nil => simp [packPackets, packWires, recover]
  | cons x xs ih =>
    rw [List.length_cons] at hlen
    have hl : acc.length < P + 1 := by omega
    have tail := ih (packInv_fold hr h hl x) (by simp; omega)
      (fun y hy ↦ hx y (List.mem_cons_of_mem _ hy))
    have head := restore_endpoints (st.rest.headD 0) x _
      (length_packRound (kappaAt s) w.toArray st) (hx x List.mem_cons_self)
    rw [packRound_eval hr h hl x, pack_claim w hr h hl] at head
    rw [List.append_assoc, List.singleton_append] at tail
    simp only [packPackets, recover, tail, head, packWires]

/-- The honest pack invariant holds after any initial segment of the tape. -/
theorem pack_fold_all (xs : List E) (hr : r.length = P + 1)
    (h : Prover.KeccakGkr.PackInv T P s r acc st)
    (hlen : acc.length + xs.length ≤ P + 1) :
    Prover.KeccakGkr.PackInv T P s r (acc ++ xs) (xs.foldl packFold st) := by
  induction xs generalizing acc st with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.length_cons] at hlen
    simpa using ih (packInv_fold hr h (by omega) x) (by simp; omega)

end

end LeanVM.Privacy.Coordinates
