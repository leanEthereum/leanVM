module

public import LeanVM.Privacy.PackTrace

/-!
# From the product coefficients to a cut in the position table

Use the actual coefficient list of a layer and its honest start state. The last claim
of the pack and segment sumcheck is precisely the first claim of the position
sumcheck. No hidden equality weight or extra scalar is needed at that boundary.
-/

@[expose] public section

namespace LeanVM.Privacy.Coordinates

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr

noncomputable section

/-- The folded position table at the boundary of the two sumchecks. -/
def boundary (w : List E) (st : PackState) (xs : List E) : PosState :=
  posStart ((xs.foldl packFold st).get 0) w.toArray

/-- The full packet sequence from a product evaluation to a position cut. -/
def packets (κ : E) (w : List E) (st : PackState) (v : E)
    (xs : List E) (ds : List (E × Option E)) : List Packet :=
  withProduct κ w.toArray st v xs ++ posPackets κ (boundary w st xs) ds

/-- All the ordinary scalars up to the same cut, in order. -/
def scalars (κ : E) (w : List E) (st : PackState) (xs ys : List E) : List E :=
  packWires κ w.toArray st xs ++ posWires κ (boundary w st xs) ys

/-- Completing the pack challenges starts an honest position sumcheck. -/
theorem boundary_inv {T : States} {P : ℕ} {s : E} {r : List E} {st : PackState}
    (w xs : List E) (hr : r.length = P + 1)
    (h : Prover.KeccakGkr.PackInv T P s r [] st) (hx : xs.length = P + 1) :
    PosInv T P s w xs [] (boundary w st xs) := by
  have hp := pack_fold_all xs hr h (by simp [hx])
  rw [List.nil_append] at hp
  exact posInv_start hp hx

/-- The two sumchecks need only the initial product evaluation, the retained
coordinates and the evaluation at the cut. The recovered claim is the same
product evaluation. -/
theorem recover_both {T : States} {P : ℕ} {s : E} {r : List E} {st : PackState}
    (w xs : List E) (ds : List (E × Option E)) (hr : r.length = P + 1)
    (h : Prover.KeccakGkr.PackInv T P s r [] st) (hn : r.headD 0 ≠ 0)
    (hx : xs.length = P + 1) (hi : ∀ x ∈ xs, x * (1 + x) ≠ 0)
    (hlen : ds.length ≤ 11) (hz : Roots (kappaAt s) (boundary w st xs) ds) :
    let v := FP T P s w r []
    let κ := kappaAt s
    recover (packets κ w st v xs ds) (FX T P s w xs (ds.map Prod.fst)) =
      (v, scalars κ w st xs (ds.map Prod.fst)) := by
  have he := recover_pack w xs hr h (by simp [hx]) hi
  have hf := recover_pos ds (boundary_inv w xs hr h hx) (by simpa) hz
  rw [List.nil_append, FP_full _ _ _ _ _ _ hr hx, ← FX_nil] at he
  rw [List.nil_append] at hf
  have h0 : st.rest.headD 0 ≠ 0 := by simpa [h.2.1] using hn
  dsimp only [packets, scalars]
  rw [withProduct_eq w hr h (by simp) h0]
  exact recover_append he hf

/-- The layer's executable initial table for the public packing point `s`. -/
def initial (col : ℕ → K) (P d : ℕ) (s : E) (r : List E) : PackState :=
  packStart (layerMasks col P (11 - d)) (keccakInstanceWeights s) r

/-- The product evaluation fed to the verifier, from its 47 ordinary scalars. -/
def productValue (col : ℕ → K) (P d : ℕ) (s : E) (r w : List E) : E :=
  polyEval (gCoeffs P (layerMasks col P (11 - d)) r w) s

/-- Reconstruction on any column at any of the twelve layers. Use the actual
47 coefficients for the one saved endpoint. No property of the column or
probability law of the hashes is required. -/
theorem recover_layer (col : ℕ → K) {P d : ℕ} (hd : d < 12) (s : E)
    (r w xs : List E) (ds : List (E × Option E)) (hr : r.length = P + 1)
    (hn : r.headD 0 ≠ 0) (hx : xs.length = P + 1) (hi : ∀ x ∈ xs, x * (1 + x) ≠ 0)
    (hlen : ds.length ≤ 11)
    (hz : Roots (kappaAt s) (boundary w (initial col P d s r) xs) ds) :
    let v := productValue col P d s r w
    let st := initial col P d s r
    let κ := kappaAt s
    let T := statesAt (P + 4) col (d + 1)
    recover (packets κ w st v xs ds) (FX T P s w xs (ds.map Prod.fst)) =
      (v, scalars κ w st xs (ds.map Prod.fst)) := by
  have hc : ColAgree P col col := fun _ _ ↦ rfl
  have he := recover_both w xs ds hr (packInv_start hc hd s r) hn hx hi hlen hz
  dsimp only [productValue]
  rw [gCoeffs_eq hc hd hr, polyEval_gList (natDegree_Gpoly _ _ _ _), ← FP_nil]
  exact he

end

end LeanVM.Privacy.Coordinates
