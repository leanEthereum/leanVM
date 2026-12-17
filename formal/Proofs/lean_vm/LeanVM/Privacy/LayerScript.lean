module

public import LeanVM.Privacy.Emits
public import LeanVM.Privacy.PositionCut

/-!
# All the messages of a layer

On one fixed tape the prover sends 47 coefficients, the two sumchecks and a triple.
The comparison stores the 200 live entries at the cut, the retained coordinates
and the product polynomial. These suffice to read back every scalar and the next
claim. This is a reconstruction theorem for the ordinary `layerProve` script.
-/

@[expose] public section

namespace LeanVM.Privacy.Coordinates

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr

noncomputable section

/-- The final three prover scalars. -/
def triple (st : PosState) : List E := [st.t0.getD 0 0, st.t1.getD 0 0, st.t2.getD 0 0]

/-- The result of the layer after sampling `b`. -/
def nextClaim (s b : E) (xs ys : List E) (st : PosState) : KeccakClaim :=
  ⟨st.t0.getD 0 0 + b * (st.t1.getD 0 0 + b * st.t2.getD 0 0), keccakInstanceWeights s,
    xs, keccakLinearTranspose (batchWeights ys b)⟩

/-- The actual product polynomial sent by the prover. -/
def product (col : ℕ → K) (P d : ℕ) (r w : List E) : List E :=
  gCoeffs P (layerMasks col P (11 - d)) r w

/-- The honest layer's scalar sequence and new claim, following the script. -/
theorem emits_layer (col : ℕ → K) (P d : ℕ) (c : KeccakClaim)
    (t b : E) (xs ys : List E) (hx : c.point.length = xs.length) (hy : ys.length = 11) :
    let s := keccakLayerPoint t
    let st := initial col P d s c.point
    let κ := kappaAt s
    let fin := ys.foldl posFold (boundary c.weights st xs)
    Emits (layerProve col P d c) (t :: (xs ++ (ys ++ [b])))
      (product col P d c.point c.weights ++
        (scalars κ c.weights st xs ys ++ triple fin)) (nextClaim s b xs ys fin) := by
  dsimp only [product, scalars, initial, boundary, layerProve]
  rw [List.append_assoc]
  refine (emits_sendList _).bind (emits_sample _ t ?_)
  rw [kappa_eq]
  refine (emits_packs _ _ _ _ _ hx).bind ?_
  have pos := emits_positions (kappaAt (keccakLayerPoint t))
    (boundary c.weights (initial col P d (keccakLayerPoint t) c.point) xs) ys
  rw [hy] at pos
  refine pos.bind ?_
  rw [← List.append_nil (triple _)]
  exact (emits_sendList _).bind (emits_sample _ b (.done _))

/-- Split the position scalars at the cut, preserving their chronological order. -/
theorem posWires_append (κ : E) (st : PosState) (ys zs : List E) :
    posWires κ st (ys ++ zs) =
      posWires κ st ys ++ posWires κ (ys.foldl posFold st) zs := by
  induction ys generalizing st with
  | nil => rfl
  | cons y ys ih => rw [List.cons_append, posWires, posWires, List.foldl_cons, ih,
      List.append_assoc]

/-- Read back all the scalars and the next claim, using only the public tape, the
product coefficients, the retained packets and the 200 live entries. -/
def readLayer (s b : E) (w xs ys zs g : List E) (data : List Packet) (y : Live) :
    List E × KeccakClaim :=
  let κ := kappaAt s
  let cut := rebuild w.toArray ys y
  let left := recover data (evaluation κ cut)
  let last := zs.foldl posFold cut
  (g ++ (left.2 ++ (posWires κ cut zs ++ triple last)), nextClaim s b xs (ys ++ zs) last)

/-- When supplied with honest data, `readLayer` recovers the whole executable
script at this tape. The equality rounds include the last segment split. -/
theorem readLayer_emits (col : ℕ → K) {P d : ℕ} (hd : d < 12) (c : KeccakClaim)
    (t b : E) (xs : List E) (ds : List (E × Option E)) (zs : List E)
    (hr : c.point.length = P + 1) (hn : c.point.headD 0 ≠ 0)
    (hx : xs.length = P + 1) (hi : ∀ x ∈ xs, x * (1 + x) ≠ 0)
    (hlen : ds.length = 3) (hzs : zs.length = 8)
    (hz : Roots (kappaAt (keccakLayerPoint t))
      (boundary c.weights (initial col P d (keccakLayerPoint t) c.point) xs) ds) :
    let s := keccakLayerPoint t
    let ys := ds.map Prod.fst
    let st := initial col P d s c.point
    let v := productValue col P d s c.point c.weights
    let data := packets (kappaAt s) c.weights st v xs ds
    let y := retained c.weights st xs ys
    let out := readLayer s b c.weights xs ys zs (product col P d c.point c.weights) data y
    Emits (layerProve col P d c) (t :: (xs ++ ((ys ++ zs) ++ [b]))) out.1 out.2 := by
  have hc := recover_cut col hd (keccakLayerPoint t) c.point c.weights xs ds hr hn hx hi hlen hz
  have hy : (ds.map Prod.fst).length = 3 := by simp [hlen]
  have he := emits_layer col P d c t b xs (ds.map Prod.fst ++ zs) (hr.trans hx.symm)
    (by rw [List.length_append, hy, hzs])
  dsimp only [readLayer]
  rw [hc, rebuild_retained _ _ _ _ hy]
  dsimp only [scalars] at he ⊢
  rw [posWires_append, List.foldl_append] at he
  simpa only [List.append_assoc] using he

end

end LeanVM.Privacy.Coordinates
