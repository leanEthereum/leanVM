module

public import ProverAsm.Model.Ntt.Drivers.View
public import Mathlib.Algebra.CharP.Two

/-!
# The scalar inverse transform

`AdditiveNttF64::inverse_transform` (`crates/prover/pcs/src/ntt/twiddles.rs`): the layers from the
last to the first, each block's pairs `(u, v)` becoming `v' = v + u`, `u' = u + v'·t`
(`invLayerPass`). `forward_transform` is the model's `forwardTransform` (`Layers.lean`).

`inverseTransform_forwardTransform` and `forwardTransform_inverseTransform`: each undoes the other.
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

/-- The inverse butterfly with the twiddle `t`: `v' = v + u`, `u' = u + v'·t`. -/
def ibfly (t u v : K) : K × K :=
  let v' := v + u
  (u + v' * t, v')

/-- Layer `layer` of the inverse transform on `2^logD` rows, block `b`'s twiddle `tw b`. -/
def invLayerPass (tw : Nat → K) (logD layer : Nat) (f : Buf) : Buf := fun p l ↦
  let h := 2 ^ (logD - layer - 1)
  let b := p / (2 * h)
  let r := p % (2 * h)
  let top := b * (2 * h) + r % h
  let o := ibfly (tw b) (f top l) (f (top + h) l)
  if r < h then o.1 else o.2

/-- The inverse layers `count - 1, …, 0`. -/
def invLayers (tw : Nat → Nat → K) (logD : Nat) : Nat → Buf → Buf
  | 0, f => f
  | count + 1, f => invLayers tw logD count (invLayerPass (tw count) logD count f)

/-- `inverse_transform`: every layer, from the last. -/
def inverseTransform (t : AdditiveNtt) (logD : Nat) (f : Buf) : Buf := invLayers t.twiddle logD logD f

theorem ibfly_bfly (t u v : K) : ibfly t (bfly t u v).1 (bfly t u v).2 = (u, v) := by
  rw [bfly_fst, bfly_snd]
  simp only [ibfly, Prod.mk.injEq]
  have h2 : ∀ x : K, x + x = 0 := CharTwo.add_self_eq_zero
  constructor
  · have : u + t * v + v + (u + t * v) = v := by
      rw [add_comm (u + t * v + v), ← add_assoc, h2, zero_add]
    rw [this, mul_comm v t, add_assoc, h2, add_zero]
  · rw [add_comm (u + t * v + v), ← add_assoc, h2, zero_add]

theorem bfly_ibfly (t u v : K) : bfly t (ibfly t u v).1 (ibfly t u v).2 = (u, v) := by
  have h2 : ∀ x : K, x + x = 0 := CharTwo.add_self_eq_zero
  have e1 := bfly_fst t (ibfly t u v).1 (ibfly t u v).2
  have e2 := bfly_snd t (ibfly t u v).1 (ibfly t u v).2
  simp only [ibfly] at e1 e2 ⊢
  refine Prod.ext ?_ ?_
  · rw [e1, mul_comm t, add_assoc, h2, add_zero]
  · rw [e2, mul_comm t, add_assoc u, h2, add_zero, add_comm v, ← add_assoc, h2, zero_add]

/-- The pair a row of a layer reads: its block's top half row and the one `h` below it. -/
theorem pair_rows (p h : Nat) (hh : 0 < h) :
    let b := p / (2 * h)
    let r := p % (2 * h)
    let top := b * (2 * h) + r % h
    top / (2 * h) = b ∧ top % (2 * h) % h = r % h ∧ top % (2 * h) < h ∧
      (top + h) / (2 * h) = b ∧ (top + h) % (2 * h) % h = r % h ∧ ¬ (top + h) % (2 * h) < h ∧
      (r < h → top = p) ∧ (¬ r < h → top + h = p) := by
  intro b r top
  have hr : r < 2 * h := Nat.mod_lt _ (by omega)
  have hm : r % h < h := Nat.mod_lt _ hh
  have d1 := div_mod_of_lt (a := b) (show r % h < 2 * h by omega)
  have d2 := div_mod_of_lt (a := b) (show r % h + h < 2 * h by omega)
  have hp : p = b * (2 * h) + r := (Nat.div_add_mod' p _).symm
  refine ⟨d1.1, by rw [d1.2, Nat.mod_mod], by rw [d1.2]; exact hm, ?_, ?_, ?_, fun h' ↦ ?_, fun h' ↦ ?_⟩
  · rw [Nat.add_assoc, d2.1]
  · rw [Nat.add_assoc, d2.2, Nat.add_mod_right, Nat.mod_mod]
  · rw [Nat.add_assoc, d2.2]; omega
  · show b * (2 * h) + r % h = p
    rw [Nat.mod_eq_of_lt h']; exact hp.symm
  · show b * (2 * h) + r % h + h = p
    have : r % h = r - h := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Two layers whose butterflies undo each other undo each other. -/
theorem pass_cancel (bf bg : K → K → K → K × K) (hc : ∀ t u v, bg t (bf t u v).1 (bf t u v).2 = (u, v))
    (h : Nat) (hh : 0 < h) (tw : Nat → K) (f : Buf) (p l : Nat) :
    let pass := fun (bf : K → K → K → K × K) (f : Buf) (p l : Nat) ↦
      let b := p / (2 * h)
      let r := p % (2 * h)
      let top := b * (2 * h) + r % h
      let o := bf (tw b) (f top l) (f (top + h) l)
      if r < h then o.1 else o.2
    pass bg (pass bf f) p l = f p l := by
  intro pass
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := pair_rows p h hh
  simp only [pass, t1, t2, t3, t4, t5, t6, ↓reduceIte]
  rw [hc]
  split
  · exact congrArg (f · l) (t7 ‹_›)
  · exact congrArg (f · l) (t8 ‹_›)

theorem invLayerPass_layerPass (tw : Nat → K) (logD layer : Nat) (f : Buf) :
    invLayerPass tw logD layer (layerPass tw logD layer f) = f := by
  funext p l
  exact pass_cancel bfly ibfly ibfly_bfly _ (pow_pos' _) tw f p l

theorem layerPass_invLayerPass (tw : Nat → K) (logD layer : Nat) (f : Buf) :
    layerPass tw logD layer (invLayerPass tw logD layer f) = f := by
  funext p l
  exact pass_cancel ibfly bfly bfly_ibfly _ (pow_pos' _) tw f p l

/-- **`inverse_transform` undoes `forward_transform`.** -/
theorem inverseTransform_forwardTransform (t : AdditiveNtt) (logD : Nat) (f : Buf) :
    inverseTransform t logD (forwardTransform t logD f) = f := by
  unfold inverseTransform forwardTransform
  suffices ∀ n g, invLayers t.twiddle logD n (layers t.twiddle logD 0 n g) = g from this logD f
  intro n
  induction n with
  | zero => intro g; rfl
  | succ n ih =>
    intro g
    rw [layers_add t.twiddle logD n 1 0 g, Nat.zero_add, invLayers, layers, layers,
      invLayerPass_layerPass, ih]

/-- **`forward_transform` undoes `inverse_transform`.** -/
theorem forwardTransform_inverseTransform (t : AdditiveNtt) (logD : Nat) (f : Buf) :
    forwardTransform t logD (inverseTransform t logD f) = f := by
  unfold inverseTransform forwardTransform
  suffices ∀ n g, layers t.twiddle logD 0 n (invLayers t.twiddle logD n g) = g from this logD f
  intro n
  induction n with
  | zero => intro g; rfl
  | succ n ih =>
    intro g
    rw [invLayers, layers_add t.twiddle logD n 1 0 _, Nat.zero_add, ih, layers, layers,
      layerPass_invLayerPass]

end ProverAsm.Model.Ntt

end
