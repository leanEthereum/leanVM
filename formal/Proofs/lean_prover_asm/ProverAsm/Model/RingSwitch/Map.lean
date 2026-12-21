module

public import ProverAsm.Model.RingSwitch.Bits
public import Spec.Prover.Whir

/-!
# The ring switch's map, as the Rust applies it

`crates/prover/pcs/src/ring_switch.rs`: the sixteen challenges `f_0..f_7, g_0..g_7` define
`Ψ(v) = Σ_b g_b v^(2^b)` and `Φ(v) = Σ_p f_p Ψ(v)^(2^(8p))`. `apply_map` (`applyMap`) evaluates
`Φ` stage by stage, `build_coordinate_weights` (`buildCoordinateWeights`) tabulates it on the 192
coordinate basis elements of `E` (`coordinateBasis`), and `RingWeight::apply`
(`RingWeight.apply`) evaluates an `F_2`-linear map from such a table by scanning the value's set
bits.

`applyMap_eq` proves `apply_map` the specification's `ringPhi`; `ringPhi` is additive
(`ringPhi_add`), so a scalar's image is the sum of its set bits' images (`ringPhi_eq_sum_bits`),
and `RingWeight.apply` of the table, scaled by `λ`, is `λ·Φ` (`RingWeight.apply_scaled`).
-/

@[expose] public section

namespace ProverAsm.Model.RingSwitch

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover Finset

/-- `MAP_CHALLENGES`: `f_0..f_7`, then `g_0..g_7`. -/
def mapChallenges : Nat := 16

/-- `apply_map(value, challenges)`: `Ψ` by `frobenius = frobenius.square()` after each `g_b`, then
`Φ` by eight squarings of `psi` after each `f_p`; the challenges split at `MAP_CHALLENGES / 2`. -/
def applyMap (value : E) (challenges : List E) : E :=
  let f := challenges.take (mapChallenges / 2)
  let g := challenges.drop (mapChallenges / 2)
  let psi := (g.foldl (fun (acc : E × E) gB ↦ (acc.1 + gB * acc.2, acc.2 * acc.2)) (0, value)).1
  (f.foldl (fun (acc : E × E) fP ↦
    (acc.1 + fP * acc.2, Nat.repeat (fun v ↦ v * v) 8 acc.2)) (0, psi)).1

/-- **`apply_map` is the specification's `Φ`**, with `f` the first eight challenges and `g` the
rest. -/
theorem applyMap_eq (value : E) (challenges : List E) :
    applyMap value challenges =
      ringPhi (challenges.take ringMapWidth) (challenges.drop ringMapWidth) value := rfl

/-- Bit `i` of limb `l` of a scalar: bit `64·l + i` of `to_limbs()`. -/
def bitE (v : E) (l : Fin 3) (i : Nat) : Bool := (v.limb l).toBitVec.getLsbD i

/-- `coordinate_basis(w)`: limb `w / 64` is `1 << (w % 64)`, the others `0`. -/
def coordinateBasis (w : Nat) : E :=
  let b := K.bit (w % 64)
  if w / 64 = 0 then ⟨b, 0, 0⟩ else if w / 64 = 1 then ⟨0, b, 0⟩ else ⟨0, 0, b⟩

/-- `build_coordinate_weights(challenges)`: `weights[w] = apply_map(coordinate_basis(w))`. -/
def buildCoordinateWeights (challenges : List E) : Array E :=
  Array.ofFn (n := 192) fun w ↦ applyMap (coordinateBasis w) challenges

theorem getD_buildCoordinateWeights (challenges : List E) {w : Nat} (hw : w < 192) :
    (buildCoordinateWeights challenges).getD w 0 = applyMap (coordinateBasis w) challenges := by
  simp [buildCoordinateWeights, Array.getD, hw]

theorem coordinateBasis_lt (l : Fin 3) (i : Fin 64) : (l : Nat) * 64 + i < 192 := by omega

/-- `RingWeight::apply(value)`: the weights of the value's set bits summed, limb by limb, each
limb's bits by the scan. -/
def RingWeight.apply (weights : Array E) (value : E) : E :=
  (List.finRange 3).foldl (fun acc l ↦
    (scanBits 64 (value.limb l).lane).foldl (fun acc i ↦ acc + weights.getD (l * 64 + i) 0) acc)
    0

/-! ## The map is additive -/

section CharTwo

theorem mul_self_add (x y : E) : (x + y) * (x + y) = x * x + y * y := by
  have h := CharTwo.add_sq x y
  simpa only [sq] using h

theorem repeat_mul_self_add (n : Nat) (x y : E) :
    Nat.repeat (fun v ↦ v * v) n (x + y) =
      Nat.repeat (fun v ↦ v * v) n x + Nat.repeat (fun v ↦ v * v) n y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat, ih, mul_self_add]

theorem repeat_mul_self_zero (n : Nat) : Nat.repeat (fun v : E ↦ v * v) n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat, ih, mul_zero]

/-- A fold whose step is additive in the state is additive in its start. -/
theorem foldl_add {α : Type} (t : E × E → α → E × E)
    (ht : ∀ x y c, t (x + y) c = t x c + t y c) :
    ∀ (l : List α) (x y : E × E), l.foldl t (x + y) = l.foldl t x + l.foldl t y
  | [], _, _ => rfl
  | c :: l, x, y => by rw [List.foldl_cons, ht, foldl_add t ht l]; rfl

/-- A fold whose step fixes `0` fixes `0`. -/
theorem foldl_zero {α : Type} (t : E × E → α → E × E) (ht : ∀ c, t 0 c = 0) :
    ∀ l : List α, l.foldl t 0 = 0
  | [] => rfl
  | c :: l => by rw [List.foldl_cons, ht, foldl_zero t ht l]

theorem ringPsi_add (g : List E) (x y : E) : ringPsi (x + y) g = ringPsi x g + ringPsi y g := by
  have h := foldl_add (fun (acc : E × E) gB ↦ (acc.1 + gB * acc.2, acc.2 * acc.2))
    (fun x y c ↦ by
      refine Prod.ext ?_ ?_
      · show x.1 + y.1 + c * (x.2 + y.2) = x.1 + c * x.2 + (y.1 + c * y.2)
        ring
      · exact mul_self_add x.2 y.2) g (0, x) (0, y)
  rw [Prod.mk_add_mk, add_zero] at h
  exact congrArg Prod.fst h

theorem ringPsi_zero (g : List E) : ringPsi 0 g = 0 := by
  have h := foldl_zero (fun (acc : E × E) gB ↦ (acc.1 + gB * acc.2, acc.2 * acc.2))
    (fun c ↦ Prod.ext (by show (0 : E) + c * 0 = 0; ring) (mul_zero (0 : E))) g
  exact congrArg Prod.fst h

/-- **`Φ` is additive.** -/
theorem ringPhi_add (f g : List E) (x y : E) :
    ringPhi f g (x + y) = ringPhi f g x + ringPhi f g y := by
  have h := foldl_add (fun (acc : E × E) fP ↦
      (acc.1 + fP * acc.2, Nat.repeat (fun v ↦ v * v) ringMapWidth acc.2))
    (fun x y c ↦ by
      refine Prod.ext ?_ ?_
      · show x.1 + y.1 + c * (x.2 + y.2) = x.1 + c * x.2 + (y.1 + c * y.2)
        ring
      · exact repeat_mul_self_add _ x.2 y.2) f (0, ringPsi x g) (0, ringPsi y g)
  rw [Prod.mk_add_mk, add_zero, ← ringPsi_add] at h
  exact congrArg Prod.fst h

theorem ringPhi_zero (f g : List E) : ringPhi f g 0 = 0 := by
  have h := foldl_zero (fun (acc : E × E) fP ↦
      (acc.1 + fP * acc.2, Nat.repeat (fun v ↦ v * v) ringMapWidth acc.2))
    (fun c ↦ Prod.ext (by show (0 : E) + c * 0 = 0; ring) (repeat_mul_self_zero _)) f
  unfold ringPhi
  rw [ringPsi_zero]
  exact congrArg Prod.fst h

/-- `Φ` as an additive map. -/
def ringPhiHom (f g : List E) : E →+ E where
  toFun := ringPhi f g
  map_zero' := ringPhi_zero f g
  map_add' := ringPhi_add f g

end CharTwo

/-! ## Scalars as sums of their bits -/

/-- Limb `l` of a scalar, as an additive map. -/
def limbHom (l : Fin 3) : E →+ K where
  toFun x := x.limb l
  map_zero' := by fin_cases l <;> rfl
  map_add' x y := by fin_cases l <;> rfl

theorem limb_coordinateBasis (l l' : Fin 3) (i : Fin 64) :
    (coordinateBasis (l * 64 + i)).limb l' = if l = l' then K.bit i else 0 := by
  have hdiv : ((l : Nat) * 64 + i) / 64 = l := by omega
  have hmod : ((l : Nat) * 64 + i) % 64 = i := by omega
  unfold coordinateBasis
  rw [hdiv, hmod]
  fin_cases l <;> fin_cases l' <;> rfl

/-- **A scalar is the sum of the coordinate basis elements at its set bits.** -/
theorem E.eq_sum_basis (v : E) :
    v = ∑ l : Fin 3, ∑ i : Fin 64, if bitE v l i then coordinateBasis (l * 64 + i) else 0 := by
  refine E.ext fun l' ↦ ?_
  change v.limb l' = limbHom l' _
  simp only [map_sum, apply_ite (limbHom l'), map_zero]
  change v.limb l' = ∑ l : Fin 3, ∑ i : Fin 64,
    if bitE v l i then (coordinateBasis (l * 64 + i)).limb l' else 0
  have hl : ∀ l : Fin 3, (∑ i : Fin 64,
      if bitE v l i then (if l = l' then K.bit i else 0) else 0) =
      if l = l' then ∑ i : Fin 64, if bitE v l i then K.bit i else 0 else 0 := fun l ↦ by
    split <;> simp [*]
  simp only [limb_coordinateBasis, hl, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact K.eq_sum_bit (v.limb l')

/-- **`Φ` of a scalar is the sum of `Φ` of its set bits.** -/
theorem ringPhi_eq_sum_bits (f g : List E) (v : E) :
    ringPhi f g v =
      ∑ l : Fin 3, ∑ i : Fin 64, if bitE v l i then ringPhi f g (coordinateBasis (l * 64 + i)) else 0 := by
  conv_lhs => rw [E.eq_sum_basis v]
  change ringPhiHom f g _ = _
  simp only [map_sum, apply_ite (ringPhiHom f g), map_zero]
  rfl

/-! ## `RingWeight::apply` -/

theorem foldl_add_eq_sum {α : Type} (F : α → E) :
    ∀ (l : List α) (a : E), l.foldl (fun acc i ↦ acc + F i) a = a + (l.map F).sum
  | [], a => by simp
  | c :: l, a => by rw [List.foldl_cons, foldl_add_eq_sum F l, List.map_cons, List.sum_cons, add_assoc]

/-- `RingWeight::apply` sums the table at the value's set bits. -/
theorem RingWeight.apply_eq_sum (weights : Array E) (v : E) :
    RingWeight.apply weights v =
      ∑ l : Fin 3, ∑ i : Fin 64, if bitE v l i then weights.getD (l * 64 + i) 0 else 0 := by
  unfold RingWeight.apply
  simp only [scanBits_64, foldl_add_eq_sum, sum_setBits]
  rw [zero_add, ← Fin.sum_univ_def]
  rfl

/-- **`RingWeight::apply` of the coordinate weights scaled by `λ`** is `λ·Φ`, `Φ` of the first eight
challenges and the rest (`prove_finish_deferred`'s `scaled_weights`). -/
theorem RingWeight.apply_scaled (lam : E) (challenges : List E) (v : E) :
    RingWeight.apply ((buildCoordinateWeights challenges).map (lam * ·)) v =
      lam * ringPhi (challenges.take ringMapWidth) (challenges.drop ringMapWidth) v := by
  rw [RingWeight.apply_eq_sum, ringPhi_eq_sum_bits, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split
  · simp [buildCoordinateWeights, Array.getD, coordinateBasis_lt l i, applyMap_eq]
  · rw [mul_zero]

/-- `RingWeight::apply` of the coordinate weights is `Φ`. -/
theorem RingWeight.apply_eq (challenges : List E) (v : E) :
    RingWeight.apply (buildCoordinateWeights challenges) v =
      ringPhi (challenges.take ringMapWidth) (challenges.drop ringMapWidth) v := by
  have h := RingWeight.apply_scaled 1 challenges v
  simp only [one_mul, Array.map_id'] at h
  exact h

end ProverAsm.Model.RingSwitch

end
