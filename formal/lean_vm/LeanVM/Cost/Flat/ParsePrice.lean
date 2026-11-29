module

public import LeanVM.Cost.Flat.Compiled
public import LeanVM.Cost.Bounds.Basic
public meta import Lean.Elab.Tactic
import LeanVM.Facts.Encode

/-!
# The parsers' prices

The compiled readers (`Cost/Flat/Compiled.lean`) on honest inputs: an encoding `encode x` in
place in an array of fewer than `2^192` numbers (`At A i (encode x)`, `A.size < 2^192`), so that
every cursor, length and count has at most three limbs and every word one.

* each reader of a value `x` costs at most a constant times `(encode x).length`, a loop of reads
  (`loop_price`) a constant per number read;
* **`parseExtractorInputC_price`**, **`parseDecoderInputC_price`**: parsing a whole input costs
  at most `212` per number.
-/

namespace LeanVM.Cost.Flat

open LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Parse LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol LeanVM.Protocol.Compile Common

public section

/-! ## Limbs and cursors -/

/-- Below `2^192`: at most three limbs. -/
theorem limbs_le_three {n : ℕ} (h : n < 2 ^ 192) : limbCount n ≤ 3 :=
  (limbs_le_iff (by omega)).2 (by simpa using h)

/-- An encoding in place ends within the array. -/
theorem at_le_size {A : Array ℕ} {i : ℕ} {l : List ℕ} (h : At A i l) : i + l.length ≤ A.size := by
  obtain ⟨hi, t, ht⟩ := h
  have := congrArg List.length ht
  simp only [List.length_drop, Array.length_toList, List.length_append] at this
  omega

section Meta

open Lean Meta Elab Tactic

/-- The arguments `t` of the `limbCount t` in `e` (no loose bound variables). -/
meta partial def limbArgs (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc := if e.isAppOfArity ``limbCount 1 && !e.hasLooseBVars && !acc.contains e.appArg! then
    acc.push e.appArg! else acc
  match e with
  | .app f a => limbArgs a (limbArgs f acc)
  | .lam _ t b _ | .forallE _ t b _ => limbArgs b (limbArgs t acc)
  | .letE _ t v b _ => limbArgs b (limbArgs v (limbArgs t acc))
  | .mdata _ b | .proj _ _ b => limbArgs b acc
  | _ => acc

/-- A proof of `ty` by `omega`, if it finds one. -/
meta def omegaProof? (ty : Expr) : TacticM (Option Expr) := do
  let m ← mkFreshExprMVar ty
  try
    let gs ← Tactic.run m.mvarId! (evalTactic (← `(tactic| omega)))
    if gs.isEmpty then return some (← instantiateMVars m) else return none
  catch _ => return none

/-- `limbs3`: for every `limbCount t` of the goal, the hypothesis `limbCount t = 1` if `omega`
shows `t < 2^64`, else `limbCount t ≤ 3` if it shows `t < 2^192`. -/
elab "limbs3" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let mut g ← getMainGoal
  for t in limbArgs tgt do
    let ts ← Term.exprToSyntax t
    let ty64 ← elabTerm (← `($ts < 2 ^ 64)) (some (mkSort Level.zero))
    if let some pf ← omegaProof? ty64 then
      (_, g) ← g.note `hlimbs (← mkAppM ``limbs_of_lt #[pf])
    else
      let ty ← elabTerm (← `($ts < 2 ^ 192)) (some (mkSort Level.zero))
      if let some pf ← omegaProof? ty then
        (_, g) ← g.note `hlimbs (← mkAppM ``limbs_le_three #[pf])
  replaceMainGoal [g]

end Meta

variable (P : MachineProgram) {A : Array ℕ}

/-! ## Words -/

/-! `Nat.rec` at a literal, one step at a time (a tag's `match`, after the tag is read). -/

theorem rec_one (z : ℕ) (f : ℕ → ℕ → ℕ) :
    @Nat.rec (fun _ ↦ ℕ) z f 1 = f 0 (@Nat.rec (fun _ ↦ ℕ) z f 0) := rfl
theorem rec_two (z : ℕ) (f : ℕ → ℕ → ℕ) :
    @Nat.rec (fun _ ↦ ℕ) z f 2 = f 1 (@Nat.rec (fun _ ↦ ℕ) z f 1) := rfl
theorem rec_three (z : ℕ) (f : ℕ → ℕ → ℕ) :
    @Nat.rec (fun _ ↦ ℕ) z f 3 = f 2 (@Nat.rec (fun _ ↦ ℕ) z f 2) := rfl
theorem rec_four (z : ℕ) (f : ℕ → ℕ → ℕ) :
    @Nat.rec (fun _ ↦ ℕ) z f 4 = f 3 (@Nat.rec (fun _ ↦ ℕ) z f 3) := rfl
theorem rec_five (z : ℕ) (f : ℕ → ℕ → ℕ) :
    @Nat.rec (fun _ ↦ ℕ) z f 5 = f 4 (@Nat.rec (fun _ ↦ ℕ) z f 4) := rfl

/-- `tags`: reduce a price's `Nat.rec` on a literal tag up to `5`. -/
macro "tags" : tactic => `(tactic| simp (config := { failIfUnchanged := false }) only
  [Nat.rec_zero, rec_one, rec_two, rec_three, rec_four, rec_five])

theorem ite_of {p : Prop} [Decidable p] (h : p) (a b : ℕ) : (if p then a else b) = a := by
  simp [h]

theorem readU64_price (hP : Includes P readU64C.costDeps) {i : ℕ} {x : UInt64}
    (h : At A i (Machine.encode x)) (hA : A.size < 2 ^ 192) :
    machineCost P readU64C.costIdx [encodeValue A, encodeValue i] ≤ 28 := by
  have hs := at_le_size h
  have hx := x.toNat_lt
  change At A i [x.toNat] at h
  simp only [len_u64] at hs
  rw [readU64C.costEq P hP, get_at h, ite_of (by omega : i < A.size)]
  dsimp only
  limbs3
  omega

theorem readK_price (hP : Includes P readKC.costDeps) {i : ℕ} {x : K}
    (h : At A i (Machine.encode x)) (hA : A.size < 2 ^ 192) :
    machineCost P readKC.costIdx [encodeValue A, encodeValue i] ≤ 28 := by
  have hs := at_le_size h
  have hx := x.lane.toNat_lt
  change At A i [x.lane.toNat] at h
  simp only [len_k] at hs
  rw [readKC.costEq P hP, get_at h, ite_of (by omega : i < A.size)]
  dsimp only
  limbs3
  omega

theorem readBool_price (hP : Includes P readBoolC.costDeps) {i : ℕ} {x : Bool}
    (h : At A i (Machine.encode x)) (hA : A.size < 2 ^ 192) :
    machineCost P readBoolC.costIdx [encodeValue A, encodeValue i] ≤ 30 := by
  have hs := at_le_size h
  simp only [len_bool] at hs
  rw [readBoolC.costEq P hP, ite_of (by omega : i < A.size)]
  cases x
  · change At A i [0] at h
    rw [get_at h]
    dsimp only
    limbs3
    omega
  · change At A i [1] at h
    rw [get_at h]
    dsimp only
    limbs3
    omega

theorem readE_price (hP : Includes P readEC.costDeps) {i : ℕ} {x : E}
    (h : At A i (Machine.encode x)) (hA : A.size < 2 ^ 192) :
    machineCost P readEC.costIdx [encodeValue A, encodeValue i] ≤ 85 := by
  change At A i (Machine.encode (x.limb 0) ++ Machine.encode (x.limb 1)) at h
  rw [At.append, len_k] at h
  rw [readEC.costEq P hP, readK_at h.1, len_k]
  dsimp only
  rw [readK_at h.2]
  dsimp only
  have h1 := readK_price P (by includes) h.1 hA
  have h2 := readK_price P (by includes) h.2 hA
  omega

/-! ## Values in a row -/

/-- Each value's encoding has at least one number: as many values as numbers, at most. -/
theorem length_le_flatMap {α : Type} [Machine.Encode α]
    (hpos : ∀ x : α, 1 ≤ (Machine.encode x).length) :
    ∀ l : List α, l.length ≤ (l.flatMap Machine.encode).length
  | [] => le_rfl
  | x :: l => by
    have := hpos x
    have := length_le_flatMap hpos l
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    omega

/-- **A loop over values in a row** whose step costs at most `c` per number of the value it reads
(its own price included), and `z` at the end: `c` per number. -/
theorem loop_price {α : Type} [Machine.Encode α] (M : ℕ → ℕ → ℕ) (c z : ℕ)
    (h0 : ∀ i, M 0 i ≤ z)
    (h1 : ∀ (x : α) (xs : List α) i, At A i (Machine.encode x ++ xs.flatMap Machine.encode) →
      M (xs.length + 1) i ≤
        c * (Machine.encode x).length + M xs.length (i + (Machine.encode x).length)) :
    ∀ (l : List α) i, At A i (l.flatMap Machine.encode) →
      M l.length i ≤ c * (l.flatMap Machine.encode).length + z
  | [], i, _ => by simpa using h0 i
  | x :: xs, i, h => by
    rw [List.flatMap_cons] at h
    have h2 := h1 x xs i h
    rw [At.append] at h
    have ih := loop_price M c z h0 h1 xs _ h.2
    simp only [List.length_cons, List.flatMap_cons, List.length_append, Nat.mul_add]
    omega

theorem readKs_price (hP : Includes P readKsC.costDeps) (hA : A.size < 2 ^ 192) :
    ∀ (l : List K) i, At A i (l.flatMap Machine.encode) →
      machineCost P readKsC.costIdx [encodeValue A, encodeValue l.length, encodeValue i] ≤
        70 * (l.flatMap Machine.encode).length + 11 :=
  loop_price
    (fun n i ↦ machineCost P readKsC.costIdx [encodeValue A, encodeValue n, encodeValue i])
    70 11 (fun i ↦ by rw [readKsC.costEq_zero P hP]) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : K ↦ by simp) xs
      rw [At.append, len_k] at h
      simp only [List.length_append, len_k] at hs
      rw [readKsC.costEq_succ P hP, readK_at h.1, len_k]
      dsimp only
      rw [readKs_at h.2]
      dsimp only
      have := readK_price P (by includes) h.1 hA
      limbs3
      omega

theorem readU64s_price (hP : Includes P readU64sC.costDeps) (hA : A.size < 2 ^ 192) :
    ∀ (l : List UInt64) i, At A i (l.flatMap Machine.encode) →
      machineCost P readU64sC.costIdx [encodeValue A, encodeValue l.length, encodeValue i] ≤
        70 * (l.flatMap Machine.encode).length + 11 :=
  loop_price
    (fun n i ↦ machineCost P readU64sC.costIdx [encodeValue A, encodeValue n, encodeValue i])
    70 11 (fun i ↦ by rw [readU64sC.costEq_zero P hP]) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : UInt64 ↦ by simp) xs
      rw [At.append, len_u64] at h
      simp only [List.length_append, len_u64] at hs
      rw [readU64sC.costEq_succ P hP, readU64_at h.1, len_u64]
      dsimp only
      rw [readU64s_at h.2]
      dsimp only
      have := readU64_price P (by includes) h.1 hA
      limbs3
      omega

theorem readEs_price (hP : Includes P readEsC.costDeps) (hA : A.size < 2 ^ 192) :
    ∀ (l : List E) i, At A i (l.flatMap Machine.encode) →
      machineCost P readEsC.costIdx [encodeValue A, encodeValue l.length, encodeValue i] ≤
        64 * (l.flatMap Machine.encode).length + 11 :=
  loop_price
    (fun n i ↦ machineCost P readEsC.costIdx [encodeValue A, encodeValue n, encodeValue i])
    64 11 (fun i ↦ by rw [readEsC.costEq_zero P hP]) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : E ↦ by simp) xs
      rw [At.append, len_e] at h
      simp only [List.length_append, len_e] at hs
      rw [readEsC.costEq_succ P hP, readE_at h.1, len_e]
      dsimp only
      rw [readEs_at h.2]
      dsimp only
      have := readE_price P (by includes) h.1 hA
      limbs3
      omega

/-- Values of `k` numbers each: `k` numbers per value. -/
theorem length_flatMap_const {α : Type} [Machine.Encode α] {k : ℕ}
    (hk : ∀ x : α, (Machine.encode x).length = k) :
    ∀ l : List α, (l.flatMap Machine.encode).length = k * l.length
  | [] => by simp
  | x :: l => by
    simp only [List.flatMap_cons, List.length_append, hk, length_flatMap_const hk l,
      List.length_cons]
    ring

/-! ## Vectors and functions of `Fin n` -/

theorem readK4_price (hP : Includes P readK4C.costDeps) {i : ℕ} {f : Fin 4 → K}
    (h : At A i (Machine.encode f)) (hA : A.size < 2 ^ 192) :
    machineCost P readK4C.costIdx [encodeValue A, encodeValue i] ≤ 320 := by
  have hl : ((List.ofFn f).flatMap Machine.encode).length = 4 := len_k4 f
  change At A i ((List.ofFn f).flatMap Machine.encode) at h
  have hr := readKs_at h
  have hc := readKs_price P (by includes) hA _ _ h
  rw [List.length_ofFn] at hr hc
  rw [readK4C.costEq P hP, hr]
  dsimp only
  simp only [List.size_toArray, List.length_ofFn, ↓reduceDIte]
  limbs3
  omega

theorem readState_price (hP : Includes P readStateC.costDeps) {i : ℕ} {x : KeccakState}
    (h : At A i (Machine.encode x)) (hA : A.size < 2 ^ 192) :
    machineCost P readStateC.costIdx [encodeValue A, encodeValue i] ≤ 1811 := by
  have hl : (x.toList.flatMap Machine.encode).length = 25 := by
    rw [← Machine.encode_vector]; exact len_state x
  rw [Machine.encode_vector] at h
  have hr := readU64s_at h
  have hc := readU64s_price P (by includes) hA _ _ h
  rw [Vector.length_toList] at hr hc
  rw [readStateC.costEq P hP, hr]
  dsimp only
  simp only [List.size_toArray, Vector.length_toList, ↓reduceDIte]
  limbs3
  omega

theorem readDigest_price (hP : Includes P readDigestC.costDeps) {i : ℕ} {x : Digest256}
    (h : At A i (Machine.encode x)) (hA : A.size < 2 ^ 192) :
    machineCost P readDigestC.costIdx [encodeValue A, encodeValue i] ≤ 320 := by
  have hl : (x.toList.flatMap Machine.encode).length = 4 := by
    rw [← Machine.encode_vector]; exact len_digest x
  rw [Machine.encode_vector] at h
  have hr := readU64s_at h
  have hc := readU64s_price P (by includes) hA _ _ h
  rw [Vector.length_toList] at hr hc
  rw [readDigestC.costEq P hP, hr]
  dsimp only
  simp only [List.size_toArray, Vector.length_toList, ↓reduceDIte]
  limbs3
  omega

theorem readDigests_price (hP : Includes P readDigestsC.costDeps) (hA : A.size < 2 ^ 192) :
    ∀ (l : List Digest256) i, At A i (l.flatMap Machine.encode) →
      machineCost P readDigestsC.costIdx [encodeValue A, encodeValue l.length, encodeValue i] ≤
        91 * (l.flatMap Machine.encode).length + 11 :=
  loop_price
    (fun n i ↦ machineCost P readDigestsC.costIdx [encodeValue A, encodeValue n, encodeValue i])
    91 11 (fun i ↦ by rw [readDigestsC.costEq_zero P hP]) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : Digest256 ↦ by simp) xs
      rw [At.append, len_digest] at h
      simp only [List.length_append, len_digest] at hs
      rw [readDigestsC.costEq_succ P hP, readDigest_at h.1, len_digest]
      dsimp only
      rw [readDigests_at h.2]
      dsimp only
      have := readDigest_price P (by includes) h.1 hA
      limbs3
      omega

theorem readMemory_price (hP : Includes P readMemoryC.costDeps) {κ i : ℕ} {f : MemoryImage κ}
    (h : At A i (Machine.encode f)) (hA : A.size < 2 ^ 192) :
    machineCost P readMemoryC.costIdx [encodeValue κ, encodeValue A, encodeValue i] ≤
      65 * (Machine.encode f).length + 46 := by
  have hs := at_le_size h
  have hl : (Machine.encode f).length = 2 * 2 ^ κ := by
    change ((List.ofFn f).flatMap Machine.encode).length = _
    rw [length_flatMap_const len_e, List.length_ofFn]
  have hκ : κ < 2 ^ κ := Nat.lt_two_pow_self
  change At A i ((List.ofFn f).flatMap Machine.encode) at h
  have hr := readEs_at h
  have hc := readEs_price P (by includes) hA _ _ h
  rw [List.length_ofFn] at hr hc
  change machineCost _ _ _ ≤ 65 * ((List.ofFn f).flatMap Machine.encode).length + 46
  change ((List.ofFn f).flatMap Machine.encode).length = 2 * 2 ^ κ at hl
  change i + ((List.ofFn f).flatMap Machine.encode).length ≤ A.size at hs
  rw [readMemoryC.costEq P hP, hr]
  dsimp only
  simp only [List.size_toArray, List.length_ofFn, ↓reduceDIte, Nat.one_shiftLeft]
  rw [hl] at hs ⊢
  rw [hl] at hc
  limbs3
  omega

/-! ## The ISA -/

theorem readDeref_price (hP : Includes P readDerefC.costDeps) {i : ℕ} {x : DerefMode}
    (h : At A i (Machine.encode x)) (hA : A.size < 2 ^ 192) :
    machineCost P readDerefC.costIdx [encodeValue A, encodeValue i] ≤ 45 := by
  have hs := at_le_size h
  simp only [len_deref] at hs
  rw [readDerefC.costEq P hP, ite_of (by omega : i < A.size)]
  cases x
  · change At A i [0] at h
    rw [get_at h]
    tags
    limbs3
    omega
  · change At A i [1] at h
    rw [get_at h]
    tags
    limbs3
    omega
  · change At A i [2] at h
    rw [get_at h]
    tags
    limbs3
    omega

theorem readKOut_price (hP : Includes P readKOutC.costDeps) {i : ℕ} {x : KeccakOutputCells}
    (h : At A i (Machine.encode x)) (hA : A.size < 2 ^ 192) :
    machineCost P readKOutC.costIdx [encodeValue A, encodeValue i] ≤ 45 := by
  have hs := at_le_size h
  simp only [len_kout] at hs
  rw [readKOutC.costEq P hP, ite_of (by omega : i < A.size)]
  cases x
  · change At A i [0] at h
    rw [get_at h]
    tags
    limbs3
    omega
  · change At A i [1] at h
    rw [get_at h]
    tags
    limbs3
    omega
  · change At A i [2] at h
    rw [get_at h]
    tags
    limbs3
    omega

theorem readK3_price (hP : Includes P readK3C.costDeps) {i : ℕ} {x : (K × K) × K}
    (h : At A i (Machine.encode x)) (hA : A.size < 2 ^ 192) :
    machineCost P readK3C.costIdx [encodeValue A, encodeValue i] ≤ 126 := by
  obtain ⟨⟨x, y⟩, z⟩ := x
  change At A i ((Machine.encode x ++ Machine.encode y) ++ Machine.encode z) at h
  simp only [At.append, List.length_append, len_k, Nat.reduceAdd] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [readK3C.costEq P hP, readK_at h1, len_k]
  dsimp only
  rw [readK_at h2, len_k]
  dsimp only
  simp only [Nat.add_assoc, Nat.reduceAdd]
  rw [readK_at h3]
  dsimp only
  have := readK_price P (by includes) h1 hA
  have := readK_price P (by includes) h2 hA
  have := readK_price P (by includes) h3 hA
  omega

theorem readKeccak_price (hP : Includes P readKeccakC.costDeps) {i : ℕ} {om : Fin 4 → K}
    {t b c o : K} {ii jj : Bool} {n : KeccakOutputCells}
    (h : At A i (Machine.encode om ++ Machine.encode t ++ Machine.encode b ++ Machine.encode c ++
      Machine.encode o ++ Machine.encode ii ++ Machine.encode jj ++ Machine.encode n))
    (hA : A.size < 2 ^ 192) :
    machineCost P readKeccakC.costIdx [encodeValue A, encodeValue i] ≤ 700 := by
  simp only [List.append_assoc, At.append, len_k, len_k4, len_bool, Nat.add_assoc,
    Nat.reduceAdd] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have h234 : At A (i + 4) (Machine.encode (((t, b), c) : (K × K) × K)) := by
    change At _ _ ((Machine.encode t ++ Machine.encode b) ++ Machine.encode c)
    simp only [At.append, List.length_append, len_k, Nat.add_assoc, Nat.reduceAdd]
    exact ⟨⟨h2, h3⟩, h4⟩
  have c1 := readK4_price P (by includes) h1 hA
  have c2 := readK3_price P (by includes) h234 hA
  have c3 := readK_price P (by includes) h5 hA
  have c4 := readBool_price P (by includes) h6 hA
  have c5 := readBool_price P (by includes) h7 hA
  have c6 := readKOut_price P (by includes) h8 hA
  rw [readKeccakC.costEq P hP]
  simp only [readK4_at h1, readK3_at h234, readK_at h5, readBool_at h6, readBool_at h7,
    readKOut_at h8, len_k4, len_k3, len_k, len_bool, Nat.add_assoc, Nat.reduceAdd]
  omega

theorem len_instr_ge (x : LeanIsaInstruction) : 4 ≤ (Machine.encode x).length := by
  cases x <;> simp [Machine.encode]

theorem readInstr_price (hP : Includes P readInstrC.costDeps) {i : ℕ} {x : LeanIsaInstruction}
    (h : At A i (Machine.encode x)) (hA : A.size < 2 ^ 192) :
    machineCost P readInstrC.costIdx [encodeValue A, encodeValue i] ≤ 800 := by
  have hs := at_le_size h
  have h4 := len_instr_ge x
  rw [readInstrC.costEq P hP, ite_of (by omega : i < A.size)]
  cases x with
  | xor x y z =>
    change At A i (0 :: Machine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    have := readK3_price P (by includes) h.2 hA
    rw [h.1]
    dsimp only
    tags
    rw [readK3_at h.2]
    dsimp only
    limbs3
    omega
  | mulNative x y z =>
    change At A i (1 :: Machine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    have := readK3_price P (by includes) h.2 hA
    rw [h.1]
    dsimp only
    tags
    rw [readK3_at h.2]
    dsimp only
    limbs3
    omega
  | setConstant o c =>
    change At A i (2 :: (Machine.encode o ++ Machine.encode c)) at h
    rw [At.cons, At.append, len_k] at h
    have := readK_price P (by includes) h.2.1 hA
    have := readE_price P (by includes) h.2.2 hA
    rw [h.1]
    dsimp only
    tags
    rw [readK_at h.2.1, len_k]
    dsimp only
    rw [readE_at h.2.2]
    dsimp only
    limbs3
    omega
  | deref x y z m =>
    change At A i (3 :: (Machine.encode (((x, y), z) : (K × K) × K) ++ Machine.encode m)) at h
    rw [At.cons, At.append, len_k3] at h
    have := readK3_price P (by includes) h.2.1 hA
    have := readDeref_price P (by includes) h.2.2 hA
    rw [h.1]
    dsimp only
    tags
    rw [readK3_at h.2.1, len_k3]
    dsimp only
    rw [readDeref_at h.2.2]
    dsimp only
    limbs3
    omega
  | jump x y z =>
    change At A i (4 :: Machine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    have := readK3_price P (by includes) h.2 hA
    rw [h.1]
    dsimp only
    tags
    rw [readK3_at h.2]
    dsimp only
    limbs3
    omega
  | keccak om t b c o ii jj n =>
    change At A i (5 :: (Machine.encode om ++ Machine.encode t ++ Machine.encode b ++
      Machine.encode c ++ Machine.encode o ++ Machine.encode ii ++ Machine.encode jj ++
      Machine.encode n)) at h
    rw [At.cons] at h
    have := readKeccak_price P (by includes) h.2 hA
    rw [h.1]
    dsimp only
    tags
    limbs3
    omega

theorem readInstrs_price (hP : Includes P readInstrsC.costDeps) (hA : A.size < 2 ^ 192) :
    ∀ (l : List LeanIsaInstruction) i, At A i (l.flatMap Machine.encode) →
      machineCost P readInstrsC.costIdx [encodeValue A, encodeValue l.length, encodeValue i] ≤
        211 * (l.flatMap Machine.encode).length + 11 :=
  loop_price
    (fun n i ↦ machineCost P readInstrsC.costIdx [encodeValue A, encodeValue n, encodeValue i])
    211 11 (fun i ↦ by rw [readInstrsC.costEq_zero P hP]) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap
        (fun x : LeanIsaInstruction ↦ by have := len_instr_ge x; omega) xs
      have h4 := len_instr_ge x
      rw [At.append] at h
      simp only [List.length_append] at hs
      rw [readInstrsC.costEq_succ P hP, readInstr_at h.1]
      dsimp only
      rw [readInstrs_at h.2]
      dsimp only
      have := readInstr_price P (by includes) h.1 hA
      limbs3
      omega

theorem readProgram_price (hP : Includes P readProgramC.costDeps) {i : ℕ} {p : LeanIsaProgram}
    (h : At A i (Machine.encode p)) (hA : A.size < 2 ^ 192) :
    machineCost P readProgramC.costIdx [encodeValue A, encodeValue i] ≤
      212 * (Machine.encode p).length := by
  obtain ⟨n, hn, f⟩ := p
  have hs := at_le_size h
  change At A i (n :: (List.ofFn f).flatMap Machine.encode) at h
  change _ ≤ 212 * (n :: (List.ofFn f).flatMap Machine.encode).length
  change i + (n :: (List.ofFn f).flatMap Machine.encode).length ≤ A.size at hs
  rw [At.cons] at h
  have hl := length_le_flatMap (fun x : LeanIsaInstruction ↦ by have := len_instr_ge x; omega)
    (List.ofFn f)
  have hr := readInstrs_at h.2
  have hc := readInstrs_price P (by includes) hA _ _ h.2
  rw [List.length_ofFn] at hr hc hl
  have hn' : n < 2 ^ n := Nat.lt_two_pow_self
  rw [readProgramC.costEq P hP, ite_of (by simp at hs; omega : i < A.size), h.1]
  dsimp only
  simp only [hn, ↓reduceDIte, hr, List.size_toArray, List.length_ofFn, Nat.one_shiftLeft]
  simp only [List.length_cons] at hs ⊢
  limbs3
  have : limbCount maxLogBytecode = 1 := rfl
  omega

/-! ## The extractor's input -/

theorem len_query (q : PermutationQuery KeccakState × KeccakState) :
    (Machine.encode q).length = 51 := by
  obtain ⟨q, y⟩ := q
  cases q <;> simp [Machine.encode]

theorem readQuery_price (hP : Includes P readQueryC.costDeps) {i : ℕ}
    {q : PermutationQuery KeccakState × KeccakState}
    (h : At A i (Machine.encode q)) (hA : A.size < 2 ^ 192) :
    machineCost P readQueryC.costIdx [encodeValue A, encodeValue i] ≤ 3700 := by
  have hs := at_le_size h
  rw [len_query] at hs
  rw [readQueryC.costEq P hP, ite_of (by omega : i < A.size)]
  obtain ⟨q, y⟩ := q
  cases q with
  | forward x =>
    change At A i ((0 :: Machine.encode x) ++ Machine.encode y) at h
    simp only [At.append, At.cons, List.length_cons, len_state, Nat.reduceAdd] at h
    have := readState_price P (by includes) h.1.2 hA
    have := readState_price P (by includes) h.2 hA
    rw [h.1.1]
    dsimp only
    tags
    simp only [readState_at h.1.2, len_state, Nat.add_assoc, Nat.reduceAdd, readState_at h.2]
    limbs3
    omega
  | inverse x =>
    change At A i ((1 :: Machine.encode x) ++ Machine.encode y) at h
    simp only [At.append, At.cons, List.length_cons, len_state, Nat.reduceAdd] at h
    have := readState_price P (by includes) h.1.2 hA
    have := readState_price P (by includes) h.2 hA
    rw [h.1.1]
    dsimp only
    tags
    simp only [readState_at h.1.2, len_state, Nat.add_assoc, Nat.reduceAdd, readState_at h.2]
    limbs3
    omega

theorem readQueries_price (hP : Includes P readQueriesC.costDeps) (hA : A.size < 2 ^ 192) :
    ∀ (l : List (PermutationQuery KeccakState × KeccakState)) i, At A i (l.flatMap Machine.encode) →
      machineCost P readQueriesC.costIdx [encodeValue A, encodeValue l.length, encodeValue i] ≤
        74 * (l.flatMap Machine.encode).length + 11 :=
  loop_price
    (fun n i ↦ machineCost P readQueriesC.costIdx [encodeValue A, encodeValue n, encodeValue i])
    74 11 (fun i ↦ by rw [readQueriesC.costEq_zero P hP]) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : PermutationQuery KeccakState × KeccakState ↦ by
        rw [len_query]; omega) xs
      rw [At.append, len_query] at h
      simp only [List.length_append, len_query] at hs
      rw [readQueriesC.costEq_succ P hP, readQuery_at h.1, len_query]
      dsimp only
      rw [readQueries_at h.2]
      dsimp only
      have := readQuery_price P (by includes) h.1 hA
      limbs3
      omega

/-! ## Openings and proofs -/

theorem len_opening (o : Opening) : (Machine.encode o).length =
    3 + (o.leaf.flatMap Machine.encode).length + (o.path.flatMap Machine.encode).length := by
  change (o.leafIndex :: (o.leaf.length :: o.leaf.flatMap Machine.encode ++
    (o.path.length :: o.path.flatMap Machine.encode))).length = _
  simp only [List.length_cons, List.length_append]
  omega

theorem readOpening_price (hP : Includes P readOpeningC.costDeps) {i : ℕ} {o : Opening}
    (h : At A i (Machine.encode o)) (hA : A.size < 2 ^ 192) :
    machineCost P readOpeningC.costIdx [encodeValue A, encodeValue i] ≤
      91 * (Machine.encode o).length := by
  have hs := at_le_size h
  rw [len_opening] at hs ⊢
  obtain ⟨idx, leaf, path⟩ := o
  dsimp only at hs ⊢
  change At A i (idx :: (leaf.length :: leaf.flatMap Machine.encode ++
    (path.length :: path.flatMap Machine.encode))) at h
  rw [At.cons, At.append, At.cons, At.cons] at h
  obtain ⟨h0, ⟨h1, h2⟩, h3, h4⟩ := h
  simp only [List.length_cons] at h3 h4
  have hl := length_le_flatMap (fun x : K ↦ by simp) leaf
  have hp := length_le_flatMap (fun x : Digest256 ↦ by simp) path
  have h2' : At A (i + 2) (leaf.flatMap Machine.encode) := by simpa [Nat.add_assoc] using h2
  have h3' : A[i + 2 + (leaf.flatMap Machine.encode).length]? = some path.length := by
    rw [show i + 2 + (leaf.flatMap Machine.encode).length =
      i + 1 + ((leaf.flatMap Machine.encode).length + 1) by omega]
    exact h3
  have h4' : At A (i + 2 + (leaf.flatMap Machine.encode).length + 1)
      (path.flatMap Machine.encode) := by
    rw [show i + 2 + (leaf.flatMap Machine.encode).length + 1 =
      i + 1 + ((leaf.flatMap Machine.encode).length + 1) + 1 by omega]
    exact h4
  have c1 := readKs_price P (by includes) hA _ _ h2'
  have c2 := readDigests_price P (by includes) hA _ _ h4'
  rw [readOpeningC.costEq P hP, ite_of (by omega : i < A.size), h0]
  dsimp only
  rw [ite_of (by omega : i + 1 < A.size), h1]
  dsimp only
  rw [readKs_at h2']
  dsimp only
  rw [ite_of (by omega : i + 2 + (leaf.flatMap Machine.encode).length < A.size), h3']
  dsimp only
  rw [readDigests_at h4']
  dsimp only
  limbs3
  omega

theorem readOpenings_price (hP : Includes P readOpeningsC.costDeps) (hA : A.size < 2 ^ 192) :
    ∀ (l : List Opening) i, At A i (l.flatMap Machine.encode) →
      machineCost P readOpeningsC.costIdx [encodeValue A, encodeValue l.length, encodeValue i] ≤
        105 * (l.flatMap Machine.encode).length + 11 :=
  loop_price
    (fun n i ↦ machineCost P readOpeningsC.costIdx [encodeValue A, encodeValue n, encodeValue i])
    105 11 (fun i ↦ by rw [readOpeningsC.costEq_zero P hP]) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : Opening ↦ by rw [len_opening]; omega) xs
      have h3 : 3 ≤ (Machine.encode x).length := by rw [len_opening]; omega
      rw [At.append] at h
      simp only [List.length_append] at hs
      rw [readOpeningsC.costEq_succ P hP, readOpening_at h.1]
      dsimp only
      rw [readOpenings_at h.2]
      dsimp only
      have := readOpening_price P (by includes) h.1 hA
      limbs3
      omega

theorem readPhases_price (hP : Includes P readPhasesC.costDeps) (hA : A.size < 2 ^ 192) :
    ∀ (l : List (List Opening)) i, At A i (l.flatMap Machine.encode) →
      machineCost P readPhasesC.costIdx [encodeValue A, encodeValue l.length, encodeValue i] ≤
        105 * (l.flatMap Machine.encode).length + 11 :=
  loop_price
    (fun n i ↦ machineCost P readPhasesC.costIdx [encodeValue A, encodeValue n, encodeValue i])
    105 11 (fun i ↦ by rw [readPhasesC.costEq_zero P hP]) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : List Opening ↦ by
        change 1 ≤ (x.length :: x.flatMap Machine.encode).length; simp) xs
      rw [At.append] at h
      simp only [List.length_append] at hs
      obtain ⟨hx, hxs⟩ := h
      change At A i (x.length :: x.flatMap Machine.encode) at hx
      change i + ((x.length :: x.flatMap Machine.encode).length + _) ≤ A.size at hs
      change At A (i + (x.length :: x.flatMap Machine.encode).length) _ at hxs
      change _ ≤ 105 * (x.length :: x.flatMap Machine.encode).length +
        machineCost P readPhasesC.costIdx [encodeValue A, encodeValue xs.length,
          encodeValue (i + (x.length :: x.flatMap Machine.encode).length)]
      rw [At.cons] at hx
      simp only [List.length_cons] at hs hxs ⊢
      have c := readOpenings_price P (by includes) hA _ _ hx.2
      rw [readPhasesC.costEq_succ P hP, ite_of (by omega : i < A.size), hx.1]
      dsimp only
      rw [readOpenings_at hx.2]
      dsimp only
      rw [show i + 1 + (x.flatMap Machine.encode).length =
        i + ((x.flatMap Machine.encode).length + 1) by omega, readPhases_at hxs]
      dsimp only
      limbs3
      omega

theorem readProof_price (hP : Includes P readProofC.costDeps) {i : ℕ} {π : Proof}
    (h : At A i (Machine.encode π)) (hA : A.size < 2 ^ 192) :
    machineCost P readProofC.costIdx [encodeValue A, encodeValue i] ≤
      105 * (Machine.encode π).length := by
  have hs := at_le_size h
  obtain ⟨st, op⟩ := π
  change At A i ((st.length :: st.flatMap Machine.encode) ++
    (op.length :: op.flatMap Machine.encode)) at h
  change _ ≤ 105 * ((st.length :: st.flatMap Machine.encode) ++
    (op.length :: op.flatMap Machine.encode)).length
  change i + ((st.length :: st.flatMap Machine.encode) ++
    (op.length :: op.flatMap Machine.encode)).length ≤ A.size at hs
  simp only [List.length_append, List.length_cons] at hs ⊢
  rw [At.append, At.cons, At.cons] at h
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  simp only [List.length_cons] at h2 h3
  have hl := length_le_flatMap (fun x : E ↦ by simp) st
  have hp := length_le_flatMap (fun x : List Opening ↦ by
    change 1 ≤ (x.length :: x.flatMap Machine.encode).length; simp) op
  have h2' : A[i + 1 + (st.flatMap Machine.encode).length]? = some op.length := by
    rw [show i + 1 + (st.flatMap Machine.encode).length =
      i + ((st.flatMap Machine.encode).length + 1) by omega]
    exact h2
  have h3' : At A (i + 1 + (st.flatMap Machine.encode).length + 1)
      (op.flatMap Machine.encode) := by
    rw [show i + 1 + (st.flatMap Machine.encode).length + 1 =
      i + ((st.flatMap Machine.encode).length + 1) + 1 by omega]
    exact h3
  have c1 := readEs_price P (by includes) hA _ _ h1
  have c2 := readPhases_price P (by includes) hA _ _ h3'
  rw [readProofC.costEq P hP, ite_of (by omega : i < A.size), h0]
  dsimp only
  rw [readEs_at h1]
  dsimp only
  rw [ite_of (by omega : i + 1 + (st.flatMap Machine.encode).length < A.size), h2']
  dsimp only
  rw [readPhases_at h3']
  dsimp only
  limbs3
  omega

/-- **Parsing the extractor's input** costs at most `212` per number. -/
theorem parseExtractorInputC_price (hP : Includes P parseExtractorInputC.costDeps)
    (prog : LeanIsaProgram) (input : PublicInput) (T : OracleQueryLog) (π : Proof)
    (hA : (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).length < 2 ^ 192) :
    machineCost P parseExtractorInputC.costIdx
        [encodeValue (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray] ≤
      212 * (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).length := by
  have h := at_whole (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π)
  have hA' : (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray.size <
      2 ^ 192 := by simpa using hA
  have e : (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).length =
      (Machine.encode prog).length + 4 +
        ((permutationQueries T).flatMap Machine.encode).length + 1 +
        (Machine.encode π).length := by
    change (Machine.encode prog ++ Machine.encode input.lanes ++
      ((permutationQueries T).length :: (permutationQueries T).flatMap Machine.encode) ++
      Machine.encode π).length = _
    simp only [List.length_append, List.length_cons, len_k4]
    omega
  change At _ 0 (Machine.encode prog ++ Machine.encode input.lanes ++
    ((permutationQueries T).length :: (permutationQueries T).flatMap Machine.encode) ++
    Machine.encode π) at h
  simp only [At.append, At.cons, Nat.zero_add, List.length_append, List.length_cons,
    len_k4] at h
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, h4⟩ := h
  have h4' : At (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray
      ((Machine.encode prog).length + 4 + 1 +
      ((permutationQueries T).flatMap Machine.encode).length) (Machine.encode π) := by
    rw [show ∀ a b : ℕ, a + 4 + 1 + b = a + 4 + (b + 1) from fun _ _ ↦ by omega]
    exact h4
  have hs := at_le_size h4'
  have hq := length_le_flatMap (fun x : PermutationQuery KeccakState × KeccakState ↦ by
    rw [len_query]; omega) (permutationQueries T)
  have c1 := readProgram_price P (by includes) h0 hA'
  have c2 := readK4_price P (by includes) h1 hA'
  have c3 := readQueries_price P (by includes) hA' _ _ h3
  have c4 := readProof_price P (by includes) h4' hA'
  rw [parseExtractorInputC.costEq P hP, readProgram_at h0, Nat.zero_add]
  dsimp only
  rw [readK4_at h1, len_k4]
  dsimp only
  rw [ite_of (by omega), h2]
  dsimp only
  rw [readQueries_at h3]
  dsimp only
  rw [readProof_at h4']
  dsimp only
  rw [e]
  limbs3
  omega

/-! ## The decoder's input -/

theorem readExecution_price (hP : Includes P readExecutionC.costDeps) {prog : LeanIsaProgram}
    {i : ℕ} {t : Execution prog} (h : At A i (Machine.encode t)) (hA : A.size < 2 ^ 192) :
    machineCost P readExecutionC.costIdx [encodeValue prog, encodeValue A, encodeValue i] ≤
      65 * (Machine.encode t).length := by
  have hs := at_le_size h
  obtain ⟨κ, m, st⟩ := t
  change At A i ((κ :: Machine.encode m) ++ [st]) at h
  change _ ≤ 65 * ((κ :: Machine.encode m) ++ [st]).length
  change i + ((κ :: Machine.encode m) ++ [st]).length ≤ A.size at hs
  simp only [List.length_append, List.length_cons, List.length_nil] at hs ⊢
  rw [At.append, At.cons] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  simp only [List.length_cons] at h2
  have h2' : A[i + 1 + (Machine.encode m).length]? = some st := by
    rw [show i + 1 + (Machine.encode m).length = i + ((Machine.encode m).length + 1) by omega]
    exact get_at (l := []) h2
  have c := readMemory_price P (by includes) h1 hA
  rw [readExecutionC.costEq P hP, ite_of (by omega : i < A.size), h0]
  dsimp only
  rw [readMemory_at h1]
  dsimp only
  rw [ite_of (by omega : i + 1 + (Machine.encode m).length < A.size), h2']
  dsimp only
  limbs3
  omega

/-- **Parsing the decoder's input** costs at most `212` per number. -/
theorem parseDecoderInputC_price (hP : Includes P parseDecoderInputC.costDeps)
    (prog : LeanIsaProgram) (t : Execution prog)
    (hA : (Machine.encodeGuestWitnessDecoderInput prog t).length < 2 ^ 192) :
    machineCost P parseDecoderInputC.costIdx
        [encodeValue (Machine.encodeGuestWitnessDecoderInput prog t).toArray] ≤
      212 * (Machine.encodeGuestWitnessDecoderInput prog t).length := by
  have h := at_whole (Machine.encodeGuestWitnessDecoderInput prog t)
  have hA' : (Machine.encodeGuestWitnessDecoderInput prog t).toArray.size < 2 ^ 192 := by
    simpa using hA
  have e : (Machine.encodeGuestWitnessDecoderInput prog t).length =
      (Machine.encode prog).length + (Machine.encode t).length := by
    change (Machine.encode prog ++ Machine.encode t).length = _
    simp
  change At _ 0 (Machine.encode prog ++ Machine.encode t) at h
  rw [At.append, Nat.zero_add] at h
  have ht : 3 ≤ (Machine.encode t).length := by
    change 3 ≤ ((t.logMemorySize :: Machine.encode t.memory) ++ [t.stepCount]).length
    have : 1 ≤ (Machine.encode t.memory).length := by
      change 1 ≤ ((List.ofFn t.memory).flatMap Machine.encode).length
      rw [length_flatMap_const len_e, List.length_ofFn]
      have := Nat.one_le_two_pow (n := t.logMemorySize)
      omega
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have c1 := readProgram_price P (by includes) h.1 hA'
  have c2 := readExecution_price P (by includes) h.2 hA'
  rw [parseDecoderInputC.costEq P hP, readProgram_at h.1, Nat.zero_add]
  dsimp only
  rw [readExecution_at h.2]
  dsimp only
  rw [e]
  omega

end

end LeanVM.Cost.Flat
