module

import LeanVM.Ram.Price.Extractor.LinkKit
public import LeanVM.Ram.Extractor.CompiledEntry
public meta import Lean.Elab.Tactic
import LeanVM.Facts.Encode
public import LeanVM.Ram.Price.Extractor.AsmKit
public import LeanVM.Ram.Price.KeccakCount

/-!
# Compiled prices: the extractor's input read

The compiled readers (`Ram/Lang/Flat/Read.lean`, `ram_compile`d in `CompiledEntry.lean`) on honest
inputs: an encoding `encode x` in place in an array of fewer than `2^190` numbers
(`At A i (encode x)`, `A.size < 2^190`), so that every cursor, length and count has at most three
limbs and every primitive costs at most `num` (`op_le_three`).

* each reader of a value `x` costs at most a constant times `(encode x).length`, a loop of reads
  (`loop_price`) a constant per number read;
* a program's read (`readProgram_price`) costs a constant per number and one per `KECCAK`
  instruction (`keccakCount`), whose flag word it decodes;
* **`readExtractorInput_price_le`**: reading the extractor's whole input costs at most a constant per
  number.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto.LeanVM.Ram.Lang.Flat
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.Ram.Lang.Flat LeanVM.Ram.Lang.Parse LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol LeanVM.Protocol.Compile Common
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-! ## Primitives on three limbs -/

/-- Below `2^192`: at most three limbs. -/
theorem limbs_le_three {n : ℕ} (h : n < 2 ^ 192) : limbs n ≤ 3 :=
  (LeanVM.Ram.Lang.limbs_le_iff (L := 3) (by omega)).2 h

/-- A primitive but `·`, `/`, `%`, `|||`, `<<<` and the carry-less product, on numbers whose sum
is below `2^192`: at most `num`. -/
theorem op_le_three {o : PrimitiveOperation} {a b : ℕ} (hab : a + b < 2 ^ 192)
    (ho : o = .add ∨ o = .truncatedSubtract ∨ o = .bitwiseAnd ∨ o = .bitwiseXor ∨ o = .equal ∨
      o = .lessThan ∨ o = .shiftRight) : op o a b ≤ num := by
  have ha := limbs_le_three (n := a) (by omega)
  have hb := limbs_le_three (n := b) (by omega)
  have hs := limbs_le_three hab
  have hx := limbs_le_three (Nat.xor_lt_two_pow (n := 192) (by omega) (by omega) : a ^^^ b < _)
  have hn := limbs_le_three (lt_of_le_of_lt Nat.and_le_left (by omega) : a &&& b < 2 ^ 192)
  have hd := limbs_le_three (lt_of_le_of_lt (Nat.sub_le a b) (by omega) : a - b < 2 ^ 192)
  have hr := limbs_le_three (lt_of_le_of_lt (Nat.shiftRight_le a b) (by omega) : a >>> b < 2 ^ 192)
  unfold op num
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [opBody, Op.price, Op.eval] <;> omega

section Meta

open Lean Meta Elab Tactic

/-- The `op o a b` in `e` (no loose bound variables). -/
meta partial def opTerms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc := if e.isAppOfArity ``Price.op 3 && !e.hasLooseBVars && !acc.contains e then
    acc.push e else acc
  match e with
  | .app f a => opTerms a (opTerms f acc)
  | .lam _ t b _ | .forallE _ t b _ => opTerms b (opTerms t acc)
  | .letE _ t v b _ => opTerms b (opTerms v (opTerms t acc))
  | .mdata _ b | .proj _ _ b => opTerms b acc
  | _ => acc

/-- `ops3`: for every `op o a b` of the goal, the hypothesis `op o a b ≤ num` if `op_le_three`'s
side condition holds by `omega`. -/
elab "ops3" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let mut g ← getMainGoal
  for t in opTerms tgt do
    let ts ← Term.exprToSyntax t
    let st ← saveState
    try
      let pf ← Term.withoutErrToSorry <| Tactic.elabTerm (← `(show $ts ≤ num from
        op_le_three (by omega) (by simp only [true_or, or_true]))) none false
      let pf ← instantiateMVars pf
      if pf.hasExprMVar || pf.hasSyntheticSorry || (← MonadLog.hasErrors) then st.restore
      else (_, g) ← g.note `hop pf
    catch _ => st.restore
  replaceMainGoal [g]

end Meta

/-! ## Helpers -/

/-- The constants the readers read, beyond `kit_atoms`. -/
theorem read_atoms : arrSize = 15 ∧ arrGet = 41 ∧ num = 24 ∧ ctor 3 = 49 ∧ ctor 4 = 61 ∧
    ctor 8 = 109 ∧ arrOfList 4 = 134 ∧ arrOfList 25 = 659 ∧ call 0 = 21 := by
  and_intros <;> rfl

/-- An encoding in place ends within the array. -/
theorem at_le_size {A : Array ℕ} {i : ℕ} {l : List ℕ} (h : At A i l) : i + l.length ≤ A.size := by
  obtain ⟨hi, t, ht⟩ := h
  have := congrArg List.length ht
  simp only [List.length_drop, Array.length_toList, List.length_append] at this
  omega

variable {A : Array ℕ}

/-! `Nat.rec` at a literal tag, one step at a time. -/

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
theorem rec_six (z : ℕ) (f : ℕ → ℕ → ℕ) :
    @Nat.rec (fun _ ↦ ℕ) z f 6 = f 5 (@Nat.rec (fun _ ↦ ℕ) z f 5) := rfl

/-- `tags`: a price's `Nat.rec` on a literal tag up to `6`, reduced. -/
macro "tags" : tactic => `(tactic| simp (config := { failIfUnchanged := false }) only
  [Nat.rec_zero, rec_one, rec_two, rec_three, rec_four, rec_five, rec_six])

/-! ## Words -/

theorem readU64_price {i : ℕ} {x : UInt64} (h : At A i (CostMachine.encode x))
    (hA : A.size < 2 ^ 190) : readU64.c0.price A i ≤ 320 := by
  have hs := at_le_size h
  have hx := x.toNat_lt
  change At A i [x.toNat] at h
  simp only [len_u64] at hs
  rw [readU64.c0.price_eq, get_at h]
  simp only [show i < A.size by omega, ↓reduceIte]
  ops3
  kit_omega [read_atoms]

theorem readK_price {i : ℕ} {x : K} (h : At A i (CostMachine.encode x))
    (hA : A.size < 2 ^ 190) : readK.c0.price A i ≤ 320 := by
  have hs := at_le_size h
  have hx := x.lane.toNat_lt
  change At A i [x.lane.toNat] at h
  simp only [len_k] at hs
  rw [readK.c0.price_eq, get_at h]
  simp only [show i < A.size by omega, ↓reduceIte]
  ops3
  kit_omega [read_atoms]

theorem readE_price {i : ℕ} {x : E} (h : At A i (CostMachine.encode x))
    (hA : A.size < 2 ^ 190) : readE.c0.price A i ≤ 1100 := by
  change At A i (CostMachine.encode (x.limb 0) ++ CostMachine.encode (x.limb 1)) at h
  rw [At.append, len_k] at h
  rw [readE.c0.price_eq, readK_at h.1, len_k]
  dsimp only
  rw [readK_at h.2]
  dsimp only
  have h1 := readK_price h.1 hA
  have h2 := readK_price h.2 hA
  kit_omega [read_atoms]

/-! ## Values in a row -/

/-- Each value's encoding has at least one number: as many values as numbers, at most. -/
theorem length_le_flatMap {α : Type} [CostMachine.Encode α]
    (hpos : ∀ x : α, 1 ≤ (CostMachine.encode x).length) :
    ∀ l : List α, l.length ≤ (l.flatMap CostMachine.encode).length
  | [] => le_rfl
  | x :: l => by
    have := hpos x
    have := length_le_flatMap hpos l
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    omega

/-- **A loop over values in a row** whose step costs at most `c` per number of the value it reads
(its own price included), and `z` at the end: `c` per number. -/
theorem loop_price {α : Type} [CostMachine.Encode α] (M : ℕ → ℕ → ℕ) (c z : ℕ)
    (h0 : ∀ i, M 0 i ≤ z)
    (h1 : ∀ (x : α) (xs : List α) i, At A i (CostMachine.encode x ++ xs.flatMap CostMachine.encode) →
      M (xs.length + 1) i ≤
        c * (CostMachine.encode x).length + M xs.length (i + (CostMachine.encode x).length)) :
    ∀ (l : List α) i, At A i (l.flatMap CostMachine.encode) →
      M l.length i ≤ c * (l.flatMap CostMachine.encode).length + z
  | [], i, _ => by simpa using h0 i
  | x :: xs, i, h => by
    rw [List.flatMap_cons] at h
    have h2 := h1 x xs i h
    rw [At.append] at h
    have ih := loop_price M c z h0 h1 xs _ h.2
    simp only [List.length_cons, List.flatMap_cons, List.length_append, Nat.mul_add]
    omega

/-- A loop's last round: its count `0`. -/
macro "loop_zero" : tactic => `(tactic| (simp only [Nat.rec_zero]; ops3; kit_omega [read_atoms]))

theorem readKs_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List K) i, At A i (l.flatMap CostMachine.encode) →
      readKs.c0.price A l.length i ≤ 900 * (l.flatMap CostMachine.encode).length + 200 :=
  loop_price (fun n i ↦ readKs.c0.price A n i) 900 200
    (fun i ↦ by rw [readKs.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : K ↦ by simp) xs
      rw [At.append, len_k] at h
      simp only [List.length_append, len_k] at hs
      rw [readKs.c0.price_eq]
      simp only [Nat.lt_add_one, ↓reduceIte, readK_at h.1, len_k, readKs_at h.2]
      have := readK_price h.1 hA
      ops3
      kit_omega [read_atoms]

theorem readU64s_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List UInt64) i, At A i (l.flatMap CostMachine.encode) →
      readU64s.c0.price A l.length i ≤ 900 * (l.flatMap CostMachine.encode).length + 200 :=
  loop_price (fun n i ↦ readU64s.c0.price A n i) 900 200
    (fun i ↦ by rw [readU64s.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : UInt64 ↦ by simp) xs
      rw [At.append, len_u64] at h
      simp only [List.length_append, len_u64] at hs
      rw [readU64s.c0.price_eq]
      simp only [Nat.lt_add_one, ↓reduceIte, readU64_at h.1, len_u64, readU64s_at h.2]
      have := readU64_price h.1 hA
      ops3
      kit_omega [read_atoms]

/-! ## Vectors -/

theorem readK4_price {i : ℕ} {f : Fin 4 → K} (h : At A i (CostMachine.encode f))
    (hA : A.size < 2 ^ 190) : readK4.c0.price A i ≤ 4300 := by
  have hs := at_le_size h
  have hl : ((List.ofFn f).flatMap CostMachine.encode).length = 4 := len_k4 f
  change At A i ((List.ofFn f).flatMap CostMachine.encode) at h
  have hr := readKs_at h
  have hc := readKs_price hA _ _ h
  rw [List.length_ofFn] at hr hc
  rw [readK4.c0.price_eq, hr]
  simp only [List.size_toArray, List.length_ofFn, ↓reduceDIte]
  ops3
  kit_omega [read_atoms]

theorem readKVec_price {n i : ℕ} {v : Vector K n} (h : At A i (CostMachine.encode v))
    (hA : A.size < 2 ^ 190) (hn : n ≤ 6) : readKVec.c0.price n A i ≤ 925 * n + 600 := by
  have hs := at_le_size h
  rw [CostMachine.encode_vector] at h hs
  have hl : (v.toList.flatMap CostMachine.encode).length = n := by
    simp [List.length_flatMap]
  have hr := readKs_at h
  have hc := readKs_price hA _ _ h
  rw [Vector.length_toList] at hr hc
  have : arrOfList n = 25 * n + 34 := by simp only [arrOfList, LeanVM.Ram.A]
  rw [readKVec.c0.price_eq, hr]
  simp only [List.size_toArray, Vector.length_toList, ↓reduceDIte]
  ops3
  kit_omega [read_atoms]

theorem readState_price {i : ℕ} {x : KeccakState} (h : At A i (CostMachine.encode x))
    (hA : A.size < 2 ^ 190) : readState.c0.price A i ≤ 23800 := by
  have hl : (x.toList.flatMap CostMachine.encode).length = 25 := by
    rw [← CostMachine.encode_vector]; exact len_state x
  rw [CostMachine.encode_vector] at h
  have hs := at_le_size h
  have hr := readU64s_at h
  have hc := readU64s_price hA _ _ h
  rw [Vector.length_toList] at hr hc
  rw [readState.c0.price_eq, hr]
  simp only [List.size_toArray, Vector.length_toList, ↓reduceDIte]
  ops3
  kit_omega [read_atoms]

/-! ## Instructions -/

theorem readDeref_price {i : ℕ} {x : DerefMode} (h : At A i (CostMachine.encode x))
    (hA : A.size < 2 ^ 190) : readDeref.c0.price A i ≤ 600 := by
  have hs := at_le_size h
  simp only [len_deref] at hs
  rw [readDeref.c0.price_eq]
  simp only [show i < A.size by omega, ↓reduceIte]
  cases x
  · change At A i [0] at h
    rw [get_at h]; dsimp only; tags; ops3; kit_omega [read_atoms]
  · change At A i [1] at h
    rw [get_at h]; dsimp only; tags; ops3; kit_omega [read_atoms]
  · change At A i [2] at h
    rw [get_at h]; dsimp only; tags; ops3; kit_omega [read_atoms]

/-! ### A `KECCAK` flag word read back (`keccakFlagsC`, `Ram/Extractor/Rewrites.lean`) -/

section Flags

open LeanVM.Ram.Auto LeanVM.Ram.Extractor

/-- The constants the flag word's decoding reads, beyond `kit_atoms`. -/
theorem flag_atoms : call 4 = 69 ∧ call 5 = 81 ∧ call 6 = 93 ∧ call 7 = 105 ∧ call 9 = 129 ∧
    call 0 = 21 ∧ closure 0 = 20 ∧ closure 1 = 32 ∧ closure 2 = 44 ∧ closure 3 = 56 ∧
    closure 4 = 68 ∧ closure 5 = 80 ∧ ctor 3 = 49 ∧ ctor 4 = 61 ∧ ctor 15 = 193 ∧ field = 18 ∧
    arrGet = 41 ∧ kMul = 144 ∧ fields 3 = 36 ∧ fields 4 = 48 ∧ fields 8 = 96 ∧ capture 1 = 17 ∧
    capture 2 = 34 ∧ capture 3 = 51 ∧ capture 4 = 68 ∧ capture 5 = 85 ∧ capture 0 = 0 ∧
    num = 24 := by
  and_intros <;> rfl

theorem ite_le_add {c : Prop} [Decidable c] (a b : ℕ) : (if c then a else b) ≤ a + b := by
  split <;> omega

theorem op_shl_fin {c : ℕ} (hc : c ≤ 2 ^ 22) (s : Fin 8) : op .shiftLeft c s.val ≤ word :=
  op_shl_le_word (by omega) (by omega) (shl_lt (a := 23) (by omega) (by omega))

theorem finOfNat_price_le (a : ℕ) (ha : a < 2 ^ 64) : Fin.ofNat.c0.price a ≤ 100 := by
  rw [Fin.ofNat.c0.price_eq]
  bound_ops
  kit_omega [flag_atoms]

theorem finOfNat2_price_le (a : ℕ) (ha : a < 2 ^ 64) : Fin.ofNat.c2.price a ≤ 100 := by
  rw [Fin.ofNat.c2.price_eq]
  bound_ops
  kit_omega [flag_atoms]

theorem oneOfC_price_le (n k : ℕ) (hn : n < 2 ^ 64) (hk : k < 64) :
    LeanVM.Ram.Extractor.oneOfC.c0.price n k ≤ 2000 := by
  have : n >>> k ≤ n := Nat.shiftRight_le n k
  have : n >>> k % 256 < 256 := Nat.mod_lt _ (by omega)
  have := finOfNat_price_le 0 (by norm_num); have := finOfNat_price_le 1 (by norm_num)
  have := finOfNat_price_le 2 (by norm_num); have := finOfNat_price_le 3 (by norm_num)
  have := finOfNat_price_le 4 (by norm_num); have := finOfNat_price_le 5 (by norm_num)
  have := finOfNat_price_le 6 (by norm_num); have := finOfNat_price_le 7 (by norm_num)
  have := finOfNat2_price_le 0 (by norm_num); have := finOfNat2_price_le 1 (by norm_num)
  have := finOfNat2_price_le 2 (by norm_num); have := finOfNat2_price_le 3 (by norm_num)
  have := finOfNat2_price_le 4 (by norm_num); have := finOfNat2_price_le 5 (by norm_num)
  have := finOfNat2_price_le 6 (by norm_num); have := finOfNat2_price_le 7 (by norm_num)
  rw [LeanVM.Ram.Extractor.oneOfC.c0.price_eq]
  bound_ops
  repeat' split
  all_goals kit_omega [flag_atoms]

theorem natBitC_price_le (n k : ℕ) (hn : n < 2 ^ 64) (hk : k < 64) :
    LeanVM.Ram.Extractor.natBitC.c0.price n k ≤ 200 := by
  have : n >>> k ≤ n := Nat.shiftRight_le n k
  have : n >>> k % 2 < 2 := Nat.mod_lt _ (by omega)
  rw [LeanVM.Ram.Extractor.natBitC.c0.price_eq]
  bound_ops
  kit_omega [flag_atoms]

theorem validC_price_le (f : KeccakFlagBits) :
    LeanVM.Ram.Extractor.validC.c0.price f ≤ 5000 := by
  rw [LeanVM.Ram.Extractor.validC.c0.price_eq]
  cases_opts <;> bound_by [@ite_le_add] <;> bound_ops <;> kit_omega [flag_atoms]

/-- `flagBitsNat_price_le` without either shift. -/
theorem flagBitsNat_price_none (f : KeccakFlagBits) (hs : f.shift = none) (hw : f.sw = none) :
    LeanVM.Ram.Extractor.flagBitsNat.c0.price f ≤ 4000 := by
  obtain ⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩ := f
  dsimp only at hs hw
  subst hs hw
  rw [LeanVM.Ram.Extractor.flagBitsNat.c0.price_eq]
  dsimp only
  bound_by [@ite_le_add]
  bound_ops
  kit_omega [flag_atoms]

/-- `flagBitsNat_price_le` with the second shift `s'` alone. -/
theorem flagBitsNat_price_sw (f : KeccakFlagBits) (s' : Fin 8) (hs : f.shift = none)
    (hw : f.sw = some s') : LeanVM.Ram.Extractor.flagBitsNat.c0.price f ≤ 4000 := by
  obtain ⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩ := f
  dsimp only at hs hw
  subst hs hw
  rw [LeanVM.Ram.Extractor.flagBitsNat.c0.price_eq]
  have := op_shl_fin (c := 2097152) (by norm_num) s'
  have := shl_lt (k := 2097152) (a := 22) (s := s'.val) (b := 30) (by norm_num) (by omega)
  dsimp only
  generalize op .shiftLeft 2097152 s'.val = _z at *
  bound_by [@ite_le_add]
  bound_ops
  kit_omega [flag_atoms]

/-- `flagBitsNat_price_le` with the first shift `s`. -/
theorem flagBitsNat_price_some (f : KeccakFlagBits) (s : Fin 8) (hs : f.shift = some s) :
    LeanVM.Ram.Extractor.flagBitsNat.c0.price f ≤ 4000 := by
  obtain ⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩ := f
  dsimp only at hs
  subst hs
  rw [LeanVM.Ram.Extractor.flagBitsNat.c0.price_eq]
  have := op_shl_fin (c := 4096) (by norm_num) s
  have := shl_lt (k := 4096) (a := 13) (s := s.val) (b := 21) (by norm_num) (by omega)
  dsimp only
  generalize op .shiftLeft 4096 s.val = _y at *
  rcases sw with _ | s' <;> dsimp only <;>
    (try (have := op_shl_fin (c := 2097152) (by norm_num) s'
          have := shl_lt (k := 2097152) (a := 22) (s := s'.val) (b := 30) (by norm_num) (by omega)
          generalize op .shiftLeft 2097152 s'.val = _z at *)) <;>
    bound_by [@ite_le_add] <;> bound_ops <;> kit_omega [flag_atoms]

theorem flagBitsNat_price_le (f : KeccakFlagBits) :
    LeanVM.Ram.Extractor.flagBitsNat.c0.price f ≤ 4000 := by
  rcases hs : f.shift with _ | s
  · rcases hw : f.sw with _ | s'
    · exact flagBitsNat_price_none f hs hw
    · exact flagBitsNat_price_sw f s' hs hw
  · exact flagBitsNat_price_some f s hs

theorem flagBitsOfC_price_le (n : ℕ) (hn : n < 2 ^ 64) :
    LeanVM.Ram.Extractor.flagBitsOfC.c0.price n ≤ 12000 := by
  have := oneOfC_price_le n 12 hn (by omega)
  have := oneOfC_price_le n 21 hn (by omega)
  have : ctor 15 = 193 := rfl
  rw [LeanVM.Ram.Extractor.flagBitsOfC.c0.price_eq]
  cases_opts <;> bound_by [@ite_le_add, natBitC_price_le] <;> kit_omega [flag_atoms]

theorem keccakFlagsC_price_le (w : K) :
    LeanVM.Ram.Extractor.keccakFlagsC.c0.price w ≤ 23000 := by
  have hw := w.lane.toNat_lt
  have := flagBitsOfC_price_le w.lane.toNat hw
  rw [LeanVM.Ram.Extractor.keccakFlagsC.c0.price_eq]
  cases_opts
  · kit_omega [flag_atoms]
  · rename_i bits
    have := validC_price_le bits
    have := flagBitsNat_price_le bits
    have := flagBitsNat_lt bits
    bound_ops
    split <;> (try split) <;> kit_omega [flag_atoms]

end Flags

theorem readKFlags_price {i : ℕ} {x : KeccakFlags} (h : At A i (CostMachine.encode x))
    (hA : A.size < 2 ^ 190) : readKFlags.c0.price A i ≤ 24000 := by
  have hx := (Arithmetization.keccakFlagWord x).lane.toNat_lt
  change At A i [(Arithmetization.keccakFlagWord x).lane.toNat] at h
  have hs := at_le_size h
  simp only [List.length_cons, List.length_nil] at hs
  have := keccakFlagsC_price_le
    (K.ofLane (UInt64.ofNat (Arithmetization.keccakFlagWord x).lane.toNat))
  rw [readKFlags.c0.price_eq, get_at h]
  simp only [show i < A.size by omega, ↓reduceIte]
  ops3
  cases_opts <;> kit_omega [read_atoms]

theorem readK3_price {i : ℕ} {x : (K × K) × K} (h : At A i (CostMachine.encode x))
    (hA : A.size < 2 ^ 190) : readK3.c0.price A i ≤ 1600 := by
  obtain ⟨⟨x, y⟩, z⟩ := x
  change At A i ((CostMachine.encode x ++ CostMachine.encode y) ++ CostMachine.encode z) at h
  simp only [At.append, List.length_append, len_k, Nat.reduceAdd] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have := readK_price h1 hA
  have := readK_price h2 hA
  have := readK_price h3 hA
  rw [readK3.c0.price_eq]
  simp only [readK_at h1, readK_at h2, readK_at h3, len_k, Nat.add_assoc, Nat.reduceAdd]
  kit_omega [read_atoms]

theorem readKeccak_price {i : ℕ} {om : Vector K 6} {r b t o imm : K} {f : KeccakFlags}
    (h : At A i (CostMachine.encode om ++ (CostMachine.encode r ++ (CostMachine.encode b ++
      (CostMachine.encode t ++ (CostMachine.encode o ++ (CostMachine.encode imm ++
        CostMachine.encode f)))))))
    (hA : A.size < 2 ^ 190) : readKeccak.c0.price A i ≤ 33400 := by
  have hv : (CostMachine.encode om).length = 6 := by
    rw [CostMachine.encode_vector]; simp [List.length_flatMap, List.map_const']
  simp only [At.append, len_k, hv, Nat.add_assoc, Nat.reduceAdd] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hrbt : At A (i + 6) (CostMachine.encode (((r, b), t) : (K × K) × K)) := by
    change At _ _ ((CostMachine.encode r ++ CostMachine.encode b) ++ CostMachine.encode t)
    simp only [At.append, List.length_append, len_k, Nat.add_assoc, Nat.reduceAdd]
    exact ⟨⟨h2, h3⟩, h4⟩
  have c1 := readKVec_price h1 hA (by norm_num)
  have c2 := readK3_price hrbt hA
  have c3 := readK_price h5 hA
  have c4 := readK_price h6 hA
  have c5 := readKFlags_price h7 hA
  rw [readKeccak.c0.price_eq]
  simp only [readKVec_at h1, hv, readK3_at hrbt, len_k3, Nat.add_assoc, Nat.reduceAdd,
    readK_at h5, len_k, readK_at h6, readKFlags_at h7]
  have : ctor 7 = 97 := rfl
  kit_omega [read_atoms]

theorem len_instr_ge (x : LeanIsaInstruction) : 4 ≤ (CostMachine.encode x).length := by
  cases x <;> simp [CostMachine.encode]

/-- **An instruction read**: `850` a number, and `23100` more for a `KECCAK`. -/
theorem readInstr_price {i : ℕ} {x : LeanIsaInstruction} (h : At A i (CostMachine.encode x))
    (hA : A.size < 2 ^ 190) :
    readInstr.c0.price A i ≤ 850 * (CostMachine.encode x).length + 23100 * keccakCount [x] := by
  have hs := at_le_size h
  have h4 := len_instr_ge x
  rw [keccakCount_singleton, readInstr.c0.price_eq]
  simp only [show i < A.size by omega, ↓reduceIte]
  cases x with
  | xor x y z =>
    change At A i (0 :: CostMachine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    have := readK3_price h.2 hA
    simp only [h.1, readK3_at h.2]
    tags
    ops3
    simp only [isKeccak, Bool.false_eq_true, ↓reduceIte]
    kit_omega [read_atoms]
  | mulNative x y z =>
    change At A i (1 :: CostMachine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    have := readK3_price h.2 hA
    simp only [h.1, readK3_at h.2]
    tags
    ops3
    simp only [isKeccak, Bool.false_eq_true, ↓reduceIte]
    kit_omega [read_atoms]
  | setConstant o c =>
    change At A i (2 :: (CostMachine.encode o ++ CostMachine.encode c)) at h
    rw [At.cons, At.append, len_k] at h
    have := readK_price h.2.1 hA
    have := readE_price h.2.2 hA
    simp only [h.1, readK_at h.2.1, len_k, readE_at h.2.2]
    tags
    ops3
    simp only [isKeccak, Bool.false_eq_true, ↓reduceIte]
    kit_omega [read_atoms]
  | deref x y z m =>
    change At A i (3 :: (CostMachine.encode (((x, y), z) : (K × K) × K) ++ CostMachine.encode m)) at h
    rw [At.cons, At.append, len_k3] at h
    have := readK3_price h.2.1 hA
    have := readDeref_price h.2.2 hA
    have : (CostMachine.encode (LeanIsaInstruction.deref x y z m)).length = 5 := by
      simp [CostMachine.encode]
    simp only [h.1, readK3_at h.2.1, len_k3, readDeref_at h.2.2]
    tags
    ops3
    simp only [isKeccak, Bool.false_eq_true, ↓reduceIte]
    kit_omega [read_atoms]
  | jump x y z =>
    change At A i (4 :: CostMachine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    have := readK3_price h.2 hA
    simp only [h.1, readK3_at h.2]
    tags
    ops3
    simp only [isKeccak, Bool.false_eq_true, ↓reduceIte]
    kit_omega [read_atoms]
  | keccak om r b t o imm f =>
    change At A i (5 :: (CostMachine.encode om ++ (CostMachine.encode r ++ (CostMachine.encode b ++
      (CostMachine.encode t ++ (CostMachine.encode o ++ (CostMachine.encode imm ++
        CostMachine.encode f))))))) at h
    rw [At.cons] at h
    have := readKeccak_price h.2 hA
    have := length_encode_keccak om r b t o imm f
    simp only [h.1]
    tags
    ops3
    simp only [isKeccak, ↓reduceIte]
    kit_omega [read_atoms]

/-- **Instructions in a row**: `1000` a number, and `23100` more a `KECCAK`. -/
theorem readInstrs_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List LeanIsaInstruction) i, At A i (l.flatMap CostMachine.encode) →
      readInstrs.c0.price A l.length i ≤
        1000 * (l.flatMap CostMachine.encode).length + 23100 * keccakCount l + 200
  | [], i, _ => by
    simp only [List.length_nil, List.flatMap_nil, keccakCount_nil]
    rw [readInstrs.c0.price_eq]
    loop_zero
  | x :: xs, i, h => by
    rw [List.flatMap_cons] at h
    have hs := at_le_size h
    have hl := length_le_flatMap
      (fun x : LeanIsaInstruction ↦ by have := len_instr_ge x; omega) xs
    have h4 := len_instr_ge x
    rw [At.append] at h
    simp only [List.length_append] at hs
    have ih := readInstrs_price hA xs _ h.2
    have := readInstr_price h.1 hA
    rw [List.length_cons, readInstrs.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, readInstr_at h.1, readInstrs_at h.2]
    ops3
    rw [List.flatMap_cons, List.length_append, keccakCount_cons]
    kit_omega [read_atoms]

/-- **A program read**: `1100` a number, and `23100` more a `KECCAK` instruction. -/
theorem readProgram_price {i : ℕ} {p : LeanIsaProgram} (h : At A i (CostMachine.encode p))
    (hA : A.size < 2 ^ 190) :
    readProgram.c0.price A i ≤ 1100 * (CostMachine.encode p).length +
      23100 * keccakCount (List.ofFn p.instructions) + 600 := by
  obtain ⟨n, hn, f⟩ := p
  have hs := at_le_size h
  change At A i (n :: (List.ofFn f).flatMap CostMachine.encode) at h
  change _ ≤ 1100 * (n :: (List.ofFn f).flatMap CostMachine.encode).length +
    23100 * keccakCount (List.ofFn f) + 600
  change i + (n :: (List.ofFn f).flatMap CostMachine.encode).length ≤ A.size at hs
  rw [At.cons] at h
  have hl := length_le_flatMap (fun x : LeanIsaInstruction ↦ by have := len_instr_ge x; omega)
    (List.ofFn f)
  have hr := readInstrs_at h.2
  have hc := readInstrs_price hA _ _ h.2
  rw [List.length_ofFn] at hr hc hl
  have hm : maxLogBytecode < 64 := by decide
  have hp : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have := op_shl_one_le_word (k := n) (by omega)
  rw [readProgram.c0.price_eq, h.1]
  simp only [List.length_cons] at hs ⊢
  simp only [show i < A.size by omega, ↓reduceIte, hn, ↓reduceDIte, hr, List.size_toArray,
    List.length_ofFn]
  ops3
  have := op_le_word (o := .equal) hp hp
  have := op_lt_le_word (a := maxLogBytecode) (b := n) (by omega)
  have : arrOfList (2 ^ n) = 25 * 2 ^ n + 34 := by simp only [arrOfList, LeanVM.Ram.A]
  kit_omega [read_atoms]

/-! ## The extractor's input -/

theorem len_query (q : PermutationQuery KeccakState × KeccakState) :
    (CostMachine.encode q).length = 51 := by
  obtain ⟨q, y⟩ := q
  cases q <;> simp [CostMachine.encode]

theorem readQuery_price {i : ℕ} {q : PermutationQuery KeccakState × KeccakState}
    (h : At A i (CostMachine.encode q)) (hA : A.size < 2 ^ 190) :
    readQuery.c0.price A i ≤ 48500 := by
  have hs := at_le_size h
  rw [len_query] at hs
  rw [readQuery.c0.price_eq]
  simp only [show i < A.size by omega, ↓reduceIte]
  obtain ⟨q, y⟩ := q
  cases q with
  | forward x =>
    change At A i ((0 :: CostMachine.encode x) ++ CostMachine.encode y) at h
    simp only [At.append, At.cons, List.length_cons, len_state, Nat.reduceAdd] at h
    have := readState_price h.1.2 hA
    have := readState_price h.2 hA
    simp only [h.1.1, readState_at h.1.2, len_state, Nat.add_assoc, Nat.reduceAdd,
      readState_at h.2]
    tags
    ops3
    kit_omega [read_atoms]
  | inverse x =>
    change At A i ((1 :: CostMachine.encode x) ++ CostMachine.encode y) at h
    simp only [At.append, At.cons, List.length_cons, len_state, Nat.reduceAdd] at h
    have := readState_price h.1.2 hA
    have := readState_price h.2 hA
    simp only [h.1.1, readState_at h.1.2, len_state, Nat.add_assoc, Nat.reduceAdd,
      readState_at h.2]
    tags
    ops3
    kit_omega [read_atoms]

theorem readQueries_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List (PermutationQuery KeccakState × KeccakState)) i, At A i (l.flatMap CostMachine.encode) →
      readQueries.c0.price A l.length i ≤ 1000 * (l.flatMap CostMachine.encode).length + 200 :=
  loop_price (fun n i ↦ readQueries.c0.price A n i) 1000 200
    (fun i ↦ by rw [readQueries.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : PermutationQuery KeccakState × KeccakState ↦ by
        rw [len_query]; omega) xs
      rw [At.append, len_query] at h
      simp only [List.length_append, len_query] at hs
      rw [readQueries.c0.price_eq, len_query]
      simp only [Nat.lt_add_one, ↓reduceIte, readQuery_at h.1, len_query, readQueries_at h.2]
      have := readQuery_price h.1 hA
      ops3
      kit_omega [read_atoms]

/-! ## Proofs -/

theorem readBytes_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List UInt8) i, At A i (l.flatMap CostMachine.encode) →
      readBytes.c0.price A l.length i ≤ 600 * (l.flatMap CostMachine.encode).length + 200 :=
  loop_price (fun n i ↦ readBytes.c0.price A n i) 600 200
    (fun i ↦ by rw [readBytes.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hx := x.toNat_lt
      have hl := length_le_flatMap (fun x : UInt8 ↦ by simp) xs
      rw [At.append, len_u8] at h
      simp only [List.length_append, len_u8] at hs
      have h0 : A[i]? = some x.toNat := get_at (l := []) h.1
      rw [readBytes.c0.price_eq]
      simp only [Nat.lt_add_one, ↓reduceIte, show i < A.size by omega, h0, len_u8,
        readBytes_at h.2]
      ops3
      kit_omega [read_atoms]

theorem readProof_price {i : ℕ} {π : Proof} (h : At A i (CostMachine.encode π))
    (hA : A.size < 2 ^ 190) : readProof.c0.price A i ≤ 600 * (CostMachine.encode π).length := by
  have hs := at_le_size h
  change At A i (π.length :: π.flatMap CostMachine.encode) at h
  change _ ≤ 600 * (π.length :: π.flatMap CostMachine.encode).length
  change i + (π.length :: π.flatMap CostMachine.encode).length ≤ A.size at hs
  simp only [List.length_cons] at hs ⊢
  rw [At.cons] at h
  have hl := length_le_flatMap (fun x : UInt8 ↦ by simp) π
  have c1 := readBytes_price hA _ _ h.2
  rw [readProof.c0.price_eq]
  simp only [show i < A.size by omega, ↓reduceIte, h.1]
  ops3
  kit_omega [read_atoms]

/-- **Reading the extractor's input**: at most `3000` per number of the program (a `KECCAK`
instruction's `13` numbers bear its flag word's decoding), `1000` of the queries, `600` of the
proof. -/
theorem readExtractorInput_price_le (prog : LeanIsaProgram) (input : PublicInput)
    (T : OracleQueryLog) (π : Proof)
    (hA : (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).length < 2 ^ 190) :
    LeanVM.Ram.Extractor.readExtractorInputC.price
        (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray ≤
      3000 * (CostMachine.encode prog).length +
        1000 * ((permutationQueriesVcv T).flatMap CostMachine.encode).length +
        600 * (CostMachine.encode π).length + 7000 := by
  have h := at_whole (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π)
  have hA' : (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray.size <
      2 ^ 190 := by simpa using hA
  change At _ 0 (CostMachine.encode prog ++ CostMachine.encode input.lanes ++
    ((permutationQueriesVcv T).length :: (permutationQueriesVcv T).flatMap CostMachine.encode) ++
    CostMachine.encode π) at h
  simp only [At.append, At.cons, Nat.zero_add, List.length_append, List.length_cons,
    len_k4] at h
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, h4⟩ := h
  have h4' : At (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray
      ((CostMachine.encode prog).length + 4 + 1 +
      ((permutationQueriesVcv T).flatMap CostMachine.encode).length) (CostMachine.encode π) := by
    rw [show ∀ a b : ℕ, a + 4 + 1 + b = a + 4 + (b + 1) from fun _ _ ↦ by omega]
    exact h4
  have hs := at_le_size h4'
  have hq := length_le_flatMap (fun x : PermutationQuery KeccakState × KeccakState ↦ by
    rw [len_query]; omega) (permutationQueriesVcv T)
  have c1 := readProgram_price h0 hA'
  have hk : 13 * keccakCount (List.ofFn prog.instructions) + 1 ≤ (CostMachine.encode prog).length := by
    have := thirteen_mul_keccakCount_le (List.ofFn prog.instructions)
    change _ ≤ (prog.logSize :: (List.ofFn prog.instructions).flatMap CostMachine.encode).length
    rw [List.length_cons]
    omega
  have c2 := readK4_price h1 hA'
  have c3 := readQueries_price hA' _ _ h3
  have c4 := readProof_price h4' hA'
  have hlt : (CostMachine.encode prog).length + 4 <
      (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray.size := by omega
  rw [LeanVM.Ram.Extractor.readExtractorInputC.price_eq]
  simp only [readProgram_at h0, Nat.zero_add, readK4_at h1, len_k4, hlt, ↓reduceIte, h2,
    readQueries_at h3, readProof_at h4']
  ops3
  kit_omega [read_atoms]

end

end LeanVM.Ram.Price.Ext
