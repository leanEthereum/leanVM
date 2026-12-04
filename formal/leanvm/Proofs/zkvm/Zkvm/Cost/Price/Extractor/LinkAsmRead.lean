module

public import Zkvm.Cost.Price.Extractor.LinkKit
public import Zkvm.Cost.Extractor.CompiledEntry
public meta import Lean.Elab.Tactic
import Zkvm.Facts.Encode
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Compiled prices: the extractor's input read

The compiled readers (`Zkvm/Cost/Lang/Flat/Read.lean`, `ram_compile`d in `Zkvm/Cost/Extractor/CompiledEntry.lean`) on honest
inputs: an encoding `encode x` in place in an array of fewer than `2^190` numbers
(`At A i (encode x)`, `A.size < 2^190`), so that every cursor, length and count has at most three
limbs and every primitive costs at most `num` (`op_le_three`).

* each reader of a value `x` costs at most a constant times `(encode x).length`, a loop of reads
  (`loop_price`) a constant per number read;
* **`readExtractorInput_price_le`**: reading the extractor's whole input costs at most a constant per
  number.
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram Cost.Ram.Price

open LeanVM.Ram.Price Cost.Ram.Auto.LeanVM.Ram.Lang.Flat Snark
open Cost.Ram.Lang
open Cost.Ram.Lang (PrimitiveOperation)
open LeanVM.Ram.Lang.Flat LeanVM.Ram.Lang.Parse LeanVM.Parameters LeanVM.Semantics Common
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile Iop Common Common.Transcript
open Cost.Machine
open Cost.Machine (Op limbs)

@[expose] public section

/-! ## Primitives on three limbs -/

/-- Below `2^192`: at most three limbs. -/
theorem limbs_le_three {n : ℕ} (h : n < 2 ^ 192) : limbs n ≤ 3 :=
  (Cost.Ram.Lang.limbs_le_iff (L := 3) (by omega)).2 h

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

/-- `tags`: a price's `Nat.rec` on a literal tag up to `5`, reduced. -/
macro "tags" : tactic => `(tactic| simp (config := { failIfUnchanged := false }) only
  [Nat.rec_zero, rec_one, rec_two, rec_three, rec_four, rec_five])

/-! ## Words -/

theorem readU64_price {i : ℕ} {x : UInt64} (h : At A i (Cost.Machine.encode x))
    (hA : A.size < 2 ^ 190) : readU64.c0.price A i ≤ 320 := by
  have hs := at_le_size h
  have hx := x.toNat_lt
  change At A i [x.toNat] at h
  simp only [len_u64] at hs
  rw [readU64.c0.price_eq, get_at h]
  simp only [show i < A.size by omega, ↓reduceIte]
  ops3
  kit_omega [read_atoms]

theorem readK_price {i : ℕ} {x : K} (h : At A i (Cost.Machine.encode x))
    (hA : A.size < 2 ^ 190) : readK.c0.price A i ≤ 320 := by
  have hs := at_le_size h
  have hx := x.lane.toNat_lt
  change At A i [x.lane.toNat] at h
  simp only [len_k] at hs
  rw [readK.c0.price_eq, get_at h]
  simp only [show i < A.size by omega, ↓reduceIte]
  ops3
  kit_omega [read_atoms]

theorem readBool_price {i : ℕ} {x : Bool} (h : At A i (Cost.Machine.encode x))
    (hA : A.size < 2 ^ 190) : readBool.c0.price A i ≤ 340 := by
  have hs := at_le_size h
  simp only [len_bool] at hs
  rw [readBool.c0.price_eq]
  simp only [show i < A.size by omega, ↓reduceIte]
  cases x
  · change At A i [0] at h
    rw [get_at h]
    dsimp only
    ops3
    kit_omega [read_atoms]
  · change At A i [1] at h
    rw [get_at h]
    dsimp only
    ops3
    kit_omega [read_atoms]

theorem readE_price {i : ℕ} {x : E} (h : At A i (Cost.Machine.encode x))
    (hA : A.size < 2 ^ 190) : readE.c0.price A i ≤ 1100 := by
  change At A i (Cost.Machine.encode (x.limb 0) ++ Cost.Machine.encode (x.limb 1)) at h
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
theorem length_le_flatMap {α : Type} [Cost.Machine.Encode α]
    (hpos : ∀ x : α, 1 ≤ (Cost.Machine.encode x).length) :
    ∀ l : List α, l.length ≤ (l.flatMap Cost.Machine.encode).length
  | [] => le_rfl
  | x :: l => by
    have := hpos x
    have := length_le_flatMap hpos l
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    omega

/-- **A loop over values in a row** whose step costs at most `c` per number of the value it reads
(its own price included), and `z` at the end: `c` per number. -/
theorem loop_price {α : Type} [Cost.Machine.Encode α] (M : ℕ → ℕ → ℕ) (c z : ℕ)
    (h0 : ∀ i, M 0 i ≤ z)
    (h1 : ∀ (x : α) (xs : List α) i, At A i (Cost.Machine.encode x ++ xs.flatMap Cost.Machine.encode) →
      M (xs.length + 1) i ≤
        c * (Cost.Machine.encode x).length + M xs.length (i + (Cost.Machine.encode x).length)) :
    ∀ (l : List α) i, At A i (l.flatMap Cost.Machine.encode) →
      M l.length i ≤ c * (l.flatMap Cost.Machine.encode).length + z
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
    ∀ (l : List K) i, At A i (l.flatMap Cost.Machine.encode) →
      readKs.c0.price A l.length i ≤ 900 * (l.flatMap Cost.Machine.encode).length + 200 :=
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
    ∀ (l : List UInt64) i, At A i (l.flatMap Cost.Machine.encode) →
      readU64s.c0.price A l.length i ≤ 900 * (l.flatMap Cost.Machine.encode).length + 200 :=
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

theorem readEs_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List E) i, At A i (l.flatMap Cost.Machine.encode) →
      readEs.c0.price A l.length i ≤ 900 * (l.flatMap Cost.Machine.encode).length + 200 :=
  loop_price (fun n i ↦ readEs.c0.price A n i) 900 200
    (fun i ↦ by rw [readEs.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : E ↦ by simp) xs
      rw [At.append, len_e] at h
      simp only [List.length_append, len_e] at hs
      rw [readEs.c0.price_eq]
      simp only [Nat.lt_add_one, ↓reduceIte, readE_at h.1, len_e, readEs_at h.2]
      have := readE_price h.1 hA
      ops3
      kit_omega [read_atoms]

/-! ## Vectors -/

theorem readK4_price {i : ℕ} {f : Fin 4 → K} (h : At A i (Cost.Machine.encode f))
    (hA : A.size < 2 ^ 190) : readK4.c0.price A i ≤ 4300 := by
  have hs := at_le_size h
  have hl : ((List.ofFn f).flatMap Cost.Machine.encode).length = 4 := len_k4 f
  change At A i ((List.ofFn f).flatMap Cost.Machine.encode) at h
  have hr := readKs_at h
  have hc := readKs_price hA _ _ h
  rw [List.length_ofFn] at hr hc
  rw [readK4.c0.price_eq, hr]
  simp only [List.size_toArray, List.length_ofFn, ↓reduceDIte]
  ops3
  kit_omega [read_atoms]

theorem readState_price {i : ℕ} {x : KeccakState} (h : At A i (Cost.Machine.encode x))
    (hA : A.size < 2 ^ 190) : readState.c0.price A i ≤ 23800 := by
  have hl : (x.toList.flatMap Cost.Machine.encode).length = 25 := by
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

theorem readDigest_price {i : ℕ} {x : Digest256} (h : At A i (Cost.Machine.encode x))
    (hA : A.size < 2 ^ 190) : readDigest.c0.price A i ≤ 4300 := by
  have hl : (x.toList.flatMap Cost.Machine.encode).length = 4 := by
    rw [← CostMachine.encode_vector]; exact len_digest x
  rw [CostMachine.encode_vector] at h
  have hs := at_le_size h
  have hr := readU64s_at h
  have hc := readU64s_price hA _ _ h
  rw [Vector.length_toList] at hr hc
  rw [readDigest.c0.price_eq, hr]
  simp only [List.size_toArray, Vector.length_toList, ↓reduceDIte]
  ops3
  kit_omega [read_atoms]

theorem readDigests_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List Digest256) i, At A i (l.flatMap Cost.Machine.encode) →
      readDigests.c0.price A l.length i ≤ 1300 * (l.flatMap Cost.Machine.encode).length + 200 :=
  loop_price (fun n i ↦ readDigests.c0.price A n i) 1300 200
    (fun i ↦ by rw [readDigests.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : Digest256 ↦ by simp) xs
      rw [At.append, len_digest] at h
      simp only [List.length_append, len_digest] at hs
      rw [readDigests.c0.price_eq]
      simp only [Nat.lt_add_one, ↓reduceIte, readDigest_at h.1, len_digest, readDigests_at h.2]
      have := readDigest_price h.1 hA
      ops3
      kit_omega [read_atoms]

/-! ## Instructions -/

theorem readDeref_price {i : ℕ} {x : DerefMode} (h : At A i (Cost.Machine.encode x))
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

theorem readKOut_price {i : ℕ} {x : KeccakOutputCells} (h : At A i (Cost.Machine.encode x))
    (hA : A.size < 2 ^ 190) : readKOut.c0.price A i ≤ 600 := by
  have hs := at_le_size h
  simp only [len_kout] at hs
  rw [readKOut.c0.price_eq]
  simp only [show i < A.size by omega, ↓reduceIte]
  cases x
  · change At A i [0] at h
    rw [get_at h]; dsimp only; tags; ops3; kit_omega [read_atoms]
  · change At A i [1] at h
    rw [get_at h]; dsimp only; tags; ops3; kit_omega [read_atoms]
  · change At A i [2] at h
    rw [get_at h]; dsimp only; tags; ops3; kit_omega [read_atoms]

theorem readK3_price {i : ℕ} {x : (K × K) × K} (h : At A i (Cost.Machine.encode x))
    (hA : A.size < 2 ^ 190) : readK3.c0.price A i ≤ 1600 := by
  obtain ⟨⟨x, y⟩, z⟩ := x
  change At A i ((Cost.Machine.encode x ++ Cost.Machine.encode y) ++ Cost.Machine.encode z) at h
  simp only [At.append, List.length_append, len_k, Nat.reduceAdd] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have := readK_price h1 hA
  have := readK_price h2 hA
  have := readK_price h3 hA
  rw [readK3.c0.price_eq]
  simp only [readK_at h1, readK_at h2, readK_at h3, len_k, Nat.add_assoc, Nat.reduceAdd]
  kit_omega [read_atoms]

theorem readKeccak_price {i : ℕ} {om : Fin 4 → K} {t b c o : K} {ii jj : Bool}
    {n : KeccakOutputCells}
    (h : At A i (Cost.Machine.encode om ++ Cost.Machine.encode t ++ Cost.Machine.encode b ++ Cost.Machine.encode c ++
      Cost.Machine.encode o ++ Cost.Machine.encode ii ++ Cost.Machine.encode jj ++ Cost.Machine.encode n))
    (hA : A.size < 2 ^ 190) : readKeccak.c0.price A i ≤ 9000 := by
  simp only [List.append_assoc, At.append, len_k, len_k4, len_bool, Nat.add_assoc,
    Nat.reduceAdd] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have h234 : At A (i + 4) (Cost.Machine.encode (((t, b), c) : (K × K) × K)) := by
    change At _ _ ((Cost.Machine.encode t ++ Cost.Machine.encode b) ++ Cost.Machine.encode c)
    simp only [At.append, List.length_append, len_k, Nat.add_assoc, Nat.reduceAdd]
    exact ⟨⟨h2, h3⟩, h4⟩
  have c1 := readK4_price h1 hA
  have c2 := readK3_price h234 hA
  have c3 := readK_price h5 hA
  have c4 := readBool_price h6 hA
  have c5 := readBool_price h7 hA
  have c6 := readKOut_price h8 hA
  rw [readKeccak.c0.price_eq]
  simp only [readK4_at h1, readK3_at h234, readK_at h5, readBool_at h6, readBool_at h7,
    readKOut_at h8, len_k4, len_k3, len_k, len_bool, Nat.add_assoc, Nat.reduceAdd]
  kit_omega [read_atoms]

theorem len_instr_ge (x : LeanIsaInstruction) : 4 ≤ (Cost.Machine.encode x).length := by
  cases x <;> simp [Cost.Machine.encode]

theorem readInstr_price {i : ℕ} {x : LeanIsaInstruction} (h : At A i (Cost.Machine.encode x))
    (hA : A.size < 2 ^ 190) : readInstr.c0.price A i ≤ 850 * (Cost.Machine.encode x).length := by
  have hs := at_le_size h
  have h4 := len_instr_ge x
  rw [readInstr.c0.price_eq]
  simp only [show i < A.size by omega, ↓reduceIte]
  cases x with
  | xor x y z =>
    change At A i (0 :: Cost.Machine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    have := readK3_price h.2 hA
    simp only [h.1, readK3_at h.2]
    tags
    ops3
    kit_omega [read_atoms]
  | mulNative x y z =>
    change At A i (1 :: Cost.Machine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    have := readK3_price h.2 hA
    simp only [h.1, readK3_at h.2]
    tags
    ops3
    kit_omega [read_atoms]
  | setConstant o c =>
    change At A i (2 :: (Cost.Machine.encode o ++ Cost.Machine.encode c)) at h
    rw [At.cons, At.append, len_k] at h
    have := readK_price h.2.1 hA
    have := readE_price h.2.2 hA
    simp only [h.1, readK_at h.2.1, len_k, readE_at h.2.2]
    tags
    ops3
    kit_omega [read_atoms]
  | deref x y z m =>
    change At A i (3 :: (Cost.Machine.encode (((x, y), z) : (K × K) × K) ++ Cost.Machine.encode m)) at h
    rw [At.cons, At.append, len_k3] at h
    have := readK3_price h.2.1 hA
    have := readDeref_price h.2.2 hA
    have : (Cost.Machine.encode (LeanIsaInstruction.deref x y z m)).length = 5 := by
      simp [Cost.Machine.encode]
    simp only [h.1, readK3_at h.2.1, len_k3, readDeref_at h.2.2]
    tags
    ops3
    kit_omega [read_atoms]
  | jump x y z =>
    change At A i (4 :: Cost.Machine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    have := readK3_price h.2 hA
    simp only [h.1, readK3_at h.2]
    tags
    ops3
    kit_omega [read_atoms]
  | keccak om t b c o ii jj n =>
    change At A i (5 :: (Cost.Machine.encode om ++ Cost.Machine.encode t ++ Cost.Machine.encode b ++
      Cost.Machine.encode c ++ Cost.Machine.encode o ++ Cost.Machine.encode ii ++ Cost.Machine.encode jj ++
      Cost.Machine.encode n)) at h
    rw [At.cons] at h
    have := readKeccak_price h.2 hA
    have : (Cost.Machine.encode (LeanIsaInstruction.keccak om t b c o ii jj n)).length = 12 := by
      simp [Cost.Machine.encode]
    simp only [h.1]
    tags
    ops3
    kit_omega [read_atoms]

theorem readInstrs_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List LeanIsaInstruction) i, At A i (l.flatMap Cost.Machine.encode) →
      readInstrs.c0.price A l.length i ≤ 1000 * (l.flatMap Cost.Machine.encode).length + 200 :=
  loop_price (fun n i ↦ readInstrs.c0.price A n i) 1000 200
    (fun i ↦ by rw [readInstrs.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap
        (fun x : LeanIsaInstruction ↦ by have := len_instr_ge x; omega) xs
      have h4 := len_instr_ge x
      rw [At.append] at h
      simp only [List.length_append] at hs
      rw [readInstrs.c0.price_eq]
      simp only [Nat.lt_add_one, ↓reduceIte, readInstr_at h.1, readInstrs_at h.2]
      have := readInstr_price h.1 hA
      ops3
      kit_omega [read_atoms]

theorem readProgram_price {i : ℕ} {p : LeanIsaProgram} (h : At A i (Cost.Machine.encode p))
    (hA : A.size < 2 ^ 190) :
    readProgram.c0.price A i ≤ 1100 * (Cost.Machine.encode p).length + 600 := by
  obtain ⟨n, hn, f⟩ := p
  have hs := at_le_size h
  change At A i (n :: (List.ofFn f).flatMap Cost.Machine.encode) at h
  change _ ≤ 1100 * (n :: (List.ofFn f).flatMap Cost.Machine.encode).length + 600
  change i + (n :: (List.ofFn f).flatMap Cost.Machine.encode).length ≤ A.size at hs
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
  have : arrOfList (2 ^ n) = 25 * 2 ^ n + 34 := by simp only [arrOfList, Cost.Ram.A]
  kit_omega [read_atoms]

/-! ## The extractor's input -/

theorem len_query (q : PermutationQuery KeccakState × KeccakState) :
    (Cost.Machine.encode q).length = 51 := by
  obtain ⟨q, y⟩ := q
  cases q <;> simp [Cost.Machine.encode]

theorem readQuery_price {i : ℕ} {q : PermutationQuery KeccakState × KeccakState}
    (h : At A i (Cost.Machine.encode q)) (hA : A.size < 2 ^ 190) :
    readQuery.c0.price A i ≤ 48500 := by
  have hs := at_le_size h
  rw [len_query] at hs
  rw [readQuery.c0.price_eq]
  simp only [show i < A.size by omega, ↓reduceIte]
  obtain ⟨q, y⟩ := q
  cases q with
  | forward x =>
    change At A i ((0 :: Cost.Machine.encode x) ++ Cost.Machine.encode y) at h
    simp only [At.append, At.cons, List.length_cons, len_state, Nat.reduceAdd] at h
    have := readState_price h.1.2 hA
    have := readState_price h.2 hA
    simp only [h.1.1, readState_at h.1.2, len_state, Nat.add_assoc, Nat.reduceAdd,
      readState_at h.2]
    tags
    ops3
    kit_omega [read_atoms]
  | inverse x =>
    change At A i ((1 :: Cost.Machine.encode x) ++ Cost.Machine.encode y) at h
    simp only [At.append, At.cons, List.length_cons, len_state, Nat.reduceAdd] at h
    have := readState_price h.1.2 hA
    have := readState_price h.2 hA
    simp only [h.1.1, readState_at h.1.2, len_state, Nat.add_assoc, Nat.reduceAdd,
      readState_at h.2]
    tags
    ops3
    kit_omega [read_atoms]

theorem readQueries_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List (PermutationQuery KeccakState × KeccakState)) i, At A i (l.flatMap Cost.Machine.encode) →
      readQueries.c0.price A l.length i ≤ 1000 * (l.flatMap Cost.Machine.encode).length + 200 :=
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

/-! ## Openings and proofs -/

theorem len_opening (o : Opening) : (Cost.Machine.encode o).length =
    3 + (o.leaf.flatMap Cost.Machine.encode).length + (o.path.flatMap Cost.Machine.encode).length := by
  change (o.leafIndex :: (o.leaf.length :: o.leaf.flatMap Cost.Machine.encode ++
    (o.path.length :: o.path.flatMap Cost.Machine.encode))).length = _
  simp only [List.length_cons, List.length_append]
  omega

theorem readOpening_price {i : ℕ} {o : Opening} (h : At A i (Cost.Machine.encode o))
    (hA : A.size < 2 ^ 190) :
    readOpening.c0.price A i ≤ 1500 * (Cost.Machine.encode o).length := by
  have hs := at_le_size h
  rw [len_opening] at hs ⊢
  obtain ⟨idx, leaf, path⟩ := o
  dsimp only at hs ⊢
  change At A i (idx :: (leaf.length :: leaf.flatMap Cost.Machine.encode ++
    (path.length :: path.flatMap Cost.Machine.encode))) at h
  rw [At.cons, At.append, At.cons, At.cons] at h
  obtain ⟨h0, ⟨h1, h2⟩, h3, h4⟩ := h
  simp only [List.length_cons] at h3 h4
  have hl := length_le_flatMap (fun x : K ↦ by simp) leaf
  have hp := length_le_flatMap (fun x : Digest256 ↦ by simp) path
  have h2' : At A (i + 2) (leaf.flatMap Cost.Machine.encode) := by simpa [Nat.add_assoc] using h2
  have h3' : A[i + 2 + (leaf.flatMap Cost.Machine.encode).length]? = some path.length := by
    rw [show i + 2 + (leaf.flatMap Cost.Machine.encode).length =
      i + 1 + ((leaf.flatMap Cost.Machine.encode).length + 1) by omega]
    exact h3
  have h4' : At A (i + 2 + (leaf.flatMap Cost.Machine.encode).length + 1)
      (path.flatMap Cost.Machine.encode) := by
    rw [show i + 2 + (leaf.flatMap Cost.Machine.encode).length + 1 =
      i + 1 + ((leaf.flatMap Cost.Machine.encode).length + 1) + 1 by omega]
    exact h4
  have c1 := readKs_price hA _ _ h2'
  have c2 := readDigests_price hA _ _ h4'
  rw [readOpening.c0.price_eq]
  simp only [show i < A.size by omega, show i + 1 < A.size by omega,
    show i + 2 + (leaf.flatMap Cost.Machine.encode).length < A.size by omega, ↓reduceIte, h0, h1,
    readKs_at h2', h3', readDigests_at h4']
  ops3
  kit_omega [read_atoms]

theorem readOpenings_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List Opening) i, At A i (l.flatMap Cost.Machine.encode) →
      readOpenings.c0.price A l.length i ≤ 1700 * (l.flatMap Cost.Machine.encode).length + 200 :=
  loop_price (fun n i ↦ readOpenings.c0.price A n i) 1700 200
    (fun i ↦ by rw [readOpenings.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : Opening ↦ by rw [len_opening]; omega) xs
      have h3 : 3 ≤ (Cost.Machine.encode x).length := by rw [len_opening]; omega
      rw [At.append] at h
      simp only [List.length_append] at hs
      rw [readOpenings.c0.price_eq]
      simp only [Nat.lt_add_one, ↓reduceIte, readOpening_at h.1, readOpenings_at h.2]
      have := readOpening_price h.1 hA
      ops3
      kit_omega [read_atoms]

theorem readPhases_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List (List Opening)) i, At A i (l.flatMap Cost.Machine.encode) →
      readPhases.c0.price A l.length i ≤ 1800 * (l.flatMap Cost.Machine.encode).length + 200 :=
  loop_price (fun n i ↦ readPhases.c0.price A n i) 1800 200
    (fun i ↦ by rw [readPhases.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : List Opening ↦ by
        change 1 ≤ (x.length :: x.flatMap Cost.Machine.encode).length; simp) xs
      rw [At.append] at h
      simp only [List.length_append] at hs
      obtain ⟨hx, hxs⟩ := h
      change At A i (x.length :: x.flatMap Cost.Machine.encode) at hx
      change i + ((x.length :: x.flatMap Cost.Machine.encode).length + _) ≤ A.size at hs
      change At A (i + (x.length :: x.flatMap Cost.Machine.encode).length) _ at hxs
      change _ ≤ 1800 * (x.length :: x.flatMap Cost.Machine.encode).length +
        readPhases.c0.price A xs.length (i + (x.length :: x.flatMap Cost.Machine.encode).length)
      rw [At.cons] at hx
      simp only [List.length_cons] at hs hxs ⊢
      have c := readOpenings_price hA _ _ hx.2
      rw [readPhases.c0.price_eq]
      simp only [Nat.lt_add_one, ↓reduceIte, show i < A.size by omega, hx.1,
        readOpenings_at hx.2]
      rw [show i + 1 + (x.flatMap Cost.Machine.encode).length =
        i + ((x.flatMap Cost.Machine.encode).length + 1) by omega, readPhases_at hxs]
      dsimp only
      ops3
      kit_omega [read_atoms]

theorem readProof_price {i : ℕ} {π : Proof} (h : At A i (Cost.Machine.encode π))
    (hA : A.size < 2 ^ 190) : readProof.c0.price A i ≤ 1800 * (Cost.Machine.encode π).length := by
  have hs := at_le_size h
  obtain ⟨st, op⟩ := π
  change At A i ((st.length :: st.flatMap Cost.Machine.encode) ++
    (op.length :: op.flatMap Cost.Machine.encode)) at h
  change _ ≤ 1800 * ((st.length :: st.flatMap Cost.Machine.encode) ++
    (op.length :: op.flatMap Cost.Machine.encode)).length
  change i + ((st.length :: st.flatMap Cost.Machine.encode) ++
    (op.length :: op.flatMap Cost.Machine.encode)).length ≤ A.size at hs
  simp only [List.length_append, List.length_cons] at hs ⊢
  rw [At.append, At.cons, At.cons] at h
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  simp only [List.length_cons] at h2 h3
  have hl := length_le_flatMap (fun x : E ↦ by simp) st
  have hp := length_le_flatMap (fun x : List Opening ↦ by
    change 1 ≤ (x.length :: x.flatMap Cost.Machine.encode).length; simp) op
  have h2' : A[i + 1 + (st.flatMap Cost.Machine.encode).length]? = some op.length := by
    rw [show i + 1 + (st.flatMap Cost.Machine.encode).length =
      i + ((st.flatMap Cost.Machine.encode).length + 1) by omega]
    exact h2
  have h3' : At A (i + 1 + (st.flatMap Cost.Machine.encode).length + 1)
      (op.flatMap Cost.Machine.encode) := by
    rw [show i + 1 + (st.flatMap Cost.Machine.encode).length + 1 =
      i + ((st.flatMap Cost.Machine.encode).length + 1) + 1 by omega]
    exact h3
  have c1 := readEs_price hA _ _ h1
  have c2 := readPhases_price hA _ _ h3'
  rw [readProof.c0.price_eq]
  simp only [show i < A.size by omega, show i + 1 + (st.flatMap Cost.Machine.encode).length < A.size
    by omega, ↓reduceIte, h0, readEs_at h1, h2', readPhases_at h3']
  ops3
  kit_omega [read_atoms]

/-- **Reading the extractor's input**: at most `1100` per number of the program, `1000` of the
queries, `1800` of the proof. -/
theorem readExtractorInput_price_le (prog : LeanIsaProgram) (input : PublicInput)
    (T : OracleQueryLog) (π : Proof)
    (hA : (CostMachine.encodeLeanVmKnowledgeExtractorInput prog input T π).length < 2 ^ 190) :
    LeanVM.Ram.Extractor.readExtractorInputC.price
        (CostMachine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray ≤
      1100 * (Cost.Machine.encode prog).length +
        1000 * ((permutationQueries T).flatMap Cost.Machine.encode).length +
        1800 * (Cost.Machine.encode π).length + 7000 := by
  have h := at_whole (CostMachine.encodeLeanVmKnowledgeExtractorInput prog input T π)
  have hA' : (CostMachine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray.size <
      2 ^ 190 := by simpa using hA
  change At _ 0 (Cost.Machine.encode prog ++ Cost.Machine.encode input.lanes ++
    ((permutationQueries T).length :: (permutationQueries T).flatMap Cost.Machine.encode) ++
    Cost.Machine.encode π) at h
  simp only [At.append, At.cons, Nat.zero_add, List.length_append, List.length_cons,
    len_k4] at h
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, h4⟩ := h
  have h4' : At (CostMachine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray
      ((Cost.Machine.encode prog).length + 4 + 1 +
      ((permutationQueries T).flatMap Cost.Machine.encode).length) (Cost.Machine.encode π) := by
    rw [show ∀ a b : ℕ, a + 4 + 1 + b = a + 4 + (b + 1) from fun _ _ ↦ by omega]
    exact h4
  have hs := at_le_size h4'
  have hq := length_le_flatMap (fun x : PermutationQuery KeccakState × KeccakState ↦ by
    rw [len_query]; omega) (permutationQueries T)
  have c1 := readProgram_price h0 hA'
  have c2 := readK4_price h1 hA'
  have c3 := readQueries_price hA' _ _ h3
  have c4 := readProof_price h4' hA'
  have hlt : (Cost.Machine.encode prog).length + 4 <
      (CostMachine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray.size := by omega
  rw [LeanVM.Ram.Extractor.readExtractorInputC.price_eq]
  simp only [readProgram_at h0, Nat.zero_add, readK4_at h1, len_k4, hlt, ↓reduceIte, h2,
    readQueries_at h3, readProof_at h4']
  ops3
  kit_omega [read_atoms]

end

end LeanVM.Ram.Price.Ext
