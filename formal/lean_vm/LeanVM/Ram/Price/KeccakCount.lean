module

public import LeanVM.Facts.Encode
import all Statement.Data.Bytecode
import Mathlib.Data.Nat.Notation

/-!
# A program's `KECCAK` instructions

Reading a `KECCAK` instruction costs more than its numbers (its flag word is decoded), so a
program's read is priced by its numbers and its `KECCAK` instructions (`keccakCount`). A `KECCAK`
is `12` numbers (`twelve_mul_keccakCount_le`), and the deployed guest has at most `140000` of them
(`keccakCount_guest_le`, the kernel counting the statement's blocks).
-/

namespace LeanVM.Ram.Price

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- A `KECCAK` instruction. -/
def isKeccak : LeanIsaInstruction → Bool
  | .keccak .. => true
  | _ => false

/-- The `KECCAK` instructions among `l`. -/
def keccakCount (l : List LeanIsaInstruction) : ℕ := l.countP isKeccak

@[simp] theorem keccakCount_nil : keccakCount [] = 0 := rfl

theorem keccakCount_singleton (x : LeanIsaInstruction) :
    keccakCount [x] = if isKeccak x then 1 else 0 :=
  List.countP_singleton

theorem keccakCount_cons (x : LeanIsaInstruction) (l : List LeanIsaInstruction) :
    keccakCount (x :: l) = keccakCount [x] + keccakCount l := by
  simp only [keccakCount, List.countP_cons, List.countP_nil]
  omega

theorem keccakCount_append (l l' : List LeanIsaInstruction) :
    keccakCount (l ++ l') = keccakCount l + keccakCount l' :=
  List.countP_append

/-- A `KECCAK` instruction is `12` numbers. -/
theorem length_encode_keccak (om : Vector K 4) (t b c o : K) (x : Vector K 2) (f : KeccakFlags) :
    (CostMachine.encode (LeanIsaInstruction.keccak om t b c o x f)).length = 12 := by
  have hv : (CostMachine.encode om).length = 4 := by
    rw [CostMachine.encode_vector]
    simp [List.length_flatMap, List.map_const']
  have hx : (CostMachine.encode x).length = 2 := by
    rw [CostMachine.encode_vector]
    simp [List.length_flatMap, List.map_const']
  simp only [CostMachine.encode_keccak, List.length_cons, CostMachine.encode_prod,
    List.length_append, hv, hx]
  rfl

/-- At most one `KECCAK` per `12` numbers. -/
theorem twelve_mul_keccakCount_le :
    ∀ l : List LeanIsaInstruction, 12 * keccakCount l ≤ (l.flatMap CostMachine.encode).length
  | [] => by simp
  | x :: l => by
    have ih := twelve_mul_keccakCount_le l
    rw [keccakCount_cons, keccakCount_singleton, List.flatMap_cons, List.length_append]
    cases x with
    | keccak om t b c o x f =>
      simp only [isKeccak, ↓reduceIte, length_encode_keccak]
      omega
    | _ =>
      simp only [isKeccak, Bool.false_eq_true, ↓reduceIte]
      omega

/-- The instructions of a list, then a default that is not a `KECCAK`: at most the list's. -/
theorem keccakCount_ofFn_getD_le (l : List LeanIsaInstruction) (n : ℕ) {d : LeanIsaInstruction}
    (hd : isKeccak d = false) :
    keccakCount (List.ofFn fun i : Fin n ↦ l.toArray.getD i.val d) ≤ keccakCount l := by
  have he : (List.ofFn fun i : Fin n ↦ l.toArray.getD i.val d) =
      l.take n ++ List.replicate (n - l.length) d := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.getElem_ofFn, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem_append, List.length_take, List.getElem_take, List.getElem_replicate]
    simp only [List.length_ofFn] at h1
    split
    · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [List.getElem?_eq_none (by omega), Option.getD_none]
  rw [he, keccakCount_append]
  have h1 : keccakCount (l.take n) ≤ keccakCount l := (List.take_sublist n l).countP_le
  have h2 : keccakCount (List.replicate (n - l.length) d) = 0 := by
    simp [keccakCount, List.countP_replicate, hd]
  omega

/-! ## The deployed guest -/

/-- `k n`, `n` evaluated first (the kernel hands on `Nat.succ m` of a literal `m`). -/
noncomputable def seqN (n : ℕ) (k : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) (k 0) (fun m _ ↦ k (Nat.succ m)) n

theorem seqN_eq (n : ℕ) (k : ℕ → ℕ) : seqN n k = k n := by
  cases n <;> rfl

/-- `acc` plus `keccakCount l`, by the recursor, the count forced at each `KECCAK`. -/
noncomputable def countA (l : List LeanIsaInstruction) : ℕ → ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun acc ↦ acc)
    (fun x _ r acc ↦ Bool.rec (motive := fun _ ↦ ℕ) (r acc) (seqN acc fun a ↦ r (Nat.succ a))
      (isKeccak x)) l

/-- `acc` plus the `KECCAK` instructions of the blocks `bs`, a block at a time. -/
noncomputable def blocksA (bs : List (List LeanIsaInstruction)) : ℕ → ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun acc ↦ acc) (fun b _ r acc ↦ seqN (countA b acc) r) bs

theorem countA_eq : ∀ (l : List LeanIsaInstruction) (acc : ℕ), countA l acc = acc + keccakCount l
  | [], _ => rfl
  | x :: l, acc => by
    have ih := countA_eq l
    show Bool.rec (motive := fun _ ↦ ℕ) (countA l acc) (seqN acc fun a ↦ countA l (Nat.succ a))
      (isKeccak x) = _
    rw [keccakCount_cons]
    cases h : isKeccak x
    · simp [ih, keccakCount_singleton, h]
    · simp only [seqN_eq, ih, keccakCount_singleton, h, ↓reduceIte]
      omega

theorem blocksA_eq : ∀ (bs : List (List LeanIsaInstruction)) (acc : ℕ),
    blocksA bs acc = acc + keccakCount bs.flatten
  | [], _ => rfl
  | b :: bs, acc => by
    show seqN (countA b acc) (blocksA bs) = _
    rw [seqN_eq, blocksA_eq bs, countA_eq, List.flatten_cons, keccakCount_append, Nat.add_assoc]

/-- **The deployed guest's `KECCAK` instructions**: at most `140000`. -/
theorem keccakCount_guest_le :
    keccakCount (List.ofFn Guest.guestProgram.instructions) ≤ 140000 := by
  -- The kernel's walk of one `2048`-instruction block nests past the default depth (`512`).
  have h : blocksA Guest.Data.blocks 0 ≤ 140000 := by
    set_option maxRecDepth 1024 in decide +kernel
  rw [blocksA_eq, Nat.zero_add] at h
  refine Nat.le_trans ?_ h
  show keccakCount (List.ofFn fun i ↦ Guest.guestCode.getD i.val _) ≤ _
  rw [Guest.guestCode]
  exact keccakCount_ofFn_getD_le _ _ rfl

end

end LeanVM.Ram.Price
