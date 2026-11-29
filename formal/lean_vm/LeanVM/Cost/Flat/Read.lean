module

public import LeanVM.Cost.Flat.Parse

/-!
# The parsers, for the compiler

The parsers of `Cost/Flat/Parse.lean` written for `cost_compile`: one function per type (no type
class), each a `match` on the reads it makes (no closure, so a proof field such as a program's
`logSize_le` is never captured), `n` values in a row by recursion on `n`, a vector's size checked on
its array (`Array.size`, one step).

* each reads back an encoding in place (`readProgram_at`, …): **`readExtractorInput_encode`**,
  **`readDecoderInput_encode`**;
* each is the readable parser on every array (`readProgram_eq`, …): **`parseExtractorInput_eq`**,
  **`parseDecoderInput_eq`**, through which the compiler compiles the readable ones
  (`Cost/Flat/Compiled.lean`).
-/

namespace LeanVM.Cost.Flat

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Cost.Parse LeanVM.Protocol

@[expose] public section

/-! ## Numbers and words -/

/-- A `UInt64`: its number, modulo `2^64`. -/
def readU64 (a : Array ℕ) (i : ℕ) : Option (UInt64 × ℕ) :=
  match a[i]? with
  | some n => some (UInt64.ofNat n, i + 1)
  | none => none

/-- A `K` word: its lane, modulo `2^64`. -/
def readK (a : Array ℕ) (i : ℕ) : Option (K × ℕ) :=
  match a[i]? with
  | some n => some (K.ofLane (UInt64.ofNat n), i + 1)
  | none => none

/-- A `Bool`: `0` is `false`. -/
def readBool (a : Array ℕ) (i : ℕ) : Option (Bool × ℕ) :=
  match a[i]? with
  | some n => some (!(n == 0), i + 1)
  | none => none

/-- An `E` word: its two limbs. -/
def readE (a : Array ℕ) (i : ℕ) : Option (E × ℕ) :=
  match readK a i with
  | some (x, j) =>
    match readK a j with
    | some (y, k) => some (E.ofLimbs x y, k)
    | none => none
  | none => none

/-! ## Values in a row -/

/-- `n` words of `K`. -/
def readKs (a : Array ℕ) : ℕ → ℕ → Option (List K × ℕ)
  | 0, i => some ([], i)
  | n + 1, i =>
    match readK a i with
    | some (x, j) =>
      match readKs a n j with
      | some (r, k) => some (x :: r, k)
      | none => none
    | none => none

/-- `n` words of `UInt64`. -/
def readU64s (a : Array ℕ) : ℕ → ℕ → Option (List UInt64 × ℕ)
  | 0, i => some ([], i)
  | n + 1, i =>
    match readU64 a i with
    | some (x, j) =>
      match readU64s a n j with
      | some (r, k) => some (x :: r, k)
      | none => none
    | none => none

/-- `n` words of `E`. -/
def readEs (a : Array ℕ) : ℕ → ℕ → Option (List E × ℕ)
  | 0, i => some ([], i)
  | n + 1, i =>
    match readE a i with
    | some (x, j) =>
      match readEs a n j with
      | some (r, k) => some (x :: r, k)
      | none => none
    | none => none

/-! ## Vectors and functions of `Fin n` -/

/-- Four `K` words, as a function of `Fin 4`. -/
def readK4 (a : Array ℕ) (i : ℕ) : Option ((Fin 4 → K) × ℕ) :=
  match readKs a 4 i with
  | some (r, j) =>
    let v := r.toArray
    if h : v.size = 4 then some ((⟨v, h⟩ : Vector K 4).get, j) else none
  | none => none

/-- A Keccak state: `25` lanes. -/
def readState (a : Array ℕ) (i : ℕ) : Option (KeccakState × ℕ) :=
  match readU64s a 25 i with
  | some (r, j) =>
    let v := r.toArray
    if h : v.size = 25 then some (⟨v, h⟩, j) else none
  | none => none

/-- A Keccak digest: `4` lanes. -/
def readDigest (a : Array ℕ) (i : ℕ) : Option (Digest256 × ℕ) :=
  match readU64s a 4 i with
  | some (r, j) =>
    let v := r.toArray
    if h : v.size = 4 then some (⟨v, h⟩, j) else none
  | none => none

/-- `n` digests. -/
def readDigests (a : Array ℕ) : ℕ → ℕ → Option (List Digest256 × ℕ)
  | 0, i => some ([], i)
  | n + 1, i =>
    match readDigest a i with
    | some (x, j) =>
      match readDigests a n j with
      | some (r, k) => some (x :: r, k)
      | none => none
    | none => none

/-- A memory of `2^κ` words. -/
def readMemory (κ : ℕ) (a : Array ℕ) (i : ℕ) : Option (MemoryImage κ × ℕ) :=
  match readEs a (2 ^ κ) i with
  | some (r, j) =>
    let v := r.toArray
    if h : v.size = 2 ^ κ then some ((⟨v, h⟩ : Vector E (2 ^ κ)).get, j) else none
  | none => none

/-! ## The ISA -/

/-- A `DEREF`'s mode. -/
def readDeref (a : Array ℕ) (i : ℕ) : Option (DerefMode × ℕ) :=
  match a[i]? with
  | some 0 => some (.cell, i + 1)
  | some 1 => some (.pc, i + 1)
  | some (_ + 2) => some (.fp, i + 1)
  | none => none

/-- A `KECCAK`'s output cells. -/
def readKOut (a : Array ℕ) (i : ℕ) : Option (KeccakOutputCells × ℕ) :=
  match a[i]? with
  | some 0 => some (.one, i + 1)
  | some 1 => some (.two, i + 1)
  | some (_ + 2) => some (.all, i + 1)
  | none => none

/-- Three `K` words. -/
def readK3 (a : Array ℕ) (i : ℕ) : Option (((K × K) × K) × ℕ) :=
  match readK a i with
  | some (x, j) =>
    match readK a j with
    | some (y, k) =>
      match readK a k with
      | some (z, l) => some (((x, y), z), l)
      | none => none
    | none => none
  | none => none

/-- A `KECCAK` instruction's operands. -/
def readKeccak (a : Array ℕ) (i : ℕ) : Option (LeanIsaInstruction × ℕ) :=
  match readK4 a i with
  | some (om, i₁) =>
    match readK3 a i₁ with
    | some (((t, b), c), i₂) =>
      match readK a i₂ with
      | some (o, i₃) =>
        match readBool a i₃ with
        | some (ii, i₄) =>
          match readBool a i₄ with
          | some (jj, i₅) =>
            match readKOut a i₅ with
            | some (n, i₆) => some (.keccak om t b c o ii jj n, i₆)
            | none => none
          | none => none
        | none => none
      | none => none
    | none => none
  | none => none

/-- An instruction: its tag, then its operands. -/
def readInstr (a : Array ℕ) (i : ℕ) : Option (LeanIsaInstruction × ℕ) :=
  match a[i]? with
  | some 0 =>
    match readK3 a (i + 1) with
    | some (((x, y), z), j) => some (.xor x y z, j)
    | none => none
  | some 1 =>
    match readK3 a (i + 1) with
    | some (((x, y), z), j) => some (.mulNative x y z, j)
    | none => none
  | some 2 =>
    match readK a (i + 1) with
    | some (o, j) =>
      match readE a j with
      | some (c, k) => some (.setConstant o c, k)
      | none => none
    | none => none
  | some 3 =>
    match readK3 a (i + 1) with
    | some (((x, y), z), j) =>
      match readDeref a j with
      | some (m, k) => some (.deref x y z m, k)
      | none => none
    | none => none
  | some 4 =>
    match readK3 a (i + 1) with
    | some (((x, y), z), j) => some (.jump x y z, j)
    | none => none
  | some (_ + 5) => readKeccak a (i + 1)
  | none => none

/-- `n` instructions. -/
def readInstrs (a : Array ℕ) : ℕ → ℕ → Option (List LeanIsaInstruction × ℕ)
  | 0, i => some ([], i)
  | n + 1, i =>
    match readInstr a i with
    | some (x, j) =>
      match readInstrs a n j with
      | some (r, k) => some (x :: r, k)
      | none => none
    | none => none

/-- A program: its log-size, at most `maxLogBytecode`, then its `2^logSize` instructions. -/
def readProgram (a : Array ℕ) (i : ℕ) : Option (LeanIsaProgram × ℕ) :=
  match a[i]? with
  | some n =>
    if h : n ≤ maxLogBytecode then
      match readInstrs a (2 ^ n) (i + 1) with
      | some (r, j) =>
        let v := r.toArray
        if hv : v.size = 2 ^ n then
          some (⟨n, h, (⟨v, hv⟩ : Vector LeanIsaInstruction (2 ^ n)).get⟩, j)
        else none
      | none => none
    else none
  | none => none

/-! ## The extractor's input -/

/-- A permutation query and its answer. -/
def readQuery (a : Array ℕ) (i : ℕ) : Option ((PermutationQuery KeccakState × KeccakState) × ℕ) :=
  match a[i]? with
  | some 0 =>
    match readState a (i + 1) with
    | some (x, j) =>
      match readState a j with
      | some (y, k) => some ((.forward x, y), k)
      | none => none
    | none => none
  | some (_ + 1) =>
    match readState a (i + 1) with
    | some (x, j) =>
      match readState a j with
      | some (y, k) => some ((.inverse x, y), k)
      | none => none
    | none => none
  | none => none

/-- `n` permutation queries. -/
def readQueries (a : Array ℕ) :
    ℕ → ℕ → Option (List (PermutationQuery KeccakState × KeccakState) × ℕ)
  | 0, i => some ([], i)
  | n + 1, i =>
    match readQuery a i with
    | some (x, j) =>
      match readQueries a n j with
      | some (r, k) => some (x :: r, k)
      | none => none
    | none => none

/-- A Merkle opening: the leaf's index, the leaf, the path. -/
def readOpening (a : Array ℕ) (i : ℕ) : Option (Opening × ℕ) :=
  match a[i]? with
  | some idx =>
    match a[i + 1]? with
    | some m =>
      match readKs a m (i + 2) with
      | some (leaf, j) =>
        match a[j]? with
        | some p =>
          match readDigests a p (j + 1) with
          | some (path, k) => some (⟨idx, leaf, path⟩, k)
          | none => none
        | none => none
      | none => none
    | none => none
  | none => none

/-- `n` openings. -/
def readOpenings (a : Array ℕ) : ℕ → ℕ → Option (List Opening × ℕ)
  | 0, i => some ([], i)
  | n + 1, i =>
    match readOpening a i with
    | some (x, j) =>
      match readOpenings a n j with
      | some (r, k) => some (x :: r, k)
      | none => none
    | none => none

/-- `n` phases of openings, each its length, then its openings. -/
def readPhases (a : Array ℕ) : ℕ → ℕ → Option (List (List Opening) × ℕ)
  | 0, i => some ([], i)
  | n + 1, i =>
    match a[i]? with
    | some m =>
      match readOpenings a m (i + 1) with
      | some (x, j) =>
        match readPhases a n j with
        | some (r, k) => some (x :: r, k)
        | none => none
      | none => none
    | none => none

/-- A proof: the stream, the openings. -/
def readProof (a : Array ℕ) (i : ℕ) : Option (Proof × ℕ) :=
  match a[i]? with
  | some n =>
    match readEs a n (i + 1) with
    | some (s, j) =>
      match a[j]? with
      | some m =>
        match readPhases a m (j + 1) with
        | some (o, k) => some (⟨s, o⟩, k)
        | none => none
      | none => none
    | none => none
  | none => none

/-- **The extractor's input**: the program, the public input, the permutation queries, the
proof. -/
def readExtractorInput (a : Array ℕ) :
    Option (LeanIsaProgram × PublicInput × List (PermutationQuery KeccakState × KeccakState) ×
      Proof) :=
  match readProgram a 0 with
  | some (prog, i₁) =>
    match readK4 a i₁ with
    | some (lanes, i₂) =>
      match a[i₂]? with
      | some n =>
        match readQueries a n (i₂ + 1) with
        | some (qs, i₃) =>
          match readProof a i₃ with
          | some (π, _) => some (prog, ⟨lanes⟩, qs, π)
          | none => none
        | none => none
      | none => none
    | none => none
  | none => none

/-! ## The decoder's input -/

/-- An execution: `κ`, the memory's `2^κ` words, the steps. -/
def readExecution (prog : LeanIsaProgram) (a : Array ℕ) (i : ℕ) : Option (Execution prog × ℕ) :=
  match a[i]? with
  | some κ =>
    match readMemory κ a (i + 1) with
    | some (m, j) =>
      match a[j]? with
      | some s => some (⟨κ, m, s⟩, j + 1)
      | none => none
    | none => none
  | none => none

/-- A program with an execution of it: the program, then the execution. -/
instance : MachineEncoding ((prog : LeanIsaProgram) × Execution prog) :=
  ⟨fun p ↦ .constructor 0 [encodeValue p.1, encodeValue p.2]⟩

/-- **The decoder's input**: the program, its execution. -/
def readDecoderInput (a : Array ℕ) : Option ((prog : LeanIsaProgram) × Execution prog) :=
  match readProgram a 0 with
  | some (prog, i) =>
    match readExecution prog a i with
    | some (t, _) => some ⟨prog, t⟩
    | none => none
  | none => none

end

/-! ## Reading back an encoding in place -/

public section

variable {A : Array ℕ}

theorem get_at {i n : ℕ} {l : List ℕ} (h : At A i (n :: l)) : A[i]? = some n := (At.cons.1 h).1

/-! The encodings' lengths of fixed size. -/

@[simp] theorem len_u64 (x : UInt64) : (Machine.encode x).length = 1 := rfl
@[simp] theorem len_k (x : K) : (Machine.encode x).length = 1 := rfl
@[simp] theorem len_bool (x : Bool) : (Machine.encode x).length = 1 := rfl
@[simp] theorem len_e (x : E) : (Machine.encode x).length = 2 := rfl
@[simp] theorem len_deref (x : DerefMode) : (Machine.encode x).length = 1 := by cases x <;> rfl
@[simp] theorem len_kout (x : KeccakOutputCells) : (Machine.encode x).length = 1 := by
  cases x <;> rfl
@[simp] theorem len_k4 (x : Fin 4 → K) : (Machine.encode x).length = 4 := rfl
@[simp] theorem len_k3 (x : (K × K) × K) : (Machine.encode x).length = 3 := rfl
@[simp] theorem len_state (x : KeccakState) : (Machine.encode x).length = 25 := by
  change (x.toList.flatMap Machine.encode).length = 25
  simp [List.length_flatMap]
@[simp] theorem len_digest (x : Digest256) : (Machine.encode x).length = 4 := by
  change (x.toList.flatMap Machine.encode).length = 4
  simp [List.length_flatMap]

/-- A read's cursor is its start plus the encoding's length. -/
macro "cursor_eq" : tactic => `(tactic| (
  simp only [Option.some.injEq, Prod.mk.injEq, true_and]
  simp [Machine.encode, Nat.add_assoc]
  try omega))

theorem readU64_at {i : ℕ} {x : UInt64} (h : At A i (Machine.encode x)) :
    readU64 A i = some (x, i + (Machine.encode x).length) := by
  change At A i [x.toNat] at h
  simp only [readU64, get_at h, UInt64.ofNat_toNat]
  rfl

theorem readK_at {i : ℕ} {x : K} (h : At A i (Machine.encode x)) :
    readK A i = some (x, i + (Machine.encode x).length) := by
  change At A i [x.lane.toNat] at h
  simp only [readK, get_at h, UInt64.ofNat_toNat]
  rfl

theorem readBool_at {i : ℕ} {x : Bool} (h : At A i (Machine.encode x)) :
    readBool A i = some (x, i + (Machine.encode x).length) := by
  cases x
  · change At A i [0] at h
    simp only [readBool, get_at h]
    rfl
  · change At A i [1] at h
    simp only [readBool, get_at h]
    rfl

theorem readE_at {i : ℕ} {x : E} (h : At A i (Machine.encode x)) :
    readE A i = some (x, i + (Machine.encode x).length) := by
  change At A i (Machine.encode (x.limb 0) ++ Machine.encode (x.limb 1)) at h
  rw [At.append] at h
  simp only [readE, readK_at h.1, readK_at h.2, ofLimbs_limb]
  rfl

/-- `n` values in a row, read by a loop whose step reads one with `r`: their encodings. -/
theorem many_at {α : Type} [Machine.Encode α] (r : ℕ → Option (α × ℕ))
    (R : ℕ → ℕ → Option (List α × ℕ)) (h0 : ∀ i, R 0 i = some ([], i))
    (h1 : ∀ n i x j, r i = some (x, j) → R (n + 1) i = (R n j).map fun p ↦ (x :: p.1, p.2))
    (hr : ∀ (x : α) i, At A i (Machine.encode x) → r i = some (x, i + (Machine.encode x).length)) :
    ∀ (l : List α) i, At A i (l.flatMap Machine.encode) →
      R l.length i = some (l, i + (l.flatMap Machine.encode).length)
  | [], i, _ => by simp [h0]
  | x :: l, i, h => by
    rw [List.flatMap_cons, At.append] at h
    rw [List.length_cons, h1 _ _ _ _ (hr x i h.1), many_at r R h0 h1 hr l _ h.2]
    simp [Nat.add_assoc]

theorem readKs_at {l : List K} {i : ℕ} (h : At A i (l.flatMap Machine.encode)) :
    readKs A l.length i = some (l, i + (l.flatMap Machine.encode).length) :=
  many_at _ _ (fun _ ↦ rfl)
    (fun n _ _ j hx ↦ by rw [readKs, hx]; dsimp only; cases readKs A n j <;> rfl)
    (fun _ _ h ↦ readK_at h) l i h

theorem readU64s_at {l : List UInt64} {i : ℕ} (h : At A i (l.flatMap Machine.encode)) :
    readU64s A l.length i = some (l, i + (l.flatMap Machine.encode).length) :=
  many_at _ _ (fun _ ↦ rfl)
    (fun n _ _ j hx ↦ by rw [readU64s, hx]; dsimp only; cases readU64s A n j <;> rfl)
    (fun _ _ h ↦ readU64_at h) l i h

theorem readEs_at {l : List E} {i : ℕ} (h : At A i (l.flatMap Machine.encode)) :
    readEs A l.length i = some (l, i + (l.flatMap Machine.encode).length) :=
  many_at _ _ (fun _ ↦ rfl)
    (fun n _ _ j hx ↦ by rw [readEs, hx]; dsimp only; cases readEs A n j <;> rfl)
    (fun _ _ h ↦ readE_at h) l i h

/-- A function of `Fin n` is the vector of its values. -/
theorem vector_get_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (h : (List.ofFn f).toArray.size = n) :
    (⟨(List.ofFn f).toArray, h⟩ : Vector α n).get = f := by
  funext k
  simp [Vector.get]

theorem readK4_at {f : Fin 4 → K} {i : ℕ} (h : At A i (Machine.encode f)) :
    readK4 A i = some (f, i + (Machine.encode f).length) := by
  change At A i ((List.ofFn f).flatMap Machine.encode) at h
  have hr := readKs_at h
  rw [List.length_ofFn] at hr
  simp only [readK4, hr, List.size_toArray, List.length_ofFn, dite_true, vector_get_ofFn]
  rfl

theorem readMemory_at {κ : ℕ} {f : MemoryImage κ} {i : ℕ} (h : At A i (Machine.encode f)) :
    readMemory κ A i = some (f, i + (Machine.encode f).length) := by
  change At A i ((List.ofFn f).flatMap Machine.encode) at h
  have hr := readEs_at h
  rw [List.length_ofFn] at hr
  simp only [readMemory, hr, List.size_toArray, List.length_ofFn, dite_true, vector_get_ofFn]
  rfl

theorem readState_at {s : KeccakState} {i : ℕ} (h : At A i (Machine.encode s)) :
    readState A i = some (s, i + (Machine.encode s).length) := by
  change At A i (s.toList.flatMap Machine.encode) at h
  have hr := readU64s_at h
  rw [Vector.length_toList] at hr
  simp only [readState, hr, List.size_toArray, Vector.length_toList, dite_true]
  rfl

theorem readDigest_at {s : Digest256} {i : ℕ} (h : At A i (Machine.encode s)) :
    readDigest A i = some (s, i + (Machine.encode s).length) := by
  change At A i (s.toList.flatMap Machine.encode) at h
  have hr := readU64s_at h
  rw [Vector.length_toList] at hr
  simp only [readDigest, hr, List.size_toArray, Vector.length_toList, dite_true]
  rfl

theorem readDigests_at {l : List Digest256} {i : ℕ} (h : At A i (l.flatMap Machine.encode)) :
    readDigests A l.length i = some (l, i + (l.flatMap Machine.encode).length) :=
  many_at _ _ (fun _ ↦ rfl)
    (fun n _ _ j hx ↦ by rw [readDigests, hx]; dsimp only; cases readDigests A n j <;> rfl)
    (fun _ _ h ↦ readDigest_at h) l i h

theorem readDeref_at {i : ℕ} {x : DerefMode} (h : At A i (Machine.encode x)) :
    readDeref A i = some (x, i + (Machine.encode x).length) := by
  cases x
  · change At A i [0] at h
    simp only [readDeref, get_at h]
    rfl
  · change At A i [1] at h
    simp only [readDeref, get_at h]
    rfl
  · change At A i [2] at h
    simp only [readDeref, get_at h]
    rfl

theorem readKOut_at {i : ℕ} {x : KeccakOutputCells} (h : At A i (Machine.encode x)) :
    readKOut A i = some (x, i + (Machine.encode x).length) := by
  cases x
  · change At A i [0] at h
    simp only [readKOut, get_at h]
    rfl
  · change At A i [1] at h
    simp only [readKOut, get_at h]
    rfl
  · change At A i [2] at h
    simp only [readKOut, get_at h]
    rfl

theorem readK3_at {i : ℕ} {x : (K × K) × K} (h : At A i (Machine.encode x)) :
    readK3 A i = some (x, i + (Machine.encode x).length) := by
  obtain ⟨⟨x, y⟩, z⟩ := x
  change At A i ((Machine.encode x ++ Machine.encode y) ++ Machine.encode z) at h
  simp only [At.append, List.length_append, len_k, Nat.reduceAdd] at h
  simp only [readK3, readK_at h.1.1, readK_at h.1.2, readK_at h.2, len_k, Nat.add_assoc,
    Nat.reduceAdd]
  rfl

theorem readKeccak_at {i : ℕ} {om : Fin 4 → K} {t b c o : K} {ii jj : Bool}
    {n : KeccakOutputCells}
    (h : At A i (Machine.encode om ++ Machine.encode t ++ Machine.encode b ++ Machine.encode c ++
      Machine.encode o ++ Machine.encode ii ++ Machine.encode jj ++ Machine.encode n)) :
    readKeccak A i = some (.keccak om t b c o ii jj n, i + (Machine.encode om ++ Machine.encode t ++
      Machine.encode b ++ Machine.encode c ++ Machine.encode o ++ Machine.encode ii ++
      Machine.encode jj ++ Machine.encode n).length) := by
  simp only [List.append_assoc, At.append, len_k, len_k4, len_bool,
    Nat.add_assoc, Nat.reduceAdd] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have h234 : At A (i + 4) (Machine.encode (((t, b), c) : (K × K) × K)) := by
    change At _ _ ((Machine.encode t ++ Machine.encode b) ++ Machine.encode c)
    simp only [At.append, List.length_append, len_k, Nat.add_assoc, Nat.reduceAdd]
    exact ⟨⟨h2, h3⟩, h4⟩
  simp only [readKeccak, readK4_at h1, readK3_at h234, len_k4, len_k3, Nat.add_assoc,
    Nat.reduceAdd, readK_at h5, len_k, readBool_at h6, len_bool, readBool_at h7, readKOut_at h8,
    len_kout, List.length_append]

theorem readInstr_at {i : ℕ} {x : LeanIsaInstruction} (h : At A i (Machine.encode x)) :
    readInstr A i = some (x, i + (Machine.encode x).length) := by
  cases x with
  | xor x y z =>
    change At A i (0 :: Machine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    simp only [readInstr, h.1, readK3_at h.2]
    rfl
  | mulNative x y z =>
    change At A i (1 :: Machine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    simp only [readInstr, h.1, readK3_at h.2]
    rfl
  | setConstant o c =>
    change At A i (2 :: (Machine.encode o ++ Machine.encode c)) at h
    rw [At.cons, At.append, len_k] at h
    simp only [readInstr, h.1, readK_at h.2.1, len_k, readE_at h.2.2]
    cursor_eq
  | deref x y z m =>
    change At A i (3 :: (Machine.encode (((x, y), z) : (K × K) × K) ++ Machine.encode m)) at h
    rw [At.cons, At.append] at h
    simp only [readInstr, h.1, readK3_at h.2.1, readDeref_at h.2.2]
    cursor_eq
  | jump x y z =>
    change At A i (4 :: Machine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    simp only [readInstr, h.1, readK3_at h.2]
    rfl
  | keccak om t b c o ii jj n =>
    change At A i (5 :: (Machine.encode om ++ Machine.encode t ++ Machine.encode b ++
      Machine.encode c ++ Machine.encode o ++ Machine.encode ii ++ Machine.encode jj ++
      Machine.encode n)) at h
    rw [At.cons] at h
    simp only [readInstr, h.1, readKeccak_at h.2]
    cursor_eq

theorem readInstrs_at {l : List LeanIsaInstruction} {i : ℕ}
    (h : At A i (l.flatMap Machine.encode)) :
    readInstrs A l.length i = some (l, i + (l.flatMap Machine.encode).length) :=
  many_at _ _ (fun _ ↦ rfl)
    (fun n _ _ j hx ↦ by rw [readInstrs, hx]; dsimp only; cases readInstrs A n j <;> rfl)
    (fun _ _ h ↦ readInstr_at h) l i h

theorem readProgram_at {i : ℕ} {p : LeanIsaProgram} (h : At A i (Machine.encode p)) :
    readProgram A i = some (p, i + (Machine.encode p).length) := by
  obtain ⟨n, hn, f⟩ := p
  change At A i (n :: (List.ofFn f).flatMap Machine.encode) at h
  rw [At.cons] at h
  have hr := readInstrs_at h.2
  rw [List.length_ofFn] at hr
  simp only [readProgram, h.1, hn, dite_true, hr, List.size_toArray, List.length_ofFn,
    vector_get_ofFn]
  change _ = some (_, i + (n :: (List.ofFn f).flatMap Machine.encode).length)
  simp only [List.length_cons]
  congr 2
  omega

theorem readQuery_at {i : ℕ} {q : PermutationQuery KeccakState × KeccakState}
    (h : At A i (Machine.encode q)) :
    readQuery A i = some (q, i + (Machine.encode q).length) := by
  obtain ⟨q, y⟩ := q
  cases q with
  | forward x =>
    change At A i ((0 :: Machine.encode x) ++ Machine.encode y) at h
    simp only [At.append, At.cons, List.length_cons, len_state, Nat.reduceAdd] at h
    simp only [readQuery, h.1.1, readState_at h.1.2, len_state, Nat.add_assoc, Nat.reduceAdd,
      readState_at h.2]
    cursor_eq
  | inverse x =>
    change At A i ((1 :: Machine.encode x) ++ Machine.encode y) at h
    simp only [At.append, At.cons, List.length_cons, len_state, Nat.reduceAdd] at h
    simp only [readQuery, h.1.1, readState_at h.1.2, len_state, Nat.add_assoc, Nat.reduceAdd,
      readState_at h.2]
    cursor_eq

theorem readQueries_at {l : List (PermutationQuery KeccakState × KeccakState)} {i : ℕ}
    (h : At A i (l.flatMap Machine.encode)) :
    readQueries A l.length i = some (l, i + (l.flatMap Machine.encode).length) :=
  many_at _ _ (fun _ ↦ rfl)
    (fun n _ _ j hx ↦ by rw [readQueries, hx]; dsimp only; cases readQueries A n j <;> rfl)
    (fun _ _ h ↦ readQuery_at h) l i h

theorem readOpening_at {i : ℕ} {o : Opening} (h : At A i (Machine.encode o)) :
    readOpening A i = some (o, i + (Machine.encode o).length) := by
  obtain ⟨idx, leaf, path⟩ := o
  change At A i (idx :: (leaf.length :: leaf.flatMap Machine.encode ++
    (path.length :: path.flatMap Machine.encode))) at h
  rw [At.cons, At.append, At.cons, At.cons] at h
  obtain ⟨h0, ⟨h1, h2⟩, h3, h4⟩ := h
  have h1' : A[i + 1]? = some leaf.length := h1
  have h2' : At A (i + 2) (leaf.flatMap Machine.encode) := by simpa [Nat.add_assoc] using h2
  simp only [readOpening, h0, h1', readKs_at h2']
  simp only [List.length_cons] at h3 h4
  rw [show i + 2 + (leaf.flatMap Machine.encode).length =
    i + 1 + ((leaf.flatMap Machine.encode).length + 1) by omega, h3]
  dsimp only
  rw [readDigests_at h4]
  cursor_eq

theorem readOpenings_at {l : List Opening} {i : ℕ} (h : At A i (l.flatMap Machine.encode)) :
    readOpenings A l.length i = some (l, i + (l.flatMap Machine.encode).length) :=
  many_at _ _ (fun _ ↦ rfl)
    (fun n _ _ j hx ↦ by rw [readOpenings, hx]; dsimp only; cases readOpenings A n j <;> rfl)
    (fun _ _ h ↦ readOpening_at h) l i h

/-- A list of openings, its length first. -/
def readOpeningList (a : Array ℕ) (i : ℕ) : Option (List Opening × ℕ) :=
  match a[i]? with
  | some m => readOpenings a m (i + 1)
  | none => none

theorem readOpeningList_at {i : ℕ} {l : List Opening} (h : At A i (Machine.encode l)) :
    readOpeningList A i = some (l, i + (Machine.encode l).length) := by
  change At A i (l.length :: l.flatMap Machine.encode) at h
  rw [At.cons] at h
  simp only [readOpeningList, h.1, readOpenings_at h.2]
  change _ = some (_, i + (l.length :: l.flatMap Machine.encode).length)
  simp only [List.length_cons]
  congr 2
  omega

theorem readPhases_at {l : List (List Opening)} {i : ℕ} (h : At A i (l.flatMap Machine.encode)) :
    readPhases A l.length i = some (l, i + (l.flatMap Machine.encode).length) :=
  many_at (readOpeningList A) _ (fun _ ↦ rfl)
    (fun n i _ j hx ↦ by
      rw [readPhases]
      simp only [readOpeningList] at hx
      split at hx
      · next m hm => simp only [hx]; cases readPhases A n j <;> rfl
      · simp at hx)
    (fun _ _ h ↦ readOpeningList_at h) l i h

theorem readProof_at {i : ℕ} {π : Proof} (h : At A i (Machine.encode π)) :
    readProof A i = some (π, i + (Machine.encode π).length) := by
  obtain ⟨st, op⟩ := π
  change At A i ((st.length :: st.flatMap Machine.encode) ++
    (op.length :: op.flatMap Machine.encode)) at h
  rw [At.append, At.cons, At.cons] at h
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  simp only [readProof, h0, readEs_at h1]
  simp only [List.length_cons] at h2 h3
  rw [show i + 1 + (st.flatMap Machine.encode).length =
    i + ((st.flatMap Machine.encode).length + 1) by omega, h2]
  dsimp only
  rw [readPhases_at h3]
  cursor_eq

/-- **The extractor's input reads back.** -/
theorem readExtractorInput_encode (prog : LeanIsaProgram) (input : PublicInput)
    (T : OracleQueryLog) (π : Proof) :
    readExtractorInput (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray =
      some (prog, input, permutationQueries T, π) := by
  have h := at_whole (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π)
  change At _ 0 (Machine.encode prog ++ Machine.encode input.lanes ++
    ((permutationQueries T).length :: (permutationQueries T).flatMap Machine.encode) ++
    Machine.encode π) at h
  simp only [At.append, At.cons, Nat.zero_add, List.length_append, List.length_cons,
    len_k4] at h
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, h4⟩ := h
  simp only [readExtractorInput, readProgram_at h0, Nat.zero_add, readK4_at h1, len_k4, h2,
    readQueries_at h3]
  rw [show ∀ a b : ℕ, a + 4 + 1 + b = a + 4 + (b + 1) from fun _ _ ↦ by omega, readProof_at h4]

theorem readExecution_at {prog : LeanIsaProgram} {i : ℕ} {t : Execution prog}
    (h : At A i (Machine.encode t)) :
    readExecution prog A i = some (t, i + (Machine.encode t).length) := by
  obtain ⟨κ, m, st⟩ := t
  change At A i ((κ :: Machine.encode m) ++ [st]) at h
  rw [At.append, At.cons] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  simp only [readExecution, h0, readMemory_at h1]
  simp only [List.length_cons] at h2
  rw [show i + 1 + (Machine.encode m).length = i + ((Machine.encode m).length + 1) by omega,
    get_at (l := []) h2]
  change _ = some (_, i + ((κ :: Machine.encode m) ++ [st]).length)
  simp only [List.length_cons, List.length_append, List.length_nil]
  congr 2

/-- **The decoder's input reads back.** -/
theorem readDecoderInput_encode (prog : LeanIsaProgram) (t : Execution prog) :
    readDecoderInput (Machine.encodeGuestWitnessDecoderInput prog t).toArray = some ⟨prog, t⟩ := by
  have h := at_whole (Machine.encodeGuestWitnessDecoderInput prog t)
  change At _ 0 (Machine.encode prog ++ Machine.encode t) at h
  rw [At.append, Nat.zero_add] at h
  simp only [readDecoderInput, readProgram_at h.1, Nat.zero_add, readExecution_at h.2]

/-! ## The readers are the parsers -/

/-- `match_eq`: two parsers' reads, case by case. -/
macro "match_eq" : tactic => `(tactic| repeat' (split <;> try simp_all))

theorem bindP_assoc {α β γ : Type} (r : Option (α × ℕ)) (k₁ : α → ℕ → Option (β × ℕ))
    (k₂ : β → ℕ → Option (γ × ℕ)) :
    bindP (bindP r k₁) k₂ = bindP r fun x j ↦ bindP (k₁ x j) k₂ := by
  cases r <;> rfl

theorem readU64_eq (a : Array ℕ) (i : ℕ) : readU64 a i = Parse.parse a i := by
  simp only [readU64, Parse.parse, parseUInt64, Parse.nat]
  cases a[i]? <;> rfl

theorem readK_eq (a : Array ℕ) (i : ℕ) : readK a i = Parse.parse a i := by
  simp only [readK, Parse.parse, parseK, Parse.nat]
  cases a[i]? <;> rfl

theorem readBool_eq (a : Array ℕ) (i : ℕ) : readBool a i = Parse.parse a i := by
  simp only [readBool, Parse.parse, parseBool, Parse.nat]
  cases a[i]? <;> rfl

theorem readE_eq (a : Array ℕ) (i : ℕ) : readE a i = Parse.parse a i := by
  simp only [readE, Parse.parse, parseE, via, map, parsePair, readK_eq, bindP_assoc, bindP_some]
  simp only [bindP]
  match_eq

/-- A loop of reads is `Parse.many`. -/
theorem many_eq {α : Type} [Machine.Encode α] [Parse α] (a : Array ℕ) (r : ℕ → Option (α × ℕ))
    (R : ℕ → ℕ → Option (List α × ℕ)) (h0 : ∀ i, R 0 i = some ([], i))
    (h1 : ∀ n i, R (n + 1) i = bindP (r i) fun x j ↦ bindP (R n j) fun xs k ↦ some (x :: xs, k))
    (hr : ∀ i, r i = Parse.parse a i) : ∀ n i, R n i = Parse.many a n i
  | 0, i => h0 i
  | n + 1, i => by
    have ih := many_eq a r R h0 h1 hr n
    rw [h1, hr]
    simp only [ih]
    rfl

theorem readKs_eq (a : Array ℕ) : ∀ n i, readKs a n i = Parse.many (α := K) a n i :=
  many_eq a _ _ (fun _ ↦ rfl) (fun n i ↦ by
    rw [readKs]; simp only [bindP]; match_eq) (readK_eq a)

theorem readU64s_eq (a : Array ℕ) : ∀ n i, readU64s a n i = Parse.many (α := UInt64) a n i :=
  many_eq a _ _ (fun _ ↦ rfl) (fun n i ↦ by
    rw [readU64s]; simp only [bindP]; match_eq) (readU64_eq a)

theorem readEs_eq (a : Array ℕ) : ∀ n i, readEs a n i = Parse.many (α := E) a n i :=
  many_eq a _ _ (fun _ ↦ rfl) (fun n i ↦ by
    rw [readEs]; simp only [bindP]; match_eq) (readE_eq a)

theorem readK4_eq (a : Array ℕ) (i : ℕ) : readK4 a i = Parse.parse (α := Fin 4 → K) a i := by
  simp only [readK4, Parse.parse, parseFn, map, parseVector, readKs_eq, bindP]
  match_eq

theorem readState_eq (a : Array ℕ) (i : ℕ) :
    readState a i = Parse.parse (α := KeccakState) a i := by
  simp only [readState, Parse.parse, parseVector, readU64s_eq, bindP]
  match_eq

theorem readDigest_eq (a : Array ℕ) (i : ℕ) : readDigest a i = Parse.parse (α := Digest256) a i := by
  simp only [readDigest, Parse.parse, parseVector, readU64s_eq, bindP]
  match_eq

theorem readDigests_eq (a : Array ℕ) : ∀ n i, readDigests a n i = Parse.many (α := Digest256) a n i :=
  many_eq a _ _ (fun _ ↦ rfl) (fun n i ↦ by
    rw [readDigests]; simp only [bindP]; match_eq) (readDigest_eq a)

theorem readMemory_eq (κ : ℕ) (a : Array ℕ) (i : ℕ) :
    readMemory κ a i = Parse.parse (α := MemoryImage κ) a i := by
  simp only [readMemory, Parse.parse, parseFn, map, parseVector, readEs_eq, bindP]
  match_eq

theorem readK3_eq (a : Array ℕ) (i : ℕ) : readK3 a i = Parse.parse (α := (K × K) × K) a i := by
  simp only [readK3, Parse.parse, parsePair, readK_eq, bindP_assoc, bindP_some]
  simp only [bindP]
  match_eq

theorem readDeref_eq (a : Array ℕ) (i : ℕ) : readDeref a i = Parse.parse a i := by
  simp only [readDeref, Parse.parse, parseDerefMode, Parse.nat, bindP]
  match_eq

theorem readKOut_eq (a : Array ℕ) (i : ℕ) : readKOut a i = Parse.parse a i := by
  simp only [readKOut, Parse.parse, parseKeccakOutputCells, Parse.nat, bindP]
  match_eq

theorem readInstr_eq (a : Array ℕ) (i : ℕ) : readInstr a i = Parse.parse a i := by
  simp only [readInstr, readKeccak, Parse.parse, parseInstruction, Parse.nat, map, parsePair,
    readK_eq, readK3_eq, readE_eq, readK4_eq, readBool_eq, readDeref_eq, readKOut_eq, bindP_assoc,
    bindP_some]
  simp only [bindP]
  match_eq

theorem readInstrs_eq (a : Array ℕ) :
    ∀ n i, readInstrs a n i = Parse.many (α := LeanIsaInstruction) a n i :=
  many_eq a _ _ (fun _ ↦ rfl) (fun n i ↦ by
    rw [readInstrs]; simp only [bindP]; match_eq) (readInstr_eq a)

theorem readProgram_eq (a : Array ℕ) (i : ℕ) : readProgram a i = Parse.parse a i := by
  simp only [readProgram, Parse.parse, parseProgram, Parse.nat, map, parseFn, parseVector,
    readInstrs_eq, bindP_assoc, bindP_some]
  simp only [bindP]
  match_eq

theorem readQuery_eq (a : Array ℕ) (i : ℕ) :
    readQuery a i = Parse.parse (α := PermutationQuery KeccakState × KeccakState) a i := by
  simp only [readQuery, Parse.parse, parsePair, parsePermutationQuery, Parse.nat, map,
    readState_eq, bindP_assoc]
  simp only [bindP]
  match_eq

theorem readQueries_eq (a : Array ℕ) :
    ∀ n i, readQueries a n i =
      Parse.many (α := PermutationQuery KeccakState × KeccakState) a n i :=
  many_eq a _ _ (fun _ ↦ rfl) (fun n i ↦ by
    rw [readQueries]; simp only [bindP]; match_eq) (readQuery_eq a)

theorem readOpening_eq (a : Array ℕ) (i : ℕ) : readOpening a i = Parse.parse a i := by
  simp only [readOpening, Parse.parse, parseOpening, via, map, parsePair, parseList, Parse.nat,
    readKs_eq, readDigests_eq, bindP_assoc, bindP_some]
  simp only [bindP]
  match_eq

theorem readOpenings_eq (a : Array ℕ) :
    ∀ n i, readOpenings a n i = Parse.many (α := Opening) a n i :=
  many_eq a _ _ (fun _ ↦ rfl) (fun n i ↦ by
    rw [readOpenings]; simp only [bindP]; match_eq) (readOpening_eq a)

theorem readPhases_eq (a : Array ℕ) :
    ∀ n i, readPhases a n i = Parse.many (α := List Opening) a n i :=
  many_eq a (readOpeningList a) _ (fun _ ↦ rfl) (fun n i ↦ by
    rw [readPhases]; simp only [bindP, readOpeningList]; match_eq) (fun i ↦ by
      simp only [readOpeningList, Parse.parse, parseList, Parse.nat, readOpenings_eq, bindP]
      match_eq)

theorem readProof_eq (a : Array ℕ) (i : ℕ) : readProof a i = Parse.parse a i := by
  simp only [readProof, Parse.parse, parseProof, via, map, parsePair, parseList, Parse.nat,
    readEs_eq, readPhases_eq, bindP_assoc, bindP_some]
  simp only [bindP]
  match_eq

/-- **The extractor's reader is its parser.** -/
theorem parseExtractorInput_eq (a : Array ℕ) : parseExtractorInput a = readExtractorInput a := by
  simp only [readExtractorInput, parseExtractorInput, value, Parse.parse, map, parsePair,
    parsePublicInput, via, parseList, Parse.nat, readProgram_eq, readK4_eq, readQueries_eq,
    readProof_eq, bindP_assoc, bindP_some]
  simp only [bindP]
  match_eq

theorem readExecution_eq (prog : LeanIsaProgram) (a : Array ℕ) (i : ℕ) :
    readExecution prog a i = Parse.parse (α := Execution prog) a i := by
  simp only [readExecution, Parse.parse, parseExecution, Parse.nat, readMemory_eq]
  simp only [bindP]
  match_eq

/-- **The decoder's reader is its parser.** -/
theorem parseDecoderInput_eq (a : Array ℕ) : parseDecoderInput a = readDecoderInput a := by
  simp only [readDecoderInput, parseDecoderInput, value, map, readProgram_eq, readExecution_eq]
  simp only [bindP]
  match_eq

end

end LeanVM.Cost.Flat
