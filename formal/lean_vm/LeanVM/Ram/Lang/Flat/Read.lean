module

public import LeanVM.Ram.Lang.Flat.Parse
public import LeanVM.Protocol.ExperimentVcv
public import LeanVM.Ram.ExtractorVcv
import LeanVM.Facts.Encode
public import LeanVM.Arithmetization.Bytecode
import LeanVM.Parameters.Field
public import LeanVM.Ram.Lang.Query

/-!
# The input readers, for the compiler

The readers of the extractor's and the decoder's inputs, written for `ram_compile`: one function
per type (no type class), each a `match` on the reads it makes (no closure, so a proof field such as
a program's `logSize_le` is never captured), `n` values in a row by recursion on `n`, a vector's
size checked on its array (`Array.size`, one step). Each reads back an encoding in place
(`readProgram_at`, …): **`readExtractorInput_encode`**, **`readDecoderInput_encode`**.
-/

namespace LeanVM.Ram.Lang.Flat

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Ram.Lang.Parse LeanVM.Protocol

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

/-- `n` `K` words, as a vector. -/
def readKVec (n : ℕ) (a : Array ℕ) (i : ℕ) : Option (Vector K n × ℕ) :=
  match readKs a n i with
  | some (r, j) =>
    let v := r.toArray
    if h : v.size = n then some (⟨v, h⟩, j) else none
  | none => none

/-- A Keccak state: `25` lanes. -/
def readState (a : Array ℕ) (i : ℕ) : Option (KeccakState × ℕ) :=
  match readU64s a 25 i with
  | some (r, j) =>
    let v := r.toArray
    if h : v.size = 25 then some (⟨v, h⟩, j) else none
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

/-- A `KECCAK`'s flags: their word, read back (`keccakFlags?`). -/
def readKFlags (a : Array ℕ) (i : ℕ) : Option (KeccakFlags × ℕ) :=
  match a[i]? with
  | some n =>
    match Arithmetization.keccakFlags? (K.ofLane (UInt64.ofNat n)) with
    | some f => some (f, i + 1)
    | none => none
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
  match readKVec 6 a i with
  | some (om, i₁) =>
    match readK3 a i₁ with
    | some (((r, b), t), i₂) =>
      match readK a i₂ with
      | some (o, i₃) =>
        match readK a i₃ with
        | some (imm, i₄) =>
          match readKFlags a i₄ with
          | some (f, i₅) => some (.keccak om r b t o imm f, i₅)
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

/-- `n` bytes, each its number modulo `2^8`. -/
def readBytes (a : Array ℕ) : ℕ → ℕ → Option (List UInt8 × ℕ)
  | 0, i => some ([], i)
  | n + 1, i =>
    match a[i]? with
    | some x =>
      match readBytes a n (i + 1) with
      | some (r, k) => some (UInt8.ofNat x :: r, k)
      | none => none
    | none => none

/-- A proof: its length, then its bytes. -/
def readProof (a : Array ℕ) (i : ℕ) : Option (Proof × ℕ) :=
  match a[i]? with
  | some n => readBytes a n (i + 1)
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

/-- A hinted value: its step's registers, then its `18` bytes. -/
def readRow (a : Array ℕ) (i : ℕ) : Option ((Registers K × Vector UInt8 18) × ℕ) :=
  match readK a i with
  | some (pc, j) =>
    match readK a j with
    | some (fp, k) =>
      match readBytes a 18 k with
      | some (r, l) =>
        let v := r.toArray
        if h : v.size = 18 then some ((⟨pc, fp⟩, ⟨v, h⟩), l) else none
      | none => none
    | none => none
  | none => none

/-- `n` hinted values. -/
def readRows (a : Array ℕ) : ℕ → ℕ → Option (List (Registers K × Vector UInt8 18) × ℕ)
  | 0, i => some ([], i)
  | n + 1, i =>
    match readRow a i with
    | some (x, j) =>
      match readRows a n j with
      | some (r, k) => some (x :: r, k)
      | none => none
    | none => none

/-- An execution as the decoder reads it: `κ`, the memory's `2^κ` words, the steps, the hinted
values. -/
def readExecution (prog : LeanIsaProgram) (a : Array ℕ) (i : ℕ) : Option (Execution prog × ℕ) :=
  match a[i]? with
  | some κ =>
    match readMemory κ a (i + 1) with
    | some (m, j) =>
      match a[j]? with
      | some s =>
        match a[j + 1]? with
        | some n =>
          match readRows a n (j + 2) with
          | some (rows, k) => some (⟨κ, m, s, rows⟩, k)
          | none => none
        | none => none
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

@[simp] theorem len_u8 (x : UInt8) : (CostMachine.encode x).length = 1 := rfl
@[simp] theorem len_u64 (x : UInt64) : (CostMachine.encode x).length = 1 := rfl
@[simp] theorem len_k (x : K) : (CostMachine.encode x).length = 1 := rfl
@[simp] theorem len_bool (x : Bool) : (CostMachine.encode x).length = 1 := rfl
@[simp] theorem len_e (x : E) : (CostMachine.encode x).length = 2 := rfl
@[simp] theorem len_deref (x : DerefMode) : (CostMachine.encode x).length = 1 := by cases x <;> rfl
@[simp] theorem len_kflags (x : KeccakFlags) : (CostMachine.encode x).length = 1 := rfl
@[simp] theorem len_k4 (x : Fin 4 → K) : (CostMachine.encode x).length = 4 := rfl
@[simp] theorem len_k3 (x : (K × K) × K) : (CostMachine.encode x).length = 3 := rfl
@[simp] theorem len_state (x : KeccakState) : (CostMachine.encode x).length = 25 := by
  rw [CostMachine.encode_vector]
  simp [List.length_flatMap]
@[simp] theorem len_row (x : Registers K × Vector UInt8 18) : (CostMachine.encode x).length = 20 := by
  obtain ⟨⟨pc, fp⟩, v⟩ := x
  change (CostMachine.encode pc ++ CostMachine.encode fp ++ CostMachine.encode v).length = 20
  rw [CostMachine.encode_vector]
  simp [List.length_flatMap]
/-- A read's cursor is its start plus the encoding's length. -/
macro "cursor_eq" : tactic => `(tactic| (
  simp only [Option.some.injEq, Prod.mk.injEq, true_and]
  simp [CostMachine.encode, Nat.add_assoc]
  try omega))

theorem readU64_at {i : ℕ} {x : UInt64} (h : At A i (CostMachine.encode x)) :
    readU64 A i = some (x, i + (CostMachine.encode x).length) := by
  change At A i [x.toNat] at h
  simp only [readU64, get_at h, UInt64.ofNat_toNat]
  rfl

theorem readK_at {i : ℕ} {x : K} (h : At A i (CostMachine.encode x)) :
    readK A i = some (x, i + (CostMachine.encode x).length) := by
  change At A i [x.lane.toNat] at h
  simp only [readK, get_at h, UInt64.ofNat_toNat]
  rfl

theorem readBool_at {i : ℕ} {x : Bool} (h : At A i (CostMachine.encode x)) :
    readBool A i = some (x, i + (CostMachine.encode x).length) := by
  cases x
  · change At A i [0] at h
    simp only [readBool, get_at h]
    rfl
  · change At A i [1] at h
    simp only [readBool, get_at h]
    rfl

theorem readE_at {i : ℕ} {x : E} (h : At A i (CostMachine.encode x)) :
    readE A i = some (x, i + (CostMachine.encode x).length) := by
  change At A i (CostMachine.encode (x.limb 0) ++ CostMachine.encode (x.limb 1)) at h
  rw [At.append] at h
  simp only [readE, readK_at h.1, readK_at h.2, ofLimbs_limb]
  rfl

/-- `n` values in a row, read by a loop whose step reads one with `r`: their encodings. -/
theorem many_at {α : Type} [CostMachine.Encode α] (r : ℕ → Option (α × ℕ))
    (R : ℕ → ℕ → Option (List α × ℕ)) (h0 : ∀ i, R 0 i = some ([], i))
    (h1 : ∀ n i x j, r i = some (x, j) → R (n + 1) i = (R n j).map fun p ↦ (x :: p.1, p.2))
    (hr : ∀ (x : α) i, At A i (CostMachine.encode x) → r i = some (x, i + (CostMachine.encode x).length)) :
    ∀ (l : List α) i, At A i (l.flatMap CostMachine.encode) →
      R l.length i = some (l, i + (l.flatMap CostMachine.encode).length)
  | [], i, _ => by simp [h0]
  | x :: l, i, h => by
    rw [List.flatMap_cons, At.append] at h
    rw [List.length_cons, h1 _ _ _ _ (hr x i h.1), many_at r R h0 h1 hr l _ h.2]
    simp [Nat.add_assoc]

theorem readKs_at {l : List K} {i : ℕ} (h : At A i (l.flatMap CostMachine.encode)) :
    readKs A l.length i = some (l, i + (l.flatMap CostMachine.encode).length) :=
  many_at _ _ (fun _ ↦ rfl)
    (fun n _ _ j hx ↦ by rw [readKs, hx]; dsimp only; cases readKs A n j <;> rfl)
    (fun _ _ h ↦ readK_at h) l i h

theorem readU64s_at {l : List UInt64} {i : ℕ} (h : At A i (l.flatMap CostMachine.encode)) :
    readU64s A l.length i = some (l, i + (l.flatMap CostMachine.encode).length) :=
  many_at _ _ (fun _ ↦ rfl)
    (fun n _ _ j hx ↦ by rw [readU64s, hx]; dsimp only; cases readU64s A n j <;> rfl)
    (fun _ _ h ↦ readU64_at h) l i h

theorem readEs_at {l : List E} {i : ℕ} (h : At A i (l.flatMap CostMachine.encode)) :
    readEs A l.length i = some (l, i + (l.flatMap CostMachine.encode).length) :=
  many_at _ _ (fun _ ↦ rfl)
    (fun n _ _ j hx ↦ by rw [readEs, hx]; dsimp only; cases readEs A n j <;> rfl)
    (fun _ _ h ↦ readE_at h) l i h

/-- A function of `Fin n` is the vector of its values. -/
theorem vector_get_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (h : (List.ofFn f).toArray.size = n) :
    (⟨(List.ofFn f).toArray, h⟩ : Vector α n).get = f := by
  funext k
  simp [Vector.get]

theorem readK4_at {f : Fin 4 → K} {i : ℕ} (h : At A i (CostMachine.encode f)) :
    readK4 A i = some (f, i + (CostMachine.encode f).length) := by
  change At A i ((List.ofFn f).flatMap CostMachine.encode) at h
  have hr := readKs_at h
  rw [List.length_ofFn] at hr
  simp only [readK4, hr, List.size_toArray, List.length_ofFn, dite_true, vector_get_ofFn]
  rfl

theorem readMemory_at {κ : ℕ} {f : MemoryImage κ} {i : ℕ} (h : At A i (CostMachine.encode f)) :
    readMemory κ A i = some (f, i + (CostMachine.encode f).length) := by
  change At A i ((List.ofFn f).flatMap CostMachine.encode) at h
  have hr := readEs_at h
  rw [List.length_ofFn] at hr
  simp only [readMemory, hr, List.size_toArray, List.length_ofFn, dite_true, vector_get_ofFn]
  rfl

theorem readState_at {s : KeccakState} {i : ℕ} (h : At A i (CostMachine.encode s)) :
    readState A i = some (s, i + (CostMachine.encode s).length) := by
  rw [CostMachine.encode_vector] at h ⊢
  have hr := readU64s_at h
  rw [Vector.length_toList] at hr
  simp only [readState, hr, List.size_toArray, Vector.length_toList, dite_true]
  rfl

theorem readDeref_at {i : ℕ} {x : DerefMode} (h : At A i (CostMachine.encode x)) :
    readDeref A i = some (x, i + (CostMachine.encode x).length) := by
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

theorem readKVec_at {n : ℕ} {v : Vector K n} {i : ℕ} (h : At A i (CostMachine.encode v)) :
    readKVec n A i = some (v, i + (CostMachine.encode v).length) := by
  rw [CostMachine.encode_vector] at h ⊢
  have hr := readKs_at h
  rw [Vector.length_toList] at hr
  simp only [readKVec, hr, List.size_toArray, Vector.length_toList, dite_true]
  rfl

theorem readKFlags_at {i : ℕ} {x : KeccakFlags} (h : At A i (CostMachine.encode x)) :
    readKFlags A i = some (x, i + (CostMachine.encode x).length) := by
  change At A i [(Arithmetization.keccakFlagWord x).lane.toNat] at h
  simp only [readKFlags, get_at h, UInt64.ofNat_toNat]
  rw [show K.ofLane (Arithmetization.keccakFlagWord x).lane = Arithmetization.keccakFlagWord x
    from rfl, Arithmetization.keccakFlags?_word]
  rfl

theorem readK3_at {i : ℕ} {x : (K × K) × K} (h : At A i (CostMachine.encode x)) :
    readK3 A i = some (x, i + (CostMachine.encode x).length) := by
  obtain ⟨⟨x, y⟩, z⟩ := x
  change At A i ((CostMachine.encode x ++ CostMachine.encode y) ++ CostMachine.encode z) at h
  simp only [At.append, List.length_append, len_k, Nat.reduceAdd] at h
  simp only [readK3, readK_at h.1.1, readK_at h.1.2, readK_at h.2, len_k, Nat.add_assoc,
    Nat.reduceAdd]
  rfl

theorem readKeccak_at {i : ℕ} {om : Vector K 6} {r b t o imm : K} {f : KeccakFlags}
    (h : At A i (CostMachine.encode om ++ (CostMachine.encode r ++ (CostMachine.encode b ++
      (CostMachine.encode t ++ (CostMachine.encode o ++ (CostMachine.encode imm ++
        CostMachine.encode f))))))) :
    readKeccak A i = some (.keccak om r b t o imm f, i + (CostMachine.encode om ++
      (CostMachine.encode r ++ (CostMachine.encode b ++ (CostMachine.encode t ++
        (CostMachine.encode o ++ (CostMachine.encode imm ++ CostMachine.encode f)))))).length) := by
  have hv : (CostMachine.encode om).length = 6 := by
    rw [CostMachine.encode_vector]; simp [List.length_flatMap]
  simp only [At.append, len_k, hv] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hrbt : At A (i + 6) (CostMachine.encode (((r, b), t) : (K × K) × K)) := by
    change At _ _ ((CostMachine.encode r ++ CostMachine.encode b) ++ CostMachine.encode t)
    simp only [At.append, List.length_append, len_k, Nat.add_assoc, Nat.reduceAdd]
    exact ⟨⟨h2, h3⟩, h4⟩
  simp only [readKeccak, readKVec_at h1, hv, readK3_at hrbt, len_k3, Nat.add_assoc, Nat.reduceAdd,
    readK_at h5, len_k, readK_at h6, readKFlags_at h7, List.length_append]
  simp only [Option.some.injEq, Prod.mk.injEq, true_and]
  omega

theorem readInstr_at {i : ℕ} {x : LeanIsaInstruction} (h : At A i (CostMachine.encode x)) :
    readInstr A i = some (x, i + (CostMachine.encode x).length) := by
  cases x with
  | xor x y z =>
    change At A i (0 :: CostMachine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    simp only [readInstr, h.1, readK3_at h.2]
    rfl
  | mulNative x y z =>
    change At A i (1 :: CostMachine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    simp only [readInstr, h.1, readK3_at h.2]
    rfl
  | setConstant o c =>
    change At A i (2 :: (CostMachine.encode o ++ CostMachine.encode c)) at h
    rw [At.cons, At.append, len_k] at h
    simp only [readInstr, h.1, readK_at h.2.1, len_k, readE_at h.2.2]
    cursor_eq
  | deref x y z m =>
    change At A i (3 :: (CostMachine.encode (((x, y), z) : (K × K) × K) ++ CostMachine.encode m)) at h
    rw [At.cons, At.append] at h
    simp only [readInstr, h.1, readK3_at h.2.1, readDeref_at h.2.2]
    cursor_eq
  | jump x y z =>
    change At A i (4 :: CostMachine.encode (((x, y), z) : (K × K) × K)) at h
    rw [At.cons] at h
    simp only [readInstr, h.1, readK3_at h.2]
    rfl
  | keccak om r b t o imm f =>
    change At A i (5 :: (CostMachine.encode om ++ (CostMachine.encode r ++ (CostMachine.encode b ++
      (CostMachine.encode t ++ (CostMachine.encode o ++ (CostMachine.encode imm ++
        CostMachine.encode f))))))) at h
    rw [At.cons] at h
    simp only [readInstr, h.1, readKeccak_at h.2]
    cursor_eq

theorem readInstrs_at {l : List LeanIsaInstruction} {i : ℕ}
    (h : At A i (l.flatMap CostMachine.encode)) :
    readInstrs A l.length i = some (l, i + (l.flatMap CostMachine.encode).length) :=
  many_at _ _ (fun _ ↦ rfl)
    (fun n _ _ j hx ↦ by rw [readInstrs, hx]; dsimp only; cases readInstrs A n j <;> rfl)
    (fun _ _ h ↦ readInstr_at h) l i h

theorem readProgram_at {i : ℕ} {p : LeanIsaProgram} (h : At A i (CostMachine.encode p)) :
    readProgram A i = some (p, i + (CostMachine.encode p).length) := by
  obtain ⟨n, hn, f⟩ := p
  change At A i (n :: (List.ofFn f).flatMap CostMachine.encode) at h
  rw [At.cons] at h
  have hr := readInstrs_at h.2
  rw [List.length_ofFn] at hr
  simp only [readProgram, h.1, hn, dite_true, hr, List.size_toArray, List.length_ofFn,
    vector_get_ofFn]
  change _ = some (_, i + (n :: (List.ofFn f).flatMap CostMachine.encode).length)
  simp only [List.length_cons]
  congr 2
  omega

theorem readQuery_at {i : ℕ} {q : PermutationQuery KeccakState × KeccakState}
    (h : At A i (CostMachine.encode q)) :
    readQuery A i = some (q, i + (CostMachine.encode q).length) := by
  obtain ⟨q, y⟩ := q
  cases q with
  | forward x =>
    change At A i ((0 :: CostMachine.encode x) ++ CostMachine.encode y) at h
    simp only [At.append, At.cons, List.length_cons, len_state, Nat.reduceAdd] at h
    simp only [readQuery, h.1.1, readState_at h.1.2, len_state, Nat.add_assoc, Nat.reduceAdd,
      readState_at h.2]
    cursor_eq
  | inverse x =>
    change At A i ((1 :: CostMachine.encode x) ++ CostMachine.encode y) at h
    simp only [At.append, At.cons, List.length_cons, len_state, Nat.reduceAdd] at h
    simp only [readQuery, h.1.1, readState_at h.1.2, len_state, Nat.add_assoc, Nat.reduceAdd,
      readState_at h.2]
    cursor_eq

theorem readQueries_at {l : List (PermutationQuery KeccakState × KeccakState)} {i : ℕ}
    (h : At A i (l.flatMap CostMachine.encode)) :
    readQueries A l.length i = some (l, i + (l.flatMap CostMachine.encode).length) :=
  many_at _ _ (fun _ ↦ rfl)
    (fun n _ _ j hx ↦ by rw [readQueries, hx]; dsimp only; cases readQueries A n j <;> rfl)
    (fun _ _ h ↦ readQuery_at h) l i h

theorem readBytes_at {l : List UInt8} {i : ℕ} (h : At A i (l.flatMap CostMachine.encode)) :
    readBytes A l.length i = some (l, i + (l.flatMap CostMachine.encode).length) :=
  many_at (fun i ↦ (A[i]?).map fun x ↦ (UInt8.ofNat x, i + 1)) _ (fun _ ↦ rfl)
    (fun n i _ j hx ↦ by
      rw [readBytes]
      cases hA : A[i]? with
      | none => simp [hA] at hx
      | some x =>
        simp only [hA, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        cases readBytes A n (i + 1) <;> rfl)
    (fun x i h ↦ by
      change At A i [x.toNat] at h
      simp only [get_at h, Option.map_some, UInt8.ofNat_toNat]
      rfl) l i h

theorem readProof_at {i : ℕ} {π : Proof} (h : At A i (CostMachine.encode π)) :
    readProof A i = some (π, i + (CostMachine.encode π).length) := by
  change At A i (π.length :: π.flatMap CostMachine.encode) at h
  rw [At.cons] at h
  simp only [readProof, h.1, readBytes_at h.2]
  change _ = some (_, i + (π.length :: π.flatMap CostMachine.encode).length)
  simp only [List.length_cons]
  congr 2
  omega

/-- **The extractor's input reads back.** -/
theorem readExtractorInput_encode (prog : LeanIsaProgram) (input : PublicInput)
    (T : OracleQueryLog) (π : Proof) :
    readExtractorInput (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray =
      some (prog, input, permutationQueriesVcv T, π) := by
  have h := at_whole (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π)
  change At _ 0 (CostMachine.encode prog ++ CostMachine.encode input.lanes ++
    ((permutationQueriesVcv T).length :: (permutationQueriesVcv T).flatMap CostMachine.encode) ++
    CostMachine.encode π) at h
  simp only [At.append, At.cons, Nat.zero_add, List.length_append, List.length_cons,
    len_k4] at h
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, h4⟩ := h
  simp only [readExtractorInput, readProgram_at h0, Nat.zero_add, readK4_at h1, len_k4, h2,
    readQueries_at h3]
  rw [show ∀ a b : ℕ, a + 4 + 1 + b = a + 4 + (b + 1) from fun _ _ ↦ by omega, readProof_at h4]

theorem readRow_at {i : ℕ} {x : Registers K × Vector UInt8 18} (h : At A i (CostMachine.encode x)) :
    readRow A i = some (x, i + (CostMachine.encode x).length) := by
  obtain ⟨⟨pc, fp⟩, v⟩ := x
  change At A i ((CostMachine.encode pc ++ CostMachine.encode fp) ++ CostMachine.encode v) at h
  rw [CostMachine.encode_vector] at h
  simp only [At.append, List.length_append, len_k, Nat.reduceAdd] at h
  have hr := readBytes_at h.2
  rw [Vector.length_toList] at hr
  simp only [readRow, readK_at h.1.1, len_k, readK_at h.1.2, Nat.add_assoc, Nat.reduceAdd, hr,
    List.size_toArray, Vector.length_toList, dite_true]
  change _ = some (_, i + ((CostMachine.encode pc ++ CostMachine.encode fp) ++
    CostMachine.encode v).length)
  rw [CostMachine.encode_vector]
  simp only [List.length_append, len_k, Option.some.injEq, Prod.mk.injEq]
  exact ⟨⟨trivial, rfl⟩, trivial⟩

theorem readRows_at {l : List (Registers K × Vector UInt8 18)} {i : ℕ}
    (h : At A i (l.flatMap CostMachine.encode)) :
    readRows A l.length i = some (l, i + (l.flatMap CostMachine.encode).length) :=
  many_at _ _ (fun _ ↦ rfl)
    (fun n _ _ j hx ↦ by rw [readRows, hx]; dsimp only; cases readRows A n j <;> rfl)
    (fun _ _ h ↦ readRow_at h) l i h

/-- An execution's encoding, its parts. -/
theorem encode_execution {prog : LeanIsaProgram} (t : Execution prog) :
    CostMachine.encode t = (t.logMemorySize :: CostMachine.encode t.memory) ++
      (t.stepCount :: t.keccakFree.length :: t.keccakFree.flatMap CostMachine.encode) := by
  change (([t.logMemorySize] ++ CostMachine.encode t.memory) ++ [t.stepCount]) ++
    (t.keccakFree.length :: t.keccakFree.flatMap CostMachine.encode) = _
  simp

theorem readExecution_at {prog : LeanIsaProgram} {i : ℕ} {t : Execution prog}
    (h : At A i (CostMachine.encode t)) :
    readExecution prog A i = some (t, i + (CostMachine.encode t).length) := by
  obtain ⟨κ, m, st, rows⟩ := t
  rw [encode_execution] at h ⊢
  simp only [At.append, At.cons, List.length_cons] at h
  obtain ⟨⟨h0, h1⟩, h2, h3, h4⟩ := h
  have h2' : A[i + 1 + (CostMachine.encode m).length]? = some st := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2
  have h3' : A[i + 1 + (CostMachine.encode m).length + 1]? = some rows.length := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h3
  have h4' : At A (i + 1 + (CostMachine.encode m).length + 2)
      (rows.flatMap CostMachine.encode) := by
    have h4' : At A (i + 1 + (CostMachine.encode m).length + 1 + 1)
        (rows.flatMap CostMachine.encode) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h4
    exact h4'
  simp only [readExecution, h0, readMemory_at h1, h2', h3', readRows_at h4', List.length_append,
    List.length_cons, Option.some.injEq, Prod.mk.injEq, true_and]
  omega

/-- The decoder's input: the program's encoding, then the execution's. -/
theorem encodeGuestWitnessDecoderInput_eq (prog : LeanIsaProgram) (t : Execution prog) :
    CostMachine.encodeGuestWitnessDecoderInput prog t =
      CostMachine.encode prog ++ CostMachine.encode t := by
  change _ = _ ++ (CostMachine.encode t.logMemorySize ++ CostMachine.encode t.memory ++
    CostMachine.encode t.stepCount ++ CostMachine.encode t.keccakFree)
  simp only [CostMachine.encodeGuestWitnessDecoderInput, List.append_assoc]

/-- **The decoder's input reads back.** -/
theorem readDecoderInput_encode (prog : LeanIsaProgram) (t : Execution prog) :
    readDecoderInput (CostMachine.encodeGuestWitnessDecoderInput prog t).toArray =
      some ⟨prog, t⟩ := by
  rw [encodeGuestWitnessDecoderInput_eq]
  have h := at_whole (CostMachine.encode prog ++ CostMachine.encode t)
  rw [At.append, Nat.zero_add] at h
  simp only [readDecoderInput, readProgram_at h.1, Nat.zero_add, readExecution_at h.2]

end

end LeanVM.Ram.Lang.Flat
