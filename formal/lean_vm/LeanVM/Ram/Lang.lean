module

public import Statement.LeanVmGuest
public import LeanVM.Ram.Lang.Shapes

/-!
# The compiler's language

The language `ram_compile` compiles Lean definitions to (`Ram/Compiler.lean`): a functional language
with constructors, arrays and closures. `Ram.compile` compiles its programs to the statement's
machine, a RAM, whose runs are their semantics (`Ram/Runs.lean`).
-/

namespace LeanVM.Ram.Lang

@[expose] public section

/-- The machine's values. -/
inductive MachineValue where
  /-- A natural number, of any size. -/
  | nat (n : ℕ)
  /-- A constructor: its tag and its fields. -/
  | constructor (tag : ℕ) (fields : List MachineValue)
  /-- An array. -/
  | array (entries : Array MachineValue)
  /-- A closure: function `functionIndex` with its first arguments. -/
  | closure (functionIndex : ℕ) (capturedArguments : List MachineValue)
  deriving Inhabited, BEq, Repr

/-- `false` and `true`: the constructors of tags `0` and `1`. -/
def MachineValue.ofBool (b : Bool) : MachineValue := .constructor (if b then 1 else 0) []

/-- A list: `nil` the constructor of tag `0`, `cons` of tag `1`. -/
def MachineValue.ofList : List MachineValue → MachineValue
  | [] => .constructor 0 []
  | x :: xs => .constructor 1 [x, MachineValue.ofList xs]

/-- The elements of a list value. -/
def MachineValue.toList? : MachineValue → Option (List MachineValue)
  | .constructor 0 [] => some []
  | .constructor 1 [x, xs] => (MachineValue.toList? xs).map (x :: ·)
  | _ => none

/-- A number's 64-bit limbs, the statement's `CostMachine.limbs`, under the name the cost proofs use. -/
abbrev limbCount (n : ℕ) : ℕ := CostMachine.limbs n

/-- A word-sized number is one limb. -/
theorem limbs_of_lt {n : ℕ} (h : n < 2 ^ 64) : limbCount n = 1 := by
  unfold limbCount CostMachine.limbs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · have := (Nat.log2_lt (Nat.pos_iff_ne_zero.1 hn)).2 h
    omega

theorem one_le_limbs (n : ℕ) : 1 ≤ limbCount n := by unfold limbCount CostMachine.limbs; omega

/-- At most `L` limbs: below `2^(64 L)`. -/
theorem limbs_le_iff {n L : ℕ} (hL : 1 ≤ L) : limbCount n ≤ L ↔ n < 2 ^ (64 * L) := by
  unfold limbCount CostMachine.limbs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.log2_zero, Nat.zero_div, Nat.zero_add, hL, Nat.two_pow_pos]
  · rw [← Nat.log2_lt (Nat.pos_iff_ne_zero.1 hn)]; omega

theorem lt_two_pow_limbs (n : ℕ) : n < 2 ^ (64 * limbCount n) :=
  (limbs_le_iff (one_le_limbs n)).1 le_rfl

theorem limbs_mono {a b : ℕ} (h : a ≤ b) : limbCount a ≤ limbCount b :=
  (limbs_le_iff (one_le_limbs b)).2 (Nat.lt_of_le_of_lt h (lt_two_pow_limbs b))

/-- Two limbs: from `2^64` to below `2^128`. -/
theorem limbs_two {n : ℕ} (h : 2 ^ 64 ≤ n) (h' : n < 2 ^ 128) : limbCount n = 2 := by
  have h2 := (limbs_le_iff (n := n) (L := 2) (by omega)).2 h'
  have h1 : ¬ limbCount n ≤ 1 := fun e ↦ absurd ((limbs_le_iff (L := 1) le_rfl).1 e) (by omega)
  omega

theorem limbs_le_max_left {r a : ℕ} {b : ℕ} (h : r ≤ a) :
    limbCount r ≤ max (limbCount a) (limbCount b) :=
  Nat.le_trans (limbs_mono h) (Nat.le_max_left _ _)

theorem limbs_le_mul_left {r a : ℕ} {b : ℕ} (h : r ≤ a) : limbCount r ≤ limbCount a * limbCount b :=
  Nat.le_trans (limbs_mono h) (Nat.le_mul_of_pos_right _ (one_le_limbs b))

theorem limbs_or_le (a b : ℕ) : limbCount (a ||| b) ≤ max (limbCount a) (limbCount b) := by
  have hL : 1 ≤ max (limbCount a) (limbCount b) := Nat.le_trans (one_le_limbs a) (Nat.le_max_left _ _)
  refine (limbs_le_iff hL).2 (Nat.or_lt_two_pow ?_ ?_)
  · exact Nat.lt_of_lt_of_le (lt_two_pow_limbs a)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)))
  · exact Nat.lt_of_lt_of_le (lt_two_pow_limbs b)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)))

theorem limbs_xor_le (a b : ℕ) : limbCount (a ^^^ b) ≤ max (limbCount a) (limbCount b) := by
  have hL : 1 ≤ max (limbCount a) (limbCount b) := Nat.le_trans (one_le_limbs a) (Nat.le_max_left _ _)
  refine (limbs_le_iff hL).2 (Nat.xor_lt_two_pow ?_ ?_)
  · exact Nat.lt_of_lt_of_le (lt_two_pow_limbs a)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)))
  · exact Nat.lt_of_lt_of_le (lt_two_pow_limbs b)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)))

theorem max_limbs_one (n : ℕ) : max (limbCount n) 1 = limbCount n := Nat.max_eq_left (one_le_limbs n)

theorem max_one_limbs (n : ℕ) : max 1 (limbCount n) = limbCount n := Nat.max_eq_right (one_le_limbs n)

/-- The primitive operations, on natural numbers and arrays. -/
inductive PrimitiveOperation where
  /-- `and`, `or`, `xor`, the shifts, `+`, truncated `−`, `=`, `<`. -/
  | bitwiseAnd | bitwiseOr | bitwiseXor | shiftLeft | shiftRight | add | truncatedSubtract
  | equal | lessThan
  /-- `·`, `/`, `%` (by `0`: `0` and `a`, as Lean's), the carry-less product (the product of
  `a` and `b` read as polynomials over `GF(2)`: `carryless`, whose loop runs once per
  bit of `b`, its fuel). -/
  | multiply | divide | modulo | carrylessMultiply
  /-- An array's size; its entry `i` or a default. -/
  | arraySize | arrayGet
  /-- A copy with entry `i` set (unchanged out of bounds), with one entry appended. -/
  | arraySet | arrayPush
  /-- An array from a list; a list from an array; two arrays appended; entries `[i, j)`; `n`
  copies of a value. -/
  | arrayOfList | arrayToList | arrayAppend | arrayExtract | arrayReplicate
  /-- The dictionary's value at a key; the dictionary with a key set (`Ram/Dict.lean`): the
  memory above the heap, only on the RAM (`Ram/Runs.lean`; `apply` has no value for them). -/
  | dictGet | dictSet
  deriving DecidableEq, Repr

/-- The language's terms. -/
inductive Term where
  /-- The value at position `position` of the environment. -/
  | position (position : ℕ)
  /-- A literal value (part of the program). -/
  | literal (value : MachineValue)
  /-- A primitive operation on the values of the terms. -/
  | primitive (operation : PrimitiveOperation) (args : List Term)
  /-- A constructor of the values of the terms. -/
  | constructor (tag : ℕ) (args : List Term)
  /-- Field `fieldIndex` of a constructor. -/
  | field (fieldIndex : ℕ) (term : Term)
  /-- A `match`: `term`'s value is a constructor of tag `k` with `arities[k]` fields; run
  alternative `k`, its fields at positions `0, 1, …` and the environment after them. -/
  | case (term : Term) (alternatives : List Term) (arities : List ℕ)
  /-- The body with the value of `term` in front of the environment. -/
  | letIn (term body : Term)
  /-- A call of function `functionIndex` on the values of the terms. -/
  | call (functionIndex : ℕ) (args : List Term)
  /-- A closure of function `functionIndex` with the values of the terms as its first arguments. -/
  | closure (functionIndex : ℕ) (args : List Term)
  /-- A closure applied to the values of the terms. -/
  | applyClosure (term : Term) (args : List Term)
  deriving Inhabited

/-- A program: the function bodies; function `0` is the entry. -/
abbrev MachineProgram := Array Term

/-! ## Size

A tag, a position, a field index, a function index and a `case`'s arities count one with their
node, whatever their number: the machine only looks them up (in the environment, the fields, a
`case`'s alternatives, the program) or compares a tag with a constant (`nil`, `cons`); no
primitive reads one as a number. -/

mutual

/-- A value's size: one per constructor, array and closure, and a natural number's limbs. -/
def MachineValue.size : MachineValue → ℕ
  | .nat n => limbCount n
  | .constructor _ fs => MachineValue.sizeList fs + 1
  | .array xs => MachineValue.sizeList xs.toList + 1
  | .closure _ us => MachineValue.sizeList us + 1

/-- The sizes of the values. -/
def MachineValue.sizeList : List MachineValue → ℕ
  | [] => 0
  | v :: vs => v.size + MachineValue.sizeList vs

end

mutual

/-- A term's size: one per node, and literals by their size. -/
def Term.size : Term → ℕ
  | .position _ => 1
  | .literal v => v.size + 1
  | .primitive _ ts | .constructor _ ts | .call _ ts | .closure _ ts => Term.sizeList ts + 1
  | .field _ t => t.size + 1
  | .case t alts _ => t.size + Term.sizeList alts + 1
  | .letIn t b => t.size + b.size + 1
  | .applyClosure t ts => t.size + Term.sizeList ts + 1

/-- The sizes of the terms. -/
def Term.sizeList : List Term → ℕ
  | [] => 0
  | t :: ts => t.size + Term.sizeList ts

end

/-- A program's size: the sizes of its bodies. -/
def MachineProgram.size (program : MachineProgram) : ℕ := (program.toList.map Term.size).sum

/-! ## Programs from lists of bodies -/

/-- The program holds the bodies `l` at their indices. -/
def Includes (P : MachineProgram) (l : List (ℕ × Term)) : Prop := ∀ p ∈ l, P[p.1]? = some p.2

theorem Includes.get {P : MachineProgram} {l : List (ℕ × Term)} (h : Includes P l) {i : ℕ} {b : Term}
    (hm : (i, b) ∈ l) : P[i]? = some b := h _ hm

theorem Includes.mono {P : MachineProgram} {l l' : List (ℕ × Term)} (h : Includes P l)
    (hl : ∀ p ∈ l', p ∈ l) : Includes P l' := fun p hp ↦ h p (hl p hp)

theorem Includes.ofForall {P : MachineProgram} {l l' : List (ℕ × Term)} (h : Includes P l)
    (hl : List.Forall (· ∈ l) l') : Includes P l' :=
  h.mono fun _ hp ↦ List.forall_iff_forall_mem.1 hl _ hp

/-- `Includes` of a sublist (the dependency lists are sorted by index: a callee's is a sublist of
its caller's, proved by constructors alone). -/
theorem Includes.ofSublist {P : MachineProgram} {l l' : List (ℕ × Term)} (h : Includes P l)
    (hs : List.Sublist l' l) : Includes P l' :=
  h.mono fun _ hp ↦ hs.subset hp

/-- The program holding the bodies `l` at their indices (the last body given an index wins), the
other entries a literal `0`. -/
def MachineProgram.ofList (l : List (ℕ × Term)) : MachineProgram :=
  let n := (l.map (·.1)).foldr max 0 + 1
  l.foldl (fun P p ↦ P.setIfInBounds p.1 p.2) (Array.replicate n (.literal (.nat 0)))

theorem getElem?_foldl_set_of_not_mem (l : List (ℕ × Term)) (A : MachineProgram) {i : ℕ}
    (hi : i ∉ l.map (·.1)) :
    (l.foldl (fun P p ↦ P.setIfInBounds p.1 p.2) A)[i]? = A[i]? := by
  induction l generalizing A with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hi
    rw [List.foldl_cons, ih _ hi.2, Array.getElem?_setIfInBounds_ne (Ne.symm hi.1)]

theorem getElem?_foldl_set (l : List (ℕ × Term)) (hl : (l.map (·.1)).Nodup) :
    ∀ (A : MachineProgram), (∀ p ∈ l, p.1 < Array.size A) → ∀ p ∈ l,
      (l.foldl (fun P p ↦ P.setIfInBounds p.1 p.2) A)[p.1]? = some p.2 := by
  induction l with
  | nil => intro A _ p hp; simp at hp
  | cons q l ih =>
    intro A hA p hp
    simp only [List.map_cons, List.nodup_cons] at hl
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [getElem?_foldl_set_of_not_mem l _ hl.1,
        Array.getElem?_setIfInBounds_self_of_lt (hA _ List.mem_cons_self)]
    · exact ih hl.2 _ (fun r hr ↦ by
        rw [Array.size_setIfInBounds]; exact hA r (List.mem_cons_of_mem _ hr)) p hp

theorem lt_foldr_max_succ {l : List ℕ} {i : ℕ} (h : i ∈ l) : i < l.foldr max 0 + 1 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp only [List.foldr_cons]; omega
    · have := ih h; simp only [List.foldr_cons]; omega

/-- **A program built from distinct indices holds its bodies.** -/
theorem includes_ofList (l : List (ℕ × Term)) (hl : (l.map (·.1)).Nodup) :
    Includes (MachineProgram.ofList l) l := by
  intro p hp
  refine getElem?_foldl_set l hl _ (fun r hr ↦ ?_) p hp
  rw [Array.size_replicate]
  exact lt_foldr_max_succ (List.mem_map_of_mem hr)

/-! ## The encoding -/

/-- A machine encoding of `α`. -/
class MachineEncoding (α : Type) where
  /-- The value of `a`. -/
  encodeValue : α → MachineValue

export MachineEncoding (encodeValue)

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile

instance : MachineEncoding UInt64 := ⟨fun x ↦ .nat x.toNat⟩
instance : MachineEncoding ℕ := ⟨.nat⟩
instance {n : ℕ} : MachineEncoding (Fin n) := ⟨fun i ↦ .nat i.val⟩
instance : MachineEncoding Bool := ⟨MachineValue.ofBool⟩
/-- A bit vector: its number. -/
instance {w : ℕ} : MachineEncoding (BitVec w) := ⟨fun v ↦ .nat v.toNat⟩
instance : MachineEncoding K := ⟨fun a ↦ .nat a.lane.toNat⟩
instance : MachineEncoding E :=
  ⟨fun x ↦ .constructor 0 [encodeValue (x.limb 0), encodeValue (x.limb 1)]⟩

instance {α : Type} [MachineEncoding α] : MachineEncoding (List α) :=
  ⟨fun l ↦ .ofList (l.map encodeValue)⟩

instance {α β : Type} [MachineEncoding α] [MachineEncoding β] : MachineEncoding (α × β) :=
  ⟨fun p ↦ .constructor 0 [encodeValue p.1, encodeValue p.2]⟩

/-- An option: `none` the constructor of tag `0`, `some a` of tag `1`. -/
instance {α : Type} [MachineEncoding α] : MachineEncoding (Option α) where
  encodeValue | none => .constructor 0 [] | some a => .constructor 1 [encodeValue a]

instance {α : Type} [MachineEncoding α] {n : ℕ} : MachineEncoding (Vector α n) :=
  ⟨fun v ↦ .array (v.toArray.map encodeValue)⟩

/-- A digest, by its constructor: its four lanes. -/
instance : MachineEncoding EthLib.Cryptography.Hash.Keccak.Lanes4 :=
  ⟨fun d ↦ .constructor 0 [encodeValue d.w0, encodeValue d.w1, encodeValue d.w2, encodeValue d.w3]⟩

/-- A Keccak state, as the array of its `25` lanes. -/
instance : MachineEncoding EthLib.Cryptography.Hash.Keccak.State :=
  ⟨fun s ↦ encodeValue (Vector.ofFn s.get)⟩

/-- A Keccak state's lanes as a vector, which has the state's encoding (`Rule.lanesVector`). -/
def lanesVector (s : EthLib.Cryptography.Hash.Keccak.State) : Vector UInt64 25 :=
  Vector.ofFn s.get

/-- The Keccak state of `25` lanes, which has the vector's encoding (`Rule.ofLanesVector`). -/
def ofLanesVector (v : Vector UInt64 25) : EthLib.Cryptography.Hash.Keccak.State :=
  EthLib.Cryptography.Hash.Keccak.State.ofFn v.get

/-- A function of a finite domain, as the array of its values. -/
def encodeFiniteFunction {α : Type} [MachineEncoding α] {n : ℕ} (f : Fin n → α) : MachineValue :=
  .array (Array.ofFn fun i ↦ encodeValue (f i))

/-- A function of a finite domain: the array of its values. -/
instance {α : Type} [MachineEncoding α] {n : ℕ} : MachineEncoding (Fin n → α) :=
  ⟨encodeFiniteFunction⟩

instance {S T : Type} [MachineEncoding S] [MachineEncoding T] : MachineEncoding (S ⊕ T) where
  encodeValue
    | .inl x => .constructor 0 [encodeValue x]
    | .inr y => .constructor 1 [encodeValue y]

instance : MachineEncoding PublicInput := ⟨fun p ↦ .constructor 0 [encodeFiniteFunction p.lanes]⟩

instance : MachineEncoding DerefMode where
  encodeValue | .cell => .constructor 0 [] | .pc => .constructor 1 [] | .fp => .constructor 2 []

instance : MachineEncoding KeccakOutputCells where
  encodeValue | .one => .constructor 0 [] | .two => .constructor 1 [] | .all => .constructor 2 []

instance : MachineEncoding LeanIsaInstruction where
  encodeValue
    | .xor a b c => .constructor 0 [encodeValue a, encodeValue b, encodeValue c]
    | .mulNative a b c => .constructor 1 [encodeValue a, encodeValue b, encodeValue c]
    | .setConstant o k => .constructor 2 [encodeValue o, encodeValue k]
    | .deref a b c m => .constructor 3 [encodeValue a, encodeValue b, encodeValue c, encodeValue m]
    | .jump c d f => .constructor 4 [encodeValue c, encodeValue d, encodeValue f]
    | .keccak om t b c o i j n =>
      .constructor 5 [encodeFiniteFunction om, encodeValue t, encodeValue b, encodeValue c,
        encodeValue o, encodeValue i, encodeValue j, encodeValue n]

instance : MachineEncoding Semantics.LeanIsaProgram :=
  ⟨fun p ↦ .constructor 0 [encodeValue p.logSize, encodeFiniteFunction p.instructions]⟩

instance : MachineEncoding Opening := ⟨fun o ↦ .constructor 0 [encodeValue o.leafIndex,
    encodeValue o.leaf, encodeValue o.path]⟩

instance : MachineEncoding Proof :=
  ⟨fun π ↦ .constructor 0 [encodeValue π.stream, encodeValue π.openings]⟩

instance {program : Semantics.LeanIsaProgram} : MachineEncoding (Execution program) :=
  ⟨fun execution ↦ .constructor 0 [encodeValue execution.logMemorySize,
    encodeFiniteFunction execution.memory, encodeValue execution.stepCount]⟩

/-- **The extractor's input**: the program, the public input, the transcript's permutation
queries, the proof. -/
def encodeLeanVmKnowledgeExtractorInput (program : Semantics.LeanIsaProgram) (input : PublicInput)
    (transcript : OracleQueryLog) (proof : Proof) : MachineValue :=
  .constructor 0 [encodeValue program, encodeValue input,
    encodeValue (permutationQueries transcript), encodeValue proof]

end

end LeanVM.Ram.Lang

namespace LeanVM.Ram.Lang

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node Common

@[expose] public section

/-! ### The encodings of a decoding: a constructor of tag `0` for each structure, its fields in
order, except two lanes, bytes and a 32-bit word, each one number -/

/-- Two lanes (a leanXMSS digest, parameter or randomizer): the number `lo + 2^64 · hi`. -/
instance : MachineEncoding EthLib.Cryptography.Hash.Keccak.Lanes2 := ⟨fun w ↦ .nat (lanes2Nat w)⟩

/-- Bytes (a leanSPHINCS digest, `PK.seed` or randomizer): the number they encode, least significant
first. -/
instance (priority := high) {n : ℕ} : MachineEncoding (Vector UInt8 n) := ⟨fun v ↦ .nat (bytesNat v)⟩

/-- A 32-bit word (a leanXMSS leaf index, a leanSPHINCS counter): its number. -/
instance : MachineEncoding UInt32 := ⟨fun x ↦ .nat x.toNat⟩

instance : MachineEncoding EthLib.Cryptography.Xmss.PublicKey :=
  ⟨fun k ↦ .constructor 0 [encodeValue k.root, encodeValue k.publicParam]⟩

instance : MachineEncoding EthLib.Cryptography.Sphincs.PublicKey :=
  ⟨fun k ↦ .constructor 0 [encodeValue k.pkSeed, encodeValue k.root]⟩

instance : MachineEncoding EthLib.Cryptography.Xmss.LayerSignature :=
  ⟨fun σ ↦ .constructor 0 [encodeValue σ.randomizer, encodeValue σ.chainValues,
    encodeValue σ.path]⟩

instance : MachineEncoding EthLib.Cryptography.Xmss.Signature :=
  ⟨fun σ ↦ .constructor 0 [encodeValue σ.leafIndex, encodeValue σ.bottom, encodeValue σ.top]⟩

instance : MachineEncoding EthLib.Cryptography.Sphincs.TreeOpening :=
  ⟨fun o ↦ .constructor 0 [encodeValue o.secret, encodeValue o.path]⟩

instance (layer : EthLib.Cryptography.Sphincs.Layer) :
    MachineEncoding (EthLib.Cryptography.Sphincs.LayerSignature layer) :=
  ⟨fun σ ↦ .constructor 0 [encodeValue σ.counter, encodeValue σ.chainValues, encodeValue σ.path]⟩

instance : MachineEncoding EthLib.Cryptography.Sphincs.Signature :=
  ⟨fun σ ↦ .constructor 0 [encodeValue σ.randomizer, encodeValue σ.fors, encodeValue σ.bottom,
    encodeValue σ.middle, encodeValue σ.top]⟩

instance : MachineEncoding BytecodeClaim :=
  ⟨fun c ↦ .constructor 0 [encodeValue c.bytecodePoint, encodeValue c.bytecodeValue]⟩

instance : MachineEncoding DaClaim :=
  ⟨fun c ↦ .constructor 0 [encodeValue c.daRoot, encodeValue c.membershipChallenge]⟩

instance : MachineEncoding Da.MatrixWitness :=
  ⟨fun m ↦ .constructor 0 [encodeValue m.rows]⟩

instance : MachineEncoding NodeClaims :=
  ⟨fun c ↦ .constructor 0 [encodeValue c.xmss, encodeValue c.sphincs, encodeValue c.daDigest]⟩

instance : MachineEncoding NodeStatement :=
  ⟨fun s ↦ .constructor 0 [encodeValue s.claims, encodeValue s.deferredClaim]⟩

instance : MachineEncoding Child :=
  ⟨fun c ↦ .constructor 0 [encodeValue c.statement, encodeValue c.freshClaim, encodeValue c.proof]⟩

instance : MachineEncoding BatchingHints :=
  ⟨fun h ↦ .constructor 0 [encodeValue h.lambdaGrindNonce, encodeValue h.sumcheckMessages,
    encodeValue h.finalBytecodeValue]⟩

instance : MachineEncoding NodeWitness :=
  ⟨fun w ↦ .constructor 0 [encodeValue w.children, encodeValue w.xmssSignatures,
    encodeValue w.sphincsSignatures, encodeValue w.daMatrix, encodeValue w.batchingHints]⟩

instance : MachineEncoding Decoding :=
  ⟨fun decoding ↦ .constructor 0 [encodeValue decoding.seed, encodeValue decoding.statement,
    encodeValue decoding.witness]⟩

/-- **The decoder's input**: the program and its execution (the memory's log-size `κ`, its `2^κ`
words, the steps). -/
def encodeGuestWitnessDecoderInput (program : Semantics.LeanIsaProgram)
    (execution : Execution program) : MachineValue :=
  .constructor 0 [encodeValue program, encodeValue execution]

end

end LeanVM.Ram.Lang
