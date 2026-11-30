module

public import Statement.LeanVmGuest
public import LeanVM.Ram.Lang.Rewrite
import LeanVM.Parameters.Field
import LeanVM.Facts.Encode

/-!
# Parsers of the statement's flat encodings

`Parse α` reads an `α` from an array of numbers at a cursor and gives back the cursor after it;
`parse_encode`: it reads back what `Machine.encode` wrote, whatever surrounds it. Instances for
every type the extractor's and the decoder's inputs and the decoding encode;
`parseExtractorInput`, `parseDecoderInput` read whole inputs, and
`Machine.encode_decoding_injective` follows from the decoding's round trip.

The parsers are recursion on a count (`Parse.many`) and `match`es on numbers, options and pairs,
for `cost_compile`. They check only what a value's type needs (a `Fin n`'s bound, a program's
`logSize_le`); a tag past the last constructor's reads as the last's. A structure is read as the
left-nested tuple of its fields (`Parse.via`), whose encoding is the structure's.

The proofs read an encoding in place (`Parse.At A i l`: `l` sits in `A` at `i`), split along `++`
and `::` (`At.append`, `At.cons`).
-/

namespace LeanVM.Ram.Lang

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-- A parser of the statement's encoding of `α`, at a cursor: the value and the cursor after it. -/
class Parse (α : Type) [Machine.Encode α] where
  /-- The value at `i` and the cursor after it, if any. -/
  parse : Array ℕ → ℕ → Option (α × ℕ)
  /-- It reads back an encoding, whatever surrounds it. -/
  parse_encode : ∀ (x : α) (pre post : List ℕ),
    parse (pre ++ Machine.encode x ++ post).toArray pre.length =
      some (x, pre.length + (Machine.encode x).length)

namespace Parse

/-- A parse's result fed to the rest. -/
def bindP {α β : Type} (r : Option (α × ℕ)) (k : α → ℕ → Option (β × ℕ)) : Option (β × ℕ) :=
  match r with
  | some (x, j) => k x j
  | none => none

/-- A parse's value. -/
def value {α : Type} (r : Option (α × ℕ)) : Option α :=
  match r with
  | some (x, _) => some x
  | none => none

/-- The number at `i`. -/
def nat (a : Array ℕ) (i : ℕ) : Option (ℕ × ℕ) :=
  match a[i]? with
  | some n => some (n, i + 1)
  | none => none

/-- `n` values in a row. -/
def many {α : Type} [Machine.Encode α] [Parse α] (a : Array ℕ) : ℕ → ℕ → Option (List α × ℕ)
  | 0, i => some ([], i)
  | n + 1, i => bindP (parse a i) fun x j ↦ bindP (many a n j) fun xs k ↦ some (x :: xs, k)

/-- A `τ`, mapped by `g`. -/
def map {τ α : Type} [Machine.Encode τ] [Parse τ] (g : τ → α) (a : Array ℕ) (i : ℕ) :
    Option (α × ℕ) :=
  bindP (parse a i) fun y j ↦ some (g y, j)

/-- An `α` read as its view `f x : τ`, mapped back by `g` (`f` only fixes `τ`). -/
def via {α τ : Type} [Machine.Encode τ] [Parse τ] (_f : α → τ) (g : τ → α) :
    Array ℕ → ℕ → Option (α × ℕ) :=
  map g

/-! ### Encodings in place -/

/-- `l` sits in `A` at `i`. -/
def At (A : Array ℕ) (i : ℕ) (l : List ℕ) : Prop := i ≤ A.size ∧ ∃ t, A.toList.drop i = l ++ t

end Parse

end

public section

namespace Parse

theorem At.append {A : Array ℕ} {i : ℕ} {l₁ l₂ : List ℕ} :
    At A i (l₁ ++ l₂) ↔ At A i l₁ ∧ At A (i + l₁.length) l₂ := by
  constructor
  · rintro ⟨hi, t, ht⟩
    have hl := congrArg List.length ht
    simp only [List.length_drop, Array.length_toList, List.length_append] at hl
    refine ⟨⟨hi, l₂ ++ t, by rw [ht, List.append_assoc]⟩, by omega, t, ?_⟩
    rw [← List.drop_drop, ht, List.append_assoc, List.drop_left]
  · rintro ⟨⟨hi, s, hs⟩, -, t, ht⟩
    refine ⟨hi, t, ?_⟩
    rw [← List.drop_drop, hs, List.drop_left] at ht
    rw [hs, ht, List.append_assoc]

theorem At.cons {A : Array ℕ} {i n : ℕ} {l : List ℕ} :
    At A i (n :: l) ↔ A[i]? = some n ∧ At A (i + 1) l := by
  rw [show n :: l = [n] ++ l from rfl, At.append]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨-, t, ht⟩
    rw [← Array.getElem?_toList, ← Nat.add_zero i, ← List.getElem?_drop, ht]
    rfl
  · intro h
    have hi : i < A.size := by
      rcases Nat.lt_or_ge i A.size with h' | h'
      · exact h'
      · simp [Array.getElem?_eq_none h'] at h
    refine ⟨hi.le, A.toList.drop (i + 1), ?_⟩
    rw [← Array.getElem?_toList, List.getElem?_eq_getElem (by simpa using hi)] at h
    rw [List.drop_eq_getElem_cons (by simpa using hi), Option.some.inj h]
    rfl

/-- An encoding sits at the length of what precedes it. -/
theorem at_encode {α : Type} [Machine.Encode α] (x : α) (pre post : List ℕ) :
    At (pre ++ Machine.encode x ++ post).toArray pre.length (Machine.encode x) :=
  ⟨by simp, post, by simp⟩

/-- A whole encoding sits at `0`. -/
theorem at_whole (l : List ℕ) : At l.toArray 0 l := ⟨Nat.zero_le _, [], by simp⟩

/-- A parser that reads back every encoding in place reads it back whatever surrounds it. -/
theorem ofAt {α : Type} [Machine.Encode α] {p : Array ℕ → ℕ → Option (α × ℕ)}
    (h : ∀ x A i, At A i (Machine.encode x) → p A i = some (x, i + (Machine.encode x).length))
    (x : α) (pre post : List ℕ) :
    p (pre ++ Machine.encode x ++ post).toArray pre.length =
      some (x, pre.length + (Machine.encode x).length) :=
  h x _ _ (at_encode x pre post)

theorem parse_at {α : Type} [Machine.Encode α] [Parse α] {x : α} {A : Array ℕ} {i : ℕ}
    (h : At A i (Machine.encode x)) :
    parse A i = some (x, i + (Machine.encode x).length) := by
  obtain ⟨hi, t, ht⟩ := h
  have hA : A = (A.toList.take i ++ Machine.encode x ++ t).toArray := by
    rw [List.append_assoc, ← ht, List.take_append_drop, Array.toArray_toList]
  have hl : (A.toList.take i).length = i := by simp [hi]
  have := parse_encode x (A.toList.take i) t
  rw [← hA, hl] at this
  exact this

@[simp] theorem bindP_some {α β : Type} (x : α) (j : ℕ) (k : α → ℕ → Option (β × ℕ)) :
    bindP (some (x, j)) k = k x j := rfl

theorem nat_of {A : Array ℕ} {i n : ℕ} (h : A[i]? = some n) : nat A i = some (n, i + 1) := by
  simp [nat, h]

theorem nat_at {A : Array ℕ} {i n : ℕ} (h : At A i [n]) : nat A i = some (n, i + 1) :=
  nat_of (At.cons.1 h).1

theorem many_at {α : Type} [Machine.Encode α] [Parse α] {l : List α} {A : Array ℕ} {i : ℕ}
    (h : At A i (l.flatMap Machine.encode)) :
    many A l.length i = some (l, i + (l.flatMap Machine.encode).length) := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, At.append] at h
    simp only [many, List.length_cons, parse_at h.1, bindP_some, ih h.2, List.flatMap_cons,
      List.length_append, Nat.add_assoc]

theorem map_at {τ α : Type} [Machine.Encode τ] [Parse τ] (g : τ → α) {y : τ} {A : Array ℕ}
    {i : ℕ} (h : At A i (Machine.encode y)) :
    map g A i = some (g y, i + (Machine.encode y).length) := by
  simp [map, parse_at h]

/-- `via f g` reads back `α`'s encoding when `g` inverts `f` and `f` keeps the encoding. -/
theorem via_encode {α τ : Type} [Machine.Encode α] [Machine.Encode τ] [Parse τ] (f : α → τ)
    (g : τ → α) (hgf : ∀ x, g (f x) = x)
    (henc : ∀ x, Machine.encode x = Machine.encode (f x)) (x : α) (pre post : List ℕ) :
    via f g (pre ++ Machine.encode x ++ post).toArray pre.length =
      some (x, pre.length + (Machine.encode x).length) := by
  rw [henc, via, map_at g (at_encode (f x) pre post), hgf]

/-- An encoding's tag. -/
theorem tag_nat {α : Type} [Machine.Encode α] {x : α} {A : Array ℕ} {i t : ℕ} {l : List ℕ}
    (hx : Machine.encode x = t :: l) (h : At A i (Machine.encode x)) :
    nat A i = some (t, i + 1) := by
  rw [hx, At.cons] at h
  exact nat_of h.1

/-- A tag, then a view `y` of `x`. -/
theorem tag_map {τ α : Type} [Machine.Encode τ] [Parse τ] [Machine.Encode α] (g : τ → α)
    {x : α} (y : τ) {A : Array ℕ} {i t : ℕ} (hx : Machine.encode x = t :: Machine.encode y)
    (hg : g y = x) (h : At A i (Machine.encode x)) :
    map g A (i + 1) = some (x, i + (Machine.encode x).length) := by
  rw [hx, At.cons] at h
  rw [map_at g h.2, hg, hx, List.length_cons]
  congr 2
  omega

end Parse

end

open Parse

/-! ## Numbers and fields -/

@[expose] public section

instance : Parse ℕ where
  parse := nat
  parse_encode := ofAt fun _ _ _ h ↦ nat_at h

/-- A `UInt64`: its number, modulo `2^64`. -/
def parseUInt64 (a : Array ℕ) (i : ℕ) : Option (UInt64 × ℕ) :=
  bindP (nat a i) fun n j ↦ some (UInt64.ofNat n, j)

instance : Parse UInt64 where
  parse := parseUInt64
  parse_encode := ofAt fun x _ _ h ↦ by
    simp [parseUInt64, nat_at (n := x.toNat) h, Machine.encode]

/-- A `Fin n`: its number, below `n`. -/
def parseFin (n : ℕ) (a : Array ℕ) (i : ℕ) : Option (Fin n × ℕ) :=
  bindP (nat a i) fun k j ↦ if h : k < n then some (⟨k, h⟩, j) else none

instance {n : ℕ} : Parse (Fin n) where
  parse := parseFin n
  parse_encode := ofAt fun x _ _ h ↦ by
    simp [parseFin, nat_at (n := x.val) h, x.isLt, Machine.encode]

/-- A `Bool`: `0` is `false`, anything else `true`. -/
def parseBool (a : Array ℕ) (i : ℕ) : Option (Bool × ℕ) :=
  bindP (nat a i) fun k j ↦ some (!(k == 0), j)

instance : Parse Bool where
  parse := parseBool
  parse_encode := ofAt fun x _ _ h ↦ by
    cases x <;> simp [parseBool, nat_at h, Machine.encode]

/-- A bit vector: its number, modulo `2^w`. -/
def parseBitVec (w : ℕ) (a : Array ℕ) (i : ℕ) : Option (BitVec w × ℕ) :=
  bindP (nat a i) fun k j ↦ some (BitVec.ofNat w k, j)

instance {w : ℕ} : Parse (BitVec w) where
  parse := parseBitVec w
  parse_encode := ofAt fun x _ _ h ↦ by
    simp [parseBitVec, nat_at (n := x.toNat) h, Machine.encode]

/-- A `K` word: its lane, modulo `2^64`. -/
def parseK (a : Array ℕ) (i : ℕ) : Option (K × ℕ) :=
  bindP (nat a i) fun k j ↦ some (K.ofLane (UInt64.ofNat k), j)

instance : Parse K where
  parse := parseK
  parse_encode := ofAt fun x _ _ h ↦ by
    simp only [parseK, nat_at (n := x.lane.toNat) h, bindP_some, UInt64.ofNat_toNat]
    rfl

end

/-! ## Lists, pairs, options, vectors, functions of a finite domain -/

@[expose] public section

variable {α β : Type} [Machine.Encode α] [Parse α] [Machine.Encode β] [Parse β]

/-- A list: its length, then its elements. -/
def parseList (a : Array ℕ) (i : ℕ) : Option (List α × ℕ) :=
  bindP (nat a i) fun n j ↦ many a n j

instance : Parse (List α) where
  parse := parseList
  parse_encode := ofAt fun l A i h ↦ by
    change At A i (l.length :: l.flatMap Machine.encode) at h
    change _ = some (l, i + (l.length :: l.flatMap Machine.encode).length)
    rw [At.cons] at h
    simp only [parseList, nat_of h.1, bindP_some, many_at h.2, List.length_cons]
    congr 2
    omega

/-- A pair: its components. -/
def parsePair (a : Array ℕ) (i : ℕ) : Option ((α × β) × ℕ) :=
  bindP (parse a i) fun x j ↦ bindP (parse a j) fun y k ↦ some ((x, y), k)

instance : Parse (α × β) where
  parse := parsePair
  parse_encode := ofAt fun p A i h ↦ by
    change At A i (Machine.encode p.1 ++ Machine.encode p.2) at h
    change _ = some (p, i + (Machine.encode p.1 ++ Machine.encode p.2).length)
    rw [At.append] at h
    simp only [parsePair, parse_at h.1, parse_at h.2, bindP_some, List.length_append,
      Nat.add_assoc]

/-- An option: `0` is `none`, anything else `some` of what follows. -/
def parseOption (a : Array ℕ) (i : ℕ) : Option (Option α × ℕ) :=
  bindP (nat a i) fun t j ↦ match t with
    | 0 => some (none, j)
    | _ + 1 => map some a j

instance : Parse (Option α) where
  parse := parseOption
  parse_encode := ofAt fun o A i h ↦ by
    cases o with
    | none => simp [parseOption, nat_at (n := 0) h, Machine.encode]
    | some x =>
      simp only [parseOption, tag_nat (Machine.encode_some x) h, bindP_some]
      exact tag_map _ x (Machine.encode_some x) rfl h

/-- A vector of `n` values. -/
def parseVector (n : ℕ) (a : Array ℕ) (i : ℕ) : Option (Vector α n × ℕ) :=
  bindP (many a n i) fun xs j ↦
    if h : xs.length = n then some (⟨xs.toArray, by simpa using h⟩, j) else none

instance {n : ℕ} : Parse (Vector α n) where
  parse := parseVector n
  parse_encode := ofAt fun v A i h ↦ by
    rw [Machine.encode_vector] at h ⊢
    have hm := many_at h
    rw [Vector.length_toList] at hm
    simp only [parseVector, hm, bindP_some, Vector.length_toList, dite_true]
    congr

/-- A function of `Fin n`: the vector of its values. -/
def parseFn (n : ℕ) (a : Array ℕ) (i : ℕ) : Option ((Fin n → α) × ℕ) :=
  map (τ := Vector α n) Vector.get a i

instance {n : ℕ} : Parse (Fin n → α) where
  parse := parseFn n
  parse_encode := ofAt fun f A i h ↦ by
    have e : Machine.encode f = Machine.encode (Vector.ofFn f) := by
      rw [Machine.encode_fun, Machine.encode_vector, Vector.toList_ofFn]
    rw [e] at h ⊢
    simp only [parseFn, map_at _ h]
    congr 2
    funext k
    simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
    rfl

end

/-! ## `E`, the queries, the ISA, the proof -/

@[expose] public section

/-- An `E` word: its two limbs. -/
def parseE : Array ℕ → ℕ → Option (E × ℕ) :=
  via (fun x : E ↦ (x.limb 0, x.limb 1)) fun y ↦ E.ofLimbs y.1 y.2

end

public section

theorem parseE_encode (x : E) (pre post : List ℕ) :
    parseE (pre ++ Machine.encode x ++ post).toArray pre.length =
      some (x, pre.length + (Machine.encode x).length) :=
  via_encode (fun x : E ↦ (x.limb 0, x.limb 1)) (fun y ↦ E.ofLimbs y.1 y.2) ofLimbs_limb
    (fun _ ↦ rfl) x pre post

end

@[expose] public section

instance : Parse E where
  parse := parseE
  parse_encode := parseE_encode


/-- A permutation query: `0` forward, anything else inverse, then the state. -/
def parsePermutationQuery {S : Type} [Machine.Encode S] [Parse S] (a : Array ℕ) (i : ℕ) :
    Option (PermutationQuery S × ℕ) :=
  bindP (nat a i) fun t j ↦ match t with
    | 0 => map .forward a j
    | _ + 1 => map .inverse a j

instance {S : Type} [Machine.Encode S] [Parse S] : Parse (PermutationQuery S) where
  parse := parsePermutationQuery
  parse_encode := ofAt fun q A i h ↦ by
    cases q with
    | forward x =>
      simp only [parsePermutationQuery, tag_nat (t := 0) rfl h, bindP_some]
      exact tag_map _ x rfl rfl h
    | inverse x =>
      simp only [parsePermutationQuery, tag_nat (t := 1) rfl h, bindP_some]
      exact tag_map _ x rfl rfl h

/-- The public input: its lanes. -/
def parsePublicInput : Array ℕ → ℕ → Option (PublicInput × ℕ) :=
  via PublicInput.lanes PublicInput.mk

instance : Parse PublicInput where
  parse := parsePublicInput
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A `DEREF`'s mode: `0`, `1`, anything else. -/
def parseDerefMode (a : Array ℕ) (i : ℕ) : Option (DerefMode × ℕ) :=
  bindP (nat a i) fun t j ↦ match t with
    | 0 => some (.cell, j)
    | 1 => some (.pc, j)
    | _ + 2 => some (.fp, j)

instance : Parse DerefMode where
  parse := parseDerefMode
  parse_encode := ofAt fun m A i h ↦ by
    cases m
    · simp [parseDerefMode, nat_at (n := 0) h, Machine.encode]
    · simp [parseDerefMode, nat_at (n := 1) h, Machine.encode]
    · simp [parseDerefMode, nat_at (n := 2) h, Machine.encode]

/-- A `KECCAK`'s output cells: `0`, `1`, anything else. -/
def parseKeccakOutputCells (a : Array ℕ) (i : ℕ) : Option (KeccakOutputCells × ℕ) :=
  bindP (nat a i) fun t j ↦ match t with
    | 0 => some (.one, j)
    | 1 => some (.two, j)
    | _ + 2 => some (.all, j)

instance : Parse KeccakOutputCells where
  parse := parseKeccakOutputCells
  parse_encode := ofAt fun m A i h ↦ by
    cases m
    · simp [parseKeccakOutputCells, nat_at (n := 0) h, Machine.encode]
    · simp [parseKeccakOutputCells, nat_at (n := 1) h, Machine.encode]
    · simp [parseKeccakOutputCells, nat_at (n := 2) h, Machine.encode]

/-- An instruction: its tag (`0` to `4`, anything else `KECCAK`), then its operands. -/
def parseInstruction (a : Array ℕ) (i : ℕ) : Option (LeanIsaInstruction × ℕ) :=
  bindP (nat a i) fun t j ↦ match t with
    | 0 => map (τ := (K × K) × K) (fun y ↦ .xor y.1.1 y.1.2 y.2) a j
    | 1 => map (τ := (K × K) × K) (fun y ↦ .mulNative y.1.1 y.1.2 y.2) a j
    | 2 => map (τ := K × E) (fun y ↦ .setConstant y.1 y.2) a j
    | 3 => map (τ := ((K × K) × K) × DerefMode) (fun y ↦ .deref y.1.1.1 y.1.1.2 y.1.2 y.2) a j
    | 4 => map (τ := (K × K) × K) (fun y ↦ .jump y.1.1 y.1.2 y.2) a j
    | _ + 5 => map (τ := (((((((Fin 4 → K) × K) × K) × K) × K) × Bool) × Bool) ×
        KeccakOutputCells) (fun y ↦ .keccak y.1.1.1.1.1.1.1 y.1.1.1.1.1.1.2 y.1.1.1.1.1.2
          y.1.1.1.1.2 y.1.1.1.2 y.1.1.2 y.1.2 y.2) a j

instance : Parse LeanIsaInstruction where
  parse := parseInstruction
  parse_encode := ofAt fun ins A i h ↦ by
    cases ins with
    | xor x y z =>
      simp only [parseInstruction, tag_nat (t := 0) rfl h, bindP_some]
      exact tag_map (t := 0) _ ((x, y), z)
        (by simp only [Machine.encode_xor, Machine.encode_prod, List.append_assoc]) rfl h
    | mulNative x y z =>
      simp only [parseInstruction, tag_nat (t := 1) rfl h, bindP_some]
      exact tag_map (t := 1) _ ((x, y), z)
        (by simp only [Machine.encode_mulNative, Machine.encode_prod, List.append_assoc]) rfl h
    | setConstant o c =>
      simp only [parseInstruction, tag_nat (t := 2) rfl h, bindP_some]
      exact tag_map _ (o, c) rfl rfl h
    | deref x y z m =>
      simp only [parseInstruction, tag_nat (t := 3) rfl h, bindP_some]
      exact tag_map (t := 3) _ (((x, y), z), m)
        (by simp only [Machine.encode_deref, Machine.encode_prod, List.append_assoc]) rfl h
    | jump x y z =>
      simp only [parseInstruction, tag_nat (t := 4) rfl h, bindP_some]
      exact tag_map (t := 4) _ ((x, y), z)
        (by simp only [Machine.encode_jump, Machine.encode_prod, List.append_assoc]) rfl h
    | keccak om t b c o ii jj n =>
      simp only [parseInstruction, tag_nat (t := 5) rfl h, bindP_some]
      exact tag_map (t := 5) _ (((((((om, t), b), c), o), ii), jj), n)
        (by simp only [Machine.encode_keccak, Machine.encode_prod, List.append_assoc]) rfl h

/-- A program: its log-size, at most `maxLogBytecode` (otherwise `none`), then its
`2^logSize` instructions. -/
def parseProgram (a : Array ℕ) (i : ℕ) : Option (LeanIsaProgram × ℕ) :=
  bindP (nat a i) fun n j ↦
    if h : n ≤ maxLogBytecode then map (τ := Fin (2 ^ n) → LeanIsaInstruction) (⟨n, h, ·⟩) a j
    else none

instance : Parse LeanIsaProgram where
  parse := parseProgram
  parse_encode := ofAt fun ⟨n, hn, f⟩ A i h ↦ by
    simp only [parseProgram, tag_nat (t := n) rfl h, bindP_some, hn, dite_true]
    exact tag_map _ f rfl rfl h

/-- A Merkle opening: the leaf's index, the leaf, the path. -/
def parseOpening : Array ℕ → ℕ → Option (Opening × ℕ) :=
  via (fun o : Opening ↦ ((o.leafIndex, o.leaf), o.path)) fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse Opening where
  parse := parseOpening
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [Machine.encode_opening, Machine.encode_prod, List.append_assoc]

/-- A proof: the stream, the openings. -/
def parseProof : Array ℕ → ℕ → Option (Proof × ℕ) :=
  via (fun π : Proof ↦ (π.stream, π.openings)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse Proof where
  parse := parseProof
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- An execution: the memory's log-size `κ`, its `2^κ` words, the steps. -/
def parseExecution (prog : LeanIsaProgram) (a : Array ℕ) (i : ℕ) :
    Option (Execution prog × ℕ) :=
  bindP (nat a i) fun κ j ↦ bindP (parse (α := MemoryImage κ) a j) fun m k ↦
    bindP (nat a k) fun s l ↦ some (⟨κ, m, s⟩, l)

instance {prog : LeanIsaProgram} : Parse (Execution prog) where
  parse := parseExecution prog
  parse_encode := ofAt fun ⟨κ, m, s⟩ A i h ↦ by
    change At A i (κ :: (Machine.encode m ++ [s])) at h
    change _ = some (_, i + (κ :: (Machine.encode m ++ [s])).length)
    rw [At.cons, At.append] at h
    obtain ⟨h0, h1, h2⟩ := h
    simp only [parseExecution, nat_of h0, bindP_some, parse_at h1, nat_at h2, List.length_cons,
      List.length_append, List.length_nil]
    congr 2
    omega

end

/-! ## The decoding's types -/

@[expose] public section

/-- A leanXMSS public key: the root, the parameter. -/
def parseXmssPublicKey : Array ℕ → ℕ → Option (HashSig.PublicKey × ℕ) :=
  via (fun k : HashSig.PublicKey ↦ (k.root, k.parameter)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse HashSig.PublicKey where
  parse := parseXmssPublicKey
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A leanSPHINCS public key: the public seed, the root. -/
def parseSphincsPublicKey : Array ℕ → ℕ → Option (Sphincs.PublicKey × ℕ) :=
  via (fun k : Sphincs.PublicKey ↦ (k.publicSeed, k.root)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse Sphincs.PublicKey where
  parse := parseSphincsPublicKey
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A leanXMSS layer's signature: the randomizer, the chain values, the path. -/
def parseXmssLayerSignature : Array ℕ → ℕ → Option (LeanXmss.LayerSignature × ℕ) :=
  via (fun σ : LeanXmss.LayerSignature ↦ ((σ.randomizer, σ.chainValues), σ.authenticationPath))
    fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse LeanXmss.LayerSignature where
  parse := parseXmssLayerSignature
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [Machine.encode_xmssLayerSignature, Machine.encode_prod, List.append_assoc]

/-- A leanXMSS signature: the leaf's index, the layers. -/
def parseXmssSignature : Array ℕ → ℕ → Option (LeanXmss.Signature × ℕ) :=
  via (fun σ : LeanXmss.Signature ↦ (σ.leafIndex, σ.layers)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse LeanXmss.Signature where
  parse := parseXmssSignature
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A FORS tree's opening: the secret, the path. -/
def parseForsTreeOpening : Array ℕ → ℕ → Option (Sphincs.ForsTreeOpening × ℕ) :=
  via (fun o : Sphincs.ForsTreeOpening ↦ (o.secret, o.path)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse Sphincs.ForsTreeOpening where
  parse := parseForsTreeOpening
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A leanSPHINCS layer's signature: the counter, the chain values, the path. -/
def parseSphincsLayerSignature (layer : Sphincs.Layer) :
    Array ℕ → ℕ → Option (Sphincs.LayerSignature layer × ℕ) :=
  via (fun σ : Sphincs.LayerSignature layer ↦
      ((σ.counter, σ.chainValues), σ.authenticationPath)) fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance (layer : Sphincs.Layer) : Parse (Sphincs.LayerSignature layer) where
  parse := parseSphincsLayerSignature layer
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [Machine.encode_sphincsLayerSignature, Machine.encode_prod, List.append_assoc]

/-- A leanSPHINCS signature: the randomizer, the FORS openings, the three layers bottom first. -/
def parseSphincsSignature : Array ℕ → ℕ → Option (Sphincs.Signature × ℕ) :=
  via (fun σ : Sphincs.Signature ↦
      ((((σ.randomizer, σ.forsOpening), σ.layers 0), σ.layers 1), σ.layers 2))
    fun y ↦ ⟨y.1.1.1.1, y.1.1.1.2, Ram.Lang.depFin3 (β := Sphincs.LayerSignature) y.1.1.2 y.1.2 y.2⟩

instance : Parse Sphincs.Signature where
  parse := parseSphincsSignature
  parse_encode := via_encode _ _
    (fun σ ↦ by
      obtain ⟨r, f, l⟩ := σ
      congr 1
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl)
    fun σ ↦ by
      show _ ++ _ ++ (List.ofFn fun layer ↦ Machine.encode (σ.layers layer)).flatten =
        Machine.encode σ.randomizer ++ Machine.encode σ.forsOpening ++
          Machine.encode (σ.layers 0) ++ Machine.encode (σ.layers 1) ++ Machine.encode (σ.layers 2)
      rw [List.ofFn_eq_map, show List.finRange Sphincs.layerCount = [0, 1, 2] by decide]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc]

/-- A bytecode claim: the point, the value. -/
def parseBytecodeClaim : Array ℕ → ℕ → Option (BytecodeClaim × ℕ) :=
  via (fun c : BytecodeClaim ↦ (c.bytecodePoint, c.bytecodeValue)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse BytecodeClaim where
  parse := parseBytecodeClaim
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A DA claim: the root, the challenge. -/
def parseDaClaim : Array ℕ → ℕ → Option (DaClaim × ℕ) :=
  via (fun c : DaClaim ↦ (c.daRoot, c.membershipChallenge)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse DaClaim where
  parse := parseDaClaim
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A DA matrix: its rows. -/
def parseMatrixWitness : Array ℕ → ℕ → Option (Da.MatrixWitness × ℕ) :=
  via Da.MatrixWitness.rows Da.MatrixWitness.mk

instance : Parse Da.MatrixWitness where
  parse := parseMatrixWitness
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A node's claims: leanXMSS's, leanSPHINCS's, the DA digest. -/
def parseNodeClaims : Array ℕ → ℕ → Option (NodeClaims × ℕ) :=
  via (fun c : NodeClaims ↦ ((c.xmss, c.sphincs), c.daDigest)) fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse NodeClaims where
  parse := parseNodeClaims
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [Machine.encode_nodeClaims, Machine.encode_prod, List.append_assoc]

/-- A node statement: the claims, the deferred claim. -/
def parseNodeStatement : Array ℕ → ℕ → Option (NodeStatement × ℕ) :=
  via (fun s : NodeStatement ↦ (s.claims, s.deferredClaim)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse NodeStatement where
  parse := parseNodeStatement
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A child: its statement, its fresh claim, its proof. -/
def parseChild : Array ℕ → ℕ → Option (Child × ℕ) :=
  via (fun c : Child ↦ ((c.statement, c.freshClaim), c.proof)) fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse Child where
  parse := parseChild
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [Machine.encode_child, Machine.encode_prod, List.append_assoc]

/-- A batching's hints: the nonce, the messages, the final value. -/
def parseBatchingHints : Array ℕ → ℕ → Option (BatchingHints × ℕ) :=
  via (fun h : BatchingHints ↦ ((h.lambdaGrindNonce, h.sumcheckMessages), h.finalBytecodeValue))
    fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse BatchingHints where
  parse := parseBatchingHints
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [Machine.encode_batchingHints, Machine.encode_prod, List.append_assoc]

/-- A node's witness: the children, the signatures, the DA matrix, the batching's hints. -/
def parseNodeWitness : Array ℕ → ℕ → Option (NodeWitness × ℕ) :=
  via (fun w : NodeWitness ↦ ((((w.children, w.xmssSignatures), w.sphincsSignatures),
      w.daMatrix), w.batchingHints)) fun y ↦ ⟨y.1.1.1.1, y.1.1.1.2, y.1.1.2, y.1.2, y.2⟩

instance : Parse NodeWitness where
  parse := parseNodeWitness
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [Machine.encode_nodeWitness, Machine.encode_prod, List.append_assoc]

/-- A decoding: the seed, the statement, the witness. -/
def parseDecoding : Array ℕ → ℕ → Option (Decoding × ℕ) :=
  via (fun d : Decoding ↦ ((d.seed, d.statement), d.witness)) fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse Decoding where
  parse := parseDecoding
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [Machine.encode_decoding, Machine.encode_prod, List.append_assoc]

end

/-! ## The inputs -/

@[expose] public section

/-- **The extractor's input** (`Machine.encodeLeanVmKnowledgeExtractorInput`): the program, the
public input, the permutation queries, the proof. -/
def parseExtractorInput (a : Array ℕ) :
    Option (LeanIsaProgram × PublicInput × List (PermutationQuery KeccakState × KeccakState) ×
      Proof) :=
  value (map (τ := ((LeanIsaProgram × PublicInput) ×
      List (PermutationQuery KeccakState × KeccakState)) × Proof)
    (fun y ↦ (y.1.1.1, y.1.1.2, y.1.2, y.2)) a 0)

/-- **The decoder's input** (`Machine.encodeGuestWitnessDecoderInput`): the program, its
execution. -/
def parseDecoderInput (a : Array ℕ) : Option ((prog : LeanIsaProgram) × Execution prog) :=
  value (bindP (parse (α := LeanIsaProgram) a 0) fun prog j ↦
    map (τ := Execution prog) (⟨prog, ·⟩) a j)

theorem parseExtractorInput_encode (prog : LeanIsaProgram) (input : PublicInput)
    (T : OracleQueryLog) (π : Proof) :
    parseExtractorInput (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray =
      some (prog, input, permutationQueries T, π) := by
  have e : Machine.encodeLeanVmKnowledgeExtractorInput prog input T π =
      Machine.encode (((prog, input), permutationQueries T), π) := rfl
  rw [e, parseExtractorInput, map_at _ (at_whole _)]
  rfl

theorem parseDecoderInput_encode (prog : LeanIsaProgram) (t : Execution prog) :
    parseDecoderInput (Machine.encodeGuestWitnessDecoderInput prog t).toArray =
      some ⟨prog, t⟩ := by
  have h : At (Machine.encode prog ++ Machine.encode t).toArray 0
      (Machine.encode prog ++ Machine.encode t) := at_whole _
  rw [At.append, Nat.zero_add] at h
  simp only [parseDecoderInput, Machine.encodeGuestWitnessDecoderInput, parse_at h.1, bindP_some,
    Nat.zero_add, map_at _ h.2]
  rfl

end

end LeanVM.Ram.Lang

namespace LeanVM.Machine

open LeanVM.Node

/-- **The guest decoder's output determines the decoding**: its encoding parses back
(`Ram.Lang.Parse`). -/
public theorem encode_decoding_injective :
    Function.Injective (Machine.encode : Decoding → List ℕ) := by
  intro x y h
  have hx := Ram.Lang.Parse.parse_at (Ram.Lang.Parse.at_whole (Machine.encode x))
  have hy := Ram.Lang.Parse.parse_at (Ram.Lang.Parse.at_whole (Machine.encode y))
  rw [h, hy] at hx
  exact (Prod.mk.inj (Option.some.inj hx)).1.symm

end LeanVM.Machine
