module

public import Statement.LeanVmGuest
public import LeanVM.Ram.Lang.Rewrite
import LeanVM.Parameters.Field
import LeanVM.Facts.Encode

/-!
# Parsers of the statement's flat encodings

`Parse α` reads an `α` from an array of numbers at a cursor and gives back the cursor after it;
`parse_encode`: it reads back what `CostMachine.encode` wrote, whatever surrounds it. Instances for
every type the decoding encodes; `CostMachine.encode_decoding_injective` follows from its round trip.

The parsers are recursion on a count (`Parse.many`) and `match`es on numbers, options and pairs.
They check only what a value's type needs (a `Fin n`'s bound); a tag past the last constructor's
reads as the last's. A structure is read as the
left-nested tuple of its fields (`Parse.via`), whose encoding is the structure's.

The proofs read an encoding in place (`Parse.At A i l`: `l` sits in `A` at `i`), split along `++`
and `::` (`At.append`, `At.cons`).
-/

namespace LeanVM.Ram.Lang

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-- A parser of the statement's encoding of `α`, at a cursor: the value and the cursor after it. -/
class Parse (α : Type) [CostMachine.Encode α] where
  /-- The value at `i` and the cursor after it, if any. -/
  parse : Array ℕ → ℕ → Option (α × ℕ)
  /-- It reads back an encoding, whatever surrounds it. -/
  parse_encode : ∀ (x : α) (pre post : List ℕ),
    parse (pre ++ CostMachine.encode x ++ post).toArray pre.length =
      some (x, pre.length + (CostMachine.encode x).length)

namespace Parse

/-- A parse's result fed to the rest. -/
def bindP {α β : Type} (r : Option (α × ℕ)) (k : α → ℕ → Option (β × ℕ)) : Option (β × ℕ) :=
  match r with
  | some (x, j) => k x j
  | none => none

/-- The number at `i`. -/
def nat (a : Array ℕ) (i : ℕ) : Option (ℕ × ℕ) :=
  match a[i]? with
  | some n => some (n, i + 1)
  | none => none

/-- `n` values in a row. -/
def many {α : Type} [CostMachine.Encode α] [Parse α] (a : Array ℕ) : ℕ → ℕ → Option (List α × ℕ)
  | 0, i => some ([], i)
  | n + 1, i => bindP (parse a i) fun x j ↦ bindP (many a n j) fun xs k ↦ some (x :: xs, k)

/-- A `τ`, mapped by `g`. -/
def map {τ α : Type} [CostMachine.Encode τ] [Parse τ] (g : τ → α) (a : Array ℕ) (i : ℕ) :
    Option (α × ℕ) :=
  bindP (parse a i) fun y j ↦ some (g y, j)

/-- An `α` read as its view `f x : τ`, mapped back by `g` (`f` only fixes `τ`). -/
def via {α τ : Type} [CostMachine.Encode τ] [Parse τ] (_f : α → τ) (g : τ → α) :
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
theorem at_encode {α : Type} [CostMachine.Encode α] (x : α) (pre post : List ℕ) :
    At (pre ++ CostMachine.encode x ++ post).toArray pre.length (CostMachine.encode x) :=
  ⟨by simp, post, by simp⟩

/-- A whole encoding sits at `0`. -/
theorem at_whole (l : List ℕ) : At l.toArray 0 l := ⟨Nat.zero_le _, [], by simp⟩

/-- A parser that reads back every encoding in place reads it back whatever surrounds it. -/
theorem ofAt {α : Type} [CostMachine.Encode α] {p : Array ℕ → ℕ → Option (α × ℕ)}
    (h : ∀ x A i, At A i (CostMachine.encode x) → p A i = some (x, i + (CostMachine.encode x).length))
    (x : α) (pre post : List ℕ) :
    p (pre ++ CostMachine.encode x ++ post).toArray pre.length =
      some (x, pre.length + (CostMachine.encode x).length) :=
  h x _ _ (at_encode x pre post)

theorem parse_at {α : Type} [CostMachine.Encode α] [Parse α] {x : α} {A : Array ℕ} {i : ℕ}
    (h : At A i (CostMachine.encode x)) :
    parse A i = some (x, i + (CostMachine.encode x).length) := by
  obtain ⟨hi, t, ht⟩ := h
  have hA : A = (A.toList.take i ++ CostMachine.encode x ++ t).toArray := by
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

theorem many_at {α : Type} [CostMachine.Encode α] [Parse α] {l : List α} {A : Array ℕ} {i : ℕ}
    (h : At A i (l.flatMap CostMachine.encode)) :
    many A l.length i = some (l, i + (l.flatMap CostMachine.encode).length) := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, At.append] at h
    simp only [many, List.length_cons, parse_at h.1, bindP_some, ih h.2, List.flatMap_cons,
      List.length_append, Nat.add_assoc]

theorem map_at {τ α : Type} [CostMachine.Encode τ] [Parse τ] (g : τ → α) {y : τ} {A : Array ℕ}
    {i : ℕ} (h : At A i (CostMachine.encode y)) :
    map g A i = some (g y, i + (CostMachine.encode y).length) := by
  simp [map, parse_at h]

/-- `via f g` reads back `α`'s encoding when `g` inverts `f` and `f` keeps the encoding. -/
theorem via_encode {α τ : Type} [CostMachine.Encode α] [CostMachine.Encode τ] [Parse τ] (f : α → τ)
    (g : τ → α) (hgf : ∀ x, g (f x) = x)
    (henc : ∀ x, CostMachine.encode x = CostMachine.encode (f x)) (x : α) (pre post : List ℕ) :
    via f g (pre ++ CostMachine.encode x ++ post).toArray pre.length =
      some (x, pre.length + (CostMachine.encode x).length) := by
  rw [henc, via, map_at g (at_encode (f x) pre post), hgf]

/-- An encoding's tag. -/
theorem tag_nat {α : Type} [CostMachine.Encode α] {x : α} {A : Array ℕ} {i t : ℕ} {l : List ℕ}
    (hx : CostMachine.encode x = t :: l) (h : At A i (CostMachine.encode x)) :
    nat A i = some (t, i + 1) := by
  rw [hx, At.cons] at h
  exact nat_of h.1

/-- A tag, then a view `y` of `x`. -/
theorem tag_map {τ α : Type} [CostMachine.Encode τ] [Parse τ] [CostMachine.Encode α] (g : τ → α)
    {x : α} (y : τ) {A : Array ℕ} {i t : ℕ} (hx : CostMachine.encode x = t :: CostMachine.encode y)
    (hg : g y = x) (h : At A i (CostMachine.encode x)) :
    map g A (i + 1) = some (x, i + (CostMachine.encode x).length) := by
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
    simp [parseUInt64, nat_at (n := x.toNat) h, CostMachine.encode]

/-- A `UInt32`: its number, modulo `2^32`. -/
def parseUInt32 (a : Array ℕ) (i : ℕ) : Option (UInt32 × ℕ) :=
  bindP (nat a i) fun n j ↦ some (UInt32.ofNat n, j)

instance : Parse UInt32 where
  parse := parseUInt32
  parse_encode := ofAt fun x _ _ h ↦ by
    simp [parseUInt32, nat_at (n := x.toNat) h, CostMachine.encode]

/-- Two lanes: their number `lo + 2^64 · hi`, split into its two words. -/
def parseLanes2 (a : Array ℕ) (i : ℕ) : Option (EthLib.Cryptography.Hash.Keccak.Lanes2 × ℕ) :=
  bindP (nat a i) fun n j ↦ some (⟨n.toUInt64, (n / 2 ^ 64).toUInt64⟩, j)

instance : Parse EthLib.Cryptography.Hash.Keccak.Lanes2 where
  parse := parseLanes2
  parse_encode := ofAt fun w _ _ h ↦ by
    have hlo := w.lo.toNat_lt
    have hhi := w.hi.toNat_lt
    have e : (⟨(w.lo.toNat + 2 ^ 64 * w.hi.toNat).toUInt64,
        ((w.lo.toNat + 2 ^ 64 * w.hi.toNat) / 2 ^ 64).toUInt64⟩ :
          EthLib.Cryptography.Hash.Keccak.Lanes2) = w := by
      ext
      · apply UInt64.toNat_inj.mp
        simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
        omega
      · apply UInt64.toNat_inj.mp
        simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
        omega
    simp only [parseLanes2, nat_at (n := w.lo.toNat + 2 ^ 64 * w.hi.toNat) h, bindP_some, e]
    rfl

/-- Bytes: their number, modulo `2^(8 n)`, least significant byte first. -/
def parseBytes (n : ℕ) (a : Array ℕ) (i : ℕ) : Option (Vector UInt8 n × ℕ) :=
  bindP (nat a i) fun k j ↦
    some (bytesOfFin ⟨k % 2 ^ (8 * n), Nat.mod_lt _ (Nat.two_pow_pos _)⟩, j)

instance (priority := high) {n : ℕ} : Parse (Vector UInt8 n) where
  parse := parseBytes n
  parse_encode := ofAt fun v _ _ h ↦ by
    have e : (⟨bytesNat v % 2 ^ (8 * n), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (8 * n))) =
        ⟨bytesNat v, bytesNat_lt v⟩ := Fin.ext (Nat.mod_eq_of_lt (bytesNat_lt v))
    simp only [parseBytes, nat_at (n := bytesNat v) h, bindP_some, e, bytesOfFin_bytesNat]
    rfl

/-- A `Fin n`: its number, below `n`. -/
def parseFin (n : ℕ) (a : Array ℕ) (i : ℕ) : Option (Fin n × ℕ) :=
  bindP (nat a i) fun k j ↦ if h : k < n then some (⟨k, h⟩, j) else none

instance {n : ℕ} : Parse (Fin n) where
  parse := parseFin n
  parse_encode := ofAt fun x _ _ h ↦ by
    simp [parseFin, nat_at (n := x.val) h, x.isLt, CostMachine.encode]

/-- A `Bool`: `0` is `false`, anything else `true`. -/
def parseBool (a : Array ℕ) (i : ℕ) : Option (Bool × ℕ) :=
  bindP (nat a i) fun k j ↦ some (!(k == 0), j)

instance : Parse Bool where
  parse := parseBool
  parse_encode := ofAt fun x _ _ h ↦ by
    cases x <;> simp [parseBool, nat_at h, CostMachine.encode]

/-- A bit vector: its number, modulo `2^w`. -/
def parseBitVec (w : ℕ) (a : Array ℕ) (i : ℕ) : Option (BitVec w × ℕ) :=
  bindP (nat a i) fun k j ↦ some (BitVec.ofNat w k, j)

instance {w : ℕ} : Parse (BitVec w) where
  parse := parseBitVec w
  parse_encode := ofAt fun x _ _ h ↦ by
    simp [parseBitVec, nat_at (n := x.toNat) h, CostMachine.encode]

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

variable {α β : Type} [CostMachine.Encode α] [Parse α] [CostMachine.Encode β] [Parse β]

/-- A list: its length, then its elements. -/
def parseList (a : Array ℕ) (i : ℕ) : Option (List α × ℕ) :=
  bindP (nat a i) fun n j ↦ many a n j

instance : Parse (List α) where
  parse := parseList
  parse_encode := ofAt fun l A i h ↦ by
    change At A i (l.length :: l.flatMap CostMachine.encode) at h
    change _ = some (l, i + (l.length :: l.flatMap CostMachine.encode).length)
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
    change At A i (CostMachine.encode p.1 ++ CostMachine.encode p.2) at h
    change _ = some (p, i + (CostMachine.encode p.1 ++ CostMachine.encode p.2).length)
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
    | none => simp [parseOption, nat_at (n := 0) h, CostMachine.encode]
    | some x =>
      simp only [parseOption, tag_nat (CostMachine.encode_some x) h, bindP_some]
      exact tag_map _ x (CostMachine.encode_some x) rfl h

/-- A vector of `n` values. -/
def parseVector (n : ℕ) (a : Array ℕ) (i : ℕ) : Option (Vector α n × ℕ) :=
  bindP (many a n i) fun xs j ↦
    if h : xs.length = n then some (⟨xs.toArray, by simpa using h⟩, j) else none

instance {n : ℕ} : Parse (Vector α n) where
  parse := parseVector n
  parse_encode := ofAt fun v A i h ↦ by
    rw [CostMachine.encode_vector] at h ⊢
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
    have e : CostMachine.encode f = CostMachine.encode (Vector.ofFn f) := by
      rw [CostMachine.encode_fun, CostMachine.encode_vector, Vector.toList_ofFn]
    rw [e] at h ⊢
    simp only [parseFn, map_at _ h]
    congr 2
    funext k
    simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
    rfl

end

/-! ## `E` and the proof -/

@[expose] public section

/-- An `E` word: its two limbs. -/
def parseE : Array ℕ → ℕ → Option (E × ℕ) :=
  via (fun x : E ↦ (x.limb 0, x.limb 1)) fun y ↦ E.ofLimbs y.1 y.2

end

public section

theorem parseE_encode (x : E) (pre post : List ℕ) :
    parseE (pre ++ CostMachine.encode x ++ post).toArray pre.length =
      some (x, pre.length + (CostMachine.encode x).length) :=
  via_encode (fun x : E ↦ (x.limb 0, x.limb 1)) (fun y ↦ E.ofLimbs y.1 y.2) ofLimbs_limb
    (fun _ ↦ rfl) x pre post

end

@[expose] public section

instance : Parse E where
  parse := parseE
  parse_encode := parseE_encode

/-- A digest: its four lanes. -/
def parseLanes4 : Array ℕ → ℕ → Option (EthLib.Cryptography.Hash.Keccak.Lanes4 × ℕ) :=
  via (fun d : EthLib.Cryptography.Hash.Keccak.Lanes4 ↦ (d.w0, d.w1, d.w2, d.w3))
    fun y ↦ ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩

instance : Parse EthLib.Cryptography.Hash.Keccak.Lanes4 where
  parse := parseLanes4
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A Merkle opening: the leaf's index, the leaf, the path. -/
def parseOpening : Array ℕ → ℕ → Option (Opening × ℕ) :=
  via (fun o : Opening ↦ ((o.leafIndex, o.leaf), o.path)) fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse Opening where
  parse := parseOpening
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [CostMachine.encode_opening, CostMachine.encode_prod, List.append_assoc]

/-- A proof: the stream, the openings. -/
def parseProof : Array ℕ → ℕ → Option (Proof × ℕ) :=
  via (fun π : Proof ↦ (π.stream, π.openings)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse Proof where
  parse := parseProof
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

end

/-! ## The decoding's types -/

@[expose] public section

/-- A leanXMSS public key: the root, the parameter. -/
def parseXmssPublicKey : Array ℕ → ℕ → Option (EthLib.Cryptography.Xmss.PublicKey × ℕ) :=
  via (fun k : EthLib.Cryptography.Xmss.PublicKey ↦ (k.root, k.publicParam)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse EthLib.Cryptography.Xmss.PublicKey where
  parse := parseXmssPublicKey
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A leanSPHINCS public key: the public seed, the root. -/
def parseSphincsPublicKey :
    Array ℕ → ℕ → Option (EthLib.Cryptography.Sphincs.PublicKey × ℕ) :=
  via (fun k : EthLib.Cryptography.Sphincs.PublicKey ↦ (k.pkSeed, k.root)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse EthLib.Cryptography.Sphincs.PublicKey where
  parse := parseSphincsPublicKey
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A leanXMSS layer's signature: the randomizer, the chain values, the path. -/
def parseXmssLayerSignature :
    Array ℕ → ℕ → Option (EthLib.Cryptography.Xmss.LayerSignature × ℕ) :=
  via (fun σ : EthLib.Cryptography.Xmss.LayerSignature ↦ ((σ.randomizer, σ.chainValues), σ.path))
    fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse EthLib.Cryptography.Xmss.LayerSignature where
  parse := parseXmssLayerSignature
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [CostMachine.encode_xmssLayerSignature, CostMachine.encode_prod, List.append_assoc]

/-- A leanXMSS signature: the leaf's index, the bottom and top layers' signatures. -/
def parseXmssSignature : Array ℕ → ℕ → Option (EthLib.Cryptography.Xmss.Signature × ℕ) :=
  via (fun σ : EthLib.Cryptography.Xmss.Signature ↦ (σ.leafIndex, σ.bottom, σ.top))
    fun y ↦ ⟨y.1, y.2.1, y.2.2⟩

instance : Parse EthLib.Cryptography.Xmss.Signature where
  parse := parseXmssSignature
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A FORS tree's opening: the secret, the path. -/
def parseForsTreeOpening :
    Array ℕ → ℕ → Option (EthLib.Cryptography.Sphincs.TreeOpening × ℕ) :=
  via (fun o : EthLib.Cryptography.Sphincs.TreeOpening ↦ (o.secret, o.path)) fun y ↦ ⟨y.1, y.2⟩

instance : Parse EthLib.Cryptography.Sphincs.TreeOpening where
  parse := parseForsTreeOpening
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A leanSPHINCS layer's signature: the counter, the chain values, the path. -/
def parseSphincsLayerSignature (layer : EthLib.Cryptography.Sphincs.Layer) :
    Array ℕ → ℕ → Option (EthLib.Cryptography.Sphincs.LayerSignature layer × ℕ) :=
  via (fun σ : EthLib.Cryptography.Sphincs.LayerSignature layer ↦
      (σ.counter, σ.chainValues, σ.path)) fun y ↦ ⟨y.1, y.2.1, y.2.2⟩

instance (layer : EthLib.Cryptography.Sphincs.Layer) :
    Parse (EthLib.Cryptography.Sphincs.LayerSignature layer) where
  parse := parseSphincsLayerSignature layer
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- A leanSPHINCS signature: the randomizer, the FORS openings, the bottom, middle and top layers'
signatures. -/
def parseSphincsSignature :
    Array ℕ → ℕ → Option (EthLib.Cryptography.Sphincs.Signature × ℕ) :=
  via (fun σ : EthLib.Cryptography.Sphincs.Signature ↦
      (σ.randomizer, σ.fors, σ.bottom, σ.middle, σ.top))
    fun y ↦ ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2⟩

instance : Parse EthLib.Cryptography.Sphincs.Signature where
  parse := parseSphincsSignature
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ rfl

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
    simp only [CostMachine.encode_nodeClaims, CostMachine.encode_prod, List.append_assoc]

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
    simp only [CostMachine.encode_child, CostMachine.encode_prod, List.append_assoc]

/-- A batching's hints: the nonce, the messages, the final value. -/
def parseBatchingHints : Array ℕ → ℕ → Option (BatchingHints × ℕ) :=
  via (fun h : BatchingHints ↦ ((h.lambdaGrindNonce, h.sumcheckMessages), h.finalBytecodeValue))
    fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse BatchingHints where
  parse := parseBatchingHints
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [CostMachine.encode_batchingHints, CostMachine.encode_prod, List.append_assoc]

/-- A node's witness: the children, the signatures, the DA matrix, the batching's hints. -/
def parseNodeWitness : Array ℕ → ℕ → Option (NodeWitness × ℕ) :=
  via (fun w : NodeWitness ↦ ((((w.children, w.xmssSignatures), w.sphincsSignatures),
      w.daMatrix), w.batchingHints)) fun y ↦ ⟨y.1.1.1.1, y.1.1.1.2, y.1.1.2, y.1.2, y.2⟩

instance : Parse NodeWitness where
  parse := parseNodeWitness
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [CostMachine.encode_nodeWitness, CostMachine.encode_prod, List.append_assoc]

/-- A decoding: the seed, the statement, the witness. -/
def parseDecoding : Array ℕ → ℕ → Option (Decoding × ℕ) :=
  via (fun d : Decoding ↦ ((d.seed, d.statement), d.witness)) fun y ↦ ⟨y.1.1, y.1.2, y.2⟩

instance : Parse Decoding where
  parse := parseDecoding
  parse_encode := via_encode _ _ (fun _ ↦ rfl) fun _ ↦ by
    simp only [CostMachine.encode_decoding, CostMachine.encode_prod, List.append_assoc]

end

end LeanVM.Ram.Lang

namespace LeanVM.CostMachine

open LeanVM.Node

/-- **The guest decoder's output determines the decoding**: its encoding parses back
(`Ram.Lang.Parse`). -/
public theorem encode_decoding_injective :
    Function.Injective (CostMachine.encode : Decoding → List ℕ) := by
  intro x y h
  have hx := Ram.Lang.Parse.parse_at (Ram.Lang.Parse.at_whole (CostMachine.encode x))
  have hy := Ram.Lang.Parse.parse_at (Ram.Lang.Parse.at_whole (CostMachine.encode y))
  rw [h, hy] at hx
  exact (Prod.mk.inj (Option.some.inj hx)).1.symm

end LeanVM.CostMachine
