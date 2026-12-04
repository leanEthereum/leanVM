module

public import Zkvm.Statement.CostMachine
public import Zkvm.Statement.LeanVm
public import Zkvm.Statement.CompletenessChoice
public import Cost.Lang.Rewrite
import Common.Field
import Zkvm.Facts.Encode
public import Zkvm.Cost.Lang

/-!
# Parsers of the statement's flat encodings

`Parse α` reads an `α` from an array of numbers at a cursor and gives back the cursor after it;
`parse_encode`: it reads back what `Cost.Machine.encode` wrote, whatever surrounds it. Instances for
every type the decoding encodes; `CostMachine.encode_decoding_injective` follows from its round trip.

The parsers are recursion on a count (`Parse.many`) and `match`es on numbers, options and pairs.
They check only what a value's type needs (a `Fin n`'s bound); a tag past the last constructor's
reads as the last's. A structure is read as the
left-nested tuple of its fields (`Parse.via`), whose encoding is the structure's.

The proofs read an encoding in place (`Parse.At A i l`: `l` sits in `A` at `i`), split along `++`
and `::` (`At.append`, `At.cons`).
-/

namespace LeanVM.Ram.Lang

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript

@[expose] public section

/-- A parser of the statement's encoding of `α`, at a cursor: the value and the cursor after it. -/
class Parse (α : Type) [Cost.Machine.Encode α] where
  /-- The value at `i` and the cursor after it, if any. -/
  parse : Array ℕ → ℕ → Option (α × ℕ)
  /-- It reads back an encoding, whatever surrounds it. -/
  parse_encode : ∀ (x : α) (pre post : List ℕ),
    parse (pre ++ Cost.Machine.encode x ++ post).toArray pre.length =
      some (x, pre.length + (Cost.Machine.encode x).length)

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
def many {α : Type} [Cost.Machine.Encode α] [Parse α] (a : Array ℕ) : ℕ → ℕ → Option (List α × ℕ)
  | 0, i => some ([], i)
  | n + 1, i => bindP (parse a i) fun x j ↦ bindP (many a n j) fun xs k ↦ some (x :: xs, k)

/-- A `τ`, mapped by `g`. -/
def map {τ α : Type} [Cost.Machine.Encode τ] [Parse τ] (g : τ → α) (a : Array ℕ) (i : ℕ) :
    Option (α × ℕ) :=
  bindP (parse a i) fun y j ↦ some (g y, j)

/-- An `α` read as its view `f x : τ`, mapped back by `g` (`f` only fixes `τ`). -/
def via {α τ : Type} [Cost.Machine.Encode τ] [Parse τ] (_f : α → τ) (g : τ → α) :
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
theorem at_encode {α : Type} [Cost.Machine.Encode α] (x : α) (pre post : List ℕ) :
    At (pre ++ Cost.Machine.encode x ++ post).toArray pre.length (Cost.Machine.encode x) :=
  ⟨by simp, post, by simp⟩

/-- A whole encoding sits at `0`. -/
theorem at_whole (l : List ℕ) : At l.toArray 0 l := ⟨Nat.zero_le _, [], by simp⟩

/-- A parser that reads back every encoding in place reads it back whatever surrounds it. -/
theorem ofAt {α : Type} [Cost.Machine.Encode α] {p : Array ℕ → ℕ → Option (α × ℕ)}
    (h : ∀ x A i, At A i (Cost.Machine.encode x) → p A i = some (x, i + (Cost.Machine.encode x).length))
    (x : α) (pre post : List ℕ) :
    p (pre ++ Cost.Machine.encode x ++ post).toArray pre.length =
      some (x, pre.length + (Cost.Machine.encode x).length) :=
  h x _ _ (at_encode x pre post)

theorem parse_at {α : Type} [Cost.Machine.Encode α] [Parse α] {x : α} {A : Array ℕ} {i : ℕ}
    (h : At A i (Cost.Machine.encode x)) :
    parse A i = some (x, i + (Cost.Machine.encode x).length) := by
  obtain ⟨hi, t, ht⟩ := h
  have hA : A = (A.toList.take i ++ Cost.Machine.encode x ++ t).toArray := by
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

theorem many_at {α : Type} [Cost.Machine.Encode α] [Parse α] {l : List α} {A : Array ℕ} {i : ℕ}
    (h : At A i (l.flatMap Cost.Machine.encode)) :
    many A l.length i = some (l, i + (l.flatMap Cost.Machine.encode).length) := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, At.append] at h
    simp only [many, List.length_cons, parse_at h.1, bindP_some, ih h.2, List.flatMap_cons,
      List.length_append, Nat.add_assoc]

theorem map_at {τ α : Type} [Cost.Machine.Encode τ] [Parse τ] (g : τ → α) {y : τ} {A : Array ℕ}
    {i : ℕ} (h : At A i (Cost.Machine.encode y)) :
    map g A i = some (g y, i + (Cost.Machine.encode y).length) := by
  simp [map, parse_at h]

/-- `via f g` reads back `α`'s encoding when `g` inverts `f` and `f` keeps the encoding. -/
theorem via_encode {α τ : Type} [Cost.Machine.Encode α] [Cost.Machine.Encode τ] [Parse τ] (f : α → τ)
    (g : τ → α) (hgf : ∀ x, g (f x) = x)
    (henc : ∀ x, Cost.Machine.encode x = Cost.Machine.encode (f x)) (x : α) (pre post : List ℕ) :
    via f g (pre ++ Cost.Machine.encode x ++ post).toArray pre.length =
      some (x, pre.length + (Cost.Machine.encode x).length) := by
  rw [henc, via, map_at g (at_encode (f x) pre post), hgf]

/-- An encoding's tag. -/
theorem tag_nat {α : Type} [Cost.Machine.Encode α] {x : α} {A : Array ℕ} {i t : ℕ} {l : List ℕ}
    (hx : Cost.Machine.encode x = t :: l) (h : At A i (Cost.Machine.encode x)) :
    nat A i = some (t, i + 1) := by
  rw [hx, At.cons] at h
  exact nat_of h.1

/-- A tag, then a view `y` of `x`. -/
theorem tag_map {τ α : Type} [Cost.Machine.Encode τ] [Parse τ] [Cost.Machine.Encode α] (g : τ → α)
    {x : α} (y : τ) {A : Array ℕ} {i t : ℕ} (hx : Cost.Machine.encode x = t :: Cost.Machine.encode y)
    (hg : g y = x) (h : At A i (Cost.Machine.encode x)) :
    map g A (i + 1) = some (x, i + (Cost.Machine.encode x).length) := by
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
    simp [parseUInt64, nat_at (n := x.toNat) h, Cost.Machine.encode]

/-- A `Fin n`: its number, below `n`. -/
def parseFin (n : ℕ) (a : Array ℕ) (i : ℕ) : Option (Fin n × ℕ) :=
  bindP (nat a i) fun k j ↦ if h : k < n then some (⟨k, h⟩, j) else none

instance {n : ℕ} : Parse (Fin n) where
  parse := parseFin n
  parse_encode := ofAt fun x _ _ h ↦ by
    simp [parseFin, nat_at (n := x.val) h, x.isLt, Cost.Machine.encode]

/-- A `Bool`: `0` is `false`, anything else `true`. -/
def parseBool (a : Array ℕ) (i : ℕ) : Option (Bool × ℕ) :=
  bindP (nat a i) fun k j ↦ some (!(k == 0), j)

instance : Parse Bool where
  parse := parseBool
  parse_encode := ofAt fun x _ _ h ↦ by
    cases x <;> simp [parseBool, nat_at h, Cost.Machine.encode]

/-- A bit vector: its number, modulo `2^w`. -/
def parseBitVec (w : ℕ) (a : Array ℕ) (i : ℕ) : Option (BitVec w × ℕ) :=
  bindP (nat a i) fun k j ↦ some (BitVec.ofNat w k, j)

instance {w : ℕ} : Parse (BitVec w) where
  parse := parseBitVec w
  parse_encode := ofAt fun x _ _ h ↦ by
    simp [parseBitVec, nat_at (n := x.toNat) h, Cost.Machine.encode]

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

variable {α β : Type} [Cost.Machine.Encode α] [Parse α] [Cost.Machine.Encode β] [Parse β]

/-- A list: its length, then its elements. -/
def parseList (a : Array ℕ) (i : ℕ) : Option (List α × ℕ) :=
  bindP (nat a i) fun n j ↦ many a n j

instance : Parse (List α) where
  parse := parseList
  parse_encode := ofAt fun l A i h ↦ by
    change At A i (l.length :: l.flatMap Cost.Machine.encode) at h
    change _ = some (l, i + (l.length :: l.flatMap Cost.Machine.encode).length)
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
    change At A i (Cost.Machine.encode p.1 ++ Cost.Machine.encode p.2) at h
    change _ = some (p, i + (Cost.Machine.encode p.1 ++ Cost.Machine.encode p.2).length)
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
    | none => simp [parseOption, nat_at (n := 0) h, Cost.Machine.encode]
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
    have e : Cost.Machine.encode f = Cost.Machine.encode (Vector.ofFn f) := by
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
    parseE (pre ++ Cost.Machine.encode x ++ post).toArray pre.length =
      some (x, pre.length + (Cost.Machine.encode x).length) :=
  via_encode (fun x : E ↦ (x.limb 0, x.limb 1)) (fun y ↦ E.ofLimbs y.1 y.2) ofLimbs_limb
    (fun _ ↦ rfl) x pre post

end

@[expose] public section

instance : Parse E where
  parse := parseE
  parse_encode := parseE_encode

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

end LeanVM.Ram.Lang
