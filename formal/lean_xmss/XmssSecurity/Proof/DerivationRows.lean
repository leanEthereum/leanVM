module

public import XmssSecurity.Proof.DerivationTable
import Common.UniformBytes
import Common.Codec

/-!
# Finite addresses for presampling the honest derivations

A row identifies a public derivation header and an empty, range or message suffix. Inserting
one hidden seed gives a distinct one-block permutation input for each row. Sampling all rows
also supplies the addresses chosen after the public parameter is revealed.
-/

public section
namespace LeanXmss.DerivationTable
open LeanVM.Semantics HashSig HashSig.OverPermutation

/-- Possible public suffixes of a scheme-seed derivation input. -/
abbrev RowSuffix := Unit ⊕ (Vector UInt8 8 ⊕ Vector UInt8 32)

private def bytes : RowSuffix → HashInput
  | .inl _ => []
  | .inr (.inl v) => v.toList
  | .inr (.inr v) => v.toList

private theorem bytes_inj : Function.Injective bytes := by
  intro a b eq
  have len := congrArg List.length eq
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp_all [bytes, Vector.toList_inj] <;> simpa using congrArg List.length eq

/-- A 48-byte parameter and address prefix whose tag identifies a scheme-seed derivation. -/
def validPrefix (b : Vector UInt8 48) : Prop :=
  ∃ (p : LeanXmss.PublicParameter) (f : TweakFields),
    b.toList = paddedDigest p ++ addressBytes f ∧ (f.tag = 0 ∨ f.tag = 5 ∨ f.tag = 7)

/-- The public coordinates of a tagged derivation state, excluding its seed. -/
@[expose] def Row := {u : Vector UInt8 48 × RowSuffix // validPrefix u.1}

noncomputable instance : Fintype Row := by
  classical
  unfold Row
  infer_instance
noncomputable instance : DecidableEq Row := Classical.decEq _

/-- Counting every prefix and suffix bounds the number of derivation addresses. -/
theorem card_rows : Fintype.card Row ≤ 2^642 := by
  have size (n : Nat) : Nat.card (Vector UInt8 n) = 2^(8*n) := Nat.card_eq_fintype_card.trans (card_bytes n)
  calc
    _ = Nat.card Row := Nat.card_eq_fintype_card.symm
    _ ≤ Nat.card (Vector UInt8 48 × RowSuffix) :=
      Nat.card_le_card_of_injective (fun r : Row ↦ r.val) Subtype.val_injective
    _ = 2^(8*48) * (1 + (2^(8*8) + 2^(8*32))) := by
      rw [Nat.card_prod, size, show Nat.card RowSuffix = 1 + (2^(8*8) + 2^(8*32)) by
        rw [RowSuffix, Nat.card_sum, Nat.card_sum, size, size, Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit]]
    _ ≤ 2^(8*48) * (4 * 2^(8*32)) := by
      apply Nat.mul_le_mul_left
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 8*8 ≤ 8*32)
      have hpos := Nat.two_pow_pos (8*32)
      omega
    _ = _ := by rw [show (4 : Nat) = 2^2 by decide, ← pow_add, ← pow_add]

private theorem tail_len (b : RowSuffix) : (bytes b).length ≤ 32 := by
  rcases b with _ | _ | _ <;> simp [bytes]

/-- Insert the scheme seed into a public row and absorb the resulting short Keccak input. -/
def rowState (s : HashOutput) (r : Row) : KeccakState :=
  blockState (r.val.1.toList ++ (littleEndianBytes 32 s ++ bytes r.val.2))

private theorem row_short (s : HashOutput) (r : Row) :
    (r.val.1.toList ++ (littleEndianBytes 32 s ++ bytes r.val.2)).length < 136 := by
  simp only [List.length_append, Vector.length_toList, length_littleEndianBytes]
  have := tail_len r.val.2
  omega

/-- At a fixed seed, distinct public derivation rows absorb to distinct states. -/
theorem rowState_injective (s : HashOutput) : Function.Injective (rowState s) := by
  intro i j eq
  have he := blockState_injective (row_short s i) (row_short s j) eq
  have split := List.append_inj he (by simp)
  exact Subtype.ext (Prod.ext (Vector.toList_inj.mp split.1) (bytes_inj (List.append_cancel_left split.2)))

/-- A derivation state determines its 32-byte seed even when the two public rows differ. -/
theorem seed_eq_of_rowState_eq {s t : HashOutput} {i j : Row}
    (eq : rowState s i = rowState t j) : s = t := by
  have h := blockState_injective (row_short s i) (row_short t j) eq
  have tails := (List.append_inj h (by simp)).2
  have seedBytes := (List.append_inj tails (by simp [littleEndianBytes])).1
  simpa only [ofLittleEndianBytes_littleEndianBytes] using congrArg (ofLittleEndianBytes 32) seedBytes

private def row (p : LeanXmss.PublicParameter) (f : TweakFields) (h : f.tag = 0 ∨ f.tag = 5 ∨ f.tag = 7)
    (z : RowSuffix) : Row :=
  let pre := paddedDigest p ++ addressBytes f
  let v : Vector UInt8 48 := ⟨pre.toArray, by simp [pre, paddedDigest, addressBytes, littleEndianBytes]⟩
  ⟨(v,z), p, f, by simp [v, pre], h⟩

private def range : Vector UInt8 8 :=
  ⟨(littleEndianBytes 4 (BitVec.ofNat 32 0) ++ littleEndianBytes 4 (BitVec.ofNat 32 (lifetime-1))).toArray,
    by simp [littleEndianBytes]⟩

/-- The derivation row determining the public parameter. -/
def parameterRow : Row :=
  row 0 (keygenDomainFields .parameter) (Or.inr (Or.inl rfl)) (.inr (.inl range))

/-- The private addresses read by honest chain starts and message-specific randomizer bases. -/
abbrev PrivateAddress := (LeafIndex × ChainIndex) ⊕ (LeafIndex × HashSig.Message)

/-- Private derivation rows are addressed with the parameter returned by the first read. -/
def privateRow (p : LeanXmss.PublicParameter) : PrivateAddress → Row
  | .inl (k,i) => row p (keygenDomainFields (.oneTimeChain k i)) (Or.inl rfl) (.inl ())
  | .inr (k,m) => row p (tweakFields 7 0 0 k) (Or.inr (Or.inr rfl)) (.inr (.inr m.bytes))

theorem privateRow_ne_parameterRow (p : LeanXmss.PublicParameter) (a : PrivateAddress) :
    privateRow p a ≠ parameterRow := by
  rcases a with ⟨k,i⟩ | ⟨k,m⟩ <;> intro eq <;> have := congrArg (fun r : Row ↦ r.val.2) eq <;>
    simp [privateRow, parameterRow, row] at this

private theorem address_fields {f g : TweakFields} (h : addressBytes f = addressBytes g) :
    f.lo = g.lo ∧ f.hi = g.hi := by
  unfold addressBytes at h
  simp only [List.append_assoc] at h
  have l := List.append_inj h (by simp [littleEndianBytes])
  have t := List.append_inj l.2 (by simp [littleEndianBytes])
  exact ⟨by simpa only [ofLittleEndianBytes_littleEndianBytes] using congrArg (ofLittleEndianBytes 4) l.1,
    by simpa only [ofLittleEndianBytes_littleEndianBytes] using congrArg (ofLittleEndianBytes 3) t.1⟩

private theorem fields_of_row_eq {p : LeanXmss.PublicParameter} {f g : TweakFields}
    {hf hg} {u v : RowSuffix} (eq : row p f hf u = row p g hg v) : f.lo = g.lo ∧ f.hi = g.hi := by
  have h := congrArg (fun r : Row ↦ r.val.1.toList) eq
  simp only [row, Vector.toList, List.toList_toArray, List.append_cancel_left_eq] at h
  exact address_fields h

private theorem leaf_eq_of_lo {k l : LeafIndex}
    (h : BitVec.ofNat 32 k = BitVec.ofNat 32 l) : k = l := by
  have bound (x : LeafIndex) : x.val < 2^32 := x.isLt
  apply Fin.ext
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bound k), Nat.mod_eq_of_lt (bound l)] using
    congrArg BitVec.toNat h

/-- At a fixed parameter, each chain start and each randomizer base has a separate table entry. -/
theorem privateRow_injective (p : LeanXmss.PublicParameter) : Function.Injective (privateRow p) := by
  rintro (⟨k,i⟩ | ⟨k,m⟩) (⟨l,j⟩ | ⟨l,n⟩) h
  · obtain ⟨lo, hi⟩ := fields_of_row_eq (hf := Or.inl rfl) (hg := Or.inl rfl) h
    have hk : k = l := leaf_eq_of_lo lo
    have hi' : BitVec.ofNat 24 i = BitVec.ofNat 24 j := hi
    have lt (x : ChainIndex) : x.val < 2^24 := lt_trans x.isLt (by decide)
    have hij : i = j := by
      apply Fin.ext
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt i), Nat.mod_eq_of_lt (lt j)] using congrArg BitVec.toNat hi'
    exact congrArg Sum.inl (Prod.ext hk hij)
  · have := congrArg (fun r : Row ↦ r.val.2) h
    contradiction
  · have := congrArg (fun r : Row ↦ r.val.2) h
    contradiction
  · have hk : k = l := leaf_eq_of_lo (fields_of_row_eq (hf := Or.inr (Or.inr rfl)) (hg := Or.inr (Or.inr rfl)) h).1
    have sub := congrArg (fun r : Row ↦ r.val.2) h
    have hm : m = n := by
      cases m
      cases n
      simpa [privateRow, row] using sub
    exact congrArg Sum.inr (Prod.ext hk hm)

/-- Read the honest parameter, chain starts and message-specific randomizer bases from
a table of 144-bit answers. Repeated reads reuse the same entry. -/
def fromRows (y : Row → LeanXmss.Digest) : Values :=
  let p := y parameterRow
  ⟨p, fun k i ↦ y (privateRow p (.inl (k,i))), fun k m ↦ y (privateRow p (.inr (k,m)))⟩

/-- Split the public parameter from the private coordinates used by the ROM game. -/
theorem fromRows_eq (y : Row → LeanXmss.Digest) : fromRows y =
    ⟨y parameterRow, fun k i ↦ y (privateRow (y parameterRow) (.inl (k,i))),
      fun k m ↦ y (privateRow (y parameterRow) (.inr (k,m)))⟩ := by unfold fromRows; rfl

/-- The first 144 permutation-output bits, as used by each honest derivation. -/
@[expose] def digest (y : KeccakState) : LeanXmss.Digest := (stateOutput y).extractLsb' 0 144

/-- The real derived values read precisely the addressed projections of the shared permutation. -/
theorem values_eq_fromRows (π : Equiv.Perm KeccakState) (s : HashOutput) :
    values π s = fromRows (fun i ↦ digest (π (rowState s i))) := by
  simp only [values_blocks, fromRows, parameterRow, privateRow, digest, rowState, row, range, bytes, thInput, Vector.toList, List.toList_toArray]

end LeanXmss.DerivationTable
