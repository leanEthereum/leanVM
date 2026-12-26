/-
  LeanVM.Protocol.Pcs.Claim

  The bytes of a leanPCS claim are decoded back, and the verifier on bytes is the verifier on the
  claim they encode.
-/

module

public import LeanVM.Protocol.Pcs.OpenPruned
import LeanVM.Protocol.Pcs.Shake
import LeanVM.Protocol.KeccakHash
import Mathlib.Tactic.Ring

/-!
# A leanPCS claim and its bytes

`PcsClaim.decode` reads a claim off bytes and keeps it only if its size is valid and it encodes to
those bytes (`PcsClaim.encode`). So what it returns encodes to its input
(`PcsClaim.decode_eq_some`), and the bytes of a claim of a valid size decode to it
(`PcsClaim.decode_encode`): an element's `24` big-endian bytes read back
(`elementOfBytes_elementBytes`), at every position of the claim (`elementAt_flatMap`).

* `PcsClaim.encode_eq`, `PcsClaim.encode_length`: the bytes written out, `90 + 24 n` of them;
* `PcsClaim.decode_cons`: `PcsClaim.decode` past the header;
* `PcsClaim.encode_inj`: a claim's bytes determine it, at a valid size;
* **`verifyBytesWith_eq_true_iff`**: the verifier on bytes is the verifier on the claim they
  encode.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

/-! ## An element's bytes -/

/-- An element's little-endian bytes are its three words'. -/
theorem toBytes_eq_flatMap (x : E) :
    x.toBytes = [x.c0.lane, x.c1.lane, x.c2.lane].flatMap wordBytes := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

theorem elementBytes_length (x : E) : (elementBytes x).length = 24 := by
  rw [elementBytes, List.length_reverse, toBytes_eq_flatMap, length_flatMap_wordBytes]
  rfl

/-- **An element is read back off its bytes.** -/
theorem elementOfBytes_elementBytes (x : E) : elementOfBytes (elementBytes x) = x := by
  simp only [elementOfBytes, elementBytes, List.reverse_reverse, toBytes_eq_flatMap,
    littleEndianLane_flatMap_wordBytes]
  rfl

/-- The element `k` of the bytes after a claim's root: `24` bytes from `24 k`. -/
def elementAt (rest : Bytes) (k : ℕ) : E := elementOfBytes ((rest.drop (24 * k)).take 24)

/-- The `24` bytes from `24 k` of elements' bytes are element `k`'s. -/
theorem drop_take_flatMap_elementBytes : ∀ (xs : List E) (k : ℕ) (hk : k < xs.length),
    ((xs.flatMap elementBytes).drop (24 * k)).take 24 = elementBytes xs[k]
  | x :: xs, 0, _ => by
    rw [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.take_left' (elementBytes_length x)]
    rfl
  | x :: xs, k + 1, hk => by
    rw [List.flatMap_cons, show 24 * (k + 1) = (elementBytes x).length + 24 * k by
        rw [elementBytes_length]; ring, ← List.drop_drop, List.drop_left,
      drop_take_flatMap_elementBytes xs k (by simpa using hk)]
    rfl

/-- **Element `k` of elements' bytes is element `k`.** -/
theorem elementAt_flatMap (xs : List E) (k : ℕ) (hk : k < xs.length) :
    elementAt (xs.flatMap elementBytes) k = xs[k] := by
  rw [elementAt, drop_take_flatMap_elementBytes xs k hk, elementOfBytes_elementBytes]

/-! ## A claim's bytes -/

/-- **A claim's bytes written out**: the version, `n`, the root's `40` bytes, then the bytes of the
elements: the commitment's value, the point's coordinates and the claim's value. -/
theorem PcsClaim.encode_eq (claim : PcsClaim) :
    claim.encode =
      version.toUInt8 :: claim.point.length.toUInt8 :: (digestBytes claim.commitment.root ++
        (claim.commitment.ood :: (claim.point ++ [claim.value])).flatMap elementBytes) := by
  simp only [PcsClaim.encode, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append]

/-- The bytes of elements: `24` an element. -/
theorem length_flatMap_elementBytes (xs : List E) :
    (xs.flatMap elementBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, elementBytes_length, List.length_cons]
    ring

/-- A claim on `2^n` words has `90 + 24 n` bytes. -/
theorem PcsClaim.encode_length {n : ℕ} (claim : PcsClaim) (hsz : claim.point.length = n) :
    claim.encode.length = 90 + 24 * n := by
  subst hsz
  rw [claim.encode_eq]
  simp only [List.length_cons, List.length_append, digestBytes_length, length_flatMap_elementBytes,
    List.length_nil]
  ring

/-- The claim of size `n` `PcsClaim.decode` reads past the header: the commitment of the root's
bytes and element `0` of the rest, the point of elements `1` to `n`, the value element `n + 1`. -/
def decodedClaim (n : ℕ) (root rest : Bytes) : PcsClaim :=
  ⟨⟨digestOfBytes root, elementAt rest 0⟩, (List.range n).map fun j ↦ elementAt rest (j + 1),
    elementAt rest (n + 1)⟩

theorem length_point_decodedClaim (n : ℕ) (root rest : Bytes) :
    (decodedClaim n root rest).point.length = n := by simp [decodedClaim]

/-- **`PcsClaim.decode` past the header**: the root's `40` bytes, then the claim read, kept if the
size is valid and it encodes to the bytes. -/
theorem PcsClaim.decode_cons (v n : UInt8) (rest : Bytes) :
    PcsClaim.decode (v :: n :: rest) =
      (takeBytes 40 rest).bind fun p ↦
        if ValidSize n.toNat ∧ (decodedClaim n.toNat p.1 p.2).encode = v :: n :: rest then
          some (decodedClaim n.toNat p.1 p.2)
        else none := by
  show ((takeBytes 40 rest).bind fun p ↦
      Option.bind (guard (ValidSize n.toNat ∧
        (decodedClaim n.toNat p.1 p.2).encode = v :: n :: rest)) fun _ ↦
        some (decodedClaim n.toNat p.1 p.2)) = _
  rcases takeBytes 40 rest with _ | ⟨root, rest'⟩
  · rfl
  · simp only [Option.bind_some, guard]
    split <;> rfl

/-- **What `PcsClaim.decode` returns encodes to its input**, at a valid size. -/
theorem PcsClaim.decode_eq_some {bytes : Bytes} {claim : PcsClaim}
    (h : PcsClaim.decode bytes = some claim) :
    ValidSize claim.point.length ∧ claim.encode = bytes := by
  rcases bytes with _ | ⟨v, _ | ⟨n, rest⟩⟩
  · simp [PcsClaim.decode] at h
  · simp [PcsClaim.decode] at h
  · rw [PcsClaim.decode_cons] at h
    rcases ht : takeBytes 40 rest with _ | ⟨root, rest'⟩
    · rw [ht] at h
      cases h
    · rw [ht, Option.bind_some] at h
      split_ifs at h with hc
      cases h
      rw [length_point_decodedClaim]
      exact hc

/-- **The bytes of a claim of a valid size decode to it.** -/
theorem PcsClaim.decode_encode (claim : PcsClaim) (hv : ValidSize claim.point.length) :
    PcsClaim.decode claim.encode = some claim := by
  obtain ⟨commitment, point, value⟩ := claim
  have hn : point.length.toUInt8.toNat = point.length := by
    have h32 : point.length ≤ maxVariables := hv.2
    simp only [Nat.toUInt8, UInt8.toNat_ofNat', maxVariables] at h32 ⊢
    omega
  have hlen : (commitment.ood :: (point ++ [value])).length = point.length + 2 := by simp
  have hcl : decodedClaim point.length (digestBytes commitment.root)
      ((commitment.ood :: (point ++ [value])).flatMap elementBytes) =
        ⟨commitment, point, value⟩ := by
    rw [decodedClaim, PcsClaim.mk.injEq]
    refine ⟨?_, List.ext_getElem (by rw [List.length_map, List.length_range]) fun j _ hj ↦ ?_, ?_⟩
    · rw [digestOfBytes_digestBytes, elementAt_flatMap _ 0 (by omega)]
      rfl
    · rw [List.getElem_map, List.getElem_range, elementAt_flatMap _ (j + 1) (by omega),
        List.getElem_cons_succ, List.getElem_append_left hj]
    · rw [elementAt_flatMap _ (point.length + 1) (by omega), List.getElem_cons_succ]
      simp [List.getElem_append_right]
  have ht := takeBytes_append (pre := digestBytes commitment.root)
    ((commitment.ood :: (point ++ [value])).flatMap elementBytes)
  rw [digestBytes_length] at ht
  rw [PcsClaim.encode_eq, PcsClaim.decode_cons, ht, Option.bind_some, hn, hcl,
    ite_eq_left ⟨hv, PcsClaim.encode_eq _⟩]

/-- **A claim's bytes determine it**, at a valid size. -/
theorem PcsClaim.encode_inj {claim claim' : PcsClaim} (hv : ValidSize claim'.point.length)
    (h : claim'.encode = claim.encode) : claim' = claim := by
  have hl : claim.point.length = claim'.point.length := by
    have := congrArg List.length h
    rw [claim'.encode_length rfl, claim.encode_length rfl] at this
    omega
  have e := claim'.decode_encode hv
  rw [h, claim.decode_encode (by rw [hl]; exact hv)] at e
  exact (Option.some.inj e).symm

/-! ## The verifier on bytes -/

/-- **The verifier on bytes accepts exactly the bytes of a claim it accepts**, of a valid size. -/
theorem verifyBytesWith_eq_true_iff (F : KeccakState → Id KeccakState) (bytes proof : Bytes) :
    verifyBytesWith (M := Id) F bytes proof = true ↔
      ∃ claim : PcsClaim, ValidSize claim.point.length ∧ claim.encode = bytes ∧
        (verifyReadWith (M := Id) F claim proof).isSome = true := by
  constructor
  · intro h
    rw [verifyBytesWith] at h
    rcases hd : PcsClaim.decode bytes with _ | claim
    · rw [hd] at h
      exact absurd h (by simp [pure])
    · rw [hd] at h
      obtain ⟨h1, h2⟩ := PcsClaim.decode_eq_some hd
      exact ⟨claim, h1, h2, h⟩
  · rintro ⟨claim, hv, rfl, h⟩
    rw [verifyBytesWith, claim.decode_encode hv]
    exact h

end LeanPcs

end
