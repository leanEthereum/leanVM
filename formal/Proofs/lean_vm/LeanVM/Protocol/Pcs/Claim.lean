/-
  LeanVM.Protocol.Pcs.Claim

  The bytes of a leanPCS claim are decoded back, and the verifier on bytes is the verifier on the
  claim they encode.
-/

module

public import LeanVM.Protocol.Pcs.OpenPruned
import LeanVM.Protocol.Pcs.Shake
import Mathlib.Tactic.Ring

/-!
# A leanPCS claim and its bytes

`decodeClaim` reads a shape, a commitment and a claim off bytes and keeps them only if they encode
to those bytes (`claimBytes`). So what it returns encodes to its input (`decodeClaim_eq_some`), and
the bytes of a valid shape's claim decode to it (`decodeClaim_claimBytes`): an element's `24`
big-endian bytes read back (`elementOfBytes_elementBytes`), at every position of the claim
(`elementAt_flatMap`).

* `claimBytes_eq`, `claimBytes_length`: the bytes written out, `90 + 24 n` of them;
* `decodeClaim_cons`: `decodeClaim` past the header;
* **`verifyBytesWith_claimBytes`**, `verifyBytesWith_eq_true_iff`: the verifier on bytes is the
  verifier on the claim they encode.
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
theorem claimBytes_eq (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    claimBytes shape commitment claim =
      version.toUInt8 :: shape.n.toUInt8 :: (digestBytes commitment.root ++
        (commitment.oodValue :: (claim.point.toList ++ [claim.value])).flatMap elementBytes) := by
  simp only [claimBytes, Commitment.bytes, List.flatMap_cons, List.flatMap_append,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.append_assoc]

private theorem length_flatMap_elementBytes (xs : List E) :
    (xs.flatMap elementBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, elementBytes_length, List.length_cons]
    ring

/-- A claim on `2^n` words has `90 + 24 n` bytes. -/
theorem claimBytes_length (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    (claimBytes shape commitment claim).length = 90 + 24 * shape.n := by
  rw [claimBytes_eq]
  simp only [List.length_cons, List.length_append, digestBytes_length, length_flatMap_elementBytes,
    Vector.length_toList, List.length_nil]
  ring

/-- The commitment `decodeClaim` reads: the root's bytes, then element `0` of the rest. -/
def decodedCommitment (root rest : Bytes) : Commitment := ⟨digestOfBytes root, elementAt rest 0⟩

/-- The claim on `2^n` words `decodeClaim` reads after the root: elements `1` to `n` of the rest,
then element `n + 1`. -/
def decodedClaim (n : ℕ) (rest : Bytes) : PcsClaim n :=
  ⟨Vector.ofFn fun j ↦ elementAt rest (j + 1), elementAt rest (n + 1)⟩

/-- **`decodeClaim` past the header**: the root's `40` bytes, then the shape, the commitment and
the claim read, kept if the shape is valid and they encode to the bytes. -/
theorem decodeClaim_cons (logInvRate : ℕ) (v n : UInt8) (rest : Bytes) :
    decodeClaim logInvRate (v :: n :: rest) =
      (takeBytes 40 rest).bind fun p ↦
        if Shape.Valid ⟨n.toNat, logInvRate⟩ ∧
            claimBytes ⟨n.toNat, logInvRate⟩ (decodedCommitment p.1 p.2)
              (decodedClaim n.toNat p.2) = v :: n :: rest then
          some ⟨⟨n.toNat, logInvRate⟩, decodedCommitment p.1 p.2, decodedClaim n.toNat p.2⟩
        else none := by
  show ((takeBytes 40 rest).bind fun p ↦
      Option.bind (guard (Shape.Valid ⟨n.toNat, logInvRate⟩ ∧
        claimBytes ⟨n.toNat, logInvRate⟩ (decodedCommitment p.1 p.2)
          (decodedClaim n.toNat p.2) = v :: n :: rest)) fun _ ↦
        some (⟨⟨n.toNat, logInvRate⟩, decodedCommitment p.1 p.2, decodedClaim n.toNat p.2⟩ :
          (shape : Shape) × Commitment × PcsClaim shape.n)) = _
  rcases takeBytes 40 rest with _ | ⟨root, rest'⟩
  · rfl
  · simp only [Option.bind_some, guard]
    split <;> rfl

/-- **What `decodeClaim` returns encodes to its input**, at a valid shape of the rate exponent. -/
theorem decodeClaim_eq_some {logInvRate : ℕ} {bytes : Bytes} {shape : Shape}
    {commitment : Commitment} {claim : PcsClaim shape.n}
    (h : decodeClaim logInvRate bytes = some ⟨shape, commitment, claim⟩) :
    shape.logInvRate = logInvRate ∧ shape.Valid ∧ claimBytes shape commitment claim = bytes := by
  rcases bytes with _ | ⟨v, _ | ⟨n, rest⟩⟩
  · simp [decodeClaim] at h
  · simp [decodeClaim] at h
  · rw [decodeClaim_cons] at h
    rcases ht : takeBytes 40 rest with _ | ⟨root, rest'⟩
    · rw [ht] at h
      cases h
    · rw [ht, Option.bind_some] at h
      split_ifs at h with hc
      cases h
      exact ⟨rfl, hc.1, hc.2⟩

/-- **The bytes of a claim at a valid shape decode to it.** -/
theorem decodeClaim_claimBytes (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (hv : shape.Valid) :
    decodeClaim shape.logInvRate (claimBytes shape commitment claim) =
      some ⟨shape, commitment, claim⟩ := by
  obtain ⟨n, logInvRate⟩ := shape
  obtain ⟨point, value⟩ := claim
  have hn : n.toUInt8.toNat = n := by
    have h32 : n ≤ maxVariables := hv.2.1
    simp only [Nat.toUInt8, UInt8.toNat_ofNat', maxVariables] at h32 ⊢
    omega
  have hlen : (commitment.oodValue :: (point.toList ++ [value])).length = n + 2 := by simp
  have hc : decodedCommitment (digestBytes commitment.root)
      ((commitment.oodValue :: (point.toList ++ [value])).flatMap elementBytes) = commitment := by
    rw [decodedCommitment, digestOfBytes_digestBytes, elementAt_flatMap _ 0 (by omega)]
    rfl
  have hcl : decodedClaim n
      ((commitment.oodValue :: (point.toList ++ [value])).flatMap elementBytes) =
        ⟨point, value⟩ := by
    refine congrArg₂ PcsClaim.mk (Vector.ext fun j hj ↦ ?_) ?_
    · rw [Vector.getElem_ofFn, elementAt_flatMap _ (j + 1) (by omega), List.getElem_cons_succ,
        List.getElem_append_left (by simpa using hj), Vector.getElem_toList]
    · rw [elementAt_flatMap _ (n + 1) (by omega), List.getElem_cons_succ]
      simp [List.getElem_append_right]
  have ht := takeBytes_append (pre := digestBytes commitment.root)
    ((commitment.oodValue :: (point.toList ++ [value])).flatMap elementBytes)
  rw [digestBytes_length] at ht
  rw [claimBytes_eq, decodeClaim_cons, ht, Option.bind_some]
  generalize hm : n.toUInt8.toNat = m
  obtain rfl : m = n := hm.symm.trans hn
  rw [hc, hcl, ite_eq_left ⟨hv, claimBytes_eq _ _ _⟩]

/-! ## The verifier on bytes -/

section Verify

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **The verifier on a claim's bytes is the verifier on the claim**, at a valid shape. -/
theorem verifyBytesWith_claimBytes (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (hv : shape.Valid) (proof : Bytes) :
    verifyBytesWith π shape.logInvRate (claimBytes shape commitment claim) proof =
      verifyWith π shape commitment claim proof := by
  rw [verifyBytesWith, decodeClaim_claimBytes shape commitment claim hv]

end Verify

/-- **The verifier on bytes accepts exactly the bytes of a claim it accepts**, at a valid shape of
the rate exponent. -/
theorem verifyBytesWith_eq_true_iff (F : KeccakState → Id KeccakState) (logInvRate : ℕ)
    (bytes proof : Bytes) :
    verifyBytesWith (M := Id) F logInvRate bytes proof = true ↔
      ∃ (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n),
        shape.logInvRate = logInvRate ∧ shape.Valid ∧ claimBytes shape commitment claim = bytes ∧
          verifyWith (M := Id) F shape commitment claim proof = true := by
  constructor
  · intro h
    rw [verifyBytesWith] at h
    rcases hd : decodeClaim logInvRate bytes with _ | ⟨shape, commitment, claim⟩
    · rw [hd] at h
      exact absurd h (by simp [pure])
    · rw [hd] at h
      obtain ⟨h1, h2, h3⟩ := decodeClaim_eq_some hd
      exact ⟨shape, commitment, claim, h1, h2, h3, h⟩
  · rintro ⟨shape, commitment, claim, rfl, hv, rfl, h⟩
    rw [verifyBytesWith_claimBytes F shape commitment claim hv]
    exact h

end LeanPcs

end
