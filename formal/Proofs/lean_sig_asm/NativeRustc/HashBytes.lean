module

public import NativeRustc.Digest
public import NativeRustc.Keccak.Hasher
public import Spec.Schemes.HashSignatures

/-!
# Keccak-256's bytes and the schemes' byte numbers

Facts that leanXMSS's and leanSPHINCS's byte models share: `hashBytes` has 32 bytes
(`length_hashBytes`); byte `q` of a byte string is a digit of the statement's big-endian number of
it (`ofBigEndian_div_mod`); and the statement's climb up a path is `pathFold` when each node is
(`climb_eq`).
-/

@[expose] public section

namespace NativeRustc

open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

/-- **Keccak-256's bytes** are 32. -/
theorem length_hashBytes (input : List UInt8) : (hashBytes input).length = 32 := by
  rw [hashBytes, show digestBytes (keccak256 input) = wordsBytes (keccak256 input).toList from rfl,
    Proof.length_wordsBytes]
  simp

/-! ## The big-endian number of bytes -/

private theorem foldl_shift (b : List UInt8) : ∀ v : Nat,
    b.foldl (fun a x ↦ 256 * a + x.toNat) v =
      v * 256 ^ b.length + b.foldl (fun a x ↦ 256 * a + x.toNat) 0 := by
  induction b with
  | nil => simp
  | cons x b ih =>
    intro v
    rw [List.foldl_cons, List.foldl_cons, ih, ih (0 * 256 + x.toNat), List.length_cons, pow_succ]
    ring

/-- The big-endian number of `a ++ b`: `a`'s shifted past `b`'s bytes, plus `b`'s. -/
theorem ofBigEndian_append (a b : List UInt8) :
    _root_.HashSig.ofBigEndian (a ++ b) =
      _root_.HashSig.ofBigEndian a * 256 ^ b.length + _root_.HashSig.ofBigEndian b := by
  simp only [_root_.HashSig.ofBigEndian, List.foldl_append]
  exact foldl_shift b _

/-- The big-endian number of `x :: b`: `x` shifted past `b`'s bytes, plus `b`'s. -/
theorem ofBigEndian_cons (x : UInt8) (b : List UInt8) :
    _root_.HashSig.ofBigEndian (x :: b) = x.toNat * 256 ^ b.length + _root_.HashSig.ofBigEndian b := by
  have := ofBigEndian_append [x] b
  simpa [_root_.HashSig.ofBigEndian] using this

/-- The big-endian number of `b` has at most `b.length` bytes. -/
theorem ofBigEndian_lt (b : List UInt8) : _root_.HashSig.ofBigEndian b < 256 ^ b.length := by
  induction b with
  | nil => simp [_root_.HashSig.ofBigEndian]
  | cons x b ih =>
    rw [ofBigEndian_cons, List.length_cons, pow_succ]
    have := x.toNat_lt
    have h256 : x.toNat ≤ 255 := by omega
    nlinarith [(by positivity : 0 < 256 ^ b.length)]

/-- **Byte `q` of `ofBigEndian e`**: the number divided by `256 ^ (L - 1 - q)`, modulo 256. -/
theorem ofBigEndian_div_mod (e : List UInt8) {L q : Nat} (hL : e.length = L) (hq : q < e.length) :
    _root_.HashSig.ofBigEndian e / 256 ^ (L - 1 - q) % 256 = e[q].toNat := by
  subst hL
  have hdrop : e.drop q = e[q] :: e.drop (q + 1) := List.drop_eq_getElem_cons hq
  have hlen : (e.drop (q + 1)).length = e.length - 1 - q := by simp; omega
  have hN : _root_.HashSig.ofBigEndian e =
      (_root_.HashSig.ofBigEndian (e.take q) * 256 + e[q].toNat) * 256 ^ (e.length - 1 - q) +
        _root_.HashSig.ofBigEndian (e.drop (q + 1)) := by
    conv_lhs => rw [← List.take_append_drop q e, hdrop]
    rw [ofBigEndian_append, ofBigEndian_cons, hlen, List.length_cons, hlen, pow_succ]
    ring
  have hB := ofBigEndian_lt (e.drop (q + 1))
  rw [hlen] at hB
  have hP : 0 < 256 ^ (e.length - 1 - q) := by positivity
  rw [hN, Nat.mul_comm _ (256 ^ _), Nat.mul_add_div hP, Nat.div_eq_of_lt hB, Nat.add_zero]
  have := e[q].toNat_lt
  omega

/-- **`climb` is `path_fold`** when each node is: the statement's climb up a Merkle path, with
`node`, is `pathFold` with `nodeM`. -/
theorem climb_eq (node nodeM : Nat → Nat → List UInt8 → List UInt8)
    (hn : ∀ z j x, node z j x = nodeM z j x) (value : List UInt8) (e : Nat)
    (path : List (List UInt8)) :
    _root_.HashSig.climb node value e path = pathFold value e path nodeM := by
  have hz : path.zipIdx = (List.range path.length).map fun z ↦ (path.getD z [], z) := by
    apply List.ext_getElem (by simp)
    intro z h1 h2
    have hz' : z < path.length := by simpa using h1
    simp [List.getD_eq_getElem?_getD, hz']
  rw [_root_.HashSig.climb, hz, List.foldl_map, pathFold]
  refine List.foldl_ext _ _ _ fun cur z _ ↦ ?_
  simp only [hn, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

end NativeRustc
