/-
  LeanVM.Guest.B1.Sig.XmssHonestP

  `verify_lean_xmss`'s prologue and digest at the honest words: the hinted words, the range rows,
  the claim's stores and the digest's row.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestWords
public import LeanVM.Guest.B1.Sig.XmssDigest
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The prologue and the digest, honestly
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Prover
  LeanVM.Guest.Ref LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Verifier
open HashSig LeanXmss

@[expose] public section

section P

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

theorem xd_len_P : (xdP pk).length = 20 := by simp [xdP]

theorem xd_len_root : (xdRoot pk).length = 20 := by simp [xdRoot]

theorem xd_len_msg : m.bytes.toList.length = 40 := by simp

theorem xd_len_R : (xdR sig).length = 20 := by
  have h : sig.bytes.toList.length = 2260 := Vector.length_toList
  simp [xdR, h]

/-- **The claim's hint**, word by word. -/
theorem claimHint_eq {root P msg : List UInt8} (hp : P.length = 20) (hm : msg.length = 40) :
    claimHint root P msg = [lowBytesWord (P.take 4), lowBytesWord ((P.drop 4).take 4),
      lowBytesWord ((P.drop 8).take 4), lowBytesWord ((P.drop 12).take 4),
      lowBytesWord ((P.drop 16).take 4), lowBytesWord (root.drop 16), lowBytesWord (root.take 8),
      lowBytesWord ((root.drop 8).take 8), lowBytesWord (msg.take 8),
      lowBytesWord ((msg.drop 8).take 8), lowBytesWord ((msg.drop 16).take 8),
      lowBytesWord ((msg.drop 24).take 8), lowBytesWord ((msg.drop 32).take 8)] := by
  simp [claimHint, Sphincs.chunks, hp, hm, List.range_succ]

theorem chunk_length {l : List UInt8} {k i : ℕ} (h : k * (i + 1) ≤ l.length) :
    ((l.drop (k * i)).take k).length = k := by
  simp only [List.length_take, List.length_drop]
  rw [Nat.mul_succ] at h
  omega

/-- The honest hint's numbers. -/
def xdHint (pk : PublicKey) (m : Message) : Hint :=
  ⟨fun i ↦ lowNum (((xdP pk).drop (4 * i)).take 4), lowNum ((xdRoot pk).drop 16),
    lowNum ((xdRoot pk).take 8), lowNum (((xdRoot pk).drop 8).take 8),
    fun i ↦ lowNum ((m.bytes.toList.drop (8 * i)).take 8)⟩

theorem xdHint_ok : (xdHint pk m).Ok := by
  have hp : ∀ i < 5, (lowNum (((xdP pk).drop (4 * i)).take 4)) < 2 ^ 32 := fun i hi ↦ by
    have hl := chunk_length (l := xdP pk) (k := 4) (i := i) (by rw [xd_len_P]; omega)
    have := (lowBytesWord_eq (c := ((xdP pk).drop (4 * i)).take 4) (by omega)).2.1
    rw [hl] at this
    norm_num at this
    exact this
  refine ⟨hp, ?_, ?_, ?_, fun i hi ↦ ?_⟩
  · have hl : ((xdRoot pk).drop 16).length = 4 := by simp [xd_len_root]
    have := (lowBytesWord_eq (c := (xdRoot pk).drop 16) (by omega)).2.1
    rw [hl] at this
    norm_num at this
    exact this
  · have hl : ((xdRoot pk).take 8).length = 8 := by simp [xd_len_root]
    have := (lowBytesWord_eq (c := (xdRoot pk).take 8) (by omega)).2.1
    rw [hl] at this
    norm_num at this
    exact this
  · have hl : (((xdRoot pk).drop 8).take 8).length = 8 := by simp [xd_len_root]
    have := (lowBytesWord_eq (c := ((xdRoot pk).drop 8).take 8) (by omega)).2.1
    rw [hl] at this
    norm_num at this
    exact this
  · have hl := chunk_length (l := m.bytes.toList) (k := 8) (i := i) (by rw [xd_len_msg]; omega)
    have := (lowBytesWord_eq (c := (m.bytes.toList.drop (8 * i)).take 8) (by omega)).2.1
    rw [hl] at this
    norm_num at this
    exact this

/-- A chunk's number has its bytes. -/
theorem leBytes_chunk {l : List UInt8} {k i : ℕ} (hk : k ≤ 8) (h : k * (i + 1) ≤ l.length) :
    leBytes (lowNum ((l.drop (k * i)).take k)) k = (l.drop (k * i)).take k := by
  have hl := chunk_length h
  have := (lowBytesWord_eq (c := (l.drop (k * i)).take k) (by omega)).2.2
  rwa [hl] at this

theorem xdHint_pBytes : (xdHint pk m).pBytes = xdP pk := by
  have h : ∀ i < 5, leBytes (lowNum (((xdP pk).drop (4 * i)).take 4)) 4 =
      ((xdP pk).drop (4 * i)).take 4 := fun i hi ↦
    leBytes_chunk (by omega) (by rw [xd_len_P]; omega)
  have hc := take_eq_flatMap_chunks (xdP pk) 4 5
  rw [List.take_of_length_le (by rw [xd_len_P])] at hc
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append] at hc
  refine Eq.trans ?_ hc.symm
  show leBytes (lowNum (((xdP pk).drop (4 * 0)).take 4)) 4 ++ leBytes (lowNum (((xdP pk).drop (4 * 1)).take 4)) 4 ++
    leBytes (lowNum (((xdP pk).drop (4 * 2)).take 4)) 4 ++ leBytes (lowNum (((xdP pk).drop (4 * 3)).take 4)) 4 ++
    leBytes (lowNum (((xdP pk).drop (4 * 4)).take 4)) 4 = _
  rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num)]
  simp only [List.append_assoc, Nat.mul_zero, List.drop_zero]

theorem xdHint_rootBytes : (xdHint pk m).rootBytes = xdRoot pk := by
  have h0 := leBytes_chunk (l := xdRoot pk) (k := 8) (i := 0) (by norm_num) (by rw [xd_len_root]; omega)
  have h1 := leBytes_chunk (l := xdRoot pk) (k := 8) (i := 1) (by norm_num) (by rw [xd_len_root]; omega)
  have h2 : leBytes (lowNum ((xdRoot pk).drop 16)) 4 = (xdRoot pk).drop 16 := by
    have hl : ((xdRoot pk).drop 16).length = 4 := by simp [xd_len_root]
    have := (lowBytesWord_eq (c := (xdRoot pk).drop 16) (by omega)).2.2
    rwa [hl] at this
  simp only [Nat.mul_zero, List.drop_zero, Nat.mul_one] at h0 h1
  show leBytes (lowNum ((xdRoot pk).take 8)) 8 ++ leBytes (lowNum (((xdRoot pk).drop 8).take 8)) 8 ++
    leBytes (lowNum ((xdRoot pk).drop 16)) 4 = _
  have e : ((xdRoot pk).drop 8).take 8 ++ (xdRoot pk).drop 16 = (xdRoot pk).drop 8 := by
    rw [show (xdRoot pk).drop 16 = ((xdRoot pk).drop 8).drop 8 by rw [List.drop_drop],
      List.take_append_drop]
  rw [h0, h1, h2, List.append_assoc, e, List.take_append_drop]

theorem xdHint_msgBytes : (xdHint pk m).msgBytes = m.bytes.toList := by
  have h : ∀ i < 5, leBytes (lowNum ((m.bytes.toList.drop (8 * i)).take 8)) 8 =
      (m.bytes.toList.drop (8 * i)).take 8 := fun i hi ↦
    leBytes_chunk (by omega) (by rw [xd_len_msg]; omega)
  have hc := take_eq_flatMap_chunks m.bytes.toList 8 5
  rw [List.take_of_length_le (by rw [xd_len_msg])] at hc
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append] at hc
  refine Eq.trans ?_ hc.symm
  show leBytes (lowNum ((m.bytes.toList.drop (8 * 0)).take 8)) 8 ++
    leBytes (lowNum ((m.bytes.toList.drop (8 * 1)).take 8)) 8 ++
    leBytes (lowNum ((m.bytes.toList.drop (8 * 2)).take 8)) 8 ++
    leBytes (lowNum ((m.bytes.toList.drop (8 * 3)).take 8)) 8 ++
    leBytes (lowNum ((m.bytes.toList.drop (8 * 4)).take 8)) 8 = _
  rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num)]
  simp only [List.append_assoc, Nat.mul_zero, List.drop_zero]

/-- **The hint's words**: the claim's hint, `R`'s last four bytes. -/
theorem xdHint_words : (xdHint pk m).Words (fun i ↦ xHonest rd p pk e m sig (.h i))
    (xHonest rd p pk e m sig (.rnd 1)) (lowNum (((xdR sig).drop 16).take 4)) := by
  have hc := claimHint_eq (root := xdRoot pk) (xd_len_P (pk := pk)) (xd_len_msg (m := m))
  have hH : ∀ i, xHonest rd p pk e m sig (.h i) = (claimHint (xdRoot pk) (xdP pk) m.bytes.toList).getD i 0 :=
    fun _ ↦ rfl
  have lw : ∀ (c : List UInt8), c.length ≤ 8 → lowBytesWord c = word (lowNum c) 0 := fun c hc ↦
    (lowBytesWord_eq hc).1
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_, fun i hi ↦ ?_, ?_⟩
  · rw [hH, hc]
    interval_cases i <;>
      · simp only [xdHint, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, List.drop_zero]
        exact lw _ (by simp)
  · rw [hH, hc]
    exact lw _ (by simp [xd_len_root])
  · rw [hH, hc]
    exact lw _ (by simp [xd_len_root])
  · rw [hH, hc]
    exact lw _ (by simp [xd_len_root])
  · rw [hH, hc]
    interval_cases i <;>
      · simp only [xdHint, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, List.drop_zero]
        exact lw _ (by simp)
  · exact lw _ (by simp)

end P

end
end LeanVM.Guest.B1.Sig
