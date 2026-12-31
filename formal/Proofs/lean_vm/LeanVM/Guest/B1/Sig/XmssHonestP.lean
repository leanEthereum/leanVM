/-
  LeanVM.Guest.B1.Sig.XmssHonestP

  `verify_lean_xmss`'s prologue and digest at the honest words: the hinted words, the range rows,
  the claim's stores and the digest's row.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestWords
public import LeanVM.Guest.B1.Sig.XmssDigest
public import Security.GuestSoundness
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The prologue and the digest, honestly

`xdWords`: the honest words are what the rows read (`XmssWords`), for the numbers `xdHint` of the
claim's hint. So the prologue's commands hold, and the digest's row (`digest_row`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open HashSig LeanXmss
open LeanVM.Guest.Prover

@[expose] public section

section P

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

theorem xd_len_P : (xdP pk).length = 20 := by simp [xdP]

theorem xd_len_root : (xdRoot pk).length = 20 := by simp [xdRoot]

theorem xd_len_msg : m.bytes.toList.length = 40 := by simp

theorem xd_len_R : (xdR sig).length = 20 := by
  have h : sig.bytes.toList.length = 2264 := Vector.length_toList
  simp [xdR, h]

/-- **The claim's hint**, word by word. -/
theorem claimHint_eq {root P msg : List UInt8} (h : root.length ≤ 20) :
    claimHint root P msg = [lowBytesWord (P.take 4), lowBytesWord ((P.drop 4).take 4),
      lowBytesWord ((P.drop 8).take 4), lowBytesWord ((P.drop 12).take 4),
      lowBytesWord ((P.drop 16).take 4), lowBytesWord (root.drop 16), lowBytesWord (root.take 8),
      lowBytesWord ((root.drop 8).take 8), lowBytesWord (msg.take 8),
      lowBytesWord ((msg.drop 8).take 8), lowBytesWord ((msg.drop 16).take 8),
      lowBytesWord ((msg.drop 24).take 8), lowBytesWord ((msg.drop 32).take 8)] := by
  simp [claimHint_low h, HashSig.chunks, List.range_succ]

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
theorem xdHint_words : (xdHint pk m).Words (fun i ↦ xHonestAt rd p pk e m sig (.h i))
    (xHonestAt rd p pk e m sig (.rnd 1)) (lowNum ((xdR sig).drop 16)) := by
  have hc := claimHint_eq (root := xdRoot pk) (P := xdP pk) (msg := m.bytes.toList) (Nat.le_of_eq xd_len_root)
  have hH : ∀ i, xHonestAt rd p pk e m sig (.h i) = (claimHint (xdRoot pk) (xdP pk) m.bytes.toList).getD i 0 :=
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
  · exact lw _ (by simp [xd_len_R])

/-- The number of `R`'s last four bytes. -/
def xdRn (sig : Signature) : ℕ := lowNum ((xdR sig).drop 16)

theorem xdRn_spec : xdRn sig < 2 ^ 32 ∧ leBytes (xdRn sig) 4 = (xdR sig).drop 16 := by
  have hl : ((xdR sig).drop 16).length = 4 := by simp [xd_len_R]
  have := (lowBytesWord_eq (c := (xdR sig).drop 16) (by omega)).2
  rwa [hl] at this

/-- **The honest words are what the rows read.** -/
theorem xdWords : XmssWords (xHonestAt rd p pk e m sig) (xdHint pk m) (xdRn sig) e.val :=
  ⟨xdHint_ok, xdHint_words, xdRn_spec.1, e.isLt, fun _ _ ↦ rfl⟩

/-! ### The hinted words are in `K` -/

theorem isInK_zero' : IsInK (0 : E) := (isInK_iff _).mpr ⟨0, ofK_zero.symm⟩

theorem isInK_lowBytesWord (c : List UInt8) : IsInK (lowBytesWord c) := ofK_isInK _

theorem isInK_getD {l : List E} (h : ∀ x ∈ l, IsInK x) (i : ℕ) : IsInK (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : l[i]? with _ | x
  · exact isInK_zero'
  · exact h x (List.mem_of_getElem? hi)

theorem xdH_inK (i : ℕ) : IsInK (xdH pk m i) := by
  unfold xdH
  rw [claimHint_eq xd_len_root.le]
  refine isInK_getD ?_ i
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨isInK_lowBytesWord _, isInK_lowBytesWord _, isInK_lowBytesWord _, isInK_lowBytesWord _,
    isInK_lowBytesWord _, isInK_lowBytesWord _, isInK_lowBytesWord _, isInK_lowBytesWord _,
    isInK_lowBytesWord _, isInK_lowBytesWord _, isInK_lowBytesWord _, isInK_lowBytesWord _,
    isInK_lowBytesWord _⟩

/-- **The hinted words are in `K`.** -/
theorem xInK_holds : Cmd.SatList rd (xHonestAt rd p pk e m sig) xInK := by
  have hH : ∀ i, xHonestAt rd p pk e m sig (.h i) = xdH pk m i := fun _ ↦ rfl
  simp only [xInK, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun k _ _ ↦ ?_, ?_⟩
  · simp only [Cmd.SatList, Cmd.Sat, Tm.eval, and_true, hH]
    exact ⟨xdH_inK _, xdH_inK _⟩
  · exact ⟨⟨xdH_inK _, isInK_lowBytesWord _⟩, trivial⟩

/-! ### The range row -/

/-- **The range row holds.** -/
theorem xRange_holds : xRange.Sat rd (xHonestAt rd p pk e m sig) := by
  have c := xdWords (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
  have hp : ∀ i < 5, ∃ n < 2 ^ 32, (xh i).eval (xHonestAt rd p pk e m sig) = word n 0 :=
    fun i hi ↦ ⟨_, c.ok.p i hi, c.words.p i hi⟩
  refine rangeRow_complete (by decide) ?_ rfl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨hp 0 (by decide), hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide),
    _, c.rn_lt, c.words.r⟩

/-! ### The claim's cells -/

theorem xdHint_claimCells_limb2 (h : Hint) : ∀ c ∈ h.claimCells, c.limb 2 = 0 := by
  intro c hc
  simp only [Hint.claimCells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The claim's cells** are the hint's. -/
theorem xdHint_cells : cellsOfBytes (Node.LeanXmssClaim.bytes (pk, m)) = (xdHint pk m).claimCells := by
  have h : Node.LeanXmssClaim.bytes (pk, m) = cellsBytes (xdHint pk m).claimCells := by
    rw [Hint.claimCells_bytes xdHint_ok, xdHint_rootBytes, xdHint_pBytes, xdHint_msgBytes]
    rfl
  rw [h, cellsOfBytes_cellsBytes _ (xdHint_claimCells_limb2 _)]

/-- **The claim's stores hold** when the five words at the pointer are the claim's cells. -/
theorem xClaim_holds (hc : ∀ i < 5, LoadHolds rd p i ((cellsOfBytes (Node.LeanXmssClaim.bytes (pk, m))).getD i 0)) :
    Cmd.SatList rd (xHonestAt rd p pk e m sig) xClaim := by
  have hg := (xdHint_words (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)).gsig_eq
    (xdHint_ok (pk := pk) (m := m))
  rw [← xdHint_cells (pk := pk) (m := m)] at hg
  have h0 := hc 0 (by norm_num)
  have h1 := hc 1 (by norm_num)
  have h2 := hc 2 (by norm_num)
  have h3 := hc 3 (by norm_num)
  have h4 := hc 4 (by norm_num)
  rw [← hg] at h0 h1 h2 h3 h4
  exact ⟨h0, h1, h2, h3, h4, trivial⟩

/-! ### The digest's row -/

/-- **The digest's row holds.** -/
theorem xDigCmd_holds : xDigCmd.Sat rd (xHonestAt rd p pk e m sig) := by
  refine (xdWords.digest_row xdHint_msgBytes.symm).mpr ⟨rfl, ?_⟩
  have hR : cellBytes (xHonestAt rd p pk e m sig (.rnd 0)) ++ leBytes (xdRn sig) 4 = xdR sig := by
    rw [show xHonestAt rd p pk e m sig (.rnd 0) = cellOfBytes ((xdR sig).take 16) from rfl, cellBytes_cellOfBytes,
      padN_of_length (by simp [xd_len_R]), xdRn_spec.2, List.take_append_drop]
  rw [hR, xdHint_pBytes, xdHint_rootBytes]
  rfl

end P

end
end LeanVM.Guest.B1.Sig
