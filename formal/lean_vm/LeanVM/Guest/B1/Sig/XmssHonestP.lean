/-
  LeanVM.Guest.B1.Sig.XmssHonestP

  `verify_lean_xmss`'s prologue and digest at the honest words: the hinted words, the range rows,
  the claim's stores and the digest's row.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestWords
public import LeanVM.Guest.B1.Sig.XmssDigest
public import LeanVM.Guest.B1.Sig.Addr
public import LeanVM.Guest.B1.Sig.XmssHonestPre
public import LeanVM.Guest.B1.Sig.XmssHonestEnc
public import Statement.LeanVmGuest
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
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

theorem rn_lt : lowNum (((xdR sig).drop 16).take 4) < 2 ^ 32 := by
  have hl : (((xdR sig).drop 16).take 4).length = 4 := by simp [xd_len_R]
  have := (lowBytesWord_eq (c := ((xdR sig).drop 16).take 4) (by omega)).2.1
  rw [hl] at this
  norm_num at this
  exact this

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
  rw [claimHint_eq (xd_len_P (pk := pk)) (xd_len_msg (m := m))]
  refine isInK_getD ?_ i
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨isInK_lowBytesWord _, isInK_lowBytesWord _, isInK_lowBytesWord _, isInK_lowBytesWord _,
    isInK_lowBytesWord _, isInK_lowBytesWord _, isInK_lowBytesWord _, isInK_lowBytesWord _,
    isInK_lowBytesWord _, isInK_lowBytesWord _, isInK_lowBytesWord _, isInK_lowBytesWord _,
    isInK_lowBytesWord _⟩

theorem edge_inK (v : List UInt8) (j : ℕ) : IsInK ((keyStream v).2.getD j 0) := by
  unfold keyStream
  refine isInK_getD ?_ j
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨isInK_lowBytesWord _, isInK_lowBytesWord _⟩

/-- **The hinted words are in `K`.** -/
theorem xInK_holds : Cmd.SatList rd (xHonest rd p pk e m sig) xInK := by
  have hH : ∀ i, xHonest rd p pk e m sig (.h i) = xdH pk m i := fun _ ↦ rfl
  simp only [xInK, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun k _ _ ↦ ?_, ?_⟩
  · simp only [Cmd.SatList, Cmd.Sat, Tm.eval, and_true, hH]
    exact ⟨xdH_inK _, xdH_inK _⟩
  · simp only [Cmd.SatList, Cmd.Sat, Tm.eval, and_true, hH]
    exact ⟨⟨xdH_inK _, isInK_lowBytesWord _⟩, edge_inK _ 0, edge_inK _ 1⟩

/-! ### The range rows -/

/-- `y` times a word of `K` has a zero top limb and its limb `1` the word's. -/
theorem y_mul_ofK (k : K) : y * ofK k = E.ofLimbs 0 k 0 := by
  have := ofK_add_y_mul_ofK (0 : K) k
  rwa [ofK_zero, zero_add] at this

theorem y_mul_lowBytesWord_limb1 (c : List UInt8) :
    (y * lowBytesWord c).limb 1 = K.ofLane (littleEndianLane c 0) := by
  show (y * ofK _).limb 1 = _
  rw [y_mul_ofK]
  rfl

theorem y_mul_limb2 {x : E} (hx : IsInK x) : (y * x).limb 2 = 0 := by
  obtain ⟨k, rfl⟩ := (isInK_iff _).mp hx
  rw [y_mul_ofK]
  rfl

/-- **A range row holds** when its reads are canonical and its output cells hold its value. -/
theorem xRangeRow_sat {ρ : XName → E} {ua ub : Tm XName} {u16 : Option (Tm XName)} {o0 o1 : XName}
    (ha : ((((u16.map (Tm.mul yT)).getD (kn 0)).eval ρ).limb 1).lane >>> 16 = 0)
    (hat : (((u16.map (Tm.mul yT)).getD (kn 0)).eval ρ).limb 2 = 0)
    (hs : SlotTail (ua.eval ρ)) (hu : SlotTail (ub.eval ρ)) (hua : (ua.eval ρ).limb 2 = 0)
    (hub : (ub.eval ρ).limb 2 = 0) (ho0 : (ρ o0).limb 2 = 0) (ho1 : (ρ o1).limb 2 = 0)
    (hp : placedBytes 0 [ρ o0, ρ o1] =
      xdSpare (((u16.map (Tm.mul yT)).getD (kn 0)).eval ρ) (ua.eval ρ) (ub.eval ρ)) :
    Cmd.Sat rd ρ (xRangeRow ua ub u16 [.v o0, .v o1]) := by
  have hins : ([kn 0, kn 0, (u16.map (Tm.mul yT)).getD (kn 0), kn 0, kn 0, kn 0, kn 0, kn 0, kn 0] ++
      zeroRun ++ [kn 0, ua, kn 0, ub] : List (Tm XName)).map (Tm.eval ρ) =
      valWords (word 0 0) (word 0 0) (((u16.map (Tm.mul yT)).getD (kn 0)).eval ρ) (word 0 0) (word 0 0)
        (word 0 0) (word 0 0) (word 0 0) (ua.eval ρ) (word 0 0) (ub.eval ρ) := rfl
  refine ⟨by simp [zeroRun], by simp [keccakOutCount, thFlags_written, placedCells, keccakValueBytes], ?_⟩
  rw [hins]
  refine (valRow_iff (thFlags_val 0)).mpr ⟨valWords_tops rfl rfl hat rfl rfl rfl rfl rfl hua rfl hub,
    ⟨ha, rfl, hs, hu⟩, ?_⟩
  refine (keccakWrites_placed (thFlags_place 0)).mpr ⟨?_, ?_⟩
  · intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ho0
    · exact ho1
  · exact hp

theorem zero_shr16 : ((word 0 0 : E).limb 1).lane >>> 16 = 0 := by decide

theorem xdH_slotTail {i : ℕ} (hi : i < 6) : SlotTail (xdH pk m i) := by
  unfold xdH
  rw [claimHint_eq (xd_len_P (pk := pk)) (xd_len_msg (m := m))]
  have hr : ((xdRoot pk).drop 16).length ≤ 4 := by simp [xd_len_root]
  interval_cases i <;> exact slotTail_lowBytesWord (by simp [xd_len_root])

theorem xdH_limb2 (i : ℕ) : (xdH pk m i).limb 2 = 0 := (xdH_inK i).2

theorem xdSpare_length (a ua ub : E) : (xdSpare a ua ub).length = 20 := length_outputValue _

/-- **The range rows hold.** -/
theorem xRanges_holds : Cmd.SatList rd (xHonest rd p pk e m sig) xRanges := by
  have hH : ∀ i, xHonest rd p pk e m sig (.h i) = xdH pk m i := fun _ ↦ rfl
  have hsp : ∀ j, xHonest rd p pk e m sig (.spare j) =
      (bytesCells (xdSpare (xdRangeIn pk e m sig (j / 2)).1 (xdRangeIn pk e m sig (j / 2)).2.1
        (xdRangeIn pk e m sig (j / 2)).2.2)).getD (j % 2) 0 := fun _ ↦ rfl
  have hspP : ∀ r, placedBytes 0 [xHonest rd p pk e m sig (.spare (2 * r)),
      xHonest rd p pk e m sig (.spare (2 * r + 1))] = xdSpare (xdRangeIn pk e m sig r).1
        (xdRangeIn pk e m sig r).2.1 (xdRangeIn pk e m sig r).2.2 := fun r ↦ by
    rw [hsp, hsp, show 2 * r / 2 = r by omega, show (2 * r + 1) / 2 = r by omega,
      show 2 * r % 2 = 0 by omega, show (2 * r + 1) % 2 = 1 by omega]
    exact placedBytes_bytesCells (xdSpare_length _ _ _)
  have hso : ∀ j, (xHonest rd p pk e m sig (.spare j)).limb 2 = 0 := fun j ↦ by
    rw [hsp]
    exact bytesCells_limb2' _ _
  have hr1 : (xHonest rd p pk e m sig (.rnd 1)) = lowBytesWord (((xdR sig).drop 16).take 4) := rfl
  obtain ⟨c, hc, hedge⟩ := keyStream_edge1 (length_xdEnds pk e m sig)
  have he1 : xHonest rd p pk e m sig (.edge 1) = lowBytesWord c := hedge
  have hnone : (((kn 0 : Tm XName)).eval (xHonest rd p pk e m sig)).limb 2 = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · refine xRangeRow_sat ?_ ?_ ?_ ?_ ?_ ?_ (hso 0) (hso 1) ?_
    · show (((y * xHonest rd p pk e m sig (.edge 1))).limb 1).lane >>> 16 = 0
      rw [he1, y_mul_lowBytesWord_limb1]
      exact leLane_shr16 hc
    · show ((y * xHonest rd p pk e m sig (.edge 1))).limb 2 = 0
      rw [he1]
      exact y_mul_limb2 (isInK_lowBytesWord _)
    · exact xdH_slotTail (pk := pk) (m := m) (i := 0) (by norm_num)
    · exact xdH_slotTail (pk := pk) (m := m) (i := 1) (by norm_num)
    · exact xdH_limb2 (pk := pk) (m := m) 0
    · exact xdH_limb2 (pk := pk) (m := m) 1
    · have := hspP 0
      exact this
  · refine xRangeRow_sat ?_ ?_ ?_ ?_ ?_ ?_ (hso 2) (hso 3) ?_
    · exact zero_shr16
    · exact hnone
    · exact xdH_slotTail (pk := pk) (m := m) (i := 2) (by norm_num)
    · exact xdH_slotTail (pk := pk) (m := m) (i := 3) (by norm_num)
    · exact xdH_limb2 (pk := pk) (m := m) 2
    · exact xdH_limb2 (pk := pk) (m := m) 3
    · exact hspP 1
  · refine xRangeRow_sat ?_ ?_ ?_ ?_ ?_ ?_ (hso 4) (hso 5) ?_
    · exact zero_shr16
    · exact hnone
    · exact xdH_slotTail (pk := pk) (m := m) (i := 4) (by norm_num)
    · exact xdH_slotTail (pk := pk) (m := m) (i := 5) (by norm_num)
    · exact xdH_limb2 (pk := pk) (m := m) 4
    · exact xdH_limb2 (pk := pk) (m := m) 5
    · exact hspP 2
  · refine xRangeRow_sat ?_ ?_ ?_ ?_ ?_ ?_ (hso 6) (hso 7) ?_
    · exact zero_shr16
    · exact hnone
    · exact slotTail_lowBytesWord (c := ((xdR sig).drop 16).take 4) (by simp)
    · exact slotTail_zero
    · exact lowBytesWord_limb2 (((xdR sig).drop 16).take 4)
    · rfl
    · exact hspP 3

/-! ### The claim's cells -/

/-- A cell with a zero top limb is the cell of its sixteen bytes and any bytes after. -/
theorem xh_cellOfBytes_cellBytes (c : E) (hc : c.limb 2 = 0) (rest : List UInt8) :
    cellOfBytes (cellBytes c ++ rest) = c := by
  have e0 : littleEndianLane (cellBytes c ++ rest) 0 = (c.limb 0).lane := by
    simpa [cellBytes, K.toBytes, List.append_assoc] using
      leLane_wordBytes_append (c.limb 0).lane (wordBytes (c.limb 1).lane ++ rest)
  have e1 : littleEndianLane (cellBytes c ++ rest) 1 = (c.limb 1).lane := by
    rw [leLane_succ]
    simpa [cellBytes, K.toBytes, List.append_assoc, List.drop_left' (length_wordBytes _)] using
      leLane_wordBytes_append (c.limb 1).lane rest
  rw [cellOfBytes, e0, e1]
  exact (eq_ofLimbs_of_limb2 hc).symm

/-- The cells of the bytes of cells with zero top limbs are the cells. -/
theorem xh_cellsOfBytes_cellsBytes (cs : List E) (h : ∀ c ∈ cs, c.limb 2 = 0) :
    cellsOfBytes (cellsBytes cs) = cs := by
  apply List.ext_getElem
  · simp [cellsOfBytes]
  · intro i h1 h2
    have hi : i < cs.length := h2
    simp only [cellsOfBytes, List.getElem_map, List.getElem_range]
    rw [← cellsBytes_drop cs i, List.drop_eq_getElem_cons hi, cellsBytes_cons,
      xh_cellOfBytes_cellBytes _ (h _ (List.getElem_mem hi))]

theorem xdHint_claimCells_limb2 (h : Hint) : ∀ c ∈ h.claimCells, c.limb 2 = 0 := by
  intro c hc
  simp only [Hint.claimCells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The claim's cells** are the hint's. -/
theorem xdHint_cells : cellsOfBytes (Node.LeanXmssClaim.bytes (pk, m)) = (xdHint pk m).claimCells := by
  have h : Node.LeanXmssClaim.bytes (pk, m) = cellsBytes (xdHint pk m).claimCells := by
    rw [Hint.claimCells_bytes xdHint_ok, xdHint_rootBytes, xdHint_pBytes, xdHint_msgBytes]
    rfl
  rw [h, xh_cellsOfBytes_cellsBytes _ (xdHint_claimCells_limb2 _)]

/-- **The claim's stores hold** when the five words at the pointer are the claim's cells. -/
theorem xClaim_holds (hc : ∀ i < 5, LoadHolds rd p i ((cellsOfBytes (Node.LeanXmssClaim.bytes (pk, m))).getD i 0)) :
    Cmd.SatList rd (xHonest rd p pk e m sig) xClaim := by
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

theorem xh_frame0_word : wordN (guest_const% LX_FRAME0) = word (2 ^ 32 * 1701581312) 0 := by
  norm_num [wordN]

theorem xh_frame_word : wordN (guest_const% LX_FRAME) = cellOf 7510406945838755425 3474018400290157107 := by
  norm_num [wordN, cellOf, word, K.ofBits_zero]

theorem xh_idx_bytes {n : ℕ} (he : n < 2 ^ 32) :
    n = n % 256 + 256 * (n / 2 ^ 8 % 256) + 65536 * (n / 2 ^ 16 % 256) + 16777216 * (n / 2 ^ 24 % 256) := by
  omega

/-- **The digest's row holds.** -/
theorem xDigCmd_holds : Cmd.Sat rd (xHonest rd p pk e m sig) xDigCmd := by
  set ρ := xHonest rd p pk e m sig with hρ
  have he : e.val < 2 ^ 32 := e.isLt
  have hhis : ∀ k < 4, ρ (.his k) = word (e.val / 2 ^ (8 * k)) 0 := fun _ _ ↦ rfl
  have hw := xdHint_words (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
  have ho := xdHint_ok (pk := pk) (m := m)
  have hrn := rn_lt (sig := sig)
  have hins : ([xRnd 0, xDg1, xDg2, xDg3, cn (guest_const% LX_FRAME), xDg5, xDg6, xDg7, kClose] ++ zeroRun ++
      zeroRun : List (Tm XName)).map (Tm.eval ρ) =
      digestWords (ρ (.rnd 0)) (gdg1 (fun i ↦ ρ (.h i)) (ρ (.rnd 1))) (gdg2 (fun i ↦ ρ (.h i)))
        (gdg3 (fun i ↦ ρ (.h i)) (wordN (guest_const% LX_FRAME0))) (wordN (guest_const% LX_FRAME))
        (gdg5 (fun i ↦ ρ (.h i))) (gdg6 (fun i ↦ ρ (.h i))) (gdg7 (fun i ↦ ρ (.h i)) (xTail.eval ρ)) := rfl
  refine ⟨by simp [zeroRun], by simp [keccakOutCount, KeccakFlagBits.written, placedCells, keccakValueBytes], ?_⟩
  show KeccakHolds digestFlags (List.map (Tm.eval ρ) _) _
  rw [hins, xh_frame0_word, xh_frame_word, xh_xTail_word he hhis]
  have hD := length_xdD pk e m sig
  have hrl : (((xdR sig).drop 16).take 4).length = 4 := by simp [xd_len_R]
  have hR : littleEndianBytes 20 sig.fields.randomizer =
      cellBytes (ρ (.rnd 0)) ++ leBytes (lowNum (((xdR sig).drop 16).take 4)) 4 := by
    refine (sig_randomizer_bytes sig).trans ?_
    have h1 : cellBytes (ρ (.rnd 0)) = (xdR sig).take 16 := by
      show cellBytes (cellOfBytes ((xdR sig).take 16)) = _
      rw [cellBytes_cellOfBytes]
      exact padN_of_length (by simp [xd_len_R])
    have h2 : leBytes (lowNum (((xdR sig).drop 16).take 4)) 4 = (xdR sig).drop 16 := by
      have := (lowBytesWord_eq (c := ((xdR sig).drop 16).take 4) (by omega)).2.2
      rw [hrl] at this
      rw [this]
      exact List.take_of_length_le (by simp [xd_len_R])
    rw [h1, h2]
    exact (List.take_append_drop 16 (xdR sig)).symm
  have hP : littleEndianBytes 20 pk.fields.parameter = (xdHint pk m).pBytes :=
    (pk_parameter_bytes pk).trans xdHint_pBytes.symm
  have hroot : littleEndianBytes 20 pk.fields.root = (xdHint pk m).rootBytes :=
    (pk_root_bytes pk).trans xdHint_rootBytes.symm
  have hM : m.bytes.toList = (xdHint pk m).msgBytes := xdHint_msgBytes.symm
  refine (xmssDigest_iff (hv := fun i ↦ ρ (.h i)) (r := ρ (.rnd 1)) (d0 := ρ (.rnd 0))
    (f := 1701581312) (a := 7510406945838755425) (b := 3474018400290157107) ho hw hrn (by norm_num)
    (by norm_num) (by norm_num) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) frame_numbers
    (P := pk.fields.parameter) (root := pk.fields.root) (M := m) (R := sig.fields.randomizer) (k := e)
    hR hP hroot hM (xh_idx_bytes he)).mpr ⟨rfl, ?_, ?_⟩
  · intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  · refine (placedBytes_enc hD).trans ?_
    exact (xdD_digest pk e m sig).symm

end P




end
end LeanVM.Guest.B1.Sig
