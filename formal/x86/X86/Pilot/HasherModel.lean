module

public import X86.Pilot.HasherUpdate

/-!
# A `keccak256::Hasher` value, and Keccak-256 of a byte list

The Rust's streaming hasher as a value: the state's lanes and the buffered bytes (`HasherVal`, as `self` holds them in
memory). `updM` is `Hasher::update` on that value, `finM` is `Hasher::finalize`'s permuted state, `keccak256L` the hash
of a byte list (a fresh hasher, one `update`, `finalize`). `update_val` and `finalize_val` carry the value through the
contracts of `Hasher::update` (`X86.Pilot.HasherUpdate`) and `Hasher::finalize` (`X86.Pilot.Finalize`).
-/

namespace X86.Pilot.HasherModel

open X86.Sym X86.Model.Keccak
open X86.Pilot.KeccakF (lanesAt)
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

/-- `Hasher::new()`'s state: all lanes zero. -/
def zeroState : KeccakState := Vector.replicate 25 0

/-- Lane `j` of block `t` of the stream `T`, little-endian (`block_of`). -/
def laneL (T : List UInt8) (t j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.ofBytes ((List.range 8).map fun u => T.getD (136 * t + 8 * j + u) 0))

/-- `S` after the first `t` blocks of `T` (`absorb` each). -/
def absorbL (S : KeccakState) (T : List UInt8) : Nat → KeccakState
  | 0 => S
  | t + 1 => keccakF1600 (xorBlock (absorbL S T t) (laneL T t))

/-- `Hasher::update(data)` on the hasher `(S, buf)`: the stream `buf ++ data`'s whole blocks absorbed, its tail
buffered. -/
def updM (S : KeccakState) (bs D : List UInt8) : KeccakState × List UInt8 :=
  (absorbL S (bs ++ D) ((bs ++ D).length / 136), (bs ++ D).drop (136 * ((bs ++ D).length / 136)))

/-- Byte `i` of `final_block(buf)`: the buffered bytes, `0x01` after them, `0x80` at 135. -/
def padL (bs : List UInt8) (i : Nat) : UInt8 :=
  (if i < bs.length then bs.getD i 0 else 0) ^^^ (if i = bs.length then 1 else 0) ^^^ (if i = 135 then 128 else 0)

/-- Lane `j` of the final block. -/
def padLane (bs : List UInt8) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.ofBytes ((List.range 8).map fun u => padL bs (8 * j + u)))

/-- `Hasher::finalize`'s permuted state: the final block absorbed. The digest is its first four lanes, little-endian. -/
def finM (S : KeccakState) (bs : List UInt8) : KeccakState := keccakF1600 (xorBlock S (padLane bs))

/-- Keccak-256 of `inp`, as its permuted state (`Hasher::new().update(inp).finalize()`). -/
def keccak256L (inp : List UInt8) : KeccakState := finM (updM zeroState [] inp).1 (updM zeroState [] inp).2

/-- A hasher at `a`: the lanes `S` at 0, the buffered bytes `bs` at 200, their count at 336. -/
structure HasherVal (d : DataMem) (a : BitVec 64) (S : KeccakState) (bs : List UInt8) : Prop where
  len : bs.length < 136
  lanes : ∀ j < 25, word d (a + BitVec.ofNat 64 (8 * j)) = (lane S j).toBitVec
  blen : word d (a + BitVec.ofNat 64 336) = BitVec.ofNat 64 bs.length
  buf : ∀ i < bs.length, (d.get? (a + BitVec.ofNat 64 (200 + i))).getD 0 = bs.getD i 0

theorem HasherVal.congr {d d' : DataMem} {a : BitVec 64} {S : KeccakState} {bs : List UInt8} (hv : HasherVal d a S bs)
    {R : BitVec 64 → Prop} (hf : SameOutside d d' R) (hR : ∀ i < 344, ¬R (a + BitVec.ofNat 64 i)) :
    HasherVal d' a S bs :=
  ⟨hv.len, fun j hj => (hf.word fun i hi => by rw [← add_ofNat_add]; exact hR _ (by omega)).trans (hv.lanes j hj),
    (hf.word fun i hi => by rw [← add_ofNat_add]; exact hR _ (by omega)).trans hv.blen,
    fun i hi => by rw [hf _ (hR _ (by have := hv.len; omega))]; exact hv.buf i hi⟩

theorem HasherVal.ofBytes {d d' : DataMem} {a a' : BitVec 64} {S : KeccakState} {bs : List UInt8}
    (hv : HasherVal d a S bs) (h : bytesOf d' a' 344 = bytesOf d a 344) (hm : Mapped d a 344)
    (hm' : Mapped d' a' 344) : HasherVal d' a' S bs := by
  refine ⟨hv.len, fun j hj => (word_of_bytesOf h hm hm' (by omega)).trans (hv.lanes j hj),
    (word_of_bytesOf h hm hm' (by omega)).trans hv.blen, fun i hi => ?_⟩
  have hl := hv.len
  have hb := congrArg (fun l => l[200 + i]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_range (show 200 + i < 344 by omega), Option.map_some,
    Option.some.injEq] at hb
  rw [hb]
  exact hv.buf i hi

theorem lane_zero {j : Nat} (hj : j < 25) : lane zeroState j = 0 := by
  rw [lane_eq hj]
  simp [zeroState]

theorem HasherVal.zero {d : DataMem} {a : BitVec 64} (h : bytesOf d a 344 = List.replicate 344 0)
    (hm : Mapped d a 344) : HasherVal d a zeroState [] := by
  have hz : ∀ o, o + 8 ≤ 344 → word d (a + BitVec.ofNat 64 o) = 0 := by
    intro o ho
    rw [word_eq (hm.shift ho)]
    have hb : ∀ u < 8, (d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 u)).getD 0 = 0 := by
      intro u hu
      have hb := congrArg (fun l => l[o + u]?) h
      simp only [bytesOf, List.getElem?_map, List.getElem?_range (show o + u < 344 by omega), Option.map_some,
        List.getElem?_replicate, show o + u < 344 by omega, ↓reduceIte, Option.some.injEq] at hb
      rw [← add_ofNat_add, hb]
    rw [List.map_congr_left fun u hu => hb u (List.mem_range.mp hu)]
    rfl
  refine ⟨by decide, fun j hj => ?_, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · rw [hz _ (by omega), lane_zero hj]
    rfl
  · rw [hz 336 (by decide)]
    rfl

theorem xorBlock_congr {S : KeccakState} {b b' : Nat → BitVec 64} (h : ∀ j < 17, b j = b' j) :
    xorBlock S b = xorBlock S b' := by
  unfold xorBlock
  refine congrArg Vector.ofFn (funext fun j => ?_)
  by_cases hj : j.val < 17
  · simp only [hj, ↓reduceIte, h _ hj]
  · simp only [hj, ↓reduceIte]

/-- `update` below a block: nothing absorbed, the bytes buffered. -/
theorem updM_small {S : KeccakState} {bs D : List UInt8} (h : (bs ++ D).length < 136) : updM S bs D = (S, bs ++ D) := by
  unfold updM
  rw [Nat.div_eq_of_lt h]
  rfl

theorem bytesOf_length (d : DataMem) (a : BitVec 64) (n : Nat) : (bytesOf d a n).length = n := by
  simp [bytesOf]

theorem bytesOf_getD {d : DataMem} {a : BitVec 64} {n i : Nat} (hi : i < n) :
    (bytesOf d a n).getD i 0 = (d.get? (a + BitVec.ofNat 64 i)).getD 0 := by
  simp [bytesOf, List.getD_eq_getElem?_getD, List.getElem?_range hi]

/-- `data`'s bytes at an `update` call. -/
def dataB (m : MachineData) : List UInt8 := bytesOf m.dmem (HasherUpdate.dataOf m) (HasherUpdate.lenOf m)

/-- **`Hasher::update`** on a hasher value. -/
theorem update_val [XHostV] {m m' : MachineData} {S : KeccakState} {bs : List UInt8}
    (hv : HasherVal m.dmem (HasherUpdate.selfOf m) S bs) (hpost : HasherUpdate.Post m m') :
    HasherVal m'.dmem (HasherUpdate.selfOf m) (updM S bs (dataB m)).1 (updM S bs (dataB m)).2 := by
  obtain ⟨hl, hb, hbuf, _, _, _⟩ := hpost
  have hlen := hv.len
  have hn : HasherUpdate.nOf m = bs.length := by
    unfold HasherUpdate.nOf
    rw [hv.blen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hT : (bs ++ dataB m).length = HasherUpdate.totOf m := by
    rw [List.length_append, dataB, bytesOf_length, HasherUpdate.totOf, hn]
  have hmsg : ∀ i < HasherUpdate.totOf m, HasherUpdate.msg m i = (bs ++ dataB m).getD i 0 := by
    intro i hi
    unfold HasherUpdate.msg
    rw [hn]
    by_cases h : i < bs.length
    · simp only [h, ↓reduceIte]
      rw [hv.buf i h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    · simp only [h, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD, dataB,
        bytesOf_getD (by unfold HasherUpdate.totOf at hi; omega)]
  have habs : ∀ t, 136 * t ≤ HasherUpdate.totOf m → HasherUpdate.absorbT m t = absorbL S (bs ++ dataB m) t := by
    intro t
    induction t with
    | zero => intro _; exact HasherUpdate.lanesAt_eq hv.lanes
    | succ t ih =>
      intro ht
      show keccakF1600 (xorBlock (HasherUpdate.absorbT m t) (HasherUpdate.blockLane m t)) =
        keccakF1600 (xorBlock (absorbL S (bs ++ dataB m) t) (laneL (bs ++ dataB m) t))
      rw [ih (by omega)]
      refine congrArg keccakF1600 (xorBlock_congr fun j hj => ?_)
      unfold HasherUpdate.blockLane laneL
      rw [List.map_congr_left fun u hu => hmsg _ (by have := List.mem_range.mp hu; omega)]
  refine ⟨?_, fun j hj => ?_, ?_, fun i hi => ?_⟩
  · show ((bs ++ dataB m).drop _).length < 136
    rw [List.length_drop, hT]
    omega
  · show _ = (lane (absorbL S (bs ++ dataB m) ((bs ++ dataB m).length / 136)) j).toBitVec
    rw [hT, ← habs _ (by omega)]
    exact hl j hj
  · show _ = BitVec.ofNat 64 ((bs ++ dataB m).drop _).length
    rw [List.length_drop, hT, hb]
    congr 1
    omega
  · show _ = ((bs ++ dataB m).drop (136 * ((bs ++ dataB m).length / 136))).getD i 0
    have hi' : i < HasherUpdate.totOf m % 136 := by
      have : i < ((bs ++ dataB m).drop (136 * ((bs ++ dataB m).length / 136))).length := hi
      rw [List.length_drop, hT] at this
      omega
    rw [hbuf i hi', hT, hmsg _ (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **`Hasher::finalize`** on a hasher value: the digest's lanes. -/
theorem finalize_val {m m' : MachineData} {S : KeccakState} {bs : List UInt8}
    (hv : HasherVal m.dmem (Finalize.selfOf m) S bs) (hpost : Finalize.Post m m') :
    ∀ j < 4, word m'.dmem (Finalize.outOf m + BitVec.ofNat 64 (8 * j)) = (lane (finM S bs) j).toBitVec := by
  have hlen := hv.len
  have hn : Finalize.nOf m = bs.length := by
    unfold Finalize.nOf
    rw [hv.blen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpad : ∀ i, Finalize.padByte m i = padL bs i := by
    intro i
    unfold Finalize.padByte padL
    rw [hn]
    by_cases h : i < bs.length
    · simp only [h, ↓reduceIte]
      unfold Finalize.msgOf
      rw [hv.buf i h]
    · simp only [h, ↓reduceIte]
  have habs : Finalize.absorbed m = xorBlock S (padLane bs) := by
    unfold Finalize.absorbed xorBlock
    refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
    rw [hv.lanes j j.isLt]
    unfold Finalize.blockLane padLane
    simp only [hpad]
  intro j hj
  rw [hpost.1 j hj, habs]
  rfl

end

end X86.Pilot.HasherModel
