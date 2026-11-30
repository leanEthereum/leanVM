module

public import X86.Pilot.NewCall0XChSteps15
public import X86.Pilot.HashBytesModel
public import X86.Pilot.ImageFacts

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the round's digests from `hash_many`'s

`dg_of_done`: `hash_many` from the zero state over the batch's inputs (`datB`, 64 bytes each) writes, 32 bytes
apart, the running chains' next values (`chAt_step`): its digest `k`'s first two lanes are `thB` of input `k`, as
`HashBytesModel.finalAt_list` turns the memory's Keccak-256 into `keccak256L` of the bytes.
-/

namespace X86.Pilot.NewCall0XChHmDg

open X86 X86.Sym X86.Model.Keccak X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChLen X86.Pilot.HasherModel X86.Pilot.HashBytesModel
open X86.Pilot.KeccakF (lanesAt)

@[expose] public section

/-- The batch's first `k` inputs begin its first `n`. -/
theorem datB_prefix (m : MachineData) (i f : Nat) {k : Nat} :
    ∀ {n : Nat}, k ≤ n → n ≤ nR m i f → datB m i f k <+: datB m i f n
  | 0, h, _ => by rw [Nat.le_zero.mp h]; exact List.prefix_refl _
  | n + 1, h, hn => by
    rcases Nat.lt_or_ge k (n + 1) with hk | hk
    · rw [datB_succ m i f n (by omega)]
      exact (datB_prefix m i f (by omega) (by omega)).trans (List.prefix_append _ _)
    · rw [show k = n + 1 by omega]
      exact List.prefix_refl _

/-- **Input `k`'s bytes in the batch.** -/
theorem datB_getD {m : MachineData} {i f k n t : Nat} (hk : k < n) (hn : n ≤ nR m i f) (ht : t < 64) :
    (datB m i f n).getD (64 * k + t) 0 = (inpB m i f (rc m i f k)).getD t 0 := by
  obtain ⟨r, hr⟩ := datB_prefix m i f (k := k + 1) (by omega) hn
  have hl := datB_length m i f k (by omega)
  rw [← hr, datB_succ m i f k (by omega)]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [List.length_append, hl, inpB_length]; omega),
    List.getElem?_append_right (by omega), hl, show 64 * k + t - 64 * k = t by omega]

/-- A mapped byte of known bytes. -/
theorem get_of_bytes {d : DataMem} {a : BitVec 64} {n : Nat} {bs : List UInt8} (hm : Mapped d a n)
    (hb : bytesOf d a n = bs) {t : Nat} (ht : t < n) : d.get? (a + BitVec.ofNat 64 t) = some (bs.getD t 0) := by
  subst hb
  have hs := hm t ht
  unfold bytesOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some]
  cases h : d.get? (a + BitVec.ofNat 64 t) with
  | none => rw [h] at hs; exact absurd hs (by decide)
  | some v => rfl

/-- **The zero state's lanes.** -/
theorem lanes_zero {d : DataMem} {a : BitVec 64} (h : BytesAt d a (List.replicate 200 0)) :
    lanesAt d a = zeroState := by
  apply Vector.ext
  intro j hj
  have hw : word d (a + BitVec.ofNat 64 (8 * j)) = 0 := by
    rw [ImageFacts.word_of_bytesAt (h.drop (8 * j)) (by rw [List.length_drop, List.length_replicate]; omega),
      List.drop_replicate, List.take_replicate, show min 8 (200 - 8 * j) = 8 by omega]
    decide +kernel
  rw [← lane_eq hj, ← lane_eq hj, lane_zero hj]
  unfold lanesAt
  rw [lane_ofFn hj]
  show UInt64.ofBitVec (word d (a + BitVec.ofNat 64 (8 * j))) = 0
  rw [hw]
  rfl

theorem rc_dg {m : MachineData} {i f k : Nat} (hk : k < nR m i f) : dg m i (rc m i f k) ≤ f := by
  have hm : rc m i f k ∈ run m i f := by
    unfold rc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  exact (mem_runJ.mp hm).2

/-- **The round's digests from `hash_many`'s**: from the zero state over the batch's inputs. -/
theorem dg_of_done {m : MachineData} {i f : Nat} {m1 : MachineData} {d2 : DataMem} {dat out zA : BitVec 64}
    (hdat : HashMany.datOf m1 = dat) (hlen : HashMany.lenOf m1 = 64) (hst : HashMany.stOf m1 = zA)
    (hout : HashMany.outOf m1 = out) (hM : Mapped m1.dmem dat (64 * nR m i f))
    (hb : bytesOf m1.dmem dat (64 * nR m i f) = datB m i f (nR m i f))
    (hz : BytesAt m1.dmem zA (List.replicate 200 0)) (hdone : HashMany.Done m1 d2 (nR m i f))
    (hm2 : Mapped d2 out (32 * nR m i f)) : DgAt m i f d2 out 32 (nR m i f) := by
  intro k hk
  have hT : ∀ t < 64, m1.dmem.get? (HashMany.inp m1 k + BitVec.ofNat 64 t) =
      some ((inpB m i f (rc m i f k)).getD t 0) := fun t ht => by
    unfold HashMany.inp
    rw [hdat, hlen, BitVec.add_assoc, ← BitVec.ofNat_add, get_of_bytes hM hb (by omega),
      show k * 64 + t = 64 * k + t by omega, datB_getD hk (Nat.le_refl _) ht]
  have hfin : HashMany.fin m1 k = keccak256L (inpB m i f (rc m i f k)) := by
    unfold HashMany.fin
    rw [hlen, finalAt_list (inpB_length m i f _) hT, hst, lanes_zero hz]
    rfl
  have h0 := hdone k hk 0 (by decide)
  have h1 := hdone k hk 1 (by decide)
  rw [hout, hfin, show 32 * k + 8 * 0 = 32 * k by omega] at h0
  rw [hout, hfin, show 32 * k + 8 * 1 = 32 * k + 8 by omega] at h1
  have hm0 : Mapped d2 (out + BitVec.ofNat 64 (32 * k)) 8 := fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm2 _ (by omega)
  have hm8 : Mapped d2 (out + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 8) 8 := fun t ht => by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; exact hm2 _ (by omega)
  rw [chAt_step (rc_dg hk), thB, show (16 : Nat) = 8 + 8 from rfl, ByteVecKit.bytesOf_append,
    NewCall0XChSteps15.bytes_lo8 hm0, NewCall0XChSteps15.bytes_lo8 hm8, h0, BitVec.add_assoc, ← BitVec.ofNat_add,
    h1]

end

end X86.Pilot.NewCall0XChHmDg
