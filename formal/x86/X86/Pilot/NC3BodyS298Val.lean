module

public import X86.Pilot.NC3BodyCuts

/-!
# `product::polynomial`'s pool task (`New_call_3`): `map_sums`' output as `block`'s words

`src_val`: a byte `map_sums` reads from the bits (run `i`'s words from `8 v`) is the model's `srcB`, by `BitsT`.
`blk_val`: `map_sums`' output bytes (`MapSums.Post`) as words are `blkW`, bit by bit, its maps and bytes the model's.
-/

namespace X86.Pilot.NC3BodyS298Val

open X86.Sym X86.Pilot.NC3Model X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts X86.Pilot.VecBytes

@[expose] public section

/-- A byte of a mapped word. -/
theorem memByte_word {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) {q : Nat} (hq : q < 8) :
    memByte d (a + BitVec.ofNat 64 q) = (word d a).extractLsb' (8 * q) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro s hs
  rw [BitVec.getLsbD_extractLsb', MapSums.word_bit h (by omega), show (8 * q + s) / 8 = q by omega,
    show (8 * q + s) % 8 = s by omega]
  simp [hs]

/-- **A byte of run `i`'s words from `8 v`**: the model's. -/
theorem src_val {m : MachineData} {j : Nat} {d : DataMem} {bp : BitVec 64} (hb : BitsT m j d bp 200 0)
    (hm : Mapped d bp 307200) (hnw : NoWrap bp 307200) {i v n : Nat} (hi : i < 200) (hv : v < 24) (hn : n < 64) :
    memByte d (bp + BitVec.ofNat 64 (64 * v) + BitVec.ofNat 64 (8 * 192 * i + n)) = srcB m j i v n := by
  obtain ⟨hr, hc⟩ := runOf_ok i hi
  have hw := hb (runOf i) (8 * v + n / 8) (by omega) (by omega) (.inl hr)
  rw [hc] at hw
  unfold NoWrap at hnw
  have hA : Mapped d (bp + BitVec.ofNat 64 (1536 * i + 8 * (8 * v + n / 8))) 8 :=
    mapped_sub hm (by unfold NoWrap; exact hnw) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * v + (8 * 192 * i + n) = 1536 * i + 8 * (8 * v + n / 8) + n % 8
    by omega, BitVec.ofNat_add (1536 * i + 8 * (8 * v + n / 8)) (n % 8), ← BitVec.add_assoc,
    memByte_word hA (Nat.mod_lt _ (by decide)), hw]
  rfl

/-- **`map_sums`' output as `block`'s words**. -/
theorem blk_val {m m1 : MachineData} {d : DataMem} {j v : Nat}
    (hpost : ∀ n < 64, ∀ b < 16, memByte d (MapSums.outA m1 + BitVec.ofNat 64 (16 * n + b)) =
      MapSums.sumByte m1 (MapSums.nOf m1) b n)
    (hmap : Mapped d (MapSums.outA m1) 1024) (hN : MapSums.nOf m1 = (mN m).toNat)
    (hmat : ∀ i < (mN m).toNat, ∀ r < 16, MapSums.matW m1 i r = matW m i r)
    (hsrc : ∀ i < (mN m).toNat, ∀ n < 64, MapSums.srcB m1 i n = srcB m j i v n) {n h : Nat} (hn : n < 64)
    (hh : h < 2) : word d (MapSums.outA m1 + BitVec.ofNat 64 (16 * n + 8 * h)) = blkW m j (64 * v + n) h := by
  have hm8 : Mapped d (MapSums.outA m1 + BitVec.ofNat 64 (16 * n + 8 * h)) 8 := fun o ho => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hmap _ (by omega)
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [MapSums.word_bit hm8 ht, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16 * n + 8 * h + t / 8 = 16 * n + (8 * h + t / 8) by omega, hpost n hn _ (by omega)]
  unfold MapSums.sumByte blkW
  rw [VecLanes.getLsbD_ofLanes _ (by decide) (Nat.mod_lt _ (by decide)) (by simp; omega),
    VecLanes.getLsbD_ofLanes _ (by decide) ht (by simp; omega)]
  simp only [Nat.div_one, Nat.mod_one, BitVec.getLsbD_ofBool]
  unfold sbit MapSums.sumBit
  rw [hN, show (64 * h + t) / 8 = 8 * h + t / 8 by omega, show (64 * h + t) % 8 = t % 8 by omega,
    show (64 * v + n) / 64 = v by omega, show (64 * v + n) % 64 = n by omega]
  refine Gf2Affine.xorBits_congr fun i hi => ?_
  rw [hmat i hi _ (by omega), hsrc i hi n hn]

end

end X86.Pilot.NC3BodyS298Val
