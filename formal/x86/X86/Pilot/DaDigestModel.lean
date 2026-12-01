module

public import X86.Pilot.SpongeModel
public import X86.Pilot.KeccakHash

/-!
# Models for `verifier::da::digest`: short hashes, `Sponge::new`, `Sponge::duplex`

`hashShort bs` is `keccak_hash` (`crates/verifier/src/hash.rs`) of fewer than 136 bytes: one padded block absorbed into
the zero state. `final_short` turns `KeccakHash`'s contract into it. `newS` is `Sponge::new` and `new_spec` turns
`SpongeNew`'s contract into it; `duplex_spec` turns `Duplex`'s into `Sponge.duplex`.
-/

namespace X86.Pilot.DaDigestModel

open X86.Model.Keccak X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf byte_even_of_word inp_eq)
open X86.Pilot.HashFromState (xorBlock outOf dataOf lenOf nbOf tlOf msgOf padByte tailLane)

@[expose] public section

/-- The `n` bytes at `a`. -/
def bytesAt (d : DataMem) (a : BitVec 64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0

/-- Byte `i` of the padded block of `bs` (`final_block`: the message, then `0x01`, then `0x80` at the last byte). -/
def padB (bs : List UInt8) (i : Nat) : UInt8 :=
  (if i < bs.length then bs.getD i 0 else 0) ^^^ (if i = bs.length then 1 else 0) ^^^ (if i = 135 then 128 else 0)

/-- Lane `j` of the padded block, little-endian. -/
def padLane (bs : List UInt8) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.ofBytes ((List.range 8).map fun t => padB bs (8 * j + t)))

/-- `keccak_hash(bs)` for `bs` shorter than a block: the state its digest is read from. -/
def hashShort (bs : List UInt8) : KeccakState := keccakF1600 (xorBlock (Vector.ofFn fun _ => 0) (padLane bs))

/-- `Sponge::new(iv, public_input)`: the IV's and the public input's words in lanes 0..8, permuted. -/
def newS (iv pu : Nat → BitVec 64) : Sponge :=
  ⟨keccakF1600 (Vector.ofFn fun j => UInt64.ofBitVec (if j.val < 4 then iv j.val else if j.val < 8 then pu (j.val - 4)
    else 0)), [], none⟩

theorem bytesAt_length (d : DataMem) (a : BitVec 64) (n : Nat) : (bytesAt d a n).length = n := by
  simp [bytesAt]

theorem bytesAt_getD {d : DataMem} {a : BitVec 64} {n i : Nat} (hi : i < n) :
    (bytesAt d a n).getD i 0 = (d.get? (a + BitVec.ofNat 64 i)).getD 0 := by
  simp [bytesAt, hi]

/-- **`keccak_hash`'s contract on fewer than 136 bytes is `hashShort` of them.** -/
theorem final_short (m : MachineData) (hl : lenOf m < 136) :
    KeccakHash.final m = hashShort (bytesAt m.dmem (dataOf m) (lenOf m)) := by
  have hnb : nbOf m = 0 := Nat.div_eq_of_lt hl
  have htl : tlOf m = lenOf m := Nat.mod_eq_of_lt hl
  unfold KeccakHash.final hashShort
  rw [hnb]
  refine congrArg keccakF1600 (congrArg (xorBlock _) (funext fun j => ?_))
  unfold tailLane padLane
  refine congrArg (fun l => BitVec.ofNat 64 (Nat.ofBytes l)) (List.map_congr_left fun t _ => ?_)
  unfold padByte padB
  rw [htl, bytesAt_length]
  by_cases h : 8 * j + t < lenOf m
  · simp only [h, ↓reduceIte, bytesAt_getD h]
    unfold msgOf
    rw [hnb, Nat.mul_zero, Nat.zero_add]
  · simp only [h, ↓reduceIte]

/-- **`Sponge::new`'s contract is `newS`.** -/
theorem new_spec {m m' : MachineData} (hq : SpongeNew.Post m m') (hm : Mapped m'.dmem (SpongeNew.outOf m) 8) :
    spongeOf m'.dmem (SpongeNew.outOf m) = newS (fun j => word m.dmem (SpongeNew.ivOf m + BitVec.ofNat 64 (8 * j)))
      (fun j => word m.dmem (SpongeNew.puOf m + BitVec.ofNat 64 (8 * j))) := by
  obtain ⟨hl, hz, h0, -⟩ := hq
  refine Sponge.ext ?_ ?_ ?_
  · show Vector.ofFn _ = keccakF1600 _
    have he : SpongeNew.init0 m = Vector.ofFn fun j => UInt64.ofBitVec (if j.val < 4 then
        word m.dmem (SpongeNew.ivOf m + BitVec.ofNat 64 (8 * j.val)) else if j.val < 8 then
        word m.dmem (SpongeNew.puOf m + BitVec.ofNat 64 (8 * (j.val - 4))) else 0) := rfl
    rw [he] at hl
    generalize keccakF1600 _ = K at hl ⊢
    refine Vector.ext fun j hj => ?_
    simp only [Vector.getElem_ofFn]
    rw [hl j hj]
    simp [lane, hj]
  · show List.map _ (List.range (word m'.dmem (SpongeNew.outOf m + BitVec.ofNat 64 320)).toNat) = []
    rw [show (320 : Nat) = 224 + 8 * 12 from rfl, hz 12 (by decide)]
    rfl
  · show (if ((m'.dmem.get? (SpongeNew.outOf m)).getD 0).toNat % 2 = 1 then _ else none) = none
    simp only [byte_even_of_word hm h0, Nat.zero_ne_one, ↓reduceIte]

/-- The bytes of a word whose value is known: its little-endian bytes. -/
theorem byte_of_word {d : DataMem} {a v : BitVec 64} (hm : Mapped d a 8) (h : word d a = v) {i : Nat} (hi : i < 8) :
    (d.get? (a + BitVec.ofNat 64 i)).getD 0 = UInt8.ofNat (v.toNat / 256 ^ i) := by
  rw [word_eq hm] at h
  have hv := congrArg BitVec.toNat h
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at hv
  simp only [List.map_cons, List.map_nil, Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat] at hv
  have b0 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 0)).getD 0)
  have b1 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 1)).getD 0)
  have b2 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 2)).getD 0)
  have b3 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 3)).getD 0)
  have b4 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 4)).getD 0)
  have b5 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 5)).getD 0)
  have b6 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 6)).getD 0)
  have b7 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 7)).getD 0)
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', Nat.reducePow] at b0 b1 b2 b3 b4 b5 b6 b7 ⊢
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.pow_zero, Nat.pow_succ, Nat.one_mul] <;> omega

/-- `u64::to_le_bytes`. -/
def le8 (w : BitVec 64) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (w.toNat / 256 ^ i)

/-- `da::LABEL`, `b"leanDA/rs-membership/v1"`. -/
def label : List UInt8 := [108, 101, 97, 110, 68, 65, 47, 114, 115, 45, 109, 101, 109, 98, 101, 114, 115, 104, 105,
  112, 47, 118, 49]

/-- The transcript's IV: `keccak_hash(LABEL)`'s words. -/
def ivW (j : Nat) : BitVec 64 := (lane (hashShort label) j).toBitVec

/-- The sponge `Sponge::new(keccak_hash(LABEL), Digest(root))`, the root's words `pu`. -/
def s0 (pu : Nat → BitVec 64) : Sponge := newS ivW pu

/-- Nonce `n`'s ground sponge: `absorb_nonce(E::new(n, 0))` up to the held challenge, which is lanes 0 and 1. -/
def dN (s : Sponge) (n : Nat) : Sponge := duplex (absorb s (BitVec.ofNat 64 n) 0 4)

/-- Nonce `n` passes: the third lane's low `MEMBERSHIP_GRINDING_BITS = 10` bits zero. -/
def okN (s : Sponge) (n : Nat) : Bool := (lane (dN s n).state 2).toNat % 1024 == 0

/-- `digest`'s output for a root `rb` (its bytes) after the first passing nonce `n`: `hash_pair(root, z)`, `z` the
challenge as two little-endian limbs and two zero words. -/
def digestOf (rb : List UInt8) (s : Sponge) (n : Nat) : KeccakState :=
  hashShort (rb ++ le8 (lane (dN s n).state 0).toBitVec ++ le8 (lane (dN s n).state 1).toBitVec ++
    List.replicate 16 0)

section
variable [XHostV]

/-- **`Sponge::duplex`'s contract is the model's step.** -/
theorem duplex_spec {m m' : MachineData} (hpre : Duplex.Pre m) (hq : Duplex.Post m m') :
    spongeOf m'.dmem (Duplex.selfOf m) = duplex (spongeOf m.dmem (Duplex.selfOf m)) := by
  obtain ⟨hl, hc, hf, -⟩ := hq
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hw : ∀ o, o + 8 ≤ 24 → word m'.dmem (Duplex.selfOf m + BitVec.ofNat 64 o) =
      word m.dmem (Duplex.selfOf m + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun i hi => by rintro (h | h | h) <;> revert h <;> range_omega
  have hb : m'.dmem.get? (Duplex.selfOf m) = m.dmem.get? (Duplex.selfOf m) := by
    have := hf (Duplex.selfOf m + BitVec.ofNat 64 0) (by rintro (h | h | h) <;> revert h <;> range_omega)
    rwa [BitVec.add_zero] at this
  refine Sponge.ext ?_ ?_ ?_
  · show Vector.ofFn _ = keccakF1600 _
    rw [inp_eq] at hl
    generalize keccakF1600 _ = K at hl ⊢
    refine Vector.ext fun j hj => ?_
    simp only [Vector.getElem_ofFn]
    rw [hl j hj]
    simp [lane, hj]
  · show List.map _ (List.range (word m'.dmem (Duplex.selfOf m + BitVec.ofNat 64 320)).toNat) = []
    rw [hc]
    rfl
  · show (if ((m'.dmem.get? (Duplex.selfOf m)).getD 0).toNat % 2 = 1 then
      some (word m'.dmem (Duplex.selfOf m + BitVec.ofNat 64 8), word m'.dmem (Duplex.selfOf m + BitVec.ofNat 64 16))
      else none) = (if ((m.dmem.get? (Duplex.selfOf m)).getD 0).toNat % 2 = 1 then
      some (word m.dmem (Duplex.selfOf m + BitVec.ofNat 64 8), word m.dmem (Duplex.selfOf m + BitVec.ofNat 64 16))
      else none)
    rw [hb, hw 8 (by decide), hw 16 (by decide)]

end

end

end X86.Pilot.DaDigestModel
