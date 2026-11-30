module

public import X86.Pilot.ImageFacts
public import X86.Pilot.HashManyCall

/-!
# `__aggregate_with`'s witness task (`New_call`): the labels `hash_many` reads

`Lab`: what the entry does not give of the data items `hash_many` reads (Keccak's round constants, `permute`'s two
index vectors, the `END_BIT` word, the zero state at `zL`): each in `[1, 2^32)` (the binary is linked below 4 GiB,
the zero state's address a `movl` immediate), the index vectors 32-byte aligned, the three tables pairwise apart.
`Lab.of_atBinary`: all of it where every data item is at its address in the binary (`X86.End.Args.atBinary`).
-/

namespace X86.Pilot.NewCall0XChHmLab

open X86 X86.Code
open X86.Pilot.KeccakF (rcL tbl)
open X86.Pilot.PermuteAvx2 (m0L m1L)

@[expose] public section

/-- The zero state's label (`Hasher::new()`'s 200 zero bytes). -/
def zL : Label := ".Lanon.d12256a0162cfca439d7922472b72cd2.1"

/-- An address in `[1, 2^32)`, its item of `n` bytes below `2^32`. -/
def Low (a : BitVec 64) (n : Nat) : Prop := 1 ≤ a.toNat ∧ a.toNat + n ≤ 2 ^ 32

variable [XHost]

/-- **The labels `hash_many` reads.** -/
structure Lab : Prop where
  rc : Low (tbl rcL) 192
  m0 : Low (tbl m0L) 32
  m1 : Low (tbl m1L) 32
  e : Low (tbl HashMany.endL) 8
  z : Low (tbl zL) 200
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32

/-- A property of an item's address in the binary. -/
theorem atB {l : Label} {P : Nat → Prop} [DecidablePred P] (hb : image.AtBinary)
    (hf : (image.find l).map (fun x => decide (x.2 < 2 ^ 64 ∧ P x.2)) = some true) :
    P (Labels.label l).toBitVec.toNat := by
  obtain ⟨⟨ds, a⟩, hf', hc⟩ := Option.map_eq_some_iff.mp hf
  simp only [decide_eq_true_eq] at hc
  rw [DataTree.All.find hb hf', Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.1]
  exact hc.2

/-- A property of two items' addresses in the binary. -/
theorem atB2 {l l' : Label} {P : Nat → Nat → Prop} [∀ a b, Decidable (P a b)] (hb : image.AtBinary)
    (hf : ((image.find l).bind fun x => (image.find l').map fun y =>
      decide (x.2 < 2 ^ 64 ∧ y.2 < 2 ^ 64 ∧ P x.2 y.2)) = some true) :
    P (Labels.label l).toBitVec.toNat (Labels.label l').toBitVec.toNat := by
  obtain ⟨⟨ds, a⟩, hf1, hf2⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨⟨ds', a'⟩, hf3, hc⟩ := Option.map_eq_some_iff.mp hf2
  simp only [decide_eq_true_eq] at hc
  rw [DataTree.All.find hb hf1, DataTree.All.find hb hf3, Int64.toBitVec_ofNat', Int64.toBitVec_ofNat',
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.1, Nat.mod_eq_of_lt hc.2.1]
  exact hc.2.2

/-- **The labels where every data item is at its address in the binary.** -/
theorem Lab.of_atBinary (hb : image.AtBinary) : Lab where
  rc := atB (P := fun a => 1 ≤ a ∧ a + 192 ≤ 2 ^ 32) hb (by decide +kernel)
  m0 := atB (P := fun a => 1 ≤ a ∧ a + 32 ≤ 2 ^ 32) hb (by decide +kernel)
  m1 := atB (P := fun a => 1 ≤ a ∧ a + 32 ≤ 2 ^ 32) hb (by decide +kernel)
  e := atB (P := fun a => 1 ≤ a ∧ a + 8 ≤ 2 ^ 32) hb (by decide +kernel)
  z := atB (P := fun a => 1 ≤ a ∧ a + 200 ≤ 2 ^ 32) hb (by decide +kernel)
  m0Al := atB (P := fun a => a % 2 ^ 5 = 0) hb (by decide +kernel)
  m1Al := atB (P := fun a => a % 2 ^ 5 = 0) hb (by decide +kernel)
  rcM0 := atB2 (P := fun a b => a + 192 ≤ b ∨ b + 32 ≤ a) hb (by decide +kernel)
  rcM1 := atB2 (P := fun a b => a + 192 ≤ b ∨ b + 32 ≤ a) hb (by decide +kernel)
  m0M1 := atB2 (P := fun a b => a + 32 ≤ b ∨ b + 32 ≤ a) hb (by decide +kernel)

omit [XHost] in
theorem Low.nw {a : BitVec 64} {n : Nat} (h : Low a n) : NoWrap a n := by
  unfold NoWrap; have := h.2; omega

omit [XHost] in
/-- Apart from the empty range at 1. -/
theorem Low.ap1 {a : BitVec 64} {n : Nat} (h : Low a n) : Apart a n 1 0 := .inr h.1

omit [XHost] in
/-- The items' sizes in the image. -/
theorem zImg : ((image.find zL).map fun p => usizes p.1) = some 200 := by decide +kernel
omit [XHost] in
theorem m0Img : ((image.find m0L).map fun p => usizes p.1) = some 32 := by decide +kernel
omit [XHost] in
theorem m1Img : ((image.find m1L).map fun p => usizes p.1) = some 32 := by decide +kernel
omit [XHost] in
theorem eImg : ((image.find HashMany.endL).map fun p => usizes p.1) = some 8 := by decide +kernel
omit [XHost] in
theorem rcImg : ((image.find rcL).map fun p => usizes p.1) = some 192 := by decide +kernel

/-- The zero state's bytes in the image. -/
theorem zero_at {m : MachineData} (h : ImageLoaded m) : BytesAt m.dmem (tbl zL) (List.replicate 200 0) :=
  Loaded.bytesAt h (by decide +kernel)

end

end X86.Pilot.NewCall0XChHmLab
