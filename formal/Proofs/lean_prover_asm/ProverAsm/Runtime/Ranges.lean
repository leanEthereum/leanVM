module

public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Bridge.ProverAsm.Statement.Commit.Layout
public import Elf.X64.Sym.Run

/-!
# Ranges of bytes

A byte past a range's start is in it (`inRange_add`), a range at an offset inside another is in it
(`InRange.of_off`), and bytes and `usize`s read the same where two memories agree (`bytesAt_congr`,
`usizeAt_congr`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Statement.Commit

@[expose] public section

/-- Byte `i < n` past `a` is in the `n` bytes from `a`. -/
theorem inRange_add {a : BitVec 64} {n i : Nat} (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  simp only [InRange]
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- A byte of the `n` bytes from `o` into a region of `m` bytes from `a` that does not wrap is in it. -/
theorem InRange.of_off {a x : BitVec 64} {n m o : Nat} (hnw : NoWrap a m) (h : o + n ≤ m)
    (hx : InRange (a + BitVec.ofNat 64 o) n x) : InRange a m x := by
  unfold NoWrap at hnw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd hx (Nat.not_lt_zero _)
  rw [Sym.inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega), Sym.toNat_add_ofNat _ _ (by omega)] at hx
  rw [Sym.inRange_iff hnw]
  omega

/-- No byte is in two apart regions that do not wrap. -/
theorem not_inRange_both {a b q : BitVec 64} {n k : Nat} (hap : Apart a n b k) (ha : NoWrap a n)
    (hb : NoWrap b k) (h1 : InRange a n q) (h2 : InRange b k q) : False := by
  rw [Sym.inRange_iff ha] at h1
  rw [Sym.inRange_iff hb] at h2
  unfold Apart at hap
  omega

/-- The bytes `bs` at `a` in `d` are at `a'` in `d'` when `d'` reads there what `d` reads at `a`. -/
theorem bytesAt_congr {d d' : DataMem} {a a' : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hs : ∀ i < bs.length, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a' bs := fun i hi => (hs i hi).trans (h i hi)

/-- A `usize` at `a` in `d` is at `a'` in `d'` when `d'` reads there what `d` reads at `a`. -/
theorem usizeAt_congr {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : UsizeAt d a n)
    (hs : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    UsizeAt d' a' n :=
  ⟨h.1, bytesAt_congr h.2 fun i hi => hs i (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)⟩

end

end ProverAsm.Runtime
