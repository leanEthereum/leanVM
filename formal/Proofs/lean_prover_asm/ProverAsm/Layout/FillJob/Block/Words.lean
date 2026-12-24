module

public import ProverAsm.Layout.FillJob.Block.Base
public import ProverAsm.Commit.X64.Keep.Start
public import ProverAsm.Runtime.LibcWitness.Bcmp

/-!
# The fills' block closures: words at the start as a cut's bytes

A cut's words at the piece's start (`Block.Ends.start_of_pre`) are bytes of its regions, `Sym.byteOf` of their
values: a frame word (`slotAt`) as region 0's bytes from `o + 8` (`slot_byte`, `slot_byte_w`; `slotAt_self` for any
word of the mapped frame), a `WordAt` word (`word_byte`).
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Layout

@[expose] public section

theorem off_off (b : BitVec 64) (o i : Nat) : off b o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) := by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A frame word at `o` holding `v`, as region 0's bytes from `o + 8` (the frame region from RSP − 8). -/
theorem slot_byte {m0 : MachineData} {o v : Nat} (h : slotAt m0 o v) {i : Nat}
    (hi : i < 8) :
    m0.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf (BitVec.ofNat 64 v) i) := by
  have hv : v < 2 ^ 64 := h.2 ▸ ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
  rw [Fragment.fragBase_add m0 (by omega), show o + 8 + i - 8 = o + i by omega, BitVec.ofNat_add,
    ← BitVec.add_assoc, ProverAsm.Commit.X64.Keep.byteOf_digit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  exact h.byte hi

/-- A word `WordAt d a 8 x.toNat`, as `Sym.byteOf`s. -/
theorem word_byte {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := by
  rw [ProverAsm.Commit.X64.Keep.byteOf_digit]
  exact h.byte hi

/-- A frame word at `o`, as region 0's bytes from `o + 8`, its value the word read. -/
theorem slot_byte_w {m0 : MachineData} {o v : Nat} (h : slotAt m0 o v) {i : Nat}
    (hi : i < 8) :
    m0.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 (o + 8 + i)) =
      some (Sym.byteOf (BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 o) 8)) i) := by
  have h2 : wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 o) 8 = v := h.2
  rw [h2]
  exact slot_byte h hi

/-- **A word of the mapped frame** holds the word read. -/
theorem slotAt_self {m : MachineData} {n o : Nat} (hmap : Mapped m.dmem (rspOf m) n) (ho : o + 8 ≤ n) :
    slotAt m o (wordOf m.dmem (rspOf m + BitVec.ofNat 64 o) 8) :=
  ⟨hmap.shift (o := o) (n' := 8) ho, rfl⟩

end

end ProverAsm.Layout.FillJob.Block
