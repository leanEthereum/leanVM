module

public import NativeRustcVmArm.Sumcheck.Leaf.Pad
public import NativeRustcVmArm.Transcript.LeWord

/-! Read the selected row's words without touching the leaf hash's frame. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Transcript.RowsLeaf

@[expose] public section

abbrev rowEnd (r : RowsW) (k : Nat) := r.bytes.length - k * (8 * r.width)
abbrev rowStart (r : RowsW) (k : Nat) := r.bytes.length - (k + 1) * (8 * r.width)

/-- The selected row lies in the readable proof area, apart from the leaf hash's stack. -/
structure Input (m : MachineData) (a : NativeRustcVm.Region) (r : RowsW) (P : BitVec 64) : Prop where
  ra : ∃ q, RowsAt m.dmem (rowsPtr m) a q r
  base : NativeRustcVm.WordAt m.dmem (rowsPtr m) (UInt64.ofBitVec P)
  size : NativeRustcVm.WordAt m.dmem (off (rowsPtr m) 8) r.bytes.length.toUInt64
  bytes : NativeRustcVm.BytesAt m.dmem P r.bytes
  inside : InArea a P r.bytes.length
  aStack : NativeRustcVm.Apart a.addr a.size (stackBelow m keccak256WordsLeafStack) keccak256WordsLeafStack
  rStack : NativeRustcVm.Apart (rowsPtr m) 40 (stackBelow m keccak256WordsLeafStack) keccak256WordsLeafStack
  aWrap : NativeRustcVm.NoWrap a.addr a.size
  rWrap : NativeRustcVm.NoWrap (rowsPtr m) 40
  klt : m.regs.X4.toNat < r.positions.size

end

public section

variable [Labels] {m : MachineData} {a : NativeRustcVm.Region} {r : RowsW} {P : BitVec 64}

/-- Extract the row bytes' base from the caller's `Rows`. -/
theorem input {q : BitVec 64} (h : Keccak256WordsLeafPre a q r m) : ∃ P, Input m a r P := by
  obtain ⟨-, -, ha, hnR, -, -, hk, hapR, hapA, hnA, -⟩ := h
  obtain ⟨P, -, hP, hsz, hb, hi⟩ := ha.bytes
  exact ⟨P, ⟨⟨q, ha⟩, hP, hsz, hb, hi, hapA, hapR, hnA, hnR, hk⟩⟩

omit [Labels] in
theorem Input.width (g : Input m a r P) : r.width ≤ 64 := by
  obtain ⟨_, hr⟩ := g.ra
  exact hr.width_le

omit [Labels] in
theorem Input.len (g : Input m a r P) : r.bytes.length ≤ 114176 := by
  obtain ⟨_, hr⟩ := g.ra
  have hw := g.width
  have hn : r.positions.size ≤ 223 := by
    have := hr.positions.1
    rwa [Array.length_toList] at this
  rw [hr.bytes_len]
  calc 8 * r.width * r.positions.size ≤ 8 * 64 * 223 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 hw) hn
    _ = 114176 := rfl

omit [Labels] in
theorem Input.ends (g : Input m a r P) :
    m.regs.X4.toNat * (8 * r.width) + 8 * r.width ≤ r.bytes.length := by
  obtain ⟨_, hr⟩ := g.ra
  simpa only [Nat.add_mul, Nat.one_mul] using rowEnd_le g.klt hr.bytes_len

omit [Labels] in
theorem Input.rowWord (g : Input m a r P) (h : StackOk m keccak256WordsLeafStack)
    {d : MachineData} (hb : Body m d) {i : Nat} (hU : i < r.width) :
    let p := off P (rowStart r m.regs.X4.toNat + 8 * i)
    NativeRustcVm.NoWrap p 8 ∧ NativeRustcVm.Mapped d.dmem p 8 ∧
      NativeRustcVm.WordAt d.dmem p (word r m.regs.X4.toNat i) ∧
      NativeRustcVm.Apart p 8 (stackBelow m keccak256WordsLeafStack) keccak256WordsLeafStack := by
  obtain ⟨_, hr⟩ := g.ra
  have he := g.ends
  let j := rowStart r m.regs.X4.toNat + 8 * i
  have hj : j + 8 ≤ r.bytes.length := by
    simp only [j, rowStart, Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨ha, ha'⟩ := g.inside (by omega)
  have hna : a.addr.toNat + a.size ≤ 2 ^ 64 := g.aWrap
  have hx : (off P j).toNat = P.toNat + j := toNat_off (by omega)
  have hn : NativeRustcVm.NoWrap (off P j) 8 := by
    show (off P j).toNat + 8 ≤ 2 ^ 64
    omega
  have hApart := g.aStack
  unfold NativeRustcVm.Apart at hApart
  have hApart' : NativeRustcVm.Apart (off P j) 8 (stackBelow m keccak256WordsLeafStack)
      keccak256WordsLeafStack := by
    unfold NativeRustcVm.Apart
    omega
  have hw : NativeRustcVm.WordAt d.dmem (off P j) (word r m.regs.X4.toNat i) := by
    rw [word, ite_eq_left hU, leafWord_row g.klt hr.bytes_len hU]
    exact NativeRustcVm.BytesAt.of_sameOutside_apart (wordAt_of_bytesAt g.bytes hj)
      hb.same hApart' hn (stack_nw h)
  exact ⟨hn, fun i hi ↦ by rw [hw i (by rwa [length_wordBytes])]; rfl, hw, hApart'⟩

end
end NativeRustcVmArm.Sumcheck.Leaf
