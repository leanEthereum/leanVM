module

public import X86.Pilot.ProjKeep
public import X86.Pilot.FromElemF128Defs
public import X86.Pilot.NC35Body
public meta import X86.Code.F.Project_97fe86b2
public meta import X86.Sym

/-!
# `Terms::project`: the rows

`w88` calls `from_elem(&rows, n_sequences row)` (the rows' `Vec` at `B + 56`): a buffer apart from the parts, its first
`n_sequences row` values zero (`A92`, `step88`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Code.F.Project_97fe86b2 X86.Pilot.ProjWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)

@[expose] public section

/-- `from_elem`'s label. -/
def feL : Label := X86.Code.F.From_elem_7ea7f35c.sym

/-- With the rows' `Vec`. -/
def ws5 (m : MachineData) (c q : BitVec 64) : List (Nat × BitVec 64) :=
  (56, c) :: (64, q) :: (72, BitVec.ofNat 64 (nSeq m * row m)) :: ws4 m

theorem ws5_le {m : MachineData} {c q : BitVec 64} : ∀ w ∈ ws5 m c q, 8 ≤ w.1 ∧ w.1 + 8 ≤ 168 := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · simp
  rcases List.mem_cons.mp hw with rfl | hw
  · simp
  rcases List.mem_cons.mp hw with rfl | hw
  · simp
  exact ws4_le w hw

section
variable [AllocModel]

/-- **The rows' buffer** `q` of capacity `c` in `d`: room for `n_sequences row` values, fresh since the entry and live
(nonzero capacity), apart from the parts' bytes. -/
structure RowsB (m : MachineData) (p c q : BitVec 64) (d : DataMem) : Prop where
  cap : nSeq m * row m ≤ c.toNat
  c63 : c.toNat * 16 < 2 ^ 63
  blk : c ≠ 0 → q ≠ 0 ∧ Fresh m.dmem d q (c.toNat * 16) ∧ live d q = some (c.toNat * 16)
  npb : c ≠ 0 → ∀ a, PB m d p a → ¬InRange q (c.toNat * 16) a

variable [XHostV]

/-- **After `from_elem`** (92): the parts, the rows zero. -/
structure A92 (D k : Nat) (X : PIx) (m : MachineData) (p c q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 92)
  fx : Fx D X m (ws5 m c q) st.data
  parts : Parts X m st.data.dmem p
  rows : RowsB m p c q st.data.dmem
  zero : ∀ t < nSeq m * row m, word st.data.dmem (q + BitVec.ofNat 64 (16 * t)) = 0 ∧
    word st.data.dmem (q + BitVec.ofNat 64 (16 * t + 8)) = 0
  rbp : st.data.regs.get64 .rbp = rowW m
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (24 * tot m)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (tot m)
  r15 : st.data.regs.get64 .r15 = p

omit [AllocModel] [XHostV] in
theorem rowW_eq (m : MachineData) : rowW m = BitVec.ofNat 64 (row m) := by
  unfold row
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end

end X86.Pilot.Proj
