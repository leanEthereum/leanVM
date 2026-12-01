module

public import X86.Pilot.CoordModel
public import X86.Pilot.LeafCoordWalks
public import X86.Pilot.GPow

/-!
# `leaf::coord_at`, the contract

`coord_at(c, row, base)`: `c` in RDI, the row in RSI:RDX, `base` in RCX; the value in RAX. The `Coord` decoded at RDI
(`cOf`, unique by `CoordAt.unique`) is a table's (`TableOk`); its depth `d` bounds the recursion. Each level's frame is
64 bytes and `g_pow` takes 104 below its return address: the precondition maps `64 d + 168` bytes below the return
address and 8 above (`F`). The tree's bytes, the row, `.LJTI162_0` and `g_pow`'s tables are apart from the stack, and
the tree's from the row and the jump table (`Ym`).
-/

namespace X86.Pilot.LeafCoord

open X86.Sym X86.Code.F.Leaf_coord_at_a248cf66 X86.Pilot.CoordModel X86.Pilot.XmulXAt

@[expose] public section

def pOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def rowOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def lenOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def baseOf (m : MachineData) : BitVec 64 := m.regs.get64 .rcx

open Classical in
/-- The `Coord` at RDI. -/
noncomputable def cOf (m : MachineData) : Coord :=
  if h : ∃ c, CoordAt m.dmem (fun _ => True) (pOf m) c then Classical.choose h else .index

/-- The depth, the measure of the recursion. -/
noncomputable def dOf (m : MachineData) : Nat := (cOf m).depth

/-- The stack's size below the return address. -/
noncomputable def nF (m : MachineData) : Nat := 64 * dOf m + 168
noncomputable def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (nF m)
/-- This level's frame, 64 below the return address. -/
noncomputable def B (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 (64 * dOf m + 104)

/-- Word `i` of the row. -/
def rowAt (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (rowOf m + BitVec.ofNat 64 (8 * i))

/-- `.LJTI162_0`'s entries. -/
def jtLab : Nat → Label
  | 0 => ".LLeaf_coord_at_a248cf66_1" | 1 => ".LLeaf_coord_at_a248cf66_2" | 2 => ".LLeaf_coord_at_a248cf66_4" | 3 => ".LLeaf_coord_at_a248cf66_7"
  | 6 => ".LLeaf_coord_at_a248cf66_10" | _ => ".LLeaf_coord_at_a248cf66_15"

section
variable [Labels]

def jtT : BitVec 64 := (Labels.label jtL).toBitVec

/-- Where the tree's bytes lie: off the stack, the row and the jump table. -/
noncomputable def Ym (m : MachineData) (a : BitVec 64) : Prop :=
  ¬InRange (F m) (nF m + 8) a ∧ ¬InRange (rowOf m) (8 * lenOf m) a ∧ ¬InRange jtT 56 a

end

section
variable [XHostV]

/-- `g_pow(e)`, its tables read in `m`. -/
def gpw (m : MachineData) (e : Nat) : BitVec 64 :=
  if e / 65536 = 0 then GPow.gLo m e else mulF64 (GPow.gLo m (e % 65536)) (GPow.gHi m (e / 65536))

theorem gpowM_eq (m : MachineData) : GPow.gpowM m = gpw m (GPow.eOf m) := rfl

/-- The value. -/
noncomputable def val (m : MachineData) : BitVec 64 := coordAt (gpw m) (rowAt m) (baseOf m) (cOf m)

/-- The precondition. -/
structure Pre (m : MachineData) : Prop where
  dec : CoordAt m.dmem (Ym m) (pOf m) (cOf m)
  top : ∀ i < 32, Ym m (pOf m + BitVec.ofNat 64 i)
  pNw : NoWrap (pOf m) 32
  ok : TableOk (lenOf m) (baseOf m) (cOf m)
  rMap : Mapped m.dmem (rowOf m) (8 * lenOf m)
  rNw : NoWrap (rowOf m) (8 * lenOf m)
  kLo : nF m ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (F m) (nF m + 8)
  kNw : NoWrap (F m) (nF m + 8)
  rk : Apart (rowOf m) (8 * lenOf m) (F m) (nF m + 8)
  jMap : Mapped m.dmem jtT 56
  jNw : NoWrap jtT 56
  jt : ∀ t < 7, word m.dmem (jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (jtLab t)).toBitVec
  jk : Apart jtT 56 (F m) (nF m + 8)
  jr : Apart jtT 56 (rowOf m) (8 * lenOf m)
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  mNw : NoWrap GPow.mT 8
  lk : Apart GPow.loT 524288 (F m) (nF m + 8)
  hk : Apart GPow.hiT 524288 (F m) (nF m + 8)
  mF : Apart GPow.mT 8 (F m) (nF m + 8)
  lh : Apart GPow.loT 524288 GPow.hiT 524288

/-- The postcondition: `coord_at`'s value; every byte but the stack's below the return address kept; the callee-saved
registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = val m ∧ SameOutside m.dmem m'.dmem (InRange (F m) (nF m)) ∧ Saved m m'

/-- Returned with `v` in RAX. -/
def RetV (m : MachineData) (v : BitVec 64) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ st.data.regs.get64 .rax = v ∧
    SameOutside m.dmem st.data.dmem (InRange (F m) (nF m)) ∧ Saved m st.data

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

theorem Ret.of {m : MachineData} {st : MachineState} (h : RetV m (val m) st) : Ret m st :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, m.regs.get64 .rbx), (24, m.regs.get64 .r12), (32, m.regs.get64 .r13), (40, m.regs.get64 .r14),
    (48, m.regs.get64 .r15), (56, m.regs.get64 .rbp), (64, word m.dmem (rspOf m))]

end

/-! ## Numbers -/

theorem cOf_eq {m : MachineData} {Y : BitVec 64 → Prop} {c : Coord} (h : CoordAt m.dmem Y (pOf m) c) : cOf m = c := by
  have he : ∃ c, CoordAt m.dmem (fun _ => True) (pOf m) c := ⟨c, h.mono fun _ _ => trivial⟩
  unfold cOf
  simp only [he, ↓reduceDIte]
  exact (Classical.choose_spec he).unique h

theorem bk (m : MachineData) : B m + BitVec.ofNat 64 64 = rspOf m := by
  rw [B, F, BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * dOf m + 104 + 64 = nF m by unfold nF; omega]
  exact below_add _ _

theorem f_nat {m : MachineData} (h : nF m ≤ (rspOf m).toNat) : (F m).toNat = (rspOf m).toNat - nF m :=
  toNat_below h

theorem b_nat {m : MachineData} (h : nF m ≤ (rspOf m).toNat) : (B m).toNat = (F m).toNat + (64 * dOf m + 104) := by
  unfold B
  rw [toNat_add_ofNat _ _ (by rw [f_nat h]; have := (rspOf m).isLt; unfold nF at h ⊢; omega)]

/-- Bytes off a range, the ranges apart. -/
theorem apart_of_notIn {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : NoWrap a n)
    (h : ∀ i < n, ¬InRange b k (a + BitVec.ofNat 64 i)) : Apart a n b k := by
  unfold NoWrap at ha
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  simp only [not_or, Nat.not_le] at hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · refine h (b.toNat - a.toNat) (by omega) ?_
    unfold InRange
    rw [show a + BitVec.ofNat 64 (b.toNat - a.toNat) = b by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega]
    simp only [BitVec.sub_self, BitVec.toNat_zero]
    exact hk
  · refine h 0 hn ?_
    unfold InRange
    rw [BitVec.add_zero, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hab)]
    omega

end

end X86.Pilot.LeafCoord
