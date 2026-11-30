module

public import X86.Pilot.Coord
public import X86.Pilot.FI3Walks

/-!
# `Vec<Coord>::from_iter` over `&[C]` by `coord`, the contract

`cs.iter().map(|c| c.coord(*base)).collect()` (`Table::flushes`, `crates/stable_prover/lean_vm_core/src/tables.rs`):
the output in RDI, the iterator in RSI (the slice's start and end, the closure's `&base`). The slice's `n` elements
decode as `C`s (`csOf`), their bytes apart from the stack, the registry and `.LJTI161_0` (`Zf`); `coord` recurses to
the deepest one's depth `dM`, so the precondition maps `112 dM + stack + 272` bytes below the return address and 8
above (`F`, `nF`). The result is `Vec { cap: n, ptr, len: n }`, `ptr` dangling (8) for `n = 0`, else a fresh block of
`32 n` bytes, element `j` the model's `coord` of element `j` (`VecAt`).
-/

namespace X86.Pilot.FI3

open X86.Sym X86.Code.F.From_iter_1798d114 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def itOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
/-- The slice's start and end, the closure's pointer to `base`, `base`. -/
def qOf (m : MachineData) : BitVec 64 := word m.dmem (itOf m)
def eOf (m : MachineData) : BitVec 64 := word m.dmem (itOf m + 8#64)
def cpOf (m : MachineData) : BitVec 64 := word m.dmem (itOf m + 16#64)
def baseOf (m : MachineData) : BitVec 64 := word m.dmem (cpOf m)
/-- The element count. -/
def nOf (m : MachineData) : Nat := (eOf m - qOf m).toNat / 24

open Classical in
/-- The `C`s of the slice. -/
noncomputable def csOf (m : MachineData) : List C :=
  if h : ∃ cs : List C, cs.length = nOf m ∧
    ∀ i (h : i < cs.length), CAt m.dmem (fun _ => True) (qOf m + BitVec.ofNat 64 (24 * i)) cs[i]
  then Classical.choose h else []

/-- The deepest element's depth. -/
noncomputable def dM (m : MachineData) : Nat := C.depthL (csOf m)

/-- The frame, 128 bytes below the return address. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 128

section
variable [AllocModel]

/-- The stack's size below the return address. -/
noncomputable def nF (m : MachineData) : Nat := 112 * dM m + stack + 272
noncomputable def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (nF m)

/-- What the loop writes: the stack below the return address, the registry and fresh bytes. -/
noncomputable def Wl (m : MachineData) (a : BitVec 64) : Prop :=
  InRange (F m) (nF m) a ∨ InRange base size a ∨ m.dmem.get? a = none

/-- What a call may write: `out`, the stack below the return address, the registry and fresh bytes. -/
noncomputable def Wr (m : MachineData) (a : BitVec 64) : Prop :=
  InRange (outOf m) 24 a ∨ InRange (F m) (nF m) a ∨ InRange base size a ∨ m.dmem.get? a = none

/-- The vector's buffer `pb`: dangling for `n = 0`, else fresh, element `j` the model's `coord` of element `j`. -/
noncomputable def VecAt (m : MachineData) (d : DataMem) (pb : BitVec 64) : Prop :=
  (nOf m = 0 → pb = 8#64) ∧ NoWrap pb (32 * nOf m) ∧ (∀ i < 32 * nOf m, Coord.Yf m (pb + BitVec.ofNat 64 i)) ∧
    Mapped d pb (32 * nOf m) ∧ ∀ i (h : i < (csOf m).length),
      CoordAt d (Coord.Yp m pb (32 * nOf m)) (pb + BitVec.ofNat 64 (32 * i)) ((csOf m)[i].coord (baseOf m))

/-- The postcondition: `out` is `Vec { cap: n, ptr, len: n }` with `VecAt`; every byte but `Wr`'s kept; the
callee-saved registers kept. -/
noncomputable def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (nOf m) ∧ word m'.dmem (outOf m + 16#64) = BitVec.ofNat 64 (nOf m) ∧
    VecAt m m'.dmem (word m'.dmem (outOf m + 8#64)) ∧ SameOutside m.dmem m'.dmem (Wr m) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

variable [Labels]

/-- Where the `C`s' bytes lie. -/
noncomputable def Zf (m : MachineData) (a : BitVec 64) : Prop :=
  ¬InRange (F m) (nF m + 8) a ∧ ¬InRange base size a ∧ ¬InRange Coord.jtT 40 a

/-- The precondition: the slice of `n` elements (`24 n` bytes, `32 n ≤ isize::MAX - 7`, the Rust panics otherwise),
their `C`s; the iterator's and `base`'s words; `out`'s 24 bytes; the stack; the jump table; apart from each other
and the registry; DF clear. -/
structure Pre (m : MachineData) : Prop where
  d24 : (eOf m - qOf m).toNat % 24 = 0
  n32 : 32 * nOf m ≤ 9223372036854775800
  qNw : NoWrap (qOf m) (24 * nOf m)
  len : (csOf m).length = nOf m
  dec : ∀ i (h : i < (csOf m).length), CAt m.dmem (Zf m) (qOf m + BitVec.ofNat 64 (24 * i)) (csOf m)[i]
  iMap : Mapped m.dmem (itOf m) 24
  iNw : NoWrap (itOf m) 24
  iF : Apart (itOf m) 24 (F m) (nF m + 8)
  iG : Apart (itOf m) 24 base size
  io : Apart (itOf m) 24 (outOf m) 24
  cMap : Mapped m.dmem (cpOf m) 8
  cNw : NoWrap (cpOf m) 8
  cF : Apart (cpOf m) 8 (F m) (nF m + 8)
  cG : Apart (cpOf m) 8 base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oF : Apart (outOf m) 24 (F m) (nF m + 8)
  oG : Apart (outOf m) 24 base size
  kLo : nF m ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (F m) (nF m + 8)
  kNw : NoWrap (F m) (nF m + 8)
  kG : Apart (F m) (nF m + 8) base size
  df : m.df = false
  jMap : Mapped m.dmem Coord.jtT 40
  jNw : NoWrap Coord.jtT 40
  jt : ∀ t < 5, word m.dmem (Coord.jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (Coord.jtLab t)).toBitVec
  jk : Apart Coord.jtT 40 (F m) (nF m + 8)
  jG : Apart Coord.jtT 40 base size

end

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(80, m.regs.get64 .rbx), (88, m.regs.get64 .r12), (96, m.regs.get64 .r13), (104, m.regs.get64 .r14),
    (112, m.regs.get64 .r15), (120, m.regs.get64 .rbp), (128, word m.dmem (rspOf m))]

/-! ## Numbers -/

theorem bk (m : MachineData) : B m + BitVec.ofNat 64 128 = rspOf m := below_add _ _

theorem b_r (m : MachineData) : B m = R 128 m := rfl

theorem depth_le (cs : List C) (i : Nat) (h : i < cs.length) : cs[i].depth ≤ C.depthL cs := by
  have := C.depth_lt cs i h
  simp only [C.depth] at this
  omega

theorem len24 {m : MachineData} (h : (eOf m - qOf m).toNat % 24 = 0) : (eOf m - qOf m).toNat = 24 * nOf m := by
  unfold nOf; omega

section
variable [AllocModel]

theorem f_nat {m : MachineData} (h : nF m ≤ (rspOf m).toNat) : (F m).toNat = (rspOf m).toNat - nF m :=
  toNat_below h

theorem b_nat {m : MachineData} (h : nF m ≤ (rspOf m).toNat) : (B m).toNat = (rspOf m).toNat - 128 :=
  toNat_below (by unfold nF at h; omega)

theorem fb {m : MachineData} (h : nF m ≤ (rspOf m).toNat) : F m + BitVec.ofNat 64 (nF m - 128) = B m := by
  have hn : nF m = 112 * dM m + stack + 272 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by rw [f_nat h]; have := (rspOf m).isLt; omega), f_nat h, b_nat h]
  omega

theorem wr_eq {m : MachineData} (h : nF m ≤ (rspOf m).toNat) :
    WR 128 m = F m + BitVec.ofNat 64 (112 * dM m + 112) := by
  have hl := (rspOf m).isLt
  have hn : nF m = 112 * dM m + stack + 272 := rfl
  apply BitVec.eq_of_toNat_eq
  unfold WR
  rw [toNat_below (by omega), toNat_add_ofNat _ _ (by rw [f_nat h]; omega), f_nat h]
  omega

variable [Labels]

theorem kmap {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) : Mapped d (B m) 136 := by
  have h := hpre.kMap.shift (o := nF m - 128) (n' := 136) (by unfold nF; omega)
  rw [fb hpre.kLo] at h
  exact h.of_kept hk

/-- `__rust_alloc`'s stack below the frame. -/
theorem Pre.stk {m : MachineData} (hpre : Pre m) : RStk 128 m := by
  have h := hpre.kLo
  have w := hpre.kNw
  unfold NoWrap at w
  have hf := f_nat h
  have hn : nF m = 112 * dM m + stack + 272 := rfl
  refine ⟨by omega, ?_, ?_, ?_, hpre.df⟩
  · rw [wr_eq h]; exact hpre.kMap.shift (by omega)
  · rw [wr_eq h]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [wr_eq h]
    have g := hpre.kG
    unfold Apart at g ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- The geometry: the stack's ends, the frame, the slice's elements apart from the stack and the jump table. -/
theorem geo {m : MachineData} (hpre : Pre m) : (F m).toNat + nF m = (rspOf m).toNat ∧
    (B m).toNat = (rspOf m).toNat - 128 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h1 := f_nat hpre.kLo
  have kLo := hpre.kLo
  have w := hpre.kNw
  unfold NoWrap at w
  exact ⟨by omega, b_nat kLo, by omega⟩

/-- A byte of this frame below the pushes' end is a byte of the stack. -/
theorem inF {m : MachineData} (hpre : Pre m) {a : BitVec 64} {lo n : Nat}
    (h : InRange (B m + BitVec.ofNat 64 lo) n a) (hle : lo + n ≤ 128) (hn : 0 < n) : InRange (F m) (nF m) a := by
  rw [← fb hpre.kLo, BitVec.add_assoc, ← BitVec.ofNat_add] at h
  exact h.widen (by unfold nF; omega) (hpre.kNw.mono (by omega)) hn

/-- A byte of `__rust_alloc`'s window is a byte of the stack. -/
theorem inW {m : MachineData} (hpre : Pre m) {a : BitVec 64} (h : InRange (WR 128 m) (stack + 32 + 128) a) :
    InRange (F m) (nF m) a := by
  rw [wr_eq hpre.kLo] at h
  exact h.widen (by unfold nF; omega) (hpre.kNw.mono (by omega)) (by omega)

end

end

end X86.Pilot.FI3
