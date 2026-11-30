module

public import X86.Pilot.CoordModel
public import X86.Pilot.CoordWalks
public import X86.Pilot.RustAllocKit
public import X86.Pilot.LeafCoordSpec
public import X86.Cfg.Tac
import all Kraken.Mem

/-!
# `tables::C::coord`, the contract

`c.coord(base)` (`crates/stable_prover/lean_vm_core/src/tables.rs`): the output in RDI, the `C` in RSI, `base` in RDX.
The `C` decoded at RSI (`cOf`, unique by `CAt.unique`) has depth `dOf`, which bounds the recursion: each level's frame
is 112 bytes and `S` calls `__rust_alloc` below its frame, so the precondition maps `112 d + stack + 144` bytes below
the return address and 8 above (`F`, `nF`). The `C`'s bytes lie apart from the stack, the registry, the output and
`.LJTI161_0` (`Zm`). The result is the model's `Coord` at the output, its `Sum` buffers fresh blocks (`Yf`).
-/

namespace X86.Pilot.Coord

open X86.Sym X86.Code.F.Coord_83ad8409 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def pOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def baseOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx

open Classical in
/-- The `C` at RSI. -/
noncomputable def cOf (m : MachineData) : C :=
  if h : ∃ c, CAt m.dmem (fun _ => True) (pOf m) c then Classical.choose h else .K 0

/-- The depth, the measure of the recursion. -/
noncomputable def dOf (m : MachineData) : Nat := (cOf m).depth

/-- This level's frame, 112 bytes below the return address. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 112

/-- `.LJTI161_0`'s entries. -/
def jtLab : Nat → Label
  | 0 => ".LCoord_83ad8409_1" | 1 => ".LCoord_83ad8409_2" | 2 => ".LCoord_83ad8409_3" | 3 => ".LCoord_83ad8409_4" | _ => ".LCoord_83ad8409_5"

section
variable [AllocModel]

/-- The stack's size below the return address. -/
noncomputable def nF (m : MachineData) : Nat := 112 * dOf m + stack + 144
noncomputable def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (nF m)

/-- A fresh block's byte: not data memory at the entry, apart from the registry. -/
def Yf (m : MachineData) (a : BitVec 64) : Prop := m.dmem.get? a = none ∧ ¬InRange base size a

/-- What a call may write: the output, the stack below the return address, the registry and fresh bytes. -/
noncomputable def Wr (m : MachineData) (a : BitVec 64) : Prop :=
  InRange (outOf m) 32 a ∨ InRange (F m) (nF m) a ∨ InRange base size a ∨ m.dmem.get? a = none

/-- The postcondition: the model's `Coord` at the output; every byte but `Wr`'s kept; the callee-saved registers
kept. -/
noncomputable def Post (m m' : MachineData) : Prop :=
  CoordAt m'.dmem (Yf m) (outOf m) ((cOf m).coord (baseOf m)) ∧ SameOutside m.dmem m'.dmem (Wr m) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

variable [Labels]

def jtT : BitVec 64 := (Labels.label jtL).toBitVec

/-- Where the `C`'s bytes lie. -/
noncomputable def Zm (m : MachineData) (a : BitVec 64) : Prop :=
  ¬InRange (F m) (nF m + 8) a ∧ ¬InRange base size a ∧ ¬InRange (outOf m) 32 a ∧ ¬InRange jtT 40 a

/-- The precondition: the `C`, its lengths below `2 ^ 58` (`CAt`); the output's 32 bytes; the stack; the jump table;
apart from each other and the registry; DF clear. -/
structure Pre (m : MachineData) : Prop where
  dec : CAt m.dmem (Zm m) (pOf m) (cOf m)
  pNw : NoWrap (pOf m) 24
  oMap : Mapped m.dmem (outOf m) 32
  oNw : NoWrap (outOf m) 32
  ok : Apart (outOf m) 32 (F m) (nF m + 8)
  oG : Apart (outOf m) 32 base size
  oj : Apart (outOf m) 32 jtT 40
  kLo : nF m ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (F m) (nF m + 8)
  kNw : NoWrap (F m) (nF m + 8)
  kG : Apart (F m) (nF m + 8) base size
  df : m.df = false
  jMap : Mapped m.dmem jtT 40
  jNw : NoWrap jtT 40
  jt : ∀ t < 5, word m.dmem (jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (jtLab t)).toBitVec
  jk : Apart jtT 40 (F m) (nF m + 8)
  jG : Apart jtT 40 base size

end

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(64, m.regs.get64 .rbx), (72, m.regs.get64 .r12), (80, m.regs.get64 .r13), (88, m.regs.get64 .r14),
    (96, m.regs.get64 .r15), (104, m.regs.get64 .rbp), (112, word m.dmem (rspOf m))]

/-! ## Numbers -/

theorem bk (m : MachineData) : B m + BitVec.ofNat 64 112 = rspOf m := below_add _ _

theorem cOf_eq {m : MachineData} {Z : BitVec 64 → Prop} {c : C} (h : CAt m.dmem Z (pOf m) c) : cOf m = c := by
  have he : ∃ c, CAt m.dmem (fun _ => True) (pOf m) c := ⟨c, h.mono fun _ _ => trivial⟩
  unfold cOf
  simp only [he, ↓reduceDIte]
  exact (Classical.choose_spec he).unique h

section
variable [AllocModel]

theorem f_nat {m : MachineData} (h : nF m ≤ (rspOf m).toNat) : (F m).toNat = (rspOf m).toNat - nF m :=
  toNat_below h

theorem b_nat {m : MachineData} (h : nF m ≤ (rspOf m).toNat) : (B m).toNat = (rspOf m).toNat - 112 :=
  toNat_below (by unfold nF at h; omega)

theorem wr_eq {m : MachineData} (h : nF m ≤ (rspOf m).toNat) : WR 112 m = F m + BitVec.ofNat 64 (112 * dOf m) := by
  have hl := (rspOf m).isLt
  have hn : nF m = 112 * dOf m + stack + 144 := rfl
  apply BitVec.eq_of_toNat_eq
  unfold WR
  rw [toNat_below (by omega), toNat_add_ofNat _ _ (by rw [f_nat h]; omega), f_nat h]
  omega

variable [Labels]

/-- `__rust_alloc`'s stack below this level's frame. -/
theorem Pre.stk {m : MachineData} (hpre : Pre m) : RStk 112 m := by
  have h := hpre.kLo
  have w := hpre.kNw
  unfold NoWrap at w
  have hf := f_nat h
  have hn : nF m = 112 * dOf m + stack + 144 := rfl
  refine ⟨by omega, ?_, ?_, ?_, hpre.df⟩
  · rw [wr_eq h]; exact hpre.kMap.shift (by omega)
  · rw [wr_eq h]; exact hpre.kNw.shift (by omega) (by omega)
  · rw [wr_eq h]
    have g := hpre.kG
    unfold Apart at g ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

end

/-! ## Memory -/

/-- A byte not data memory lies outside a mapped range. -/
theorem not_in_of_none {d : DataMem} {b a : BitVec 64} {n : Nat} (hm : Mapped d b n) (hnw : NoWrap b n)
    (ha : d.get? a = none) : ¬InRange b n a := by
  intro h
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at h
  have := hm (a.toNat - b.toNat) (by omega)
  rw [show b + BitVec.ofNat 64 (a.toNat - b.toNat) = a by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega, ha] at this
  exact absurd this (by decide)

theorem _root_.X86.Pilot.CoordModel.CAt.withMapped {d : DataMem} {Z : BitVec 64 → Prop} {p : BitVec 64} {c : C}
    (h : CAt d Z p c) :
    CAt d (fun a => Z a ∧ (d.get? a).isSome) p c := by
  induction h with
  | K ht hm hz hv => exact .K ht hm (fun i hi => ⟨hz i hi, hm i hi⟩) hv
  | Col ht hm hz hv => exact .Col ht hm (fun i hi => ⟨hz i hi, hm i hi⟩) hv
  | G ht hm hz hv hk => exact .G ht hm (fun i hi => ⟨hz i hi, hm i hi⟩) hv hk
  | P ht hm hz hv hj hk => exact .P ht hm (fun i hi => ⟨hz i hi, hm i hi⟩) hv hj hk
  | S ht hm hz hq hl hlt hnw _ ih => exact .S ht hm (fun i hi => ⟨hz i hi, hm i hi⟩) hq hl hlt hnw ih

/-- **The `C` kept** by a change whose bytes miss its data memory. -/
theorem _root_.X86.Pilot.CoordModel.CAt.keep {d d' : DataMem} {Z X : BitVec 64 → Prop} {p : BitVec 64} {c : C}
    (h : CAt d Z p c)
    (hf : SameOutside d d' X) (hZ : ∀ a, Z a → (d.get? a).isSome → ¬X a) : CAt d' Z p c :=
  (h.withMapped.congr hf fun a ha => hZ a ha.1 ha.2).mono fun _ ha => ha.1

/-- A `u32` tag from its narrow word. -/
theorem tagAt_of {d : DataMem} {p : BitVec 64} {t : Nat} (hm : Mapped d p 4) (h : wordN d p 4 = BitVec.ofNat 64 t) :
    TagAt d p t := by
  intro i hi
  have hl : (Env.ofMachine ({ dmem := d } : MachineData) [(p, 4)]).load 0 0 4 = wordN d (p + BitVec.ofNat 64 0) 4 :=
    load_eqN (m := ({ dmem := d } : MachineData)) (R := [(p, 4)]) (r := 0) rfl hm (by decide)
  rw [BitVec.add_zero, h] at hl
  have hb := byteOf_load (env := Env.ofMachine ({ dmem := d } : MachineData) [(p, 4)]) (r := 0) (off := 0) hi
    (by decide)
  rw [hl, Nat.zero_add, show (Env.ofMachine ({ dmem := d } : MachineData) [(p, 4)]).base 0 = p from rfl] at hb
  rw [hb]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi)
  show d.get? (p + BitVec.ofNat 64 i) = some ((d.get? (p + BitVec.ofNat 64 i)).getD 0)
  rw [hy]
  rfl

theorem loadInt_move {d d' : DataMem} {p p' : BitVec 64} {N : Nat}
    (hb : ∀ i < N, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) {o n : Nat} (ho : o + n ≤ N) :
    Mem.loadInt d' (p' + BitVec.ofNat 64 o) n = Mem.loadInt d (p + BitVec.ofNat 64 o) n := by
  unfold Mem.loadInt Mem.loadBytes
  rw [List.map_congr_left fun i hi => (show d'.get? (p' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
    d.get? (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) by
      rw [← add_ofNat_add, ← add_ofNat_add]; exact hb _ (by have := List.mem_range.mp hi; omega))]

theorem word_move {d d' : DataMem} {p p' : BitVec 64} {N : Nat}
    (hb : ∀ i < N, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) {o : Nat} (ho : o + 8 ≤ N) :
    word d' (p' + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) := by
  unfold word; rw [loadInt_move hb ho]

theorem wordN_move {d d' : DataMem} {p p' : BitVec 64} {N : Nat}
    (hb : ∀ i < N, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) {o n : Nat} (ho : o + n ≤ N) :
    wordN d' (p' + BitVec.ofNat 64 o) n = wordN d (p + BitVec.ofNat 64 o) n := by
  unfold wordN; rw [loadInt_move hb ho]

/-- Equal words read as equal bytes. -/
theorem bytes_of_words {d d' : DataMem} {p p' : BitVec 64} (hm : Mapped d p 32) (hm' : Mapped d' p' 32)
    (hw : ∀ j < 4, word d' (p' + BitVec.ofNat 64 (8 * j)) = word d (p + BitVec.ofNat 64 (8 * j))) :
    ∀ i < 32, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := by
  intro i hi
  have e : i = 8 * (i / 8) + i % 8 := by omega
  rw [e, add_ofNat_add, add_ofNat_add, get?_of_word (hm'.shift (by omega)) (by omega),
    get?_of_word (hm.shift (by omega)) (by omega), hw _ (by omega)]

/-- **A `Coord` moved**: its 32 bytes copied, its elements' bytes outside a change. -/
theorem _root_.X86.Pilot.CoordModel.CoordAt.move {d d' : DataMem} {Y X : BitVec 64 → Prop} {p p' : BitVec 64}
    {c : Coord} (h : CoordAt d Y p c)
    (hb : ∀ i < 32, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) (hf : SameOutside d d' X)
    (hY : ∀ a, Y a → (d.get? a).isSome → ¬X a) : CoordAt d' Y p' c := by
  have ht : ∀ {t}, TagAt d p t → TagAt d' p' t := fun h i hi => (hb i (by omega)).trans (h i hi)
  have hm : Mapped d p 32 → Mapped d' p' 32 := fun h i hi => by rw [hb i hi]; exact h i hi
  have hw : ∀ o, o + 8 ≤ 32 → word d' (p' + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) :=
    fun o ho => word_move hb ho
  have hw4 : wordN d' (p' + BitVec.ofNat 64 4) 4 = wordN d (p + BitVec.ofNat 64 4) 4 := wordN_move hb (by omega)
  cases h with
  | const t m v => exact .const (ht t) (hm m) ((hw 8 (by omega)).trans v)
  | col t m v => exact .col (ht t) (hm m) ((hw 8 (by omega)).trans v)
  | gcol t m v k => exact .gcol (ht t) (hm m) ((hw 8 (by omega)).trans v) (hw4.trans k)
  | prod t m v j k => exact .prod (ht t) (hm m) ((hw 8 (by omega)).trans v) ((hw 16 (by omega)).trans j) (hw4.trans k)
  | index t m => exact .index (ht t) (hm m)
  | pub t m v => exact .pub (ht t) (hm m) ((hw 8 (by omega)).trans v)
  | sum t m hq hl hlt hnw hy hc =>
    refine .sum (ht t) (hm m) ((hw 16 (by omega)).trans hq) ((hw 24 (by omega)).trans hl) hlt hnw hy
      fun i hi => (hc i hi).congr hf hY fun j hj => hY _ ?_ ((hc i hi).mapped j hj)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hy _ (by omega)

end

end X86.Pilot.Coord
