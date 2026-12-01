module

public import X86.Pilot.LayoutBuildTailKit
public import X86.Pilot.KeccakInputsTask

/-!
# `cpu::layout::build`: the KECCAK rows' inputs at the entry

What `New_call_19` (`KeccakInputsTask`) reads, on the entry's memory: row `x` of `trace.rows[KECCAK]` (`kiRow`), its
`pc` and `fp`, its instruction (`kiIns`), its 13 cells (`kiCell`), each cell's page (`kiPage`) and source (`kiSrc`),
lane `l` of its state (`kiLane`); the footprint (`kiRo`). `KIn`, what the precondition's `TP` must give for the inputs'
dispatch: the footprint data memory outside the window and the registry, the regions not wrapping, the rows and the
instructions apart from the headers, the two tables' bytes, the labels below `2^32`, each row's instruction a KECCAK
one with its pages in range, and `V.inp` the lanes.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.KeccakInputsWalks

@[expose] public section

/-- Row `x` (29 `u32`s), its `pc` and `fp`. -/
def kiRow (m : MachineData) (x : Nat) : BitVec 64 := rowsP m 5 + BitVec.ofNat 64 (116 * x)
def kiPc (m : MachineData) (x : Nat) : Nat := (wordN m.dmem (kiRow m x) 4).toNat
def kiFp (m : MachineData) (x : Nat) : BitVec 64 := wordN m.dmem (kiRow m x + BitVec.ofNat 64 4) 4
/-- Its instruction (40 bytes), `in_odd`, operand `k`. -/
def kiIns (m : MachineData) (x : Nat) : BitVec 64 := pw m 8 + BitVec.ofNat 64 (40 * kiPc m x)
def kiOdd (m : MachineData) (x : Nat) : Nat := KeccakInputsTask.byteAt m.dmem (kiIns m x + BitVec.ofNat 64 2)
def kiOp (m : MachineData) (x k : Nat) : BitVec 64 := wordN m.dmem (kiIns m x + BitVec.ofNat 64 (4 + 4 * k)) 4
/-- Cell `c`'s address, page `p`'s header. -/
def kiCell (m : MachineData) (x c : Nat) : Nat := ((kiFp m x).toNat + kcOff c + (kiOp m x (kcIdx c)).toNat) % 2 ^ 32
def kiPage (m : MachineData) (p : Nat) : BitVec 64 := ew m 8 + BitVec.ofNat 64 (24 * p)
/-- Whether cell `c`'s page exists. -/
def kiIn (m : MachineData) (x c : Nat) : Prop := kiCell m x c / 2 ^ 16 < (ew m 16).toNat

instance (m : MachineData) (x c : Nat) : Decidable (kiIn m x c) := by unfold kiIn; infer_instance

section
variable [XHostV]

/-- Where cell `c` is read. -/
def kiSrc (m : MachineData) (x c : Nat) : BitVec 64 :=
  if kiIn m x c then
    word m.dmem (kiPage m (kiCell m x c / 2 ^ 16) + BitVec.ofNat 64 8) + BitVec.ofNat 64 (24 * (kiCell m x c % 2 ^ 16))
  else KeccakInputsTask.zAddr

/-- Lane `l` of row `x`'s state. -/
def kiLane (m : MachineData) (x l : Nat) : BitVec 64 :=
  match LanesOfCells.laneSrc (kiOdd m x == 1) l with
  | some o => word m.dmem (kiSrc m x (o / 16) + BitVec.ofNat 64 (o % 16))
  | none => 0

/-- **The footprint** of the inputs' tasks at the entry: the program's and the execution's headers, the two tables,
the rows, the instructions, each row's pages and sources. -/
def kiRo (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (progP m) 24 p ∨ InRange (execP m) 24 p ∨ InRange KeccakInputsTask.tAddr 208 p ∨
    InRange LanesOfCells.lab 832 p ∨ InRange (rowsP m 5) (116 * nrows m) p ∨ InRange (pw m 8) (40 * progLen m) p ∨
    ∃ x < nrows m, ∃ c < 13, (kiIn m x c ∧ InRange (kiPage m (kiCell m x c / 2 ^ 16)) 24 p) ∨
      InRange (kiSrc m x c) 16 p

/-- A row's instruction is a KECCAK one, its pages in range, its regions not wrapping. -/
structure KiRow (m : MachineData) (x : Nat) : Prop where
  pcLt : kiPc m x < progLen m
  tag : KeccakInputsTask.byteAt m.dmem (kiIns m x) = 5
  odd : kiOdd m x < 2
  pg : ∀ c < 13, kiIn m x c → NoWrap (kiPage m (kiCell m x c / 2 ^ 16)) 24 ∧
    kiCell m x c % 2 ^ 16 < (word m.dmem (kiPage m (kiCell m x c / 2 ^ 16) + BitVec.ofNat 64 16)).toNat
  sNw : ∀ c < 13, NoWrap (kiSrc m x c) 16

section
variable [AllocModel]

/-- **What the inputs' dispatch needs at the entry.** -/
structure KIn (D : Nat) (V : Vals) (m : MachineData) : Prop where
  ro : ∀ p, kiRo m p → (m.dmem.get? p).isSome ∧ ¬InRange (W D m) (wN D + 8) p ∧ ¬InRange base size p
  rNw : NoWrap (rowsP m 5) (116 * nrows m)
  iNw : NoWrap (pw m 8) (40 * progLen m)
  rP : Apart (rowsP m 5) (116 * nrows m) (progP m) 24
  rM : Apart (rowsP m 5) (116 * nrows m) (execP m) 24
  iP : Apart (pw m 8) (40 * progLen m) (progP m) 24
  iM : Apart (pw m 8) (40 * progLen m) (execP m) 24
  iR : Apart (pw m 8) (40 * progLen m) (rowsP m 5) (116 * nrows m)
  tAt : BytesAt m.dmem KeccakInputsTask.tAddr tBytes
  tNw : NoWrap KeccakInputsTask.tAddr 208
  lAt : BytesAt m.dmem LanesOfCells.lab LanesOfCells.cellBytes
  lNw : NoWrap LanesOfCells.lab 832
  zLo : KeccakInputsTask.zAddr.toNat < 2 ^ 32
  lab : (Labels.label X86.Code.F.New_call_8c44fde2.sym).toBitVec.toNat < 2 ^ 32
  rows : ∀ x < nrows m, KiRow m x
  inp : ∀ x < nrows m, ∀ l < lanes, V.inp x l = kiLane m x l

end

end

/-- A lane's source inside a cell. -/
def lsOk (odd : Bool) (l : Nat) : Bool :=
  match LanesOfCells.laneSrc odd l with
  | some o => decide (o / 16 < 13) && decide (o % 16 + 8 ≤ 16)
  | none => true

theorem lsOk_all : ((List.range 25).all fun l => lsOk false l && lsOk true l) = true := by decide +kernel

/-- Lane sources lie in the cells: `laneSrc` gives `16 c` or `16 c + 8` with `c < 13`. -/
theorem laneSrc_ok {odd : Bool} {l o : Nat} (hl : l < 25) (h : LanesOfCells.laneSrc odd l = some o) :
    o / 16 < 13 ∧ o % 16 + 8 ≤ 16 := by
  have h1 := List.all_eq_true.mp lsOk_all l (List.mem_range.mpr hl)
  have h2 : lsOk odd l = true := by cases odd <;> simp_all
  unfold lsOk at h2
  rw [h] at h2
  simpa using h2

end

end X86.Pilot.LayoutBuild
