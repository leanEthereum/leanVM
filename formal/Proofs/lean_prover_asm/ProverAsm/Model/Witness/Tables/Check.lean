import ProverAsm.Model.Witness.Tables.Equiv
import Spec.Prover.Columns
import Fast.FieldCopy
import Fast.Copy

/-!
# The tables' fill on a concrete run

A run of `2^5` memory cells whose steps take every opcode, `JUMP`s with zero and nonzero
conditions over two blocks of rows, and `KECCAK`s with a placed and a whole-state write: the
trace that records its entries (`traceOf`), filled table by table into windows of the table's
height (`KECCAK`'s input lanes without one), against the columns of `rowsOf`'s rows
(`specColumn`).
-/

fast_copy_modules_complete Spec.Prover.Witness Spec.Prover.Columns ProverAsm.Model.Witness.Tables

namespace ProverAsm.Model.Witness.Tables.Check

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction LeanVM.Prover
open LeanVM.Protocol.Verifier

/-- The memory's log-size. -/
def κ : Nat := 5

/-- The memory image: limb `2` zero, as a `KECCAK`'s cells need. -/
def img : MemoryImage κ := fun i ↦
  E.ofLimbs (K.ofBits (i.val * 0x9E3779B97F4A7C15 + 3)) (K.ofBits (i.val * 0xC2B2AE3D27D4EB4F + 1)) 0

/-- `JUMP`'s condition cell: zero at cell `4`, which jumps whose frame puts `oc` there read. -/
def img' : MemoryImage κ := fun i ↦ if i.val = 4 then 0 else img i

/-- The program: every opcode, `KECCAK` with a placed write at byte `6` and with a state
write. -/
def prog : Array Op :=
  #[.xor 1 2 3, .mul 2 3 4, .set 1 (E.ofLimbs (K.ofBits 5) (K.ofBits 6) (K.ofBits 7)),
    .deref 1 2 3 .pc, .jump 4 5 6,
    .keccak (fun i ↦ i.val) 4 8 9 13 (fun i ↦ 2 * i.val + 1) { place := some 3 },
    .keccak (fun i ↦ i.val + 1) 5 9 10 3 (fun i ↦ i.val) { state := true },
    .deref 0 1 2 .fp]

/-- The steps: `(slot, fp)`, `JUMP`s from frames `0` to `13` (frame `0` reads the zero cell). -/
def stepList : List (Nat × Nat) :=
  [(0, 0), (1, 2), (2, 3), (3, 1), (5, 0), (6, 2), (7, 4), (0, 5)] ++
    (List.range 40).map (fun j ↦ (4, j % 14)) ++ [(5, 1), (2, 0)]

def steps : Array Step :=
  (stepList.map fun (s, f) ↦ (⟨g ^ s, g ^ f, s, (prog.getD s default).toIns⟩ : Step)).toArray

/-- The entries of the run on `mem`. -/
def entries (mem : MemoryImage κ) : Entries := entriesOf (powIndex κ) mem 3 steps

/-- A step's frame index. -/
def fpOf (e : Entry) : Nat := ((gLogIn (powIndex κ) κ e.step.fp).map (·.val)).getD 0

def counts (e : Entry) (n : Nat) : Array Nat := Array.ofFn (n := n) fun j ↦ e.reads.getD j 0

/-- The trace that records the run's entries. -/
def traceOf (mem : MemoryImage κ) : Trace :=
  let tab (t : Nat) := (entries mem).tabs.getD t #[]
  let x (e : Entry) : Xrow :=
    let c := counts e 3
    ⟨e.step.slot, fpOf e, c[0]!, c[1]!, c[2]!, e.bc⟩
  { xor := (tab 0).map x
    mul := (tab 1).map x
    set := (tab 2).map fun e ↦ ⟨e.step.slot, fpOf e, (counts e 1)[0]!, e.bc⟩
    deref := (tab 3).map fun e ↦
      let c := counts e 3
      ⟨e.step.slot, fpOf e, c[0]!, c[1]!, c[2]!, e.bc⟩
    jump := (tab 4).map fun e ↦
      let c := counts e 3
      ⟨e.step.slot, fpOf e, c[0]!, c[1]!, c[2]!, e.bc⟩
    keccak := (tab 5).map fun e ↦
      let P := keccakParts (powIndex κ) mem e.step.fp e.step.ins
      ⟨e.step.slot, fpOf e, counts e keccakCounts, e.bc, P.2.1.lane,
        #[P.2.2.1.lane, P.2.2.2.1.lane, P.2.2.2.2.1.lane, P.2.2.2.2.2.lane]⟩ }

/-- `q_keccak`'s input lanes at the height `2^h`: lane `l` of row `x` at `l·2^h + x`. -/
def keccakInputsOf (mem : MemoryImage κ) (h : Nat) : Array K :=
  let es := (entries mem).tabs.getD 5 #[]
  Array.ofFn (n := 25 * 2 ^ h) fun i ↦
    let x := i.val % 2 ^ h
    if hx : x < es.size then
      K.ofLane (Keccak.lane (keccakParts (powIndex κ) mem es[x].step.fp es[x].step.ins).1
        (i.val / 2 ^ h))
    else 0

/-- Table `t` filled at the height `2^h` against its specification columns. -/
def check (mem : MemoryImage κ) (t : TableKind) (h : Nat) : Bool :=
  let ctx : FillCtx := ⟨traceOf mem, fun i ↦ if hi : i < 2 ^ κ then mem ⟨i, hi⟩ else 0,
    Array.ofFn (n := 20) fun i ↦ g ^ i.val, prog, keccakInputsOf mem h, 2 ^ h, t.padding⟩
  let N := t.nCommittedColumns
  let out := Array.ofFn (n := N) fun c ↦
    if t = .keccak ∧ keccakIn ≤ c.val ∧ c.val < keccakOut then #[]
    else Array.replicate (2 ^ h) (K.ofBits 77)
  let R := (rowsOf (powIndex κ) mem 3 steps).tabs.getD t.index #[]
  let filled := t.fill ctx out
  filled.size == N && (List.range N).all fun c ↦
    if t = .keccak ∧ keccakIn ≤ c ∧ c < keccakOut then filled[c]! == #[]
    else filled[c]! == specColumn t R h c

-- Every table, `JUMP`'s forty-one rows over two blocks of rows.
#guard check img (.arith true) 1
#guard check img (.arith false) 0
#guard check img .set 1
#guard check img .deref 1
#guard check img .jump 6
#guard check img' .jump 6
#guard check img .keccak 2
-- A height of two blocks with a single row.
#guard check img .set 6
-- Some `JUMP` conditions are zero.
#guard ((rowsOf (powIndex κ) img' 3 steps).tabs.getD 4 #[]).any fun r ↦ r.getD 5 1 == 0

end ProverAsm.Model.Witness.Tables.Check
