module

public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.Elf.X64.Spec.Got

/-!
# The contracts of the witness's `lanes` closures (x86-64)

`block`'s closure `lanes` (`witness.rs:241`) is compiled once for each `commit` it is given:

- `witness::run`'s (`lanesLabel`), with `Column::write` inlined: for each lane `l < 25` and word
  `w < 8` of the block, the bit transpose of the 64 state rows `state[64·l + c][w]` (`c < 64`) into
  the column's words `(25·mm + l)·n + 512·g + 64·w + z` (`z < 64`), `mm` the segment, `g` the block,
  copied by `memcpy` and non-temporal stores. RDI is the column (its words' address at `0`, `n` at
  `8`), RSI the block index's address, RDX `mm`, RCX the state;
- `Witness::from_committed`'s (`fcLanesLabel`), whose `commit` does nothing: it reads the state at
  RDI and writes only its stack.

The contracts:
- `lanesDst`, `LanesDsts`: the destination words and runs;
- `lanesTables`, `fcLanesTables`, `TablesIn`: the constants each closure reads RIP-relative, at
  their labels, with their bytes and alignments;
- `LanesPre`, `LanesPost`, `LanesSpec`: `run`'s closure. Bit `c` of destination word `z` of lane `l`
  and word `w` is bit `z` of the state's word `8·(64·l + c) + w`; memory changes only there and on
  the `S` bytes of scratch stack below RSP;
- `FcLanesPre`, `FcLanesPost`, `FcLanesSpec`: `from_committed`'s closure, which changes only its
  scratch stack.

`S` covers the closure's frame (six pushes, the alignment to 32 bytes, 1248 bytes) and, for `run`'s,
`memcpy`'s call and budget: `S = S' + 1328` for `memcpy`'s `S'`.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- `run`'s `lanes` closure. -/
def lanesLabel : Label :=
  "_RNCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness5blockNCNCNvB4_3runs_0s_0Es_0B6_"

/-- `from_committed`'s `lanes` closure. -/
def fcLanesLabel : Label :=
  "_RNCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness5blockNCNCNvMs1_B4_NtB4_7Witness14from_committeds_00Es_0B6_"

/-- The 8 bytes of a word, little-endian. -/
def qwordBytes (v : Nat) : List UInt8 := (List.range 8).map fun i ↦ UInt8.ofNat (v / 256 ^ i)

/-- A constant the code reads RIP-relative: its label, its bytes and its alignment. -/
abbrev Table := Label × List UInt8 × Nat

/-- `run`'s closure's constants: the `vpshufb` mask of the fix, the swap masks for `j = 4, 2, 1`
and the 16-bit mask for `j = 8`. -/
def lanesTables : List Table :=
  [(".LCPI214_4", [0, 1, 8, 9, 0, 1, 8, 9, 2, 3, 10, 11, 2, 3, 10, 11, 20, 21, 28, 29, 20, 21, 28,
      29, 22, 23, 30, 31, 22, 23, 30, 31], 32),
    (".LCPI214_1", qwordBytes 1085102592571150095, 8),
    (".LCPI214_2", qwordBytes 3689348814741910323, 8),
    (".LCPI214_3", qwordBytes 6148914691236517205, 8),
    (".LCPI214_5", [255, 0], 2)]

/-- `from_committed`'s closure's constants. -/
def fcLanesTables : List Table :=
  [(".LCPI211_1", qwordBytes 1085102592571150095, 8),
    (".LCPI211_2", qwordBytes 3689348814741910323, 8),
    (".LCPI211_3", qwordBytes 6148914691236517205, 8),
    (".LCPI211_4", [255, 0], 2)]

section
variable [Kraken.Labels]

/-- A table's address. -/
def tableAddr (t : Table) : BitVec 64 := (Kraken.label! t.1).toBitVec

/-- **The constants in memory**: each table holds its bytes at its label, does not wrap around and
is aligned. -/
def TablesIn (d : DataMem) (ts : List Table) : Prop :=
  ∀ t ∈ ts, BytesAt d (tableAddr t) t.2.1 ∧ NoWrap (tableAddr t) t.2.1.length ∧
    (tableAddr t).toNat % t.2.2 = 0

/-- The address `p` is a byte of one of the tables. -/
def InTables (ts : List Table) (p : BitVec 64) : Prop := ∃ t ∈ ts, InRange (tableAddr t) t.2.1.length p

/-- Destination word `(25·mm + l)·n + 512·g + 64·w + z` of the column whose words are at `col`. -/
def lanesDst (col : BitVec 64) (n g mm l w z : Nat) : BitVec 64 :=
  col + BitVec.ofNat 64 (8 * ((25 * mm + l) * n + 512 * g + 64 * w + z))

/-- The 200 destination runs of 64 words, one per lane `l < 25` and word `w < 8`. -/
def LanesDsts (col : BitVec 64) (n g mm : Nat) (p : BitVec 64) : Prop :=
  ∃ l < 25, ∃ w < 8, InRange (lanesDst col n g mm l w 0) 512 p

/-- **`run`'s closure's precondition**: the arguments; the column's words and `n`, the block index
`g`, neither wrapping around; the state (1600 positions of 8 words) and the column's `25·(mm + 1)`
slots mapped; `memcpy`'s GOT slot and the constants; the destination runs apart from the state, the
column's and the block index's words, the constants and the stack, which is apart from all of them;
RSP `8` modulo `16`, as at a call; the direction flag clear. -/
def LanesPre (S : Nat) (cp gp col st : BitVec 64) (n g mm : Nat) (m : MachineData) : Prop :=
  reg m .rdi = cp ∧ reg m .rsi = gp ∧ (reg m .rdx).toNat = mm ∧ reg m .rcx = st ∧
    WordAt m.dmem cp 8 col.toNat ∧ WordAt m.dmem (cp + 8#64) 8 n ∧ WordAt m.dmem gp 8 g ∧
    NoWrap cp 16 ∧ NoWrap gp 8 ∧ Mapped m.dmem st 102400 ∧ NoWrap st 102400 ∧
    Mapped m.dmem col (8 * (25 * (mm + 1) * n)) ∧ NoWrap col (8 * (25 * (mm + 1) * n)) ∧
    512 * (g + 1) ≤ n ∧
    GotAt m S [(st, 102400), (cp, 16), (gp, 8), (col, 8 * (25 * (mm + 1) * n))] ["memcpy"] ∧
    TablesIn m.dmem lanesTables ∧
    (∀ p, LanesDsts col n g mm p → ¬ InRange st 102400 p ∧ ¬ InRange cp 16 p ∧ ¬ InRange gp 8 p ∧
      ¬ InTables lanesTables p ∧ ¬ scratchRet m S p) ∧
    (∀ p, scratchRet m S p → ¬ InRange st 102400 p ∧ ¬ InRange cp 16 p ∧ ¬ InRange gp 8 p ∧
      ¬ InTables lanesTables p) ∧
    StackOk m S ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false

/-- **`run`'s closure's postcondition**: bit `c` of destination word `z` of lane `l` and word `w` is
bit `z` of the state's word `8·(64·l + c) + w`; memory changes only in the destination runs and the
scratch stack; the callee-saved registers and the mapped memory are kept; the direction flag clear. -/
def LanesPost (S : Nat) (col st : BitVec 64) (n g mm : Nat) (m m' : MachineData) : Prop :=
  (∀ l < 25, ∀ w < 8, ∀ z < 64, ∃ v : BitVec 64, WordAt m'.dmem (lanesDst col n g mm l w z) 8 v.toNat ∧
    ∀ c < 64, v.getLsbD c = (BitVec.ofNat 64
      (wordOf m.dmem (st + BitVec.ofNat 64 (8 * (8 * (64 * l + c) + w))) 8)).getLsbD z) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ LanesDsts col n g mm p ∨ scratch m S p) ∧ Saved m m' ∧
    m'.df = false

/-- **`from_committed`'s closure's precondition**: the state at RDI mapped, apart from the stack;
the constants; RSP `8` modulo `16`; the direction flag clear. -/
def FcLanesPre (S : Nat) (st : BitVec 64) (m : MachineData) : Prop :=
  reg m .rdi = st ∧ Mapped m.dmem st 102400 ∧ NoWrap st 102400 ∧ TablesIn m.dmem fcLanesTables ∧
    (∀ p, scratchRet m S p → ¬ InRange st 102400 p ∧ ¬ InTables fcLanesTables p) ∧
    StackOk m S ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false

/-- **`from_committed`'s closure's postcondition**: memory changes only on the scratch stack. -/
def FcLanesPost (S : Nat) (m m' : MachineData) : Prop :=
  SameOutside m.dmem m'.dmem (scratch m S) ∧ Saved m m' ∧ m'.df = false

end

/-- **`run`'s closure's contract.** -/
def LanesSpec [Host] (S : Nat) : Prop :=
  ∀ cp gp col st n g mm, Spec (Kraken.label! lanesLabel) (LanesPre S cp gp col st n g mm)
    (LanesPost S col st n g mm)

/-- **`from_committed`'s closure's contract.** -/
def FcLanesSpec [Host] (S : Nat) : Prop :=
  ∀ st, Spec (Kraken.label! fcLanesLabel) (FcLanesPre S st) (FcLanesPost S)

end

end ProverAsm.Witness.X64.Lanes
