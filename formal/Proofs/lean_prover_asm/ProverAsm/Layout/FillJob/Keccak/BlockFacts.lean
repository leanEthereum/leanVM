module

public import ProverAsm.Layout.FillJob.Keccak.Spec

/-!
# `KECCAK`'s block closure: the facts of the cuts before the rows

What holds at each cut before the rows' loop (`preCuts`, `cK`, `cKr`) and at the rows' head `cW` on entry, as
`keccakBlock_spec_of`'s `fact` table takes them. Past the start every cut has the block holding a trace row
(`32 t < nRows`), the words the piece computes first (`PostW`: the block's rows `n`, the height, `t`,
`min 32 (height - 32 t)` and the trace rows, at `48`, `56`, `320`, `344`, `936(%rsp)`), and the buffer the padding
block (`Base`). The frame's two state arrays, 32 states of 200 bytes each (`StAt`):

- the gathered lanes at `3592(%rsp)` (`Lanes k`): row `j < k` the block's row `j`'s input state (`inp`), the rest
  zero (`memset`);
- the permuted states at `9992(%rsp)` (`Outs p`), copied from the lanes (`memcpy`): state `j < p` permuted
  (`keccakF1600`), the rest the input.

The gather's lane `l` of row `j` is the input lane at `l · height + 32 t + j` (`lane`), an index the machine computes
modulo `2^64`; `FillInv`'s bound `25 · height ≤ inputs.size` keeps it below.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Layout
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Statement.Transcript (lanesBytes)
open LeanVM.Semantics LeanVM.Parameters
open ProverAsm.Contract.Layout.FillJobKeccak (bufOff)

@[expose] public section

/-- The zero state. -/
def zeroSt : KeccakState := Vector.replicate 25 0

namespace Job

variable (J : Job)

/-- The block's first trace row, `32 t`. -/
abbrev st : Nat := J.t * runRows

/-- The trace rows. -/
abbrev nR : Nat := fillRows .keccak J.a.trace

/-- The block's rows: `min (nRows - 32 t) (min 32 (height - 32 t))`. -/
def n : Nat := min (J.nR - J.st) (min runRows (J.a.height - J.st))

/-- Lane `l` of the block's row `j` as the gather loads it: the input at `l · height + 32 t + j`. -/
def lane (j l : Nat) : K := J.a.inputs.getD (l * J.a.height + J.st + j) 0

/-- The block's row `j`'s input state, zero past the block's rows. -/
def inp (j : Nat) : KeccakState :=
  if j < J.n then Vector.ofFn fun l : Fin 25 => (J.lane j l).lane else zeroSt

/-- State `j` of the permuted states once the first `p` are permuted. -/
def outp (p j : Nat) : KeccakState := if j < p then keccakF1600 (J.inp j) else J.inp j

/-- The 200 bytes at frame offset `o` hold the state `s`. -/
def StAt (m : MachineData) (o : Nat) (s : KeccakState) : Prop :=
  BytesAt m.dmem (rspOf J.m0 + BitVec.ofNat 64 o) (lanesBytes s)

/-- **The gathered lanes**, rows below `k`: row `j` at `3592 + 200 j`, the rest zero. -/
def Lanes (k : Nat) (m : MachineData) : Prop :=
  ∀ j < runRows, J.StAt m (3592 + 200 * j) (if j < k then J.inp j else zeroSt)

/-- **The permuted states**, the first `p` permuted: state `j` at `9992 + 200 j`. -/
def Outs (p : Nat) (m : MachineData) : Prop :=
  ∀ j < runRows, J.StAt m (9992 + 200 * j) (J.outp p j)

end Job

section
variable [Kraken.Labels] (J : Job)

/-- **The words the piece computes first** (ghosts of `48`, `56`, `320`, `344`, `936(%rsp)`): the block's rows, the
height, `t`, `min 32 (height - 32 t)`, the trace rows. -/
def PostW (g : Nat → BitVec 64) : Prop :=
  g 1006 = BitVec.ofNat 64 J.n ∧ g 1007 = BitVec.ofNat 64 J.a.height ∧ g 1040 = BitVec.ofNat 64 J.t ∧
    g 1043 = BitVec.ofNat 64 (min runRows (J.a.height - J.st)) ∧ g 1117 = BitVec.ofNat 64 J.nR

/-- **Every cut's facts past the start**: the common facts, the block holding a trace row, `PostW`, the buffer the
padding block. -/
def Base (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  Common J g m ∧ J.st < J.nR ∧ PostW J g ∧
    BufB m.dmem (rspOf J.m0 + BitVec.ofNat 64 bufOff) (ProverAsm.Contract.Layout.padBuf .keccak)

/-- The gather's lane offsets (ghost, `c`): the frame word holding `c · height + 32 t`, lane `c`'s first index. -/
def laneIxG : List (Nat × Nat) :=
  [(1092, 1), (1088, 2), (1084, 3), (1104, 4), (1108, 5), (1156, 6), (1140, 7), (1152, 8), (1148, 9), (1144, 10),
    (1139, 11), (1138, 12), (1137, 13), (1136, 14), (1135, 15), (1134, 16), (1133, 17), (1132, 18), (1131, 19),
    (1130, 20), (1129, 21), (1128, 22), (1127, 23), (1126, 24)]

/-- **The gather's words**, at its cuts: the lanes' length (ghost 104), the lane offsets (`laneIxG`), lane 0's
count past `32 t` (`768(%rsp)`, saturating), the addresses of lanes 0 and 1 of row `32 t` (`984`, `992(%rsp)`),
`16 height` and `8 height` (`336(%rsp)`, R15), the rows' end `3592 + 200 n` (`1000(%rsp)`). -/
def GatherW (g : Nat → BitVec 64) (ib : BitVec 64) : Prop :=
  g 104 = BitVec.ofNat 64 J.a.inputs.size ∧
    (∀ q ∈ laneIxG, g q.1 = BitVec.ofNat 64 (q.2 * J.a.height + J.st)) ∧
    g 1096 = BitVec.ofNat 64 (J.a.inputs.size - J.st) ∧
    g 1124 = ib + BitVec.ofNat 64 (8 * J.st) ∧ g 1123 = ib + BitVec.ofNat 64 (8 * (J.a.height + J.st)) ∧
    g 1042 = BitVec.ofNat 64 (16 * J.a.height) ∧ g 115 = BitVec.ofNat 64 (8 * J.a.height) ∧
    g 1125 = rspOf J.m0 + BitVec.ofNat 64 (3592 + 200 * J.n)

/-- **At the gather's head**, row `j`: below the block's rows, rows before it gathered. -/
def GAt (j : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  Base J g m ∧ (∃ ib, GatherW J g ib ∧ (J.a.ctx .keccak).keccakInputs = J.a.inputs ∧
    ∀ i < J.a.inputs.size, BytesAt m.dmem (ib + BitVec.ofNat 64 (8 * i)) (J.a.inputs.getD i 0).toBytes) ∧
    j < J.n ∧ J.Lanes j m

/-- **At the gather's loads**, row `j`: as at its head, the 25 lanes it loads (regions 21 to 45) row `j`'s. -/
def LAt (j : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  GAt J j g m ∧ ∀ l < 25, ∀ u < 8, m.dmem.get? (g (60 + l) + BitVec.ofNat 64 u) =
    some (Sym.byteOf (BitVec.ofNat 64 (J.lane j l).lane.toNat) u)

/-- **Past the copy**: every row gathered, the permuted states the first `p`, at least `4 ⌊n/4⌋`, … -/
def OAt (p : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  Base J g m ∧ J.Lanes J.n m ∧ J.Outs p m ∧ p ≤ J.n

/-- **At group `q`'s head** (and past its `memset`, `z`: the 4-way lanes' 800 bytes at `1760(%rsp)` zero): the
first `4 q` states permuted, a whole group left (RBX's ghost 101 `4 ⌊n/4⌋ - 4 q`). -/
def GrAt (q : Nat) (z : Bool) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  OAt J (4 * q) g m ∧ 4 * (q + 1) ≤ J.n ∧ g 101 = BitVec.ofNat 64 (4 * (J.n / 4) - 4 * q) ∧
    (z → BytesAt m.dmem (rspOf J.m0 + BitVec.ofNat 64 1760) (List.replicate 800 0))

/-- The vector registers holding lanes at `cA`, with their numbers (`Keccak.BlockCuts.cA`). -/
def aRegs : List (RegMm × Nat) := [(.mm12, 12), (.mm6, 6), (.mm5, 5), (.mm7, 7), (.mm8, 8)]

/-- Lane `j` of the 4-way location `L`: its frame slot's word `j` (`o + 8 j` from RSP, `Keccak.PermLayout.inLoc`),
or vector register `mm i`'s lane `j` (ghost `300 + 4 i + j`). -/
def LocIs (m : MachineData) (g : Nat → BitVec 64) (L : ProverAsm.Keccak.X64.Loc) (j : Nat) (v : UInt64) : Prop :=
  match L with
  | .reg r => ∃ i, (r, i) ∈ aRegs ∧ g (300 + 4 * i + j) = v.toBitVec
  | .slot o => ∀ u < 8, m.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (o + 8 * j + u)) = some (Sym.byteOf v.toBitVec u)

/-- **Past group `q`'s 4-way Keccak-f** (`cA q`): its four states permuted, lane `i` of state `4 q + j` at
`inLoc[i]`'s lane `j`; the first `4 q` stored back. -/
def AAt (q : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  OAt J (4 * q) g m ∧ 4 * (q + 1) ≤ J.n ∧ g 101 = BitVec.ofNat 64 (4 * (J.n / 4) - 4 * q) ∧
    ∀ i : Fin 25, ∀ j < 4, LocIs J m g inLoc[i] j (keccakF1600 (J.inp (4 * q + j)))[i]

/-- **At `keccak_f`'s loop's head** (`cK`, and after its return `cKr`, `r`): `s ≥ 1` states left (RBX's ghost 101
`200 s`), the ones before permuted, the next one's address in RDI's (R14's after the return) ghost. -/
def KAt (r : Bool) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ s, 1 ≤ s ∧ s ≤ J.n % 4 ∧ g 101 = BitVec.ofNat 64 (200 * s) ∧
    OAt J (J.n - s + (if r then 1 else 0)) g m ∧
    g (if r then 114 else 105) = rspOf J.m0 + BitVec.ofNat 64 (9992 + 200 * (J.n - s + (if r then 1 else 0)))

/-- **At the rows' head on entry** (`cW`, row `0`): every state gathered and permuted. -/
def WAt0 (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  OAt J J.n g m ∧ (g 50).toNat = 0

end

/-! ## The table before the rows -/

section
variable [Kraken.Labels]

/-- The facts of `preCuts`' `n`-th cut, `keccak_f`'s two (`100`, `101`). -/
def preFact (J : Job) (n : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  if n = 0 then Common J
  else if n = 1 then fun g m => Base J g m ∧ J.Lanes 0 m
  else if n < 66 then (if n % 2 = 0 then GAt J ((n - 2) / 2) else LAt J ((n - 3) / 2))
  else if n = 66 then OAt J 0
  else if n < 99 then
    (match (n - 67) % 4 with
      | 0 => GrAt J ((n - 67) / 4) false
      | 1 => GrAt J ((n - 67) / 4) true
      | 2 => GrAt J ((n - 67) / 4) true
      | _ => AAt J ((n - 67) / 4))
  else if n = 99 then OAt J (4 * (J.n / 4))
  else if n = 100 then KAt J false
  else KAt J true

end

end

end ProverAsm.Layout.FillJob.Keccak
