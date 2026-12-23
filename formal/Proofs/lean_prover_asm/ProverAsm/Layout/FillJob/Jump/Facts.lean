module

public import ProverAsm.Layout.FillJob.Jump.Start
public import ProverAsm.Layout.FillJob.Jump.Model
public import ProverAsm.Layout.FillJob.GAtCall
public import ProverAsm.Bus.X64.LayoutTables.Contract

/-!
# `JUMP`'s block closure: the cuts' facts

The cuts (`Jump.Cuts`) as a table (`node`), their facts (`fact`) and the measure (`μ`) for `Cfg.spec2`.

Every cut's facts (`Common`): the runtime at some state from the start's (`BlockRtAt`), the direction flag clear,
and the ghosts that hold the start's (`keepG`: the regions' bases, the frame words the piece keeps, RBX).

A cut of the row loop is at row `j` (ghost 27) of the block, below `blen`; rows before `j` are written in the
buffer, the product of their nonzero conditions is the running product (ghost 229, RDI's copy at `232(%rsp)`; ghost
28 at the loop's head); the row's `Jrow` is at region 11's base (`RowBase`). Past the head its `Op`, a `Jump`, is at
region 12's (`RowIn`), and each cut has the row's lookups done so far (`Done`: `g_at` of the `i`-th index in its slot,
`slotG`), the cells read (`Cells`), the indices still needed (`Pend`), and what the cut's load reads (`Ld`: the 8
bytes at region 13's base, ghost 35, or 14's, ghost 36): `gpow`'s word (`G`), `TABLES.0`'s (`Z`), both tables'
words whose product is the lookup (`T`; the tables' words off the start's stack, which a call there uses), their
carry-less product in RAX, RDX (`M`); after `OnceLock::initialize`
(`I`), `TABLES` built and the index past `gpow`. At `TABLES.0`'s load `TABLES` is built too, which refutes the next
lookup's call of `OnceLock::initialize` there.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Model.Witness.Tables
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobJump (frameSize bufOff)
open LeanVM.Parameters (K)

@[expose] public section

/-- A block's job: the runtime, the stack, the workers' scratches, the fill's environment and arguments, the
runtime's state and the scratch lines at the start, the task and the start's state. -/
structure Job where
  rt : Runtime
  S : Nat
  T : Nat
  tbs : Nat → BitVec 64
  off : Nat
  y : FillEnv
  a : FillArgs
  σ0 : RtState
  lines : Nat → BitVec 64 × Nat
  t : Nat
  m0 : MachineData

namespace Job

variable (J : Job)

/-- The block's outer memory. -/
abbrev Out [Kraken.Labels] : BitVec 64 → Prop := OutB J.S frameSize J.σ0 J.T J.lines J.m0

/-- The rows of the block. -/
abbrev len : Nat := blen J.a J.t

/-- Row `j`. -/
abbrev r (j : Nat) : Jrow := row J.a J.t j

/-- Row `j`'s instruction's operands, `oc`, `od`, `of`. -/
def ops (j : Nat) : Nat × Nat × Nat :=
  match (jctx J.a).prog.getD (J.r j).pc default with
  | .jump oc od of => (oc, od, of)
  | _ => (0, 0, 0)

/-- Row `j`'s `i`-th index: `pc`, `fp`, `oc`, `od`, `of`, `rc`, `rd`, `rf`, `bytecode_read`. -/
def idx (j : Nat) : Nat → Nat
  | 0 => (J.r j).pc
  | 1 => (J.r j).fp
  | 2 => (J.ops j).1
  | 3 => (J.ops j).2.1
  | 4 => (J.ops j).2.2
  | 5 => (J.r j).rc
  | 6 => (J.r j).rd
  | 7 => (J.r j).rf
  | _ => (J.r j).bytecodeRead

/-- `g_at` of row `j`'s `i`-th index, as a word. -/
def gw (j i : Nat) : BitVec 64 := kWord ((jctx J.a).gAt (J.idx j i))

/-- The cell `fp + o` of row `j`'s `k`-th operand (`oc`, `od`, `of`). -/
def cidx (j k : Nat) : Nat := addU32 (J.r j).fp (J.idx j (k + 2))

/-- The low limb of the cell of row `j`'s `k`-th operand, as a word. -/
def cw (j k : Nat) : BitVec 64 := kWord (((jctx J.a).mem (J.cidx j k)).limb 0)

/-- The product of the nonzero conditions of the rows before `j`, as a word. -/
def accW (j : Nat) : BitVec 64 := kWord (prefProd (cond J.a J.t) j)

/-- Row `j`'s `Op`'s address: the program's buffer (the closure's copy at `cs`) plus `48 pc`. -/
def opAddr (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf J.m0.dmem J.y.cs 8) + BitVec.ofNat 64 (48 * (J.r j).pc)

/-- The buffer at the frame's `bufOff`, byte by byte. -/
def BufIs (m : MachineData) (buf : Buf 14) : Prop :=
  BufB m.dmem (rspOf J.m0 + BitVec.ofNat 64 bufOff) buf

end Job

/-- The ghosts of the lookups' slots: the frame's for the first five, registers for the next three. -/
def slotG : Nat → Nat
  | 0 => 209 | 1 => 208 | 2 => 207 | 3 => 206 | 4 => 205 | 5 => 115 | 6 => 112 | _ => 114

section
variable [Kraken.Labels] (J : Job)

/-- **Every cut's facts**: the runtime, the direction flag, the start's ghosts. -/
def Common (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  (∃ σ, BlockRtAt J.rt J.T J.tbs J.off J.σ0 J.lines J.m0.dmem σ m.dmem) ∧ m.df = false ∧
    ∀ x ∈ keepG, g x = startG J.y J.m0 x

/-- The 8 bytes at ghost `x`'s address hold `w`. -/
def Ld (x : Nat) (w : BitVec 64) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∀ u < 8, m.dmem.get? (g x + BitVec.ofNat 64 u) = some (Sym.byteOf w u)

/-- **A row-loop cut at row `j`**: the common facts, the block's rows' count in its two slots, rows before `j` in
the buffer, row `j`'s `Jrow` at region 11's base, bytes the claims read. -/
def RowBase (j : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  Common J g m ∧ (g 27).toNat = j ∧ j < J.len ∧ g 220 = BitVec.ofNat 64 J.len ∧ g 225 = BitVec.ofNat 64 J.len ∧
    J.BufIs m (fwd J.a J.t j) ∧ JrowAt J.m0.dmem (g 33) (J.r j) ∧ ∀ u < 24, J.a.reads (g 33 + BitVec.ofNat 64 u)

/-- Past the loop's head: the running product in its slot, the row's `Op` a `Jump` at region 12's base, its
address `opAddr`. -/
def RowIn (j : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  RowBase J j g m ∧ g 229 = J.accW j ∧
    (jctx J.a).prog.getD (J.r j).pc default = .jump (J.idx j 2) (J.idx j 3) (J.idx j 4) ∧ g 34 = J.opAddr j ∧
    OpAt J.m0.dmem (g 34) ((jctx J.a).prog.getD (J.r j).pc default)

/-- The first `s` lookups are in their slots. -/
def Done (j s : Nat) (g : Nat → BitVec 64) : Prop := ∀ i < s, g (slotG i) = J.gw j i

/-- The first `c` cells are in their slots (`224(%rsp)`, `216(%rsp)`, `8(%rsp)`). -/
def Cells (j c : Nat) (g : Nat → BitVec 64) : Prop :=
  (0 < c → g 228 = J.cw j 0) ∧ (1 < c → g 227 = J.cw j 1) ∧ (2 < c → g 201 = J.cw j 2)

/-- The indices `L` (ghost, index) are in their ghosts. -/
def Pend (j : Nat) (L : List (Nat × Nat)) (g : Nat → BitVec 64) : Prop :=
  ∀ p ∈ L, g p.1 = BitVec.ofNat 64 (J.idx j p.2)

/-- The operands' indices and `fp`, for the first five lookups. -/
def pend5 : List (Nat × Nat) := [(115, 1), (114, 2), (112, 3), (201, 4)]

/-- Lookup `i`'s kinds of cut: at `gpow`'s load, at `TABLES.0`'s, at both tables' loads, after `clmul`, after
`OnceLock::initialize`. -/
inductive LK | G | Z | T | M | I
  deriving DecidableEq

/-- The indices lookup `i`'s cut of kind `k` holds. -/
def pendOf : Nat → LK → List (Nat × Nat)
  | 0, .T | 0, .M => pend5
  | 0, _ => (113, 0) :: pend5
  | 4, .G => (101, 4) :: pend5
  | 4, .Z => (113, 4) :: pend5
  | i + 1, k => if i + 1 < 5 then pend5 else if k = .T ∨ k = .M then [] else [(113, i + 1)]

/-- What lookup `i`'s cut of kind `k` reads. -/
def LkFact (j i : Nat) : LK → (Nat → BitVec 64) → MachineData → Prop
  | .G, g, m => Ld 35 (J.gw j i) g m ∧ (i ≠ 4 ∧ i < 8 → g 100 = BitVec.ofNat 64 (J.a.gpow.size))
  | .Z, g, m => Ld 35 (J.gw j i) g m ∧ WordAt m.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
      ∀ u < 8, ¬ scratch J.m0 J.S (g 35 + BitVec.ofNat 64 u)
  | .T, g, m => ∃ w1 w2, Ld 35 w1 g m ∧ Ld 36 w2 g m ∧ NativeRustcVm.Field.kmul w1 w2 = J.gw j i ∧
      ∀ u < 8, ¬ scratch J.m0 J.S (g 35 + BitVec.ofNat 64 u) ∧ ¬ scratch J.m0 J.S (g 36 + BitVec.ofNat 64 u)
  | .M, g, _ => ∃ w1 w2, g 100 = (NativeRustcVm.Field.clmul w1 w2).1 ∧ g 102 = (NativeRustcVm.Field.clmul w1 w2).2 ∧
      NativeRustcVm.Field.kmul w1 w2 = J.gw j i
  | .I, _, m => J.a.gpow.size ≤ J.idx j i ∧ WordAt m.dmem (addrOf gPowTablesLabel + 48#64) 4 0

/-- **Lookup `i`'s cut of kind `k`**, at some row. -/
def LkAt (i : Nat) (k : LK) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ j, RowIn J j g m ∧ Done J j i g ∧ Cells J j (if i < 5 then 1 else 3) g ∧ Pend J j (pendOf i k) g ∧
    LkFact J j i k g m

/-- The indices the cells' cut `k` holds. -/
def cPend : Nat → List (Nat × Nat)
  | 0 => [(113, 0), (115, 1), (114, 2)]
  | 1 => (113, 0) :: pend5
  | 2 => [(115, 1), (201, 4)]
  | 3 => [(115, 1), (201, 4)]
  | _ => []

/-- **The cells' cuts** (`Memory::cell` of `oc`, `od`, `of`): at the page's load (`k` even) the page's address,
at the cell's load (`k` odd) the cell's low limb; at `od`'s, RCX the pages' count, which `of`'s test reads. -/
def CAt (k : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ j, RowIn J j g m ∧ Done J j (if k < 2 then 0 else 5) g ∧ Cells J j (k / 2) g ∧
    Pend J j (cPend k) g ∧
    (k % 2 = 0 → ∃ cx, (cx = 0 ∧ g 101 = BitVec.ofNat 64 (J.cidx j 0) ∨ cx = 1 ∧ g 112 = BitVec.ofNat 64 (J.cidx j 1) ∨
        cx = 2 ∧ g 115 = BitVec.ofNat 64 (J.cidx j 2)) ∧ cx = k / 2 ∧
      J.cidx j cx / 2 ^ 16 < J.a.mem.pages.size ∧ Ld 35 (J.a.pages (J.cidx j cx / 2 ^ 16)) g m) ∧
    (k % 2 = 1 → Ld 35 (J.cw j (k / 2)) g m) ∧ (k / 2 = 1 → g 101 = BitVec.ofNat 64 J.a.mem.pages.size)

/-- **The loop's head** at row `j`: the running product in RDI. -/
def RAt (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ j, RowBase J j g m ∧ g 28 = J.accW j

/-- **The `Op`'s load** at row `j`: the running product in RDI, the row's `pc` below the program's length, the `Op`
at region 12's base, the `pc` in R13. -/
def OAt (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ j, RowBase J j g m ∧ g 28 = J.accW j ∧ (J.r j).pc < J.a.prog.size ∧ g 34 = J.opAddr j ∧
    g 113 = BitVec.ofNat 64 (J.r j).pc

/-- **After `F64::inv` of the product**: every row in the buffer, RAX the product's inverse. -/
def VAt (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  Common J g m ∧ 0 < J.len ∧ g 220 = BitVec.ofNat 64 J.len ∧ J.BufIs m (fwd J.a J.t J.len) ∧
    g 100 = kWord (prefProd (cond J.a J.t) J.len)⁻¹

/-- **The backward pass's head** before row `i - 1` (RSI `i`): the hints of the rows from `i` written, RAX the
inverse of the product of the conditions before `i`. -/
def BAt (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  Common J g m ∧ 1 ≤ (g 106).toNat ∧ (g 106).toNat ≤ J.len ∧ J.BufIs m (bwd J.a J.t (g 106).toNat) ∧
    g 100 = kWord (prefProd (cond J.a J.t) (g 106).toNat)⁻¹

/-- **The end**: the block in the buffer. -/
def EAt (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  Common J g m ∧ J.BufIs m (blockOut .jump J.a J.t)

end

/-! ## The table -/

/-- Lookup `i`'s cut of kind `k`. -/
def lkCut : Nat → LK → Cut2
  | 0, .G => cG0 | 0, .Z => cZ0 | 0, .T => cT0 | 0, .M => cM0 | 0, .I => cI0
  | 1, .G => cG1 | 1, .Z => cZ1 | 1, .T => cT1 | 1, .M => cM1 | 1, .I => cI1
  | 2, .G => cG2 | 2, .Z => cZ2 | 2, .T => cT2 | 2, .M => cM2 | 2, .I => cI2
  | 3, .G => cG3 | 3, .Z => cZ3 | 3, .T => cT3 | 3, .M => cM3 | 3, .I => cI3
  | 4, .G => cG4 | 4, .Z => cZ4 | 4, .T => cT4 | 4, .M => cM4 | 4, .I => cI4
  | 5, .G => cG5 | 5, .Z => cZ5 | 5, .T => cT5 | 5, .M => cM5 | 5, .I => cI5
  | 6, .G => cG6 | 6, .Z => cZ6 | 6, .T => cT6 | 6, .M => cM6 | 6, .I => cI6
  | 7, .G => cG7 | 7, .Z => cZ7 | 7, .T => cT7 | 7, .M => cM7 | 7, .I => cI7
  | _, .G => cG8 | _, .Z => cZ8 | _, .T => cT8 | _, .M => cM8 | _, .I => cI8

/-- The kinds in the table's order. -/
def lkOf : Nat → LK
  | 0 => .G | 1 => .Z | 2 => .T | 3 => .M | _ => .I

/-- The cuts: `c0`, the loop's head, the cells' six, the lookups' (`8 + 5 i + k`), `cV`, `cB`, `cW`, the `Op`'s
load `cO`, `cE`. -/
def node (n : Nat) : Cut2 :=
  if n = 0 then c0 else if n = 1 then cR else if n < 8 then
    (match n - 2 with | 0 => cC0 | 1 => cC1 | 2 => cC2 | 3 => cC3 | 4 => cC4 | _ => cC5)
  else if n < 53 then lkCut ((n - 8) / 5) (lkOf ((n - 8) % 5))
  else if n = 53 then cV else if n = 54 then cB else if n = 55 then cW else if n = 56 then cO else cE

section
variable [Kraken.Labels]

/-- The cuts' facts. -/
def fact (J : Job) (n : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  if n = 0 then Common J else if n = 1 then RAt J else if n < 8 then CAt J (n - 2)
  else if n < 53 then LkAt J ((n - 8) / 5) (lkOf ((n - 8) % 5))
  else if n = 53 then VAt J else if n = 54 then BAt J else if n = 55 then fun _ _ => False else if n = 56 then OAt J
  else EAt J

end

/-- A row-loop cut's place in its row: the head `0`, the `Op`'s load `1`, the first cell's `2`, `3`, lookup `i`'s
from `4 + 3 i` (`4 + 3 i` after `OnceLock::initialize`, one more at both tables' loads, two more at the others),
the other cells' `19` to `22`, the last lookups' from `23 + 3 (i - 5)`. -/
def rank (n : Nat) : Nat :=
  if n = 1 then 0 else if n = 56 then 1 else if n < 4 then n else if n < 8 then n + 15 else
    let i := (n - 8) / 5
    (if i < 5 then 4 + 3 * i else 23 + 3 * (i - 5)) + (match lkOf ((n - 8) % 5) with | .I => 0 | .T => 1 | _ => 2)

/-- The measure: in the loop, `64` per row left less the cut's place in its row; then the backward pass, one per
row left. -/
def μ (J : Job) (n : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  if n = 0 then 64 * 33 + 100 else if n < 53 ∨ n = 56 then 64 * (J.len - (g 27).toNat) + 40 - rank n
  else if n = 53 then 40 else if n = 54 then (g 106).toNat + 2 else if n = 55 then 1 else 0

end

end ProverAsm.Layout.FillJob.Jump
