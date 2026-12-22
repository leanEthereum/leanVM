module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColTwin
public import ProverX64V3Clmul.Pool.Basic

/-!
# `fold_group`'s column loop, one pass, run by the symbolic executor (x86-64)

The column loop of `fold_columns` (`.LBB<f>_6` for the first half of the rows, `.LBB<f>_8` for the
second) has the same body in every instance of `fold_group`: it loads the column's 32 bytes at
`colsOff(%rsp,%rcx)` (first half) or `(%rcx)` (second half), splits them into nibbles with the mask
in YMM0, and adds the images of the nibbles in the sixteen tables at `-480(%rax)` (first half) or
`-480(%nibR,%rax)` (second half) into the accumulators YMM8 down to YMM1 (`accReg`); RCX advances by
`64` and RAX by `1536`.

The run starts from `colS0`: region 0 the column's 32 bytes, region 1 the 512 bytes of the tables
(the eight entries of the column's limb), both read-only; YMM0 and the accumulators their atoms.
`colOk` checks a run of the body: the accumulators are `stepTwin` of the atoms and the loads, the
counters advanced, everything else kept. `col_iter`: one pass of the machine, from `colOk`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Mle

@[expose] public section

/-- A vector register's eight lanes, its atoms. -/
def atomsL (r : RegMm) : List Sym := mkLanes 8 (Sym.vreg r)

/-- The register of accumulator `i`: YMM8 down to YMM1. -/
def accReg (i : Nat) : RegMm := [.mm8, .mm7, .mm6, .mm5, .mm4, .mm3, .mm2, .mm1].getD i .mm1

/-- The lanes of a 32-byte load at `off` in region `r`. -/
def ldL (r off : Nat) : List Sym := mkLanes 4 fun j ↦ .load r (off + 8 * j) 8

/-- `S` with the registers `rs` their atoms. -/
def withAtoms (S : SState) : List RegMm → SState
  | [] => S
  | r :: rs => withAtoms (S.setVReg r (atomsL r)) rs

/-- The column's address but its displacement: `RSP + RCX` (first half), RCX (second). -/
def colAlias (h : Nat) : Sym := if h = 0 then .bin .add .W64 (.reg .rsp) (.reg .rcx) else .reg .rcx

/-- The tables' address but their displacement `-480`: RAX (first half), `nibR + RAX` (second). -/
def nibAlias (h : Nat) (nibR : Reg64) : Sym :=
  if h = 0 then .reg .rax else .bin .add .W64 (.reg nibR) (.reg .rax)

/-- The registers the pass reads as atoms: the mask and the accumulators. -/
def colVRegs : List RegMm := .mm0 :: (List.range 8).map accReg

/-- **The pass's start**: region 0 the column's 32 bytes (`colsOff` from `RSP + RCX` in the first
half, at RCX in the second), region 1 the tables, `480` below `nibAlias`; both read-only. -/
def colS0 (h colsOff : Nat) (nibR : Reg64) : SState :=
  withAtoms (((initRo [0, 1] [32, 512]).withAlias (colAlias h) 0
    (if h = 0 then -(colsOff : Int) else 0)).withAlias (nibAlias h nibR) 1 480) colVRegs

/-- The loop's condition: RCX `+ 64` (first half) or RAX `+ 1536` (second) not `lim`. -/
def cntCond (h lim : Nat) : SBool :=
  if h = 0 then .not (.cmp .eq .W64 (.bin .add .W64 (.lit 64) (.reg .rcx)) (.lit lim))
  else .not (.cmp .eq .W64 (.bin .add .W64 (.lit 1536) (.reg .rax)) (.lit lim))

/-- The accumulators after the pass, symbolic. -/
def colTwin (i : Nat) : List Sym :=
  stepTwin (atomsL .mm0) (ldL 0 0) (fun t ↦ ldL 1 (32 * t)) (fun i ↦ atomsL (accReg i)) i

/-- The checks of a run's end: it branches to `lbl` on `cntCond`, writes nothing, advances RCX and
RAX and keeps the other registers, keeps YMM0, and the accumulators are `colTwin`'s. -/
def colEndOk (h lim : Nat) (lbl : Label) : Option (SState × Exit) → Bool
  | some (S, .cond c l) =>
    l == lbl && c == cntCond h lim && S.mem.isEmpty &&
    S.reg .rcx == some (.bin .add .W64 (.lit 64) (.reg .rcx)) &&
    S.reg .rax == some (.bin .add .W64 (.lit 1536) (.reg .rax)) &&
    allRegs.all (fun r ↦ r == .rcx || r == .rax || S.reg r == some (.reg r)) &&
    S.vreg .mm0 == some (atomsL .mm0) &&
    (List.range 8).all fun i ↦ S.vreg (accReg i) == some (colTwin i)
  | _ => false

/-- **The check of the loop's body** `blk`: its run from `colS0` ends as `colEndOk` says. -/
def colOk (blk : List Directive) (h colsOff : Nat) (nibR : Reg64) (lim : Nat) (lbl : Label) : Bool :=
  colEndOk h lim lbl (exec blk (colS0 h colsOff nibR))

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
