module

public import ProverAsm.Bus.X64.Balance.Decompose.Block
public import ProverAsm.Bus.X64.Balance.LeafChk
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Decompose.Block
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public import ProverAsm.Bus.X64.Balance.Forms.Edges
public meta import ProverAsm.Bus.X64.Balance.Forms.Edges

/-!
# `decompose_prove`'s blocks loop: the walks of the owned blocks

The walks from the blocks loop's cuts through an owned block (`Decompose.Block`), one per side, and their leaves'
checks: the head's walk (`w_cD s`) is its label, an edge to `cO s` that writes nothing (`w_cD_ok`); `cO s`'s
(`w_cO_ok`) panics when `ζ`'s length is not the layout's `μ` or `owners[s]` is empty, ends the side when it has no
blocks (an edge to `cS s`), and reaches the first block (an edge to `cBk0 s` under `σO s`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk w_cD0 := run code jumpTargets cutsB (cD 0).i (cD 0).S

sym_walk w_cD1 := run code jumpTargets cutsB (cD 1).i (cD 1).S

sym_walk w_cD2 := run code jumpTargets cutsB (cD 2).i (cD 2).S

/-- The head's walk to `cO s`: an edge that writes nothing, `cO s`'s new region from 7 on. -/
def cDChk (s : Nat) (S : SState) : Bool :=
  edgeOk2 [] (cD s) (cO s) 7 S [] && ((cD s).dirty ++ []).all (covered [] [] (cD s) (cO s)) && S.mem.isEmpty

theorem w_cD0_ok : cDChk 0 w_cD0.S0 = true := by decide +kernel

theorem w_cD1_ok : cDChk 1 w_cD1.S0 = true := by decide +kernel

theorem w_cD2_ok : cDChk 2 w_cD2.S0 = true := by decide +kernel

sym_walk w_cO0 := run code jumpTargets cutsB (cO 0).i (cO 0).S

sym_walk w_cO1 := run code jumpTargets cutsB (cO 1).i (cO 1).S

sym_walk w_cO2 := run code jumpTargets cutsB (cO 2).i (cO 2).S

/-- The ghosts at the first block: the side's first block (85), index 0 (81), the jobs empty (82 to 84), `owners[s]`'
buffer and length (88, 89), the owner entry (90), `.LCPI332_6` (140). -/
def σO (s : Nat) : List (Nat × Sym) :=
  [(85, sv s 57), (81, .lit 0), (82, .lit 8), (83, .lit 0), (84, .lit 0), (88, .load 7 (24 * s + 8) 8),
    (89, .load 7 (24 * s + 16) 8), (90, .load 7 (24 * s + 8) 8), (140, .label ".LCPI332_6")]

/-- `cO s`'s walk: two panics (`S0`, `S2`), the side's end (`S1`), the first block (`S3`). -/
def cOChk (s : Nat) (S0 S1 S2 S3 : SState) : Bool :=
  Forms.stopChk S0 && Forms.stopChk S2 &&
  edgeOk2 [] (cO s) (cS s) 7 S1 limO && ((cO s).dirty ++ limO).all (covered [] [] (cO s) (cS s)) &&
  edgeOk2 (σO s) (cO s) (cBk0 s) 7 S3 limO && ((cO s).dirty ++ limO).all (covered (σO s) [] (cO s) (cBk0 s))

theorem w_cO0_ok : cOChk 0 w_cO0.S0 w_cO0.S1 w_cO0.S2 w_cO0.S3 = true := by decide +kernel

theorem w_cO1_ok : cOChk 1 w_cO1.S0 w_cO1.S1 w_cO1.S2 w_cO1.S3 = true := by decide +kernel

theorem w_cO2_ok : cOChk 2 w_cO2.S0 w_cO2.S1 w_cO2.S2 w_cO2.S3 = true := by decide +kernel

sym_walk w_cH0 := run code jumpTargets cutsB (cH 0).i (cH 0).S

sym_walk w_cH1 := run code jumpTargets cutsB (cH 1).i (cH 1).S

sym_walk w_cH2 := run code jumpTargets cutsB (cH 2).i (cH 2).S

sym_walk w_cBk0 := run code jumpTargets cutsB (cBk 0).i (cBk 0).S

sym_walk w_cBk1 := run code jumpTargets cutsB (cBk 1).i (cBk 1).S

sym_walk w_cBk2 := run code jumpTargets cutsB (cBk 2).i (cBk 2).S

/-- The block's address (ghost 85) as region 8's base, which `cBk s` holds it as. -/
def σH : List (Nat × Sym) := [(85, .ptr 8 0)]

/-- `cBk s`'s walk's leaf at a `None` block with no coordinates (`S0`): the blocks loop's head, an edge that writes
nothing and drops the block's regions. -/
def cBkHChk (s : Nat) (S : SState) : Bool :=
  edgeOk2 σH (cBk s) (cH s) 8 S [] && ((cBk s).dirty ++ []).all (covered σH [] (cBk s) (cH s)) && S.mem.isEmpty

theorem w_cBk0_H : cBkHChk 0 w_cBk0.S0 = true := by decide +kernel

theorem w_cBk1_H : cBkHChk 1 w_cBk1.S0 = true := by decide +kernel

theorem w_cBk2_H : cBkHChk 2 w_cBk2.S0 = true := by decide +kernel

/-- `cBk s`'s walk's panic (`S3`): the index past the layout's offsets. -/
theorem w_cBk0_P : Forms.stopChk w_cBk0.S3 = true := by decide +kernel

theorem w_cBk1_P : Forms.stopChk w_cBk1.S3 = true := by decide +kernel

theorem w_cBk2_P : Forms.stopChk w_cBk2.S3 = true := by decide +kernel

/-- A framework block's first coordinate: ghost 85 region 8's base, 94 the coordinates' buffer, 95 their end. -/
def σBK : List (Nat × Sym) :=
  [(85, .ptr 8 0), (94, .var 91), (95, addS (.var 91) (.bin .shl .W64 (.var 92) (.lit 5)))]

/-- `cBk s`'s walk's leaf at a `None` block with coordinates (`S2`): the coordinates loop, an edge that writes
nothing, region 8 the first coordinate's tag. -/
theorem w_cBk0_K : quietChk σBK (cBk 0) (cK 0) 8 w_cBk0.S2 = true := by decide +kernel

theorem w_cBk1_K : quietChk σBK (cBk 1) (cK 1) 8 w_cBk1.S2 = true := by decide +kernel

theorem w_cBk2_K : quietChk σBK (cBk 2) (cK 2) 8 w_cBk2.S2 = true := by decide +kernel

/-- The owner entry's table's address (ghost 132), 8 bytes past its tag. -/
def σW : List (Nat × Sym) := [(132, addS (.var 90) (.lit 8))]

/-- `cBk s`'s walk's leaf at an owned block (`S3`, as the panic): `cOw s`, an edge that writes nothing, region 9
(the entry's table) new. -/
theorem w_cBk0_W : quietChk σW (cBk 0) (cOw 0) 9 w_cBk0.S3 = true := by decide +kernel

theorem w_cBk1_W : quietChk σW (cBk 1) (cOw 1) 9 w_cBk1.S3 = true := by decide +kernel

theorem w_cBk2_W : quietChk σW (cBk 2) (cOw 2) 9 w_cBk2.S3 = true := by decide +kernel

/-- The next block's ghosts: its address 40 bytes on (85), its index one more (81), its owner entry (90). -/
def σN : List (Nat × Sym) :=
  [(85, addS (.lit 40) (.var 85)), (81, addS (.var 81) (.lit 1)),
    (90, addS (.var 88) (mulS (addS (addS (.var 81) (.lit 1)) (mulS (addS (.var 81) (.lit 1)) (.lit 2))) (.lit 8)))]

/-- `cH s`'s walk's panic (`S3`, the next index past `owners[s]`) and its next block (`S4`, an edge to `cBk0 s` under
`σN`). -/
def cHNChk (s : Nat) (S3 S4 : SState) : Bool :=
  Forms.stopChk S3 && edgeOk2 σN (cH s) (cBk0 s) 8 S4 limO &&
    ((cH s).dirty ++ limO).all (covered σN [] (cH s) (cBk0 s))

theorem w_cH0_N : cHNChk 0 w_cH0.S3 w_cH0.S4 = true := by decide +kernel

theorem w_cH1_N : cHNChk 1 w_cH1.S3 w_cH1.S4 = true := by decide +kernel

theorem w_cH2_N : cHNChk 2 w_cH2.S3 w_cH2.S4 = true := by decide +kernel

/-- `cH s`'s walk's leaf at the blocks' end with no jobs and none allocated (`S0`): the side's end, an edge that
drops region 7. -/
def cHSChk (s : Nat) (S : SState) : Bool :=
  edgeOk2 [] (cH s) (cS s) 7 S limO && ((cH s).dirty ++ limO).all (covered [] [] (cH s) (cS s))

theorem w_cH0_S : cHSChk 0 w_cH0.S0 = true := by decide +kernel

theorem w_cH1_S : cHSChk 1 w_cH1.S0 = true := by decide +kernel

theorem w_cH2_S : cHSChk 2 w_cH2.S0 = true := by decide +kernel

/-- The call of `free` on the jobs' buffer (ghost 82) at the blocks' end with no jobs, returning to the side's end. -/
def cbF (s : Nat) : CallB := { B := cS s, p := 7, res := [], σ := some [], args := [(.rdi, .var 82)] }

/-- `cH s`'s walk's leaf at the blocks' end with no jobs and a buffer (`S1`): `free` of the buffer, the leaf
writing the frame below the pushes. -/
def cHFChk (s : Nat) (S : SState) : Bool :=
  leafOk (cH s) (.callTo (cbF s)) ⟨[], S, .call "free" 5314⟩ && writesWithin S limO

theorem w_cH0_F : cHFChk 0 w_cH0.S1 = true := by decide +kernel

theorem w_cH1_F : cHFChk 1 w_cH1.S1 = true := by decide +kernel

theorem w_cH2_F : cHFChk 2 w_cH2.S1 = true := by decide +kernel

/-- The first job's address (ghost 143), the jobs' buffer. -/
def σJ0 : List (Nat × Sym) := [(143, .var 82)]

/-- `cH s`'s walk's leaf at the blocks' end with jobs (`S2`): the jobs loop's first job, an edge whose new region 7
is the job. -/
def cHJChk (s : Nat) (S : SState) : Bool :=
  edgeOk2 σJ0 (cH s) (cJb s) 7 S limO && ((cH s).dirty ++ limO).all (covered σJ0 [] (cH s) (cJb s))

theorem w_cH0_J : cHJChk 0 w_cH0.S2 = true := by decide +kernel

theorem w_cH1_J : cHJChk 1 w_cH1.S2 = true := by decide +kernel

theorem w_cH2_J : cHJChk 2 w_cH2.S2 = true := by decide +kernel

sym_walk w_cOw0 := run code jumpTargets cutsB (cOw 0).i (cOw 0).S

sym_walk w_cOw1 := run code jumpTargets cutsB (cOw 1).i (cOw 1).S

sym_walk w_cOw2 := run code jumpTargets cutsB (cOw 2).i (cOw 2).S

/-- The owner entry's column's address (ghost 133), the block's offset's (97), the table (98). -/
def σF (s : Nat) : List (Nat × Sym) := [(133, addS (.var 132) (.lit 8)), (97, offAddr s), (98, .load 9 0 8)]

/-- `cOw s`'s walk: the panic at too many bits (`S0`), `cOf s` (`S1`, regions 9 and 10 new). -/
def cOwChk (s : Nat) (S0 S1 : SState) : Bool :=
  Forms.stopChk S0 && edgeOk2 (σF s) (cOw s) (cOf s) 9 S1 limO &&
    ((cOw s).dirty ++ limO).all (covered (σF s) [] (cOw s) (cOf s))

theorem w_cOw0_ok : cOwChk 0 w_cOw0.S0 w_cOw0.S1 = true := by decide +kernel

theorem w_cOw1_ok : cOwChk 1 w_cOw1.S0 w_cOw1.S1 = true := by decide +kernel

theorem w_cOw2_ok : cOwChk 2 w_cOw2.S0 w_cOw2.S1 = true := by decide +kernel

sym_walk w_cOf0 := run code jumpTargets cutsB (cOf 0).i (cOf 0).S

sym_walk w_cOf1 := run code jumpTargets cutsB (cOf 1).i (cOf 1).S

sym_walk w_cOf2 := run code jumpTargets cutsB (cOf 2).i (cOf 2).S

sym_walk w_cA0 := run code jumpTargets cutsB (cA 0).i (cA 0).S

sym_walk w_cA1 := run code jumpTargets cutsB (cA 1).i (cA 1).S

sym_walk w_cA2 := run code jumpTargets cutsB (cA 2).i (cA 2).S

sym_walk w_cSel0 := run code jumpTargets cutsB (cSel 0).i (cSel 0).S

sym_walk w_cSel1 := run code jumpTargets cutsB (cSel 1).i (cSel 1).S

sym_walk w_cSel2 := run code jumpTargets cutsB (cSel 2).i (cSel 2).S

sym_walk w_cP20 := run code jumpTargets cutsB (cP2 0).i (cP2 0).S

sym_walk w_cP21 := run code jumpTargets cutsB (cP2 1).i (cP2 1).S

sym_walk w_cP22 := run code jumpTargets cutsB (cP2 2).i (cP2 2).S

sym_walk w_cS10 := run code jumpTargets cutsB (cS1 0).i (cS1 0).S

sym_walk w_cS11 := run code jumpTargets cutsB (cS1 1).i (cS1 1).S

sym_walk w_cS12 := run code jumpTargets cutsB (cS1 2).i (cS1 2).S

sym_walk w_cE0 := run code jumpTargets cutsB (cE 0).i (cE 0).S

sym_walk w_cE1 := run code jumpTargets cutsB (cE 1).i (cE 1).S

sym_walk w_cE2 := run code jumpTargets cutsB (cE 2).i (cE 2).S

sym_walk w_cF0 := run code jumpTargets cutsB (cF 0).i (cF 0).S

sym_walk w_cF1 := run code jumpTargets cutsB (cF 1).i (cF 1).S

sym_walk w_cF2 := run code jumpTargets cutsB (cF 2).i (cF 2).S

sym_walk w_cC0 := run code jumpTargets cutsB (cC 0).i (cC 0).S

sym_walk w_cC1 := run code jumpTargets cutsB (cC 1).i (cC 1).S

sym_walk w_cC2 := run code jumpTargets cutsB (cC 2).i (cC 2).S

sym_walk w_cAc0 := run code jumpTargets cutsB (cAc 0).i (cAc 0).S

sym_walk w_cAc1 := run code jumpTargets cutsB (cAc 1).i (cAc 1).S

sym_walk w_cAc2 := run code jumpTargets cutsB (cAc 2).i (cAc 2).S

sym_walk w_cFr0 := run code jumpTargets cutsB (cFr 0).i (cFr 0).S

sym_walk w_cFr1 := run code jumpTargets cutsB (cFr 1).i (cFr 1).S

sym_walk w_cFr2 := run code jumpTargets cutsB (cFr 2).i (cFr 2).S

end

end ProverAsm.Bus.X64.Balance
