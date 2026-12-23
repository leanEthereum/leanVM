module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.CutsP
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.CutsP
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure06

/-!
# `quicksort`'s walks: the pivot

From the loop's head to `drift::sort`, to `median3_rec` or the median of three (`md`), to the pivot (`pk`), past an ancestor pivot (`an`, `an1`), into either partition. Every edge check is its own theorem, by the kernel on the walk's states.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

sym_walk wLp := run code (jumpTable code) cuts lp.i lp.S

sym_walk wMd := run code (jumpTable code) cuts md.i md.S

sym_walk wM3r := run code (jumpTable code) cuts m3r.i m3r.S

sym_walk wDc := run code (jumpTable code) cuts dc.i dc.S

sym_walk wD0 := run code (jumpTable code) cuts d0.i d0.S

sym_walk wPk := run code (jumpTable code) cuts pk.i pk.S

sym_walk wAn := run code (jumpTable code) cuts an.i an.S

sym_walk wAn1 := run code (jumpTable code) cuts an1.i an1.S

/-! ## The edges' checks -/

theorem okLpDc : edgeOkF 18 [] lp dc 5 wLp.S0 (writable lp) = true := by
  decide +kernel

theorem okDcD0 : callOk2 [] [] [] dc d0 1 wDc.S0 (writable dc) [] [] = true := by
  decide +kernel

theorem okLpM3 : callOk2 σLpM3 [(Reg64.rax, 26)] [] lp m3r 5 wLp.S1 (writable lp) [(5, 0, 8), (6, 0, 8), (7, 0, 8)] [] = true := by
  decide +kernel

theorem okLpMd : edgeOkF 18 σLpMd lp md 8 wLp.S3 (writable lp) = true := by
  decide +kernel

theorem okMdPk1 : edgeOkF 18 σMdPk1 md pk 5 wMd.S1 (writable md) = true := by
  decide +kernel

theorem okMdPk2 : edgeOkF 18 σMdPk2 md pk 5 wMd.S2 (writable md) = true := by
  decide +kernel

theorem okM3Pk : edgeOkF 18 σM3Pk m3r pk 5 wM3r.S0 (writable m3r) = true := by
  decide +kernel

theorem okD0X : edgeOkF 18 [] d0 x 1 wD0.S0 (writable d0) = true := by
  decide +kernel

theorem okPkAn : edgeOkF 18 σPkAn pk an 5 wPk.S7 (writable pk) = true := by
  decide +kernel

theorem okPkA0 : edgeOkF 18 σPkA0 pk a0 5 wPk.S6 (writable pk) = true := by
  decide +kernel

theorem okPkB0 : edgeOkF 18 σPkB0 pk b0 5 wPk.S4 (writable pk) = true := by
  decide +kernel

theorem okPkPv : edgeOkF 18 σPkPv pk pv 5 wPk.S2 (writable pk) = true := by
  decide +kernel

theorem okAnAn1 : edgeOkF 18 σAnAn1 an an1 6 wAn.S1 (writable an) = true := by
  decide +kernel

theorem okAn1Eq0 : edgeOkF 18 [] an1 eq0 5 wAn1.S0 (writable an1) = true := by
  decide +kernel

theorem okAn1A0 : edgeOkF 18 σAn1A0 an1 a0 5 wAn1.S7 (writable an1) = true := by
  decide +kernel

theorem okAn1B0 : edgeOkF 18 σAn1B0 an1 b0 5 wAn1.S5 (writable an1) = true := by
  decide +kernel

theorem okAn1Pv : edgeOkF 18 σAn1Pv an1 pv 5 wAn1.S3 (writable an1) = true := by
  decide +kernel

/-! ## The calls' arguments -/

theorem argsDcD0 : Args wDc.S0 (.var 22) (.var 23) (.var 3) (.var 2) ∧ wDc.S0.reg .r8 = some (.lit 1) ∧
    wDc.S0.reg .r9 = some (.load 2 0 8) := by decide +kernel

theorem argsLpM3 : Args wLp.S1 (.var 22) vBS vCS nq ∧ wLp.S1.reg .r8 = some (.load 2 0 8) := by
  decide +kernel

/-! ## The leaves' writes: the frame and the regions each writes -/

theorem wrLp : writesWithin wLp.S0 [(0, 0, 128)] = true ∧
    writesWithin wLp.S1 [(0, 0, 128)] = true ∧
    writesWithin wLp.S2 [(0, 0, 128)] = true ∧
    writesWithin wLp.S3 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrDc : writesWithin wDc.S0 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrMd : writesWithin wMd.S0 [(0, 0, 128)] = true ∧
    writesWithin wMd.S1 [(0, 0, 128)] = true ∧
    writesWithin wMd.S2 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrM3r : writesWithin wM3r.S0 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrPk : writesWithin wPk.S0 [(0, 0, 128)] = true ∧
    writesWithin wPk.S1 [(0, 0, 128)] = true ∧
    writesWithin wPk.S2 [(0, 0, 128)] = true ∧
    writesWithin wPk.S3 [(0, 0, 128)] = true ∧
    writesWithin wPk.S4 [(0, 0, 128)] = true ∧
    writesWithin wPk.S5 [(0, 0, 128)] = true ∧
    writesWithin wPk.S6 [(0, 0, 128)] = true ∧
    writesWithin wPk.S7 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrAn : writesWithin wAn.S0 [(0, 0, 128)] = true ∧
    writesWithin wAn.S1 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrAn1 : writesWithin wAn1.S0 [(0, 0, 128)] = true ∧
    writesWithin wAn1.S1 [(0, 0, 128)] = true ∧
    writesWithin wAn1.S2 [(0, 0, 128)] = true ∧
    writesWithin wAn1.S3 [(0, 0, 128)] = true ∧
    writesWithin wAn1.S4 [(0, 0, 128)] = true ∧
    writesWithin wAn1.S5 [(0, 0, 128)] = true ∧
    writesWithin wAn1.S6 [(0, 0, 128)] = true ∧
    writesWithin wAn1.S7 [(0, 0, 128)] = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
