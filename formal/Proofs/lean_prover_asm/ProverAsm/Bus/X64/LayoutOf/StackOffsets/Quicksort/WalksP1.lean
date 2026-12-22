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

sym_walk wD0 := run code (jumpTable code) cuts d0.i d0.S

sym_walk wPk := run code (jumpTable code) cuts pk.i pk.S

sym_walk wAn := run code (jumpTable code) cuts an.i an.S

sym_walk wAn1 := run code (jumpTable code) cuts an1.i an1.S

/-! ## The edges' checks -/

theorem okLpD0 : callOk2 [] [] [] lp d0 1 wLp.S0 (writable lp) [] [] = true := by
  decide +kernel

theorem okLpM3 : callOk2 σLpM3 [(Reg64.rax, 26)] [] lp m3r 5 wLp.S1 (writable lp) [] [] = true := by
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

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
