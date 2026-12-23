module

public import ProverAsm.Layout.FillJob.Tramp.Cuts
public meta import ProverAsm.Layout.FillJob.Tramp.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure23
public meta import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure23

/-!
# `DEREF`'s fill trampoline's walks

The offsets of `ProverX64V3Clmul.Witness.Closure0Closure23.code` (`derefO`) and the walks between its cuts
(`ProverAsm.Contract.Layout.FillTramp.Cuts`), each leaf checked by the kernel here, where the walks' states are
definitions (`walks`).
-/

namespace ProverAsm.Contract.Layout.FillTramp.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Witness.Closure0Closure23
open ProverAsm.Contract.Layout.FillTramp

@[expose] public section

/-- The trampoline's offsets. -/
def O : Offs where
  fsz := 4224
  nCols := 15
  stop := 168
  hp := 160
  pad := 152
  np := 144
  clo := 136
  wo := 128
  s32 := 96
  n32 := 40
  p63 := 104
  n256 := 112
  p256 := 120
  t := 88
  h := 32
  L := 48
  b32 := 200
  src := 24
  buf := 328
  i47 := 47
  i63 := 63
  hd := 67
  tl := 732
  i761 := 763
  i786 := 788
  i802 := 804
  i745 := 747
  i755 := 757
  i814 := 816
  rT := .rsi
  r32 := .rbx
  rWo := .rcx
  rRows := [.rax, .rdx]
  woRbx := false
  extra := []
  entryAl := []

end

set_option Elab.async false

public section

sym_walk wE := run code (jumpTable code) (cuts O) 0 (entry O).S
sym_walk w47 := run code (jumpTable code) (cuts O) O.i47 (c47 O).S
sym_walk w63 := run code (jumpTable code) (cuts O) O.i63 (c63 O).S
sym_walk w730 := run code (jumpTable code) (cuts O) O.tl (c730 O).S
sym_walk w761 := run code (jumpTable code) (cuts O) O.i761 (c761 O).S
sym_walk w786 := run code (jumpTable code) (cuts O) O.i786 (c786 O).S
sym_walk wLoop := run code (jumpTable code) [O.i802, O.i745] O.i802 tLoop.S
sym_walk w745 := run code (jumpTable code) (cuts O) O.i745 (c745 O).S
sym_walk w755 := run code (jumpTable code) (cuts O) O.i755 (c755 O).S
sym_walk w814 := run code (jumpTable code) (cuts O) O.i814 (c814 O).S

/-- **The walks' leaves pass their checks.** -/
theorem walks : WalksOk O code (jumpTable code) where
  wE := ⟨_, _, wE, by decide +kernel⟩
  w47 := ⟨_, w47, by decide +kernel⟩
  w63 := ⟨_, w63, by decide +kernel⟩
  w730 := ⟨_, w730, by decide +kernel⟩
  w761 := ⟨_, _, _, w761, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  w786 := ⟨_, _, w786, by decide +kernel, by decide +kernel⟩
  wLoop := ⟨_, wLoop, by decide +kernel⟩
  w745 := ⟨_, w745, by decide +kernel⟩
  w755 := ⟨_, _, w755, by decide +kernel, by decide +kernel, by decide +kernel⟩
  w814 := ⟨_, w814, by decide +kernel⟩

end

end ProverAsm.Contract.Layout.FillTramp.Deref

