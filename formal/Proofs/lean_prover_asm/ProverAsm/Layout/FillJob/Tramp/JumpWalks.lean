module

public import ProverAsm.Layout.FillJob.Tramp.Cuts
public meta import ProverAsm.Layout.FillJob.Tramp.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure2Closure2
public meta import Bridge.ProverX64V3Clmul.Code.Witness.Closure2Closure2

/-!
# `JUMP`'s fill trampoline's walks

The offsets of `ProverX64V3Clmul.Witness.Closure2Closure2.code` (`jumpO`) and the walks between its cuts
(`ProverAsm.Contract.Layout.FillTramp.Cuts`), each leaf checked by the kernel here, where the walks' states are
definitions (`walks`).
-/

namespace ProverAsm.Contract.Layout.FillTramp.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Witness.Closure2Closure2
open ProverAsm.Contract.Layout.FillTramp

@[expose] public section

/-- The trampoline's offsets. -/
def O : Offs where
  fsz := 3984
  nCols := 14
  stop := 192
  hp := 184
  pad := 176
  np := 168
  clo := 152
  wo := 136
  s32 := 104
  n32 := 24
  p63 := 112
  n256 := 120
  p256 := 128
  t := 80
  h := 16
  L := 32
  b32 := 208
  src := 0
  buf := 344
  i47 := 49
  i63 := 65
  hd := 69
  tl := 804
  i761 := 834
  i786 := 859
  i802 := 875
  i745 := 818
  i755 := 828
  i814 := 887
  rT := .rax
  r32 := .r14
  rWo := .rbx
  rRows := [.rcx, .rdx]
  woRbx := true
  extra := [(240, 27), (248, 0)]
  entryAl := [248]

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

end ProverAsm.Contract.Layout.FillTramp.Jump

