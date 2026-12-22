module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0

namespace ProverAsm.Witness.X64.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

def padGot : Label := "memcpy@GOTPCREL"

def p0T : Tpl where
  sizes := [1320, 16, 16, 24]
  ro := [1, 2, 3]
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 (-40))]
  aliases := [(.load 1 8 8, 2, 0), (.load 1 0 8, 3, 0)]

def hT : Tpl where
  sizes := [1320, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 30), (.r14, .var 31), (.rcx, .var 32)]
  aliases := [(.label padGot, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

def h2T : Tpl where
  sizes := [1320, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 30), (.r14, .var 31), (.rcx, .var 32), (.rdi, .var 33)]
  aliases := [(.label padGot, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

def m1T : Tpl where
  sizes := [1320]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 70), (.r15, .var 72), (.r13, .var 42), (.r12, .var 43),
    (.rbx, .var 61)]

def lT : Tpl where
  sizes := [64, 64]
  ro := [1]
  regs := [(.r14, .var 70), (.rax, .var 71), (.r15, .var 72), (.rbx, .var 61)]
  bounds := [alignFact 0 32]
  aliases := [(.bin .add .W64 (.var 70) (.var 71), 0, 0),
    (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 70) (.var 71)), 0, 32),
    (.bin .add .W64 (.var 72) (.var 71), 1, 0)]

def xT : Tpl where
  sizes := [1320, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 42), (.r12, .var 43), (.rbx, .var 61)]
  aliases := [(.label padGot, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

def m2T : Tpl where
  sizes := [1320]
  regs := [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

public section

sym_walk wP0 := run code (jumpTable code) [785, 34] 749 p0T.S

sym_walk wH := run code (jumpTable code) [792] 785 hT.S

sym_walk wH2 := run code (jumpTable code) [] 792 h2T.S

sym_walk wM1 := run code (jumpTable code) [817] 815 m1T.S

sym_walk wL := run code (jumpTable code) [817, 828] 817 lT.S

sym_walk wX := run code (jumpTable code) [] 828 xT.S

sym_walk wM2 := run code (jumpTable code) [785, 34] 837 m2T.S

end

end ProverAsm.Witness.X64.Tramp
