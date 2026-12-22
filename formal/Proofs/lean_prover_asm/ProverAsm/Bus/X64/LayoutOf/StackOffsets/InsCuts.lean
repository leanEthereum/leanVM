module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure04

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

def entry : Cut2 := Cut2.entry 48 [(3, 16)] [] [] 0 [1]

def pushW : List Write :=
  [⟨0, 8, 8, .var 0⟩, ⟨0, 16, 8, .var 1⟩, ⟨0, 24, 8, .var 14⟩, ⟨0, 32, 8, .var 15⟩,
    ⟨0, 40, 8, .var 7⟩, ⟨0, 48, 8, .var 16⟩]

def rs0 : List (Nat × Nat) := [(17, 56), (3, 16)]

def keep : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rdi, .var 5), (.rdx, .ptr 1 0), (.rcx, .var 18), (.r8, .var 19),
    (.r14, .var 20), (.r9, .var 21)]

def h : Cut2 where
  i := 22
  rs := rs0 ++ [(20, 16)]
  regs := keep
  words := pushW
  dirty := [(0, 0, 48)]
  ro := [1]
  aliases := [(.var 20, 2, 0), (.var 19, 2, 8)]
  ret := 89

def h2 : Cut2 where
  i := 27
  rs := rs0 ++ [(20, 16)]
  regs := keep ++ [(.rbx, .var 22), (.rsi, .var 33)]
  words := pushW
  dirty := [(0, 0, 48)]
  ro := [1]
  aliases := [(.var 20, 2, 0), (.var 19, 2, 8)]
  ret := 85

def c : Cut2 where
  i := 31
  rs := rs0 ++ [(28, 8), (29, 8)]
  regs := keep ++ [(.rbx, .var 22), (.rax, .var 23), (.rsi, .var 24)]
  words := pushW
  dirty := [(0, 0, 48)]
  ro := [1, 2, 3]
  aliases := [(.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 22) (.lit 8)), 2, 0),
    (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 23) (.lit 8)), 3, 0)]

def i : Cut2 where
  i := 43
  rs := rs0 ++ [(27, 8)]
  regs := keep ++ [(.rbx, .var 22), (.rax, .var 25), (.r15, .var 26)]
  words := pushW
  dirty := [(0, 0, 48)]
  ro := [1]
  aliases := [(.bin .add .W64 (.var 19) (.var 26), 2, 0)]

def k : Cut2 where
  i := 47
  rs := rs0 ++ [(31, 24)]
  regs := keep ++ [(.rbx, .var 22), (.r15, .var 26)]
  words := pushW
  dirty := [(0, 0, 48)]
  ro := [1]
  aliases := [(.bin .add .W64 (.var 19) (.var 26), 2, 16)]
  ret := 80

def j : Cut2 where
  i := 54
  rs := rs0 ++ [(28, 8), (29, 8)]
  regs := keep ++ [(.rbx, .var 22), (.rax, .var 25), (.rsi, .var 24), (.r15, .var 26)]
  words := pushW
  dirty := [(0, 0, 48)]
  ro := [1, 2, 3]
  aliases := [(.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 22) (.lit 8)), 2, 0),
    (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 25) (.lit 8)), 3, 0)]

def t : Cut2 where
  i := 14
  rs := rs0 ++ [(32, 8)]
  regs := keep ++ [(.rbx, .var 22), (.r15, .var 32)]
  words := pushW
  dirty := [(0, 0, 48)]
  ro := [1]
  aliases := [(.var 32, 2, 0)]

def cuts : List Nat := [22, 27, 31, 43, 47, 54, 14]

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins
