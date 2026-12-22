module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve

/-!
# `cpu::prove`'s cuts

The cuts of `cpu::prove`'s walk (`Shim/CpuProve.lean` describes the proof and runs the walks). Region `0` is the frame
(`1032` bytes from ghost `17`: the callees' return slot, the 968-byte frame, the six pushes and the
return address; the frame's offset `o` is region offset `o + 8`, RSP `8` above the base past the
pushes), `1` the result's 296 bytes (RDI at the entry), `2` and `3` the GOT slots of `memcpy` and
`free`.

The ghosts past the entry's: `20` to `22` the lanes' `Vec` (capacity, buffer, length) at `8(%rsp)`
after `execute_with`, `30` to `66` the 37 words of `memcpy`'s copy of `execute_with`'s result at
`672(%rsp)`.
-/

namespace ProverX64V3Clmul.Shim.CpuProve

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProve (code)

set_option Elab.async false

@[expose] public section

/-- The frame's size: the callees' return slot, the 968-byte frame and the six pushes. -/
abbrev frameSize : Nat := 1024

/-- The pushed callee-saved registers and the return address. -/
def keepWords : List Write :=
  [⟨0, 976, 8, .var Reg64.rbx.idx⟩, ⟨0, 984, 8, .var Reg64.r12.idx⟩,
    ⟨0, 992, 8, .var Reg64.r13.idx⟩, ⟨0, 1000, 8, .var Reg64.r14.idx⟩,
    ⟨0, 1008, 8, .var Reg64.r15.idx⟩, ⟨0, 1016, 8, .var Reg64.rbp.idx⟩, ⟨0, 1024, 8, .var 16⟩]

/-- The GOT slots' words. -/
def gotW : List Write := [⟨2, 0, 8, .label "memcpy"⟩, ⟨3, 0, 8, .label "free"⟩]

/-- The public input's address and the rate at `24(%rsp)` and `32(%rsp)`. -/
def argW : List Write := [⟨0, 32, 8, .var Reg64.r8.idx⟩, ⟨0, 40, 8, .var Reg64.r9.idx⟩]

/-- The lanes' `Vec` at `(%rsp)`: ghosts `20` to `22`. -/
def vecW : List Write := [⟨0, 8, 8, .var 20⟩, ⟨0, 16, 8, .var 21⟩, ⟨0, 24, 8, .var 22⟩]

/-- `n` words of ghosts `g0, g0 + 1, …` from the frame's region offset `off`. -/
def wordsOf (off g0 n : Nat) : List Write :=
  (List.range n).map fun j => ⟨0, off + 8 * j, 8, .var (g0 + j)⟩

/-- `memcpy`'s copy of `execute_with`'s result at `672(%rsp)`: ghosts `30` to `66`. -/
def copyW : List Write := wordsOf 680 30 37

/-- The entry: the frame, the result at RDI, the GOT slots of `memcpy` and `free`; the call of
`execute_with` returns to directive 23. -/
def entry : Cut2 := Cut2.entryGot frameSize [(Reg64.rdi.idx, 296)] ["memcpy", "free"] 23

/-- A cut past the entry: the regions, labels, the pushed registers and the GOT slots' words. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (dirty : List (Nat × Nat × Nat))
    (ret : Nat := 0) : Cut2 where
  i := i
  ret := ret
  rs := [(17, frameSize + 8), (Reg64.rdi.idx, 296), (18, 8), (19, 8)]
  regs := (.rsp, .ptr 0 8) :: regs
  words := keepWords ++ gotW ++ words
  dirty := dirty
  labels := [(gotLabel "memcpy", 2), (gotLabel "free", 3)]
  ro := [2, 3]

/-- The frame below the return address. -/
def dFrame : List (Nat × Nat × Nat) := [(0, 0, frameSize)]

/-- The frame and the result. -/
def dRes : List (Nat × Nat × Nat) := [(0, 0, frameSize), (1, 0, 296)]

/-- After `execute_with`: RBX the result, R12 the program; the lanes' `Vec` at `(%rsp)`; the call
of `memcpy` returns to directive 31. -/
def afterExec : Cut2 :=
  mk 23 [(.rbx, .ptr 1 0), (.r12, .var Reg64.rsi.idx)] (argW ++ vecW) dFrame (ret := 31)

/-- The registers past `memcpy`: RBX the result, R12 the program, RBP, R13 and R15 the lanes'
`Vec`, R14 `680(%rsp)`. -/
def regs31 : List (Reg64 × Sym) :=
  [(.rbx, .ptr 1 0), (.r12, .var Reg64.rsi.idx), (.rbp, .var 20), (.r13, .var 21),
    (.r15, .var 22), (.r14, .ptr 0 688)]

/-- After `memcpy`: its copy of `execute_with`'s result at `672(%rsp)`. -/
def afterCopy : Cut2 := mk 31 regs31 (argW ++ copyW) dFrame

/-- An `Execution`, RAX its first word: the call of `prove_execution` returns to directive 67. -/
def okRun : Cut2 := mk 34 (regs31 ++ [(.rax, .var 30)]) (argW ++ copyW) dFrame (ret := 67)

/-- An error (`.LCpuProve_9`): the call of `free` returns to directive 96. -/
def errRun : Cut2 := mk 82 regs31 (argW ++ copyW) dFrame (ret := 96)

/-- After `prove_execution` or `free`: the result written. -/
def tail (i : Nat) : Cut2 := mk i [] [] dRes

/-- The cuts of the walks. -/
def cuts : List Nat := [23, 31, 34, 82, 67, 96]

end

end ProverX64V3Clmul.Shim.CpuProve
