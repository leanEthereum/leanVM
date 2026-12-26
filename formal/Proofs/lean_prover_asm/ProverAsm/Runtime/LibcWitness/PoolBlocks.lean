module

public import ProverAsm.Runtime.LibcWitness.Common
meta import ProverAsm.Runtime.LibcWitness.Common

/-!
# The thread pool's blocks, run by the symbolic executor

`POOL`'s setup's loads from `sPl` (`TOPOLOGY`'s words and the bump word) and its stores from
`sPool` (`POOL`'s 16 bytes, the heap from the bump value and the bump word); `drain`'s loads from `sDr0` (the counter and the job's task count), `sDr1` (the job's
environment and vtable) and `sDr2` (the vtable's `call` slot); a `retq` from `sRet`. `drain`'s
indirect jump is not the executor's: `Pool.lean` steps it by Kraken's semantics.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem

@[expose] public section

set_option Elab.async false

/-- `TOPOLOGY`'s two words (region 0) and the bump word (region 1, at `bumpAddr`). -/
def sPl : SState :=
  init [16, 8] [] [("_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY", 0)] [] [(.lit bumpAddr, (1, 0))]

/-- With two threads: `POOL`'s 16 bytes (region 0, at RCX), the heap's 1104 bytes from the bump value (region 1, at RAX), the
runtime's 16 bytes at the bump word (region 2, at RDX) and `ThreadId`'s `COUNTER` (region 3, at R8). -/
def sPool2 : SState := init [16, 1104, 16, 8] [(.rcx, .ptr 0 0), (.rax, .ptr 1 0), (.rdx, .ptr 2 0), (.r8, .ptr 3 0)]

/-- `POOL`'s 16 bytes (region 0, at RCX), the heap's 688 bytes from the bump value (region 1, at RAX)
and the bump word (region 2, at RDX). -/
def sPool : SState := init [16, 688, 8] [(.rcx, .ptr 0 0), (.rax, .ptr 1 0), (.rdx, .ptr 2 0)]

/-- The pool's counter (region 0) and its job's 24 bytes (region 1), from RDI. -/
def sDr0 : SState := init [8, 24] [] [] []
  [(.bin .add .W64 (.reg .rdi) (.lit 128), (0, 0)), (.bin .add .W64 (.reg .rdi) (.lit 528), (1, 16))]

/-- The pool's job's 24 bytes (region 0), from RDI. -/
def sDr1 : SState := init [24] [] [] []
  [(.bin .add .W64 (.reg .rdi) (.lit 520), (0, 8)), (.bin .add .W64 (.reg .rdi) (.lit 512), (0, 0))]

/-- The vtable's `call` slot (region 0), 40 bytes above RAX. -/
def sDr2 : SState := init [8] [(.rax, .ptr 0 (-40))]

sym_block e_pl := exec pl sPl
sym_block e_pl1 := exec pl1 sPool
/-- The bump word alone (region 0, at `bumpAddr`). -/
def sPa : SState := init [8] [] [] [] [(.lit bumpAddr, (0, 0))]

/-- The bump word (region 0, at RDX) and the filler's header (region 1, at RAX). -/
def sPb : SState := init [8, 16] [(.rdx, .ptr 0 0), (.rax, .ptr 1 0)]

sym_block e_pa := exec pa sPa
sym_block e_pb := exec pb sPb
sym_block e_pt2 := exec pt2 sPl
sym_block e_pl2 := exec pl2 sPool2
sym_block e_plr := exec plr sRet
sym_block e_dr0 := exec dr0 sDr0
sym_block e_dr1 := exec dr1 sDr1
sym_block e_dr2 := exec dr2 sDr2
sym_block e_dr4 := exec dr4 sRet
sym_block e_drj := exec drj (init [])
sym_block e_drc := exec drc (init [])
sym_block e_dra := exec dra (init [])
sym_block e_drr := exec drr sRet

end

end ProverAsm.Runtime.LibcWitness
