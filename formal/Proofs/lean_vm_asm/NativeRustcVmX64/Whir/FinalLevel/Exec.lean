module

public import NativeRustcVmX64.Whir.WhirLevels.ArgFrame
public meta import NativeRustcVmX64.Whir.WhirLevels.ArgFrame
public import Bridge.NativeRustcVmX64.Code.Vm.FinalLevel
public meta import Bridge.NativeRustcVmX64.Code.Vm.FinalLevel

/-!
# The pinned x86-64 final level's symbolic blocks

Region 0 starts 2256 bytes below the incoming stack pointer. It includes the saved registers,
return address, and outgoing caller's three stack arguments. The body uses offset 8 as RSP;
ordinary calls push the return address at offset 0. The row worker's sole stack argument uses the
body's word at offset 8. `work` gives region 1 to the WHIR work area loaded from the last stack
argument; `workSi` and `workDx` cover the blocks where that pointer is already in a register.
-/

namespace NativeRustcVmX64.Whir.Levels.FL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.FinalLevel

@[expose] public section

abbrev slots : Slots :=
  [(2248, .rbp), (2240, .r15), (2232, .r14), (2224, .r13), (2216, .r12), (2208, .rbx)]

/-- The prologue's `memset`, including the loader slot that resolves its target. -/
def entryS : SState :=
  (init [2288, 8] [(.rsp, .ptr 0 2256)] [] []
    [(.label "memset@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8 (.label "memset")

def body : SState := init [2288] [(.rsp, .ptr 0 8)]

def work : SState := init [2288, 35344] [(.rsp, .ptr 0 8)] [] [] [(.load 0 2280 8, 1, 0)]

def workDx : SState := init [2288, 35344] [(.rsp, .ptr 0 8), (.rdx, .ptr 1 0)]

def workSi : SState := init [2288, 35344] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0)]

def copyS : SState :=
  (init [2288, 8] [(.rsp, .ptr 0 8)] [] []
    [(.label "memcpy@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8 (.label "memcpy")

def zeroS : SState :=
  (init [2288, 8] [(.rsp, .ptr 0 8)] [] []
    [(.label "memset@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8 (.label "memset")

/-- The symbolic writes are all in region 0, within the given half-open frame ranges. -/
def Wr (rs : List (Nat × Nat)) (S : SState) : Prop :=
  ∀ w ∈ S.mem, w.r = 0 ∧ ∃ p ∈ rs, p.1 ≤ w.off ∧ w.off + w.n ≤ p.2

instance (rs : List (Nat × Nat)) (S : SState) : Decidable (Wr rs S) := by
  unfold Wr
  infer_instance

def glueS : SState := init [2288, 2576] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 body
sym_block run_b2 := exec b2 body
sym_block run_b3 := exec b3 body
sym_block run_b4 := exec b4 body
sym_block run_b5 := exec b5 body
sym_block run_b6 := exec b6 body
sym_block run_b7 := exec b7 body
sym_block run_b8 := exec b8 body
sym_block run_b9 := exec b9 work
sym_block run_b10 := exec b10 body
sym_block run_b11 := exec b11 workDx
sym_block run_b12 := exec b12 body
sym_block run_b13 := exec b13 body
sym_block run_b14 := exec b14 copyS
sym_block run_b15 := exec b15 body
sym_block run_b16 := exec b16 body
sym_block run_b17 := exec b17 workSi
sym_block run_b18 := exec b18 workSi
sym_block run_b19 := exec b19 body
sym_block run_b20 := exec b20 body
sym_block run_b21 := exec b21 zeroS
sym_block run_b22 := exec b22 body
sym_block run_b23 := exec b23 body
sym_block run_b24 := exec b24 body
sym_block run_b25 := exec b25 body
sym_block run_b26 := exec b26 body
sym_block run_b27 := exec b27 body
sym_block run_b28 := exec b28 body
sym_block run_b29 := exec b29 work
sym_block run_b30 := exec b30 body
sym_block run_b31 := exec b31 glueS
sym_block run_b32 := exec b32 body
sym_block run_b33 := exec b33 body
sym_block run_b34 := exec b34 body
sym_block run_b35 := exec b35 body
sym_block run_b36 := exec b36 body
sym_block run_b37 := exec b37 body
sym_block run_b38 := exec b38 body
sym_block run_b39 := exec b39 body
sym_block run_b40 := exec b40 body
sym_block run_b41 := exec b41 body
sym_block run_b42 := exec b42 body

end NativeRustcVmX64.Whir.Levels.FL
