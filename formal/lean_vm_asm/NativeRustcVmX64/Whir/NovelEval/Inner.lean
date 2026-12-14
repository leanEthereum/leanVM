module

public import NativeRustcVmX64.Whir.NovelEval.Dbl

namespace NativeRustcVmX64.Whir.NovelEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.NovelEval
open NativeRustcVmX64.Ring NativeRustcVmX64.Program
open NativeRustcVmX64.Transcript (after)

@[expose] public section

abbrev t1 := tInit

def basisW (n : Nat) : List Write := outW :: savedW ++ (List.range n).map baseW

def tNext (T : SState) (ds : List Directive) : SState := noWindow (nextTpl 0 T (after ds T) none)

def t3 := tNext t1 b2

def t4 := useWhat 0 t3

def tMin (n : Nat) := tpl [F + 8]
  [(.rsp, .ptr 0 8), (.rbp, .var 6), (.rdx, .lit n), (.r14, .var 8)] (basisW n)

def tAfter (j : Nat) (T : SState) (ss : List Site) := noWindow (chainTpl j 0 T ss)

def group0 : List Site :=
  [⟨b4, b4Offset⟩]

def t5 := tAfter 0 t4 group0
def t6 := tNext t5 b5
def t7 := useWhat 1 (tNext t6 b6)

def group1 : List Site :=
  [⟨b7, b7Offset⟩, ⟨b8, b8Offset⟩]

def t9 := tAfter 1 t7 group1
def t10a := tNext t9 b9
def t14 := useWhat 2 (tNext t10a b13)

def group2 : List Site :=
  [⟨b14, b14Offset⟩, ⟨b15, b15Offset⟩, ⟨b16, b16Offset⟩, ⟨b17, b17Offset⟩]

def t18 := tAfter 2 t14 group2
def t10b := tNext t18 b18
def t20 := useWhat 3 (tNext t10b b19)

def group3 : List Site :=
  [⟨b20, b20Offset⟩, ⟨b21, b21Offset⟩, ⟨b22, b22Offset⟩, ⟨b23, b23Offset⟩, ⟨b24, b24Offset⟩, ⟨b25, b25Offset⟩, ⟨b26, b26Offset⟩, ⟨b27, b27Offset⟩]

def t28 := tAfter 3 t20 group3
-- RCX and RDX are volatile scratch in the combined final doubling guard.
def t29 := useWhat 4 (tpl [F + 8]
  [(.rsp, .ptr 0 8), (.rbp, .var 6), (.rax, .var 47), (.r12, .var 9), (.r14, .var 8)]
  ((baseW 15) :: t28.mem))

def group4 : List Site :=
  [⟨b29, b29Offset⟩, ⟨b30, b30Offset⟩, ⟨b31, b31Offset⟩, ⟨b32, b32Offset⟩, ⟨b33, b33Offset⟩, ⟨b34, b34Offset⟩, ⟨b35, b35Offset⟩, ⟨b36, b36Offset⟩, ⟨b37, b37Offset⟩, ⟨b38, b38Offset⟩, ⟨b39, b39Offset⟩, ⟨b40, b40Offset⟩, ⟨b41, b41Offset⟩, ⟨b42, b42Offset⟩, ⟨b43, b43Offset⟩, ⟨b44, b44Offset⟩]

def t45 := tAfter 4 t29 group4

def t11 := tpl [F + 8] argsR (basisW 1)

def tSmall (c : Sym) := tpl [F + 8]
  [(.rsp, .ptr 0 8), (.rbp, c), (.r14, .var 8), (.r15, .var 10), (.rbx, .lit 0)] (basisW 1)

-- The flags from CMP/TEST and the SETcc guard remain those of the pinned instructions.
def condOf (ds : List Directive) (T : SState) : SBool :=
  match exec ds T with
  | some (_, .cond c _) => c
  | _ => .flagZF

def litOne (v : Sym) : Sym := if v == .lit 1 then .var 32 else v

def plainOk (ds : List Directive) (T U : SState) (x : Exit) : Bool :=
  let S := after ds T
  JOk F ds T U x [F + 8] ro (rL false S U) (wL S U) &&
    (rL false S U ++ wL S U).all fun p ↦ litOne p.2 == .var p.1

end

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

public theorem group0_ok : chainOk 0 0 b4Offset t4 group0 = true := by decide +kernel
public theorem group1_ok : chainOk 1 0 b7Offset t7 group1 = true := by decide +kernel
public theorem group2_ok : chainOk 2 0 b14Offset t14 group2 = true := by decide +kernel
public theorem group3_ok : chainOk 3 0 b20Offset t20 group3 = true := by decide +kernel
public theorem group4_ok : chainOk 4 0 b29Offset t29 group4 = true := by decide +kernel

end NativeRustcVmX64.Whir.NovelEval
