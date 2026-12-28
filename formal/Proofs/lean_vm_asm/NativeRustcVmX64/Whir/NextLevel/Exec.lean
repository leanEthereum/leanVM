module

public import NativeRustcVmX64.Whir.WhirLevels.ArgFrame
public meta import NativeRustcVmX64.Whir.WhirLevels.ArgFrame
public import Bridge.NativeRustcVmX64.Code.Vm.NextLevel
public meta import Bridge.NativeRustcVmX64.Code.Vm.NextLevel

/-!
# `next_level` block certificates

Region zero is the frame (including an outgoing return word), its
return address, and the three stack arguments. The other regions are
the state prefix when loading a count, the pending record when
writing its point length, and its query buffer when opening rows.
-/

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.NextLevel

@[expose] public section

abbrev slots : Slots := [(248, .rbp), (240, .r15), (232, .r14), (224, .r13), (216, .r12), (208, .rbx)]

abbrev pending : Sym := .bin .add .W64 (.lit 760)
  (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rax) (.lit 2576)))

def t0 : SState := init [288] [(.rsp, .ptr 0 256)]
def body : SState := init [288] [(.rsp, .ptr 0 8)]
def t2 : SState := init [288, 760] [(.rsp, .ptr 0 8)] [] [] [(.load 0 280 8, 1, 0)]
def t4 : SState := init [288, 2576] [(.rsp, .ptr 0 8)] [] [] [(pending, 1, 0)]
def t12 : SState := init [288, 1816] [(.rsp, .ptr 0 8), (.r14, .ptr 1 (-760))]
def t14 : SState := init [288, 32] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

end

sym_block run_b0 := exec b0 t0
sym_block run_b1 := exec b1 body
sym_block run_b2 := exec b2 t2
sym_block run_b3 := exec b3 body
sym_block run_b4 := exec b4 t4
sym_block run_b5 := exec b5 body
sym_block run_b6 := exec b6 body
sym_block run_b7 := exec b7 body
sym_block run_b8 := exec b8 body
sym_block run_b9 := exec b9 body
sym_block run_b10 := exec b10 body
sym_block run_b11 := exec b11 body
sym_block run_b12 := exec b12 t12
sym_block run_b13 := exec b13 body
sym_block run_b14 := exec b14 t14
sym_block run_b15 := exec b15 body
sym_block run_b16 := exec b16 body
sym_block run_b17 := exec b17 body
sym_block run_b18 := exec b18 body
sym_block run_b19 := exec b19 body
sym_block run_b20 := exec b20 body

end NativeRustcVmX64.Whir.Levels.NL
