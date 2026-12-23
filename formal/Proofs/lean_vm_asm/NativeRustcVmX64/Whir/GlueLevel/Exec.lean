module

public import NativeRustcVmX64.Transcript.Frame
public meta import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.GlueLevel
public meta import Bridge.NativeRustcVmX64.Code.Vm.GlueLevel

/-!
# `glue_level` block certificates

The 112-byte frame includes the outgoing return word. The first call
reads the state prefix and λ and writes the pending record's 32-byte
header. The point and queries lie beyond that header. The last body
block writes only the 24-byte claim.
-/

namespace NativeRustcVmX64.Whir.GlueLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.GlueLevel

@[expose] public section

abbrev slots : Slots := [(104, .rbp), (96, .r15), (88, .r14), (80, .r13), (72, .r12), (64, .rbx)]

abbrev count : Sym := .bin .mul .W64 (.reg .r12) (.lit 2576)

def t0 : SState := init [120, 760] [(.rsp, .ptr 0 112), (.rdi, .ptr 1 0)]

def t1 : SState := init [120, 760, 24, 32]
  [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)] [] []
  [(.bin .add .W64 (.ptr 1 0) count, 3, -760)]

def t2 : SState := init [120] [(.rsp, .ptr 0 8)]
def t3 : SState := init [120] [(.rsp, .ptr 0 8)]
def t4 : SState := init [120, 24] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]
def t5 : SState := init [120] [(.rsp, .ptr 0 8)]

end

sym_block run_b0 := exec b0 t0
sym_block run_b1 := exec b1 t1
sym_block run_b2 := exec b2 t2
sym_block run_b3 := exec b3 t3
sym_block run_b4 := exec b4 t4
sym_block run_b5 := exec b5 t5

end NativeRustcVmX64.Whir.GlueLevel
