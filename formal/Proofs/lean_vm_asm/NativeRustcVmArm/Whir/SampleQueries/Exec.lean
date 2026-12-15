module

public import NativeRustcVmArm.Whir.Common
public import Bridge.NativeRustcVmArm.Code.Vm.SampleQueries
public import NativeRustcVmArm.Rodata
public meta import NativeRustcVmArm.Rodata
public meta import Bridge.NativeRustcVmArm.Code.Vm.SampleQueries
public meta import NativeRustcVmArm.Whir.Common

/-!
# Plain query sampling's machine blocks

The 128-byte frame keeps the transcript pointer and all three challenge words. The depth test
bounds the byte-table load. The inner loop's two stores update the next query and its count.
-/

namespace NativeRustcVmArm.Whir.SampleQueries

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SampleQueries

@[expose] public section

/-- Frame below SP and the output length at X3. -/
def entryS : SState := init [(128, true), (8, false)] (.ptr 0 128) [(.X3, .ptr 1 0)]

/-- The prologue's saved registers. -/
def slots : List (Nat × XReg) :=
  [(32, .X29), (40, .X30), (48, .X28), (56, .X27), (64, .X26), (72, .X25),
    (80, .X24), (88, .X23), (96, .X22), (104, .X21), (112, .X20), (120, .X19)]

def regsS : SState := init [] .sp
def frameS : SState := init [(128, true)] (.ptr 0 0)

/-- Region zero is `PER_CHALLENGE`, indexed by the bounded depth X21. -/
def perS : SState :=
  init [(193, false)] .sp [] [(itemLabel .perChallenge, 0)] [(.reg .X21, 193)]

/-- Address of the next word. X29 counts from one, because word zero is the length. -/
def slotAddr : Sym := .bin .add .W64 (.ptr 0 0) (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X29))

def pushS : SState := init [(8, false), (8, false)] .sp [(.X19, .ptr 0 0)] [] [] [(slotAddr, 1, 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 perS
sym_block run_b2 := exec b2 regsS
sym_block run_b3 := exec b3 frameS
sym_block run_b4 := exec b4 frameS
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 regsS
sym_block run_b7 := exec b7 frameS
sym_block run_b8 := exec b8 regsS
sym_block run_b9 := exec b9 regsS
sym_block run_b10 := exec b10 regsS
sym_block run_b11 := exec b11 frameS
sym_block run_b12 := exec b12 pushS
sym_block run_b13 := exec b13 regsS
sym_block run_b14 := exec b14 regsS
sym_block run_b15 := exec b15 regsS
sym_block run_b16 := exec b16 frameS

end NativeRustcVmArm.Whir.SampleQueries
