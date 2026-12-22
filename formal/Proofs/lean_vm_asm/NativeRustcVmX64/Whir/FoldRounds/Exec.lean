module

public import NativeRustcVmX64.Whir.Common
public import Bridge.NativeRustcVmX64.Code.Vm.FoldRounds
public import NativeRustcVmX64.Transcript.Frame
public meta import NativeRustcVmX64.Whir.Common
public meta import Bridge.NativeRustcVmX64.Code.Vm.FoldRounds
public meta import NativeRustcVmX64.Transcript.Frame

namespace NativeRustcVmX64.Whir.FoldRounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.FoldRounds

@[expose] public section

/-- The frame includes the return slot of the plain sumcheck. Region 1 starts
at the WHIR state; only the claim and the alpha count are accessed directly. -/
def entryS : SState := init [104, 32] [(.rsp, .ptr 0 96), (.rdx, .ptr 1 0)]

def s0 : SState := after b0 entryS
def s1 : SState := after b1 s0

def slots : NativeRustcVmX64.Transcript.Slots := [(88, .rbx)]

def alphaSlots : Sym :=
  .bin .add .W64 (.ptr 1 32) (.bin .mul .W64
    (.bin .add .W64 (.load 1 24 8) (.bin .mul .W64 (.load 1 24 8) (.lit 2))) (.lit 8))

def successRax : Sym := .bin .merge .W8 (.load 0 56 8) (.lit 1)

def stores (s : SState) (pEnd : Nat) : Bool :=
  s.mem.all (fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 96)) ||
    (w.r == 1 && decide (w.off + w.n ≤ pEnd)))

/-- The plain sumcheck returns into the 32-byte slot at frame offset 32. -/
def resultS : SState := init [104, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

def wroteWord (s : SState) (r o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun i ↦ findWrite r (o + i) s.mem == some (v, i)

def newLength : Sym := .bin .add .W64 (.load 1 24 8) (.reg .rsi)

def headOk (s : SState) : Bool :=
  s.reg .rdi == some (.ptr 0 32) && s.reg .rsi == some (.reg .rdi) &&
  s.reg .rdx == some (.ptr 0 8) && s.reg .rcx == some (.lit 3) &&
  s.reg .r9 == some (.reg .rsi) && s.reg .rsp == some (.ptr 0 0) &&
  s.reg .rbx == some (.ptr 1 0) && wroteWord s 0 88 (.reg .rbx) &&
  (List.range 3).all (fun i ↦ wroteWord s 0 (8 + 8 * i) (.load 1 (8 * i) 8)) &&
  wroteWord s 1 24 newLength &&
  s.mem.all (fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 96)) ||
    (w.r == 1 && decide (24 ≤ w.off ∧ w.off + w.n ≤ 32)))

def returnOk (s : SState) (rax : Sym) : Bool :=
  s.reg .rax == some rax && s.reg .rsp == some (.ptr 0 104) &&
  s.reg .rbx == some (.load 0 88 8) &&
  [.rbp, .r12, .r13, .r14, .r15].all (fun r ↦ s.reg r == some (.reg r))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 s0
sym_block run_b3 := exec b3 s1
sym_block run_b4 := exec b4 resultS
sym_block run_b5 := exec b5 (after b4 resultS)
sym_block run_b6 := exec b6 (after b4 resultS)

public theorem head_ok : headOk (after b3 s1) = true := by decide +kernel

public theorem head_prologue : NativeRustcVmX64.Transcript.ProOk 96 0 slots (after b3 s1) = true :=
  by decide +kernel

public theorem head_alpha_slots : (after b3 s1).reg .r8 = some alphaSlots := by decide +kernel

public theorem head_stores : stores (after b3 s1) 32 = true := by decide +kernel

public theorem success_ok : returnOk (after b5 (after b4 resultS)) successRax = true ∧
    stores (after b5 (after b4 resultS)) 24 = true := by decide +kernel

public theorem success_epi : NativeRustcVmX64.Transcript.EpiOk 96 slots (after b5 (after b4 resultS)) = true :=
  by decide +kernel

public theorem failure_epi : NativeRustcVmX64.Transcript.EpiOk 96 slots (after b6 (after b4 resultS)) = true :=
  by decide +kernel

public theorem success_words :
    (List.range 3).all (fun i ↦ wroteWord (after b5 (after b4 resultS)) 1 (8 * i)
      (.load 0 (40 + 8 * i) 8)) = true := by decide +kernel

public theorem failure_ok : returnOk (after b6 (after b4 resultS)) (.lit 0) = true ∧
    (after b6 (after b4 resultS)).mem = [] := by decide +kernel

end NativeRustcVmX64.Whir.FoldRounds
