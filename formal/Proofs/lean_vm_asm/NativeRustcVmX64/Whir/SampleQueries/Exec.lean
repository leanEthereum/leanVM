module

public import NativeRustcVmX64.Whir.Common
public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.SampleQueries
public import Bridge.NativeRustcVmX64.Code.Vm.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.SampleQueries
public meta import NativeRustcVmX64.Whir.Common
public meta import NativeRustcVmX64.Transcript.Frame

/-! The sampler has a 144-byte local frame, including a 24-byte challenge slot
at offset 72. Its inner loop passes that slot by reference to `query_bits`. -/

namespace NativeRustcVmX64.Whir.SampleQueries

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SampleQueries
open NativeRustcVmX64.Transcript (Slots ProOk MidOk EpiOk)

@[expose] public section

def slots : Slots := [(136, .rbp), (128, .r15), (120, .r14), (112, .r13), (104, .r12), (96, .rbx)]

def perL : Label := NativeRustcVmX64.Vm.Symbols.rodata15Label

def entryS : SState := init [152, 8] [(.rsp, .ptr 0 144), (.rcx, .ptr 1 0)]
def midS : SState := init [152] [(.rsp, .ptr 0 8)]
def perS : SState := init [152, 193] [(.rsp, .ptr 0 8)] [(perL, 1)] [(.reg .r15, 193)]

def pushAddr : Sym := .bin .add .W64 (.ptr 1 0) (.bin .mul .W64 (.reg .r14) (.lit 8))
def pushS : SState := init [152, 8, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
  (aliases := [(pushAddr, 2, 0)])

def wr0 (S : SState) (L : Nat) : Bool := S.mem.all fun w ↦ w.r == 0 && decide (w.off + w.n ≤ L)
def wrote (S : SState) (r o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun i ↦ findWrite r (o + i) S.mem == some (v, i)
def kept (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

def entryEnd : SState := after b0 entryS
def headEnd : SState := after b4 midS
def squeezeEnd : SState := after b6 midS
def pushEnd : SState := after b11 pushS

def perByte : Sym := .un (.zext .W8) .W32 (.loadx 1 0 (.reg .r15) 1)
def chunkLen : Sym :=
  .ite (.cmp .ult .W64 (.load 0 24 8) (.reg .rbp)) (.load 0 24 8) (.reg .rbp)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 perS
sym_block run_b2 := exec b2 midS
sym_block run_b3 := exec b3 midS
sym_block run_b4 := exec b4 midS
sym_block run_b5 := exec b5 midS
sym_block run_b6 := exec b6 midS
sym_block run_b7 := exec b7 midS
sym_block run_b8 := exec b8 (after b7 midS)
sym_block run_b9 := exec b9 midS
sym_block run_b10 := exec b10 midS
sym_block run_b11 := exec b11 pushS
sym_block run_b12 := exec b12 midS
sym_block run_b13 := exec b13 midS
sym_block run_b15 := exec b15 midS
sym_block run_b16 := exec b16 midS
sym_block run_b17 := exec b17 midS
sym_block run_b18 := exec b18 midS

public theorem wr0_spec {S : SState} {L : Nat} (h : wr0 S L = true) :
    ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ L := by
  simpa only [wr0, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using h

public theorem wrote_spec {S : SState} {r o : Nat} {v : Sym} (hw : wrote S r o v = true) :
    ∀ i < 8, findWrite r (o + i) S.mem = some (v, i) := by
  simpa only [wrote, List.all_eq_true, List.mem_range, beq_iff_eq] using hw

public theorem kept_spec {S : SState} {rs : List Reg64} (h : kept S rs = true) {r : Reg64} (hr : r ∈ rs) :
    S.reg r = some (.reg r) := by
  simp only [kept, List.all_eq_true, beq_iff_eq] at h
  exact h r hr

public theorem entry_ok : ProOk 144 8 slots entryEnd = true ∧ wrote entryEnd 1 0 (.lit 0) = true ∧
    entryEnd.reg .rbx = some (.ptr 1 0) ∧ entryEnd.reg .r12 = some (.reg .rdx) ∧
    entryEnd.reg .r13 = some (.reg .rdi) ∧ entryEnd.reg .r15 = some (.reg .rsi) ∧
    entryEnd.mem.all (fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 144)) ||
      (w.r == 1 && decide (w.off + w.n ≤ 8))) = true := by decide +kernel

public theorem per_ok : (after b1 perS).reg .rbp = some perByte ∧ (after b1 perS).mem = [] := by
  decide +kernel

public theorem head_ok : MidOk 144 8 slots headEnd = true ∧ wr0 headEnd 56 = true ∧
    wrote headEnd 0 48 (.reg .r12) = true ∧ wrote headEnd 0 40 (.reg .r13) = true ∧
    wrote headEnd 0 32 (.reg .rbp) = true ∧
    headEnd.reg .rax = some (.lit 0) ∧ headEnd.reg .rcx = some (.reg .r12) ∧
    headEnd.reg .r14 = some (.lit 0) ∧ kept headEnd [.rbx, .r12, .r13, .r15, .rbp] = true := by
  decide +kernel

public theorem squeeze_ok : MidOk 144 0 slots squeezeEnd = true ∧ wr0 squeezeEnd 32 = true ∧
    wrote squeezeEnd 0 16 (.reg .rax) = true ∧ wrote squeezeEnd 0 24 (.reg .rcx) = true ∧
    squeezeEnd.reg .rdi = some (.ptr 0 72) ∧ squeezeEnd.reg .rsi = some (.reg .r13) := by
  decide +kernel

public theorem min_ok : (after b7 midS).reg .rax = some chunkLen ∧
    wrote (after b7 midS) 0 56 chunkLen = true := by decide +kernel

public theorem query_ok : MidOk 144 0 slots (after b10 midS) = true ∧ wr0 (after b10 midS) 8 = true ∧
    (after b10 midS).reg .rdi = some (.ptr 0 72) ∧
    (after b10 midS).reg .rsi = some (.reg .rbp) ∧ (after b10 midS).reg .rdx = some (.reg .r15) := by
  decide +kernel

public theorem push_ok : MidOk 144 8 slots pushEnd = true ∧
    wrote pushEnd 2 0 (.reg .rax) = true ∧ wrote pushEnd 1 0 (.reg .r14) = true ∧
    pushEnd.mem.all (fun w ↦ (w.r == 1 || w.r == 2) && decide (w.off + w.n ≤ 8)) = true ∧
    pushEnd.reg .r13 = some (.bin .add .W64 (.lit 18446744073709551608) (.reg .r13)) ∧
    pushEnd.reg .rbp = some (.bin .add .W64 (.reg .r15) (.reg .rbp)) ∧
    pushEnd.reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)) ∧
    pushEnd.reg .r15 = some (.reg .r15) := by decide +kernel

public theorem epi_ok : EpiOk 144 slots (after b18 midS) = true ∧ (after b18 midS).mem = [] ∧
    (after b18 midS).reg .rax = some (.reg .rax) := by decide +kernel

end NativeRustcVmX64.Whir.SampleQueries
