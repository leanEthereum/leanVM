module

public import NativeRustcVmX64.Tables.ColumnClaims.Exec
public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.TablePhase
import NativeRustcVm.Bus.Rep
public meta import Bridge.NativeRustcVmX64.Code.Vm.TablePhase
public meta import NativeRustcVmX64.Tables.ColumnClaims.Exec
public meta import NativeRustcVmX64.Transcript.Frame

/-! # Symbolic blocks of `table_phase` (x86-64) -/

namespace NativeRustcVmX64.Tables.TablePhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TablePhase NativeRustcVmX64.Transcript
open NativeRustcVmX64.Tables.ColumnClaims (RegsAre)
open NativeRustcVm.Bus (busTotalsOff)

@[expose] public section

/-- RSP at offset `o` in the frame, including the callee's return word at offset `0`. -/
def stO (o : Nat) : SState := init [184] [(.rsp, .ptr 0 (o : Int))]
abbrev entryS : SState := stO 176
abbrev mS : SState := stO 8

def slots : Slots := [(168, .rbp), (160, .r15), (152, .r14), (144, .r13), (136, .r12), (128, .rbx)]

def In0 (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0
instance (S : SState) : Decidable (In0 S) := by unfold In0; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 mS
sym_block run_b2 := exec b2 mS
sym_block run_b3 := exec b3 mS
sym_block run_b4 := exec b4 mS

public theorem ok_b0 : ProOk 176 0 slots (after b0 entryS) = true ∧ In0 (after b0 entryS) ∧
    RegsAre (after b0 entryS) [(.rbx, .reg .rcx), (.r14, .reg .rdx), (.r15, .reg .rsi),
      (.r12, .reg .rdi), (.rdi, .ptr 0 80), (.r13, .ptr 0 80), (.rsi, .reg .rdi)] := by
  decide +kernel

public theorem ok_b1 : MidOk 176 0 slots (after b1 mS) = true ∧ In0 (after b1 mS) ∧
    (∀ w ∈ (after b1 mS).mem, w.off + w.n ≤ 80) ∧
    RegsAre (after b1 mS) [(.rbp, .ptr 0 8), (.rdx, .lit 3), (.rdi, .reg .r13), (.rsi, .ptr 0 8),
      (.rbx, .reg .rbx), (.r12, .reg .r12), (.r13, .reg .r13), (.r14, .reg .r14),
      (.r15, .reg .r15)] := by
  decide +kernel

public theorem ok_b2 : MidOk 176 0 slots (after b2 mS) = true ∧ In0 (after b2 mS) ∧
    (∀ w ∈ (after b2 mS).mem, w.off + w.n ≤ 8) ∧
    RegsAre (after b2 mS) [(.rcx, .bin .add .W64 (.reg .r14) (.lit lit% busTotalsOff)),
      (.rdx, .lit 3), (.r8, .lit 3), (.rdi, .ptr 0 104), (.r13, .ptr 0 104), (.rsi, .reg .rbp),
      (.rbx, .reg .rbx), (.r12, .reg .r12), (.r14, .reg .r14), (.r15, .reg .r15),
      (.rbp, .reg .rbp)] := by
  decide +kernel

public theorem ok_b3 : MidOk 176 0 slots (after b3 mS) = true ∧ In0 (after b3 mS) ∧
    (∀ w ∈ (after b3 mS).mem, w.off + w.n ≤ 8) ∧
    RegsAre (after b3 mS) [(.rdi, .reg .r12), (.rsi, .bin .add .W64 (.lit 32) (.reg .r15)),
      (.rdx, .reg .r14), (.rcx, .reg .rbp), (.r8, .reg .r13), (.r9, .reg .rbx)] := by
  decide +kernel

public theorem ok_b4 : EpiOk 176 slots (after b4 mS) = true ∧ (after b4 mS).mem = [] ∧
    RegsAre (after b4 mS) [(.rax, .reg .rax)] := by
  decide +kernel

end NativeRustcVmX64.Tables.TablePhase
