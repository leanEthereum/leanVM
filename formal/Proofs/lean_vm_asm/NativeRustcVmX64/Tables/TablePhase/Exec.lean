module

public import NativeRustcVmX64.Tables.ColumnClaims.Exec
public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.TablePhase
public meta import Bridge.NativeRustcVmX64.Code.Vm.TablePhase
public meta import NativeRustcVmX64.Tables.ColumnClaims.Exec
public meta import NativeRustcVmX64.Transcript.Frame

/-! # Symbolic blocks of `table_phase` (x86-64) -/

namespace NativeRustcVmX64.Tables.TablePhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TablePhase NativeRustcVmX64.Transcript
open NativeRustcVmX64.Tables.ColumnClaims (RegsAre)

@[expose] public section

/-- RSP at offset `o` in the frame, including the callee's return word at offset `0`. -/
def stO (o : Nat) : SState := init [248] [(.rsp, .ptr 0 (o : Int))]
abbrev entryS : SState := stO 240
abbrev mS : SState := stO 8

def slots : Slots := [(232, .rbp), (224, .r15), (216, .r14), (208, .r13), (200, .r12), (192, .rbx)]

def In0 (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0
instance (S : SState) : Decidable (In0 S) := by unfold In0; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 mS
sym_block run_b2 := exec b2 mS
sym_block run_b3 := exec b3 mS
sym_block run_b4 := exec b4 mS

public theorem ok_b0 : ProOk 240 0 slots (after b0 entryS) = true ∧ In0 (after b0 entryS) ∧
    RegsAre (after b0 entryS) [(.rbx, .reg .rdx), (.r15, .reg .rsi), (.r12, .reg .rdi),
      (.rdi, .ptr 0 144), (.rbp, .ptr 0 144), (.rsi, .reg .rdi)] ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b0 entryS).mem = some (.reg .rcx, i)) := by
  decide +kernel

public theorem ok_b1 : MidOk 240 0 slots (after b1 mS) = true ∧ In0 (after b1 mS) ∧
    (∀ w ∈ (after b1 mS).mem, w.off + w.n ≤ 144) ∧ firstOverlap 0 16 8 (after b1 mS).mem = none ∧
    RegsAre (after b1 mS) [(.r14, .ptr 0 72), (.r13, .ptr 0 24), (.rdx, .lit 5),
      (.rdi, .reg .rbp), (.rsi, .ptr 0 24), (.rbx, .reg .rbx), (.r12, .reg .r12), (.r15, .reg .r15)] := by
  decide +kernel

public theorem ok_b2 : MidOk 240 0 slots (after b2 mS) = true ∧ In0 (after b2 mS) ∧
    (∀ w ∈ (after b2 mS).mem, w.off + w.n ≤ 8) ∧
    RegsAre (after b2 mS) [(.rcx, .bin .add .W64 (.reg .rbx) (.lit 143936)),
      (.rdx, .lit 3), (.r8, .lit 3), (.rdi, .ptr 0 168), (.rbp, .ptr 0 168), (.rsi, .reg .r14),
      (.rbx, .reg .rbx), (.r12, .reg .r12), (.r13, .reg .r13), (.r14, .reg .r14), (.r15, .reg .r15)] := by
  decide +kernel

public theorem ok_b3 : MidOk 240 0 slots (after b3 mS) = true ∧ In0 (after b3 mS) ∧
    (∀ w ∈ (after b3 mS).mem, w.off + w.n ≤ 16) ∧
    RegsAre (after b3 mS) [(.rdi, .reg .r12), (.rsi, .bin .add .W64 (.lit 32) (.reg .r15)),
      (.rdx, .reg .rbx), (.rcx, .reg .r13), (.r8, .reg .r14), (.r9, .reg .rbp)] ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b3 mS).mem = some (.load 0 16 8, i)) := by
  decide +kernel

public theorem ok_b4 : EpiOk 240 slots (after b4 mS) = true ∧ (after b4 mS).mem = [] ∧
    RegsAre (after b4 mS) [(.rax, .reg .rax)] := by
  decide +kernel

end NativeRustcVmX64.Tables.TablePhase
