module

public import ProverX64V3Clmul.Shim.Drop.Trace.Exec
public meta import ProverX64V3Clmul.Shim.Drop.Trace.Exec
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverAsm.Heavy

/-!
# The head of `cpu::prove_execution` and its error exits, run by the symbolic executor (x86-64)

The blocks of `CpuProveExecution` from its entry to directive 69 (`.LBB325_13`, where the layout begins), the code of
its two error exits, and the end that they share:

- `0` to `14`: the pushes, the frame of 2888 bytes, the execution's address at `192(%rsp)`, the address of its
  unconstrained reads at `144(%rsp)`, and the test of their number;
- `15` to `24`: `Err(UnconstrainedReads)`, the reads' `Vec` moved to the result;
- `112` to `117`: after `Err(WitnessOutOfRange)`, the drop of the layout;
- `25` to `59`: the drop of the lanes' `Vec`, of the memory's pages and their `Vec`, of the reads' `Vec` if it is
  empty,
  and of the trace;
- `60` to `68`: the end.

Region 0 is the frame (`hF`): the 8 bytes below RSP, the 2888 bytes of locals, the six pushes and the return address.
The frame's offset `o(%rsp)` is region offset `o + 8`.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs Same tz cz)

@[expose] public section

/-- `cpu::prove_execution`'s code. -/
abbrev pe : List Directive := ProverX64V3Clmul.Prove.CpuProveExecution.code

/-- **The frame**: six pushes below the return address, 2888 bytes of locals below them. -/
abbrev hF : Fr :=
  ⟨2936, 2888, [(.rbx, 2896), (.r12, 2904), (.r13, 2912), (.r14, 2920), (.r15, 2928), (.rbp, 2936)]⟩

/-- The entry: region 1 the execution (RDX), region 2 the 32 bytes of the result that an error writes (RDI), region 3
the lanes' `Vec` (RCX). -/
def pS : SState :=
  init [2952, 296, 32, 24] [(.rsp, .ptr 0 2944), (.rdi, .ptr 2 0), (.rdx, .ptr 1 0), (.rcx, .ptr 3 0)]

/-- A block that reads the execution (region 1): region 2 is `free`'s GOT slot, the frame holds the execution's
address and that of its unconstrained reads, and the registers are as `r` says. -/
def oS (r : List (Reg64 × Sym)) : SState :=
  (((init [2952, 296, 8] ((.rsp, .ptr 0 8) :: r) [] [] [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")).withKnownBytes 0 200 8 (.ptr 1 0)).withKnownBytes 0 152 8 (.ptr 1 32)

/-- A block that reads the lanes' `Vec` (region 1, at RCX): region 2 is `free`'s GOT slot. -/
def vS : SState :=
  (init [2952, 24, 8] [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)] [] [] [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")

/-- No region but the frame. -/
def nS : SState := init [2952] [(.rsp, .ptr 0 8)]

/-- No region but the frame, `free`'s address in R13. -/
def fS : SState := init [2952] [(.rsp, .ptr 0 8), (.r13, .label "free")]

/-- A page's address (region 1), at RBX plus 8 times R12; `free`'s address in R13. -/
def gS : SState := init [2952, 8] [(.rsp, .ptr 0 8), (.r13, .label "free")] [] []
  [(.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .r12) (.lit 8)), 1, 0)]

/-- After the layout's drop: the lanes' `Vec` (region 1) at RBX. -/
def mS : SState := init [2952, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- `core::ptr::drop_glue::<cpu::layout::Layout>`. -/
def dropLayoutLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout6LayoutEBH_"

/-- The six registers' slots in the frame hold them. -/
abbrev SavedAt (S : SState) : Prop := ∀ x ∈ hF.saved, ∀ j < 8, findWrite 0 (x.2 + j) S.mem = some (.reg x.1, j)

/-- The writes of a list are in the frame above the return slot, or, if `res`, in the result. -/
abbrev WritesIn (res : Bool) (S : SState) : Prop :=
  ∀ w ∈ S.mem, (w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 2944) ∨ (res = true ∧ w.r = 2 ∧ w.off + w.n ≤ 32)

/-- The frame's two words: the execution's address and that of its unconstrained reads. -/
abbrev SlotsOk (S : SState) : Prop :=
  (∀ j < 8, findWrite 0 (200 + j) S.mem = some (.ptr 1 0, j)) ∧
    ∀ j < 8, findWrite 0 (152 + j) S.mem = some (.ptr 1 32, j)

/-- A call's write: the return address. -/
abbrev RetOnly (S0 S : SState) : Prop :=
  S.mem = [⟨0, 0, 8, .retAddr⟩] ∧ S.reg .rsp = some (.ptr 0 0) ∧ keeps S0 S = true

/-- What the entry's block leaves: the registers saved, the frame's two words, RSP the frame's, the result in R14, the
number of unconstrained reads in R15. -/
def EntryOk (S : SState) (x : Exit) : Prop :=
  x = .cond (tz 48) ".LCpuProveExecution_13" ∧ (SavedAt S ∧ WritesIn false S ∧ SlotsOk S) ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r14 = some (.ptr 2 0) ∧ S.reg .r15 = some (.load 1 48 8) ∧
    Same [.rsi, .rcx, .r8, .r9] pS S

/-- What the block of `Err(UnconstrainedReads)` leaves: the same frame, the execution in R14, and the result's 32
bytes,
the error's tag and the reads' `Vec`. -/
def ErrOk (S : SState) (x : Exit) : Prop :=
  x = .cond (.cmp .eq .W64 (.load 3 0 8) (.lit 0)) ".LCpuProveExecution_3" ∧
    (SavedAt S ∧ WritesIn true S ∧ SlotsOk S) ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r14 = some (.ptr 1 0) ∧ S.reg .r15 = some (.load 1 48 8) ∧
    S.reg .rcx = some (.ptr 3 0) ∧ (∀ j < 8, findWrite 2 (0 + j) S.mem = some (.lit (2 ^ 63 + 2), j)) ∧
    ∀ i < 3, ∀ j < 8, findWrite 2 (8 + 8 * i + j) S.mem = some (.load 1 (32 + 8 * i) 8, j)

set_option synthInstance.maxSize 1024 in
instance (S : SState) (x : Exit) : Decidable (EntryOk S x) := by unfold EntryOk; infer_instance

set_option synthInstance.maxSize 1024 in
instance (S : SState) (x : Exit) : Decidable (ErrOk S x) := by unfold ErrOk; infer_instance

end

public section

theorem pe_len : 118 ≤ pe.length := by decide +kernel

theorem pe_labels : pe[0]? = some (.label ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel) ∧
    pe[25]? = some (.label ".LCpuProveExecution_2") ∧ pe[28]? = some (.label ".LCpuProveExecution_3") ∧
    pe[36]? = some (.label ".LCpuProveExecution_5") ∧ pe[42]? = some (.label ".LCpuProveExecution_6") ∧
    pe[48]? = some (.label ".LCpuProveExecution_8") ∧ pe[56]? = some (.label ".LCpuProveExecution_11") ∧
    pe[69]? = some (.label ".LCpuProveExecution_13") := by decide +kernel

/-- **The entry's block**, then `Err(UnconstrainedReads)`'s. -/
theorem xEntry : Runs (sl pe 0 15) pS fun S x ↦ EntryOk S x ∧ Runs (sl pe 15 10) S ErrOk := by
  decide +kernel

/-- `25`: the call of `free` on the lanes' buffer. -/
theorem xLane : Runs (sl pe 25 3) vS fun S x ↦ x = .call "free" ∧ RetOnly vS S ∧ S.reg .rdi = some (.load 1 8 8) := by
  decide +kernel

/-- `28`: the pages' buffer and their number, and its test. -/
theorem xPages : Runs (sl pe 28 5) (oS [(.r14, .ptr 1 0)]) fun S x ↦
    x = .cond (tz 16) ".LCpuProveExecution_6" ∧ S.mem = [] ∧ Same [.rsp, .r15] (oS [(.r14, .ptr 1 0)]) S ∧
    S.reg .rbx = some (.load 1 8 8) ∧ S.reg .r14 = some (.load 1 16 8) := by
  decide +kernel

/-- `33`: the loop's index and `free`'s address. -/
theorem xLoop : Runs (sl pe 33 3) (oS []) fun S x ↦ x = .fall ∧ S.mem = [] ∧
    Same [.rsp, .r15, .rbx, .r14] (oS []) S ∧ S.reg .r12 = some (.lit 0) ∧ S.reg .r13 = some (.label "free") := by
  decide +kernel

/-- `36`: a page's address, the index moved on. -/
theorem xPage : Runs (sl pe 36 3) gS fun S x ↦ x = .fall ∧ S.mem = [] ∧
    Same [.rsp, .r15, .rbx, .r13, .r14] gS S ∧ S.reg .rdi = some (.load 1 0 8) ∧
    S.reg .r12 = some (.bin .add .W64 (.reg .r12) (.lit 1)) := by
  decide +kernel

/-- `39`: the call of `free` on the page. -/
theorem xFree : Runs (sl pe 39 1) fS fun S x ↦ x = .call "free" ∧ RetOnly fS S ∧ S.reg .rdi = some (.reg .rdi) := by
  decide +kernel

/-- `40`: the loop's test. -/
theorem xNext : Runs (sl pe 40 2) nS fun S x ↦
    x = .cond (.not (.cmp .eq .W64 (.reg .r14) (.reg .r12))) ".LCpuProveExecution_5" ∧ S.mem = [] ∧
    Same [.rsp, .r15, .rbx, .r12, .r13, .r14] nS S := by
  decide +kernel

/-- `42`: the test of the pages' `Vec`'s capacity. -/
theorem xBuf : Runs (sl pe 42 4) (oS []) fun S x ↦ x = .cond (cz 0) ".LCpuProveExecution_8" ∧ S.mem = [] ∧
    Same [.rsp, .r15, .rbx] (oS []) S ∧ S.reg .r14 = some (.ptr 1 0) := by
  decide +kernel

/-- `46`: the call of `free` on the pages' buffer. -/
theorem xBufFree : Runs (sl pe 46 2) (oS []) fun S x ↦ x = .call "free" ∧ RetOnly (oS []) S ∧
    S.reg .rdi = some (.reg .rbx) := by
  decide +kernel

/-- `48`: the test of the unconstrained reads' number: with reads, the result has their `Vec`. -/
theorem xReads : Runs (sl pe 48 3) nS fun S x ↦
    x = .cond (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0))) ".LCpuProveExecution_11" ∧
    S.mem = [] ∧ Same [.rsp, .r15, .r14] nS S := by
  decide +kernel

/-- `51`: the test of their `Vec`'s capacity. -/
theorem xReadsCap : Runs (sl pe 51 3) (oS [(.r14, .ptr 1 0)]) fun S x ↦
    x = .cond (cz 32) ".LCpuProveExecution_11" ∧ S.mem = [] ∧ Same [.rsp, .r15, .r14] (oS [(.r14, .ptr 1 0)]) S := by
  decide +kernel

/-- `54`: the call of `free` on their buffer. -/
theorem xReadsFree : Runs (sl pe 54 2) (oS [(.r14, .ptr 1 0)]) fun S x ↦ x = .call "free" ∧
    RetOnly (oS [(.r14, .ptr 1 0)]) S ∧ S.reg .rdi = some (.load 1 40 8) := by
  decide +kernel

/-- `56`: the trace's address. -/
theorem xTrace : Runs (sl pe 56 3) (oS [(.r14, .ptr 1 0)]) fun S x ↦ x = .fall ∧ S.mem = [] ∧
    Same [.rsp, .r15] (oS [(.r14, .ptr 1 0)]) S ∧ S.reg .rdi = some (.ptr 1 56) := by
  decide +kernel

/-- `59`: the call of the trace's drop. -/
theorem xTraceDrop : Runs (sl pe 59 1) nS fun S x ↦ x = .call ProverX64V3Clmul.Shim.Drop.Trace.code1.entry ∧
    RetOnly nS S ∧ S.reg .rdi = some (.reg .rdi) := by
  decide +kernel

/-- `60`: the end. -/
theorem xEnd : Runs (sl pe 60 9) nS fun S x ↦ x = .ret (.load 0 2944 8) ∧ S.mem = [] ∧
    S.reg .rsp = some (.ptr 0 2952) ∧ ∀ x ∈ hF.saved, S.reg x.1 = some (.load 0 x.2 8) := by
  decide +kernel

/-- `112`: the call of the layout's drop. -/
theorem xLayoutDrop : Runs (sl pe 112 1) nS fun S x ↦
    x = .call dropLayoutLabel ∧
    RetOnly nS S ∧ S.reg .rdi = some (.reg .rdi) := by
  decide +kernel

/-- `113`: after it, the lanes' `Vec` back in RCX, the execution's address in R14, the test of the `Vec`'s capacity.
-/
theorem xAfter : Runs (sl pe 113 4) mS fun S x ↦ x = .cond (.not (cz 0)) ".LCpuProveExecution_2" ∧ S.mem = [] ∧
    Same [.rsp, .r15] mS S ∧ S.reg .rcx = some (.ptr 1 0) ∧ S.reg .r14 = some (.load 0 200 8) := by
  decide +kernel

/-- `117`: the jump past the lanes' `free`. -/
theorem xSkip : Runs (sl pe 117 1) nS fun S x ↦ x = .jump ".LCpuProveExecution_3" ∧ S.mem = [] ∧
    Same [.rsp, .r15, .rcx, .r14] nS S := by
  decide +kernel

end

end ProverX64V3Clmul.Shim.ProveExec
