module

public import ProverX64V3Clmul.Pool.Fixups.States
public meta import ProverX64V3Clmul.Pool.Fixups.States
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The fixups trampoline's task and segment walks (x86-64)

- `wEntry`, from the entry: the six pushes, `start ≥ stop` to the `ret`, else a task's head
  (`L2`, `19`), RBX `Fold`'s constant, RCX `stop`, R12 the environment's word;
- `wTask`, from a task's head: the view's width `w` and length `L`, a panic for `w = 0`, then the
  64- or 32-bit `div` (`stuck`, run by `step_div`), continued by `wT64`, `wT32`: the task count
  `⌈L / w⌉`, then the next task (for `t` at or past it, or an empty chunk) or a segment's head
  (`L9`, `59`) with R13 the chunk's first output and RAX its end;
- `wSeg`, from a segment's head: no fixup to its end (`L33`, `284`), an empty overlay to a panic,
  else the output's words to the frame and the first fixup's head (`L12`, `94`);
- `wAdv`, from a segment's end: the next segment, else the next task, or the `ret`.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) cuts 0 entryS
sym_walk wTask := run code (jumpTable code) cuts 19 taskS
sym_walk wSeg := run code (jumpTable code) cuts 59 segS
sym_walk wAdv := run code (jumpTable code) cuts 284 frameS

sym_walk wT32 := run code (jumpTable code) cuts 42 (afterDiv wTask.S1)
sym_walk wT64 := run code (jumpTable code) cuts 32 (afterDiv wTask.S2)

@[expose] public section

/-- `start ≥ stop` at the entry. -/
def cDone : SBool := .not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))

/-- The width is zero. -/
def cW0 : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 2 8 8) (.load 2 8 8)) (.lit 0)

/-- The length and the width are below `2 ^ 32`. -/
def cHi : SBool :=
  .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 2 16 8) (.load 2 8 8)) (.lit 32)) (.lit 0)

/-- The task count, from the quotient (variable `0`) and the remainder (variable `1`). -/
def nTS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 0) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 1) (.lit 1)) (.lit 1) (.lit 0))

/-- The task at or past the count. -/
def cGe : SBool := .not (.cmp .ult .W64 (.reg .rsi) nTS)

/-- The last task of the claim. -/
def cLast : SBool := .cmp .eq .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) (.reg .rcx)

/-- The chunk's first output `w·t`, and the chunk empty. -/
def loS : Sym := .bin .mul .W64 (.load 2 8 8) (.reg .rsi)

def cEmpty : SBool := .cmp .eq .W64 (.load 2 16 8) loS

/-- The chunk's length `min (L - w·t) w`. -/
def lenS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) loS) (.load 2 8 8))) (.load 2 8 8)
    (.bin .sub .W64 (.load 2 16 8) loS)

/-- The chunk's first output and its end. -/
def segLo : Sym := .bin .add .W64 (.load 2 0 8) (.bin .mul .W64 loS (.lit 584))

def segHi : Sym := .bin .add .W64 segLo (.bin .mul .W64 lenS (.lit 584))

/-- The segment has no fixup; its overlay is empty. -/
def cNoFix : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 328 8) (.load 1 328 8)) (.lit 0)

def cNoItems : SBool := .cmp .eq .W64 (.load 1 432 8) (.lit 0)

/-- The output's words a segment's fixups read from the frame: the rows' chunk vectors' buffers
and lengths, and the fixups' end. -/
def segMem : List Write :=
  [⟨0, 64, 8, .load 1 64 8⟩, ⟨0, 120, 8, .load 1 56 8⟩, ⟨0, 128, 8, .load 1 88 8⟩,
    ⟨0, 72, 8, .load 1 96 8⟩, ⟨0, 80, 8, .load 1 128 8⟩, ⟨0, 136, 8, .load 1 152 8⟩,
    ⟨0, 88, 8, .load 1 160 8⟩, ⟨0, 144, 8, .load 1 184 8⟩, ⟨0, 96, 8, .load 1 192 8⟩,
    ⟨0, 112, 8, .load 1 216 8⟩, ⟨0, 104, 8, .load 1 224 8⟩,
    ⟨0, 152, 8, .bin .add .W64 (.load 1 320 8)
      (.bin .mul .W64 (.bin .add .W64 (.load 1 328 8) (.bin .mul .W64 (.load 1 328 8) (.lit 2)))
        (.lit 4))⟩]

/-- The next segment. -/
def cMore : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 584) (.reg .r13)) (.reg .rax))

/-- The pushes at the entry. -/
def pushes : List Write :=
  [⟨0, 160, 8, .reg .rbx⟩, ⟨0, 168, 8, .reg .r12⟩, ⟨0, 176, 8, .reg .r13⟩,
    ⟨0, 184, 8, .reg .r14⟩, ⟨0, 192, 8, .reg .r15⟩, ⟨0, 200, 8, .reg .rbp⟩]

/-- The `ret`'s pops: the callee-saved registers from the frame. -/
def popped (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 216) && S.reg .rbx == some (.load 0 160 8) &&
    S.reg .r12 == some (.load 0 168 8) && S.reg .r13 == some (.load 0 176 8) &&
    S.reg .r14 == some (.load 0 184 8) && S.reg .r15 == some (.load 0 192 8) &&
    S.reg .rbp == some (.load 0 200 8) && S.mem == []

end

public section

theorem wEntry_eq : run code (jumpTable code) cuts 0 entryS = some
    [⟨[(cDone, true)], wEntry.S0, .ret (.load 0 208 8)⟩,
     ⟨[(cDone, false)], wEntry.S1, .at 19⟩] := by
  rw [wEntry]; rfl

theorem wEntry_S0 : wEntry.S0.reg .rsp = some (.ptr 0 216) ∧
    keepsAll wEntry.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true ∧ wEntry.S0.mem = pushes := by
  heavy_decide

theorem wEntry_S1 : wEntry.S1.reg .rsp = some (.ptr 0 8) ∧
    wEntry.S1.reg .rbx = some (.lit 11400714819323198485) ∧
    wEntry.S1.reg .rcx = some (.reg .rdx) ∧ wEntry.S1.reg .r12 = some (.load 1 0 8) ∧
    keepsAll wEntry.S1 [.rsi] = true ∧ wEntry.S1.mem = pushes := by
  heavy_decide

theorem wTask_eq : run code (jumpTable code) cuts 19 taskS = some
    [⟨[(cW0, true)], wTask.S0, .at 312⟩,
     ⟨[(cHi, true), (cW0, false)], wTask.S1, .stuck 41⟩,
     ⟨[(cHi, false), (cW0, false)], wTask.S2, .stuck 31⟩] := by
  rw [wTask]; rfl

theorem wTask_S0 : wTask.S0.reg .rsp = some (.ptr 0 8) := by heavy_decide

theorem wTask_S1 : wTask.S1.reg .rax = some (.un .trunc .W32 (.load 2 16 8)) ∧
    wTask.S1.reg .rdx = some (.lit 0) ∧ wTask.S1.reg .r9 = some (.load 2 8 8) := by
  heavy_decide

theorem wTask_S2 : wTask.S2.reg .rax = some (.load 2 16 8) ∧
    wTask.S2.reg .rdx = some (.lit 0) ∧ wTask.S2.reg .r9 = some (.load 2 8 8) := by
  heavy_decide

theorem wT32_eq : run code (jumpTable code) cuts 42 (afterDiv wTask.S1) = some
    [⟨[(cLast, true), (cGe, true)], wT32.S0, .ret (.load 0 208 8)⟩,
     ⟨[(cLast, false), (cGe, true)], wT32.S1, .at 19⟩,
     ⟨[(cLast, true), (cEmpty, true), (cGe, false)], wT32.S2, .ret (.load 0 208 8)⟩,
     ⟨[(cLast, false), (cEmpty, true), (cGe, false)], wT32.S3, .at 19⟩,
     ⟨[(cEmpty, false), (cGe, false)], wT32.S4, .at 59⟩] := by
  rw [wT32]; rfl

theorem wT64_eq : run code (jumpTable code) cuts 32 (afterDiv wTask.S2) = some
    [⟨[(cLast, true), (cGe, true)], wT64.S0, .ret (.load 0 208 8)⟩,
     ⟨[(cLast, false), (cGe, true)], wT64.S1, .at 19⟩,
     ⟨[(cLast, true), (cEmpty, true), (cGe, false)], wT64.S2, .ret (.load 0 208 8)⟩,
     ⟨[(cLast, false), (cEmpty, true), (cGe, false)], wT64.S3, .at 19⟩,
     ⟨[(cEmpty, false), (cGe, false)], wT64.S4, .at 59⟩] := by
  rw [wT64]; rfl

/-- At a segment's head from a task's: RAX the chunk's end, R13 its first output, memory unchanged,
RBX, RCX and RSI kept, R12 as at the head. -/
theorem wT32_S4 : wT32.S4.reg .rsp = some (.ptr 0 8) ∧ wT32.S4.reg .rax = some segHi ∧
    wT32.S4.reg .r13 = some segLo ∧ wT32.S4.reg .r12 = some (.ptr 1 (-8)) ∧
    keepsAll wT32.S4 [.rbx, .rcx, .rsi] = true ∧ wT32.S4.mem = [] := by
  heavy_decide

theorem wT64_S4 : wT64.S4.reg .rsp = some (.ptr 0 8) ∧ wT64.S4.reg .rax = some segHi ∧
    wT64.S4.reg .r13 = some segLo ∧ wT64.S4.reg .r12 = some (.ptr 1 (-8)) ∧
    keepsAll wT64.S4 [.rbx, .rcx, .rsi] = true ∧ wT64.S4.mem = [] := by
  heavy_decide

theorem wSeg_eq : run code (jumpTable code) cuts 59 segS = some
    [⟨[(cNoFix, true)], wSeg.S0, .at 284⟩,
     ⟨[(cNoItems, true), (cNoFix, false)], wSeg.S1, .at 298⟩,
     ⟨[(cNoItems, false), (cNoFix, false)], wSeg.S2, .at 94⟩] := by
  rw [wSeg]; rfl

theorem wSeg_S0 : wSeg.S0.reg .rsp = some (.ptr 0 8) ∧ wSeg.S0.reg .r13 = some (.ptr 1 0) ∧
    keepsAll wSeg.S0 [.rax, .rbx, .rcx, .rsi, .r12] = true ∧ wSeg.S0.mem = [] := by
  heavy_decide

theorem wSeg_S1 : wSeg.S1.reg .rsp = some (.ptr 0 8) := by heavy_decide

/-- At the first fixup's head: the output's words to RBP, R8, R9, R10 and the frame. -/
theorem wSeg_S2 : wSeg.S2.reg .rsp = some (.ptr 0 8) ∧ wSeg.S2.reg .r13 = some (.ptr 1 0) ∧
    wSeg.S2.reg .rbp = some (.load 1 408 8) ∧ wSeg.S2.reg .r8 = some (.load 1 320 8) ∧
    wSeg.S2.reg .r9 = some (.load 1 120 8) ∧ wSeg.S2.reg .r10 = some (.load 1 416 8) ∧
    keepsAll wSeg.S2 [.rax, .rbx, .rcx, .rsi, .r12] = true ∧ wSeg.S2.mem = segMem := by
  heavy_decide

theorem wAdv_eq : run code (jumpTable code) cuts 284 frameS = some
    [⟨[(cMore, true)], wAdv.S0, .at 59⟩,
     ⟨[(cLast, true), (cMore, false)], wAdv.S1, .ret (.load 0 208 8)⟩,
     ⟨[(cLast, false), (cMore, false)], wAdv.S2, .at 19⟩] := by
  rw [wAdv]; rfl

theorem wAdv_S0 : wAdv.S0.reg .rsp = some (.ptr 0 8) ∧
    wAdv.S0.reg .r13 = some (.bin .add .W64 (.lit 584) (.reg .r13)) ∧
    keepsAll wAdv.S0 [.rax, .rbx, .rcx, .rsi, .r12] = true ∧ wAdv.S0.mem = [] := by
  heavy_decide

theorem wAdv_S1 : popped wAdv.S1 = true := by heavy_decide

theorem wAdv_S2 : wAdv.S2.reg .rsp = some (.ptr 0 8) ∧
    wAdv.S2.reg .rsi = some (.bin .add .W64 (.reg .rsi) (.lit 1)) ∧
    keepsAll wAdv.S2 [.rbx, .rcx, .r12] = true ∧ wAdv.S2.mem = [] := by
  heavy_decide

/-- The two `div`s. -/
theorem div32_at : code[41]? = some (divDir .W32 .r9) := by rfl

theorem div64_at : code[31]? = some (divDir .W64 .r9) := by rfl

theorem wT32_S0 : popped wT32.S0 = true ∧ popped wT32.S2 = true := by heavy_decide

theorem wT64_S0 : popped wT64.S0 = true ∧ popped wT64.S2 = true := by heavy_decide

end
end ProverX64V3Clmul.Pool.Fixups
