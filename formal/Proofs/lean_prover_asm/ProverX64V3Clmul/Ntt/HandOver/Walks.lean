module

public import Bridge.ProverX64V3Clmul.Code.Ntt.TwiddlesAdditiveNttF64Closure0
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.TwiddlesAdditiveNttF64Closure0

/-!
# `hand_over`'s closure: the walks

The closure (`TwiddlesAdditiveNttF64Closure0.code`) pushes R15, R14, RBX, returns at once when
`lo ≥ hi`, else loads the environment's word (R15) and loops over the tasks from the head (`.L…_2`,
directive `32`): the `chunks_mut` view's chunk, `0` a panic (`panic_const_div_by_zero`); the view's
count of chunks by a `div`, 64- or 32-bit (directives `45`, `55`), which the executor does not follow
(`step_div`, the quotient and the remainder the environment's variables `0` and `1`); the task's
chunk, or an empty one past the count; the sink's call through its vtable (directive `29`); the
next task, or the pops and the return.

The frame is region `0` (40 bytes): the call's return address at `0`, the pushes at `8` to `24`, the
closure's return address at `32`. At the head the read-only regions are the environment's two words
(`1`, R15), the view (`2`), the word holding the sink's captures' address (`3`), the captures (`4`),
`first_row` (`5`), `log_rows` (`6`) and the sink's vtable's `call` slot (`7`), each the load that
reads its address (`aliases`).
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The jump table, `jumpTable code` written out. -/
def jt : List (Nat × Nat) :=
  [(5, 64), (9, 32), (31, 64), (36, 69), (42, 52), (49, 11), (50, 60), (59, 11), (63, 19)]

/-- The walks' cuts: the head and the division by zero's panic (`.L…_8`). -/
def cuts : List Nat := [32, 69]

/-- At the entry: the frame (RSP at its offset `32`), the word at RDI (read only). -/
def entryS : SState := initRo [1] [40, 8] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]

/-- The head's regions from `2`, each the load that reads its address. -/
def aliases : List (Sym × Nat × Int) :=
  [(.load 1 8 8, 2, 0), (.load 1 0 8, 3, 0), (.load 3 0 8, 4, 0), (.load 4 16 8, 5, 0),
    (.load 4 24 8, 6, 0), (.load 4 8 8, 7, -40)]

/-- At the head: the frame (RSP at its offset `8`), R15 the environment's words. -/
def headS : SState :=
  initRo [1, 2, 3, 4, 5, 6, 7] [40, 16, 24, 8, 32, 8, 1, 8] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)] [] [] aliases

/-- After the sink's call (directive `30`): the frame, RSP at its offset `8`. -/
def retS : SState := init [40] [(.rsp, .ptr 0 8)]

/-- At the panic's site: the word below RSP, where the call pushes its return address. -/
def stS : SState := init [8] [(.rsp, .ptr 0 8)]

/-- The first row of the sink's call: `first_row + (t << log_rows)`. -/
def rsiS : Sym :=
  .bin .add .W64 (.load 5 0 8) (.bin .shl .W64 (.reg .r14) (.un (.zext .W8) .W32 (.load 6 0 1)))

/-- The rows' address: the window's words plus `8 · chunk · t`. -/
def rdxS : Sym :=
  .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 2 8 8) (.reg .r14)) (.lit 3))

/-- The rows' count: the chunk, or the window's words left. -/
def rcxS : Sym :=
  .ite (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg .r14)))
    (.load 2 8 8)).not (.load 2 8 8) (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg .r14)))

/-- The count of chunks, `⌈len / chunk⌉` from the division's quotient and remainder. -/
def nS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 0) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 1) (.lit 1)) (.lit 1) (.lit 0))

/-- The task is one of the chunks. -/
def inC : SBool := .cmp .ult .W64 (.reg .r14) nS

/-- The chunk `0`. -/
def zeroC : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 2 8 8) (.load 2 8 8)) (.lit 0)

/-- The 32-bit division: the window's words and the chunk below `2^32`. -/
def smallC : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 2 16 8) (.load 2 8 8)) (.lit 32)) (.lit 0)

/-- The sink's call: RDI its environment, RSI the first row, RDX the rows, RCX their count, RSP the
frame's base with the return address there, RBX and the callee-saved registers but R14 kept, R14 the
next task, R15 the environment's words. -/
def callOk (S : SState) : Bool :=
  S.reg .rdi == some (.load 4 0 8) && S.reg .rsi == some rsiS && S.reg .rdx == some rdxS &&
    S.reg .rcx == some rcxS && S.reg .rsp == some (.ptr 0 0) && S.reg .rbx == some (.reg .rbx) &&
    S.reg .rbp == some (.reg .rbp) && S.reg .r12 == some (.reg .r12) && S.reg .r13 == some (.reg .r13) &&
    S.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && S.reg .r15 == some (.ptr 1 0) &&
    S.mem == [⟨0, 0, 8, .retAddr⟩]

end

public section

theorem code_45 : code[45]? = some (divDir .W64 .r8) := by decide +kernel
theorem code_55 : code[55]? = some (divDir .W32 .r8) := by decide +kernel
theorem code_0 : code[0]? = some (.label "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64Kj1_NCINvB4_10chunks_mutB13_NCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6encodeNtNtB2C_8twiddles14AdditiveNttF649hand_over0E0E0E0B2E_") := by
  decide +kernel

end

sym_walk wEntry := run code jt cuts 0 entryS
sym_walk wHead := run code jt cuts 32 headS
sym_walk wD64 := run code jt cuts 46 (afterDiv 0 1 wHead.S2)
sym_walk wD32 := run code jt cuts 56 (afterDiv 0 1 wHead.S1)
sym_walk wRet := run code jt cuts 30 retS
sym_walk wPanic := run code jt cuts 69 stS

public section

/-- At the panic's site, RSP the frame's offset `8`. -/
theorem panic_ok : wHead.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- The entry's pushes and the loop's registers: RBX `hi`, R14 `lo`, R15 the environment's words, RSP
the frame's offset `8`. -/
theorem entry_ok : wEntry.S1.reg .rbx = some (.reg .rdx) ∧ wEntry.S1.reg .r14 = some (.reg .rsi) ∧
    wEntry.S1.reg .r15 = some (.load 1 0 8) ∧ wEntry.S1.reg .rsp = some (.ptr 0 8) ∧
    wEntry.S1.reg .rbp = some (.reg .rbp) ∧ wEntry.S1.reg .r12 = some (.reg .r12) ∧
    wEntry.S1.reg .r13 = some (.reg .r13) ∧
    wEntry.S1.mem = [⟨0, 8, 8, .reg .rbx⟩, ⟨0, 16, 8, .reg .r14⟩, ⟨0, 24, 8, .reg .r15⟩] := by
  decide +kernel

/-- The head's divisions: RAX the window's words (its low half for `divl`), R8 the chunk, RDX `0`. -/
theorem head_ok : wHead.S1.reg .rax = some (.un .trunc .W32 (.load 2 16 8)) ∧
    wHead.S1.reg .r8 = some (.load 2 8 8) ∧ wHead.S1.reg .rdx = some (.lit 0) ∧
    wHead.S2.reg .rax = some (.load 2 16 8) ∧ wHead.S2.reg .r8 = some (.load 2 8 8) ∧
    wHead.S2.reg .rdx = some (.lit 0) := by
  decide +kernel

/-- The sink's call, after either division. -/
theorem call_ok : callOk wD64.S0 = true ∧ callOk wD32.S0 = true := by decide +kernel

/-- The return: the pushed registers back, RSP the frame's offset `40`, no write. -/
theorem ret_ok : wRet.S0.reg .rbx = some (.load 0 8 8) ∧ wRet.S0.reg .r14 = some (.load 0 16 8) ∧
    wRet.S0.reg .r15 = some (.load 0 24 8) ∧ wRet.S0.reg .rsp = some (.ptr 0 40) ∧
    wRet.S0.reg .rbp = some (.reg .rbp) ∧ wRet.S0.reg .r12 = some (.reg .r12) ∧
    wRet.S0.reg .r13 = some (.reg .r13) ∧ wRet.S0.mem = [] := by
  decide +kernel

/-- The next task's head: the registers kept, RSP the frame's offset `8`, no write. -/
theorem next_ok : wRet.S1.mem = [] ∧ wRet.S1.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], wRet.S1.reg r = some (.reg r) := by
  decide +kernel

end


end ProverX64V3Clmul.Ntt.HandOver
