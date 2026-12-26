module

public import ProverX64V3Clmul.Pool.GPowers.Fill
public meta import ProverX64V3Clmul.Pool.GPowers.Fill
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure02
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure02

/-!
# The trampoline's scalar blocks, run by the symbolic executor (x86-64)

The trampoline of `fill_eq_table`'s dispatch (`Closure0Closure02`), its blocks:
- `b0`: the prologue (three pushes), `start ≥ stop` to the epilogue (`L22`, `b24`), run with
  `b1`'s scalar part in the environment of the frame (region 0, the 24 bytes below RSP and the
  return address) and the environment's word (region 1, at RDI);
- `b1`: `stop` to RCX, the environment's word `e` to R9, then the constant to YMM0 (a vector move)
  and a jump to the task loop (`L2`, `b4`);
- the task's head (`b4`, `b5`, then `b6` or `b9`, then `b7`): the view's width `w`, its length
  `n`, the task count `⌈n / w⌉` by a 64- or 32-bit `div` (`step_div` between the slices the executor
  runs), the chunk's pointer (R10) and its length (R8), then `L10`;
- the rows' head (`b11` to `b13`, then `b14` or `b17`): `low`'s length `L`, `high`'s rows of the
  chunk from `rows·t` (RDI), and their count `min (len / L) (H - rows·t)` (RAX), then `L16` (`b18`)
  or, with no row, `L21`;
- `b18`, `b19`: the blocks of four per row `L / 4` (RDX), `low`'s pointer plus `64` (R8), the
  output's plus `64` (R10), a row's bytes `24 L` (R11) and the row `0` (RBX);
- a row (`L18`, `b20`): `3 j` to R14, the row's `high` to YMM1 to YMM6 (vector), the block count to
  R14 and `0` to R15; a block (`L19`, `b21`): four products (vector), then the next block; the next
  row (`b22`), or `L21` (`b23`);
- the loop's end (`L21`, `b3`): the next task, or the epilogue (`L22`, `b24`: three pops, then
  `vzeroupper`, then `ret`).

The head runs in the environment of the words it reads: region 0 the two words at `e` (the closure
`f`, the view's address), region 1 the view (its base, width and length), both read-only. The rows'
head runs in that of the captures: region 0 the word at `f`, region 1 the captures (`low`'s,
`high`'s and `rows`' addresses), regions 2 and 3 the pointer and the length of `low` and of `high`,
region 4 the word `rows`.
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02
open ProverX64V3Clmul.Pool.GPowers (noneS keepsAll)

@[expose] public section

/-- At the entry: region 0 the frame (RSP at its offset 24), region 1 the word at RDI. -/
def entryS : SState := initRo [1] [32, 8] [(.rsp, .ptr 0 24), (.rdi, .ptr 1 0)]

/-- At the epilogue: region 0 the frame (RSP at its offset 0). -/
def exitS : SState := init [32] [(.rsp, .ptr 0 0)]

/-- At the epilogue's `ret`: region 0 the frame (RSP at its offset 24). -/
def retS : SState := init [32] [(.rsp, .ptr 0 24)]

/-- At the task loop's head: region 0 the two words at `e` (R9), region 1 the view at the second. -/
def headS : SState := initRo [0, 1] [16, 24] [(.r9, .ptr 0 0)] [] [] [(.load 0 8 8, 1, 0)]

/-- After `div`: RAX and RDX the environment's variables `0` (quotient) and `1` (remainder). -/
def divS (S : SState) : SState :=
  ((S.setReg .rax (some (.var 0))).setReg .rdx (some (.var 1))).setFlags unknownFlags

/-- At the rows' head: region 0 the word at `f` (RDI), region 1 the captures at it, regions 2 and 3
the words from `low`'s and `high`'s pointers, region 4 the word `rows`. -/
def rowS : SState := initRo [0, 1, 2, 3, 4] [8, 24, 16, 16, 8] [(.rdi, .ptr 0 0)] [] []
  [(.load 0 0 8, 1, 0), (.load 1 0 8, 2, -8), (.load 1 8 8, 3, -8), (.load 1 16 8, 4, 0)]

/-- At `b19`: region 0 `low`'s pointer, 8 above RBX. -/
def lowS : SState := initRo [0] [8] [(.rbx, .ptr 0 (-8))]

/-- The view's base, width, length, the closure and the view's address. -/
def baseS : Sym := .load 1 0 8
def wS : Sym := .load 1 8 8
def nS : Sym := .load 1 16 8
def fS : Sym := .load 0 0 8
def viewS : Sym := .load 0 8 8

/-- The task count `q + 1 - [r = 0]` from the quotient and the remainder. -/
def cntS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 0) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 1) (.lit 1)) (.lit 1) (.lit 0))

/-- The chunk's first entry `w t`, its length `min (n - w t) w` and its pointer
`base + 24 w t`. -/
def offS : Sym := .bin .mul .W64 wS (.reg .rsi)
def lenS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 nS offS) wS)) wS (.bin .sub .W64 nS offS)
def ptrS : Sym :=
  .bin .add .W64 baseS (.bin .shl .W64 (.bin .add .W64 offS (.bin .mul .W64 offS (.lit 2))) (.lit 3))

/-- `low`'s length, `high`'s pointer and length, `rows`, and the chunk's first row `rows·t`. -/
def LS : Sym := .load 2 8 8
def hpS : Sym := .load 3 0 8
def HS : Sym := .load 3 8 8
def rowsS : Sym := .load 4 0 8
def rtS : Sym := .bin .mul .W64 rowsS (.reg .rsi)

/-- The chunk's first row's address `hp + 24 rows t`, and the rows left `H - rows t`. -/
def hrowS : Sym :=
  .bin .add .W64 hpS (.bin .shl .W64 (.bin .add .W64 rtS (.bin .mul .W64 rtS (.lit 2))) (.lit 3))
def leftS : Sym := .bin .sub .W64 HS rtS

/-- The row count `min q (H - rows t)`, `q` the quotient. -/
def nrowsS : Sym := .ite (.cmp .ult .W64 (.reg .r14) (.var 0)) (.reg .r14) (.var 0)

/-- The prologue's pushes, from the frame's offset 0: RBX, R14, R15. -/
def pushes : List Write := [⟨0, 0, 8, .reg .rbx⟩, ⟨0, 8, 8, .reg .r14⟩, ⟨0, 16, 8, .reg .r15⟩]

end

set_option Elab.async false

sym_part e0 := exec b0 entryS
sym_part e1 := exec (slice b1 0 2) e0.out
sym_part e1j := exec (slice b1 3 1) noneS
sym_part n3 := exec b3 noneS

sym_part h4 := exec b4 headS
sym_part h5 := exec b5 h4.out
sym_part h6a := exec (slice b6 0 2) h5.out
sym_part h6b := exec (slice b6 3 4) (divS h6a.out)
sym_part h7a := exec b7 h6b.out
sym_part h9a := exec (slice b9 0 3) h5.out
sym_part h9b := exec (slice b9 4 4) (divS h9a.out)
sym_part h7b := exec b7 h9b.out

sym_part r11 := exec b11 rowS
sym_part r12 := exec b12 r11.out
sym_part r13 := exec b13 r12.out
sym_part r14a := exec (slice b14 0 2) noneS
sym_part r14b := exec (slice b14 3 4) (divS r14a.out)
sym_part r17a := exec (slice b17 0 3) noneS
sym_part r17b := exec (slice b17 4 4) (divS r17a.out)
sym_part r15 := exec b15 noneS
sym_part r18 := exec b18 noneS
sym_part r19 := exec b19 lowS

sym_part g20a := exec (slice b20 0 2) noneS
sym_part g20b := exec (slice b20 11 3) noneS
sym_part g21 := exec (slice b21 87 3) noneS
sym_part g22 := exec b22 noneS
sym_part g23 := exec b23 noneS

sym_part x24a := exec (slice b24 0 4) exitS
sym_part x24b := exec (slice b24 5 1) retS

public section

theorem e0_exit : e0.exit = .cond (.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))) label_22 := by
  decide +kernel

theorem e1_out : e1.exit = .fall ∧ e1.out.reg .rcx = some (.reg .rdx) ∧
    e1.out.reg .r9 = some (.load 1 0 8) ∧ e1.out.reg .rsp = some (.ptr 0 0) ∧
    keepsAll e1.out [.rax, .rbx, .rdx, .rsi, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15] = true ∧
    e1.out.mem = pushes := by decide +kernel

theorem e1j_out : e1j.exit = .jump label_2 ∧ e1j.out = noneS := by decide +kernel

theorem n3_out : n3.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) (.reg .rcx))
      label_22 ∧ n3.out.reg .rsi = some (.bin .add .W64 (.reg .rsi) (.lit 1)) ∧
    keepsAll n3.out [.rcx, .r9, .rbx, .rbp, .r12, .r13, .r14, .r15, .rsp] = true ∧
    n3.out.mem = [] := by decide +kernel

theorem h4_exit : h4.exit = .cond (.cmp .eq .W64 (.bin .and .W64 wS wS) (.lit 0)) label_8 := by
  decide +kernel

theorem h5_exit :
    h5.exit = .cond (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 nS wS) (.lit 32)) (.lit 0))
      label_4 := by decide +kernel

theorem h6a_regs : h6a.exit = .fall ∧ h6a.out.reg .rax = some nS ∧
    h6a.out.reg .rdx = some (.lit 0) ∧ h6a.out.reg .r10 = some wS := by decide +kernel

theorem h6b_exit : h6b.exit = .cond (.not (.cmp .ult .W64 (.reg .rsi) cntS)) label_7 := by
  decide +kernel

theorem h9a_regs : h9a.exit = .fall ∧ h9a.out.reg .rax = some (.un .trunc .W32 nS) ∧
    h9a.out.reg .rdx = some (.lit 0) ∧ h9a.out.reg .r10 = some wS := by decide +kernel

theorem h9b_exit : h9b.exit = .cond (.cmp .ult .W64 (.reg .rsi) cntS) label_9 := by
  decide +kernel

/-- The registers the head keeps. -/
@[expose] def headKept : List Reg64 := [.rbx, .rcx, .rsi, .rsp, .rbp, .r12, .r13, .r14, .r15]

theorem h7a_out : h7a.exit = .jump label_10 ∧ h7a.out.reg .rdi = some fS ∧
    h7a.out.reg .r8 = some lenS ∧ h7a.out.reg .r10 = some ptrS ∧ h7a.out.reg .r9 = some (.ptr 0 0) ∧
    keepsAll h7a.out headKept = true ∧ h7a.out.mem = [] := by decide +kernel

theorem h7b_out : h7b.exit = .jump label_10 ∧ h7b.out.reg .rdi = some fS ∧
    h7b.out.reg .r8 = some lenS ∧ h7b.out.reg .r10 = some ptrS ∧ h7b.out.reg .r9 = some (.ptr 0 0) ∧
    keepsAll h7b.out headKept = true ∧ h7b.out.mem = [] := by decide +kernel

theorem r11_exit : r11.exit = .cond (.cmp .eq .W64 (.bin .and .W64 LS LS) (.lit 0)) label_23 := by
  decide +kernel

theorem r12_exit : r12.exit = .cond (.cmp .ult .W64 HS rtS) label_24 := by decide +kernel

/-- The registers the rows' head keeps. -/
@[expose] def rowKept : List Reg64 := [.rcx, .rsi, .rsp, .rbp, .r8, .r9, .r10, .r12, .r13, .r15]

theorem r13_out : r13.exit = .cond (.cmp .eq .W64
      (.bin .shr .W64 (.bin .or .W64 (.reg .r8) LS) (.lit 32)) (.lit 0)) label_13 ∧
    r13.out.reg .rbx = some (.load 1 0 8) ∧ r13.out.reg .rdi = some hrowS ∧
    r13.out.reg .r11 = some LS ∧ r13.out.reg .r14 = some leftS ∧
    keepsAll r13.out rowKept = true ∧ r13.out.mem = [] := by decide +kernel

/-- The registers the row count's `div` keeps: all but RAX, RDX and the flags. -/
@[expose] def divKept : List Reg64 :=
  [.rbx, .rcx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

theorem r14a_regs : r14a.exit = .fall ∧ r14a.out.reg .rax = some (.reg .r8) ∧
    r14a.out.reg .rdx = some (.lit 0) ∧ keepsAll r14a.out divKept = true ∧ r14a.out.mem = [] := by
  decide +kernel

theorem r14b_out : r14b.exit = .cond (.not (.cmp .eq .W64 (.bin .and .W64 nrowsS nrowsS) (.lit 0)))
      label_16 ∧ r14b.out.reg .rax = some nrowsS ∧ keepsAll r14b.out divKept = true ∧
    r14b.out.mem = [] := by decide +kernel

theorem r17a_regs : r17a.exit = .fall ∧ r17a.out.reg .rax = some (.un .trunc .W32 (.reg .r8)) ∧
    r17a.out.reg .rdx = some (.lit 0) ∧ keepsAll r17a.out divKept = true ∧ r17a.out.mem = [] := by
  decide +kernel

theorem r17b_out : r17b.exit = .cond (.cmp .eq .W64 (.bin .and .W64 nrowsS nrowsS) (.lit 0))
      label_21 ∧ r17b.out.reg .rax = some nrowsS ∧ keepsAll r17b.out divKept = true ∧
    r17b.out.mem = [] := by decide +kernel

theorem r15_out : r15.exit = .jump label_21 ∧ r15.out = noneS := by decide +kernel

theorem r18_out : r18.exit = .cond (.cmp .eq .W64 (.bin .shr .W64 (.reg .r11) (.lit 2)) (.lit 0))
      label_21 ∧ r18.out.reg .rdx = some (.bin .shr .W64 (.reg .r11) (.lit 2)) ∧
    keepsAll r18.out (.rax :: divKept) = true ∧ r18.out.mem = [] := by decide +kernel

theorem r19_out : r19.exit = .fall ∧ r19.out.reg .rbx = some (.lit 0) ∧
    r19.out.reg .r8 = some (.bin .add .W64 (.lit 64) (.load 0 0 8)) ∧
    r19.out.reg .r10 = some (.bin .add .W64 (.lit 64) (.reg .r10)) ∧
    r19.out.reg .r11 = some (.bin .add .W64 (.bin .shl .W64 (.reg .r11) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.reg .r11) (.lit 3)) (.lit 2))) ∧
    keepsAll r19.out [.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r9, .r12, .r13, .r14, .r15] = true ∧
    r19.out.mem = [] := by decide +kernel

theorem g20a_out : g20a.exit = .fall ∧
    g20a.out.reg .r14 = some (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) ∧
    keepsAll g20a.out [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12,
      .r13, .r15] = true ∧ g20a.out.mem = [] := by decide +kernel

theorem g20b_out : g20b.exit = .fall ∧ g20b.out.reg .r14 = some (.reg .rdx) ∧
    g20b.out.reg .r15 = some (.lit 0) ∧
    keepsAll g20b.out [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12,
      .r13] = true ∧ g20b.out.mem = [] := by decide +kernel

theorem g21_out : g21.exit = .cond (.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r14) (.lit 1))
      (.lit 0))) label_19 ∧ g21.out.reg .r14 = some (.bin .sub .W64 (.reg .r14) (.lit 1)) ∧
    g21.out.reg .r15 = some (.bin .add .W64 (.lit 96) (.reg .r15)) ∧
    keepsAll g21.out [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12,
      .r13] = true ∧ g21.out.mem = [] := by decide +kernel

theorem g22_out : g22.exit = .cond (.cmp .ult .W64 (.bin .add .W64 (.reg .rbx) (.lit 1)) (.reg .rax))
      label_18 ∧ g22.out.reg .rbx = some (.bin .add .W64 (.reg .rbx) (.lit 1)) ∧
    g22.out.reg .r10 = some (.bin .add .W64 (.reg .r11) (.reg .r10)) ∧
    keepsAll g22.out [.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r11, .r12, .r13, .r14,
      .r15] = true ∧ g22.out.mem = [] := by decide +kernel

theorem g23_out : g23.exit = .jump label_21 ∧ g23.out = noneS := by decide +kernel

theorem x24a_out : x24a.exit = .fall ∧ x24a.out.reg .rbx = some (.load 0 0 8) ∧
    x24a.out.reg .r14 = some (.load 0 8 8) ∧ x24a.out.reg .r15 = some (.load 0 16 8) ∧
    x24a.out.reg .rsp = some (.ptr 0 24) ∧ keepsAll x24a.out [.rbp, .r12, .r13] = true ∧
    x24a.out.mem = [] := by decide +kernel

theorem x24b_out : x24b.exit = .ret (.load 0 24 8) ∧ x24b.out.reg .rsp = some (.ptr 0 32) ∧
    keepsAll x24b.out [.rbx, .rbp, .r12, .r13, .r14, .r15] = true ∧ x24b.out.mem = [] := by
  decide +kernel

end

end ProverX64V3Clmul.Pool.FillEq
