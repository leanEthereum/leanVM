module

public import ProverX64V3Clmul.Pool.Basic
public import ProverAsm.Bus.X64.Products.Defs
public meta import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrQuaternaryLayerStateClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrQuaternaryLayerStateClosure0

/-!
# `fold_scalar`'s trampoline, run by the symbolic executor (x86-64)

The trampoline of `fold_scalar`'s `for_each_chunks_mut` job (`GkrQuaternaryLayerStateClosure0`),
its blocks:
- `b0`, `b1`: the prologue (three pushes: R15, R14, RBX), `start ≥ stop` to the epilogue (`L11`,
  `b13`), `stop` to RBX, the environment's word `w0` to R14, then the task loop (`L2`, `b6`); run in
  the environment of the frame (region 0, the 24 bytes below RSP and the return address) and the
  environment's word (region 1, at RDI);
- the task's head (`b6`, `b7`, then `b8` or `b11` around their `div`, then `b3`, `b4`): the view's
  width (zero to the panic `L8`), its length, the task count `⌈len / w⌉` by a 64- or a 32-bit `div`
  (`step_div`), then, below it (`L9`, `b3`), the chunk's length `min (len - w t) w` in RCX and its
  address `dst + 24 w t` in RDX; `L10` (`b4`): `t + 1` in R15, the chain `w0 → a → b → p → e`,
  `b + 8 → c → R`, the window's first row `t · R` in RSI, `e` in RDI, the call of the window
  (`fold_scalar::{closure#2}`);
- after the call (`b5`): the next task in RSI, the epilogue when it is `stop`, else `L2`;
- `L11` (`b13`): the pops and `ret`.

The head runs in `headS`: region 0 the frame (its 32 bytes and the callee's return slot below them,
RSP at offset 8), regions 1 to 6 the words it reads (`w0`'s two, the view, `a`'s, `b`'s two, `c`'s,
`p`'s), read-only, each but `w0`'s reached through a loaded pointer (an alias).
-/

namespace ProverAsm.Bus.X64.Products.FoldScalarTramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateClosure0
open ProverX64V3Clmul.Pool.GPowers (keepsAll noneS)

@[expose] public section

/-- At the entry: region 0 the frame (RSP at its offset 24), region 1 the word at RDI. -/
def entryS : SState := init [32, 8] [(.rsp, .ptr 0 24), (.rdi, .ptr 1 0)]

/-- At the epilogue: region 0 the frame (RSP at its offset 0). -/
def exitS : SState := init [32] [(.rsp, .ptr 0 0)]

/-- The prologue's pushes, from the frame's offset 0: RBX, R14, R15. -/
def pushes : List Write := [⟨0, 0, 8, .reg .rbx⟩, ⟨0, 8, 8, .reg .r14⟩, ⟨0, 16, 8, .reg .r15⟩]

/-- The words the head reads, each region reached through a loaded pointer. -/
def chainAl : List (Sym × Nat × Int) :=
  [(.load 1 8 8, 2, 0), (.load 1 0 8, 3, 0), (.load 3 0 8, 4, 0), (.load 4 8 8, 5, 0),
    (.load 4 0 8, 6, 0)]

/-- At the task loop's head: region 0 the frame from the callee's return slot (RSP at offset 8),
regions 1 to 6 `w0`'s two words (R14), the view, `a`'s word, `b`'s two, `c`'s, `p`'s. -/
def headS : SState :=
  initRo [1, 2, 3, 4, 5, 6] [40, 16, 24, 8, 16, 8, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)] [] []
    chainAl

/-- After `div`: RAX and RDX the environment's variables `0` (quotient) and `1` (remainder). -/
def divS (S : SState) : SState :=
  ((S.setReg .rax (some (.var 0))).setReg .rdx (some (.var 1))).setFlags unknownFlags

/-- The view's base, width and length. -/
def dstS : Sym := .load 2 0 8
def wS : Sym := .load 2 8 8
def nS : Sym := .load 2 16 8

/-- Task `t`'s first scalar `w t` (`t` in RSI), its length `min (len - w t) w`, its address
`dst + 24 w t`. -/
def offS : Sym := .bin .mul .W64 wS (.reg .rsi)
def lenS : Sym := .ite (.not (.cmp .ult .W64 (.bin .sub .W64 nS offS) wS)) wS (.bin .sub .W64 nS offS)
def ptrS : Sym := .bin .add .W64 dstS (.bin .shl .W64 (.bin .add .W64 offS (.bin .mul .W64 offS (.lit 2))) (.lit 3))

/-- The task count `q + 1 - [r = 0]` from the quotient and the remainder. -/
def cntS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 0) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 1) (.lit 1)) (.lit 1) (.lit 0))

end

set_option Elab.async false

sym_part e0 := exec b0 entryS
sym_part e1 := exec b1 e0.out
sym_part x13 := exec b13 exitS
sym_part n5 := exec b5 noneS

sym_part h6 := exec b6 headS
sym_part h7 := exec b7 h6.out
sym_part h8a := exec (slice b8 0 2) h7.out
sym_part h8b := exec (slice b8 3 4) (divS h8a.out)
sym_part h11a := exec (slice b11 0 3) h7.out
sym_part h11b := exec (slice b11 4 4) (divS h11a.out)
sym_part h3a := exec b3 h8b.out
sym_part h4a := exec b4 h3a.out
sym_part h3b := exec b3 h11b.out
sym_part h4b := exec b4 h3b.out

public section

theorem e0_out : e0.exit = .cond (.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))) label_11 ∧
    e0.out.mem = pushes := by decide +kernel

theorem e1_out : e1.exit = .jump label_2 ∧ e1.out.reg .rbx = some (.reg .rdx) ∧
    e1.out.reg .r14 = some (.load 1 0 8) ∧ e1.out.reg .rsp = some (.ptr 0 0) ∧
    keepsAll e1.out [.rsi, .rbp, .r12, .r13, .r15] = true ∧ e1.out.mem = pushes := by decide +kernel

theorem x13_out : x13.exit = .ret (.load 0 24 8) ∧ x13.out.reg .rbx = some (.load 0 0 8) ∧
    x13.out.reg .r14 = some (.load 0 8 8) ∧ x13.out.reg .r15 = some (.load 0 16 8) ∧
    x13.out.reg .rsp = some (.ptr 0 32) ∧ keepsAll x13.out [.rbp, .r12, .r13] = true ∧
    x13.out.mem = [] := by decide +kernel

theorem n5_out : n5.exit = .cond (.cmp .eq .W64 (.reg .rbx) (.reg .r15)) label_11 ∧
    n5.out.reg .rsi = some (.reg .r15) ∧
    keepsAll n5.out [.rbx, .rsp, .rbp, .r12, .r13, .r14, .r15] = true ∧ n5.out.mem = [] := by
  decide +kernel

theorem h6_exit : h6.exit = .cond (.cmp .eq .W64 (.bin .and .W64 wS wS) (.lit 0)) label_8 := by
  decide +kernel

theorem h7_exit :
    h7.exit = .cond (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 nS wS) (.lit 32)) (.lit 0)) label_4 := by
  decide +kernel

theorem h8a_regs : h8a.exit = .fall ∧ h8a.out.reg .rax = some nS ∧ h8a.out.reg .rdx = some (.lit 0) ∧
    h8a.out.reg .r9 = some wS := by decide +kernel

theorem h8b_exit : h8b.exit = .cond (.cmp .ult .W64 (.reg .rsi) cntS) label_9 := by decide +kernel

theorem h11a_regs : h11a.exit = .fall ∧ h11a.out.reg .rax = some (.un .trunc .W32 nS) ∧
    h11a.out.reg .rdx = some (.lit 0) ∧ h11a.out.reg .r9 = some wS := by decide +kernel

theorem h11b_exit : h11b.exit = .cond (.cmp .ult .W64 (.reg .rsi) cntS) label_9 := by decide +kernel

theorem h3a_exit : h3a.exit = .fall := by decide +kernel

theorem h3b_exit : h3b.exit = .fall := by decide +kernel

/-- What `b4` leaves, whichever `div` the count came from. -/
@[expose] def CallOut (S : SState) (x : Exit) : Prop :=
  x = .call ProverAsm.Bus.X64.Products.foldWindowLabel ∧ S.reg .rdi = some (.load 6 0 8) ∧
    S.reg .rsi = some (.bin .mul .W64 (.reg .rsi) (.load 5 0 8)) ∧ S.reg .rdx = some ptrS ∧
    S.reg .rcx = some lenS ∧ S.reg .rsp = some (.ptr 0 0) ∧
    S.reg .r15 = some (.bin .add .W64 (.reg .rsi) (.lit 1)) ∧ S.reg .r14 = some (.ptr 1 0) ∧
    keepsAll S [.rbx, .rbp, .r12, .r13] = true ∧ S.mem = [⟨0, 0, 8, .retAddr⟩]

theorem h4a_out : CallOut h4a.out h4a.exit := by unfold CallOut; decide +kernel

theorem h4b_out : CallOut h4b.out h4b.exit := by unfold CallOut; decide +kernel

end

end ProverAsm.Bus.X64.Products.FoldScalarTramp
