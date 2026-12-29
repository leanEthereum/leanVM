module

public import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Pool.GPowers.Model
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure0
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure0

/-!
# The trampoline's scalar blocks, run by the symbolic executor (x86-64)

The trampoline of `g_powers`'s dispatch (`Closure0Closure0`), its blocks:
- `b0`: the prologue (five pushes), `start ≥ stop` to the epilogue (`L25`, `b28`), run with
  `b1`'s scalar part in the environment of the frame (region 0, the 40 bytes below RSP and the
  return address) and the environment's word (region 1, at RDI);
- `b1`: `stop` to RCX, the environment's word `e` to R8, `pdep`'s mask to R9, then two vector moves
  (the constants of the seed) and a jump to the task loop (`L2`, `b4`);
- the task's head (`b4`, `b5`, then `b6` or `b14`, then `b7`): the view's width, its length `n`,
  the task count `⌈n / w⌉` by a 64- or 32-bit `div` (followed by `step_div`, between the slices the
  executor runs), the chunk's pointer (RDX), its length (RDI) and the exponent `t << 12` (R10), then
  `L11` (`b16`, the seed `1`) for task `0` or the seed's loop (`L12`, `b8`);
- the fill (`L16`, `b17` to `b27`): the remainder loop `L20` (`b20`) for `L mod 4` words, the
  unrolled loop `L23` (`b26`) for four at a time;
- the loop's end (`L24`, `b3`): the next task, or the epilogue (`b28`).

The head runs in the environment of the two words it reads: region 0 the word at `e + 8` (the
view's address), region 1 the view (its base, width and length), both read-only. A fill iteration
runs in the environment of the words it writes, region 0 at R10.
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure0

@[expose] public section

/-- At the task loop's head: region 0 the word at `e + 8` (R8 is `e`), region 1 the view at it. -/
def headS : SState :=
  initRo [0, 1] [8, 24] [(.r8, .ptr 0 (-8))] [] [] [(.load 0 0 8, 1, 0)]

/-- After `div`: RAX and RDX the environment's variables `0` (quotient) and `1` (remainder). -/
def divS (S : SState) : SState :=
  ((S.setReg .rax (some (.var 0))).setReg .rdx (some (.var 1))).setFlags unknownFlags

/-- The view's base, width and length, and the view's address. -/
def baseS : Sym := .load 1 0 8
def wS : Sym := .load 1 8 8
def nS : Sym := .load 1 16 8
def viewS : Sym := .load 0 0 8

/-- The task count `q + 1 - [r = 0]` from the quotient and the remainder. -/
def cntS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 0) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 1) (.lit 1)) (.lit 1) (.lit 0))

/-- The chunk's first slot `w t`, its pointer, its length `min (n - w t) w` and the exponent. -/
def offS : Sym := .bin .mul .W64 wS (.reg .rsi)
def ptrS : Sym := .bin .add .W64 baseS (.bin .shl .W64 offS (.lit 3))
def lenS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 nS offS) wS)) wS (.bin .sub .W64 nS offS)
def expS : Sym := .bin .shl .W64 (.reg .rsi) (.lit 12)

/-- The registers a segment keeps, each its atom. -/
def keptRegs : List Reg64 := [.rcx, .rsi, .r9, .rbx, .rbp, .r12, .r13, .r14, .r15, .rsp]

def keepsAll (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

/-- The registers the fill keeps (it uses R14 and RDI as scratch). -/
def fillKept : List Reg64 := [.rcx, .rsi, .r8, .r9, .rbp, .r12, .r13, .r15, .rsp]

/-- A fill step's state: no region, or the 8 or 32 bytes at R10. -/
def noneS : SState := init []
def word1S : SState := init [8] [(.r10, .ptr 0 0)]
def word4S : SState := init [32] [(.r10, .ptr 0 0)]

/-- The mask of `2 x`, the top bit of the next word. -/
def mask2S (x : Sym) : Sym := maskS (.bin .add .W64 x x)

def a0S : Sym := .reg .rax
def a1S : Sym := stepS a0S
def a2S : Sym := .bin .xor .W64 (mask2S a0S) (.bin .add .W64 a1S a1S)
def a3S : Sym := .bin .xor .W64 (mask2S a1S) (.bin .add .W64 a2S a2S)
def a4S : Sym := .bin .xor .W64 (.bin .add .W64 a3S a3S) (mask2S a2S)

/-- `8 L - 8` and `L mod 4` as `b18` computes them, from L in RDI. -/
def lastS : Sym := .bin .add .W64 (.lit 18446744073709551608) (.bin .mul .W64 (.reg .rdi) (.lit 8))
def remS : Sym :=
  .bin .and .W32 (.bin .add .W32 (.bin .shr .W32 (.un .trunc .W32 lastS) (.lit 3)) (.lit 1)) (.lit 3)

/-- At the entry: region 0 the frame (RSP at its offset 40), region 1 the word at RDI, read-only. -/
def entryS : SState := initRo [1] [48, 8] [(.rsp, .ptr 0 40), (.rdi, .ptr 1 0)]

/-- At the epilogue: region 0 the frame (RSP at its offset 0). -/
def exitS : SState := init [48] [(.rsp, .ptr 0 0)]

/-- The prologue's pushes, from the frame's offset 0: RAX, RBX, R12, R14, R15. -/
def pushes : List Write :=
  [⟨0, 0, 8, .reg .rax⟩, ⟨0, 8, 8, .reg .rbx⟩, ⟨0, 16, 8, .reg .r12⟩, ⟨0, 24, 8, .reg .r14⟩,
    ⟨0, 32, 8, .reg .r15⟩]

end

set_option Elab.async false

sym_part e0 := exec b0 entryS
sym_part e1 := exec (slice b1 0 4) e0.out
sym_part e1j := exec (slice b1 6 1) noneS
sym_part s16 := exec b16 noneS
sym_part x28 := exec b28 exitS

sym_part h4 := exec b4 headS
sym_part h5 := exec b5 h4.out
sym_part h6a := exec (slice b6 0 2) h5.out
sym_part h6b := exec (slice b6 3 4) (divS h6a.out)
sym_part h7a := exec b7 h6b.out
sym_part h14a := exec (slice b14 0 3) h5.out
sym_part h14b := exec (slice b14 4 4) (divS h14a.out)
sym_part h7b := exec b7 h14b.out

sym_part f17 := exec b17 noneS
sym_part f18 := exec b18 noneS
sym_part f19 := exec b19 noneS
sym_part f20 := exec b20 word1S
sym_part f21 := exec b21 noneS
sym_part f22 := exec b22 noneS
sym_part f24 := exec b24 noneS
sym_part f25 := exec b25 noneS
sym_part f26 := exec b26 word4S
sym_part f27 := exec b27 noneS
sym_part f3 := exec b3 noneS

public section

theorem f17_out : f17.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rdi) (.reg .rdi)) (.lit 0))
    label_24 ∧ keepsAll f17.out allRegs = true ∧ f17.out.mem = [] := by decide +kernel

theorem f18_out : f18.exit = .cond (.cmp .eq .W32 remS (.lit 0)) label_18 ∧
    f18.out.reg .rbx = some remS ∧ f18.out.reg .r11 = some lastS ∧
    keepsAll f18.out (.rax :: .rdx :: .rdi :: .r10 :: fillKept) = true ∧ f18.out.mem = [] := by
  decide +kernel

theorem f19_out : f19.exit = .fall ∧ f19.out.reg .rbx = some (.bin .shl .W32 (.reg .rbx) (.lit 3)) ∧
    f19.out.reg .r10 = some (.reg .rdx) ∧
    keepsAll f19.out (.rax :: .rdx :: .rdi :: .r11 :: fillKept) = true ∧ f19.out.mem = [] := by
  decide +kernel

theorem f20_out : f20.exit = .cond (.not (.cmp .eq .W64
      (.bin .add .W64 (.lit 18446744073709551608) (.reg .rbx)) (.lit 0))) label_20 ∧
    f20.out.reg .rax = some (stepS (.reg .rax)) ∧
    f20.out.reg .rbx = some (.bin .add .W64 (.lit 18446744073709551608) (.reg .rbx)) ∧
    f20.out.reg .r10 = some (.ptr 0 8) ∧
    keepsAll f20.out (.rdx :: .rdi :: .r11 :: fillKept) = true ∧
    f20.out.mem = [⟨0, 0, 8, .reg .rax⟩] := by
  decide +kernel

theorem f21_out : f21.exit = .cond (.cmp .ult .W64 (.reg .r11) (.lit 24)) label_24 ∧
    keepsAll f21.out allRegs = true ∧ f21.out.mem = [] := by decide +kernel

theorem f22_out : f22.exit = .jump label_22 ∧ f22.out = noneS := by decide +kernel

theorem f24_out : f24.exit = .cond (.cmp .ult .W64 (.reg .r11) (.lit 24)) label_24 ∧
    f24.out.reg .r10 = some (.reg .rdx) ∧
    keepsAll f24.out (.rax :: .rbx :: .rdx :: .rdi :: .r11 :: fillKept) = true ∧
    f24.out.mem = [] := by decide +kernel

theorem f25_out : f25.exit = .fall ∧
    f25.out.reg .rdx = some (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdi) (.lit 8))) ∧
    keepsAll f25.out (.rax :: .rbx :: .rdi :: .r10 :: .r11 :: fillKept) = true ∧
    f25.out.mem = [] := by decide +kernel

theorem f26_out : f26.exit = .cond (.not (.cmp .eq .W64 (.ptr 0 32) (.reg .rdx))) label_23 ∧
    f26.out.reg .rax = some a4S ∧ f26.out.reg .r10 = some (.ptr 0 32) ∧
    keepsAll f26.out (.rdx :: fillKept) = true ∧
    f26.out.mem = [⟨0, 24, 8, a3S⟩, ⟨0, 16, 8, a2S⟩, ⟨0, 8, 8, a1S⟩, ⟨0, 0, 8, a0S⟩] := by
  decide +kernel

theorem f27_out : f27.exit = .jump label_24 ∧ f27.out = noneS := by decide +kernel

theorem f3_out : f3.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) (.reg .rcx))
      label_25 ∧ f3.out.reg .rsi = some (.bin .add .W64 (.reg .rsi) (.lit 1)) ∧
    keepsAll f3.out [.rcx, .r8, .r9, .rbx, .rbp, .r12, .r13, .r14, .r15, .rsp] = true ∧
    f3.out.mem = [] := by decide +kernel

theorem e0_exit : e0.exit = .cond (.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))) label_25 := by
  decide +kernel

theorem e1_out : e1.exit = .fall ∧ e1.out.reg .rcx = some (.reg .rdx) ∧
    e1.out.reg .r8 = some (.load 1 0 8) ∧ e1.out.reg .r9 = some (.lit 6148914691236517205) ∧
    e1.out.reg .rax = some (.lit 27) ∧ e1.out.reg .rsp = some (.ptr 0 0) ∧
    keepsAll e1.out [.rbx, .rdx, .rsi, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] = true ∧
    e1.out.mem = pushes := by decide +kernel

theorem e1j_out : e1j.exit = .jump label_2 ∧ e1j.out = noneS := by decide +kernel

theorem s16_out : s16.exit = .fall ∧ s16.out.reg .rax = some (.lit 1) ∧
    keepsAll s16.out
      [.rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] = true ∧ s16.out.mem = [] := by decide +kernel

theorem x28_out : x28.exit = .ret (.load 0 40 8) ∧ x28.out.reg .rbx = some (.load 0 8 8) ∧
    x28.out.reg .r12 = some (.load 0 16 8) ∧ x28.out.reg .r14 = some (.load 0 24 8) ∧
    x28.out.reg .r15 = some (.load 0 32 8) ∧ x28.out.reg .rsp = some (.ptr 0 48) ∧
    keepsAll x28.out [.rbp, .r13] = true ∧ x28.out.mem = [] := by decide +kernel

theorem h4_exit : h4.exit = .cond (.cmp .eq .W64 (.bin .and .W64 wS wS) (.lit 0)) label_8 := by
  decide +kernel

theorem h5_exit :
    h5.exit = .cond (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 nS wS) (.lit 32)) (.lit 0))
      label_4 := by decide +kernel

theorem h6a_regs : h6a.exit = .fall ∧ h6a.out.reg .rax = some nS ∧ h6a.out.reg .rdx = some (.lit 0) ∧
    h6a.out.reg .r11 = some wS := by decide +kernel

theorem h6b_exit : h6b.exit = .cond (.not (.cmp .ult .W64 (.reg .rsi) cntS)) label_7 := by
  decide +kernel

theorem h14a_regs : h14a.exit = .fall ∧ h14a.out.reg .rax = some (.un .trunc .W32 nS) ∧
    h14a.out.reg .rdx = some (.lit 0) ∧ h14a.out.reg .r11 = some wS := by decide +kernel

theorem h14b_exit : h14b.exit = .cond (.cmp .ult .W64 (.reg .rsi) cntS) label_9 := by
  decide +kernel

theorem h7a_out : h7a.exit = .cond (.cmp .eq .W64 expS (.lit 0)) label_11 ∧
    h7a.out.reg .rdx = some ptrS ∧ h7a.out.reg .rdi = some lenS ∧ h7a.out.reg .r10 = some expS ∧
    h7a.out.reg .r8 = some (.ptr 0 (-8)) ∧ keepsAll h7a.out keptRegs = true ∧ h7a.out.mem = [] := by
  decide +kernel

theorem h7b_out : h7b.exit = .cond (.cmp .eq .W64 expS (.lit 0)) label_11 ∧
    h7b.out.reg .rdx = some ptrS ∧ h7b.out.reg .rdi = some lenS ∧ h7b.out.reg .r10 = some expS ∧
    h7b.out.reg .r8 = some (.ptr 0 (-8)) ∧ keepsAll h7b.out keptRegs = true ∧ h7b.out.mem = [] := by
  decide +kernel

end

end ProverX64V3Clmul.Pool.GPowers
