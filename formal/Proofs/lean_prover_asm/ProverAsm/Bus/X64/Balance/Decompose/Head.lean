module

public import ProverAsm.Bus.X64.Balance.Cuts

/-!
# `prove_balance`'s sides loop: its head

The loop over the three sides (`for (s, …) in sides.iter().enumerate()`, `decompose_prove` inlined) has its head at
directive 4805 (`.LLeafProveBalance_713`), its back edge at 5320. `cD s` is the head at side `s` (`0`, `1`, `2`): the
side's offsets into the frame's arrays are literals, so each side's walk reads fixed slots.

The regions are `c0`'s: 0 the frame, 1 the result's 120 bytes, 2 to 6 the GOT slots. RSP is offset 8 of region 0, so
the frame slot `o(%rsp)` is offset `o + 8` (`slotW`). No other register is live. The words, by `o(%rsp)`:

| `o` | word | ghost |
| --- | --- | --- |
| 56 | `push.len()` | 31 |
| 208 | `push`'s blocks | 32 |
| 224 | `64 s` | literal |
| 240 | the leaves' column pointers (`cols ++ public`), freed at the end | 33 |
| 248, 256, 264 | `claims`: capacity, buffer, length | 34, 35, 36 |
| 592 | `w`'s buffer (16 `F192`s) | 37 |
| 600 | `public`'s buffer (`&[F64]`s, 16 bytes each) | 38 |
| 728 | `40 · push.len()`, the push blocks' bytes | 39 |
| 1088 | `s` | literal |
| 1096 | `public.len()` | 40 |
| 1104 | the `ProverState`'s sponge, 8 past it | 41 |
| 1288 | the result | region 1 |
| 1296 + 32 l | layout `l` (`push`, `pull`, `count`): its offsets' capacity, buffer, length, `μ` | 42 + 4 l to 45 + 4 l |
| 1392, 1400, 1408 | the GKR point `ζ`: capacity, buffer, length | 54, 55, 56 |
| 1680 + 64 l | side `l`: its blocks, their count, its layout (`1296 + 32 l + 8`, a frame address), its weights' buffer and length, `β`'s three words | 57 + 7 l to 63 + 7 l (the layout's word a pointer) |
| 1888 + 24 l | `forms[l]`: capacity `6`, buffer, length `6` | 78 + l (the buffer) |
| 2408 to 2456 | the pushed RBX, R12, R13, R14, R15, RBP; the return address | the entry's |
| 2472, 2480, 2504, 2520 | the stack arguments 2, 3, 6, 8: `cols`, its length, `owners`, the `ProverState` | `c0`'s 24, 25, 28, 30 |

The slots `1056` and `1064` (the panics' locations) are not listed: only the panic blocks read them.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame slot `o(%rsp)`'s word: offset `o + 8` of region 0. -/
def slotW (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

/-- The pushed callee-saved registers and the return address, the entry's values. -/
def pushW : List Write :=
  [slotW 2408 (.var Reg64.rbx.idx), slotW 2416 (.var Reg64.r12.idx), slotW 2424 (.var Reg64.r13.idx),
    slotW 2432 (.var Reg64.r14.idx), slotW 2440 (.var Reg64.r15.idx), slotW 2448 (.var Reg64.rbp.idx),
    slotW 2456 (.var 16)]

/-- The stack arguments the loop and the rest of the function read: `cols`, its length, `owners`, the
`ProverState`. -/
def argsW : List Write :=
  [slotW 2472 (.var 24), slotW 2480 (.var 25), slotW 2504 (.var 28), slotW 2520 (.var 30)]

/-- Layout `l`'s words at `1296 + 32 l`: its offsets' capacity, buffer, length, `μ`. -/
def layW (l : Nat) : List Write :=
  (List.range 4).map fun j => slotW (1296 + 32 * l + 8 * j) (.var (42 + 4 * l + j))

/-- Side `l`'s words at `1680 + 64 l`: its blocks, their count, its layout's address, its weights' buffer and
length, `β`. -/
def sideW (l : Nat) : List Write :=
  [slotW (1680 + 64 * l) (.var (57 + 7 * l)), slotW (1688 + 64 * l) (.var (58 + 7 * l)),
    slotW (1696 + 64 * l) (.ptr 0 (1304 + 32 * l)), slotW (1704 + 64 * l) (.var (59 + 7 * l)),
    slotW (1712 + 64 * l) (.var (60 + 7 * l)), slotW (1720 + 64 * l) (.var (61 + 7 * l)),
    slotW (1728 + 64 * l) (.var (62 + 7 * l)), slotW (1736 + 64 * l) (.var (63 + 7 * l))]

/-- `forms[l]` at `1888 + 24 l`: capacity `6`, buffer, length `6`. -/
def formsW (l : Nat) : List Write :=
  [slotW (1888 + 24 * l) (.lit 6), slotW (1896 + 24 * l) (.var (78 + l)), slotW (1904 + 24 * l) (.lit 6)]

/-- The words that hold across the loop. -/
def loopW : List Write :=
  [slotW 56 (.var 31), slotW 208 (.var 32), slotW 240 (.var 33), slotW 248 (.var 34), slotW 256 (.var 35),
    slotW 264 (.var 36), slotW 592 (.var 37), slotW 600 (.var 38), slotW 728 (.var 39), slotW 1096 (.var 40),
    slotW 1104 (.var 41), slotW 1288 (.ptr 1 0), slotW 1392 (.var 54), slotW 1400 (.var 55),
    slotW 1408 (.var 56)] ++
  layW 0 ++ layW 1 ++ layW 2 ++ sideW 0 ++ sideW 1 ++ sideW 2 ++ formsW 0 ++ formsW 1 ++ formsW 2

/-- The frame below the pushes, where the function writes: offsets `0` to `2416` of region 0. -/
def dirtyD : List (Nat × Nat × Nat) := [(0, 0, 2416)]

/-- **The sides loop's head** (4805) at side `s`; `__rust_alloc` (4915) returns to 4916. -/
def cD (s : Nat) : Cut2 :=
  { c0 with
    i := 4805
    regs := [(.rsp, .ptr 0 8)]
    words := gotWords 1 gotSyms ++ pushW ++ argsW ++ loopW ++ [slotW 224 (.lit (64 * s)), slotW 1088 (.lit s)]
    dirty := dirtyD
    ret := 4916 }

end

end ProverAsm.Bus.X64.Balance
