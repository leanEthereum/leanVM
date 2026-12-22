module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Bus.X64.LayoutTables.ContractFlushes
public meta import ProverAsm.Bus.X64.LayoutTables.ContractFlushes
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormSpecExtend
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormSpecExtend

/-!
# `spec_extend`'s cuts

`<Vec<Form> as SpecExtend<&Form, slice::Iter<Form>>>::spec_extend(vec, start, end)` of the pinned assembly
(`LayoutFormSpecExtend.code`, 90 directives): `n = (end - start) / 24` (by `(end - start) >> 3` times the inverse
of `3`); when fewer than `n` elements are free, `do_reserve_and_handle(&vec.buf, len, n)` with the size `24` in
RCX; then for each of the `n` forms, its clone at the pointer plus `24 · (len + i)`: an empty form (length `0`)
gives the root `0` and length `0`; a nonempty one `clone_subtree(16(%rsp), root, height)` (a root `0` ends at
`unwrap_failed`), its 24 bytes copied; at the end the length `len + n`. The landing pads
(`.LLayoutFormSpecExtend_12` on) are reached only by unwinding, which no walk takes.

The frame (region 0) is the six pushes, 40 bytes of locals and the callees' return slot: 96 bytes below the return
address; the `Vec`'s address is at the frame's offset 16, `clone_subtree`'s result at 24. Region 1 is the `Vec`'s
24 bytes (RDI). In the loop, region 2 is the source form `i` (24 bytes at `start + 24 i`) and region 3 its clone's
slot (24 bytes at `ptr + 24 (len + i)`, born): their addresses are the sums the code computes, `start` (ghost 4)
plus `24 i` (ghost 31), and `ptr + 24 len` (ghost 32) plus `24 i` (`aliases`).

The cuts, with their directives:

- `entry` (0); `do_reserve_and_handle` returns to 63;
- `head` (42): before form `i`, R12 the forms left (ghost 34), R14 the length so far (ghost 33);
  `clone_subtree` returns to 51;
- `cl` (51): after `clone_subtree`, its result's words (ghosts 36, 37, 38) at the frame's offset 24;
- `uw` (52, `.LLayoutFormSpecExtend_7`): a nonempty form with a root `0`, which no tree has; `callq unwrap_failed`
  (54), which is `-> !`: its return address is 55, the `ud2` after the call, never reached; the step from `uw` ends
  in that call's stop leaf (`uw_step`);
- `res` (63): after `do_reserve_and_handle`, R12 the count `n` (ghost 34);
- `done` (69): R14 the final length (ghost 33).

Ghosts: 3, 4, 5 the entry's RDX (`end`), RSI (`start`), RDI (`vec`); 30 and 35 the slots' bases.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFormSpecExtend

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat := [42, 51, 52, 63, 69]

/-- The entry: the frame, the `Vec` (RDI, 24 bytes); `do_reserve_and_handle` returns to 63. -/
def entry : Cut2 := Cut2.entry 96 [(5, 24)] [] [] 63

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 96, 8, .var 16⟩, ⟨0, 88, 8, .var 7⟩, ⟨0, 80, 8, .var 15⟩, ⟨0, 72, 8, .var 14⟩, ⟨0, 64, 8, .var 13⟩,
    ⟨0, 56, 8, .var 12⟩, ⟨0, 48, 8, .var 1⟩]

/-- The frame's words every cut has: the pushes, the `Vec`'s address at offset 16. -/
def frameW : List Write := pushW ++ [⟨0, 16, 8, .ptr 1 0⟩]

/-- The source form's address, `start + 24 i`, as the code computes it. -/
def srcAt : Sym := mkAdd64 (.var 4) (.var 31)

/-- The slot's address, `ptr + 24 len + 24 i`, as the code computes it. -/
def dstAt : Sym := mkAdd64 (.var 32) (.var 31)

/-- The loop's registers: the source (R15), the offset `24 i` (RBX), the slots' start (RBP), the length (R14),
the forms left (R12), `clone_subtree`'s result (R13). -/
def loopR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r15, .var 4), (.rbx, .var 31), (.rbp, .var 32), (.r14, .var 33), (.r12, .var 34),
    (.r13, .ptr 0 24)]

/-- The loop's regions: the frame, the `Vec`, the source form `i` (read-only), its clone's slot (born). -/
def loopRs : List (Nat × Nat) := [(17, 104), (5, 24), (30, 24), (35, 24)]

/-- A cut in the loop. -/
def loopCut (pc ret : Nat) (words : List Write) : Cut2 where
  i := pc
  rs := loopRs
  regs := loopR
  words := frameW ++ words
  dirty := [(0, 0, 96), (1, 0, 24), (3, 0, 24)]
  born := [3]
  ro := [2]
  aliases := [(srcAt, 2, 0), (dstAt, 3, 0)]
  ret := ret

/-- Before form `i`; `clone_subtree` returns to 51. -/
def head : Cut2 := loopCut 42 51 []

/-- After `clone_subtree`: its result's words at the frame's offset 24. -/
def cl : Cut2 := loopCut 51 0 [⟨0, 24, 8, .var 36⟩, ⟨0, 32, 8, .var 37⟩, ⟨0, 40, 8, .var 38⟩]

/-- A nonempty form with a root `0` (`.LLayoutFormSpecExtend_7`, 52); its leaf calls `unwrap_failed` (`-> !`, a
stop entry) at 54, whose return address is the unreachable `ud2` at 55. -/
def uw : Cut2 := loopCut 52 55 []

/-- After `do_reserve_and_handle`: the `Vec` (R13), the source's end (RBX), its start (R15), the count (R12). -/
def res : Cut2 where
  i := 63
  rs := [(17, 104), (5, 24)]
  regs := [(.rsp, .ptr 0 8), (.r13, .ptr 1 0), (.rbx, .var 3), (.r15, .var 4), (.r12, .var 34)]
  words := pushW
  dirty := [(0, 0, 96), (1, 0, 24)]

/-- At the end: the length (R14). -/
def done : Cut2 where
  i := 69
  rs := [(17, 104), (5, 24)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 33)]
  words := frameW
  dirty := [(0, 0, 96), (1, 0, 24)]

end

end ProverAsm.Bus.X64.LayoutTables.Extend
