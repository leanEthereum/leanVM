module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateIntoProof
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateIntoProof

/-!
# `ProverState::into_proof`'s cuts and walks

`into_proof(out, ps)` of the pinned prover (`x86v3clmul`), the ingested code `code`: six pushes and
a 24-byte frame, then two loops. The first appends the openings' bytes, the last opening first, to
the proof's `Vec<u8>` one byte at a time, growing it through `do_reserve_and_handle` when it is
full; the second frees each opening's block through `free`'s GOT slot; a tail jump through the slot
frees the openings' block.

The cuts' regions:

- 0: the frame, `fsz = 80` (the pushes, the 24-byte frame, the return slot of a call) and the
  return address; its words the saved registers, `out` at 24 and `ps` at 16;
- 1: the `ProverState` at RSI (`ps`, 288 bytes), its proof's header at 240;
- 2: the result `out` at RDI (24 bytes);
- 3: `free`'s GOT slot (read-only, a label region);
- 4: the element the cut reads, new at its edges, born (in a block the function owns): an
  opening's 24-byte header (`c3b`, `c12`), a byte of an opening (`c6`), or the proof's byte about
  to be written (`c8`).

The ghosts besides the fixed ones (registers `0..15`, the return address `16`, the frame's base
`17`, the GOT slot `18`): `20` the openings' pointer, `21` RBP (the openings' cursor), `22` R14 (the
byte cursor), `23` R15 (its end, or the free loop's count), `24` R12 (the proof's length), `25` the
byte, `26` the proof's byte's address, `27` an opening's header's address, `28` R12 after `free`, `29` R12 in the free loop.

- `entry` (directive 0) to `c1`;
- `c1` (`.LProverStateIntoProof_1`): the loop's head, to `c3` or `c6`;
- `c3` (`_3`): the next opening, to `c10` (none left) or `c3b`;
- `c3b`: the opening's header read, to `c3` (empty) or `c6`;
- `c6` (`_6`): a byte read, to `c8` or a call of `do_reserve_and_handle`, back at `cr`;
- `cr`: after the growth, to `c8`;
- `c8` (`_8`): the byte written, to `c1`;
- `c10` (`_10`): the proof moved to `out`, to `c12` or the end;
- `c12` (`_12`): an opening's block freed through the slot (back at `c12r`), to `c12` or the end;
- `c12r`: after `free`, to `c12` or the end.

The end returns, or tail-jumps to `free` (`Stop.out "free"`).
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Transcript.ProverStateIntoProof

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- `free`, called through its GOT slot. -/
abbrev freeSym : Label := "free"

/-- The frame's size below the return address. -/
abbrev fsz : Nat := 80

/-- The regions every cut has: the frame, `ps`, `out` and `free`'s slot. -/
def rs0 : List (Nat × Nat) := [(17, fsz + 8), (4, 288), (5, 24), (18, 8)]

/-- The frame's words after the prologue: the saved registers, the return address, `ps`, `out`. -/
def frameWords : List Write :=
  [⟨0, 80, 8, .var 16⟩, ⟨0, 72, 8, .var 7⟩, ⟨0, 64, 8, .var 15⟩, ⟨0, 56, 8, .var 14⟩,
   ⟨0, 48, 8, .var 13⟩, ⟨0, 40, 8, .var 12⟩, ⟨0, 32, 8, .var 1⟩, ⟨0, 24, 8, .ptr 2 0⟩,
   ⟨0, 16, 8, .ptr 1 0⟩, ⟨3, 0, 8, .label freeSym⟩]

/-- `free`'s slot as a label region. -/
def labs0 : List (Label × Nat) := [(gotLabel freeSym, 3)]

/-- The frame written, and the proof's header. -/
def dirty1 : List (Nat × Nat × Nat) := [(0, 0, 80), (1, 240, 264)]

/-- And `out`. -/
def dirty2 : List (Nat × Nat × Nat) := [(0, 0, 80), (1, 240, 264), (2, 0, 24)]

/-- The entry: the frame, `ps` at RSI, `out` at RDI, `free`'s slot. -/
def entry : Cut2 := Cut2.entryGot fsz [(4, 288), (5, 24)] [freeSym]

/-- The loop's head: R13 the openings' pointer, RBP the cursor, R14 and R15 the byte cursor and its
end. -/
def c1 : Cut2 where
  i := 25
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 240), (.r13, .var 20), (.rbp, .var 21), (.r14, .var 22),
    (.r15, .var 23)]
  words := frameWords
  dirty := dirty1
  labels := labs0
  ro := [3]

/-- The next opening: the cursor. -/
def c3 : Cut2 where
  i := 31
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 240), (.r13, .var 20), (.rbp, .var 21)]
  words := frameWords
  dirty := dirty1
  labels := labs0
  ro := [3]

/-- An opening's header: region 4, 24 bytes below the cursor (the alias). -/
def c3b : Cut2 where
  i := 34
  rs := rs0 ++ [(27, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 240), (.r13, .var 20), (.rbp, .var 21)]
  words := frameWords
  aliases := [(.var 21, 4, 24)]
  dirty := dirty1
  born := [4]
  labels := labs0
  ro := [3, 4]

/-- A byte of an opening: region 4 at R14. -/
def c6 : Cut2 where
  i := 40
  rs := rs0 ++ [(22, 1)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 240), (.r13, .var 20), (.rbp, .var 21),
    (.r14, .ptr 4 0), (.r15, .var 23)]
  words := frameWords
  dirty := dirty1
  born := [4]
  labels := labs0
  ro := [3, 4]
  ret := 56

/-- After the growth: R12 the proof's length, the byte at 15 of the frame. -/
def cr : Cut2 where
  i := 56
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 240), (.r13, .var 20), (.rbp, .var 21),
    (.r14, .var 22), (.r15, .var 23), (.r12, .var 24)]
  words := frameWords ++ [⟨0, 15, 1, .var 25⟩]
  dirty := dirty1
  labels := labs0
  ro := [3]

/-- The proof's byte about to be written: region 4, at the proof's pointer plus its length. -/
def c8 : Cut2 where
  i := 19
  rs := rs0 ++ [(26, 1)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 240), (.r13, .var 20), (.rbp, .var 21),
    (.r14, .var 22), (.r15, .var 23), (.r12, .var 24), (.rdx, .var 25)]
  words := frameWords
  aliases := [(.bin .add .W64 (.load 1 248 8) (.var 24), 4, 0)]
  dirty := dirty1
  born := [4]
  labels := labs0
  ro := [3]

/-- The openings appended. -/
def c10 : Cut2 where
  i := 58
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 240)]
  words := frameWords
  dirty := dirty1
  labels := labs0
  ro := [3]

/-- The free loop's head: region 4 the opening's header at R12 - 8 (the alias), R13 `free`, R14 the openings'
pointer, R15 the openings left. -/
def c12 : Cut2 where
  i := 77
  rs := rs0 ++ [(27, 24)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 29), (.r13, .label freeSym), (.r14, .var 20),
    (.r15, .var 23)]
  words := frameWords
  aliases := [(.var 29, 4, 8)]
  dirty := dirty2
  born := [4]
  labels := labs0
  ro := [3, 4]
  ret := 82

/-- After `free`. -/
def c12r : Cut2 where
  i := 82
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.r12, .var 28), (.r13, .label freeSym), (.r14, .var 20),
    (.r15, .var 23)]
  words := frameWords
  dirty := dirty2
  labels := labs0
  ro := [3]

/-- The cuts. -/
def cuts : List Nat := [25, 31, 34, 40, 56, 19, 58, 77, 82]

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk w1 := run code (jumpTable code) cuts c1.i c1.S
sym_walk w3 := run code (jumpTable code) cuts c3.i c3.S
sym_walk w3b := run code (jumpTable code) cuts c3b.i c3b.S
sym_walk w6 := run code (jumpTable code) cuts c6.i c6.S
sym_walk wr := run code (jumpTable code) cuts cr.i cr.S
sym_walk w8 := run code (jumpTable code) cuts c8.i c8.S
sym_walk w10 := run code (jumpTable code) cuts c10.i c10.S
sym_walk w12 := run code (jumpTable code) cuts c12.i c12.S
sym_walk w12r := run code (jumpTable code) cuts c12r.i c12r.S

end

end ProverAsm.Transcript.X64Tier.IntoProof
