module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Bus.X64.LayoutTables.Term.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Term.Cuts
public import ProverAsm.Bus.X64.LayoutTables.ContractFlushes
public meta import ProverAsm.Bus.X64.LayoutTables.ContractFlushes
public import Bridge.ProverX64V3Clmul.Code.Verifier.CountedClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.CountedClosure0

/-!
# `Flushes::counted`'s closure's cuts

`side(counter)` of the pinned assembly (`CountedClosure0.code`, 93 directives): the counter's 24 bytes copied to
the frame; the table of the three slices `[prefix (2 forms), &[counter] (1), suffix (n)]` on the frame;
`malloc(24·(n+3))` through the GOT for the result's buffer (an `n + 3` past `isize::MAX / 24` or a null block
ends at `raw_vec::handle_error`); for each slice `spec_extend(&vec, start, end)`; the `Vec` copied to RDI; the
counter's copy dropped (`drop_glue::<[Form]>(copy, 1)`). The landing pads (`.LCountedClosure0_11` on) are
reached only by unwinding, which no walk takes.

The frame (region 0) is the three pushes, 112 bytes of locals and the callees' return slot: 144 bytes below the
return address. The result's `Vec` is at the frame's offset 16, the counter's copy at 40, the table at 72 (each
slice's pointer and length, 16 bytes apart). Region 1 is the result's 24 bytes (RDI), region 2 the closure's
(RSI: `prefix`, `suffix`'s pointer and length), region 3 the counter's (RDX), region 4 `malloc`'s GOT slot.

The loop's index (RAX, the table's offset) is a literal at each cut, one cut per pass: `head j` (51) before
pass `j` (`j = 3` the exit), `ret j` (61) after `spec_extend`'s call of pass `j`.

The cuts, with their directives:

- `entry` (0); an `n + 3` too large ends at `handle_error`, which returns to 28;
- `chk` (29): RSI the size `24·(n+3)`, R14 the capacity `n + 3`; `malloc` returns to 36;
- `post` (36): RAX `malloc`'s result (ghost 27); `handle_error` returns to 28;
- `head j` (51): the table, the counter's copy; `spec_extend` returns to 61, `drop_glue` to 71;
- `ret j` (61): R15 the next index;
- `retD` (71): after `drop_glue`, the result written.

Ghosts: 3, 4, 5 the entry's RDX, RSI, RDI; 18 the GOT slot's address; 21, 22, 23 the closure's words
(`prefix`, `suffix`'s pointer and length); 24, 25, 26 the counter's words.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Counted

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus
open ProverX64V3Clmul.Verifier.CountedClosure0 ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat := [29, 36, 51, 61, 71]

/-- The label regions: `malloc`'s GOT slot. -/
def labs : List (Label × Nat) := gotLabs ["malloc"]

/-- The GOT slot's word. -/
def labW : List Write := gotWords 3 ["malloc"]

/-- The counter's copy (the frame's offset 40) is 16-byte aligned, for its `vmovaps`. -/
def copyAligned : List (Sym × Nat) := alignAt [40]

/-- The entry: the frame, the result (RDI), the closure (RSI), the counter (RDX), the GOT slot; `handle_error`
returns to 28. -/
def entry : Cut2 := Cut2.entry 144 [(5, 24), (4, 24), (3, 24)] labs labW 28 [2, 3, 4] copyAligned

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 144, 8, .var 16⟩, ⟨0, 136, 8, .var 15⟩, ⟨0, 128, 8, .var 14⟩, ⟨0, 120, 8, .var 1⟩]

/-- The label regions of every cut after the entry. -/
def labsAt : List (Label × Nat) := [(gotLabel "malloc", 4)]

/-- The regions of every cut. -/
def rs0 : List (Nat × Nat) := [(17, 152), (5, 24), (4, 24), (3, 24), (18, 8)]

/-- The slices' table at the frame's offset 72: `prefix` and `2`, the counter's copy and `1`, `suffix` and its
length. -/
def tableW : List Write :=
  [⟨0, 72, 8, .var 21⟩, ⟨0, 80, 8, .lit 2⟩, ⟨0, 88, 8, .ptr 0 40⟩, ⟨0, 96, 8, .lit 1⟩, ⟨0, 104, 8, .var 22⟩,
    ⟨0, 112, 8, .var 23⟩]

/-- The counter's copy at the frame's offset 40. -/
def copyW : List Write := [⟨0, 40, 8, .var 24⟩, ⟨0, 48, 8, .var 25⟩, ⟨0, 56, 8, .var 26⟩]

/-- The callee-saved registers the code never writes: RBP, R12, R13. -/
def keptR : List (Reg64 × Sym) := [(.rbp, .var 7), (.r12, .var 12), (.r13, .var 13)]

/-- A cut with the frame's words: the pushes, the GOT slot, the table and the counter's copy; RBP, R12, R13 as at
the entry. -/
def mk (pc ret : Nat) (regs : List (Reg64 × Sym)) (dirty : List (Nat × Nat × Nat) := [(0, 0, 144)]) :
    Cut2 where
  i := pc
  rs := rs0
  regs := regs ++ keptR
  words := pushW ++ labW ++ tableW ++ copyW
  dirty := dirty
  labels := labsAt
  ro := [2, 3, 4]
  ret := ret

/-- The size `malloc` gets, `3·(8n + 24)` for the suffix's length `n` (ghost 23). -/
def sizeG : Sym :=
  .bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (.var 23) (.lit 8)) (.lit 24))
    (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.var 23) (.lit 8)) (.lit 24)) (.lit 2))

/-- The capacity, `n + 3`. -/
def capG : Sym := .bin .add .W64 (.lit 3) (.var 23)

/-- After the capacity's check: RSI the size, R14 the capacity; `malloc` returns to 36. -/
def chk : Cut2 := mk 29 36 [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, sizeG), (.r14, capG)]

/-- After `malloc`: RAX its result (ghost 27), R14 the capacity; `handle_error` returns to 28. -/
def post : Cut2 := mk 36 28 [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, capG), (.rax, .var 27)]

/-- The registers of the loop: the result (RBX), the `Vec` (R14). -/
def loopR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 0 16)]

/-- Before pass `j` (`j = 3`: after the last), RAX the table's offset `16 j`; `spec_extend` returns to 61,
`drop_glue` to 71. -/
def head (j : Nat) : Cut2 := mk 51 (if j < 3 then 61 else 71) (loopR ++ [(.rax, .lit (16 * j))])

/-- After pass `j`'s `spec_extend`: R15 the next offset. -/
def ret (j : Nat) : Cut2 := mk 61 0 (loopR ++ [(.r15, .lit (16 * j + 16))])

/-- After `drop_glue`: the result written. -/
def retD : Cut2 := mk 71 0 [(.rsp, .ptr 0 8)] [(0, 0, 144), (1, 0, 24)]

end

end ProverAsm.Bus.X64.LayoutTables.Counted
