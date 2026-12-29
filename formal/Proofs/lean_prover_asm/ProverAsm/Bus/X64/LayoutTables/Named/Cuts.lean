module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.TablesClosure1
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.TablesClosure1

/-!
# `named`'s cuts

`tables`' closure `named` (`|columns| columns.iter().map(|name| name.to_string()).collect()`) of the pinned
assembly (`ProverX64V3Clmul.Verifier.TablesClosure1.code`, 103 directives): `malloc(24 · n)` through the GOT for
the `Vec<String>`'s buffer, then a loop over the names (R14 the index `i`, R12 name `i`'s length word, RBX the
slot's length word): a negative length ends at `raw_vec::handle_error`; an empty name gets the dangling pointer
`1`; otherwise `malloc(len)` through `callq *%rax` (RAX holds `malloc`'s GOT word) and `memcpy` through the GOT.
The slot gets the capacity, the pointer and the length; the loop ends when `i + 1` is `n` (`8(%rsp)`), and the
`Vec`'s words go to the result (`16(%rsp)`).

The frame (region 0) is the six pushes, 24 bytes of locals and the callee's return slot: 80 bytes below the
return address, so the body's RSP is the frame's offset 8: `n` at 16, the result's address at 24 and the buffer,
while a name's bytes are copied, at 8. Region 1 is the result's 24 bytes (RDI), regions 2 and 3 the GOT slots of
`malloc` and `memcpy` (read-only). In the loop, region 4 is name `i`'s `&str` (16 bytes at ghost 21, read-only)
and region 5 its slot in the buffer (24 bytes at ghost 22, born); R12 and RBX point 8 and 16 bytes into them
(`aliases`).

The cuts, with their directives:

- `entry` (0): `malloc(24 · n)` returns to `pm`;
- `pm` (15): RAX `malloc`'s result (ghost 20); `handle_error` returns to 71;
- `lh` (23): the loop's head at name `i`; `handle_error` (a negative length) returns to 77;
- `lp` (28): a positive length (ghost 24); `malloc(len)` returns to `lk`;
- `lk` (32): RAX its result (25), R13 the name's bytes (26), the buffer at `0(%rsp)`; `handle_error` returns
  to 77;
- `lq` (34): a nonnull result; `memcpy` returns to `lc`;
- `lc` (39): the name's bytes copied, R15 the copy.

Ghosts: 3, 4, 5 the entry's RDX (`n`), RSI (the names), RDI (the result); 17 the frame; 18, 19 the GOT slots;
20 the buffer; 21 name `i`'s `&str`; 22 its slot; 23 `i`; 24 the name's length; 25 its copy; 26 its bytes.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Named

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.TablesClosure1

set_option Elab.async false

@[expose] public section

/-- The code's jump table (`jumpTable code`), as a literal. -/
def jt : List (Nat × Nat) :=
  [(16, 67), (26, 74), (27, 43), (33, 71), (42, 45), (53, 23), (81, 87), (91, 97), (96, 82), (99, 93), (102, 93)]

/-- The cuts' directives. -/
def cuts : List Nat := [15, 23, 28, 32, 34, 39]

/-- The GOT slots. -/
def syms : List Label := ["malloc", "memcpy"]

/-- The entry: the frame, the result (RDI, 24 bytes), the GOT slots; `malloc(24 · n)` returns to 15. -/
def entry : Cut2 := Cut2.entryGot 80 [(5, 24)] syms 15

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 80, 8, .var 16⟩, ⟨0, 72, 8, .var 7⟩, ⟨0, 64, 8, .var 15⟩, ⟨0, 56, 8, .var 14⟩,
    ⟨0, 48, 8, .var 13⟩, ⟨0, 40, 8, .var 12⟩, ⟨0, 32, 8, .var 1⟩]

/-- The GOT slots' words, the locals `n` (`8(%rsp)`) and the result's address (`16(%rsp)`). -/
def baseW : List Write :=
  pushW ++ [⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "memcpy"⟩, ⟨0, 16, 8, .var 3⟩, ⟨0, 24, 8, .ptr 1 0⟩]

/-- The regions of every cut: the frame, the result, the GOT slots. -/
def rs0 : List (Nat × Nat) := [(17, 88), (5, 24), (18, 8), (19, 8)]

/-- The GOT slots' label regions. -/
def labs : List (Label × Nat) := [(gotLabel "malloc", 2), (gotLabel "memcpy", 3)]

/-- After `malloc(24 · n)`: RAX its result (20), R12 the names; `handle_error` returns to 71. -/
def pm : Cut2 where
  i := 15
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.r12, .var 4)]
  words := baseW
  dirty := [(0, 0, 80)]
  labels := labs
  ro := [2, 3]
  ret := 71

/-- R12: 8 bytes into name `i`'s `&str` (its length). -/
def nameR : Sym := .bin .add .W64 (.var 21) (.lit 8)

/-- RBX: 16 bytes into name `i`'s slot (its length). -/
def slotR : Sym := .bin .add .W64 (.var 22) (.lit 16)

/-- A loop cut at directive `i`: the name's `&str` (region 4) and its slot (region 5); R12 and RBX, R14 the index;
the registers `regs` and the words `words` past `baseW`; the walks' calls return to `ret`. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat) : Cut2 where
  i := i
  rs := rs0 ++ [(21, 16), (22, 24)]
  regs := [(.rsp, .ptr 0 8), (.r12, nameR), (.rbx, slotR), (.r14, .var 23)] ++ regs
  words := baseW ++ words
  aliases := [(.var 21, 4, 0), (nameR, 4, 8), (.var 22, 5, 0), (slotR, 5, 16)]
  dirty := [(0, 0, 80), (5, 0, 24)]
  born := [5]
  labels := labs
  ro := [2, 3, 4]
  ret := ret

/-- The loop's head at name `i`: R13 the buffer, RAX `malloc`'s GOT word; `handle_error` returns to 77. -/
def lh : Cut2 := mk 23 [(.r13, .var 20), (.rax, .label "malloc")] [] 77

/-- A positive length (24) in RBP; `malloc(len)` returns to 32. -/
def lp : Cut2 := mk 28 [(.r13, .var 20), (.rax, .label "malloc"), (.rbp, .var 24)] [] 32

/-- The buffer at `0(%rsp)`. -/
def bufW : List Write := [⟨0, 8, 8, .var 20⟩]

/-- After `malloc(len)`: RAX its result (25), R13 the name's bytes (26); `handle_error` returns to 77. -/
def lk : Cut2 := mk 32 [(.rbp, .var 24), (.rax, .var 25), (.r13, .var 26)] bufW 77

/-- A nonnull result; `memcpy` returns to 39. -/
def lq : Cut2 := mk 34 [(.rbp, .var 24), (.rax, .var 25), (.r13, .var 26)] bufW 39

/-- After `memcpy`: R15 the copy (25). -/
def lc : Cut2 := mk 39 [(.rbp, .var 24), (.r15, .var 25)] bufW 0

end

end ProverAsm.Bus.X64.LayoutTables.Named
