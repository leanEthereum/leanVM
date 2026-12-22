module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderFinish
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressProgress

/-!
# `MerkleBuilder::finish`'s cuts and `drop_in_place::<Progress>`'s

`finish` (`ProverX64V3Clmul.Commit.MerkleBuilderFinish.code`) panics unless the block flags are
initialized (the `Once` word at `304`) and every flag byte is set (the loop at `.LMerkleBuilderFinish_2`);
then it shrinks the nodes' `Vec` to its length (`realloc` through the GOT when the capacity exceeds
it), writes the `CutTree` (capacity, pointer, length, cut, leaf count) at RDI, and tail-calls
`drop_in_place::<Progress>` on the builder's `progress` (offset 272).

`drop_in_place::<Progress>` (`ProverX64V3Clmul.Commit.MerkleProgressProgress.code`) frees the flags'
buffer, each level's counters (the loop at `.LMerkleProgressProgress_8`, `free` through the GOT slot it
loads into R12, `callq *%r12`) and tail-calls `free` on the outer box.

`finish`'s frame (region 0) is the seven pushes and the callee's return slot, 64 bytes below the return
address; the last push's slot `(%rsp)` keeps RBX, the `progress` pointer. Region 1 is the result's 40 bytes at RDI, region 2 the
builder's 328 at RSI, region 3 `realloc`'s GOT slot.

- `entry` (0);
- `fH` (18): the flags' loop head, RAX the flags' buffer (ghost 19), RCX their count (20), RDX the
  index (21);
- `fL` (21): the flag byte at RAX + RDX (region 4, read-only, ghost 22);
- `fRv` (46): after `realloc`, RAX its result (23), RBX the length (24), R15 its bytes (25), R12 the
  old buffer (26), R13 the cut (27), RBP the leaf count (28).

`drop`'s frame (region 0) is the five pushes and the callee's return slot, 48 bytes; region 1 the `Progress`'s first 36 bytes at RDI (the words it reads),
region 2 `free`'s GOT slot.

- `dEntry` (0);
- `dA` (17): after the flags' buffer;
- `dH` (30): the loop's head, the level's entry (region 3, ghost 19) at R15 − 8, RBX the outer box
  (20), R14 the entries left (21);
- `dC` (35): after `free` of a level's counters.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-! ## `finish` -/

/-- The entry: the frame, the result (RDI, 40 bytes), the builder (RSI, 328 bytes), `realloc`'s GOT
slot; a panic returns to 30. -/
def entry : Cut2 := Cut2.entryGot 64 [(5, 40), (4, 328)] ["realloc"] 30

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 48, 8, .var 15⟩, ⟨0, 40, 8, .var 14⟩,
    ⟨0, 32, 8, .var 13⟩, ⟨0, 24, 8, .var 12⟩, ⟨0, 16, 8, .var 1⟩]

/-- `realloc`'s GOT slot (region 3) and its word. -/
def gotW : List Write := [⟨3, 0, 8, .label "realloc"⟩]

/-- The regions of the loop: the frame, the result, the builder, `realloc`'s slot. -/
def rsH : List (Nat × Nat) := [(17, 72), (5, 40), (4, 328), (18, 8)]

/-- The loop's registers. -/
def regsH : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r15, .ptr 2 0), (.rbx, .ptr 2 272), (.r14, .ptr 1 0), (.rax, .var 19),
    (.rcx, .var 20), (.rdx, .var 21), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13)]

/-- The flags' loop head; `realloc` returns to 46. -/
def fH : Cut2 where
  i := 18
  rs := rsH
  regs := regsH
  words := pushW ++ gotW
  dirty := [(0, 0, 64)]
  labels := [(gotLabel "realloc", 3)]
  ro := [3]
  ret := 46

/-- A flag byte (region 4, ghost 22, at RAX + RDX); a panic returns to 30. -/
def fL : Cut2 where
  i := 21
  rs := rsH ++ [(22, 1)]
  regs := regsH
  words := pushW ++ gotW
  dirty := [(0, 0, 64)]
  labels := [(gotLabel "realloc", 3)]
  ro := [3, 4]
  aliases := [(.bin .add .W64 (.var 19) (.var 21), 4, 0)]
  ret := 30

/-- After `realloc`; `handle_error` returns to 51. -/
def fRv : Cut2 where
  i := 46
  rs := [(17, 72), (5, 40), (4, 328)]
  regs := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rax, .var 23), (.rbx, .var 24), (.r15, .var 25),
    (.r12, .var 26), (.r13, .var 27), (.rbp, .var 28)]
  words := pushW ++ [⟨0, 8, 8, .ptr 2 272⟩]
  dirty := [(0, 0, 64)]
  ret := 51

/-- `finish`'s cuts' directives. -/
def cuts : List Nat := [18, 21, 46]

/-! ## `drop_in_place::<Progress>` -/

/-- The entry: the frame, the `Progress` (RDI, 36 bytes: the words it reads), `free`'s GOT slot; `free` returns to 17,
a panic to 18. -/
def dEntry : Cut2 := Cut2.entryGot 48 [(5, 36)] ["free"] 17

/-- The pushed callee-saved registers and the return address. -/
def dPushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 15⟩, ⟨0, 32, 8, .var 14⟩, ⟨0, 24, 8, .var 12⟩,
    ⟨0, 16, 8, .var 1⟩]

/-- `free`'s GOT slot (region 2) and its word. -/
def dGotW : List Write := [⟨2, 0, 8, .label "free"⟩]

/-- After the flags' buffer. -/
def dA : Cut2 where
  i := 17
  rs := [(17, 56), (5, 36), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rbp, .var 7), (.r13, .var 13)]
  words := dPushW ++ dGotW
  dirty := [(0, 0, 48)]
  labels := [(gotLabel "free", 2)]
  ro := [2]

/-- The levels' loop head: the level's entry (region 3, ghost 19); `free` returns to 35. -/
def dH : Cut2 where
  i := 30
  rs := [(17, 56), (5, 36), (18, 8), (19, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20), (.r15, .ptr 3 8), (.r14, .var 21),
    (.r12, .label "free"), (.rbp, .var 7), (.r13, .var 13)]
  words := dPushW ++ dGotW
  dirty := [(0, 0, 48)]
  labels := [(gotLabel "free", 2)]
  ro := [2, 3]
  ret := 35

/-- After `free` of a level's counters. -/
def dC : Cut2 where
  i := 35
  rs := [(17, 56), (5, 36), (18, 8), (19, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20), (.r15, .ptr 3 8), (.r14, .var 21),
    (.r12, .label "free"), (.rbp, .var 7), (.r13, .var 13)]
  words := dPushW ++ dGotW
  dirty := [(0, 0, 48)]
  labels := [(gotLabel "free", 2)]
  ro := [2, 3]

/-- `drop`'s cuts' directives. -/
def dCuts : List Nat := [17, 30, 35, 51]

end

end ProverAsm.Commit.X64.Finish
