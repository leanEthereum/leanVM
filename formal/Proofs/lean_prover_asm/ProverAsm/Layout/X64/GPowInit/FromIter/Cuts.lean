module

public import ProverAsm.Bus.X64.Coarsen.Cuts
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKFromIter

/-!
# `g_pow`'s `spec_from_iter`'s cuts

`<Vec<K> as SpecFromIterNested<K, Take<Successors<K, _>>>>::from_iter(out, it)` of the pinned assembly
(`ProverX64V3Clmul.Isa.FieldKFromIter.code`, 150 directives): the first term `x`, then `x · s`, multiplied with
`verifier::field::clmul` and the reduction inlined, one product ahead of the stores: `malloc(32)` through the GOT
for the block, `x` and `x · s` stored, then a loop (`.LFieldKFromIter_6`) that multiplies the term to store by `s`,
grows the `Vec` through `isa`'s `do_reserve_and_handle` when it is full (`.LFieldKFromIter_9` after it), stores the
term at the pointer plus `8 · len` and reduces the product, until `n` terms are stored. A null block ends at
`raw_vec::handle_error`; `n = 0` or a `None` first term (`.LFieldKFromIter_11`) leaves an empty `Vec`.

The frame (region 0) is `coarsen`'s: the six pushes, 40 bytes of locals and the callee's return slot, 96 bytes below
the return address (`ProverAsm.Bus.X64.Coarsen.pushW`). The `Vec` under construction is at `0(%rsp)`, the frame's offset 8: its
capacity, pointer and length at 8, 16 and 24; `24(%rsp)` (offset 32) keeps RDI, `32(%rsp)` (offset 40) the address
of `s`. Region 1 is the result's 24 bytes at RDI; from `a` on, region 2 is `s` (8 bytes, read-only).

The cuts, with their directives:

- `entry` (0): the frame, the result, the iterator (region 2, RSI, 32 bytes), `malloc`'s GOT slot (region 3);
- `a` (17): `s` at region 2 (base ghost 19), `x` (ghost 20) in R13, `n` (21) in R15; `clmul` returns to 21;
- `c1` (21): `s` (22) in R14, `clmul(x, s)` in RAX, RDX (23, 24); `malloc` returns to 25;
- `pm` (25): RAX `malloc`'s result (25); `handle_error` returns to 141;
- `blk` (27): the block, 32 bytes (region 3, born); `clmul` returns to 54;
- `c2` (54): the `Vec` of capacity 4 (29) at the block (28) holding `x`, `x · s`; `clmul(x · s, s)` in RAX, RDX
  (26, 27); `clmul` returns to 98;
- `h` (98), after the loop's product: the term to store (30) in R12, the product (31, 32) in RAX, RDX, the length
  `i` (33) in R14, `-n` (34) in R15, the pointer (35) in RBX, the capacity (36); `do_reserve_and_handle` returns
  to 113;
- `rv` (113): the capacity and pointer after `do_reserve_and_handle` (37, 38);
- `t` (72): the slot at RBX + 8 · R14 (region 3, born, base ghost 39); `clmul` returns to 98.
-/

namespace ProverAsm.Layout.X64.GPowInit.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.FieldKFromIter

set_option Elab.async false

@[expose] public section

/-- The entry: the frame, the result (RDI, 24 bytes), the iterator (RSI, 32 bytes), `malloc`'s GOT slot. -/
def entry : Cut2 := Cut2.entryGot 96 [(5, 24), (4, 32)] ["malloc"]

/-- RDI kept at `24(%rsp)`, the address of `s` at `32(%rsp)`. -/
def rdiW : Write := ⟨0, 32, 8, .ptr 1 0⟩
def psW : Write := ⟨0, 40, 8, .ptr 2 0⟩

/-- `malloc`'s GOT slot (region 3) and its word. -/
def gotW : Write := ⟨3, 0, 8, .label "malloc"⟩

/-- The `Vec` at `0(%rsp)`: its capacity, pointer and length. -/
def vecW (c p l : Sym) : List Write := [⟨0, 8, 8, c⟩, ⟨0, 16, 8, p⟩, ⟨0, 24, 8, l⟩]

/-- The frame, the result and `s`, and with `malloc`'s GOT slot. -/
def rs3 : List (Nat × Nat) := [(17, 104), (5, 24), (19, 8)]
def rs4 : List (Nat × Nat) := rs3 ++ [(18, 8)]

/-- `s` loaded: region 2 at the address read from the iterator. -/
def a : Cut2 where
  i := 17
  rs := rs4
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 2 0), (.r13, .var 20), (.r15, .var 21)]
  words := ProverAsm.Bus.X64.Coarsen.pushW ++ [gotW, rdiW, psW]
  dirty := [(0, 0, 96)]
  labels := [(gotLabel "malloc", 3)]
  ro := [2, 3]
  ret := 21

/-- After `clmul(x, s)`. -/
def c1 : Cut2 where
  i := 21
  rs := rs4
  regs := [(.rsp, .ptr 0 8), (.rax, .var 23), (.rdx, .var 24), (.r13, .var 20), (.r14, .var 22), (.r15, .var 21)]
  words := ProverAsm.Bus.X64.Coarsen.pushW ++ [gotW, rdiW, psW]
  dirty := [(0, 0, 96)]
  labels := [(gotLabel "malloc", 3)]
  ro := [2, 3]
  ret := 25

/-- The registers `pm` and `blk` share: the first product (23, 24), `x`, `s`, `n`. -/
def regsM : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 23), (.r12, .var 24), (.r13, .var 20), (.r14, .var 22), (.r15, .var 21)]

/-- After `malloc`. -/
def pm : Cut2 where
  i := 25
  rs := rs3
  regs := (.rax, .var 25) :: regsM
  words := ProverAsm.Bus.X64.Coarsen.pushW ++ [rdiW, psW]
  dirty := [(0, 0, 96)]
  ro := [2]
  ret := 141

/-- The block `malloc` handed out (region 3, born, 32 bytes). -/
def blk : Cut2 where
  i := 27
  rs := rs3 ++ [(25, 32)]
  regs := (.rax, .ptr 3 0) :: regsM
  words := ProverAsm.Bus.X64.Coarsen.pushW ++ [rdiW, psW]
  dirty := [(0, 0, 96), (3, 0, 32)]
  born := [3]
  ro := [2]
  ret := 54

/-- After `clmul(x · s, s)`: the `Vec` of capacity 4 (29) and length 2 at the block (28). -/
def c2 : Cut2 where
  i := 54
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.rax, .var 26), (.rdx, .var 27), (.rbx, .var 28), (.r14, .var 22), (.r15, .var 21)]
  words := ProverAsm.Bus.X64.Coarsen.pushW ++ [rdiW, psW] ++ vecW (.var 29) (.var 28) (.lit 2)
  dirty := [(0, 0, 96)]
  ro := [2]
  ret := 98

/-- The words of the loop's cuts: the `Vec` of capacity `c` (ghost), pointer `p`, length `i` (33). -/
def loopW (c p : Nat) : List Write := ProverAsm.Bus.X64.Coarsen.pushW ++ [rdiW, psW] ++ vecW (.var c) (.var p) (.var 33)

/-- After the loop's product. -/
def h : Cut2 where
  i := 98
  rs := rs3
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rdx, .var 32), (.r12, .var 30), (.r14, .var 33), (.r15, .var 34),
    (.rbx, .var 35)]
  words := loopW 36 35
  dirty := [(0, 0, 96)]
  ro := [2]
  ret := 113

/-- The registers `rv` and `t` share. -/
def regsL : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, .var 30), (.r13, .var 31), (.rbp, .var 32), (.r14, .var 33), (.r15, .var 34)]

/-- After `do_reserve_and_handle`. -/
def rv : Cut2 where
  i := 113
  rs := rs3
  regs := regsL
  words := loopW 37 38
  dirty := [(0, 0, 96)]
  ro := [2]

/-- The slot's address, RBX + 8 · R14. -/
def slotS : Sym := .bin .add .W64 (.var 35) (.bin .mul .W64 (.var 33) (.lit 8))

/-- The store: the slot (region 3, born, base ghost 39). -/
def t : Cut2 where
  i := 72
  rs := rs3 ++ [(39, 8)]
  regs := (.rbx, .var 35) :: regsL
  words := loopW 36 35
  dirty := [(0, 0, 96), (3, 0, 8)]
  born := [3]
  ro := [2]
  aliases := [(slotS, 3, 0)]
  ret := 98

/-- The cuts' directives. -/
def cuts : List Nat := [17, 27, 72]

end

end ProverAsm.Layout.X64.GPowInit.FromIter
