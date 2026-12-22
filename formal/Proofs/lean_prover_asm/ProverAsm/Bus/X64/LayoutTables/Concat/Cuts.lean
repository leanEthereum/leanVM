module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Bus.X64.LayoutTables.ContractForm
public meta import ProverAsm.Bus.X64.LayoutTables.ContractForm
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormConcat
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormConcat

/-!
# `[a, b].concat()`'s cuts

`<[Vec<Form>] as Concat<Form>>::concat` of the pinned assembly (`ProverX64V3Clmul.Verifier.LayoutFormConcat.code`):
the total length `a.len + b.len` (a capacity overflow ends at `capacity_overflow`), `malloc(24 · total)` through
the GOT unless the total is `0` (the buffer `8`), a null block ending at `handle_error`; the `Vec` built at
`0(%rsp)`, then `spec_extend(&vec, a)` and `spec_extend(&vec, b)` (a loop of two turns over the slice at RSI, its
counter `RAX`, `0` then `24`, kept in R12 across the call), and the `Vec` copied to RDI.

The frame (region 0) is the four pushes, 24 bytes of locals and the callee's return slot: 64 bytes below the
return address; the `Vec` is at the frame's offset 8. Region 1 is the result's 24 bytes at RDI, region 2 the two
`Vec<Form>`s at RSI (48 bytes, read-only: the code reads them only), region 3 `malloc`'s GOT slot (read-only).

The cuts, with their directives:

- `entry` (0); `capacity_overflow` returns to 12;
- `tot` (12): R12 the total (ghost 21); `malloc` returns to 21;
- `post` (21): RAX `malloc`'s result (ghost 22); `handle_error` returns to 26;
- `vec` (29): R12 the capacity (ghost 21), RAX the buffer (ghost 22); `spec_extend` returns to 46;
- `ext1`, `ext2` (46): after the first and the second `spec_extend`, R12 `24` and `48`.

Ghosts: 4, 5 the entry's RSI, RDI; 17 the frame's base; 18 the GOT slot's address.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Concat

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFormConcat

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat := [12, 21, 29, 46]

/-- The entry: the frame, the result, the two vectors (read-only), `malloc`'s GOT slot (read-only). -/
def entry : Cut2 := Cut2.entry 64 [(5, 24), (4, 48)] (gotLabs ["malloc"]) (gotWords 2 ["malloc"]) 12 [2, 3]

/-- The regions of every cut. -/
def rs0 : List (Nat × Nat) := [(17, 72), (5, 24), (4, 48), (18, 8)]

/-- The pushed callee-saved registers and the return address, in the frame; the GOT slot's word. -/
def pushW : List Write :=
  [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 15⟩, ⟨0, 48, 8, .var 14⟩, ⟨0, 40, 8, .var 12⟩, ⟨0, 32, 8, .var 1⟩] ++
    gotWords 2 ["malloc"]

/-- The label regions of every cut. -/
def labs : List (Label × Nat) := [(gotLabel "malloc", 3)]

/-- The registers every cut keeps: RSP, and the callee-saved RBP and R13. -/
def keepR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 7), (.r13, .var 13)]

/-- After the overflow test: RDI, RSI the result and the vectors, R12 the total (ghost 21). -/
def tot : Cut2 where
  i := 12
  rs := rs0
  regs := keepR ++ [(.rbx, .var 1), (.r14, .var 14), (.r15, .var 15), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0),
    (.r12, .var 21)]
  words := pushW
  dirty := [(0, 0, 64)]
  labels := labs
  ro := [2, 3]
  ret := 21

/-- After `malloc`: RAX its result (ghost 22). -/
def post : Cut2 where
  i := 21
  rs := rs0
  regs := keepR ++ [(.rbx, .ptr 1 0), (.r14, .ptr 2 0), (.r12, .var 21), (.rax, .var 22)]
  words := pushW
  dirty := [(0, 0, 64)]
  labels := labs
  ro := [2, 3]
  ret := 26

/-- The buffer: R12 its capacity (ghost 21), RAX its pointer (ghost 22). -/
def vec : Cut2 where
  i := 29
  rs := rs0
  regs := keepR ++ [(.rbx, .ptr 1 0), (.r14, .ptr 2 0), (.r12, .var 21), (.rax, .var 22)]
  words := pushW
  dirty := [(0, 0, 64)]
  labels := labs
  ro := [2, 3]
  ret := 46

/-- After a `spec_extend`, R12 the next vector's offset `o`. -/
def ext (o : Nat) : Cut2 where
  i := 46
  rs := rs0
  regs := keepR ++ [(.rbx, .ptr 1 0), (.r14, .ptr 2 0), (.r15, .ptr 0 8), (.r12, .lit o)]
  words := pushW
  dirty := [(0, 0, 64)]
  labels := labs
  ro := [2, 3]
  ret := 46

end

end ProverAsm.Bus.X64.LayoutTables.Concat
