module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Bus.X64.LayoutTables.ContractForm
public meta import ProverAsm.Bus.X64.LayoutTables.ContractForm
public import Bridge.ProverX64V3Clmul.Code.Verifier.AddAdd
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.AddAdd

/-!
# `<Form as Add>::add`'s cuts

`<verifier::layout::Form as Add>::add` of the pinned assembly (`ProverX64V3Clmul.Verifier.AddAdd.code`):
`add_scaled(&self, &other)`, `self` moved to RDI, then `other` consumed as `BTreeMap`'s `IntoIter` (built on the
frame) drops it: `dying_next` until it hands out none, each key's buffer freed after its entry.

The frame (region 0) is the three pushes, 96 bytes of locals and the callee's return slot: 128 bytes below the
return address, so the body's RSP is the frame's offset 8: the iterator at offsets 8 to 80, `dying_next`'s result
(a handle) at 80 to 104.

The cuts, with their directives:

- `entry` (0): region 1 `other` (RDX, read-only), region 2 `free`'s GOT slot; `add_scaled` returns to `post`;
- `post` (11): regions 3 the result (RDI) and 4 `self` (RSI), born (`add_scaled` wrote `self`);
- `lp` (40): the loop, `dying_next(&handle, &iter)`, returning to `nx` (43);
- `key` (48): the handle's node (ghost 19), three times its index (21), the entry's key (region 1, ghost 22, born
  read-only: tree memory); `free` of its buffer returns to `fa` (54), which jumps back to `lp`.

Ghosts: 3, 4, 5 the entry's RDX, RSI, RDI; 17 the frame; 18 the GOT slot.
-/

namespace ProverAsm.Bus.X64.LayoutTables.FormAdd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.AddAdd

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat := [11, 40, 43, 48, 54]

/-- The entry: the frame, `other` (read-only), `free`'s GOT slot (read-only). -/
def entry : Cut2 := Cut2.entry 128 [(3, 24)] (gotLabs ["free"]) (gotWords 1 ["free"]) 11 [1, 2]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 128, 8, .var 16⟩, ⟨0, 120, 8, .var 15⟩, ⟨0, 112, 8, .var 14⟩, ⟨0, 104, 8, .var 1⟩]

/-- The registers every cut keeps: RSP, and the callee-saved RBP, R12 and R13. -/
def keepR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13)]

/-- After `add_scaled`: RBX `self` (region 4), R14 `other` (region 1), R15 the result (region 3). -/
def post : Cut2 where
  i := 11
  rs := [(17, 136), (3, 24), (18, 8), (5, 24), (4, 24)]
  regs := keepR ++ [(.rbx, .ptr 4 0), (.r14, .ptr 1 0), (.r15, .ptr 3 0)]
  words := pushW ++ gotWords 1 ["free"]
  dirty := [(0, 0, 128), (3, 0, 24), (4, 0, 24)]
  born := [3, 4]
  labels := gotLabs ["free"] |>.mapIdx fun j q => (q.1, 2 + j)
  ro := [1, 2]

/-- The loop's registers: RBX the handle (offset 80), R14 the iterator (offset 8), R15 `free`. -/
def loopR : List (Reg64 × Sym) := keepR ++ [(.rbx, .ptr 0 80), (.r14, .ptr 0 8), (.r15, .label "free")]

/-- A loop cut at `i`: the frame only. -/
def mk (i : Nat) (ret : Nat := 0) : Cut2 where
  i := i
  rs := [(17, 136)]
  regs := loopR
  words := pushW
  dirty := [(0, 0, 128)]
  ret := ret

/-- `dying_next(&handle, &iter)`, returning to `nx`. -/
def lp : Cut2 := mk 40 43

/-- After `dying_next`. -/
def nx : Cut2 := mk 43

/-- After `free` of a key's buffer. -/
def fa : Cut2 := mk 54

/-- A key's address as the code computes it, less 8: the node (19) plus `8 · (3 · idx)` (21). -/
def keyAt : Sym := mkAdd64 (.var 19) (mkBin .mul .W64 (.var 21) (.lit 8))

/-- The key: its node (19, RAX), `3 · idx` (21, RCX), its 24 bytes (region 1, base ghost 22), read-only and born
(tree memory); the aliases of `8(%rax,%rcx,8)` and, after `leaq (%rax,%rcx,8), %rax; addq $8, %rax`, of `8(%rax)`. -/
def key : Cut2 where
  i := 48
  rs := [(17, 136), (22, 24)]
  regs := loopR ++ [(.rax, .var 19), (.rcx, .var 21)]
  words := pushW
  dirty := [(0, 0, 128)]
  born := [1]
  ro := [1]
  aliases := [(keyAt, 1, -8), (.bin .add .W64 (.lit 8) keyAt, 1, 0)]
  ret := 54

end

end ProverAsm.Bus.X64.LayoutTables.FormAdd
