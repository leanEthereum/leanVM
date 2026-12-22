module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEDyingNext

/-!
# `dying_next`'s cuts

`IntoIter<Vec<usize>, E>::dying_next` of the pinned assembly
(`ProverX64V3Clmul.Verifier.FieldEDyingNext.code`, 227 directives). The frame (region 0) is the seven
pushes and the callee's return slot, 64 bytes below the return address. Region 1 is the result's 24
bytes (RDI, then RBX), region 2 the iterator's 72 (RSI), region 3 `free`'s GOT slot (read-only).
A cut that reads a node has it as region 4: a node's links (544 bytes), an internal node's first
edge too (552), or a parent's edges (640); or the 8 bytes of an edge (`nr`, `nx 0`).

A load's address must be a region's at the cut, so every load of a node's address read from another
node ends a walk: the descents' loops, unrolled 8 times, have a cut at each of their loads. A node
is a born region: it is outer memory, since `free` takes it. A call of `free` is a cut of its own,
without the node it frees as a region (a callee's footprint is apart from the caller's regions); the
parent the climb goes to next is its region 4, so the cut after the call inherits it.

The cuts, with their directives:

- `entry` (0); `unwrap_failed` returns to 225;
- `ed` (21): the front edge's leaf, its height (21) and index (22);
- `rt` (104): the first leaf, after the descent from the lazy root;
- `rd` (83), `rx j` (93 + j): the descent from the lazy root, the step loop and the loop by 8; the
  node (19), the steps done (21) or left (22), the height (24);
- `cl` (115): the climb, the node (19) and its height (21); `cc` (120): its `free` (through RBP),
  which returns to 121;
- `ca` (121): after `free`, the parent (25, 640 bytes), the edge's index (22);
- `nr` (37), `nx j` (138 + j): the descent to the next leaf edge, from the edge after the entry's
  key (26: its address, 8 bytes; then a node, 19), the steps done (27) or left (29), the steps
  (28); the entry's node (25), height (21) and index (22);
- `z` (59), `zl` (66), `za` (67), `zc` (177): the climb that frees the front's path, at the end;
  `free` returns to 67 (through R15, below the root) and to 178 (through the GOT, the root);
- `zf` (178): the result none;
- `zd` (166), `zx j` (206 + j): the descent from the lazy root at the end, as `rd` and `rx`.

`218` (`free` then `unwrap_failed`, past the root) ends the climb's walk; no proof reaches it. The
length's new value is ghost 23 in the iterator's word 64.

Ghosts: 4 and 5 the entry's RSI and RDI, 17 the frame, 18 the GOT slot; the rest as above.
-/

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FieldEDyingNext

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat :=
  [21, 104, 83] ++ (List.range 8).map (93 + ·) ++ [115, 120, 121, 37] ++
    (List.range 8).map (138 + ·) ++ [59, 66, 67, 177, 178, 166] ++ (List.range 8).map (206 + ·) ++ [218]

/-- The entry: the frame, the result (RDI, 24 bytes), the iterator (RSI, 72), `free`'s GOT slot. -/
def entry : Cut2 := Cut2.entryGot 64 [(5, 24), (4, 72)] ["free"] 225

/-- The pushed callee-saved registers, RAX and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 48, 8, .var 15⟩, ⟨0, 40, 8, .var 14⟩,
    ⟨0, 32, 8, .var 13⟩, ⟨0, 24, 8, .var 12⟩, ⟨0, 16, 8, .var 1⟩, ⟨0, 8, 8, .var 0⟩]

/-- `free`'s GOT slot's word. -/
def gotW : Write := ⟨3, 0, 8, .label "free"⟩

/-- The length's new value. -/
def lenW : Write := ⟨2, 64, 8, .var 23⟩

/-- The regions of every cut: the frame, the result, the iterator, the GOT slot. -/
def rs0 : List (Nat × Nat) := [(17, 72), (5, 24), (4, 72), (18, 8)]

/-- Where memory may differ from the entry's: the frame, the result, the front handle, the length. -/
def dirty0 : List (Nat × Nat × Nat) := [(0, 0, 64), (1, 0, 24), (2, 0, 32), (2, 64, 72)]

/-- RSP and the result (RBX). -/
def keep0 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- A cut at `i`: the regions `rs0` then the node (or edge) region `node`, born (a tree's block is
outer memory: `free` takes it), the registers `regs`, the words `words` past the pushes and the GOT
slot's. -/
def mk (i : Nat) (node : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs0 ++ node
  regs := keep0 ++ regs
  words := pushW ++ gotW :: words
  dirty := dirty0
  born := if node = [] then [] else [4]
  labels := [(gotLabel "free", 3)]
  ro := [3]
  ret := ret

/-! ## The length's nonzero path -/

/-- The front edge's leaf (19), its height (21) and index (22). -/
def ed : Cut2 :=
  mk 21 [(19, 544)] [(.rsi, .ptr 2 0), (.rdi, .ptr 4 0), (.r14, .var 21), (.r15, .var 22)] [lenW]

/-- The first leaf after the lazy root's descent (19). -/
def rt : Cut2 := mk 104 [(19, 544)] [(.rsi, .ptr 2 0), (.rdi, .ptr 4 0)] [lenW]

/-- The lazy root's descent, a step at a time: the node (19), the steps done (21), the steps by one
(22), the height (24). -/
def rd : Cut2 :=
  mk 83 [(19, 552)] [(.rsi, .ptr 2 0), (.rdi, .ptr 4 0), (.rdx, .var 21), (.rcx, .var 22),
    (.rax, .var 24)] [lenW]

/-- The lazy root's descent by 8, at its `j`th load: the node (19), the steps left (22). -/
def rx (j : Nat) : Cut2 :=
  mk (93 + j) [(19, 552)] [(.rsi, .ptr 2 0), (if j = 0 then .rdi else .rax, .ptr 4 0), (.rcx, .var 22)]
    [lenW]

/-- The climb: the node (19) and its height (21). -/
def cl : Cut2 :=
  mk 115 [(19, 544)] [(.rdi, .ptr 4 0), (.r13, .ptr 2 0), (.rbp, .label "free"), (.r14, .var 21)]
    [lenW]

/-- The climb's `free` of the node (19), through RBP, returning to 121: the parent (25, an internal
node), the edge's index (22), the height (21). The node is no region: `free` takes it. -/
def cc : Cut2 :=
  mk 120 [(25, 640)] [(.rdi, .var 19), (.r12, .ptr 4 0), (.r13, .ptr 2 0), (.rbp, .label "free"),
    (.r14, .var 21), (.r15, .var 22)] [lenW] 121

/-- After `free`: the parent (25, an internal node), the edge's index (22), the height (21). -/
def ca : Cut2 :=
  mk 121 [(25, 640)] [(.r12, .ptr 4 0), (.r13, .ptr 2 0), (.rbp, .label "free"), (.r14, .var 21),
    (.r15, .var 22)] [lenW]

/-- The entry's node (25), height (21) and index (22). -/
def kvR : List (Reg64 × Sym) := [(.rsi, .ptr 2 0), (.r12, .var 25), (.r14, .var 21), (.r15, .var 22)]

/-- The descent to the next leaf edge, a step at a time: the edge (26), the steps done (27), the
steps by one (28). -/
def nr : Cut2 := mk 37 [(26, 8)] (kvR ++ [(.rax, .ptr 4 0), (.r8, .var 27), (.rdx, .var 28)]) [lenW]

/-- The descent by 8, at its `j`th load: the edge (26) at the first, then the node (19); the steps
left (29); the next leaf edge's index, `0` (RDX). -/
def nx (j : Nat) : Cut2 :=
  mk (138 + j) (if j = 0 then [(26, 8)] else [(19, 552)])
    (kvR ++ [(.rax, .ptr 4 0), (.rdi, .var 29), (.rdx, .lit 0)]) [lenW]

/-! ## The end -/

/-- The front's path's node (19). -/
def z : Cut2 := mk 59 [(19, 544)] [(.rdi, .ptr 4 0)] []

/-- The `free` of a path's node (19) below the root, through R15, returning to 67: its parent
(25), a region. -/
def zl : Cut2 := mk 66 [(25, 544)] [(.rdi, .var 19), (.r14, .ptr 4 0), (.r15, .label "free")] [] 67

/-- The `free` of the root (19), through the GOT, returning to 178. -/
def zc : Cut2 := mk 177 [] [(.rdi, .var 19)] [] 178

/-- After `free`: the parent (25). -/
def za : Cut2 := mk 67 [(25, 544)] [(.r14, .ptr 4 0), (.r15, .label "free")] []

/-- After the last `free`, or a taken front: the result none. -/
def zf : Cut2 := mk 178 [] [] []

/-- The lazy root's descent at the end, a step at a time: the node (19), the steps done (21), the
steps by one (22), the height (24). -/
def zd : Cut2 :=
  mk 166 [(19, 552)] [(.rax, .ptr 4 0), (.rsi, .var 21), (.rdx, .var 22), (.rcx, .var 24)] []

/-- The descent by 8 at the end, at its `j`th load: the node (19), the steps left (22). -/
def zx (j : Nat) : Cut2 :=
  mk (206 + j) [(19, 552)] [(if j = 0 then .rdi else .rax, .ptr 4 0), (.rdx, .var 22)] []

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext
