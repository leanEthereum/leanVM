module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormForm2

/-!
# `drop_glue::<[Form]>`'s cuts

`core::ptr::drop_glue::<[verifier::layout::Form]>(ptr, len)` of the pinned assembly
(`ProverX64V3Clmul.Verifier.LayoutFormForm2.code`, 236 directives): for each form, its tree consumed
as `BTreeMap`'s `IntoIter` drops it (`dying_next` inlined, each key's buffer freed after its entry),
then the nodes left on the front's path freed, leaf first.

The frame (region 0) is the six pushes, 24 bytes of locals and the callee's return slot: 80 bytes
below the return address, so the body's RSP is the frame's offset 8: the slice at `(%rsp)` (8), its
length at `8(%rsp)` (16), the form's index at `16(%rsp)` (24). Region 1 is `free`'s GOT slot
(read-only). The slice has no region: at `f` and `fo` the form is region 2 (the slice plus `24 · i`,
an alias of the code's address). A cut that reads a node has it as region 2 (a node's
links, 544 bytes, or with its first edge, 552) or an edge word (8 bytes); a cut that reads an entry's
key has its 24 bytes as region 3, inside the node, both read-only (an alias of the code's address
`node + 8 · (3 · idx) + 8`). Tree memory is born: `free` takes it back.

The cuts, with their directives:

- `entry` (0); `f` (28): the form `i` (20), its root's word (21); `fo` (33): a form with a root
  (19), its 24 bytes;
- `rd` (82), `rx j` (100 + j): the lazy root's descent, a step at a time and by 8; `rt` (113) the
  first leaf;
- `kl` (48): an entry's key in a leaf; `kn` (164): in an internal node, after the descent to the next
  leaf edge; `kf` (56): `free` of its buffer, which returns to `ka` (57);
- `cl` (118), `cc` (123), `ca` (124): the climb to the next entry, `free` of the node left;
- `nr` (138), `nx j` (149 + j): the descent to the next leaf edge, from the edge after the entry;
- `zd` (182), `zx j` (192 + j): an empty tree's descent to its first leaf;
- `z` (204), `zl` (210), `za` (211): the climb that frees the front's path, below the root; `zc`
  (22): the root's `free`, which returns to `zr` (23), the next form.

`231` (`free` then `unwrap_failed`, a climb past the root) ends the climb's walk; no proof reaches
it.

Ghosts: 4 and 5 the entry's RSI (the length) and RDI (the slice), 17 the frame, 18 the GOT slot; 19
a node, 20 the form's index, 21 the form, 22 a height, 23 the entries left, 24 an entry's index,
25 a parent or the entry's node, 26 an edge word, 27, 28 and 29 a descent's counters, 30 the key, 31
three times the entry's index, 32 the key's buffer.
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFormForm2

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat :=
  [22, 23, 28, 33, 48, 56, 57, 82] ++ (List.range 8).map (100 + ·) ++ [113, 118, 123, 124, 138] ++
    (List.range 8).map (149 + ·) ++ [164, 182] ++ (List.range 8).map (192 + ·) ++ [204, 210, 211, 231]

/-- The entry: the frame, `free`'s GOT slot. -/
def entry : Cut2 := Cut2.entryGot 80 [] ["free"]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 80, 8, .var 16⟩, ⟨0, 72, 8, .var 7⟩, ⟨0, 64, 8, .var 15⟩, ⟨0, 56, 8, .var 14⟩,
    ⟨0, 48, 8, .var 13⟩, ⟨0, 40, 8, .var 12⟩, ⟨0, 32, 8, .var 1⟩]

/-- The locals: the slice, its length, and (in a form) its index. -/
def localW (inForm : Bool) : List Write :=
  [⟨0, 8, 8, .var 5⟩, ⟨0, 16, 8, .var 4⟩] ++ if inForm then [⟨0, 24, 8, .var 20⟩] else []

/-- `free`'s GOT slot's word. -/
def gotW : Write := ⟨1, 0, 8, .label "free"⟩

/-- The regions of every cut: the frame, the GOT slot. -/
def rs0 : List (Nat × Nat) := [(17, 88), (18, 8)]

/-- RSP and `free` (R13). -/
def keep0 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r13, .label "free")]

/-- A cut at `i`: the regions `rs0` then `more`, read-only and (tree memory, `free` takes it back)
born unless `tree` is false; the registers `regs`, the words, the aliases `al`. -/
def mk (i : Nat) (more : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (inForm : Bool := true)
    (al : List (Sym × Nat × Int) := []) (ret : Nat := 0) (tree : Bool := true) : Cut2 where
  i := i
  rs := rs0 ++ more
  regs := keep0 ++ regs
  words := pushW ++ localW inForm ++ [gotW]
  dirty := [(0, 0, 80)]
  born := if tree then (List.range more.length).map (2 + ·) else []
  labels := [(gotLabel "free", 1)]
  ro := 1 :: (List.range more.length).map (2 + ·)
  aliases := al
  ret := ret

/-! ## The forms -/

/-- `3 · i` (`i` ghost 20), as the code computes it (`leaq (%rcx,%rcx,2), %rax`). -/
def three : Sym := mkAdd64 (.var 20) (mkBin .mul .W64 (.var 20) (.lit 2))

/-- The form's address as the code computes it: the slice (ghost 5) plus `8 · (3 · i)`. -/
def formAt : Sym := mkAdd64 (.var 5) (mkBin .mul .W64 three (.lit 8))

/-- The form `i` (20), its root's word (21, region 2): an empty form's other words need not be
there. -/
def f : Cut2 := mk 28 [(21, 8)] [(.rbx, .var 5), (.rcx, .var 20)] false [(formAt, 2, 0)] (tree := false)

/-- A form with a root (19): its 24 bytes (21, region 2). -/
def fo : Cut2 :=
  mk 33 [(21, 24)] [(.rbx, .var 5), (.rcx, .var 20), (.rdi, .var 19), (.rax, three)] false
    [(formAt, 2, 0)] (tree := false)

/-- The root's `free` (19), returning to `zr`. -/
def zc : Cut2 := mk 22 [] [(.rdi, .var 19), (.r15, .var 19), (.rbx, .var 5)] (ret := 23)

/-- After the root's `free`: the next form. -/
def zr : Cut2 := mk 23 [] [(.rbx, .var 5)]

/-! ## The entries -/

/-- A key's address as the code computes it, less 8: the node plus `8 · (3 · idx)` (31). -/
def keyAt (node : Sym) : Sym := mkAdd64 node (mkBin .mul .W64 (.var 31) (.lit 8))

/-- The key region's aliases: `keyAt` (its compare's address, `8(%r14,%rax,8)`) and `8 + keyAt` (its
buffer's, `addq $8, %rax` then `8(%rax)`). -/
def keyAl (node : Sym) : List (Sym × Nat × Int) :=
  [(keyAt node, 3, -8), (.bin .add .W64 (.lit 8) (keyAt node), 3, 0)]

/-- The key region's base at an edge into `kl`, the entry at index `x` of the leaf (region 2):
`8 + (leaf + 3 · x · 8)`. -/
def keyNext (x : Sym) : Sym :=
  .bin .add .W64 (.lit 8) (.bin .add .W64 (.ptr 2 0)
    (.bin .mul .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 2))) (.lit 8)))

/-- An entry's key in a leaf (19, region 2; the key region 3), its index (24) and the next (28). -/
def kl : Cut2 :=
  mk 48 [(19, 544), (30, 24)] [(.r14, .ptr 2 0), (.rdi, .ptr 2 0), (.rbp, .var 24), (.r12, .var 28),
    (.rax, .var 31), (.r15, .var 23)] (al := keyAl (.ptr 2 0))

/-- An entry's key in the internal node 25, after the descent to the next leaf (19, region 2). -/
def kn : Cut2 :=
  mk 164 [(19, 544), (30, 24)] [(.r14, .var 25), (.rdi, .ptr 2 0), (.rbp, .var 24), (.r12, .lit 0),
    (.rax, .var 31), (.r15, .var 23)] (al := keyAl (.var 25))

/-- The `free` of the key's buffer (32), the leaf (19) in RBX, returning to `ka`. -/
def kf : Cut2 :=
  mk 56 [(19, 544)] [(.rdi, .var 32), (.rbx, .ptr 2 0), (.r12, .var 28), (.r15, .var 23)] (ret := 57)

/-- After the key's `free`. -/
def ka : Cut2 := mk 57 [(19, 544)] [(.rbx, .ptr 2 0), (.r12, .var 28), (.r15, .var 23)]

/-! ## The lazy root's descent -/

/-- A step at a time: the node (19), the steps done (27), the height's low three bits (28), the
height (22). -/
def rd : Cut2 :=
  mk 82 [(19, 552)] [(.rdi, .ptr 2 0), (.rcx, .var 27), (.rax, .var 28), (.r12, .var 22),
    (.r15, .var 23)]

/-- By 8, at its `j`th load: the node (19), the steps left (29). -/
def rx (j : Nat) : Cut2 :=
  mk (100 + j) [(19, 552)] [(if j = 0 then .rdi else .rcx, .ptr 2 0), (.rax, .var 29), (.r15, .var 23)]

/-- The first leaf (19). -/
def rt : Cut2 := mk 113 [(19, 544)] [(.rdi, .ptr 2 0), (.r12, .lit 0), (.rbx, .lit 0), (.r15, .var 23)]

/-! ## The climb -/

/-- The node (19) at height 22, out of which the front climbs. -/
def cl : Cut2 := mk 118 [(19, 544)] [(.rdi, .ptr 2 0), (.rbx, .var 22), (.r15, .var 23)]

/-- The node's `free` (19); its parent (25), the edge's index (24), the parent's height (22). -/
def cc : Cut2 :=
  mk 123 [(25, 640)] [(.rdi, .var 19), (.r14, .ptr 2 0), (.rbp, .var 24), (.rbx, .var 22),
    (.r15, .var 23)] (ret := 124)

/-- After the `free`: the parent (25). -/
def ca : Cut2 :=
  mk 124 [(25, 640)] [(.r14, .ptr 2 0), (.rbp, .var 24), (.rbx, .var 22), (.r15, .var 23)]

/-! ## The descent to the next leaf edge -/

/-- The entry's node (25), its index (24), its height (22). -/
def kvR : List (Reg64 × Sym) := [(.r14, .var 25), (.rbp, .var 24), (.rbx, .var 22), (.r15, .var 23)]

/-- A step at a time: the edge word (26), the steps done (27), the height's low three bits (28). -/
def nr : Cut2 := mk 138 [(26, 8)] (kvR ++ [(.rax, .ptr 2 0), (.rdx, .var 27), (.rcx, .var 28)])

/-- By 8, at its `j`th load: the edge word (26) at the first, then the node (19); the steps left
(29). -/
def nx (j : Nat) : Cut2 :=
  mk (149 + j) (if j = 0 then [(26, 8)] else [(19, 552)]) (kvR ++ [(.rax, .ptr 2 0), (.rcx, .var 29)])

/-! ## An empty tree, and the path at the end -/

/-- An empty tree's descent, a step at a time: the node (19), the steps done (27), the height's low
three bits (28), the height (22). -/
def zd : Cut2 :=
  mk 182 [(19, 552)] [(.rdi, .ptr 2 0), (.rcx, .var 27), (.rax, .var 28), (.r12, .var 22)]

/-- By 8, at its `j`th load: the node (19), the steps left (29). -/
def zx (j : Nat) : Cut2 :=
  mk (192 + j) [(19, 552)] [(if j = 0 then .rdi else .rcx, .ptr 2 0), (.rax, .var 29)]

/-- The front's path's node (19). -/
def z : Cut2 := mk 204 [(19, 544)] [(.rdi, .ptr 2 0)]

/-- The `free` of a path's node (19) below the root; its parent (25), returning to `za`. -/
def zl : Cut2 := mk 210 [(25, 544)] [(.rdi, .var 19), (.r15, .ptr 2 0), (.rbx, .var 5)] (ret := 211)

/-- After the `free`: the parent (25). -/
def za : Cut2 := mk 211 [(25, 544)] [(.r15, .ptr 2 0), (.rbx, .var 5)]

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
