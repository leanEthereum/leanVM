module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Cuts
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormVec4

/-!
# `drop_glue::<Vec<Form>>`: the cuts of its loop

`core::ptr::drop_glue::<Vec<verifier::layout::Form>>`, the prover's copy. Its loop over the forms is the code of
`drop_glue::<[Form]>` with other registers and other slots, so the proof is that of `DropForms`, with its facts and its
measure, on the cuts of this file.

The loop is seen as a function of its own, entered with RSP at `80` above the frame's base: the slice in RDI, its length
in RSI and the `Vec` in RCX, as a virtual entry state gives them. So the frame (region 0) has the same 80 bytes as that
of `DropForms`. Its word at `80`, the return address of a function, is here the pushed R15.

The frame: the callee's return address at 0, the slice at 16, the form's index at 24, the `Vec` at 32, the length at 40,
and from 48 on the pushed RBX, R12, R13, R14 and R15. The ghosts are those of `DropForms/Cuts.lean`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.VecForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.LayoutOf.DropForms (gotW rs0 three formAt keyAl)

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat :=
  [25, 26, 30, 35, 49, 57, 58, 84] ++ (List.range 8).map (102 + ·) ++ [115, 120, 125, 126, 140] ++
    (List.range 8).map (151 + ·) ++ [165, 184] ++ (List.range 8).map (194 + ·) ++ [206, 214, 215, 225, 248]

/-- The pushed registers. -/
def pushW : List Write := [⟨0, 80, 8, .var 16⟩, ⟨0, 72, 8, .var 14⟩, ⟨0, 64, 8, .var 13⟩, ⟨0, 56, 8, .var 12⟩,
  ⟨0, 48, 8, .var 1⟩]

/-- The locals: the slice, the `Vec`, the length, and (in a form) the form's index. -/
def localW (inForm : Bool) : List Write :=
  [⟨0, 16, 8, .var 5⟩, ⟨0, 32, 8, .var 2⟩, ⟨0, 40, 8, .var 4⟩] ++ if inForm then [⟨0, 24, 8, .var 20⟩] else []

/-- RSP and `free` (RBP). -/
def keep0 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .label "free")]

/-- A cut, as `DropForms.mk`. -/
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

/-- The form `i` (20), its root's word (21, region 2). -/
def f : Cut2 := mk 30 [(21, 8)] [(.rbx, .var 5), (.r14, .var 20)] false [(formAt, 2, 0)] (tree := false)

/-- A form with a root (19): its 24 bytes (21, region 2). -/
def fo : Cut2 :=
  mk 35 [(21, 24)] [(.rbx, .var 5), (.r14, .var 20), (.rdi, .var 19), (.rax, three)] false [(formAt, 2, 0)]
    (tree := false)

/-- The root's `free` (19), returning to `zr`. -/
def zc : Cut2 := mk 25 [] [(.rdi, .var 19), (.r15, .var 19), (.rbx, .var 5), (.r14, .var 20)] (ret := 26)

/-- After the root's `free`, or after an empty form: the next form. -/
def zr : Cut2 := mk 26 [] [(.rbx, .var 5), (.r14, .var 20)] false

/-- The end of the loop. -/
def en : Cut2 := mk 225 [] [(.rbx, .var 5)] false

/-! ## The entries -/

/-- An entry's key in a leaf (19, region 2; the key region 3), its index (24) and the next (28). -/
def kl : Cut2 :=
  mk 49 [(19, 544), (30, 24)] [(.rbx, .ptr 2 0), (.rdi, .ptr 2 0), (.r14, .var 24), (.r13, .var 28),
    (.rax, .var 31), (.r15, .var 23)] (al := keyAl (.ptr 2 0))

/-- An entry's key in the internal node 25, after the descent to the next leaf (19, region 2). -/
def kn : Cut2 :=
  mk 165 [(19, 544), (30, 24)] [(.rbx, .var 25), (.rdi, .ptr 2 0), (.r14, .var 24), (.r13, .lit 0),
    (.rax, .var 31), (.r15, .var 23)] (al := keyAl (.var 25))

/-- The `free` of the key's buffer (32), the leaf (19) in RBX, returning to `ka`. -/
def kf : Cut2 :=
  mk 57 [(19, 544)] [(.rdi, .var 32), (.rbx, .ptr 2 0), (.r13, .var 28), (.r15, .var 23)] (ret := 58)

/-- After the key's `free`. -/
def ka : Cut2 := mk 58 [(19, 544)] [(.rbx, .ptr 2 0), (.r13, .var 28), (.r15, .var 23)]

/-! ## The lazy root's descent -/

/-- A step at a time. -/
def rd : Cut2 :=
  mk 84 [(19, 552)] [(.rdi, .ptr 2 0), (.rcx, .var 27), (.rax, .var 28), (.r13, .var 22), (.r15, .var 23)]

/-- By 8, at its `j`th load. -/
def rx (j : Nat) : Cut2 :=
  mk (102 + j) [(19, 552)] [(if j = 0 then .rdi else .rcx, .ptr 2 0), (.rax, .var 29), (.r15, .var 23)]

/-- The first leaf (19). -/
def rt : Cut2 := mk 115 [(19, 544)] [(.rdi, .ptr 2 0), (.r13, .lit 0), (.r12, .lit 0), (.r15, .var 23)]

/-! ## The climb -/

/-- The node (19) at height 22, out of which the front climbs. -/
def cl : Cut2 := mk 120 [(19, 544)] [(.rdi, .ptr 2 0), (.r12, .var 22), (.r15, .var 23)]

/-- The node's `free` (19); its parent (25), the edge's index (24), the parent's height (22). -/
def cc : Cut2 :=
  mk 125 [(25, 640)] [(.rdi, .var 19), (.rbx, .ptr 2 0), (.r14, .var 24), (.r12, .var 22), (.r15, .var 23)]
    (ret := 126)

/-- After the `free`: the parent (25). -/
def ca : Cut2 := mk 126 [(25, 640)] [(.rbx, .ptr 2 0), (.r14, .var 24), (.r12, .var 22), (.r15, .var 23)]

/-! ## The descent to the next leaf edge -/

/-- The entry's node (25), its index (24), its height (22). -/
def kvR : List (Reg64 × Sym) := [(.rbx, .var 25), (.r14, .var 24), (.r12, .var 22), (.r15, .var 23)]

/-- A step at a time. -/
def nr : Cut2 := mk 140 [(26, 8)] (kvR ++ [(.rax, .ptr 2 0), (.rdx, .var 27), (.rcx, .var 28)])

/-- By 8, at its `j`th load. -/
def nx (j : Nat) : Cut2 :=
  mk (151 + j) (if j = 0 then [(26, 8)] else [(19, 552)]) (kvR ++ [(.rax, .ptr 2 0), (.rcx, .var 29)])

/-! ## An empty tree, and the path at the end -/

/-- An empty tree's descent, a step at a time. -/
def zd : Cut2 := mk 184 [(19, 552)] [(.rdi, .ptr 2 0), (.rcx, .var 27), (.rax, .var 28), (.r13, .var 22)]

/-- By 8, at its `j`th load. -/
def zx (j : Nat) : Cut2 :=
  mk (194 + j) [(19, 552)] [(if j = 0 then .rdi else .rcx, .ptr 2 0), (.rax, .var 29)]

/-- The front's path's node (19). -/
def z : Cut2 := mk 206 [(19, 544)] [(.rdi, .ptr 2 0)]

/-- The `free` of a path's node (19) below the root; its parent (25), returning to `za`. -/
def zl : Cut2 :=
  mk 214 [(25, 544)] [(.rdi, .var 19), (.r15, .ptr 2 0), (.rbx, .var 5), (.r14, .var 20)] (ret := 215)

/-- After the `free`: the parent (25). -/
def za : Cut2 := mk 215 [(25, 544)] [(.r15, .ptr 2 0), (.rbx, .var 5), (.r14, .var 20)]

end

end ProverAsm.Bus.X64.LayoutOf.Tail.VecForms
