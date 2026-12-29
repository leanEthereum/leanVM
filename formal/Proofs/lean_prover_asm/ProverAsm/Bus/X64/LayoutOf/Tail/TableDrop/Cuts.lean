module

public import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutTableTable2
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutTableTable3
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFlushesFlushes
import ProverAsm.Heavy

/-!
# The cuts of the drops of `Table`, `[Table]` and `Flushes`

The three functions read the words of their argument and free its blocks. Region 0 is the frame, region 1 the argument,
which is read only, region 2 the GOT slot of `free`, and region 3, in a round of a loop, the 24 bytes of the element.

Ghosts: 40 is the element, 41 the elements that remain, 42 to 44 its words, 49 the element plus 8; the argument's
words have ghosts from 20 or from 30 on.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.LayoutOf.Fn

@[expose] public section

/-- The pushed registers of a function with a frame of `F` bytes. -/
def pushed (F : Nat) : List Write := [⟨0, F - 8, 8, .var 7⟩, ⟨0, F - 16, 8, .var 15⟩, ⟨0, F - 24, 8, .var 14⟩,
  ⟨0, F - 32, 8, .var 13⟩, ⟨0, F - 40, 8, .var 12⟩, ⟨0, F - 48, 8, .var 1⟩]

/-- A cut after the entry `e` of a function with a frame of `F` bytes; `el`: the element is open. -/
def cut (e : Cut2) (F i ret : Nat) (el : Bool) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := e.rs ++ if el then [(40, 24)] else []
  regs := (.rsp, .ptr 0 8) :: regs
  words := e.words ++ pushed F ++ ws
  labels := e.labels
  ro := e.ro
  born := if el then [3] else []
  dirty := (0, 0, F) :: if el then [(3, 0, 24)] else []
  ret := ret
  bounds := []

/-- **The words of region `r` at the offsets `os`, by their loads.** A cut that has them hands them on to the next cut's
ghosts. -/
def ldW (r : Nat) (os : List Nat) : List Write := os.map fun o ↦ ⟨r, o, 8, .load r o 8⟩

/-- A cut that knows them. -/
def lrn (A : Cut2) (r : Nat) (os : List Nat) : Cut2 := { A with words := A.words ++ ldW r os }

/-- The words of the argument from the offset `o`, in the ghosts from `j`. -/
def argWs (o j n : Nat) : List Write := (List.range n).map fun i ↦ ⟨1, o + 8 * i, 8, .var (j + i)⟩

namespace FlushesDrop

/-- The entry. -/
def e0 : Cut2 := startC 64 [(.rdi, 48)] ["free"] 0 [1]

/-- It, the argument's words known. -/
def e1 : Cut2 := lrn e0 1 [0, 8, 16, 24, 32, 40]

/-- A cut of the part `j`: 0 for the pushes, 1 for the pulls. -/
def mk (i ret j : Nat) (el : Bool) (regs : List (Reg64 × Sym)) (ws : List Write := []) : Cut2 :=
  cut e0 64 i ret el ([(.rbx, .ptr 1 0), (.r15, .var (31 + 3 * j))] ++ regs) (argWs 0 30 6 ++ ws)

/-- The head of a loop, the element closed. -/
def hd (j : Nat) : Cut2 := mk (21 + 27 * j) 0 j false [(.r14, .label "free"), (.rbp, .var 40), (.r13, .var 41)]

/-- It, the element open. -/
def op (j : Nat) : Cut2 := mk (21 + 27 * j) (26 + 27 * j) j true [(.r14, .label "free"), (.rbp, .ptr 3 0),
  (.r13, .var 41)]

/-- After the drop of the element's forms. -/
def af (j : Nat) : Cut2 := mk (26 + 27 * j) (30 + 27 * j) j true [(.r14, .label "free"), (.rbp, .ptr 3 0),
  (.r13, .var 41), (.r12, .var 43)] [⟨3, 0, 8, .var 42⟩]

/-- After the `free` of the element's buffer. -/
def fr (j : Nat) : Cut2 := mk (30 + 27 * j) 0 j true [(.r14, .label "free"), (.rbp, .ptr 3 0), (.r13, .var 41)]

/-- The end of a loop. -/
def en (j : Nat) : Cut2 := mk (31 + 27 * j) (36 + 27 * j) j false []

/-- Between the two parts. -/
def mid : Cut2 := cut e0 64 36 0 false [(.rbx, .ptr 1 0)] (argWs 0 30 6)

end FlushesDrop

namespace TableDrop

/-- The entry. -/
def e0 : Cut2 := startC 64 [(.rdi, 104)] ["free"] 0 [1]

/-- It, the argument's words known. -/
def e1 : Cut2 := lrn e0 1 [0, 8, 16, 24, 32, 48, 56, 64, 72, 80, 88]

/-- The words of the `Table`: its three `Vec`s and the two of its `Flushes`. -/
def ws : List Write := argWs 0 20 5 ++ argWs 48 25 6

def mk (i ret : Nat) (el : Bool) (regs : List (Reg64 × Sym)) : Cut2 := cut e0 64 i ret el ((.rbx, .ptr 1 0) :: regs) ws

/-- The names: the head of the loop, the name closed and open, and after the `free` of its buffer. -/
def hd : Cut2 := mk 21 0 false [(.r14, .var 21), (.r13, .label "free"), (.r12, .var 49), (.r15, .var 41)]
def op : Cut2 := mk 21 26 true [(.r14, .var 21), (.r13, .label "free"), (.r12, .ptr 3 8), (.r15, .var 41)]
def fr : Cut2 := mk 26 0 true [(.r14, .var 21), (.r13, .label "free"), (.r12, .ptr 3 8), (.r15, .var 41)]

/-- The frees of the names' buffer and of the padding, and the heads of the two loops over the `Flushes`. -/
def c27 : Cut2 := mk 27 32 false [(.r14, .var 21)]
def c32 : Cut2 := mk 32 37 false []
def pre (j : Nat) : Cut2 := mk (37 + 19 * j) 0 false []

/-- A loop over the `Vec<Form>`s of the part `j`, whose drop it calls. -/
def lp (j : Nat) : Cut2 := mk (43 + 19 * j) (49 + 19 * j) false [(.r15, .var (26 + 3 * j)), (.rdi, .var 40),
  (.r13, .var 41)]
def rt (j : Nat) : Cut2 := mk (49 + 19 * j) 0 false [(.r15, .var (26 + 3 * j)), (.r12, .var 40), (.r13, .var 41)]
def en (j : Nat) : Cut2 := mk (51 + 19 * j) (56 + 19 * j) false [(.r15, .var (26 + 3 * j))]

end TableDrop

namespace TablesDrop

/-- The entry. -/
def e0 : Cut2 := startC 96 [(.rdi, 624)] ["free"] 0 [1]

/-- The words of the table `t` that this function reads. -/
def ws (t : Nat) : List Write := argWs (104 * t) 30 5

def mk (i ret t : Nat) (el : Bool) (regs : List (Reg64 × Sym)) (w : List Write) : Cut2 :=
  cut e0 96 i ret el ([(.r14, .lit t), (.r15, .label "free")] ++ regs)
    ([⟨0, 16, 8, .ptr 1 0⟩, ⟨0, 32, 8, .var 4⟩] ++ w)

/-- The head of the loop, at the table `t`. -/
def hd (t : Nat) : Cut2 := mk 21 0 t false [(.rbx, .ptr 1 (104 * (t + 1) : Nat))] []

/-- It, the words of the table known. -/
def hd1 (t : Nat) : Cut2 := lrn (hd t) 1 ((List.range 5).map fun i ↦ 104 * t + 8 * i)

/-- What the frame has while the table `t` is dropped. -/
def fw (t : Nat) : List Write := ws t ++ [⟨0, 24, 8, .var 31⟩, ⟨0, 40, 8, .ptr 1 (104 * (t + 1) : Nat)⟩]

/-- The names. -/
def nh (t : Nat) : Cut2 := mk 41 0 t false [(.r12, .lit (104 * t)), (.rbx, .var 49), (.r13, .var 41)] (fw t)
def op (t : Nat) : Cut2 := mk 41 46 t true [(.r12, .lit (104 * t)), (.rbx, .ptr 3 8), (.r13, .var 41)] (fw t)
def fr (t : Nat) : Cut2 := mk 46 0 t true [(.r12, .lit (104 * t)), (.rbx, .ptr 3 8), (.r13, .var 41)] (fw t)

/-- The frees of the names' buffer and of the padding, then the call of the drop of the `Flushes`. -/
def c48 (t : Nat) : Cut2 := mk 48 54 t false [(.r12, .lit (104 * t))] (fw t)
def c54 (t : Nat) : Cut2 := mk 54 60 t false [(.r12, .ptr 1 (104 * t : Nat))] (fw t)
def c60 (t : Nat) : Cut2 := mk 60 0 t false [(.r12, .ptr 1 (104 * t : Nat)), (.r13, .ptr 1 (104 * (t + 1) : Nat))] []
def c15 (t : Nat) : Cut2 := mk 15 21 t false [(.r12, .ptr 1 (104 * t : Nat)), (.r13, .ptr 1 (104 * (t + 1) : Nat))] []

end TablesDrop

end

end ProverAsm.Bus.X64.LayoutOf.Tail
