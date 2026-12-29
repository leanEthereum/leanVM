module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1479 to 1840: the cuts of the search

The keys are fixed, so the search for each of the 210 columns is one path, with a cut at each key (`path`). The code
branches on a byte of R10, whose other bytes are not known, so the executor follows both sides. `dead` finds the
false ones from the low byte. A cut has no word: what a column reads is known of the memory, which a round leaves as it
was but for the 24 bytes of its own placement. The regions: 8 the root, 9 to 18 the leaves, 19 the columns' sizes, 20
the placements.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Search

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree (ky shut eF)

@[expose] public section

/-- The pair of column `c`. -/
def ix (c : Nat) : Option Nat :=
  if c < 73 then some c else if c < 87 then none else if c < 91 then some (c - 14) else if c < 179 then none
  else some (c - 102)

/-- The leaf where the search of column `c` ends. -/
def lfOf (c : Nat) : Nat := ((List.range 9).filter fun i ↦ decide (ky (rootAt i) < c)).length

/-- The words of the frame with the tree open; the ones that point to an open region are apart. -/
def wsO : List Write := wsK ++ [⟨0, 124, 1, .lit 0⟩, sp 744 (.var 94), sp 752 (.var 95),
  sp 24 (.lit 1), sp 32 (.lit 108), sp 448 (.lit 1)]
def ptrW : List Write := [sp 16 (.ptr 8 0), sp 672 (.ptr 8 0), sp 8 (.ptr 19 0)]

def rootWs : List Write := ⟨8, 186, 2, .lit 9⟩ ::
  ((List.range 9).map fun i ↦ ⟨8, 8 + 8 * i, 8, .lit (ky (rootAt i))⟩) ++
  ((List.range 9).map fun i ↦ ⟨8, 96 + 8 * i, 8, .var (200 + rootAt i)⟩) ++
  (List.range 10).map fun j ↦ ⟨8, 192 + 8 * j, 8, .ptr (9 + j) 0⟩

def leafWs (j : Nat) : List Write := ⟨9 + j, 186, 2, .lit (leafLen j)⟩ ::
  ((List.range (leafLen j)).map fun i ↦ ⟨9 + j, 8 + 8 * i, 8, .lit (ky (leafAt j + i))⟩) ++
  (List.range (leafLen j)).map fun i ↦ ⟨9 + j, 96 + 8 * i, 8, .var (200 + (leafAt j + i))⟩

def kapW (c : Nat) : Write := ⟨19, 8 * c, 8, .var (400 + c)⟩

/-- The placement of column `c`. -/
def plW (c : Nat) : List Write := match ix c with
  | some i => [⟨20, 24 * c, 8, .lit 1⟩, ⟨20, 24 * c + 8, 8, .var (400 + c)⟩, ⟨20, 24 * c + 16, 8, .var (200 + i)⟩]
  | none => [⟨20, 24 * c, 8, .lit 0⟩]

def rsI : List (Nat × Nat) := (96, 288) :: (List.range 10).map (fun j ↦ (100 + j, 192)) ++ [(90, 1680), (97, 5040)]

/-- After the `malloc` of the placements. -/
def a0 : Cut2 := mkT [] bdA 1503 1495 [] [(.rax, .var 97), (.r12, .var 90), (.r13, .lit 210)] []
  (wsS ++ [sp 744 (.var 94), sp 752 (.var 95), sp 16 (.var 96), sp 24 (.lit 1), sp 32 (.lit 108), sp 672 (.var 96),
    sp 448 (.lit 1)])

def rgA : List (Reg64 × Sym) := [(.rbx, .var 97), (.r12, .var 90), (.r13, .lit 210), (.r14, .lit 210)]
def rgB : List (Reg64 × Sym) := [(.rbx, .ptr 20 0), (.r12, .ptr 19 0), (.r13, .lit 210), (.r14, .lit 210)]

/-- The block is not null; then the tree, the sizes and the placements are open. -/
def a1 : Cut2 := mkT [] bdA 1507 0 [] rgA [] (wsS ++ [sp 744 (.var 94), sp 752 (.var 95), sp 16 (.var 96),
    sp 24 (.lit 1), sp 32 (.lit 108), sp 672 (.var 96), sp 448 (.lit 1)])
def a2' : Cut2 := mkT [] bdA 1507 0 rsI [(.r13, .lit 210), (.r14, .lit 210)] [] wsO
def a2 : Cut2 := { a2' with
  regs := (.rbx, .ptr 20 0) :: (.r12, .ptr 19 0) :: a2'.regs
  words := a2'.words ++ ptrW }

/-- A place of the loop: a directive and the registers. -/
abbrev Pt := Nat × List (Reg64 × Sym)

def pC (p : Pt) (ws : List Write) : Cut2 := { mkT [] bdA p.1 0 rsI p.2 [] [] with words := ws }

/-- The loop's head for column `c`, or the end of the loop. -/
def hd (c : Nat) : Pt :=
  if c < 210 then (1731, (.rax, .lit c) :: (.r11, .ptr 8 0) :: (.r15, .lit 1) :: rgB) else (1840, rgB)

/-- The head of a node's scan at key `i`: the node is region `q`, `lev` levels above the leaves, with `len` keys. -/
def scan (c q lev len i : Nat) : Pt :=
  (1740, (.rax, .lit c) :: (.rcx, .var (400 + c)) :: (.rdx, .ptr q 0) :: (.rsi, .lit lev) ::
    (.rdi, .lit ((i + 2 ^ 64 - 1) % 2 ^ 64)) :: (.r8, .lit len) :: (.r9, .lit (8 * (len - i))) :: (.r11, .ptr 8 0) ::
    (.r15, .lit 1) :: rgB)

/-- The places of column `c` between its head and the next one: the scan of the root, then of a leaf. -/
def path (c : Nat) : List Pt :=
  (List.range (lfOf c + 1)).map (scan c 8 1 9) ++
    if lfOf c < 9 ∧ ky (rootAt (lfOf c)) = c then [] else
      (List.range (((List.range (leafLen (lfOf c))).filter fun i ↦
        decide (ky (leafAt (lfOf c) + i) < c)).length + 1)).map (scan c (9 + lfOf c) 0 (leafLen (lfOf c)))

/-- What the round of column `c` reads. -/
def need (c : Nat) : List Write := kapW c :: rootWs ++ leafWs (lfOf c)

/-- The end, its regions closed. -/
def treeI : List (Nat × Nat) := (96, 8) :: (List.range 10).map (fun j ↦ (100 + j, 9 + j)) ++ [(90, 19), (97, 20)]

/-- The bytes that the round of column `c` writes. -/
def limC (c : Nat) : List (Nat × Nat × Nat) := [(20, 24 * c, 24 * c + 24)]

/-- The jumps of 1479 to 1840, the hint of the walks. -/
def jI : List (Nat × Nat) :=
  [(1490, 1496), (1495, 2026), (1498, 1719), (1506, 2031), (1510, 1726), (1511, 1840), (1728, 1787), (1742, 1756),
  (1749, 1740), (1752, 1764), (1754, 1760), (1755, 1776), (1759, 1776), (1762, 1735), (1774, 1731), (1775, 1840),
  (1778, 1767), (2034, 1492)]

/-! ## The false sides -/

def sub8 : Option (BitVec 8) → Option (BitVec 8) → Option (BitVec 8)
  | some x, some y => some (x - y)
  | _, _ => none

/-- The low byte of a value, if it is known. -/
def lo8 : Sym → Option (BitVec 8)
  | .lit n => some (BitVec.ofNat 8 n)
  | .bin .merge .W8 _ b => lo8 b
  | .bin .sub .W8 a b => sub8 (lo8 a) (lo8 b)
  | _ => none

/-- A condition that the low bytes make false. -/
def dead : SBool × Bool → Bool
  | (.cmp .eq .W8 a b, v) => match lo8 a, lo8 b with
    | some x, some y => (x == y) != v
    | _, _ => false
  | (.cmp .eq .W32 (.bin .and .W32 (.un (.zext .W8) .W32 a) (.un (.zext .W8) .W32 b)) (.lit 0), v) =>
    decide (a = b) && match lo8 a with
      | some x => (x == 0) != v
      | none => false
  | _ => false

/-! ## The checks -/

/-- The check of a leaf from the place `p` to `q`, where the words `ws` are written. -/
def leafS (c : Nat) (p q : Pt) (ws : List Write) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => lf.conds.any dead || (decide (i = q.1) && eF [] (pC p (need c)) (pC q ws) lf.S (limC c))
  | _ => false

def stepCk (c : Nat) (p q : Pt) (ws : List Write) : Bool :=
  match run code jI [1740, 1731, 1840] p.1 (pC p (need c)).S with
  | some lv => lv.all (leafS c p q ws)
  | none => false

/-- The check of the places after `p` in the round of column `c`. -/
def chainCk (c : Nat) (p : Pt) : List Pt → Bool
  | [] => stepCk c p (hd (c + 1)) (plW c)
  | q :: l => stepCk c p q [] && chainCk c q l

def roundCk (c : Nat) : Bool := chainCk c (hd c) (path c)

/-- The check of the walk to the `malloc` of the placements. -/
noncomputable def toMal : Bool :=
  match run code jI [] c1479.i c1479.S with
  | some [⟨_, Sy, .call l i⟩] => decide (l = "malloc" ∧ i = a0.i ∧ c1479.ret = a0.i ∧ Sy.reg .rdi = some (.lit 5040)) &&
      Tree.kF [(.rax, 97)] [] c1479 a0 Sy c1479.dirty []
  | _ => false

/-- The check of a leaf after it: the block is not null, or the code stops. -/
def newI (lf : Leaf) : Bool :=
  match lf.stop with
  | .call l i => decide (l = ProverAsm.Runtime.rawVecHandleErrorLabel ∧ i = a0.ret ∧ lf.S.reg .rdi = some (.lit 8))
  | .at i => decide (i = a1.i) && lf.conds.any (fun c ↦ decide (c = Tree.liveC 97)) && eF [] a0 a1 lf.S a0.dirty
  | _ => false

def toNewI : Bool :=
  match run code jI [1507] a0.i a0.S with
  | some lv => lv.all newI
  | none => false

/-- The check of a leaf at the loop's head; the other one is for a null root. -/
def loopS (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => lf.conds.any (fun c ↦
      decide (c = (.cmp .eq .W64 (.bin .and .W64 (.ptr 8 0) (.ptr 8 0)) (.lit 0), true))) ||
      (decide (i = (hd 0).1) && eF [] a2 (pC (hd 0) []) lf.S [])
  | _ => false

def toLoop : Bool :=
  match run code jI [1731, 1787] a2.i a2.S with
  | some lv => lv.all loopS
  | none => false

/-- The ghosts of the values. -/
def gsI : List Nat := (List.range 108).map (200 + ·) ++ (List.range 210).map (400 + ·)

/-- A value that does not depend on the memory. -/
def simple : Sym → Bool
  | .lit _ | .var _ | .ptr _ _ | .label _ => true
  | _ => false

/-- A word of a region that the loop does not write. -/
def low (w : Write) : Bool := decide (w.r < 20 ∧ w.off + w.n ≤ sizeAt (pC (hd 0) []).toCut w.r)

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Search
