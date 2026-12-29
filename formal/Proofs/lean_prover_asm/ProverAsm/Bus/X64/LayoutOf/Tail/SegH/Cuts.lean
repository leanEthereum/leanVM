module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Borders
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.CutsC
public import Elf.X64.Sym.Cfg.CallFast
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1234 to 1479: the cuts of the tree's build

The keys are fixed, so every word of the tree is known at each cut: the keys as numbers, the values as the ghosts
from 200 on. The build of nine full leaves and of the empty tenth one has one cut at each `malloc`. The last leaf
then takes five pairs of the leaf before it.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Tree

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail

@[expose] public section

/-- Key `i`: the columns with a block of their own, in order. -/
def ky (i : Nat) : Nat := if i < 73 then i else if i < 77 then i + 14 else i + 102

/-- The pairs from `a` on, in region `r`. -/
def pairsW (r a : Nat) : List Write := (List.range (108 - a)).flatMap fun t ↦
  [⟨r, 16 * (a + t), 8, .lit (ky (a + t))⟩, ⟨r, 16 * (a + t) + 8, 8, .var (200 + (a + t))⟩]

/-- The first `n` pairs of a leaf, from pair `b` on. -/
def leafP (r b n : Nat) : List Write := (List.range n).flatMap fun t ↦
  [⟨r, 8 + 8 * t, 8, .lit (ky (b + t))⟩, ⟨r, 96 + 8 * t, 8, .var (200 + (b + t))⟩]

/-- Leaf `j` below the root in region `q`. -/
def leafW (r q j b n : Nat) : List Write :=
  ⟨r, 0, 8, .ptr q 0⟩ :: ⟨r, 184, 2, .lit j⟩ :: ⟨r, 186, 2, .lit n⟩ :: leafP r b n

/-- The root with `n` pairs; leaf `j` is in region `lr j`. -/
def rootW (q n : Nat) (ks : Nat → Nat) (lr : Nat → Nat) : List Write :=
  ⟨q, 0, 8, .lit 0⟩ :: ⟨q, 186, 2, .lit n⟩ ::
  ((List.range n).flatMap fun i ↦ [⟨q, 8 + 8 * i, 8, .lit (ky (ks i))⟩, ⟨q, 96 + 8 * i, 8, .var (200 + ks i)⟩]) ++
  (List.range (n + 1)).map fun i ↦ ⟨q, 192 + 8 * i, 8, .ptr (lr i) 0⟩

/-- The leaves' regions while the pairs' block is open (8), then the first leaf (9) and the root (10). -/
def lr (j : Nat) : Nat := if j = 0 then 9 else 10 + j

/-- The words of the frame that do not change. -/
def wsF : List Write := wsS ++ [sp 384 (.lit 108), sp 312 (.lit 210), sp 744 (.var 94), sp 752 (.var 95),
  sp 120 (.var 92)]

def rg0 : List (Reg64 × Sym) := [(.rbp, .var 97), (.r13, .lit 108), (.r14, .lit 1728)]

/-- The pairs' block open, then its words known. -/
def p0 : Cut2 := mkT [] bdA 1234 1238 [(93, 1728)] rg0 [] (wsF ++ [sp 176 (.ptr 8 0)])
def o0 : Cut2 := { p0 with words := p0.words ++ pairsW 8 0 }

def m0 : Cut2 := mkT [] bdA 1238 1991 [(93, 1728)] [(.rax, .var 100), (.r14, .lit 1728)] []
  (wsF ++ sp 176 (.ptr 8 0) :: pairsW 8 0)

def v0 : Cut2 := mkT [] bdA 1240 1360 [(93, 1728), (100, 192)] [(.rax, .ptr 9 0), (.r14, .lit 1728)] []
  (wsF ++ sp 176 (.ptr 8 0) :: pairsW 8 0)

/-- The first leaf is full, with no root. -/
def wsM : List Write := wsF ++ [sp 176 (.ptr 8 0), sp 448 (.lit 0), sp 672 (.ptr 9 0), sp 528 (.ptr 8 1728),
  sp 208 (.lit 11), sp 416 (.lit (ky 12)), sp 704 (.lit 1), sp 608 (.lit (ky 11)), sp 352 (.var 212)] ++
  ⟨9, 0, 8, .lit 0⟩ :: ⟨9, 186, 2, .lit 11⟩ :: leafP 9 0 11 ++ pairsW 8 13

def rgM : List (Reg64 × Sym) := [(.rbx, .var 211), (.r13, .lit 0), (.r15, .ptr 8 208), (.rbp, .lit 0)]

def m1 : Cut2 := mkT [] bdA 1360 1924 [(93, 1728), (100, 192)] ((.rax, .var 96) :: rgM) [] wsM
def v1 : Cut2 := mkT [] bdA 1362 1377 [(93, 1728), (100, 192), (96, 288)] ((.rax, .ptr 10 0) :: rgM) [] wsM

/-- The open regions at the `malloc` of leaf `j`. -/
def rsU (j : Nat) : List (Nat × Nat) :=
  (93, 1728) :: (100, 192) :: (96, 288) :: (List.range (j - 1)).map fun i ↦ (101 + i, 192)

def rgU (j : Nat) : List (Reg64 × Sym) := [(.rbx, .var (200 + (12 * j - 1))), (.r13, .ptr 10 0), (.rbp, .lit 1),
  (.r15, .ptr 8 (min 1728 (16 * (12 * j + 1))))]

/-- At the `malloc` of leaf `j`: the leaves before are full, the root has `j - 1` pairs. -/
def wsU (j : Nat) : List Write := wsF ++ [sp 176 (.ptr 8 0), sp 448 (.lit 1), sp 672 (.ptr 10 0),
  sp 528 (.ptr 8 1728), sp 208 (.lit (12 * j - 1)), sp 416 (.lit (ky (min 107 (12 * j)))),
  sp 704 (.lit (if j = 9 then 0 else 1)), sp 608 (.lit (ky (12 * j - 1))),
  sp 352 (.var (200 + min 107 (12 * j)))] ++
  rootW 10 (j - 1) (fun i ↦ 12 * i + 11) lr ++ ((List.range j).flatMap fun i ↦ leafW (lr i) 10 i (12 * i) 11) ++
  pairsW 8 (12 * j + 1)

def uC (j : Nat) : Cut2 := mkT [] bdA 1377 1908 (rsU j) ((.rax, .var (100 + j)) :: rgU j) [] (wsU j)
def vC (j : Nat) : Cut2 := mkT [] bdA 1379 1377 (rsU j ++ [(100 + j, 192)]) ((.rax, .ptr (10 + j) 0) :: rgU j) []
  (wsU j)

/-- The leaves' regions once the pairs' block is closed: the root is region 9. -/
def lq (j : Nat) : Nat := if j = 0 then 8 else 9 + j

def rsX : List (Nat × Nat) := (100, 192) :: (96, 288) :: (List.range 9).map fun i ↦ (101 + i, 192)

/-- The first eight leaves, which the end does not change. -/
def wsL : List Write := (List.range 8).flatMap fun i ↦ leafW (lq i) 9 i (12 * i) 11

/-- All pairs are in the tree; the last leaf is empty. -/
def wsX : List Write := wsF ++ [sp 208 (.lit 108), sp 672 (.ptr 9 0), sp 448 (.lit 1)] ++
  rootW 9 9 (fun i ↦ 12 * i + 11) lq ++ wsL ++ leafW 17 9 8 96 11 ++ leafW 18 9 9 0 0

/-- At the `free` of the pairs, before and after. -/
def x0 : Cut2 := mkT [] bdA 1576 1577 rsX [(.rdi, .var 93)] [] wsX
def x1 : Cut2 := mkT [] bdA 1577 1623 rsX [] [] wsX

def rgY : List (Reg64 × Sym) := [(.rbp, .ptr 18 0), (.r12, .ptr 9 0), (.rbx, .lit 9), (.r13, .lit 11), (.r14, .lit 5),
  (.r15, .label "memmove")]
def rgV : List (Reg64 × Sym) := [(.rbp, .ptr 18 0), (.r12, .ptr 9 0), (.rbx, .lit 9), (.r13, .lit 32), (.r14, .lit 5),
  (.r15, .ptr 17 0)]

/-- At the copies: the lengths are the new ones, the pairs are not yet moved. -/
def wsY : List Write := wsF ++ [sp 208 (.lit 108), sp 672 (.ptr 9 0), sp 448 (.lit 1), sp 352 (.lit 40),
  sp 528 (.lit 0), sp 704 (.lit 6), sp 416 (.ptr 17 0), sp 608 (.lit 1)] ++
  rootW 9 9 (fun i ↦ 12 * i + 11) lq ++ wsL ++
  [⟨17, 0, 8, .ptr 9 0⟩, ⟨17, 184, 2, .lit 8⟩, ⟨17, 186, 2, .lit 6⟩] ++ leafP 17 96 11 ++
  [⟨18, 0, 8, .ptr 9 0⟩, ⟨18, 184, 2, .lit 9⟩, ⟨18, 186, 2, .lit 5⟩]

def y1 : Cut2 := mkT [] bdA 1623 1629 rsX rgY [] wsY
def y2 : Cut2 := mkT [] bdA 1629 1642 rsX rgY [] wsY

/-- The four keys, then the four values, that the copies move: ghosts 110 to 117. -/
def wsK4 : List Write := (List.range 4).map fun t ↦ ⟨18, 8 + 8 * t, 8, .var (110 + t)⟩
def wsV4 : List Write := (List.range 4).map fun t ↦ ⟨18, 96 + 8 * t, 8, .var (114 + t)⟩

def y3 : Cut2 := mkT [] bdA 1642 1649 rsX rgV [] (wsY ++ sp 176 (.lit 56) :: wsK4)
def y4 : Cut2 := mkT [] bdA 1649 1478 rsX (rgV.take 5) [] (wsY ++ wsK4 ++ wsV4)

/-- The tree is complete. -/
def wsZ : List Write := wsF ++ [sp 672 (.ptr 9 0), sp 448 (.lit 1)] ++
  rootW 9 9 (fun i ↦ if i = 8 then 102 else 12 * i + 11) lq ++ wsL ++
  leafW 17 9 8 96 6 ++ [⟨18, 0, 8, .ptr 9 0⟩, ⟨18, 184, 2, .lit 9⟩, ⟨18, 186, 2, .lit 5⟩] ++ wsK4 ++ wsV4 ++
  [⟨18, 40, 8, .lit (ky 107)⟩, ⟨18, 128, 8, .var 307⟩]

def rgZ : List (Reg64 × Sym) := [(.rbx, .lit 108), (.r12, .var 90), (.r13, .lit 210)]

def z0 : Cut2 := mkT [] bdA 1478 0 rsX rgZ [] wsZ

/-- The same place, its regions closed. -/
def z1 : Cut2 := mkT [] bdA 1478 0 [] rgZ [] (wsF ++ [sp 672 (.var 96), sp 448 (.lit 1)])

/-- The regions of the tree. -/
def tree : List (Nat × Nat) := (100, 8) :: (96, 9) :: (List.range 9).map fun i ↦ (101 + i, 10 + i)

/-! ## The checks -/

/-! `run` takes the targets of the jumps as a hint, which the walk checks. The table of the whole code costs the kernel
more than a walk, so here are only the jumps of these directives. -/

/-- The jumps of 1234 to 1479 and of the parts that it uses. -/
def jH : List (Nat × Nat) :=
  [(1239, 1986), (1251, 1261), (1263, 1323), (1267, 1573), (1269, 1331), (1275, 1292), (1280, 1312), (1286, 1277),
  (1289, 1299), (1290, 1461), (1298, 1461), (1309, 1270), (1310, 1317), (1320, 1336), (1321, 1567), (1325, 1573),
  (1330, 1270), (1335, 1567), (1351, 1357), (1354, 1348), (1355, 1374), (1361, 1920), (1369, 1925), (1378, 1903),
  (1384, 1399), (1390, 1794), (1398, 1386), (1403, 1909), (1414, 1253), (1421, 1436), (1429, 1424), (1433, 1441),
  (1434, 1258), (1439, 1258), (1459, 1441), (1460, 1258), (1465, 1341), (1472, 1479), (1581, 1713), (1586, 1592),
  (1591, 1703), (1595, 1915), (1599, 1588), (1605, 1929), (1662, 1779), (1702, 1588), (1706, 1473), (1707, 1479),
  (1712, 2026), (1717, 1473), (1718, 1479), (1785, 1473), (1786, 1479)]

/-- `eCk` and `kCk` by one search for each word. -/
def eF (σs : List (Nat × Sym)) (A B : Cut2) (Sy : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeOkF 18 σs A B 8 Sy lim && edgeCk 912 8 [1] A B σs 8 lim

noncomputable def kF (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2) (Sy : SState)
    (lim clim : List (Nat × Nat × Nat)) : Bool :=
  callOkX 18 [] res resM A B B.rs.length Sy lim clim && callCk 912 8 [1] A B [] res resM Sy lim clim

/-- A condition that says that an open region, `q`, is null. -/
def nullC (n : Nat) : SBool × Bool → Bool
  | (.cmp .eq .W64 (.bin .and .W64 (.ptr q 0) (.ptr q' 0)) (.lit 0), true) => decide (q = q' ∧ 8 ≤ q ∧ q < n)
  | _ => false

/-- The condition that says that ghost `j` is not null. -/
def liveC (j : Nat) : SBool × Bool := (.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0), false)

/-- The ghosts of the regions that a cut closes. -/
def shut (c : List (Nat × Nat)) : List (Nat × Sym) := c.map fun p ↦ (p.1, .ptr p.2 0)

/-- The check of a leaf from `A` at the cut `B`, which closes the regions `c`: or it is for a null node. -/
def cutS (A B : Cut2) (c : List (Nat × Nat)) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => lf.conds.any (nullC A.rs.length) || (decide (i = B.i) &&
      c.all (fun p ↦ decide (A.rs[p.2]?.map (·.1) = some p.1)) && eF (shut c) A B lf.S A.dirty)
  | _ => false

/-- The check of a walk from `A` to the cut `B`, which stops also at `ns`. -/
def toCut (ns : List Nat) (A B : Cut2) (c : List (Nat × Nat)) : Bool :=
  match run code jH (B.i :: ns) A.i A.S with
  | some lv => lv.all (cutS A B c)
  | none => false

/-- The check of a leaf at the call of `l`, with the arguments `rs`, that returns to `B`. -/
noncomputable def callS (A B : Cut2) (l : Label) (rs : List (Reg64 × Sym)) (res : List (Reg64 × Nat))
    (resM clim : List (Nat × Nat × Nat)) (kp : List Write) (lf : Leaf) : Bool :=
  match lf.stop with
  | .call l' i => decide (l' = l ∧ i = B.i ∧ A.ret = B.i) && rs.all (fun q ↦ decide (lf.S.reg q.1 = some q.2)) &&
      kp.all (wordOk [] [] A.toCut A.toCut lf.S) && kF res resM A B lf.S A.dirty clim
  | .at _ => lf.conds.any (nullC A.rs.length)
  | _ => false

/-- The check of a walk from `A` to the call of `l`, with the arguments `rs`, that returns to `B`. -/
noncomputable def toCall (ns : List Nat) (A B : Cut2) (l : Label) (rs : List (Reg64 × Sym)) (res : List (Reg64 × Nat))
    (resM clim : List (Nat × Nat × Nat)) (kp : List Write) : Bool :=
  match run code jH ns A.i A.S with
  | some lv => lv.all (callS A B l rs res resM clim kp)
  | none => false

/-- The check of a leaf after the `malloc` of ghost `j`: at the cut `B`, not null, or at the stop. -/
def newS (A B : Cut2) (j : Nat) (lf : Leaf) : Bool :=
  match lf.stop with
  | .call l i => decide (l = ProverAsm.Runtime.handleAllocErrorLabel ∧ i = A.ret)
  | .at i => decide (i = B.i) && lf.conds.any (fun c ↦ decide (c = liveC j)) &&
      edgeOkF 18 [] A B A.rs.length lf.S A.dirty && edgeCk 912 8 [1] A B [] A.rs.length A.dirty
  | _ => false

def toNew (A B : Cut2) (j : Nat) : Bool :=
  match run code jH [B.i] A.i A.S with
  | some lv => lv.all (newS A B j)
  | none => false

/-- The check of the `malloc` of a leaf and of the test after it. -/
noncomputable def leafCk (j : Nat) : Bool :=
  toCall [1357] (vC j) (uC (j + 1)) "malloc" [(.rdi, .lit 192)] [(.rax, 101 + j)] [] [] [] &&
    toNew (uC (j + 1)) (vC (j + 1)) (101 + j)

/-- The ghosts of four words of the last leaf from `o` on, and the four words of the leaf before it from `o + 56` on. -/
def res4 (o j : Nat) : List (Nat × Nat × Nat) := (List.range 4).map fun t ↦ (18, o + 8 * t, j + t)
def src4 (o : Nat) (v : Nat → Sym) : List Write := (List.range 4).map fun t ↦ ⟨17, o + 56 + 8 * t, 8, v t⟩

/-- The check of the copy of four words. -/
noncomputable def copyCk (A B : Cut2) (o j : Nat) (v : Nat → Sym) : Bool :=
  toCall [] A B "memcpy" [(.rdi, .ptr 18 o), (.rsi, .ptr 17 (o + 56)), (.rdx, .lit 32)] [] (res4 o j) [(18, o, o + 32)]
    (src4 o v)

/-- Key and value `i` of leaf `j` in the last cut. -/
def kS (j i : Nat) : Sym := if j = 9 ∧ i < 4 then .var (110 + i) else .lit (ky (leafAt j + i))
def vS (j i : Nat) : Sym := if j = 9 ∧ i < 4 then .var (114 + i) else .var (200 + (leafAt j + i))

/-- The words of the last cut are those of the tree. -/
def leafZ (j : Nat) : Bool :=
  z0.words.contains ⟨9, 192 + 8 * j, 8, .ptr (lq j) 0⟩ && z0.words.contains ⟨lq j, 0, 8, .ptr 9 0⟩ &&
    z0.words.contains ⟨lq j, 184, 2, .lit j⟩ && z0.words.contains ⟨lq j, 186, 2, .lit (leafLen j)⟩ &&
    (List.range (leafLen j)).all fun i ↦ z0.words.contains ⟨lq j, 8 + 8 * i, 8, kS j i⟩ &&
      z0.words.contains ⟨lq j, 96 + 8 * i, 8, vS j i⟩

def rootZ : Bool := z0.words.contains ⟨9, 0, 8, .lit 0⟩ && z0.words.contains ⟨9, 186, 2, .lit 9⟩ &&
  (List.range 9).all fun i ↦ z0.words.contains ⟨9, 8 + 8 * i, 8, .lit (ky (rootAt i))⟩ &&
    z0.words.contains ⟨9, 96 + 8 * i, 8, .var (200 + rootAt i)⟩

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Tree
