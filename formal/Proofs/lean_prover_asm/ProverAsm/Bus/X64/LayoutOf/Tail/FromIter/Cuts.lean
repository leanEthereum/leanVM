module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Cuts
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordFromIter

/-!
# The cuts of `from_iter`

The function has a frame of 272 bytes (region 0), the result (region 1) and the GOT slots of `malloc` and `realloc`
(regions 2 and 3). At a cut no other region is open. A step that uses the heap opens some bytes first (`pk`): their
place is the ghost 60.

Ghosts. For the call: 30 the first tuple, 31 their number, 32 the result's buffer. For a tuple: 33 its number, 34 its
forms, 35 their number, 36 the buffer of its coordinates. For a form: 38 its number, 39 the buffer of its sum, 42 the
coordinates in it, 43 its capacity, 40 the terms that remain, 41 the flag that a root was there. In the loops: 50 and 51
the place of the next entry, 52 and 53 that of the entry; 45 to 49, 54, 69 to 71 heights and counters; 55 to 59 an
entry's words; 65 to 68 a coordinate's.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Tail (pushed)
open ProverX64V3Clmul.Bus.LeafCoordFromIter

@[expose] public section

/-- Two places of the frame where the code stores 16 bytes at once. -/
def bd : List (Sym × Nat) := [alignFactAt 0 24 16, alignFactAt 0 56 16]

/-- The entry. -/
def e0 : Cut2 := startC 272 [(.rdi, 24)] ["malloc", "realloc"] 23 [] [] bd

/-- A cut with these registers and these words of the frame. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := e0.rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := e0.words ++ pushed 272 ++ ws
  labels := e0.labels
  ro := e0.ro
  born := []
  dirty := [(0, 0, 272), (1, 0, 24)]
  ret := ret
  bounds := bd

/-- **It, `n` bytes at the ghost 60 open.** -/
def pk0 (A : Cut2) (n : Nat) : Cut2 :=
  { A with
    rs := A.rs ++ [(60, n)]
    born := [4]
    dirty := A.dirty ++ [(4, 0, n)] }

/-- It, with the place written as the code computes it: `x` is `o` before the ghost 60. -/
def pk (A : Cut2) (x : Sym) (o n : Nat) : Cut2 := { pk0 A n with aliases := [(x, 4, -(o : Int))] }

/-- A word of the frame. -/
def fw (o : Nat) (v : Sym) : Write := ⟨0, o, 8, v⟩

/-- The largest capacity that the code accepts. -/
def capW : Write := fw 168 (.lit 288230376151711743)

/-- What the frame has in a tuple. -/
def rowW : List Write := [capW, fw 16 (.var 32), fw 80 (.var 34), fw 144 (.var 31), fw 152 (.var 30), fw 160 (.ptr 1 0),
  fw 176 (.var 35), fw 184 (.var 36), fw 192 (.var 35), fw 200 (.var 36)]

/-- The byte that says that a root was there. -/
def flagW : Write := ⟨0, 15, 1, .lit 1⟩

/-- The sum's `Vec`. -/
def sumW : List Write := [fw 88 (.var 43), fw 96 (.var 42), fw 104 (.var 43), fw 112 (.var 39), fw 120 (.var 42)]

/-- A coordinate's words after its tag. -/
def itW : List Write := [fw 56 (.var 66), fw 64 (.var 67), fw 72 (.var 68)]

/-- The registers in a form. -/
def itR : List (Reg64 × Sym) := [(.rbp, .var 38), (.r11, .var 34), (.r12, .var 33), (.r15, .var 40)]
def itR1 : List (Reg64 × Sym) := itR ++ [(.r14, .var 35)]
def itR2 : List (Reg64 × Sym) := itR1 ++ [(.rax, .var 39)]

/-- The next place and the entry's. -/
def nxR : List (Reg64 × Sym) := [(.r13, .var 50), (.rbx, .var 51)]
def kvR : List (Reg64 × Sym) := [(.rcx, .var 52), (.rdx, .var 53)]

/-! ## The two outer loops -/

def c23 : Cut2 := mk 23 [(.rax, .var 32), (.rbx, .ptr 1 0), (.r14, .var 30), (.r12, .var 29)] []
 592
def c68 : Cut2 := mk 68 [(.rax, .var 30), (.rdi, .ptr 1 0), (.rdx, .var 31), (.r13, .var 32), (.r12, .var 33),
  (.rcx, .lit 9223372036854775800)] [capW] 598

/-- Before the `malloc` of a tuple's buffer: its bytes are the ghost 29. -/
def c82 : Cut2 := mk 82 [(.rbp, .var 29), (.r14, .var 35), (.r12, .var 33), (.r13, .var 32)]
  [capW, fw 80 (.var 34), fw 144 (.var 31), fw 152 (.var 30), fw 160 (.ptr 1 0)] 84

def c84 : Cut2 := mk 84 [(.rax, .var 36), (.r14, .var 35), (.r12, .var 33), (.r13, .var 32)]
  [capW, fw 80 (.var 34), fw 144 (.var 31), fw 152 (.var 30), fw 160 (.ptr 1 0)]
 598
def c129 : Cut2 := mk 129 [(.rbp, .var 38), (.r11, .var 34), (.r12, .var 33), (.r14, .var 35)] rowW

/-- The coordinate goes to its place. -/
def c117 : Cut2 := mk 117 [(.rbx, .var 65), (.rbp, .var 38), (.r11, .var 34), (.r12, .var 33), (.r14, .var 35),
  (.r13, .var 32)] (rowW ++ itW)

def c513 : Cut2 := mk 513 [(.r14, .var 35), (.r13, .var 32), (.r12, .var 33)] rowW

/-! ## The first coefficient that is not zero -/

def lz : Cut2 := mk 159 (itR1 ++ [(.rax, .var 44), (.rbx, .var 45), (.r13, .lit 0), (.rdi, .var 41)]) rowW 577
def ed : Cut2 := mk 159 (itR1 ++ nxR ++ [(.rax, .lit 0), (.rdi, .var 41)]) (flagW :: rowW) 577
def c184 : Cut2 := mk 184 (itR1 ++ [(.r13, .var 50), (.rdx, .var 46), (.rcx, .var 47), (.rbx, .var 45)])
  (flagW :: rowW)
def u1 (j : Nat) : Cut2 := mk (if j = 0 then 202 else 203 + j)
  (itR1 ++ [(.rax, .var 48), (if j = 0 then .r13 else .rcx, .var 50)]) (flagW :: rowW)
def c213 : Cut2 := mk 213 (itR1 ++ [(.r13, .var 50)]) (flagW :: rowW)
def c220 : Cut2 := mk 220 (itR1 ++ [(.r13, .var 50), (.rax, .var 49)]) (flagW :: rowW) 558
def c227 : Cut2 := mk 227 (itR1 ++ kvR ++ [(.r13, .var 52), (.rax, .var 49)]) (flagW :: rowW)
def c229 : Cut2 := mk 229 (itR1 ++ kvR ++ [(.rax, .var 49)]) (flagW :: rowW)
def c239 : Cut2 := mk 239 (itR1 ++ kvR ++ [(.rsi, .var 54), (.r8, .var 46), (.rdi, .var 47), (.rax, .var 49)])
  (flagW :: rowW)
def u2 (j : Nat) : Cut2 := mk (if j = 0 then 250 else 251 + j)
  (itR1 ++ kvR ++ [(if j = 0 then .rsi else .rax, .var 50), (.rdi, .var 48)]) (flagW :: rowW)
def c147 : Cut2 := mk 147 (itR1 ++ kvR ++ nxR) (flagW :: rowW)

/-- The words of an entry whose coefficient is not zero, and its key. -/
def enR (r : Reg64) : List (Reg64 × Sym) := itR ++ nxR ++ [(.rcx, .var 52), (r, .var 55), (.rdx, .var 56),
  (.r8, .var 57), (.r9, .var 58)]
def keR : List (Reg64 × Sym) := itR ++ nxR ++ [(.rcx, .var 59), (.rdx, .var 56)]

def c272 : Cut2 := mk 272 (enR .rsi) (flagW :: rowW) 546
def c282 : Cut2 := mk 282 (keR ++ [(.rax, .lit 8)]) (flagW :: rowW)
def c291 : Cut2 := mk 291 keR (flagW :: rowW)

/-- Before the `malloc` of the sum's buffer. -/
def c311 : Cut2 := mk 311 (itR ++ nxR ++ [(.r14, .var 65)]) (flagW :: rowW ++ itW) 313
def c313 : Cut2 := mk 313 ([(.rbp, .var 38), (.r12, .var 33), (.r15, .var 40)] ++ nxR ++
  [(.rax, .var 39), (.r14, .var 65)]) (flagW :: rowW ++ itW) 587

/-! ## The coefficients after it -/

def sW : List Write := flagW :: rowW ++ sumW

def c349 : Cut2 := mk 349 (itR2 ++ nxR ++ [(.rsi, .var 41)]) sW 582
def c359 : Cut2 := mk 359 (itR2 ++ [(.r13, .var 50), (.rsi, .var 49), (.r8, .var 69)]) sW 562
def c369 : Cut2 := mk 369 (itR2 ++ kvR ++ [(.r13, .var 52), (.rsi, .var 49), (.rdi, .var 70), (.r9, .var 71),
  (.r8, .var 69)]) sW
def c381 : Cut2 := mk 381 (itR2 ++ kvR ++ [(.r8, .var 54), (.r10, .var 46), (.r9, .var 47), (.rsi, .var 49),
  (.rdi, .var 70)]) sW
def u3 (j : Nat) : Cut2 := mk (if j = 0 then 391 else 392 + j)
  (itR2 ++ kvR ++ [(if j = 0 then .r8 else .rdi, .var 50), (.rsi, .var 48)]) sW
def c338 : Cut2 := mk 338 (itR2 ++ kvR ++ nxR) sW
def c414 : Cut2 := mk 414 (enR .rdi ++ [(.rax, .var 39)]) sW 554
def c424 : Cut2 := mk 424 (keR ++ [(.rax, .var 39), (.rsi, .lit 8)]) sW
def c433 : Cut2 := mk 433 (keR ++ [(.rax, .var 39)]) sW

/-- After the coordinate's words. -/
def c453 : Cut2 := mk 453 (itR ++ nxR ++ [(.rax, .var 39), (.r14, .var 65)]) (sW ++ itW)
def c481 : Cut2 := mk 481 (itR ++ nxR ++ [(.rax, .var 39), (.r14, .var 65), (.rsi, .var 42)]) (sW ++ itW)

/-- The sum's buffer is full: before the new capacity, before `realloc` (44 is the new capacity), and after it (64 is
the new buffer). -/
def c457 : Cut2 := mk 457 (itR ++ nxR ++ [(.rax, .var 39), (.r14, .var 65), (.rsi, .var 42), (.rcx, .var 43)])
  (sW ++ itW)
def c467 : Cut2 := mk 467 ([(.r11, .var 34), (.r12, .var 33), (.r15, .var 40)] ++ nxR ++
  [(.r14, .var 65), (.rcx, .var 44)])
  (sW ++ itW ++ [fw 128 (.var 38)]) 473
def c473 : Cut2 := mk 473 ([(.r12, .var 33), (.r15, .var 40)] ++ nxR ++ [(.rax, .var 64), (.r14, .var 65)])
  (flagW :: rowW ++ itW ++ [fw 128 (.var 38), fw 88 (.var 44), fw 96 (.var 42), fw 120 (.var 42)]) 538

/-- One coordinate: it is the form's, and the sum's buffer goes. -/
def c502 : Cut2 := mk 502 [(.rbp, .var 38), (.r12, .var 33), (.r14, .var 35)]
  (rowW ++ [fw 24 (.var 43), fw 32 (.var 39), fw 40 (.lit 0)])
def c508 : Cut2 := mk 508 [(.rbx, .var 65), (.rbp, .var 38), (.r12, .var 33), (.r14, .var 35)]
  (rowW ++ itW ++ [fw 24 (.var 43), fw 32 (.var 39), fw 40 (.lit 0)]) 511
def c511 : Cut2 := mk 511 [(.rbx, .var 65), (.rbp, .var 38), (.r12, .var 33), (.r14, .var 35), (.r13, .var 32)]
  (rowW ++ itW)

/-- The cuts' directives. -/
def cuts : List Nat := [23, 43, 68, 82, 84, 117, 129, 147, 159, 184, 202] ++ (List.range 7).map (204 + ·) ++
  [213, 220, 227, 229, 239, 250] ++ (List.range 7).map (252 + ·) ++ [272, 282, 291, 311, 313, 338, 349, 359, 369, 381,
  391] ++ (List.range 7).map (393 + ·) ++ [414, 424, 433, 453, 457, 467, 473, 481, 502, 508, 511, 513]

end

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
