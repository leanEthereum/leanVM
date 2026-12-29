module

public import ProverAsm.Bus.X64.LayoutOf.Tail.CutsD
public import ProverAsm.Bus.X64.LayoutOf.Tail.Borders
import ProverAsm.Heavy

/-!
# `layout_of`, directives 584 to 763: the cuts of the columns' sizes

The verifier's `tables()` gives each table's number of columns. The code appends as many copies of the table's height to
the six sizes of the framework's columns. The cuts are for the tables `j` from 0 to 5, one by one: the number of columns
and the length before are literals.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Body (veW)

set_option Elab.async false

@[expose] public section

/-- The columns of table `j`, and the length of the sizes before it. -/
def wdT (j : Nat) : Nat := [15, 15, 8, 15, 14, 137].getD j 0
def lnT (j : Nat) : Nat := [6, 21, 36, 44, 59, 73, 210].getD j 0

/-- What this part keeps. -/
def wsE : List Write := kW ++ hdW

/-- Before `tables()`. -/
def e584 : Cut2 := mkT [] bdA 584 587 [] [] [] wsE

/-- After it: capacity 90, buffer 91. -/
def e587 (n : Sym) : Cut2 := mkT [] bdA 587 592 [] [] [] (wsE ++ veW 248 (.var 90) (.var 91) n)
def wsE1 : List Write := wsE ++ veW 248 (.var 90) (.var 91) (.lit 6)

/-- The block of the six sizes. -/
def e592 : Cut2 := mkT [] bdA 592 1942 [] [(.rax, .var 125), (.rbx, .var 75), (.r14, .var 91), (.r15, .lit 6)] [] wsE1
def e594 : Cut2 := mkT [] bdA 594 0 [(125, 48)] [(.rax, .ptr 8 0), (.rbx, .var 75), (.r14, .var 91), (.r15, .lit 6)] []
  wsE1

/-- What the loop keeps, slot 8 apart: the sizes' capacity 124 and buffer 125, the end of the tables 126. -/
def wsE1' : List Write := (wsE.filter fun w ↦ decide (w.off ≠ 16)) ++ veW 248 (.var 90) (.var 91) (.lit 6)
def wsE2 (n : Nat) : List Write := wsE1' ++ [sp 16 (.var 124), sp 24 (.var 125), sp 32 (.lit n), sp 352 (.lit 6),
  sp 416 (.var 91), sp 208 (.var 126)]

/-- The loop's head for table `j`, at ghost 123. -/
def e622 (j : Nat) : Cut2 := mkT [] bdA 622 0 [] [(.r12, .var 123), (.r15, .lit (lnT j))] []
  (wsE2 (lnT j) ++ [sp 8 (.var 125)])

/-- The table's words, the ghosts from 140 on but for the number of columns and the opcode. -/
def tbW (j : Nat) : List Write := (List.range 13).map fun i ↦ ⟨8, 8 * i, 8, if i = 2 then .lit (wdT j) else
  if i = 12 then .lit j else .var (140 + i)⟩
def o622 (j : Nat) : Cut2 := mkT [] bdA 622 0 [(123, 104)] [(.r12, .ptr 8 0), (.r15, .lit (lnT j))] []
  (wsE2 (lnT j) ++ [sp 8 (.var 125)])
def p622 (j : Nat) : Cut2 := mkT [] bdA 622 0 [(123, 104)] [(.r12, .ptr 8 0), (.r15, .lit (lnT j))] []
  (wsE2 (lnT j) ++ [sp 8 (.var 125)] ++ tbW j)

/-- The registers of a round. -/
def rgE (j : Nat) (tb : Sym) : List (Reg64 × Sym) := [(.rbp, .lit (wdT j)), (.rbx, .lit (8 * wdT j)), (.r12, tb),
  (.r15, .lit (lnT j))]

/-- After the test of the height: before `calloc` and before `malloc`. -/
def b622 (j i r : Nat) : Cut2 := mkT [] bdA i r [(123, 104)] ((.r14, .var (70 + j)) :: rgE j (.ptr 8 0)) []
  (wsE2 (lnT j) ++ [sp 8 (.var 125)] ++ tbW j)

/-- After `malloc` and after `calloc`: the new block is ghost 127. -/
def e636 (j i : Nat) : Cut2 := mkT [] bdA i 2007 [(123, 104)] ((.rax, .var 127) :: (.r14, .var (70 + j)) ::
  rgE j (.ptr 8 0)) [] (wsE2 (lnT j) ++ [sp 8 (.var 125)] ++ tbW j)

/-- The block open. -/
def e638 (j : Nat) : Cut2 := mkT [] bdA 638 0 [(127, 8 * wdT j)] ((.rax, .ptr 8 0) :: (.r14, .var (70 + j)) ::
  rgE j (.var 123)) [] (wsE2 (lnT j) ++ [sp 8 (.var 125)])

/-- The copies made. -/
def e710 (j : Nat) : Cut2 := mkT [] bdA 710 737 [] ((.r13, .var 127) :: rgE j (.var 123)) []
  (wsE2 (lnT j) ++ [sp 8 (.var 125)])
def e737 (j : Nat) : Cut2 := mkT [] bdA 737 0 [] ((.r13, .var 127) :: rgE j (.var 123)) [] (wsE2 (lnT j))

/-- Room for them. -/
def e715 (j : Nat) : Cut2 := mkT [] bdA 715 0 [] ((.r13, .var 127) :: rgE j (.var 123)) []
  (wsE2 (lnT j) ++ [sp 8 (.var 125)])
def o715 (j : Nat) : Cut2 := mkT [] bdA 715 722 [(130, 8 * wdT j)] ((.r13, .var 127) :: rgE j (.var 123)) []
  (wsE2 (lnT j) ++ [sp 8 (.var 125)])

/-- The copied words are the ghosts from 200 on. -/
def cpW (j : Nat) : List Write := (List.range (wdT j)).map fun i ↦ ⟨8, 8 * i, 8, .var (200 + i)⟩
def e722 (j : Nat) : Cut2 := mkT [] bdA 722 726 [(130, 8 * wdT j)] ((.r13, .var 127) :: rgE j (.var 123)) []
  (wsE2 (lnT j) ++ [sp 8 (.var 125)] ++ cpW j)
def e726 (j : Nat) : Cut2 := mkT [] bdA 726 0 [(130, 8 * wdT j)] [(.r12, .var 123), (.r15, .lit (lnT (j + 1)))] []
  (wsE2 (lnT (j + 1)) ++ [sp 8 (.var 125)] ++ cpW j)

/-- After the loop. -/
def e741 : Cut2 := mkT [] bdA 741 0 [] [(.r15, .lit 210)] [] (wsE2 210)
def rg746 : List (Reg64 × Sym) := [(.rax, .var 133), (.r12, .var 125), (.r13, .lit 210)]
def e746 : Cut2 := mkT [] bdA 746 759 [] rg746 [] (wsE2 210)

/-- The tables dropped; ghost 133 is the register that has the flag. -/
def e759 : Cut2 := mkT [] bdA 759 763 [] [(.r14, .var 91), (.r12, .var 125), (.r13, .lit 210)] []
  (wsE1' ++ [sp 16 (.var 124), sp 8 (.var 125), ⟨0, 124, 4, .un .trunc .W32 (.var 133)⟩])
def e763 : Cut2 := mkT [] bdA 763 0 [] [(.r12, .var 125), (.r13, .lit 210)] []
  (wsE1' ++ [sp 8 (.var 125), ⟨0, 124, 4, .un .trunc .W32 (.var 133)⟩])
def k763 : Cut2 := mkT [] bdA 763 0 [] [(.r12, .var 125), (.r13, .lit 210)] []
  (wsE1' ++ [sp 8 (.var 125), ⟨0, 124, 1, .lit 0⟩])

/-! ## The walks -/

def tA := run code J [] e584.i e584.S
def tB := run code J [] (e587 (.lit 6)).i (e587 (.lit 6)).S
def tC := run code J [594] e592.i e592.S
def tD := run code J [622] e594.i e594.S
def tE (j : Nat) := run code J [631, 653] (p622 j).i (p622 j).S
def tE0 (j : Nat) := run code J [] (b622 j 653 659).i (b622 j 653 659).S
def tE1 (j : Nat) := run code J [] (b622 j 631 636).i (b622 j 631 636).S
def tF (j : Nat) := run code J [638] (e636 j 636).i (e636 j 636).S
def tG (j : Nat) := run code J [710] (e636 j 659).i (e636 j 659).S
def tH (j : Nat) := run code J [710] (e638 j).i (e638 j).S
def tI (j : Nat) := run code J [715] (e710 j).i (e710 j).S
def tJ (j : Nat) := run code J [715] (e737 j).i (e737 j).S
def tK (j : Nat) := run code J [] (o715 j).i (o715 j).S
def tL (j : Nat) := run code J [] (e722 j).i (e722 j).S
def tM (j : Nat) := run code J [622, 741] (e726 j).i (e726 j).S
def tN := run code J [746] e741.i e741.S
def tO := run code J [] e746.i e746.S
def tP := run code J [763] e759.i e759.S

end

end ProverAsm.Bus.X64.LayoutOf.Tail
