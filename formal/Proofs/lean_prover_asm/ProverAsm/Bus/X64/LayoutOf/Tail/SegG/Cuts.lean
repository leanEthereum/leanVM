module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1047 to 1234: the cuts of the offsets, the sum and the pairs

The number of columns is 108 at this place, so the loops over them have no test on an unknown value: the walks do all
rounds. Only the two tests that the buffers are apart, before the copy with vectors, are open.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Pairs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree (ky liveC shut)
open ProverAsm.Bus.X64.LayoutOf.Tail.Filter

@[expose] public section

/-- The constants of the sum, in regions 8 and 9: 63 and 1. -/
def cs : List (Label × Nat) := [(".LCPI327_20", 8), (".LCPI327_21", 8)]
def csW : List Write := [⟨8, 0, 8, .lit 63⟩, ⟨9, 0, 8, .lit 1⟩]

def rgA : List (Reg64 × Sym) := [(.r12, .var 90), (.r15, .lit 108), (.rbp, .var 97)]
def wsA : List Write := wsS ++ [sp 304 (.var 98), sp 312 (.lit 210)]

/-- After `stack_offsets`: the offsets' `Vec` at 16 has capacity 101, buffer 99, length 102, the log-size is ghost 94.
-/
def o0 : Cut2 := mkT [] bdA 1053 0 [] rgA [] (wsA ++ [sp 120 (.var 92), sp 16 (.var 101), sp 24 (.var 99),
  sp 32 (.var 102), sp 40 (.var 94)])

/-- The capacity and the length are 108. -/
def wsB : List Write := wsA ++ [sp 120 (.var 92), sp 16 (.lit 108), sp 24 (.var 99), sp 32 (.lit 108),
  sp 40 (.var 94)]
def o1 : Cut2 := mkT [] bdA 1053 0 [] rgA [] wsB
def o1Ck : Bool := o1.words.all fun w ↦ o0.words.contains w || decide (w = sp 16 (.lit 108) ∨ w = sp 32 (.lit 108))

/-- With the constants, before and after they are known. -/
def s0 : Cut2 := mkT cs bdA 1053 1172 [] rgA [] wsB
def s1 : Cut2 := { s0 with words := s0.words ++ csW }

/-- The sizes open: region 10. -/
def s2 : Cut2 := mkT cs bdA 1053 1172 [(92, 864)] rgA []
  (wsA ++ [sp 16 (.lit 108), sp 24 (.var 99), sp 32 (.lit 108), sp 40 (.var 94)] ++ csW)
def siW : List Write := (List.range 108).map fun i ↦ ⟨10, 8 * i, 8, .var (400 + i)⟩
def s3 : Cut2 := { s2 with words := s2.words ++ (sp 120 (.ptr 10 0) :: siW) }

/-- After the sum, ghost 95. -/
def s4 : Cut2 := mkT cs bdA 1146 1173 [] ((.rdi, .var 95) :: (.r13, .lit 108) :: rgA) [] wsB

/-- What the frame keeps from the pairs on. -/
def wsP : List Write := wsA ++ [sp 384 (.lit 108), sp 120 (.var 92), sp 744 (.var 94), sp 752 (.var 95)]
def rgP : List (Reg64 × Sym) := [(.r12, .var 90), (.r13, .lit 108), (.r14, .lit 1728), (.rbp, .var 97)]
def rgQ : List (Reg64 × Sym) := (.rbx, .lit 108) :: (.r15, .var 99) :: rgP

/-- After the `malloc` of the pairs, ghost 93, and after its test. -/
def p0 : Cut2 := mkT cs bdA 1173 1164 [] ((.rax, .var 93) :: rgQ) [] wsP
def p1 : Cut2 := mkT cs bdA 1176 0 [] rgQ [] (wsP ++ [sp 176 (.var 93)])

/-- The columns, the offsets and the pairs open: regions 10, 11, 12. -/
def p2 : Cut2 := mkT cs bdA 1176 0 [(97, 864), (99, 864), (93, 1728)] [(.r12, .var 90), (.r13, .lit 108),
  (.r14, .lit 1728), (.rbx, .lit 108), (.r15, .ptr 11 0), (.rbp, .ptr 10 0)] [] wsP
def ioW : List Write := (List.range 108).flatMap fun i ↦ [⟨10, 8 * i, 8, .lit (ky i)⟩, ⟨11, 8 * i, 8, .var (700 + i)⟩]
def p3 : Cut2 := { p2 with words := p2.words ++ (sp 176 (.ptr 12 0) :: ioW) }

/-- The pairs. -/
def prW : List Write := (List.range 108).flatMap fun i ↦
  [⟨12, 16 * i, 8, .lit (ky i)⟩, ⟨12, 16 * i + 8, 8, .var (700 + i)⟩]

/-- After the copy, after the `free` of the columns, and after the `free` of the offsets. -/
def p4 : Cut2 := mkT cs bdA 1216 1222 [] rgQ [] (wsP ++ [sp 176 (.var 93)])
def f1 : Cut2 := mkT cs bdA 1222 1228 [] rgQ [] (wsP ++ [sp 176 (.var 93)])
def f2 : Cut2 := mkT cs bdA 1228 2040 [] rgP [] (wsP ++ [sp 176 (.var 93)])

/-- After the sort. -/
def f3 : Cut2 := mkT cs bdA 2040 0 [] rgP [] (wsP ++ [sp 176 (.var 93)])
def f4 : Cut2 := mkT cs bdA 1234 1238 [] [(.r13, .lit 108), (.r14, .lit 1728), (.rbp, .var 97)] [] ws1234

/-- The jumps, a hint for the walks. -/
def jG : List (Nat × Nat) := [(1055, 1062), (1057, 1065), (1061, 1135), (1064, 1145), (1067, 1072), (1071, 1113),
  (1099, 1084), (1109, 1145), (1112, 1135), (1127, 1121), (1134, 1145), (1144, 1138), (1158, 1165), (1164, 2026),
  (1169, 1213), (1175, 2028), (1177, 1512), (1182, 1190), (1192, 1216), (1211, 1199), (1212, 1216), (1218, 1222),
  (1224, 1228), (1230, 1466), (1233, 1948), (1528, 1179), (1530, 1179), (1563, 1540), (1565, 1179), (1566, 1216),
  (1950, 2035), (2030, 1160), (2040, 1234)]

/-! ## The sum -/

/-- `2` to the power of ghost `j`, as the code computes it. -/
def shS (j : Nat) : Sym := .ite (.cmp .ult .W64 (.bin .and .W64 (.lit 63) (.var j)) (.lit 64))
  (.bin .shl .W64 (.lit 1) (.bin .and .W64 (.lit 63) (.var j))) (.lit 0)

/-- The value of `x`, as the code gets it from its two halves. -/
def dwS (x : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32))

/-- The ghosts of a sum of such powers. -/
def ghs : Sym → Option (List Nat)
  | .lit 0 => some []
  | .bin .add .W64 a b => match ghs a, ghs b with
    | some l, some l' => some (l ++ l')
    | _, _ => none
  | .bin .or w (.un o v a) b => if .bin .or w (.un o v a) b = dwS a then ghs a else none
  | .ite c (.bin o w a (.bin o' w' b (.var j))) d =>
    if .ite c (.bin o w a (.bin o' w' b (.var j))) d = shS j then some [j] else none
  | _ => none

/-- What the code computes in RDI. -/
def sumE : Sym := match run code jG [1146] s3.i s3.S with
  | some [lf] => (lf.S.reg .rdi).getD (.lit 0)
  | _ => .lit 0

def sumCk : Bool := match ghs sumE with
  | some l => decide (l.Perm ((List.range 108).map (400 + ·)))
  | none => false

def sgS : List (Nat × Sym) := (95, sumE) :: shut [(92, 10)]

/-- The result of `stack_offsets`: capacity, buffer, length, log-size. -/
def reO : List (Nat × Nat × Nat) := [(0, 24, 101), (0, 32, 99), (0, 40, 102), (0, 48, 94)]

/-- The pairs are known, a word whole or from its two halves. -/
def prCk (Sy : SState) : Bool := prW.all fun w ↦ wordOkF 18 [] p3.toCut p3.toCut Sy w ||
  wordOkF 18 [] p3.toCut p3.toCut Sy { w with v := dwS w.v }

/-- The columns' capacity is 0. -/
def noC : List (SBool × Bool) := [(.cmp .eq .W64 (.var 98) (.lit 0), true)]

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Pairs
