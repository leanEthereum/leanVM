module

public import X86.Auto.Cuts
public import X86.Code.F.Layer_mul_add_db2c0601
public meta import X86.Code.F.Layer_mul_add_db2c0601
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `keccak_gkr::layer::mul_add` (`Layer_mul_add_db2c0601`): the skeleton

`acc[i + t] += a[i] * b[t]`. Named values: `a` (18), `acc` (19), `b` (20), `b.len()` (21), `acc.len()` (22), `a`'s
end (23), the row `i` (24, born at the outer head), `a[i]` (25, carved), `a[i]`'s words (26, 27) and the row's length
in bytes (28), born at the inner head with the turn `t` (29), `b[t]` (30, carved), the product's words (31, 32), `acc[i
+ t]` (33, carved), `acc.len() - i` (34, born at the outer head). Heap ranges: `a`, `b`, `acc`, stated at the entry.
-/

namespace X86.Auto.LMA

open X86 X86.Sym X86.Cfg X86.Code.F.Layer_mul_add_db2c0601

@[expose] public section

def named : List (Nat × Sym) := [(18, .var 3), (19, .var 5), (20, .var 8), (21, .var 9), (22, .var 4),
  (23, .bin .add .W64 (.var 3) (.bin .shl .W64 (.var 2) (.lit 4)))]

def x16 (x : Sym) : Sym := .bin .shl .W64 x (.lit 4)

/-- `a`, `b`, `acc` over the named values. -/
def heapN : List (Sym × Sym) :=
  [(.var 18, .bin .sub .W64 (.var 23) (.var 18)), (.var 20, x16 (.var 21)), (.var 19, x16 (.var 22))]

/-- The same at the entry. -/
def heapE : List (Sym × Sym) := heapN.map fun p => (Skel.substV named p.1, Skel.substV named p.2)

def aiX : Sym := .bin .add .W64 (.var 18) (.bin .mul .W64 (.var 24) (.lit 16))
def btX : Sym := .bin .add .W64 (.var 20) (.bin .mul .W64 (.var 29) (.lit 16))
def ctX : Sym := .bin .add .W64 (.var 19) (.bin .mul .W64 (.bin .add .W64 (.var 24) (.var 29)) (.lit 16))

/-- `min(b.len(), acc.len() - i)`, `acc.len() - i` the named value 34. -/
def minX : Sym := .ite (.cmp .ult .W64 (.var 21) (.var 34)) (.var 21) (.var 34)

def cE : Cut2H := { toCut2 := Cut2.entry 96 [] [] [], heap := heapE }

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 96
  entry := cE
  named := named
  heap := heapN
  stepped := some []
  cuts := [.head 0 none [(24, .lit 0), (34, .var 4)] [] [aiX, .bin .add .W64 (.var 19) (.bin .add .W64 (.lit 8)
      (.bin .mul .W64 (.var 24) (.lit 16))), .var 34],
    .carve 1 25 aiX 16 0,
    .head 1 none [(26, .load 1 0 8), (27, .load 1 8 8), (28, x16 minX), (29, .lit 0)] []
      [.bin .mul .W64 (.var 29) (.lit 16)],
    .carve 3 30 btX 16 1,
    .call 4 [(.rax, 31), (.rdx, 32)],
    .carve 5 33 ctX 16 2]

/-- The proof's edge decisions after the entry into the head at `i` (outer 17, inner 28): every named value but the
ones the loop steps kept as it is. The skeleton's `stepped := some []`: each value a loop steps is born at its head. -/
def keepσ (i : Nat) : List (Nat × Sym) :=
  ((List.range 17).map (· + 18)).filterMap fun j =>
    if (if i == 17 then [24, 34] else [29]).contains j then none else some (j, .var j)

auto_cuts [cO, cA, cI, cB, cK, cC] := sk

end

end X86.Auto.LMA
