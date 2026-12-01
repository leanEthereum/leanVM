module

public import X86.Auto.RulesHD
public import X86.Auto.Cuts
public import X86.Code.F.Find_first_c2cd4347
public meta import X86.Code.F.Find_first_c2cd4347
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `Sequential::find_first` for `grind_from` (`Find_first_c2cd4347`): the skeleton

`(0..n).find(|&i| batch(w + i).is_some())`: RDI `n`, RSI `batch`'s captures (`&base`, `&lane`, `&from`, `&bits`), RDX
`w`. Named values: `n` (18), the pointers to `from` (19), `lane` (20), `bits` (21), the template (22), `w` (23), the
index `i` (24, born at the head). Heap ranges: the words `from`, `lane` and the byte `bits`, each an element region at
the head. Back from `first_nonce`, its tag (25).
-/

namespace X86.Auto.FindFirst

open X86 X86.Sym X86.Cfg X86.Code.F.Find_first_c2cd4347

@[expose] public section

def named : List (Nat × Sym) :=
  [(18, .var 5), (19, .load 1 16 8), (20, .load 1 8 8), (21, .load 1 24 8), (22, .load 1 0 8), (23, .var 3)]

def heapN : List (Sym × Sym) := [(.var 19, .lit 8), (.var 20, .lit 8), (.var 21, .lit 1)]

def heapE : List (Sym × Sym) := heapN.map fun p => (Skel.substV named p.1, Skel.substV named p.2)

/-- `-1`, the literal. -/
abbrev mOne : Nat := 18446744073709551615

def cE : Cut2H := { toCut2 := Cut2.entry 2928 [(4, 32)] [] [], heap := heapE }

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 2928
  entry := cE
  named := named
  heap := heapN
  locs := [(0, [(.rbp, .lit mOne), (.r15, .bin .add .W64 (.var 24) (.lit mOne)), (.r12, .un .neg .W64 (.var 18))], [])]
  unlocs := [(0, [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r13])]
  cuts := [.head 0 (init := [(24, .lit 0)]) (elems := [(19, 8, 0), (20, 8, 1), (21, 1, 2)])
      (forms := [.bin .shl .W64 (.bin .add .W64 (.var 24) (.var 23)) (.lit 6)]) (stepped := some [24]),
    .call 1 [(.rax, 25)]]

auto_cuts [c1, c2] := sk

end

end X86.Auto.FindFirst
