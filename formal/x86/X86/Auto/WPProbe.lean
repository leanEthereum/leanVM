module

public import X86.Auto.Cuts
public import X86.Auto.Leaf
public import X86.Code.F.Wire_write_phase_ae44136f
public meta import X86.Code.F.Wire_write_phase_ae44136f
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `write_phase` (`Wire_write_phase_ae44136f`): a skeleton probe

Named values: `n` (18, RDX), the slice `ps` (19, RSI), the turn `i` of the insertion loop (20, born at its head).
Regions: `out`'s header (RDI, 24 bytes) and, at the entry, the first path (RSI, 56 bytes: the asserts read its height
and width); the slice's `56 n` bytes are a heap range. Cuts: the first of the 16 loop heads (the insertion into
`distinct`), path `i` carved there.

The entry's walk decides (four traps, the head). The head's template locates neither the path pointer `ps + 56 i`
(R15) nor `distinct`'s pointer as a named value (R12 is the literal `8`, the empty `Vec`'s dangling pointer at the
first edge), so the head's walk is stuck at `movq 48(%r15), %rax`. See scratchpad/auto-feedback.md.
-/

namespace X86.Auto.WPProbe

open X86 X86.Sym X86.Cfg X86.Code.F.Wire_write_phase_ae44136f

@[expose] public section

def named : List (Nat × Sym) := [(18, .var 3), (19, .var 4)]

def cE : Cut2H := entryCut code jumps 224 [(5, 24)]

/-- The slice's `56 n` bytes, at the entry (over the registers) and after (over the named values). -/
def slice0 : Sym × Sym := (.var 4, .bin .mul .W64 (.var 3) (.lit 56))
def slice : Sym × Sym := (.var 19, .bin .mul .W64 (.var 18) (.lit 56))

/-- Path `i`, `ps + 56 i`. -/
def pathX : Sym := .bin .add .W64 (.var 19) (.bin .mul .W64 (.var 20) (.lit 56))

/-- The slice a heap range at the entry, path 0 carved from it (the asserts read it), the insertion loop's head. -/
def sk : Skel where
  code := code
  jumps := jumps
  fsz := 224
  entry := cE
  named := named
  heap := [slice]
  regions := [(5, 24)]
  cuts := [.heapAdd 0 slice0, .carve 1 21 (.var 4) 56 0,
    .head 0 (some [slice]) [(20, .lit 0)] [] [pathX], .carve 3 22 pathX 56 0]

auto_cuts [cS, c0, cH, cP] := sk

auto_walk wE := run code jumps (heads code jumps) c0.i c0.toCut2.S
theorem headOk : nextOkH ([(20, .lit 0)] ++ named) c0 cH wE.S4 = true := by decide +kernel

auto_walk wP := run code jumps (heads code jumps) cP.i cP.toCut2.S


end

end X86.Auto.WPProbe
