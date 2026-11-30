module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance_bdf7219a
public meta import X86.Code.F.Leaf_prove_balance_bdf7219a
public meta import X86.Sym

/-!
# `prove_balance`: walk `wL`, a layer's tops popped (779 to `memcpy`)

From `.L…_102` (779) with both inner loops unrolled (their counters are literals): the levels' references at frame
672, the step (`stepS`, from R12 and `mu`'s low bit), the three tops popped (each `len - 1` written back, its 48 bytes
copied to frame `672 + 48 t`), then `memcpy(frame 400, frame 672, 144)`. Region 0 is the frame from `B - 32`; region
`t + 1` is tree `t`'s top, at `ptr + 48 (len - 1)` (both orders of the sum the executor builds). Six leaves trap: an
empty level, a `None` top.
-/

namespace X86.Pilot.LeafBalanceLW

open X86.Sym X86.Code.F.Leaf_prove_balance_bdf7219a

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Tree `t`'s levels' length, pointer; the top's offset; its address, both orders. -/
def lenS (t : Nat) : Sym := .load 0 (1776 + 24 * t) 8
def offS (t : Nat) : Sym := .bin .shl .W64 (.bin .add .W64 (.bin .sub .W64 (lenS t) (.lit 1))
  (.bin .mul .W64 (.bin .sub .W64 (lenS t) (.lit 1)) (.lit 2))) (.lit 4)
def elA (t : Nat) : Sym := .bin .add .W64 (.load 0 (1768 + 24 * t) 8) (offS t)
def elB (t : Nat) : Sym := .bin .add .W64 (offS t) (.load 0 (1768 + 24 * t) 8)

/-- The start: the frame, the three tops. -/
def SL : SState := ((((((((init [2400, 48, 48, 48] [(.rsi, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias
  (elA 0) 1 0).withAlias (elB 0) 1 0).withAlias (elA 1) 2 0).withAlias (elB 1) 2 0).withAlias (elA 2) 3 0).withAlias
  (elB 2) 3 0)

/-- R12 nonzero; `mu` even. -/
def ne12 : Sym := .ite (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0))) (.lit 1) (.lit 0)
def ev80 : Sym := .ite (.cmp .eq .W8 (.bin .and .W8 (.load 0 112 1) (.lit 1)) (.lit 0)) (.lit 1) (.lit 0)

/-- The step the walk computes: one more than either. -/
def stepS : Sym := .bin .add .W64 (.un (.zext .W8) .W32 (.bin .merge .W8 (.bin .merge .W8 (.lit 3) ne12)
  (.bin .or .W8 (.bin .merge .W8 (.lit 3) ne12) (.bin .merge .W8 (.ptr 0 1832) ev80)))) (.lit 1)

/-- The tops' words copied: word `o` of top `t` at frame `672 + 48 t + 8 o`. -/
def copied (S : SState) : Bool :=
  (List.range 3).all fun t => (List.range 6).all fun o =>
    loadSym S.mem 0 (704 + 48 * t + 8 * o) 8 == .load (t + 1) (8 * o) 8

end

end X86.Pilot.LeafBalanceLW
