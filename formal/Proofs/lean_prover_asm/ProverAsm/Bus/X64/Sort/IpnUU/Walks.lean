module

public import ProverAsm.Bus.X64.Sort.IpnUU.Cuts
public import ProverAsm.Bus.X64.Sort.Ipn16Rev
public import ProverAsm.Bus.X64.Sort.InsUU.Facts
public import ProverAsm.Commit.X64.Finish.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.IpnUU.Cuts
public meta import ProverAsm.Bus.X64.Sort.Ipn16Rev
public meta import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt

/-!
# `ipnsort<(usize, usize)>`'s walks

The scan's cuts are `IpnUU.Cuts`'; the reverse's `Ipn16`'s (`revCode`), at directives 75 and 93, in the frame of the
pushed RBX.
-/

namespace ProverAsm.Bus.X64.Sort.IpnUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort.Ipn16
open ProverX64V3Clmul.Std.UsizeUsizeLt

set_option Elab.async false

@[expose] public section

/-- The frame at the reverse: the pushed RBX and the return address. -/
def frame : Ipn16.Frame := ⟨8, saved, pushW, 75, 93⟩

/-- The reverse's cuts. -/
abbrev rv : Cut2 := Ipn16.rv frame

/-- The last swap's. -/
abbrev tl : Cut2 := Ipn16.tl frame

/-- The cuts' directives. -/
def cuts : List Nat := [1, 16, 36, 58, 75, 93]

sym_walk wEntry := run code jumpTargets cuts entry.i entry.S

sym_walk wC0 := run code jumpTargets cuts c0.i c0.S

sym_walk wDn := run code jumpTargets cuts dn.i dn.S

sym_walk wUp := run code jumpTargets cuts up.i up.S

sym_walk wFin := run code jumpTargets cuts fin.i fin.S

sym_walk wRv := run code jumpTargets cuts rv.i rv.S

sym_walk wTl := run code jumpTargets cuts tl.i tl.S

/-! ## The edges' ghosts -/

/-- `is_less(a, b)` of the pairs at `a`, `b`, as the code computes it. -/
abbrev lessAt (oa ob : Nat) (r : Nat := 1) : Sym :=
  InsUU.lessF (.load r oa 8) (.load r (oa + 8) 8) (.load r ob 8) (.load r (ob + 8) 8)

/-- From `c0` to the scan at `2`: the direction, element `1`, `i = 2`, element `2`'s address. -/
def σ0 : List (Nat × Sym) :=
  [(18, lessAt 16 0), (19, .load 1 16 8), (20, .load 1 24 8), (21, .lit 2), (22, .bin .add .W64 (.var 5) (.lit 32)),
    (23, .bin .add .W64 (.var 5) (.lit 40))]

/-- The scan's next step: element `i` read, `i + 1`, the next element's address. -/
def σ1 : List (Nat × Sym) :=
  [(19, .load 1 0 8), (20, .load 1 8 8), (21, .bin .add .W64 (.var 21) (.lit 1)), (22, .ptr 1 16),
    (23, .bin .add .W64 (.lit 16) (.var 23))]

/-- The quicksort's limit, as the code computes it from the length: `2 ⌊log₂ (n | 1)⌋`. -/
def limS : Sym :=
  .bin .xor .W32 (.bin .add .W32 (.un .clz .W64 (.bin .or .W64 (.var 4) (.lit 1)))
    (.un .clz .W64 (.bin .or .W64 (.var 4) (.lit 1)))) (.lit 126)

/-! ## The edges' checks, by the kernel on the walks' states -/

theorem okE : edgeOk2 [] entry c0 1 wEntry.S0 [] = true := by decide +kernel
theorem okC0Up : edgeOk2 σ0 c0 up 1 wC0.S0 [(0, 0, 8)] = true := by decide +kernel
theorem okC0Dn : edgeOk2 σ0 c0 dn 1 wC0.S0 [(0, 0, 8)] = true := by decide +kernel
theorem okDnDn : edgeOk2 σ1 dn dn 1 wDn.S2 [] = true := by decide +kernel
theorem okDnFin : edgeOk2 [] dn fin 1 wDn.S2 [] = true := by decide +kernel
theorem okUpUp : edgeOk2 σ1 up up 1 wUp.S2 [] = true := by decide +kernel
theorem okUpFin : edgeOk2 [] up fin 1 wUp.S2 [] = true := by decide +kernel
theorem okDnTail : ProverAsm.Commit.X64.Finish.tailOk 8 dn.toCut wDn.S0 [] = true := by decide +kernel
theorem okUpTail : ProverAsm.Commit.X64.Finish.tailOk 8 up.toCut wUp.S0 [] = true := by decide +kernel
theorem okFinRet : exitOk 8 fin.toCut wFin.S0 (.var 16) [] = true := by decide +kernel
theorem okFinRv : edgeOk2 σ2 fin rv 1 wFin.S1 [] = true := by decide +kernel

theorem wwE : writesWithin wEntry.S0 [] = true := by decide +kernel
theorem wwC0 : writesWithin wC0.S0 [(0, 0, 8)] = true := by decide +kernel
theorem wwDn0 : writesWithin wDn.S0 [] = true := by decide +kernel
theorem wwDn2 : writesWithin wDn.S2 [] = true := by decide +kernel
theorem wwUp0 : writesWithin wUp.S0 [] = true := by decide +kernel
theorem wwUp2 : writesWithin wUp.S2 [] = true := by decide +kernel
theorem wwFin0 : writesWithin wFin.S0 [] = true := by decide +kernel
theorem wwFin1 : writesWithin wFin.S1 [] = true := by decide +kernel

/-- The tail call's arguments: the slice, its length, no ancestor pivot, the limit. -/
theorem regsDn : wDn.S0.reg .rdi = some (.var 5) ∧ wDn.S0.reg .rsi = some (.var 4) ∧
    wDn.S0.reg .rdx = some (.lit 0) ∧ wDn.S0.reg .rcx = some limS := by decide +kernel
theorem regsUp : wUp.S0.reg .rdi = some (.var 5) ∧ wUp.S0.reg .rsi = some (.var 4) ∧
    wUp.S0.reg .rdx = some (.lit 0) ∧ wUp.S0.reg .rcx = some limS := by decide +kernel

/-- **The reverse's code**, its walks checked by the kernel. -/
def revCode : RevCode frame where
  code := code
  jt := jumpTargets
  cuts := cuts
  wRv := ⟨_, _, _, wRv, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  wTl := ⟨_, wTl, by decide +kernel, by decide +kernel, by decide +kernel⟩

end

end ProverAsm.Bus.X64.Sort.IpnUU
