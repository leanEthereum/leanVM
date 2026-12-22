module

public import ProverAsm.Bus.X64.Sort.IpnUU.Elem
public import ProverAsm.Bus.X64.Sort.Ipn16Rev
public import ProverAsm.Commit.X64.Finish.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.IpnUU.Cuts
public meta import ProverAsm.Bus.X64.Sort.Ipn16Rev
public meta import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt

/-!
# `ipnsort<(usize, usize)>`'s walks

The scan's cuts are `IpnKey`'s in `shape` (`scanCode`); the reverse's `Ipn16`'s (`revCode`), at directives 75 and 93,
in the frame of the pushed RBX.
-/

namespace ProverAsm.Bus.X64.Sort.IpnUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.Ipn16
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

sym_walk wEntry := run code jumpTargets cuts (entry shape).i (entry shape).S

sym_walk wC0 := run code jumpTargets cuts (c0 shape 16).i (c0 shape 16).S

sym_walk wDn := run code jumpTargets cuts (dn shape).i (dn shape).S

sym_walk wUp := run code jumpTargets cuts (up shape).i (up shape).S

sym_walk wFin := run code jumpTargets cuts (fin shape).i (fin shape).S

sym_walk wRv := run code jumpTargets cuts rv.i rv.S

sym_walk wTl := run code jumpTargets cuts tl.i tl.S

/-! ## The edges' checks, by the kernel on the walks' states -/

theorem okFinRet : exitOk elem.H.F (fin elem.H).toCut wFin.S0 (.var 16) [] = true := by decide +kernel
theorem okFinRv : edgeOk2 σ2 (fin elem.H) rv 1 wFin.S1 [] = true := by decide +kernel
theorem wwFin0 : writesWithin wFin.S0 [] = true := by decide +kernel
theorem wwFin1 : writesWithin wFin.S1 [] = true := by decide +kernel

/-- **The scan's code**, its walks checked by the kernel. -/
def scanCode : ScanCode elem where
  code := code
  jt := jumpTargets
  cuts := cuts
  ql := quicksortUULabel
  wE := ⟨_, wEntry, by decide +kernel, by decide +kernel⟩
  wC0 := ⟨_, wC0, by decide +kernel, by decide +kernel, by decide +kernel⟩
  wScan
    | true => ⟨_, _, _, wDn, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩
    | false => ⟨_, _, _, wUp, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩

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
