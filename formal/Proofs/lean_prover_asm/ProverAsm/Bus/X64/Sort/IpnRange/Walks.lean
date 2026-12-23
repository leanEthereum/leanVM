module

public import ProverAsm.Bus.X64.Sort.IpnKey.Key
public import ProverAsm.Bus.X64.Sort.Ipn16Rev
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure10Closure2Closure0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.IpnKey.Cuts
public meta import ProverAsm.Bus.X64.Sort.Ipn16Rev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.Closure10Closure2Closure0

/-!
# `ipnsort<Range<usize>>`'s walks

`build_leaves`' `ones.sort_unstable_by_key(|r| r.start)`, as the ingested code
`ProverX64V3Clmul.Bus.Closure10Closure2Closure0.code`: 16-byte elements, the key the word at `0` (`key`, its scan's compare `elem`). The scan's
cuts are `IpnKey`'s (`scanCode`), the reverse's `Ipn16`'s (`revCode`), at directives 50 and 68.
-/

namespace ProverAsm.Bus.X64.Sort.IpnRange

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.Ipn16
open ProverX64V3Clmul.Bus.Closure10Closure2Closure0

set_option Elab.async false

@[expose] public section

/-- The elements: `Range<usize>`, by `start`. -/
def key : KeyElem (Nat × Nat) 16 0 where
  dflt := (0, 0)
  At := PairAt
  key x := x.1
  moves := pairAt_moves
  keyAt _ a _ h := by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h.1
  mapped := pairAt_mapped
  hko := by decide

/-- The scan's compare, by `start`. -/
def elem : ScanElem (Nat × Nat) 16 := key.scan

/-- The frame at the reverse: the return address alone. -/
def frame : Ipn16.Frame := ⟨0, keySaved, keyRetW, 50, 68⟩

/-- The reverse's cuts. -/
abbrev rv : Cut2 := Ipn16.rv frame

/-- The last swap's. -/
abbrev tl : Cut2 := Ipn16.tl frame

/-- The cuts' directives. -/
def cuts : List Nat := [1, 9, 20, 33, 50, 68]

sym_walk wEntry := run code jumpTargets cuts (entry keyShape).i (entry keyShape).S

sym_walk wC0 := run code jumpTargets cuts (c0 keyShape 16).i (c0 keyShape 16).S

sym_walk wDn := run code jumpTargets cuts (dn keyShape).i (dn keyShape).S

sym_walk wUp := run code jumpTargets cuts (up keyShape).i (up keyShape).S

sym_walk wFin := run code jumpTargets cuts (fin keyShape).i (fin keyShape).S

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
  ql := quicksortRangeLabel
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

end ProverAsm.Bus.X64.Sort.IpnRange
