module

public import ProverAsm.Bus.X64.Sort.IpnP.Cuts
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Commit.X64.Finish.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.IpnP.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure0

/-!
# `ipnsort<(usize, Placement)>`'s walks
-/

namespace ProverAsm.Bus.X64.Sort.IpnP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure0

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code jumpTargets cuts entry.i entry.S

sym_walk wC0 := run code jumpTargets cuts c0.i c0.S

sym_walk wDn := run code jumpTargets cuts dn.i dn.S

sym_walk wUp := run code jumpTargets cuts up.i up.S

sym_walk wFin := run code jumpTargets cuts fin.i fin.S

sym_walk wRv := run code jumpTargets cuts rv.i rv.S

/-! ## The edges' ghosts -/

/-- From `c0` to the scan at `2`: the first two keys, `i = 2`, the key before it, element `2`'s key's address. -/
def σ0 : List (Nat × Sym) :=
  [(18, .load 1 16 8), (19, .load 1 40 8), (20, .lit 2), (21, .load 1 40 8), (22, .bin .add .W64 (.var 5) (.lit 64))]

/-- The scan's next step: `i + 1`, the key read, the next key's address. -/
def σ1 : List (Nat × Sym) := [(20, .bin .add .W64 (.var 20) (.lit 1)), (21, .load 1 0 8), (22, .ptr 1 24)]

/-- The reverse's end offset `24 (n / 2)`, as the code computes it. -/
def endS : Sym :=
  .bin .add .W64 (.bin .and .W64 (.bin .mul .W64 (.var 4) (.lit 4)) (.lit 18446744073709551608))
    (.bin .mul .W64 (.bin .and .W64 (.bin .mul .W64 (.var 4) (.lit 4)) (.lit 18446744073709551608)) (.lit 2))

/-- The last element's offset `24 (n - 1)`, as the code computes it. -/
def lastS : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.var 4) (.bin .mul .W64 (.var 4) (.lit 2))) (.lit 8))
    (.lit 18446744073709551592)

/-- From `fin` to the reverse's first swap. -/
def σ2 : List (Nat × Sym) :=
  [(23, endS), (24, .lit 0), (25, lastS), (26, .bin .add .W64 (.var 5) (.lit 0)), (27, .bin .add .W64 (.var 5) lastS)]

/-- The reverse's next swap. -/
def σ3 : List (Nat × Sym) :=
  [(24, .bin .add .W64 (.lit 24) (.var 24)), (25, .bin .add .W64 (.lit 18446744073709551592) (.var 25)),
    (26, .bin .add .W64 (.var 5) (.bin .add .W64 (.lit 24) (.var 24))),
    (27, .bin .add .W64 (.var 5) (.bin .add .W64 (.lit 18446744073709551592) (.var 25)))]

/-- The swap's writes. -/
def swapLim : List (Nat × Nat × Nat) := [(1, 0, 24), (2, 0, 24)]

/-- The quicksort's limit, as the code computes it from the length: `2 ⌊log₂ (n | 1)⌋`. -/
def limS : Sym :=
  .bin .xor .W32 (.bin .add .W32 (.un .clz .W64 (.bin .or .W64 (.var 4) (.lit 1)))
    (.un .clz .W64 (.bin .or .W64 (.var 4) (.lit 1)))) (.lit 126)

/-! ## The edges' checks, by the kernel on the walks' states -/

theorem okE : edgeOk2 [] entry c0 1 wEntry.S0 [] = true := by decide +kernel
theorem okC0Up : edgeOk2 σ0 c0 up 1 wC0.S0 [] = true := by decide +kernel
theorem okC0Dn : edgeOk2 σ0 c0 dn 1 wC0.S0 [] = true := by decide +kernel
theorem okDnDn : edgeOk2 σ1 dn dn 1 wDn.S2 [] = true := by decide +kernel
theorem okDnFin : edgeOk2 [] dn fin 1 wDn.S2 [] = true := by decide +kernel
theorem okUpUp : edgeOk2 σ1 up up 1 wUp.S2 [] = true := by decide +kernel
theorem okUpFin : edgeOk2 [] up fin 1 wUp.S2 [] = true := by decide +kernel
theorem okDnTail : ProverAsm.Commit.X64.Finish.tailOk 0 dn.toCut wDn.S0 [] = true := by decide +kernel
theorem okUpTail : ProverAsm.Commit.X64.Finish.tailOk 0 up.toCut wUp.S0 [] = true := by decide +kernel
theorem okFinRet : exitOk 0 fin.toCut wFin.S0 (.var 16) [] = true := by decide +kernel
theorem okFinRv : edgeOk2 σ2 fin rv 1 wFin.S1 [] = true := by decide +kernel
theorem okRvRv : edgeOk2 σ3 rv rv 1 wRv.S0 swapLim = true := by decide +kernel
theorem okRvRet : exitOk 0 rv.toCut wRv.S1 (.var 16) swapLim = true := by decide +kernel

theorem wwE : writesWithin wEntry.S0 [] = true := by decide +kernel
theorem wwC0 : writesWithin wC0.S0 [] = true := by decide +kernel
theorem wwDn0 : writesWithin wDn.S0 [] = true := by decide +kernel
theorem wwDn1 : writesWithin wDn.S1 [] = true := by decide +kernel
theorem wwDn2 : writesWithin wDn.S2 [] = true := by decide +kernel
theorem wwUp0 : writesWithin wUp.S0 [] = true := by decide +kernel
theorem wwUp1 : writesWithin wUp.S1 [] = true := by decide +kernel
theorem wwUp2 : writesWithin wUp.S2 [] = true := by decide +kernel
theorem wwFin0 : writesWithin wFin.S0 [] = true := by decide +kernel
theorem wwFin1 : writesWithin wFin.S1 [] = true := by decide +kernel
theorem wwRv0 : writesWithin wRv.S0 swapLim = true := by decide +kernel
theorem wwRv1 : writesWithin wRv.S1 swapLim = true := by decide +kernel

/-- The tail call's arguments: the slice, its length, no ancestor pivot, the limit. -/
theorem regsDn : wDn.S0.reg .rdi = some (.var 5) ∧ wDn.S0.reg .rsi = some (.var 4) ∧
    wDn.S0.reg .rdx = some (.lit 0) ∧ wDn.S0.reg .rcx = some limS := by decide +kernel
theorem regsUp : wUp.S0.reg .rdi = some (.var 5) ∧ wUp.S0.reg .rsi = some (.var 4) ∧
    wUp.S0.reg .rdx = some (.lit 0) ∧ wUp.S0.reg .rcx = some limS := by decide +kernel

/-- The swap's bytes: region 1's from region 2's and region 2's from region 1's. -/
theorem swapW0 : (List.range 24).all (fun t => findWrite 1 t wRv.S0.mem == some (.load 2 (8 * (t / 8)) 8, t % 8) &&
    findWrite 2 t wRv.S0.mem == some (.load 1 (8 * (t / 8)) 8, t % 8)) = true := by decide +kernel
theorem swapW1 : (List.range 24).all (fun t => findWrite 1 t wRv.S1.mem == some (.load 2 (8 * (t / 8)) 8, t % 8) &&
    findWrite 2 t wRv.S1.mem == some (.load 1 (8 * (t / 8)) 8, t % 8)) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Sort.IpnP
