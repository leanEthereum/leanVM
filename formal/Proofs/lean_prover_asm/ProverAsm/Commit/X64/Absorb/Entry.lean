module

public import ProverAsm.Commit.X64.Absorb.Div
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.AccRo
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the entry

The walk from the entry (`wEntry`) to the rows' count's divisions, 64-bit (`wD27`) or 32-bit (`wD33`),
or to the panic of a zero row (`wEP`), each division continued to `c4` from the state `step_div` leaves; the checks of the two edges to `c4`, here with
the walks (a kernel check of a walk's state is cheap only in its own module).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wD27 := run code (jumpTable code) cuts 28 (afterDiv 40 41 wEntry.S2)
sym_walk wD33 := run code (jumpTable code) cuts 34 (afterDiv 40 41 wEntry.S1)
sym_walk wEP := run code (jumpTable code) cuts 318 wEntry.S0

/-- The walks re-run with the builder (region 1) read-only have the same leaves: they store to none of it. -/
theorem wEntryRo : runRo code (jumpTable code) cuts entry.i entry.S [1, 2] = run code (jumpTable code) cuts entry.i entry.S := by
  rw [wEntry]; decide +kernel
theorem wD27Ro : runRo code (jumpTable code) cuts 28 (afterDiv 40 41 wEntry.S2) [1, 2] = run code (jumpTable code) cuts 28 (afterDiv 40 41 wEntry.S2) := by
  rw [wD27]; decide +kernel
theorem wD33Ro : runRo code (jumpTable code) cuts 34 (afterDiv 40 41 wEntry.S1) [1, 2] = run code (jumpTable code) cuts 34 (afterDiv 40 41 wEntry.S1) := by
  rw [wD33]; decide +kernel
theorem wEPRo : runRo code (jumpTable code) cuts 318 wEntry.S0 [1, 2] = run code (jumpTable code) cuts 318 wEntry.S0 := by
  rw [wEP]; decide +kernel

/-- The divisions' operands: the rows' bytes `8 · len` (RCX shifted) by the row's (the builder's word at `8`),
RDX zero. -/
theorem wE33_regs : wEntry.S1.reg .rax = some (.un .trunc .W32 (.bin .shl .W64 (.var 2) (.lit 3))) ∧
    wEntry.S1.reg .rdx = some (.lit 0) ∧ wEntry.S1.reg .r8 = some (.load 1 8 8) := by decide +kernel
theorem wE27_regs : wEntry.S2.reg .rax = some (.bin .shl .W64 (.var 2) (.lit 3)) ∧
    wEntry.S2.reg .rdx = some (.lit 0) ∧ wEntry.S2.reg .r8 = some (.load 1 8 8) := by decide +kernel

/-- The state at the division by zero's panic does not read the return address. -/
theorem wEntry_noRet : stFree none wEntry.S0 = true := by decide +kernel

/-- The divisions. -/
theorem code27 : code[27]? = some (divDir .W64 .r8) := by decide +kernel
theorem code33 : code[33]? = some (divDir .W32 .r8) := by decide +kernel

/-- The entry mentions neither the quotient's ghost nor the remainder's. -/
theorem entry_free40 : stFree (some 40) entry.S = true := by decide +kernel
theorem entry_free41 : stFree (some 41) entry.S = true := by decide +kernel

/-- The ghosts at `c4` after the 64-bit division: `n` the quotient (ghost 40), the rows' bytes, the row's. -/
def σ27 : List (Nat × Sym) := [(20, .var 40), (21, .bin .shl .W64 (.var 2) (.lit 3)), (22, .load 1 8 8)]

/-- After the 32-bit division: `n` the quotient's low half. -/
def σ33 : List (Nat × Sym) :=
  [(20, .un .trunc .W32 (.var 40)), (21, .bin .shl .W64 (.var 2) (.lit 3)), (22, .load 1 8 8)]

theorem e27_ok : edgeOkF 18 σ27 entry c4 3 wD27.S0 limF = true := by decide +kernel
theorem e27_cov : (entry.dirty ++ limF).all (covered σ27 [] entry c4) = true := by decide +kernel
theorem e27_ww : writesWithin wD27.S0 limF = true := by decide +kernel
theorem e33_ok : edgeOkF 18 σ33 entry c4 3 wD33.S0 limF = true := by decide +kernel
theorem e33_cov : (entry.dirty ++ limF).all (covered σ33 [] entry c4) = true := by decide +kernel
theorem e33_ww : writesWithin wD33.S0 limF = true := by decide +kernel

end

end ProverAsm.Commit.X64.Absorb
