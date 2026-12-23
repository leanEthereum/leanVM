module

public import ProverAsm.Layout.X64.Build.D1InlineCuts
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Pool.GPowers.SeedModel
public meta import ProverAsm.Layout.X64.Build.D1InlineCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `g_powers`' inline path (D1): its walks and edge checks

- `w377` from the tasks' loop's head: the chunk view's words, then a 64-bit (389) or a 32-bit (453) `div`, each
  walked on from the state `step_div` leaves (`afterDivI`, ghosts 94 and 95: `wQ`, `wL`);
- `w436`: one turn of the seed's loop, to the lookup (`c444`), the next turn or the fill;
- `w444 c`: from the lookup with its index the literal `c < 16` (`ok444`, one compiled check for all `16`);
- `w466`, `w479`, `w501`: the fill's start, its remainder loop, its unrolled loop.

Each walk's leaves' facts the steps read (`Build.D1Inline`) are checked here, with the walk: the ghosts an edge gives
(`σOf`), the words a fill writes, the product's and the square's values.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- The state after a `div`: RAX and RDX the ghosts `94` and `95`, the flags unknown. -/
def afterDivI (S : SState) : SState :=
  ((S.setReg .rax (some (.var 94))).setReg .rdx (some (.var 95))).setFlags unknownFlags

sym_walk w377 := run code jt cutsI c377.i c377.S
sym_walk wQ := run code jt cutsI 390 (afterDivI w377.S1)
sym_walk wL := run code jt cutsI 454 (afterDivI w377.S0)
sym_walk w436 := run code jt cutsI c436.i c436.S
sym_walk w466 := run code jt cutsI c466.i c466.S
sym_walk w479 := run code jt cutsI c479.i c479.S
sym_walk w501 := run code jt cutsI c501.i c501.S

/-- The lookup's state with its index the literal `c`. -/
def s444 (c : Nat) : SState := c444.S.setVReg .mm4 [.lit c, .lit c]

/-- The walk from the lookup with index `c` ends, each leaf an edge (`leafOkI`). -/
def ok444 (c : Nat) : Bool :=
  match run code jt cutsI c444.i (s444 c) with
  | some lv => lv.all (leafOkI c444)
  | none => false

/-! ## The edge checks, each in the module of its walk -/

/-- The `div`s' leaves: RDX `0`, the divisor the chunk view's width `4096` (R10), the dividend `n` (RAX, its low
half for the 32-bit `div`). -/
theorem w377_div : w377.S1.reg .rdx = some (.lit 0) ∧ w377.S1.reg .r10 = some (.lit 4096) ∧
    w377.S1.reg .rax = some (.var 26) ∧ w377.S0.reg .rdx = some (.lit 0) ∧
    w377.S0.reg .r10 = some (.lit 4096) := by
  decide +kernel

theorem wQ_ok : ((run code jt cutsI 390 (afterDivI w377.S1)).getD []).all (leafOkI c377) = true := by
  rw [wQ]; decide +kernel

theorem wL_ok : ((run code jt cutsI 454 (afterDivI w377.S0)).getD []).all (leafOkI c377) = true := by
  rw [wL]; decide +kernel

theorem w436_ok : ((run code jt cutsI c436.i c436.S).getD []).all (leafOkI c436) = true := by
  rw [w436]; decide +kernel

/-- **The lookup's `16` walks**, one compiled check. -/
theorem ok444_all : ∀ c : Fin 16, ok444 c = true := by
  decide +kernel

theorem w466_ok : ((run code jt cutsI c466.i c466.S).getD []).all (leafOkI c466) = true := by
  rw [w466]; decide +kernel

theorem w479_ok : ((run code jt cutsI c479.i c479.S).getD []).all (leafOkI c479) = true := by
  rw [w479]; decide +kernel

theorem w501_ok : ((run code jt cutsI c501.i c501.S).getD []).all (leafOkI c501) = true := by
  rw [w501]; decide +kernel

/-! ## The fill's words -/

open ProverX64V3Clmul.Pool.GPowers (stepS maskS)

/-- The unrolled loop's words from the seed `v₀` (ghost 96): each `mul_by_g` of the one before, its mask taken from
the word before that doubled (`(x + x)`'s top bit is `mul_by_g x`'s). -/
def fv1 : Sym := stepS (.var 96)
def fv2 : Sym := .bin .xor .W64 (maskS (.bin .add .W64 (.var 96) (.var 96))) (.bin .add .W64 fv1 fv1)
def fv3 : Sym := .bin .xor .W64 (maskS (.bin .add .W64 fv1 fv1)) (.bin .add .W64 fv2 fv2)
def fv4 : Sym := .bin .xor .W64 (.bin .add .W64 fv3 fv3) (maskS (.bin .add .W64 fv2 fv2))

/-- The remainder loop's counter less one word. -/
def cnt104 : Sym := .bin .add .W64 (.lit 18446744073709551608) (.var 104)

/-- The unrolled loop's end, the chunk's pointer plus `8 len`. -/
def end106 : Sym := .bin .add .W64 (.var 100) (.bin .mul .W64 (.var 101) (.lit 8))

theorem w479_facts :
    σOf c479 w479.S0 = [(96, stepS (.var 96)), (103, .ptr rD 8), (104, cnt104)] ∧
    σOf c377 w479.S1 = [(93, .bin .add .W64 (.var 93) (.lit 1))] ∧ σOf c339 w479.S1 = [] ∧
    σOf c501 w479.S2 = [(96, stepS (.var 96)), (103, .ptr rD 8), (106, end106)] ∧
    w479.S0.mem = [⟨rD, 0, 8, .var 96⟩] ∧ w479.S1.mem = [⟨rD, 0, 8, .var 96⟩] ∧
    w479.S2.mem = [⟨rD, 0, 8, .var 96⟩] := by
  decide +kernel

theorem w501_facts :
    σOf c501 w501.S0 = [(96, fv4), (103, .ptr rD 32)] ∧
    σOf c377 w501.S1 = [(93, .bin .add .W64 (.var 93) (.lit 1))] ∧ σOf c339 w501.S1 = [] ∧
    w501.S0.mem = [⟨rD, 24, 8, fv3⟩, ⟨rD, 16, 8, fv2⟩, ⟨rD, 8, 8, fv1⟩, ⟨rD, 0, 8, .var 96⟩] ∧
    w501.S1.mem = [⟨rD, 24, 8, fv3⟩, ⟨rD, 16, 8, fv2⟩, ⟨rD, 8, 8, fv1⟩, ⟨rD, 0, 8, .var 96⟩] := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
