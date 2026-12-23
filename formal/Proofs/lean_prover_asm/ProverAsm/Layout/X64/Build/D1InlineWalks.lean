module

public import ProverAsm.Layout.X64.Build.D1InlineCuts
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Div
public import ProverX64V3Clmul.Pool.GPowers.SeedModel
public meta import ProverAsm.Layout.X64.Build.D1InlineCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `g_powers`' inline path (D1): its walks and edge checks

- `w377` from the tasks' loop's head: the chunk view's words, then a 64-bit (389) or a 32-bit (453) `div`, each
  walked on from the state `step_div` leaves (`afterDivI`, ghosts 94 and 95: `wQ`, `wL`);
- `w436`: one turn of the seed's loop, to the lookup (`c444`), the next turn or the fill;
- `w444 c`: from the lookup with its index the literal `c < 16` (`ok444`, one kernel check for all `16`);
- `w466`, `w479`, `w501`: the fill's start, its remainder loop, its unrolled loop.

Each walk's leaves' facts the steps read (`Build.D1Inline`) are checked here, with the walk: the ghosts an edge gives
(`σOf`), the words a fill writes, the product's and the square's values.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverX64V3Clmul.Pool.GPowers (stepS maskS spillByte)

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

/-! ## The edge checks, each in the module of its walk -/

/-- The `div`s' leaves: RDX `0`, the divisor the chunk view's width `4096` (R10), the dividend `n` (RAX, its low
half for the 32-bit `div`). -/
theorem w377_div : w377.S1.reg .rdx = some (.lit 0) ∧ w377.S1.reg .r10 = some (.lit 4096) ∧
    w377.S1.reg .rax = some (.var 26) ∧ w377.S0.reg .rdx = some (.lit 0) ∧
    w377.S0.reg .r10 = some (.lit 4096) ∧ w377.S0.reg .rax = some (.un .trunc .W32 (.var 26)) := by
  decide +kernel

/-- The `div`s: 64-bit at 389, 32-bit at 453, both by R10. -/
theorem code389 : ProverX64V3Clmul.Prove.CpuProveExecution.code[389]? = some (divDir .W64 .r10) := by decide +kernel
theorem code453 : ProverX64V3Clmul.Prove.CpuProveExecution.code[453]? = some (divDir .W32 .r10) := by decide +kernel

/-- `c377` reads neither the quotient's ghost nor the remainder's. -/
theorem c377_free : stFree (some 94) c377.S = true ∧ stFree (some 95) c377.S = true := by decide +kernel

theorem wQ_ok : ((run code jt cutsI 390 (afterDivI w377.S1)).getD []).all (leafOkI c377) = true := by
  rw [wQ]; decide +kernel

theorem wL_ok : ((run code jt cutsI 454 (afterDivI w377.S0)).getD []).all (leafOkI c377) = true := by
  rw [wL]; decide +kernel

theorem w436_ok : ((run code jt cutsI c436.i c436.S).getD []).all (leafOkI c436) = true := by
  rw [w436]; decide +kernel

theorem w466_ok : ((run code jt cutsI c466.i c466.S).getD []).all (leafOkI c466) = true := by
  rw [w466]; decide +kernel

theorem w479_ok : ((run code jt cutsI c479.i c479.S).getD []).all (leafOkI c479) = true := by
  rw [w479]; decide +kernel

theorem w501_ok : ((run code jt cutsI c501.i c501.S).getD []).all (leafOkI c501) = true := by
  rw [w501]; decide +kernel


/-! ## The tasks' loop's head -/

/-- The quotient and remainder's test, `n | 4096` below `2^32`, before the `div`. -/
def small26 : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.var 26) (.lit 4096)) (.lit 32)) (.lit 0)

/-- The exponent `4096 t` as the code computes it, `t << 12`. -/
def shl93 : Sym := .bin .shl .W64 (.var 93) (.lit 12)

/-- `4096 t` is `0`: task `0`. -/
def shl0 : SBool := .cmp .eq .W64 shl93 (.lit 0)

/-- The task count from the `div`'s quotient (ghost 94) and remainder (95): `q + 1 - [r < 1]`. -/
def ceilS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 94) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 95) (.lit 1)) (.lit 1) (.lit 0))

/-- Task `t` is one of them. -/
def ltC : SBool := .cmp .ult .W64 (.var 93) ceilS

/-- Task `t`'s chunk's pointer, `p + 8 · 4096 t`, and its length, `min (n - 4096 t) 4096`. -/
def ptrS : Sym := .bin .add .W64 (.var 22) (.bin .shl .W64 (.bin .mul .W64 (.lit 4096) (.var 93)) (.lit 3))
def restS : Sym := .bin .sub .W64 (.var 26) (.bin .mul .W64 (.lit 4096) (.var 93))
def lenS : Sym := .ite (.not (.cmp .ult .W64 restS (.lit 4096))) (.lit 4096) restS

/-- The ghosts of the head's edges: with no task the chunk empty at `8`, else task `t`'s; with an exponent
`4096 t ≠ 0` the seed's loop from `1` and `g`. -/
def σNo436 : List (Nat × Sym) := [(96, .lit 1), (97, .lit 2), (98, shl93), (99, .lit 0), (100, .lit 8), (101, .lit 0)]
def σNo466 : List (Nat × Sym) := [(96, .lit 1), (100, .lit 8), (101, .lit 0)]
def σT436 : List (Nat × Sym) := [(96, .lit 1), (97, .lit 2), (98, shl93), (99, .lit 0), (100, ptrS), (101, lenS)]
def σT466 : List (Nat × Sym) := [(96, .lit 1), (100, ptrS), (101, lenS)]

theorem wQ_facts :
    σOf c436 wQ.S0 = σNo436 ∧ σOf c466 wQ.S1 = σNo466 ∧ σOf c466 wQ.S2 = σT466 ∧ σOf c436 wQ.S3 = σT436 ∧
    wQ.S0.mem = [] ∧ wQ.S1.mem = [] ∧ wQ.S2.mem = [] ∧ wQ.S3.mem = [] := by
  decide +kernel

theorem wL_facts :
    σOf c466 wL.S0 = σT466 ∧ σOf c436 wL.S1 = σT436 ∧ σOf c436 wL.S2 = σNo436 ∧ σOf c466 wL.S3 = σNo466 ∧
    wL.S0.mem = [] ∧ wL.S1.mem = [] ∧ wL.S2.mem = [] ∧ wL.S3.mem = [] := by
  decide +kernel

/-! ## The seed's loop -/

/-- The square `sqAsm` of the seed's base (ghost 97) as the code writes it, around its two `pdep`s. -/
def maskL : Sym := .lit 6148914691236517205
def hiP : Sym := .bin .pdep .W64 (.bin .shr .W64 (.var 97) (.lit 32)) maskL
def sqV97 : Sym := .bin .xor .W64 (.bin .or .W64 (.bin .shr .W64 hiP (.lit 60)) (.bin .shr .W64 hiP (.lit 61))) hiP
def sq97 : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shl .W64 sqV97 (.lit 4)) (.bin .mul .W64 sqV97 (.lit 8)))
    (.bin .xor .W64 (.bin .mul .W64 sqV97 (.lit 2)) (.bin .pdep .W64 (.var 97) maskL))) sqV97

/-- The exponent's halves (ghosts 98, 99) shifted right by one, and their tests. -/
def shrd98 : Sym := .tern .shrd .W64 (.var 98) (.var 99) (.lit 1)
def shr99 : Sym := .bin .shr .W64 (.var 99) (.lit 1)
def zeroS : SBool := .cmp .eq .W64 (.bin .or .W64 shrd98 shr99) (.lit 0)
def bit0S : SBool := .cmp .eq .W8 (.bin .and .W8 (.var 98) (.lit 1)) (.lit 0)

/-- The product's terms: `r · b`'s low and high words (ghosts 107, 108), the high word's by `27` (109, 110), and
the lookup's index (111), the high word of that joined from its halves. -/
def clm : Sym := .bin .clmul .W64 (.var 96) (.var 97)
def clmh : Sym := .bin .clmulhi .W64 (.var 96) (.var 97)
def clm27 : Sym := .bin .clmul .W64 clmh (.lit 27)
def clmh27 : Sym := .bin .clmulhi .W64 clmh (.lit 27)
def idx111 : Sym := .bin .or .W64 (.un .trunc .W32 clmh27) (.bin .shl .W64 (.bin .shr .W64 clmh27 (.lit 32)) (.lit 32))
def σ444 : List (Nat × Sym) :=
  [(107, clm), (108, clmh), (109, clm27), (110, clmh27), (111, idx111), (111, idx111)]

/-- The seed after the product with the lookup's byte `c`: `spillByte c`, `.LCPI325_0`'s byte `c`. -/
def raxI (c : Nat) : Sym :=
  if spillByte c = 0 then .bin .xor .W64 (.var 107) (.var 109)
  else .bin .xor .W64 (.bin .xor .W64 (.var 107) (.var 109)) (.lit (spillByte c))

def σSq : List (Nat × Sym) := [(97, sq97), (98, shrd98), (99, shr99)]

theorem w436_facts :
    σOf c466 w436.S0 = [] ∧ σOf c436 w436.S0 = σSq ∧ σOf c444 w436.S1 = σ444 ∧
    w436.S0.mem = [] ∧ w436.S1.mem = [] := by
  decide +kernel

/-- The walk from the lookup with index `c`: to the fill's start (the exponent's last bit) or the loop's head, the
product `raxI c` and the square, each leaf an edge (`leafOkI`). -/
def ok444 (c : Nat) : Bool :=
  match run code jt cutsI c444.i (s444 c) with
  | some [l1, l2] => leafOkI c444 l1 && leafOkI c444 l2 && l1.stop == .at 466 && l2.stop == .at 436 &&
      l1.conds == [(zeroS, true)] && l2.conds == [(zeroS, false)] && σOf c466 l1.S == [(96, raxI c)] &&
      σOf c436 l2.S == (96, raxI c) :: σSq && l1.S.mem.isEmpty && l2.S.mem.isEmpty
  | _ => false

/-- **The lookup's `16` walks.** -/
theorem ok444_all : ∀ c : Fin 16, ok444 c = true := by
  decide +kernel

/-! ## The fill's words -/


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

/-- The fill's `8 len - 8`, RCX the chunk's length (ghost 101). -/
def len8S : Sym := .bin .add .W64 (.lit 18446744073709551608) (.bin .mul .W64 (.var 101) (.lit 8))

/-- The remainder loop's words, `len mod 4`, and its counter, `8 (len mod 4)`. -/
def remS : Sym :=
  .bin .and .W32 (.bin .add .W32 (.bin .shr .W32 (.un .trunc .W32 len8S) (.lit 3)) (.lit 1)) (.lit 3)
def rem8S : Sym := .bin .shl .W32 remS (.lit 3)

theorem w466_facts :
    σOf c339 w466.S0 = [] ∧ σOf c377 w466.S0 = [(93, .bin .add .W64 (.var 93) (.lit 1))] ∧
    σOf c501 w466.S2 = [(103, .var 100), (106, end106)] ∧
    σOf c479 w466.S3 = [(103, .var 100), (104, rem8S), (105, len8S)] ∧
    w466.S0.mem = [] ∧ w466.S2.mem = [] ∧ w466.S3.mem = [] := by
  decide +kernel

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
