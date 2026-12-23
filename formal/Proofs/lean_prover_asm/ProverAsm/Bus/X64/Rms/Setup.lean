module

public import ProverAsm.Bus.X64.Rms.Ctl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.Ctl
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-!
# `round_message_scalar`'s window: the setup's walks

From the entry to the runs' loop: the window's bounds (`wE`, `w11`), the runs' binary search
(`w18`, `w39`, `w47`), the `SplitEq`'s words (`w63`). Each leaf at a cut, its edge checked; the
window empty, the final store (`f923`).
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk wE := run code jt [s11.i] entry.i entry.S
sym_walk w11 := run code jt [c18.i] s11.i s11.S
sym_walk w18 := run code jt [l39.i, e47.i, n63.i, f923.i] c18.i c18.S
sym_walk w39 := run code jt [l39.i, e47.i] l39.i l39.S
sym_walk w47 := run code jt [n63.i, f923.i] e47.i e47.S
sym_walk w63 := run code jt [r103.i] n63.i n63.S

public section

/-! ## The edges' `σ`s -/

/-- An unsigned comparison. -/
abbrev ltS (x y : Sym) : SBool := .cmp .ult .W64 x y

/-- The end of the run region 4 holds. -/
abbrev endL : Sym := .load 4 8 8

/-- The search's test: the run's end past the window's start (ghost 25). -/
abbrev keepB : SBool := .and (.not (ltS endL (.var 25))) (.not (.cmp .eq .W64 endL (.var 25)))

/-- A step's new base, size, half and probe. -/
abbrev nbS : Sym := .ite keepB (.var 51) (.var 50)
abbrev nsS : Sym := .bin .sub .W64 (.var 54) (.var 52)
abbrev nhS : Sym := .bin .shr .W64 nsS (.lit 1)
abbrev nmS : Sym := .bin .add .W64 nhS nbS

/-- The runs' buffer and count, from the runs' header (region 4). -/
abbrev ptrL : Sym := .load 4 8 8
abbrev lenL : Sym := .load 4 16 8

/-- The window's start and end. -/
abbrev loS : Sym := .bin .mul .W64 (.var 3) (.load 4 0 8)
abbrev hiS : Sym := .ite (ltS (.load 5 0 8) (.bin .add .W64 loS (.load 4 0 8))) (.load 5 0 8)
  (.bin .add .W64 loS (.load 4 0 8))

/-- The totals zero. -/
@[expose] def tot0 : List (Nat × Sym) := (List.range 12).map fun j => (120 + j, .lit 0)

/-- The summand's environment and the `SplitEq`'s words, the runs' cursor `cur` and end `fin`. -/
@[expose] def σ63 (cur fin : Sym) : List (Nat × Sym) :=
  [(56, .load 2 32 8), (57, .load 2 24 8), (58, .bin .add .W64 (.load 2 24 8) (.lit 72)), (55, cur),
    (25, .var 25), (26, .var 26), (30, fin)]

theorem σ_11_18 : σE w11.S0 c18 4 20 = [(24, .load 2 16 8), (25, loS), (26, hiS)] := by decide +kernel

theorem σ_18_923 : σE w18.S0 f923 4 20 = tot0 := by decide +kernel

theorem σ_18_63 : σE w18.S1 n63 4 20 =
    σ63 (.bin .add .W64 ptrL (.bin .shl .W64 lenL (.lit 4))) (.bin .add .W64 ptrL (.bin .shl .W64 lenL (.lit 4))) := by
  decide +kernel

theorem σ_18_39 : σE w18.S2 l39 4 20 =
    [(27, .bin .add .W64 ptrL (.bin .shl .W64 (.bin .shr .W64 lenL (.lit 1)) (.lit 4))), (28, ptrL),
      (50, .bin .shr .W64 lenL (.lit 1)), (54, lenL), (25, .var 25), (51, .lit 0),
      (52, .bin .shr .W64 lenL (.lit 1)), (53, .bin .shl .W64 (.bin .shr .W64 lenL (.lit 1)) (.lit 4)),
      (26, .var 26), (29, lenL)] := by decide +kernel

theorem σ_18_47 : σE w18.S3 e47 4 20 =
    [(27, .bin .add .W64 ptrL (.lit 0)), (28, ptrL), (50, .lit 0), (53, .lit 0), (25, .var 25), (26, .var 26),
      (29, lenL)] := by decide +kernel

theorem σ_39_39 : σE w39.S0 l39 4 20 =
    [(27, .bin .add .W64 (.var 28) (.bin .shl .W64 nmS (.lit 4))), (28, .var 28), (50, nmS), (54, nsS),
      (25, .var 25), (51, nbS), (52, nhS), (53, .bin .shl .W64 nmS (.lit 4)), (26, .var 26), (29, .var 29)] := by
  decide +kernel

theorem σ_39_47 : σE w39.S1 e47 4 20 =
    [(27, .bin .add .W64 (.var 28) (.bin .shl .W64 nbS (.lit 4))), (28, .var 28), (50, nbS),
      (53, .bin .shl .W64 nbS (.lit 4)), (25, .var 25), (26, .var 26), (29, .var 29)] := by decide +kernel

theorem σ_47_923 : σE w47.S0 f923 4 20 = tot0 := by decide +kernel

theorem σ_47_63 : σE w47.S1 n63 4 20 =
    σ63 (.bin .add .W64 (.var 28) (.bin .shl .W64 (.bin .sub .W64 (.bin .sub .W64 (.var 50) (.lit 18446744073709551615))
      (.ite (ltS (.var 25) endL) (.lit 1) (.lit 0))) (.lit 4)))
      (.bin .add .W64 (.var 28) (.bin .shl .W64 (.var 29) (.lit 4))) := by decide +kernel

/-- The `SplitEq`'s low bits, masked as the code shifts by them. -/
abbrev lbS : Sym := .bin .and .W32 (.load 6 0 8) (.lit 63)

theorem σ_63_103 : σE w63.S0 r103 4 20 =
    [(19, .load 4 0 8), (103, .load 5 32 8), (100, .var 55), (30, .var 30), (102, .var 25), (101, .lit 0),
      (35, .var 26)] ++ tot0 ++ [(30, .var 30), (31, .load 5 40 8), (32, .load 5 16 8), (35, .var 26),
      (40, .load 5 32 8), (41, lbS), (46, .load 5 8 8), (47, .bin .shl .W64 (.lit 18446744073709551615) lbS)] := by
  decide +kernel

theorem σ_eE : σE wE.S0 s11 4 20 = [(22, .load 2 0 8), (23, .load 2 8 8)] := by decide +kernel

theorem eE_11 : edgeOk2 (σE wE.S0 s11 4 20) entry s11 4 wE.S0 dirtyB = true := by decide +kernel

theorem e11_18 : edgeOk2 (σE w11.S0 c18 4 20) s11 c18 4 w11.S0 dirtyB = true := by decide +kernel

theorem e18_923 : edgeOk2 (σE w18.S0 f923 4 20) c18 f923 4 w18.S0 dirtyB = true := by decide +kernel

theorem e18_63 : edgeOk2 (σE w18.S1 n63 4 20) c18 n63 4 w18.S1 dirtyB = true := by decide +kernel

theorem e18_39 : edgeOk2 (σE w18.S2 l39 4 20) c18 l39 4 w18.S2 dirtyB = true := by decide +kernel

theorem e18_47 : edgeOk2 (σE w18.S3 e47 4 20) c18 e47 4 w18.S3 dirtyB = true := by decide +kernel

theorem e39_39 : edgeOk2 (σE w39.S0 l39 4 20) l39 l39 4 w39.S0 dirtyB = true := by decide +kernel

theorem e39_47 : edgeOk2 (σE w39.S1 e47 4 20) l39 e47 4 w39.S1 dirtyB = true := by decide +kernel

theorem e47_923 : edgeOk2 (σE w47.S0 f923 4 20) e47 f923 4 w47.S0 dirtyB = true := by decide +kernel

theorem e47_63 : edgeOk2 (σE w47.S1 n63 4 20) e47 n63 4 w47.S1 dirtyB = true := by decide +kernel

theorem e63_103 : edgeOk2 (σE w63.S0 r103 4 20) n63 r103 4 w63.S0 dirtyB = true := by decide +kernel


end

end ProverAsm.Bus.X64.Rms
