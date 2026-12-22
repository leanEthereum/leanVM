module

public import Elf.X64.Sym.LinSpec
public import NativeRustcVm.Field.Rust

/-!
# `field.rs`'s products as symbolic values (x86-64)

`reduce` and `spread` (`NativeRustcVm.Field.Rust`) built as symbolic values of their arguments
(`reduceS`, `spreadS`), each evaluating to the transcription of the arguments' values (`eval_reduceS`,
`eval_spreadS`), for `Lin.check` to compare with rustc's; `Lin.clmulLowS`'s value as `Field.clmulLow`
(`Common.Clmul.Rust`, `eval_clmulLowS`).
-/

namespace NativeRustcVmX64.Field

open NativeRustcX64 NativeRustcX64.Sym Lin

@[expose] public section

def andS (a : Sym) (n : Nat) : Sym := .bin .and .W64 a (.lit n)
def xorS (a b : Sym) : Sym := .bin .xor .W64 a b
def orS (a b : Sym) : Sym := .bin .or .W64 a b
def mulS (a b : Sym) : Sym := .bin .mul .W64 a b
def shlS (a : Sym) (k : Nat) : Sym := .bin .shl .W64 a (.lit k)
def shrS (a : Sym) (k : Nat) : Sym := .bin .shr .W64 a (.lit k)

/-- `reduce`. -/
def reduceS (lo hi : Sym) : Sym :=
  let spill := xorS (xorS (shrS hi 63) (shrS hi 61)) (shrS hi 60)
  let v := xorS hi spill
  xorS (xorS (xorS (xorS lo v) (shlS v 1)) (shlS v 3)) (shlS v 4)

/-- A step of `spread`. -/
def spreadStepS (s m : Nat) (x : Sym) : Sym := andS (orS x (shlS x s)) m

/-- `spread`. -/
def spreadS (a : Sym) : Sym :=
  spreadStepS 1 0x5555555555555555 <| spreadStepS 2 0x3333333333333333 <|
    spreadStepS 4 0x0F0F0F0F0F0F0F0F <| spreadStepS 8 0x00FF00FF00FF00FF <|
    spreadStepS 16 0x0000FFFF0000FFFF <| andS a 0x00000000FFFFFFFF

end

public section

variable [Kraken.Labels] (env : Env)

theorem eval_clmulLowS (a b : Sym) :
    (clmulLowS a b).eval env = NativeRustcVm.Field.clmulLow (a.eval env) (b.eval env) :=
  Lin.eval_clmulLowS env a b

theorem eval_shlS (a : Sym) {k : Nat} (hk : k < 64) : (shlS a k).eval env = a.eval env <<< k :=
  shl_apply _ hk

theorem eval_shrS (a : Sym) {k : Nat} (hk : k < 64) : (shrS a k).eval env = a.eval env >>> k :=
  shr_apply _ hk

theorem eval_reduceS (lo hi : Sym) :
    (reduceS lo hi).eval env = NativeRustcVm.Field.reduce (lo.eval env) (hi.eval env) := by
  simp only [reduceS, xorS, Sym.eval, xor_apply, eval_shlS env _ (show 1 < 64 by decide),
    eval_shlS env _ (show 3 < 64 by decide), eval_shlS env _ (show 4 < 64 by decide),
    eval_shrS env _ (show 63 < 64 by decide), eval_shrS env _ (show 61 < 64 by decide),
    eval_shrS env _ (show 60 < 64 by decide), NativeRustcVm.Field.reduce]

theorem eval_spreadStepS (s m : Nat) (x : Sym) (hs : s < 64) :
    (spreadStepS s m x).eval env =
      NativeRustcVm.Field.spreadStep s (BitVec.ofNat 64 m) (x.eval env) := by
  simp only [spreadStepS, andS, orS, Sym.eval, and_apply, or_apply, eval_shlS env _ hs,
    NativeRustcVm.Field.spreadStep]

theorem eval_spreadS (a : Sym) : (spreadS a).eval env = NativeRustcVm.Field.spread (a.eval env) := by
  simp only [spreadS, eval_spreadStepS env _ _ _ (show 1 < 64 by decide),
    eval_spreadStepS env _ _ _ (show 2 < 64 by decide), eval_spreadStepS env _ _ _ (show 4 < 64 by decide),
    eval_spreadStepS env _ _ _ (show 8 < 64 by decide),
    eval_spreadStepS env _ _ _ (show 16 < 64 by decide), andS, Sym.eval, and_apply,
    NativeRustcVm.Field.spread]

end

end NativeRustcVmX64.Field
