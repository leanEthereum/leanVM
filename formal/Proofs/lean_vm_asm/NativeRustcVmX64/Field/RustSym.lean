module

public import Elf.X64.Sym.LinSpec
public import NativeRustcVm.Field.Rust

/-!
# `field.rs`'s products as symbolic values (x86-64)

Shorthands for symbolic values; `Lin`'s `reduceS`, `spreadS` and `clmulLowS`, the reduction, `spread` and the
carry-less product's low word (`Common.Clmul.Rust`) as symbolic values of their arguments, each evaluating to
the transcription of the arguments' values (`eval_reduceS`, `eval_spreadS`, `eval_clmulLowS`), for `Lin.check`
to compare with rustc's.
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
    (reduceS lo hi).eval env = NativeRustcVm.Field.reduce (lo.eval env) (hi.eval env) :=
  Lin.eval_reduceS env lo hi

theorem eval_spreadS (a : Sym) : (spreadS a).eval env = NativeRustcVm.Field.spread (a.eval env) :=
  Lin.eval_spreadS env a

end

end NativeRustcVmX64.Field
