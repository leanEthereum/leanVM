module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its allocations: the leaves' checks

A walk's leaves, besides `walkOkS`'s check, pass `leafA`: a stop call, or the one way on, its ghosts kept (`σId`) or
the expected ones, the failed null check of the last block and `malloc`'s size (RDI). The single cuts' checks
(`gx574` to `gx625`) and the families' (`fL`, `fR`, `fU`, checked in `S2AWalksLA`, `S2AWalksUA`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-! ## The leaves' ghosts and conditions -/

/-- The null check of ghost `j`'s block: `j & j == 0`. -/
def nullC (j : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)

/-- An edge's ghosts keep their values: each entry is the ghost itself. -/
def σId (σ : List (Nat × Sym)) : Bool := σ.all fun q => q.2 == .var q.1

/-- **A leaf of the allocations**: a stop call, or the one way on (`stop`) to `B`, its ghosts (but `ex`), its
conditions and state passing `chk`. -/
def leafA (stop : Stop) (B : Cut2) (ex : List Nat)
    (chk : List (Nat × Sym) → List (SBool × Bool) → SState → Bool) (lf : Leaf) : Bool :=
  (match lf.stop with | .at i => stopSites.contains i | _ => false) ||
    (lf.stop == stop && chk (σOfX ex B lf.S) lf.conds lf.S)

/-- `malloc`'s call of `n` bytes (RDI), RSP the callees' return slot. -/
def mallocA (rdi : Sym) (S : SState) : Bool := S.reg .rdi == some rdi && S.reg .rsp == some (.ptr 0 0)

/-- Every leaf of the walk from `A` passes `f`. -/
def walkA (A : Cut2) (f : Leaf → Bool) : Bool :=
  match run code jt cutsS2 A.i A.S with
  | some lv => lv.all f
  | none => false

/-- `taus[KECCAK]` masked by `63` (ghost 93), as `w580` computes it. -/
def s49 : Sym := .bin .and .W32 (.var 49) (.lit 63)

/-- `w580`'s ghosts into `cL 0`: `2^steps` (96), `8 · 2^steps` (97), `log2` of the memory's length (100), `steps`
(93). -/
def σ580 : List (Nat × Sym) :=
  [(96, .bin .shl .W64 (.lit 1) s49), (97, .bin .shl .W64 (.lit 8) s49), (100, .un .ctz .W64 (.var 24)), (93, s49)]

/-- `w580`'s condition into `cL 0`: `8 · 2^steps` overflows nothing and `steps < 61`. -/
def cond580 : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rcx) (.ite ((SBool.cmp .ult .W64 (.bin .shl .W64 (.lit 8) s49)
    (.lit 9223372036854775800)).not.and (SBool.cmp .eq .W64 (.bin .shl .W64 (.lit 8) s49)
    (.lit 9223372036854775800)).not) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.lit 8) (.ite (SBool.cmp .ult .W64 s49 (.lit 61)).not (.lit 1) (.lit 0)))) (.lit 0)

/-- `cL k`'s leaf: `malloc` of a block's `8 · 2^steps` bytes (ghost 97), returning at `cR k`. -/
def fL (k : Nat) : Leaf → Bool :=
  leafA (.call "malloc" 610) (cR k) [101 + k] fun σ _ S => σ.isEmpty && mallocA (.var 97) S

/-- `cR k`'s leaf below the last block: block `k` not null, back to the loop's head at `cL (k + 1)`. -/
def fR (k : Nat) : Leaf → Bool :=
  leafA (.at 607) (cL (k + 1)) [] fun σ c _ => σId σ && c.contains (nullC (101 + k), false)

/-- `cR 35`'s leaf: the last block not null, `malloc` of the input words' 648 bytes, returning at `c622`. -/
def fR35 : Leaf → Bool :=
  leafA (.call "malloc" 622) c622 [99] fun σ c S => σ.isEmpty && c.contains (nullC 136, false) && mallocA (.lit 648) S

/-- `cU j`'s leaf below the last block: input block `j` not null, `malloc` of the next, returning at `cU (j + 1)`. -/
def fU (j : Nat) : Leaf → Bool :=
  leafA (.call "malloc" (retsU.getD (j + 1) 0)) (cU (j + 1)) [138 + j] fun σ c S =>
    σ.isEmpty && c.contains (nullC (137 + j), false) && mallocA (.var 97) S

/-- `cU 26`'s leaf: the last input block not null, to the allocations' end `c829`. -/
def fU26 : Leaf → Bool := leafA (.at 829) c829 [] fun σ c _ => σId σ && c.contains (nullC 163, false)

/-! ## The leaves' checks -/

theorem gx574 : walkA c574 (leafA (.call "malloc" 578) c578 [98] fun σ _ S => σ.isEmpty && mallocA (.lit 864) S) =
    true := by
  decide +kernel

theorem gx578 : walkA c578 (leafA (.at 580) c580 [] fun σ c _ => σId σ && c.contains (nullC 98, false)) = true := by
  decide +kernel

theorem gx580 : walkA c580 (leafA (.at 607) (cL 0) [] fun σ c _ => σ == σ580 && c.contains (cond580, true)) =
    true := by
  decide +kernel

theorem gx622 : walkA c622 (leafA (.at 625) c625 [] fun σ c _ => σId σ && c.contains (nullC 99, false)) = true := by
  decide +kernel

theorem gx625 : walkA c625 (leafA (.call "malloc" 640) (cU 0) [137] fun σ _ S => σ.isEmpty && mallocA (.var 97) S) =
    true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
