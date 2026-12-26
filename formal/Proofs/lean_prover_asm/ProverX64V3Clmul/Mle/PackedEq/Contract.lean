module

public import ProverX64V3Clmul.Mle.EqTab.Contract
public import ProverAsm.Runtime.Sites.MleEvalParModel
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearPackedEq

/-!
# `packed_eq`'s contract (x86-64)

`packed_eq(r) -> Vec<Weights8>` (`primitives::multilinear`): the `Vec`'s 24 bytes `out` at RDI, `r`
at RSI with its length `n` in RDX. It allocates `24 · 2^n` bytes `buf` by `malloc`, fills them by
`fill_eq_table(r, buf)` (`FillTab.FillTabSpec`), then, for `W = 2^n / 8` blocks of eight weights,
allocates `192 · W` bytes `p` aligned to `64` by `posix_memalign` (for `W = 0` the dangling pointer
`64`), packs each eight entries of `buf` into a `Weights8` (`FieldE.Weights8.new`) at
`p + 192 · c`, writes `(capacity, pointer, length) = (W, p, W)` at `out` and frees `buf` by a tail
call of `free`. Its panics (`handle_error` when `malloc` or `posix_memalign` fails,
`fill_eq_table`'s) are stop entries, so the contract is a `SpecOrStop`.

`PackedEqPre` is `eq_table`'s precondition (`EqTab.EqTabPre`): the same frame (`64` bytes) and the
same callee `fill_eq_table`, whose stack covers `posix_memalign`'s and `free`'s.

`PackedEqPost rt S σ X lines D r`: the callee-saved registers and mapped memory kept, the direction
flag clear; `out` holds `(W, p, W)` and the weights at `p` are `packedEq r`
(`ProverAsm.Runtime.weightsAt`, `ProverAsm.Mle.packedEq`); the run's effect a `Frame` that writes the
stack, `out` and `D`, and hands the runtime only the workers' scratches' lines; for `W > 0`, `p`'s
block live and `64`-aligned, its bytes the runtime's, unmapped or a line at the entry (`fill_eq_table`
may hand the lines back before `posix_memalign` runs); the live blocks other
than the lines kept; the dispatch's shared memory again, its new lines apart from `p`'s block, the
workers' array as `CallSince` says; no block newly live but `p`'s and the scratches' new lines (`NewLiveIn`: `buf`
is freed); the hole left alone (`HoleKept`).
-/

namespace ProverX64V3Clmul.Mle.PackedEq

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.KeccakGkr (Frame)

@[expose] public section

/-- **`packed_eq`'s precondition**: `eq_table`'s. -/
abbrev PackedEqPre [Kraken.Labels] (rt : Runtime) (S Sc : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop) (r : List E) (m : MachineData) : Prop :=
  EqTab.EqTabPre rt S Sc σ X lines D r m

/-- **`packed_eq`'s postcondition.** -/
def PackedEqPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop) (r : List E) (m m' : MachineData) :
    Prop :=
  let W := 2 ^ r.length / 8; let out := reg m .rdi
  SavedOff (RtMem σ X.T lines m.dmem) m m' ∧ m'.df = false ∧ HoleKept m m' ∧ ∃ (σ' : RtState) (p : BitVec 64),
    Frame rt σ σ' (fun q ↦ scratch m S q ∨ InRange out 24 q ∨ D q)
      (fun q ↦ ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) m m' ∧
    WordAt m'.dmem out 8 W ∧ WordAt m'.dmem (out + 8#64) 8 p.toNat ∧
    WordAt m'.dmem (out + 16#64) 8 W ∧
    (∀ threads, weightsAt m'.dmem p W = ProverAsm.Mle.packedEq threads r) ∧
    (0 < W → p ≠ 0 ∧ p.toNat % 64 = 0 ∧ (p, 192 * W) ∈ σ'.live ∧
      ∀ i < 192 * W, σ.own (p + BitVec.ofNat 64 i) ∨ (m.dmem.get? (p + BitVec.ofNat 64 i)).isNone ∨
        ∃ j < X.T, InRange (lineBlock (lines j)).1 (lineBlock (lines j)).2 (p + BitVec.ofNat 64 i)) ∧
    (∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (lines i)) → b ∈ σ'.live) ∧
    ∃ lines', DispAt X σ' lines' m'.dmem ∧
      (∀ i < X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
        σ.own q ∨ (m.dmem.get? q).isNone ∨ D q) ∧
      (∀ i < X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
        ¬ InRange p (192 * W) q) ∧
      (2 ≤ X.T → CallSince X.T X.p X.wp [] σ lines m.dmem σ' lines' m'.dmem) ∧
      NewLiveIn σ σ' X.T lines lines' [(p, 192 * W)]

/-- **`packed_eq`'s contract** (`PackedEqSpec`): for every runtime state, workers' scratches, bytes
`D` the dispatch may write, and `r`. -/
def PackedEqSpec [Host] (rt : Runtime) (Sc : Nat) (X : Disp) : Prop :=
  ∀ S σ lines D r, SpecOrStop (Kraken.label! Field.MultilinearPackedEq.entryLabel)
    (PackedEqPre rt S Sc σ X lines D r) (PackedEqPost rt S σ X lines D r)

end

end ProverX64V3Clmul.Mle.PackedEq
