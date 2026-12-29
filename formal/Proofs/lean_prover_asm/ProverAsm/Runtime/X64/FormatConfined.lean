module

public import ProverX64V3Clmul.Execute.FormatContract
public import ProverAsm.Runtime.X64.Confined

/-!
# `format_inner`'s contract under a step relation

`FormatInnerSpecR tr`: `FormatInnerSpec` by a run under `tr` (`Confined.lean`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- `FormatInnerSpec` under `tr`. -/
def FormatInnerSpecR [Host] (tr : Steps) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ps args ts, SpecOrAllocR tr (Kraken.label! fmtInnerLabel) (FormatInnerPre rt S σ ps args ts)
    (FormatInnerPost rt S σ (fmtText ps ts))

/-- The regions that `format_inner` reads (`FormatInnerPre`): the template, the arguments, what they point at, and the
constants. -/
def fmtRegs [Kraken.Labels] (ps : List FmtPiece) (xs : List FmtArg) (m : MachineData) : List (BitVec 64 × Nat) :=
  (reg m .rsi, (fmtTemplate ps).length) :: (reg m .rdx, 16 * xs.length) :: (xs.flatMap FmtArg.reads ++ fmtConstRegions)

end

public section

/-- A larger stack budget. -/
theorem FormatInnerSpecR.up [Host] {tr : Steps} {rt : Runtime} {S S' : Nat} (h : FormatInnerSpecR tr rt S)
    (hle : S ≤ S') : FormatInnerSpecR tr rt S' :=
  fun σ ps args ts m hm ↦ (h σ ps args ts m (FormatInnerPre.down hle hm)).monoR fun _ hq ↦
    hq.imp_left fun ⟨h1, h2, hq⟩ ↦ ⟨h1, h2, by
      obtain ⟨hdf, σ', eb, cap, ptr, hpost, hno, hstr, heb, hl, hh, hk⟩ := hq
      exact ⟨hdf, σ', eb, cap, ptr, RtPost.up hm.1.1 hle hpost, hno, hstr, heb, hl,
        fun b hb ↦ Handed.up hm.1 (fun _ hf ↦ hf.elim) (hh b hb), hk⟩⟩

end

end ProverAsm.Runtime
