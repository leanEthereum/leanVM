module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SweepGProgram
public import X86.Pilot.SweepKProgram
public import X86.Pilot.ADCuts
public import X86.Pilot.ADEqT
public import X86.Pilot.ADChild3
public import X86.Pilot.ADWalks
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Sym
public import X86.Pilot.ADGrind15
public import X86.Pilot.ADLow9
public import X86.Spec.Kit
public import X86.Pilot.ADWt5
public import X86.Pilot.ADRows15
public import X86.Pilot.ADRw
public import X86.Pilot.ADX10
public import X86.Pilot.ADHigh9
public import X86.Pilot.ADLR7
public import X86.Pilot.SweepSTLvProgram
public import X86.Pilot.SdTail
public import X86.Pilot.SweepST2Program
public import X86.Pilot.FromElemLvProgram
public import X86.Pilot.SweepDRdProgram
public import X86.Code.F.Multilinear_eq_table_serial_5b3c2f89
public import X86.Code.F.Deferred_round_58de4d22
public import X86.Code.F.Push_e369d0fd
public import X86.Code.F.Field_g_pow_4c6df8db
public import X86.Code.Placed

/-!
# Sweep AD in the program

`aggregate_deferred_claims::<StableProver>` (`Deferred_aggregate_deferred_claims`) by `ADCuts.spec`: its proved callees
discharged by their program theorems (`eq_table_serial` as `ADCallees.EqT` by `eqT48`), libc's allocator succeeding;
`Hints::push` by `hintsPushH`; `round` is not proved yet: `rdZ` takes the hypothesis `hDeferredRound'`, `DRd`'s
contract, restated for the new code (`kLo : 784 ≤ K` covers `grind_from`'s frame; `sG`, the state apart from the
registry); `X86.Auto.DRdA` has its skeleton, walks and entry facts; the steps (`ADCuts.Steps`) by `ADEntry.entryOk`,
`ADChild.childOk`, `ADGrind.grindOk`, `ADLow.lowOk`, `ADLR.lowRoundOk` with `ADRows.rowsOk`, `ADWt.weightOk`,
`ADHigh.highRoundOk`, `ADX.exitOk` (with `Hints::push`'s liveness, `hintsPushLv`); the low `eq` table's block below
`2^64` (`ADRows.EndBelow`) by `ADX.endBelow` from `Sd.TopOk`; left as a hypothesis: `dispatch`'s contract (the pool).
-/

namespace X86.Pilot

open X86.Pilot.ADCallees

@[expose] public section

/-- `round`'s contract as the high rounds take it (`ADHigh.RdZ`): `DRd`'s, from the hypothesis `hDeferredRound'`
(the pre-switch contract, unverified for the new code of `round`). -/
theorem rdZ [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {Kc : Nat}
    (hDeferredRound' : ∀ (_ : Alloc.Libc) {K : Nat},
      Spec (Host.addrOf X86.Code.F.Deferred_round_58de4d22.offset) (DRd.Pre K) (DRd.Post K)) : ADHigh.RdZ Kc :=
  Spec.at_entry (X86.Code.F.Deferred_round_58de4d22.placed h) X86.Code.F.Deferred_round_58de4d22.entry_at
    (Spec.post (Spec.pre (hDeferredRound' hlibc)
      fun _ hp => ⟨hp.rd, hp.g0, hp.u2, hp.kLo, hp.rcNw, hp.tG, hp.hG, hp.sG⟩) fun _ _ _ hq => hq)

end

end X86.Pilot
