module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SweepGProgram
public import X86.Pilot.SweepKProgram
public import X86.Pilot.ADCuts
public import X86.Pilot.ADEqT
public import X86.Pilot.ADChild5
public import X86.Pilot.ADGrind16
public import X86.Pilot.ADLow14
public import X86.Pilot.ADHigh9
public import X86.Pilot.ADWt8
public import X86.Pilot.ADLR7
public import X86.Pilot.ADRows24
public import X86.Pilot.SweepST2Program
public import X86.Pilot.FromElemLvProgram
public import X86.Pilot.SweepDRdProgram
public import X86.Code.F.Multilinear_eq_table_serial
public import X86.Code.F.Deferred_round
public import X86.Code.F.Push
public import X86.Code.F.Field_g_pow
public import X86.Code.Placed

/-!
# Sweep AD in the program

`aggregate_deferred_claims::<StableProver>` (`Deferred_aggregate_deferred_claims`) by `ADCuts.spec`: its proved callees
discharged by their program theorems (`eq_table_serial` as `ADCallees.EqT` by `eqT48`), libc's allocator succeeding;
`Hints::push` by `hintsPushH`, `round` by `deferredRound'`; the steps (`ADCuts.Steps`) by `ADEntry.entryOk`,
`ADChild.childOk`, `ADGrind.grindOk`, `ADLow.lowOk`, `ADLR.lowRoundOk` with `ADRows.rowsOk`, `ADWt.weightOk`,
`ADHigh.highRoundOk`; left as hypotheses: `dispatch`'s contract (the pool), `ADRows.EndBelow` and the exit
(`ADCuts.ExitOk`).
-/

namespace X86.Pilot

open X86.Pilot.ADCallees

@[expose] public section

/-- The callees' contracts in the program, given `Hints::push`'s and `dispatch`'s. -/
theorem adCalls [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {Kc D : Nat}
    (hd : DispatchKit.DispatchSpec D)
    (hhp : ∀ hs, Spec (Host.addrOf X86.Code.F.Push.offset) (HPush.Pre Kc hs) (HPush.Post Kc hs)) :
    ADCuts.Calls Kc D where
  hfs := Spec.at_entry (X86.Code.F.Keccak256_hash_from_state.placed h) X86.Code.F.Keccak256_hash_from_state.entry_at
    (hashFromState h)
  kf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f.placed h) X86.Code.F.Keccak256_keccak_f.entry_at
    (keccak256KeccakF h)
  mc := memcpy h
  gp := Spec.at_entry (X86.Code.F.Field_g_pow.placed h) X86.Code.F.Field_g_pow.entry_at (fieldGPow h)
  ab := Spec.at_entry (X86.Code.F.Absorb.placed h) X86.Code.F.Absorb.entry_at (fsAbsorb h)
  fn := Spec.at_entry (X86.Code.F.Lanes_first_nonce.placed h) X86.Code.F.Lanes_first_nonce.entry_at (firstNonce h)
  rs := Spec.at_entry (X86.Code.F.Reserve_2.placed h) X86.Code.F.Reserve_2.entry_at (GrowNN.reserve_2 h hlibc)
  fe := fromElemF128Lv h hlibc
  pw := Spec.at_entry (X86.Code.F.Field_powers.placed h) X86.Code.F.Field_powers.entry_at (fieldPowers h hlibc)
  eq := Spec.at_entry (X86.Code.F.Multilinear_eq_table_serial.placed h)
    X86.Code.F.Multilinear_eq_table_serial.entry_at (eqT48 h hlibc)
  ax := Spec.at_entry (X86.Code.F.Field_axpy.placed h) X86.Code.F.Field_axpy.entry_at (fieldAxpy h)
  rd := Spec.at_entry (X86.Code.F.Deferred_round.placed h) X86.Code.F.Deferred_round.entry_at
    (Spec.post (Spec.pre (deferredRound' h hlibc) fun _ hp => ⟨hp.rd, hp.g0, hp.u2, hp.kLo, hp.rcNw, hp.tG, hp.hG⟩)
      fun _ _ _ hq => hq.1)
  fi := Spec.at_entry (X86.Code.F.From_iter_4.placed h) X86.Code.F.From_iter_4.entry_at (fromIter4 h hlibc)
  ra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (rustAllocNN h hlibc)
  dsp := hd
  task := Spec.at_entry (X86.Code.F.New_call_20.placed h) X86.Code.F.New_call_20.entry_at (dotRowsTask h)
  hp hs := Spec.at_entry (X86.Code.F.Push.placed h) X86.Code.F.Push.entry_at (hhp hs)
  mal := hlibc.mallocOk
  fr := hlibc.free

/-- `round`'s contract as the high rounds take it (`ADHigh.RdZ`): `DRd`'s. -/
theorem rdZ [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {Kc : Nat} : ADHigh.RdZ Kc :=
  Spec.at_entry (X86.Code.F.Deferred_round.placed h) X86.Code.F.Deferred_round.entry_at
    (Spec.post (Spec.pre (deferredRound' h hlibc) fun _ hp => ⟨hp.rd, hp.g0, hp.u2, hp.kLo, hp.rcNw, hp.tG, hp.hG⟩)
      fun _ _ _ hq => hq)

/-- `aggregation::deferred::aggregate_deferred_claims::<StableProver>`: its contract at its address in the program,
its proved callees discharged (`Hints::push` with a window of at least 328 bytes, a nonempty registry, `round` with
480 bytes of stack), libc's allocator succeeding; given `dispatch`'s contract (its frames `D + 200 ≤ Kc`), the low
`eq` table's block ending below `2^64` (`ADRows.EndBelow`, `from_iter`'s slice end) and the exit (`ADCuts.ExitOk`). -/
theorem aggregateDeferredClaims [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {K Kc D : Nat} (hd : DispatchKit.DispatchSpec D)
    (hsz : 0 < AllocModel.size) (hKc : 328 ≤ Kc) (hK480 : 480 ≤ Kc)
    (hD : D + 200 ≤ Kc) (hEB : ADRows.EndBelow X86.Code.F.Deferred_aggregate_deferred_claims.offset K Kc)
    (hx : ADCuts.ExitOk X86.Code.F.Deferred_aggregate_deferred_claims.offset K Kc D) :
    Spec (Host.addrOf X86.Code.F.Deferred_aggregate_deferred_claims.offset) (ADDefs.Pre K Kc) (ADDefs.Post K) :=
  ADCuts.spec (X86.Code.F.Deferred_aggregate_deferred_claims.placed h)
    (adCalls h hlibc hd fun hs => hintsPushH h hlibc hsz hKc hs)
    ⟨ADEntry.entryOk, ADChild.childOk, ADGrind.grindOk, ADLow.lowOk,
      ADLR.lowRoundOk (rdZ h hlibc) hK480 (ADRows.rowsOk hEB hD),
      ADWt.weightOk, ADHigh.highRoundOk (rdZ h hlibc) hK480, hx⟩

end

end X86.Pilot
