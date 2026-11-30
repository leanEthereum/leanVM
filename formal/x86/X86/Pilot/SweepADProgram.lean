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
`Hints::push` by `hintsPushH`, `round` by `deferredRound'`; left as hypotheses: `dispatch`'s contract (the pool)
and the function's steps (`ADCuts.Steps`) but the entry (`ADEntry.entryOk`), a child (`ADChild.childOk`), the
grind (`ADGrind.grindOk`) and a low weight (`ADLow.lowOk`).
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
      fun _ _ _ hq => hq)
  fi := Spec.at_entry (X86.Code.F.From_iter_4.placed h) X86.Code.F.From_iter_4.entry_at (fromIter4 h hlibc)
  ra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (rustAllocNN h hlibc)
  dsp := hd
  task := Spec.at_entry (X86.Code.F.New_call_20.placed h) X86.Code.F.New_call_20.entry_at (dotRowsTask h)
  hp hs := Spec.at_entry (X86.Code.F.Push.placed h) X86.Code.F.Push.entry_at (hhp hs)
  mal := hlibc.mallocOk
  fr := hlibc.free

/-- `round`'s contract with the held-challenge word zero and every other registry entry kept (`ADHigh.PostZ`), at its
address: `DRd.Post` does not state these two yet. -/
def RdZProg [XHost] [AllocModel] (Kc : Nat) : Prop :=
  Spec (Host.addrOf X86.Code.F.Deferred_round.offset) (DRd.Pre Kc) fun m m' => DRd.Post Kc m m' ∧
    word m'.dmem (RoundAD.selfOf m) = 0 ∧
    ∀ q, (m.dmem.get? q).isSome → ¬InAny (RoundAD.blks m) q →
      AllocModel.live m'.dmem q = AllocModel.live m.dmem q

theorem rdZ [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {Kc : Nat} (hz : RdZProg Kc) : ADHigh.RdZ Kc :=
  Spec.at_entry (X86.Code.F.Deferred_round.placed h) X86.Code.F.Deferred_round.entry_at
    (Spec.post (Spec.pre (show Spec _ _ _ from hz) fun _ hp => ⟨hp.rd, hp.g0, hp.u2, hp.kLo, hp.rcNw, hp.tG, hp.hG⟩)
      fun _ _ _ hq => hq)

/-- `aggregation::deferred::aggregate_deferred_claims::<StableProver>`: its contract at its address in the program,
its proved callees discharged (`Hints::push` with a window of at least 328 bytes, a nonempty registry), libc's
allocator succeeding; given `dispatch`'s contract, `round`'s with the two facts `DRd.Post` lacks (`RdZProg`, `480`
bytes of its stack), and the interface's steps but the entry, a child, the grind, a low weight, a weight and a high
round (`ADEntry.entryOk`, `ADChild.childOk`, `ADGrind.grindOk`, `ADLow.lowOk`, `ADWt.weightOk`,
`ADHigh.highRoundOk`). -/
theorem aggregateDeferredClaims [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {K Kc D : Nat} (hd : DispatchKit.DispatchSpec D)
    (hsz : 0 < AllocModel.size) (hKc : 328 ≤ Kc) (hK480 : 480 ≤ Kc) (hz : RdZProg Kc)
    (hr : ADCuts.LowRoundOk X86.Code.F.Deferred_aggregate_deferred_claims.offset K Kc D)
    (hx : ADCuts.ExitOk X86.Code.F.Deferred_aggregate_deferred_claims.offset K Kc D) :
    Spec (Host.addrOf X86.Code.F.Deferred_aggregate_deferred_claims.offset) (ADDefs.Pre K Kc) (ADDefs.Post K) :=
  ADCuts.spec (X86.Code.F.Deferred_aggregate_deferred_claims.placed h)
    (adCalls h hlibc hd fun hs => hintsPushH h hlibc hsz hKc hs)
    ⟨ADEntry.entryOk, ADChild.childOk, ADGrind.grindOk, ADLow.lowOk, hr, ADWt.weightOk,
      ADHigh.highRoundOk (rdZ h hz) hK480, hx⟩

end

end X86.Pilot
