module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.EvalPar.PoolJoin
public import ProverX64V3Clmul.Mle.EvalPar.EntJ
public import ProverX64V3Clmul.Mle.MleEval.Kit

/-!
# `mle_eval_par`'s contract from its parts (x86-64)

`mleEvalPar_spec`: the entry (`entry`: the asserts, the empty table, `mle_eval` below
`PAR_THRESHOLD`), `packed_eq` (`packed_call`, `packed_mid`), `high` (`high_spec`), the slots
(`slots_spec`), `IN_TASK` (`task_spec`), the inline path (`inline_path`) or the pool's path
(`pool_path`), each ending in the combine and the tail; at the return the run's state gives
`MleEvalParPost` (`Mid.post`, through `DispParts.post`). Every live block of the entry has a byte
(`LivePos`), from `RtPre`'s `LiveMapped` (`livePos_of_liveMapped`).
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Mle.MleEval (LivePos livePos_of_liveMapped)
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Born Gf mleDisp DispParts FillTabSpec)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqSpec)
open ProverX64V3Clmul.Field.MultilinearMleEvalPar (code)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σc : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {Lc : Nat → BitVec 64 × Nat} {m0 m : MachineData}

/-- **The return**, at the end of the run with no block newly live (every live block of a byte,
`LivePos`): `mle_eval_par`'s (`MleEvalParPost`). -/
theorem Mid.post {rs ts ro : List (BitVec 64 × Nat)} {table : List K} {point : List E}
    (hP : DispParts rt S σ T pool wp cell sc rs ts ro m0) (hrdi : (reg m0 .rdi, 24) ∈ rs)
    (C : Mid rt S σ (mleDisp T pool wp cell sc σ.thr) sc.lines m0 σc Lc m) (hpos : LivePos σ)
    (hnl : NewLiveIn σ σc T sc.lines Lc [])
    (hsv : ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r) (hdf : m.df = false)
    (hval : BytesAt m.dmem (reg m0 .rdi) (mleValue table point).toBytes) :
    MleEvalParPost rt S σ T pool wp cell sc table point m0 m := by
  have hf := FillTab.Frame.drop_born (C.frame.mono
    (W' := fun q ↦ (scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q ∨
      (mleDisp T pool wp cell sc σ.thr).W sc.lines m0.dmem q) ∨ Born σ m0 q)
    (fun q hq ↦ by
      rcases hq with hq | hq | hq | hq
      · exact .inl (.inl hq)
      · exact .inl (.inr (.inl hq))
      · exact .inl (.inr (.inr hq))
      · exact .inr hq) fun _ h ↦ h)
  have hin : WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 := by
    have := C.disp.pub.inTask
    rwa [FillTab.mleDisp_it] at this
  exact hP.post hrdi hf (fun q hq ↦ hq) (fun q hq ↦ hq)
    (SavedOff.of hsv (C.frame.1.mono fun _ h ↦ h.elim .inl FillTab.gf_iff.mp)) hdf
    (MleEval.live_of_pos hpos C.live) C.disp C.since (fun i hi q hq ↦ FillTab.gf_iff.mp (C.newLines i hi q hq))
    (fun b hb hc ↦ (hnl b hb hc).resolve_left (by simp)) C.hole hin hval

end

public section

variable [Host] {k : Nat}

/-- **`mle_eval_par`'s contract** (`MleEvalParSpec`), under the callees' contracts (`mle_eval`;
`packed_eq` and `fill_eq_table` for every dispatch of the thread whose block is `tb`, `SCRATCH` at
`off`; `malloc`, `posix_memalign`, `free`, `__tls_get_addr` with `Sc` bytes of stack; the
trampoline's `__tls_get_addr` with `St`; its procedure linkage table entry; the pool's `drain` with
`Sd`), the trampoline and the row evaluation placed. -/
theorem mleEvalPar_spec (hp : Placed code k) {kt kE : Nat}
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpE : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kE) {rt : Runtime} {S Sc : Nat}
    {cell tb : BitVec 64} {off : Nat} (hEval : MleEvalSpec rt S cell tb off)
    (hPE : ∀ T pool wp (sc : Scratches) thr, sc.tbs 0 = tb → sc.off = off →
      PackedEqSpec rt Sc (mleDisp T pool wp cell sc thr))
    (hFill : ∀ T pool wp (sc : Scratches) thr, sc.tbs 0 = tb → sc.off = off →
      FillTabSpec rt Sc (mleDisp T pool wp cell sc thr))
    (hmal : MallocSpec rt Sc) (hpm : PosixMemalignSpec rt Sc) (hfree : FreeSpec rt Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr")
    {St Sd : Nat} (htlsT : TlsGetAddrSpec rt St tb)
    (hbud : rt.budget ≤ St) (h24 : 24 ≤ St) (hSt : St + 152 ≤ Sd) (hd : DrainSpecMachine rt Sd cell off)
    (hSd : Sd + drainFrame ≤ Sc)
    (hS : stackNeed Sc ≤ S) (hSc : 160 ≤ Sc) :
    MleEvalParSpec rt S cell tb off := by
  intro σ T pool wp sc table point htb hoff m hpre
  subst htb hoff
  have hb0 := hpre.base hS
  have hpos : LivePos σ := livePos_of_liveMapped hb0.rt.2.2.1.2.2
  have hS304 : 304 ≤ S := by unfold stackNeed at hS; omega
  -- The tail's end is the contract's.
  have hgoal : ∀ st, TailGoal rt S σ (mleDisp T pool wp cell sc σ.thr) sc.lines table point m st →
      Goal rt S σ T pool wp cell sc table point m st := fun st h ↦ by
    rcases h with ⟨hpc, hrsp, ⟨σ', lines', hmid, hnl⟩, hsv, hdf, hval⟩ | hstop
    · exact .inl ⟨hpc, hrsp, Mid.post hpre.parts (by simp [mleRegions]) hmid hpos hnl hsv hdf hval⟩
    · exact .inr hstop
  refine entry hp hEval hS304 rfl rfl hpre fun st hA ↦ ?_
  refine packed_call (hPE T pool wp sc σ.thr rfl rfl) hS hSc hpre hA (fun _ h ↦ .inr h)
    fun st' hpc hrsp hpost ↦ ?_
  have he := hpre.ent hS hSc hA.len_ne hA.len_le hA.n3 hA.dvd hA.big
  obtain ⟨σc, linesc, p, hH⟩ := packed_mid hb0 he.n hA hpc hrsp hpost
  refine high_spec hp hmal (hFill T pool wp sc σ.thr rfl rfl) he hH (fun _ h ↦ .inr h)
    fun st2 σ2 l2 hi hS2 ↦ ?_
  refine slots_spec hp hpm he hS2 (fun _ h ↦ .inr h) fun st3 σ3 l3 sl hT3 ↦ ?_
  have hj := hpre.entJ
  refine task_spec hp htls hplt he hb0 hT3 (fun st4 σ4 dz h4 ↦ ?_) fun st4 σ4 dz _ hT h4 ↦ ?_
  · exact (inline_path hp hpT hpE htlsT hplt (by omega) h24 hfree hb0 he hj h4).mono hgoal
  · exact (pool_path (X := mleDisp T pool wp cell sc σ.thr) (Sd := Sd) hp hpT hpE hbud h24 hfree hd hSd hSt hb0 he hj
      (hpre.entryOk) (fun _ hq ↦ hpre.ro_free hq) hT h4).mono hgoal

end

#guard_axioms ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_spec

end ProverX64V3Clmul.Mle.EvalPar
