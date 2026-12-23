module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueDone
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueDispCode

/-!
# `AtInstance::value`'s dispatch: the pool's path (x86-64)

`value_pool`: from the tags zeroed (`c1394`) through the head (`head_at`) and the kit's pool path
(`disp_spec_pool` on `valueD`, `drain`'s contract `drain_conv` from `DrainSpecRaceFree` and
`ValueTrampSpec`, its precondition `preV_at`), to a stop entry, the dispatch's end with
`P1529` (`c1529_of_done`), or the inline path's head (`AtInl`) with the head's facts (`InlFrom`).

`ValueDispH`: the callees' contracts the pool's path takes.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

variable [Host]

/-- **The callees' contracts on the pool's path**, for some stack sizes within the call's:
`drain`'s for race-free jobs, the trampoline's (`ValueTrampSpec`), the futex wake's; the
closure's vtable; `WORKER_ID`'s `tls_index` and its cell off the workers' `SCRATCH` cells. -/
def ValueDispH (c : Call) : Prop :=
  ProveVt c.Rd c.m0.dmem valueSite.vt valueSite.tramp ∧ WorkerTls c.Rd c.m0.dmem c.X ∧
    CellOffScratch c.X ∧
    ∃ Sd Sw : Nat, Sd + drainFrame + 8 ≤ c.S ∧ Sw + 8 ≤ c.S ∧ FutexWakeSpec Sw ∧
      DrainSpecRaceFree c.rt Sd c.X.cell c.X.off ∧
      ValueTrampSpec c.rt Sd c.X.tbs c.X.off c.X.cell c.X.dtp

/-- **At the inline path's head from `c1394`** (`st`, ghosts `g`): the head's data `d0` with
`HeadV`, the run with the buffer there, data memory kept from the entry, and `AtInl`. -/
def InlFrom (k : Nat) (c : Call) (g : Nat → BitVec 64) (st st' : MachineState) : Prop :=
  ∃ (d0 : MachineData) (lines : Nat → BitVec 64 × Nat) (σc : RtState),
    HeadV k c g st d0 ∧ RunAt c lines ((g 131, 128 * c.X.T) :: blk1239 c g) (sp1 c) σc d0 ∧
    Kept c.m0.dmem d0.dmem ∧ AtInl valueSite k c [] d0 st'

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **The pool's path**: from the tags zeroed (`c1394`) to a stop entry, the dispatch's end
(`c1529`) or the inline path's head. -/
theorem value_pool (hp : Placed WitnessProve.code k) (he : Entry c) (hH : ValueDispH c)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c1529 (P1529 c) g' st') ∨ InlFrom k c g st st') st := by
  obtain ⟨hvt, hwt, hcs, Sd, Sw, hSd, hSw, hwake, hd, ht⟩ := hH
  refine (head_at hp he hA).bind fun s1 hs1 ↦ ?_
  obtain ⟨lines, σc, hh, -, hV⟩ := hs1
  have hr := hh.away.run
  have hk0 : Kept c.m0.dmem s1.data.dmem := fun q hq ↦ hh.away.kept _ (hh.away.at0.kept _ hq)
  have hB := hV.p.1
  refine (disp_spec_pool valueD k c (tasksM c) Sd Sw (BfV c g) (ValV c g)
    (PreV (Sd + drainFrame) c g) hp he hSd hSw hwake hvt c1394 (P1394 c) g st _ lines _ σc s1
    hB.run.2.1 (fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩) (drain_conv hd ht g σc lines)
    (fun s2 hd2 ↦ preV_at he hA hV hr hd2.keep hk0 hwt hcs hd2.rsp hSd hd2.rdi hd2.T2)
    hh).mono fun s3 h3 ↦ ?_
  rcases h3 with h3 | ⟨σ', lines', h3⟩ | h3
  · exact .inl h3
  · exact .inr (.inl ⟨g, c1529_of_done he hA hV hr hk0 h3⟩)
  · exact .inr (.inr ⟨s1.data, lines, σc, hV, hr, hk0, h3⟩)

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.value_pool

end ProverX64V3Clmul.KeccakGkr.Prove
