module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsEnter
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsKit
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsJob
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsDrain

/-!
# `step_sums`' sums: the segment `883 → 1153` (x86-64)

`seg_883`: from the `BitFold`s built (`c883`) to `IN_TASK` cleared after the sums' dispatch
(`c1153`, `P1153`), or a stop, under the callees' contracts `Sums1153H`: the buffer (`malloc`,
`memset`) and the closure's words to the head (`to1018`), then the dispatch (`disp_1153`): the
kit's `disp_spec` on the site's walks (`kitD2`, `kitI2`) with the calls' preconditions `Pre2D` and
`Pre2` (`pre2_at`; the buffer is none of the dispatch's shared bytes), back at `c1153`
(`done_enter`). `seg_883` takes `drain`'s contract for race-free jobs and the trampoline's
(`SumsTrampSpec`) for the dispatch's two calls.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

variable [Host]

/-- **The callees' contracts `883 → 1153` takes**: `malloc`, `memset`; the closure's vtable; for
some stack sizes within the call's, the futex wake's, `drain`'s for race-free jobs and the
trampoline's (`SumsTrampSpec`), which give `drain`'s on the published sums job and the inline
call's (`sumsDrainSpec`, `sumsInlineSpec`). -/
def Sums1153H (c : Call) : Prop :=
  MallocSpec c.rt c.S ∧ MemsetSpec c.S ∧ ProveVt c.Rd c.m0.dmem sumsVt sumsTramp ∧
    ∃ St Sw : Nat, St + drainFrame + 8 ≤ c.S ∧ Sw + 8 ≤ c.S ∧
      FutexWakeSpec Sw ∧ DrainSpecRaceFree c.rt St c.X.cell c.X.off ∧
      SumsTrampSpec c.rt St c.X.T c.X.tbs c.X.off c.X.cell

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **The sums' dispatch** from the head (`c1018`) to `c1153`, or a stop, by the kit's
`disp_spec` on the site's walks, under the calls' contracts. -/
theorem disp_1153 (hp : Placed WitnessProve.code k) (he : Entry c) {Sd Si Sw : Nat}
    (hSd : Sd + drainFrame + 8 ≤ c.S) (hSi : Si + 8 ≤ c.S) (hSw : Sw + 8 ≤ c.S)
    (hwake : FutexWakeSpec Sw) (hdr : SumsDrainSpec c.rt Sd c.X.T c.X.tbs c.X.off c.X.cell)
    (hin : SumsInlineSpec c.rt Si c.X.T c.X.tbs c.X.off c.X.cell)
    (hvt : ProveVt c.Rd c.m0.dmem sumsVt sumsTramp) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1153 (P1153 c) g' st') st := by
  obtain ⟨tns, hf, hr0⟩ := hA.p.p.1.run
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := hr0
  have hw0 := Away.of_at2 hA hr hA.p.p.1.p.k.df
  -- The buffer is none of the dispatch's shared bytes: not `WORKER_ID`, not the pool.
  have hap : ∀ (st' : MachineState), AtDrain K2 k c (n2 c) Sd st.data st' →
      ∀ q, InRange (g 82) (48 * nM c) q →
        ¬ InRange c.X.cell 8 q ∧ ¬ InRange (reg st'.data .rdi + BitVec.ofNat 64 poolCounter) 8 q :=
    fun st' h q hq ↦ by
      have hs := (hr.blOff (sumsBl c g) List.mem_cons_self q hq).1
      refine ⟨fun hc ↦ hs (.inr (.inl (.inr (.inr hc)))), fun hc ↦ ?_⟩
      rw [h.rdi] at hc
      exact hs (.inl (.inl ⟨h.T2, .inl (counter_pool hc)⟩))
  refine (disp_spec kitD2 kitI2 k c (n2 c) Sd Si Sw (Bf2 c g) (Val2 c g)
    (Pre2D (Sd + drainFrame) c (y2 c g tns st.data.dmem))
    (Pre2 Si c (y2 c g tns st.data.dmem)) hp he hSd hSi hSw hwake hvt c1018 (P1018 c) g st
    (fun _ ↦ False) lines (sumsBl c g :: blkF c g tns) σc st hpos
    (fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩) (drain_conv2 he hdr g tns st.data.dmem σc lines)
    (fun st' h ↦ ⟨pre2_at he hA hf hr hdj h.keep h.rsp hSd, hap st' h⟩)
    (tramp_conv2 he hin g tns st.data.dmem σc lines)
    (fun _ h ↦ pre2_at he hA hf hr hdj h.keep h.rsp hSi)
    (fun h0 ↦ absurd h0 (n2_pos he).ne') (head_of_c1018 he hA hr)).mono fun _ h ↦
      h.imp_right fun ⟨_, _, hd⟩ ↦ ⟨_, done_enter he hA hf ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ hw0 hd⟩

/-- **The segment `883 → 1153`**: from the `BitFold`s built (`c883`) to `IN_TASK` cleared after
the sums' dispatch (`c1153`), or a stop. -/
theorem seg_883 (hp : Placed WitnessProve.code k) (he : Entry c) (hH : Sums1153H c)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c883 (P883 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1153 (P1153 c) g' st') st := by
  obtain ⟨hmal, hset, hvt, St, Sw, hSt, hSw, hwake, hdr, htr⟩ := hH
  exact (to1018 hp he hmal hset hA).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h))
    fun ⟨_, h⟩ ↦ disp_1153 hp he hSt (by omega) hSw hwake (sumsDrainSpec hdr htr)
      (sumsInlineSpec htr) hvt h

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.disp_1153
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.seg_883

end ProverX64V3Clmul.KeccakGkr.Prove
