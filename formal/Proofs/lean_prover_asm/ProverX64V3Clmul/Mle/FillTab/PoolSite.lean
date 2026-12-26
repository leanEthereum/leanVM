module

public import ProverX64V3Clmul.Mle.FillTab.PoolLock
public import ProverX64V3Clmul.Pool.FillEq.Local
public import ProverAsm.Runtime.ThereOf

/-!
# `fill_eq_table`'s dispatch: what the pool's one contract asks of the site's memory (x86-64)

`AtDisp.callSince`: from the entry to the published job (`CallSince`). `AtDisp.jobOk`: the job's bytes are mapped, off the pool and
its threads, off the runtime and off `drain`'s stack, and a claim writes no byte that the pool's code reads (`JobOk`). Not here: the opening of the dispatch and the wait.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Mle.EqTabSer (eq_add_of_inRange)
open ProverX64V3Clmul.Pool.FillEq (FillR)

public section

/-! ## The way to the dispatch -/

section
variable [Kraken.Labels] {S : Nat} {σ : RtState} {X : Disp} {m0 : MachineData} {dz d : DataMem} {data : BitVec 64} {n : Nat}
  {lines : Nat → BitVec 64 × Nat}

/-- The publication leaves the workers' array alone. -/
theorem PubMem.arr (hM : PubMem S m0 X dz data n d) (hT : 2 ≤ X.T) {σc : RtState} (hpp : PoolPre X.p X.wp X.T X.it X.cell σc dz)
    (hst : ∀ q, scratch m0 S q → ¬ PoolMem X.p X.wp X.T dz q) {q : BitVec 64} (hq : InRange X.wp (workerBytes * X.T) q) :
    d.get? q = dz.get? q :=
  hM.agree q (fun he ↦ hpp.itApart ⟨hT, .inr (.inl (he ▸ hq))⟩) fun hb ↦ hb.elim
    (fun ⟨hsc, _⟩ ↦ hst q hsc ⟨hT, .inr (.inl hq)⟩) fun hpo ↦ by
      rcases hpo.2 with hin | ⟨j, hj, ho, hin⟩
      · exact not_inRange_of_apart hpp.workers (PoolAt.bytes hpp.pool).2 (PoolAt.array hpp.pool).2 hq hin
      · have := (hpp.parker j hj ho).2 (q - parkerOf dz X.wp j).toNat hin
        rw [addr_of_sub'] at this
        exact this.2 hq

end

section
variable [Host] {k i : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData} {σc : RtState}
  {linesc : Nat → BitVec 64 × Nat} {lo hi : BitVec 64} {R : Nat} {dz : DataMem} {st : MachineState}

/-- **From the entry to the published job**: the run gave the runtime nothing, and no worker's thread started. -/
theorem AtDisp.callSince (h : AtDisp i k rt S σ X lines r m0 σc linesc lo hi R dz st)
    (hpre : FillTabPre rt S Sc σ X lines r m0) (hT : 2 ≤ X.T) {data : BitVec 64} {n : Nat} {d : DataMem} (hM : PubMem S m0 X dz data n d) :
    CallSince X.T X.p X.wp [] σ lines m0.dmem σc linesc d := by
  have hmid := h.mid
  have hpp := hmid.disp.pool hT
  refine (hmid.since hT).trans (.write hM.kept (PoolAt.array hpp.pool).2 fun q hq ↦ ?_)
  rcases hq with hq | hq
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    rw [FillDbl.addr_ofNat_add]
    exact hM.pool _ (by unfold poolWorkers poolBytes; omega) (by unfold PubOff poolWorkers; omega)
  · exact hM.arr hT hpp (fun q hsc hm ↦ (hmid.stack hpre (Trace.scratchRet_of_scratch hsc)).2.2.1 (.inl (.inl ⟨hT, .inl hm⟩))) hq

/-! ## The job's bytes -/

omit [Host] in
/-- The job's bytes are data memory. -/
theorem _root_.ProverAsm.Runtime.FillInv.job_mapped [Kraken.Labels] {y : FillLayout} {d : DataMem} (h : FillInv y d) {q : BitVec 64}
    (hq : FillJ y q) : (d.get? q).isSome := by
  rcases hq with hq | (hq | hq) | ⟨w, hw, hq⟩ | hq
  · exact BarFix.mapped h.out_mapped hq
  · exact BarFix.mapped h.high_mapped hq
  · exact BarFix.mapped h.low_mapped hq
  · exact BarFix.mapped (h.words w hw).1 hq
  · exact BarFix.mapped h.const_word.1 hq

/-- **A byte of the job is none of the pool's at the entry.** -/
theorem AtDisp.job_free (h : AtDisp i k rt S σ X lines r m0 σc linesc lo hi R dz st)
    (hpre : FillTabPre rt S Sc σ X lines r m0) (hT : 2 ≤ X.T) {q : BitVec 64}
    (hq : FillJ (layout m0 lo hi R r) q) : ¬ PoolBytes σ X.T X.p X.wp X.cell X.tbs m0.dmem q := fun hb ↦ by
  have hsh : X.Shared lines m0.dmem q := Disp.shared_iff.mpr (.inl (poolBytes_fixed hpre.disp.thr hb))
  have hlen : (r.take 10).length = 10 := by simp; have := h.n16; omega
  have hdl : (r.drop 10).length = r.length - 10 := by simp
  have htab : ∀ {a : BitVec 64} {rr : List E}, Table σ m0 X σc linesc dz a rr → ¬ InRange a (24 * 2 ^ rr.length) q := fun ht hin ↦ by
    obtain ⟨x, hx, rfl⟩ := eq_add_of_inRange hin
    exact (ht.born x hx).elim (hpre.disp.own _ hsh).1 (KeccakGkr.not_isNone_of_isSome (hpre.disp.mapped _ hsh))
  rcases hq with hq | (hq | hq) | ⟨w, hw, hq⟩ | hq
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact (hpre.out.off hj).2.2 hsh
  · exact htab h.high (by rwa [hdl])
  · exact htab h.low (by rwa [hlen])
  · exact hpre.stack q (layout_word_byte hpre hw hq).2 hsh
  · exact (hpre.there hT).const_off hpre.disp hq hb

/-- **The job's bytes at the dispatch** (`JobOk`), with `md` the sequential view of the call of `drain`: for any slots of the site on
the call's stack above `drain`'s, those that it keeps for itself off the job's bytes (`hpv`). -/
theorem AtDisp.jobOk (h : AtDisp i k rt S σ X lines r m0 σc linesc lo hi R dz st)
    (hpre : FillTabPre rt S Sc σ X lines r m0) (hT : 2 ≤ X.T)
    (E : EntryOk rt S σ X.T X.p X.wp X.cell ⟨X.tbs, X.off, lines⟩ [] (addrOf vtLabel) m0)
    {md : MachineData} {Sd : Nat} (hSd : Sd + drainFrame + levelBytes ≤ S) (hrsp : rspOf md = fb m0)
    (hinv : FillInv (layout m0 lo hi R r) md.dmem) (L : CallSince X.T X.p X.wp [] σ lines m0.dmem σc linesc md.dmem)
    {slot priv : BitVec 64 → Prop} (A : SiteOn m0 md S Sd X.p slot priv)
    (hpv : ∀ q, priv q → ¬ FillJ (layout m0 lo hi R r) q) (stop : MachineState → Prop)
    (stk : Nat → BitVec 64) (mem : DataMem) :
    JobOk (dispOf rt Sd X.T X.tbs X.off (fillJob (layout m0 lo hi R r) (addrOf vtLabel)) X.cell σc linesc
      0 md slot priv stop stk mem) (FillJ (layout m0 lo hi R r))
      (fun _ ↦ FillR (layout m0 lo hi R r)) (fillW (layout m0 lo hi R r)) := by
  have hfree := fun {q} hq ↦ h.job_free hpre hT (q := q) hq
  have hoff := fun {q} (hq : FillJ _ q) ↦ h.offRt hpre (q := q) (.inl hq)
  refine ⟨fun q hq ↦ hinv.job_mapped hq, fun q hq ↦ ?_, fun _ q _ hq ↦ .inl (.inr hq), fun c q hc hq ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := free_byte (job := fillJob (layout m0 lo hi R r) (addrOf vtLabel)) (S' := Sd)
      (c0 := 0) (stk := stk) (mem := mem) (slot := slot) (stop := stop) hT E L A.rdi (hfree hq) (hoff hq).2.1 fun hp ↦ hpv q hp hq
    exact ⟨fun hs ↦ h.stack_not_J hpre hrsp hSd (Trace.scratchRet_of_scratch hs) hq, h2, h1, hoff hq⟩
  · have ho : (layout m0 lo hi R r).Out q := FInTasks.out hq
    have hJ : FillJ (layout m0 lo hi R r) q := .inl ho
    obtain ⟨hns, hst⟩ : ¬ X.Shared lines m0.dmem q ∧ ¬ scratchRet m0 S q := by
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange ho
      exact ⟨(hpre.out.off hj).2.2, (hpre.out.byte hpre hj).2⟩
    refine ⟨hJ, free_write (rt := rt) (S' := Sd) (σ := σc) (sc := ⟨X.tbs, X.off, lines⟩) (md := md)
      (job := fillJob (layout m0 lo hi R r) (addrOf vtLabel)) (lines := linesc) (c0 := 0) (stk := stk) (mem := mem)
      (slot := slot) (priv := priv) (stop := stop) (hfree hJ) (hoff hJ).2.1
      (fun hv ↦ hns (.inr (.inr (.inr (.inr (.inl hv)))))) (fun hr ↦ hst (hpre.fb_scratch ?_)) (fun hsl ↦ hst (A.slot q (.inl hsl)).1)
      fun hro ↦ hns (Disp.shared_of_ro hT hro)⟩
    rw [hrsp] at hr
    unfold InRange at hr ⊢
    omega

end

#guard_axioms ProverX64V3Clmul.Mle.FillTab.AtDisp.jobOk

end

end ProverX64V3Clmul.Mle.FillTab
