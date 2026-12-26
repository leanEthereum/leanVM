module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.EvalPar.EntJ
public import ProverX64V3Clmul.Mle.EvalPar.Inline
public import ProverX64V3Clmul.Mle.EvalPar.PoolLock
public import ProverX64V3Clmul.Pool.MleEvalPar.Local
public import ProverAsm.Runtime.BarFix

/-!
# `mle_eval_par`'s dispatch: what the pool's one contract asks of the site's memory (x86-64)

`MleEvalParPre.entryOk`: the pool's bytes at the function's entry (`EntryOk`); the function gives no block back that it did
not allocate itself. `AtGo.callSince`: from the entry to the published job (`CallSince`). `AtGo.jobOk`: the job's bytes are
mapped, off the pool and its threads, off the runtime and off `drain`'s stack, and a claim writes no byte that the pool's code
reads (`JobOk`). Not here: the opening of the dispatch and the wait.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp Area AreaRo)
open ProverX64V3Clmul.Mle.EqTabSer (eq_add_of_inRange)
open ProverX64V3Clmul.Pool.MleEvalPar (MleR MleJob mleV)

public section

/-! ## The entry -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {table : List K} {point : List E} {m : MachineData}

/-- **The pool's bytes at the entry**, from the precondition. -/
theorem _root_.ProverAsm.Contract.Commit.MleEvalPar.MleEvalParPre.entryOk
    (hpre : MleEvalParPre rt S σ T pool wp cell sc table point m) :
    EntryOk rt S σ T pool wp cell sc [] (addrOf mleEvalVtableLabel) m := by
  have hj := hpre.entJ
  have hp := hpre.parts
  obtain ⟨-, -, hrt, hpr, -, -, -, -, -, -, -, -, -, -, -, -, hsa, hsc, -⟩ := id hpre
  have hvT : (addrOf mleEvalVtableLabel, vtableCall + 8) ∈ tableRegions oodTables ++
      vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] :=
    List.mem_append_left _ (List.mem_append_right _ (by simp [vtableRegions, dispatchVtables, mleEvalVtables]))
  refine ⟨hrt, hpr, SharedApart.of_sub hsa (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ absurd h List.not_mem_nil, hsc,
    fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil, fun _ _ _ ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil, fun q hq ↦ ?_⟩
  obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hq
  obtain ⟨h1, h2, -⟩ := FillTab.AreaRo.off hj.vtA hj'
  refine ⟨h1, h2, hj.vtA.2.2.1 j hj', fun ⟨r, hr, hin⟩ ↦ ?_⟩
  rw [List.append_nil] at hr
  refine hp.sc_not_ts hr hvT hin ?_
  rw [FillDbl.addr_ofNat_add]
  exact FillTab.inRange_add_of_lt (by simp only; omega)

/-- The constant and the `tls_index` that the claims read are none of the pool's bytes. -/
theorem _root_.ProverAsm.Contract.Commit.MleEvalPar.MleEvalParPre.ro_free
    (hpre : MleEvalParPre rt S σ T pool wp cell sc table point m) {q : BitVec 64}
    (hq : InRange (addrOf mleConst) 16 q ∨ InRange (addrOf mleTlsIndex) 16 q) :
    ¬ PoolBytes σ T pool wp cell sc.tbs m.dmem q := fun hb ↦ by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsa, -⟩ := id hpre
  refine (hsa.2.2.2.1 q hb).2.2.2 ?_
  rcases hq with hq | hq
  · refine ⟨(addrOf mleConst, 16), List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨(".LCPI756_0", reduceShuffleBytes), by simp [oodTables], ?_⟩)))), hq⟩
    simp [mleConst, reduceShuffleBytes, addrOf]
  · exact ⟨(addrOf workerIdTlsIndexLabel, 16), List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (by simp [tlsIndexRegions]))), hq⟩

end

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
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {σc : RtState}
  {linesc : Nat → BitVec 64 × Nat} {pt : List E} {table : List K} {p hi sl : BitVec 64}
  {dz : DataMem} {st : MachineState}

/-- **From the entry to the published job**: the run gave the runtime nothing, and no worker's thread started. -/
theorem AtGo.callSince (h : AtGo i k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st)
    (hb0 : Base rt S Sc σ X lines m0) (hT : 2 ≤ X.T) {data : BitVec 64} {n : Nat} {d : DataMem} (hM : PubMem S m0 X dz data n d) :
    CallSince X.T X.p X.wp [] σ lines m0.dmem σc linesc d := by
  have hmid := h.mid
  have hpp := hmid.disp.pool hT
  refine (hmid.since hT).trans (.write hM.kept (PoolAt.array hpp.pool).2 fun q hq ↦ ?_)
  rcases hq with hq | hq
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    rw [FillDbl.addr_ofNat_add]
    exact hM.pool _ (by unfold poolWorkers poolBytes; omega) (by unfold PubOff poolWorkers; omega)
  · exact hM.arr hT hpp (fun q hsc hm ↦ (hmid.stack hb0 (FillTab.scratchRet_of_scratch hsc)).2.2.1
      (.inl (.inl ⟨hT, .inl hm⟩))) hq

/-! ## The job's bytes -/

omit [Host] in
/-- The job's bytes are data memory. -/
theorem _root_.ProverAsm.Runtime.MleInv.job_mapped [Kraken.Labels] {y : MleLayout} {d : DataMem} (h : MleInv y d) {q : BitVec 64}
    (hq : MleJob y q) : (d.get? q).isSome := by
  rcases hq with hq | (hq | hq | hq) | ⟨w, hw, hq⟩ | hq | hq | hq
  · exact BarFix.mapped h.slots_mapped hq
  · exact BarFix.mapped h.high_mapped hq
  · exact BarFix.mapped h.low_mapped hq
  · exact BarFix.mapped h.table_mapped hq
  · exact BarFix.mapped (h.words w hw).1 hq
  · exact BarFix.mapped h.lv_byte.1 hq
  · exact BarFix.mapped h.const_mapped hq
  · exact BarFix.mapped h.tls_mapped hq

omit [Host] in
/-- They are among the bytes that the trampoline's contract names. -/
theorem mleJob_sub [Kraken.Labels] {y : MleLayout} {cell q : BitVec 64} (hq : MleJob y q) : MleJ y cell q := by
  rcases hq with hq | hq | hq | hq | hq | hq
  · exact .inl hq
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr (.inl hq)))
  · exact .inr (.inr (.inr (.inr (.inl hq))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl hq)))))

/-- **A byte of the job is none of the pool's at the entry**; `hro` is `MleEvalParPre.ro_free`. -/
theorem AtGo.job_free (h : AtGo i k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st)
    (he : Ent rt S Sc σ X lines m0 table pt) (hb0 : Base rt S Sc σ X lines m0)
    (hro : ∀ q, InRange (addrOf mleConst) 16 q ∨ InRange (addrOf mleTlsIndex) 16 q →
      ¬ PoolBytes σ X.T X.p X.wp X.cell X.tbs m0.dmem q) {q : BitVec 64}
    (hq : MleJob (mleY m0 pt table.length p hi sl X.T) q) : ¬ PoolBytes σ X.T X.p X.wp X.cell X.tbs m0.dmem q := fun hb ↦ by
  have hf : X.Fixed m0.dmem q := FillTab.poolBytes_fixed hb0.disp.thr hb
  have hsh : X.Shared lines m0.dmem q := FillTab.Disp.shared_iff.mpr (.inl hf)
  have hblk : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → ¬ InRange a n q := fun hb' hin ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
    exact (hb'.gf j hj).elim (fun ⟨i, hi, hl⟩ ↦ hb0.disp.linesApart i hi _ hl hf) fun hb'' ↦ hb0.born_not_shared hb'' hsh
  have hstk : scratchRet m0 S q → False := fun hs ↦ hb0.stack q hs hsh
  have hFnw := hb0.fb_noWrap
  unfold NoWrap at hFnw
  rcases hq with hq | (hq | hq | hq) | ⟨w, hw, hq⟩ | hq | hq | hq
  · exact hblk h.slots hq
  · exact hblk h.high hq
  · exact hblk h.low hq
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact (Area.off he.tbA hj).2.2 hsh
  · obtain ⟨o, -, ho, e⟩ := mleY_word_frame hw
    rw [e] at hq
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    rw [FillDbl.addr_ofNat_add] at hstk
    exact hstk (hb0.fb_scratch (FillTab.inRange_add_of_lt (by omega)))
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    have e : (mleY m0 pt table.length p hi sl X.T).lvp = fb m0 + BitVec.ofNat 64 72 := rfl
    rw [e, FillDbl.addr_ofNat_add] at hstk
    exact hstk (hb0.fb_scratch (FillTab.inRange_add_of_lt (by omega)))
  · exact hro q (.inl hq) hb
  · exact hro q (.inr hq) hb

/-- **The job's bytes at the dispatch** (`JobOk`), with `md` the sequential view of the call of `drain`: for any slots of the site on
the call's stack above `drain`'s, those that it keeps for itself off the job's bytes (`hpv`). -/
theorem AtGo.jobOk (h : AtGo i k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st)
    (he : Ent rt S Sc σ X lines m0 table pt) (hj : EntJ S σ X lines m0) (hb0 : Base rt S Sc σ X lines m0) (hT : 2 ≤ X.T)
    (E : EntryOk rt S σ X.T X.p X.wp X.cell ⟨X.tbs, X.off, lines⟩ [] (addrOf mleEvalVtableLabel) m0)
    (hro : ∀ q, InRange (addrOf mleConst) 16 q ∨ InRange (addrOf mleTlsIndex) 16 q →
      ¬ PoolBytes σ X.T X.p X.wp X.cell X.tbs m0.dmem q)
    {md : MachineData} {Sd : Nat} (hSd : Sd + drainFrame + 304 ≤ S) (hrsp : rspOf md = fb m0)
    (hinv : MleInv (mleY m0 pt table.length p hi sl X.T) md.dmem) (L : CallSince X.T X.p X.wp [] σ lines m0.dmem σc linesc md.dmem)
    {slot priv : BitVec 64 → Prop} (A : SiteOn m0 md S Sd X.p slot priv)
    (hpv : ∀ q, priv q → ¬ MleJob (mleY m0 pt table.length p hi sl X.T) q) (stop : MachineState → Prop)
    (stk : Nat → BitVec 64) (mem : DataMem) :
    JobOk (dispOf rt Sd X.T X.tbs X.off (mleJob (mleY m0 pt table.length p hi sl X.T) (addrOf mleEvalVtableLabel)) X.cell σc linesc
      0 md slot priv stop stk mem) (MleJob (mleY m0 pt table.length p hi sl X.T))
      (fun _ ↦ MleR (mleY m0 pt table.length p hi sl X.T)) (slotW (mleV (mleY m0 pt table.length p hi sl X.T))) := by
  have hok := h.mleOk he
  have hfree := fun {q} hq ↦ h.job_free he hb0 hro (q := q) hq
  have hoff := fun {q} (hq : MleJob _ q) ↦ h.offRt he hj hb0 (q := q) (.inl (mleJob_sub hq))
  refine ⟨fun q hq ↦ hinv.job_mapped hq, fun q hq ↦ ?_, fun _ q _ hq ↦ .inl (.inr hq), fun c q hc hq ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := free_byte (job := mleJob (mleY m0 pt table.length p hi sl X.T) (addrOf mleEvalVtableLabel)) (S' := Sd)
      (c0 := 0) (stk := stk) (mem := mem) (slot := slot) (stop := stop) hT E L A.rdi (hfree hq) (hoff hq).2.1 fun hp ↦ hpv q hp hq
    exact ⟨fun hs ↦ h.stack_not_J he hj hb0 hrsp hSd (FillTab.scratchRet_of_scratch hs) (mleJob_sub hq), h2, h1, hoff hq⟩
  · have hs : InRange sl (128 * X.T) q := slot_in hok hq.1 hq.2
    have hJ : MleJob (mleY m0 pt table.length p hi sl X.T) q := .inl hs
    have hst := h.slots_not_stack hb0 hs
    refine ⟨hJ, free_write (rt := rt) (S' := Sd) (σ := σc) (sc := ⟨X.tbs, X.off, lines⟩) (md := md)
      (job := mleJob (mleY m0 pt table.length p hi sl X.T) (addrOf mleEvalVtableLabel)) (lines := linesc) (c0 := 0) (stk := stk) (mem := mem)
      (slot := slot) (priv := priv) (stop := stop) (hfree hJ) (hoff hJ).2.1
      (h.slots.not_areaRo hj.vtA hs) (fun hr ↦ hst (hb0.fb_scratch ?_)) (fun hsl ↦ hst (A.slot q (.inl hsl)).1) fun hr ↦ ?_⟩
    · rw [hrsp] at hr
      unfold InRange at hr ⊢
      omega
    · obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hs
      exact h.mid.gf_not_shared hb0 (h.slots.gf j hj') (fun ⟨i', hi', hl⟩ ↦ h.slots.offLines i' hi' j hj' hl) (FillTab.Disp.shared_of_ro hT hr)

end

#guard_axioms ProverX64V3Clmul.Mle.EvalPar.AtGo.jobOk

end

end ProverX64V3Clmul.Mle.EvalPar
