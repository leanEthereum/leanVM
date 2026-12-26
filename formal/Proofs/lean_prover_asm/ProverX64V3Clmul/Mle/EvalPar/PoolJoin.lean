module

public import ProverX64V3Clmul.Mle.EvalPar.PoolSite
public import ProverX64V3Clmul.Mle.EvalPar.Quiet
public import ProverX64V3Clmul.Mle.EvalPar.Open
public import ProverX64V3Clmul.Mle.EvalPar.Inline
public import ProverAsm.Runtime.ThereOf
public import ProverAsm.Runtime.PoolCarry
public meta import ProverX64V3Clmul.Mle.EvalPar.Exec

/-!
# `mle_eval_par`'s pool path: the dispatch and the locks' release (x86-64)

`pool_path`: from `POOL`'s test (directive 220, `AtGo`) with two rows and two threads, the lock and the job's words (`pool_lock`) to
the store that opens the dispatch (250); the dispatch from there to the end of the site's wait (280) under the pool's one contract
(`DrainSpecMachine`, `mle_dispatch`), the window up to `drain`'s call by its check (`open_check`), the wait by `mle_quiet`; then
both locks released without a wake and no payload, to the dispatch's end (340), and the combine and the tail (`claims_done`,
`tail_spec`). A worker may start late: the workers' array at the end is as `Woken` says.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt PoolOwn region_byte wordAt_of_bytesAt_n
  unlockBad gpcU ppU plU l2U npU retOk_of_isAt)
open ProverX64V3Clmul.Mle.EqTabSer (eq_add_of_inRange)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Pool.MleEvalPar (MleR MleJob mleV mle_dispatch)
open ProverX64V3Clmul.Trace (eval_load wordAt_of_bytesAt apart_of_not_inRange apart_symm get?_of_unwritten)
open ProverX64V3Clmul.Field.MultilinearMleEvalPar (code)

@[expose] public section

/-- `mle_eval_par` at the opening `o`, for the check of the window (`Open.lean`). -/
def openCtx [Kraken.Labels] (X : Disp) (m0 : MachineData) (Sd : Nat) (thr : Nat → BitVec 64) (o : MachineData) : Open.Ctx where
  p := X.p
  wp := X.wp
  F := fb m0 + 8#64
  T := X.T
  N := Sd + drainFrame
  ini := fun r ↦ o.regs.get64 r
  sl := fun _ ↦ 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem X.p 8)
  thr := thr
  C := openCert
  m := o

end

/-! ## The `Pool`'s bytes -/

section

/-- A word of the `Pool` lies in it. -/
theorem word_pool {p q : BitVec 64} {o : Nat} (ho : o + 8 ≤ poolBytes) (hq : InRange (p + BitVec.ofNat 64 o) 8 q) :
    InRange p poolBytes q := BarFix.sub hq ho (by decide)

theorem counts_pool {p q : BitVec 64} (hq : Counts p q) : InRange p poolBytes q :=
  hq.elim (word_pool (by decide)) (word_pool (by decide))

/-- A byte of the `Pool` outside one of its words. -/
theorem not_word {p : BitVec 64} (hnw : NoWrap p poolBytes) {i o : Nat} (hi : i < poolBytes) (ho : o + 8 ≤ poolBytes)
    (h : i < o ∨ o + 8 ≤ i) : ¬ InRange (p + BitVec.ofNat 64 o) 8 (p + BitVec.ofNat 64 i) := fun hin ↦ by
  unfold NoWrap poolBytes at hnw
  unfold poolBytes at hi ho
  unfold InRange at hin
  bv_omega

theorem not_counts {p : BitVec 64} (hnw : NoWrap p poolBytes) {i : Nat} (hi : i < poolBytes) (h1 : i < 256 ∨ 264 ≤ i)
    (h2 : i < 384 ∨ 392 ≤ i) : ¬ Counts p (p + BitVec.ofNat 64 i) := fun h ↦
  h.elim (not_word hnw hi (by decide) h1) (not_word hnw hi (by decide) h2)

end

/-! ## The way through the window -/

section
variable [Kraken.Labels] {S : Nat} {X : Disp} {m0 : MachineData} {dz d d' : DataMem} {data : BitVec 64} {n : Nat}

/-- **`PubMem` at the sequential view of `drain`'s call**: the window writes the generation and `Pool::entry`, the view the call's
return slot. -/
theorem PubMem.view (h : PubMem S m0 X dz data n d) (hT : 2 ≤ X.T) (hFnw : (fb m0).toNat + 312 ≤ 2 ^ 64) (hnw : NoWrap X.p poolBytes)
    (hfs : ∀ q, InRange (fb m0) 312 q → scratchRet m0 S q ∧ ¬ InRange X.p poolBytes q ∧ q ≠ X.it)
    (hsc : ∀ q, InRange (fb m0) 8 q → scratch m0 S q) (hit : ¬ InRange X.p poolBytes X.it) (hk : Kept d d')
    (hs : SameOutside d d' (fun q ↦ InRange (fb m0) 8 q ∨ InRange X.p 8 q ∨ InRange (X.p + BitVec.ofNat 64 256) 8 q)) :
    PubMem S m0 X dz data n d' := by
  have h0 : ∀ q, InRange X.p 8 q → InRange X.p poolBytes q := fun q hq ↦ word_pool (o := 0) (by decide) (by simpa using hq)
  have hG : ∀ q, InRange X.p 8 q ∨ InRange (X.p + BitVec.ofNat 64 256) 8 q → InRange X.p poolBytes q := fun q hq ↦
    hq.elim (h0 q) (word_pool (by decide))
  have hr : ∀ q, InRange (fb m0) 8 q → InRange (fb m0) 312 q := fun q hq ↦ by unfold InRange at hq ⊢; omega
  have hpb : ∀ i < poolBytes, 8 ≤ i → (i < 256 ∨ 264 ≤ i) →
      d'.get? (X.p + BitVec.ofNat 64 i) = d.get? (X.p + BitVec.ofNat 64 i) := fun i hi h8 he ↦ hs _ fun hq ↦ by
    rcases hq with hq | hq | hq
    · exact (hfs _ (hr _ hq)).2.1 (FillTab.inRange_add_of_lt hi)
    · exact not_word (o := 0) hnw hi (by decide) (.inr h8) (by simpa using hq)
    · exact not_word hnw hi (by decide) he hq
  have hP : ∀ {o m v : Nat}, 8 ≤ o ∧ o + m ≤ poolBytes ∧ (o + m ≤ 256 ∨ 264 ≤ o) → WordAt d (X.p + BitVec.ofNat 64 o) m v →
      WordAt d' (X.p + BitVec.ofNat 64 o) m v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add]
    exact hpb _ (by omega) (by omega) (by omega)
  have hF : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 312 → WordAt d (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt d' (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add]
    have hin : InRange (fb m0) 312 (fb m0 + BitVec.ofNat 64 (o + i)) := FillTab.inRange_add_of_lt (by omega)
    refine hs _ fun hq ↦ hq.elim (fun hq ↦ ?_) fun hq ↦ (hfs _ hin).2.1 (hG _ hq)
    rw [Runtime.inRange_iff (by omega), EqTabSer.toNat_add (by omega)] at hq
    omega
  refine ⟨fun q hq ↦ hk q (h.kept q hq), fun q hqi hq ↦ (hs q fun hw ↦ hq ?_).trans (h.agree q hqi hq), fun j hj hn ↦ ?_,
    (hs _ fun hw ↦ hw.elim (fun hw ↦ (hfs _ (hr _ hw)).2.2 rfl) fun hw ↦ hit (hG _ hw)).trans h.it, hP (by decide) h.data,
    hP (by decide) h.vt, hP (by decide) h.tasks, hP (by decide) h.counter, hP (by decide) h.exited, hP (by decide) h.lock,
    hF (by decide) h.itW, hF (by decide) h.lockW⟩
  · refine hw.elim (fun hw ↦ .inl ⟨hsc q hw, .inl ?_⟩) fun hw ↦ .inr ⟨hT, .inl (hG q hw)⟩
    rw [Runtime.inRange_iff (by omega)] at hw
    omega
  · unfold PubOff at hn
    exact (hpb j hj (by omega) (by omega)).trans (h.pool j hj hn)

end

section
variable [Host] {S Sc : Nat} {rt : Runtime} {σ σc : RtState} {X : Disp} {m0 : MachineData} {dz d : DataMem} {data : BitVec 64} {n : Nat}
  {lines linesc : Nat → BitVec 64 × Nat}

/-- The runtime's state along the pool's path. -/
theorem PubMem.rtAt {tl i k : Nat} {pt : List E} {p hi sl : BitVec 64} {st : MachineState} (hM : PubMem S m0 X dz data n d)
    (h : AtGo i k rt S σ X lines m0 σc linesc pt tl p hi sl dz st) (hb0 : Base rt S Sc σ X lines m0) : RtAt rt σc d := by
  have hmid := h.mid
  have hdisp := hmid.disp
  have hitS : X.Shared linesc dz X.it := .inr (.inl (.inr (.inl (FillTab.inRange_self _))))
  have hPB : ∀ q, PB S m0 X dz q → ¬ σc.own q ∧ GotApart q 1 := fun q hq ↦ hq.elim
    (fun ⟨hsc, _⟩ ↦ have hs := hmid.stack hb0 (FillTab.scratchRet_of_scratch hsc); ⟨hs.2.1, hs.2.2.2⟩)
    fun hpo ↦ hdisp.own_W (.inl hpo.poolW)
  exact RtAt.of_same (d := dz) hmid.frame.rtAt hM.kept (W := fun q ↦ PB S m0 X dz q ∨ q = X.it)
    (fun q hq ↦ hM.agree q (fun he ↦ hq (.inr he)) fun hb ↦ hq (.inl hb))
    (fun q hq ↦ hq.elim (fun hb ↦ (hPB q hb).1) fun he ↦ he ▸ (hdisp.own _ hitS).1)
    fun l hl i hi hq ↦ hq.elim (fun hb ↦ (hPB _ hb).2 l hl i hi (FillTab.inRange_self _))
      fun he ↦ hdisp.pub.itGot l hl i hi (by rw [← he]; exact FillTab.inRange_self _)

end

/-! ## The dispatch -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {table : List K} {pt : List E}

/-- **`drain`'s precondition**, at its call from the frame's base with RDI the `Pool`: the job
published (`PubMem`), its invariant, the runtime's state and the workers' scratches, the job's bytes
off the runtime's state and its stack. -/
theorem drain_pre (hb0 : Base rt S Sc σ X lines m0) (he : Ent rt S Sc σ X lines m0 table pt)
    (hj : EntJ S σ X lines m0) {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {p hi sl : BitVec 64}
    {dz : DataMem} {st : MachineState} (hT : 2 ≤ X.T)
    (h : AtGo 220 k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st) {Sd : Nat}
    (hSd : Sd + drainFrame ≤ Sc) {m : MachineData} (hrspm : rspOf m = fb m0) (hrdi : reg m .rdi = X.p)
    (hdf : m.df = false)
    (hM1 : PubMem S m0 X dz (mleY m0 pt table.length p hi sl X.T).data (mleY m0 pt table.length p hi sl X.T).rows
      m.dmem) :
    DrainPre Sd X.T (mleJob (mleY m0 pt table.length p hi sl X.T) (addrOf vtLabel)) X.cell 0 X.w0 m ∧
      MleInv (mleY m0 pt table.length p hi sl X.T) m.dmem ∧
      AllReady X.T (mleJob (mleY m0 pt table.length p hi sl X.T) (addrOf vtLabel)) 0 (fun _ _ ↦ True) m.dmem ∧
      HeapPre (Sd + drainFrame) σc X.T X.tbs X.off linesc (fun _ ↦ []) m ∧
      RtAt rt σc m.dmem ∧ TlsScratch σc X.T X.tbs X.off linesc m.dmem ∧
      (∀ q, MleJ (mleY m0 pt table.length p hi sl X.T) X.cell q ∨ scratchRet m (Sd + drainFrame) q →
        OffRt σc X.T X.tbs X.off linesc q) ∧
      ∀ q, scratchRet m (Sd + drainFrame) q → ¬ MleJ (mleY m0 pt table.length p hi sl X.T) X.cell q := by
  set y := mleY m0 pt table.length p hi sl X.T with hy
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hFnw := hb0.fb_noWrap
  have hfbW : (fb m0).toNat + 312 ≤ 2 ^ 64 := hFnw
  have hTd : Sd + drainFrame + 304 ≤ S := by omega
  have hmid := h.mid
  have hdisp := hmid.disp
  have hpp := hdisp.pool hT
  have hpz := hpp.pool
  have hok : MleOk y := h.mleOk he
  have hsr : ∀ {q : BitVec 64}, scratch m0 S q → scratchRet m0 S q := fun hq ↦
    FillTab.scratchRet_of_scratch hq
  have hitS : ∀ {ls : Nat → BitVec 64 × Nat} {d : DataMem}, X.Shared ls d X.it :=
    .inr (.inl (.inr (.inl (FillTab.inRange_self _))))
  have hPMs : ∀ {q : BitVec 64}, PoolMem X.p X.wp X.T dz q → X.Shared linesc dz q := fun hq ↦
    .inl (.inl ⟨hT, .inl hq⟩)
  -- A shared byte off the pool's memory is none of `PB`.
  have hnPB : ∀ q, X.Shared linesc dz q → ¬ PoolMem X.p X.wp X.T dz q → ¬ PB S m0 X dz q :=
    fun q hs hnp hb ↦ hb.elim (fun ⟨hsc, _⟩ ↦ (hmid.stack hb0 (hsr hsc)).2.2.1 hs) fun hpo ↦
      hnp hpo.poolMem.2
  have hitA := hdisp.apart _ (.inr (.inl (FillTab.inRange_self _)))
  have hStat : ∀ {q : BitVec 64}, Statics q → X.Shared linesc dz q ∧ ¬ PoolMem X.p X.wp X.T dz q ∧
      q ≠ X.it := fun {q} hq ↦
    ⟨.inr (.inl (.inl hq)), fun hm ↦ hpp.not_statics hm hq, fun he ↦ hdisp.pub.itStatics (he ▸ hq)⟩
  set M1 := m.dmem with hM1d
  have hblkNS : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → ∀ {q}, InRange a n q →
      ¬ X.Shared linesc dz q ∧ ¬ scratchRet m0 S q := fun hb q hq ↦ by
    obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hq
    exact ⟨hmid.gf_not_shared hb0 (hb.gf j hj') fun ⟨i', hi', hl⟩ ↦ hb.offLines i' hi' j hj' hl,
      hb0.gf_not_stack (hb.gf j hj')⟩
  -- A read-only area's byte is `dz`'s at `M1`: the dispatch does not write it.
  have hareaAg : ∀ {a : BitVec 64} {n : Nat}, FillTab.AreaRo S σ X lines m0 a n → ∀ {q}, InRange a n q →
      M1.get? q = dz.get? q := fun ha q hq ↦ by
    obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hq
    obtain ⟨o1, o2, o3⟩ := FillTab.AreaRo.off ha hj'
    have hnw := hmid.not_W o1 o2 o3
    exact hM1.agree _ (fun he ↦ hnw (he ▸ .inr (.inl (FillTab.inRange_self _)))) fun hb ↦ hb.elim
      (fun ⟨hsc, _⟩ ↦ ha.2.2.1 j hj' (hsr hsc)) fun hpo ↦ hnw (.inl hpo.poolW)
  have hag1 : ∀ q, X.Shared linesc dz q → ¬ PoolMem X.p X.wp X.T dz q → q ≠ X.it →
      M1.get? q = dz.get? q := fun q hs hnp hqi ↦ hM1.agree q hqi (hnPB q hs hnp)
  have hkd1 : Kept dz M1 := hM1.kept
  have hscD : ∀ {q : BitVec 64}, scratchRet m (Sd + drainFrame) q → scratchRet m0 S q := fun hq ↦
    (hb0.callee_scratchRet hrspm hTd hq).1
  have hvt0 : WordAt M1 (addrOf mleEvalVtableLabel + BitVec.ofNat 64 vtableCall) 8
      (Kraken.label! mleTrampoline).toBitVec.toNat := hj.vt.1.of_agree fun i hi' ↦ by
    rw [hareaAg hj.vtA (FillTab.inRange_add_of_lt hi')]
    exact hmid.areaRo_keep hj.vtA hj.outVt i hi'
  have hDP : DrainPre Sd X.T (mleJob y (addrOf vtLabel)) X.cell 0 X.w0 m := by
    refine ⟨⟨by rw [hrspm, h5]; omega, by rw [hrspm, h5]; omega, fun i hi' ↦ ?_⟩, by
      rw [hrspm, h5]; have := he.rsp16; omega, ?_, by rw [hrdi]; exact (PoolAt.bytes hpz).2,
      by rw [hrdi]; exact hM1.counter, ?_, ?_, hdisp.pub.w0, hdf⟩
    · exact hkd1 _ (hmid.stack hb0 (hscD (ProverX64V3Clmul.Runtime.inRange_add (by omega) hi'))).1
    · exact TopologyAt.of_agree hdisp.pub.topo fun i hi' ↦ by
        obtain ⟨h1'', h2'', h3''⟩ := hStat (.inl (FillTab.inRange_add_of_lt hi'))
        exact hag1 _ h1'' h2'' h3''
    · rw [hrdi]
      refine ⟨fun h0' ↦ ?_, hM1.data, hM1.vt, hM1.tasks, ⟨hvt0, hj.vt.2⟩⟩
      have := congrArg BitVec.toNat (show y.data = 0 from h0')
      rw [show y.data = fb m0 + BitVec.ofNat 64 184 from rfl, fb_off hb0 (by decide)] at this
      simp at this
    · refine hdisp.pub.cellW.of_agree fun i hi' ↦ ?_
      have hin : InRange X.cell 8 (X.cell + BitVec.ofNat 64 i) := FillTab.inRange_add_of_lt hi'
      exact hag1 _ (.inr (.inl (.inr (.inr hin)))) (fun hm ↦ hpp.cellApart i hi' hm)
        fun he ↦ hdisp.pub.itCell (he ▸ hin)
  have hsoz : SameOutside dz M1 (fun q ↦ PB S m0 X dz q ∨ q = X.it) := fun q hq ↦
    hM1.agree q (fun he ↦ hq (.inr he)) fun hb ↦ hq (.inl hb)
  have hPBown : ∀ q, PB S m0 X dz q → ¬ σc.own q ∧ GotApart q 1 := fun q hq ↦ hq.elim
    (fun ⟨hsc, _⟩ ↦ ⟨(hmid.stack hb0 (hsr hsc)).2.1, (hmid.stack hb0 (hsr hsc)).2.2.2⟩)
    fun hpo ↦ hdisp.own_W (.inl hpo.poolW)
  have hrt1 : RtAt rt σc M1 :=
    RtAt.of_same (d := dz) hmid.frame.rtAt hkd1 hsoz
      (fun q hq ↦ hq.elim (fun hb ↦ (hPBown q hb).1) fun he ↦ he ▸ (hdisp.own _ hitS).1)
      fun l hl i hi hq ↦ hq.elim (fun hb ↦ (hPBown _ hb).2 l hl i hi (FillTab.inRange_self _))
        fun he ↦ hdisp.pub.itGot l hl i hi (by rw [← he]; exact FillTab.inRange_self _)
  have hcells : ∀ i < X.T, ∀ q, InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q →
      ¬ (PB S m0 X dz q ∨ q = X.it) := fun i hi q hq h' ↦ by
    have hs : X.Shared linesc dz q := .inr (.inr (.inr (.inl ⟨i, hi, hq⟩)))
    rcases h' with hb | he
    · exact hnPB q hs (fun hm ↦ (hdisp.apart q (.inl ⟨hT, .inl hm⟩)).2.2.2.1 i hi hq) hb
    · exact hitA.2.2.2.1 i hi (he ▸ hq)
  have htls1 : TlsScratch σc X.T X.tbs X.off linesc M1 :=
    FillTab.TlsScratch.of_sameOutside hdisp.tls hkd1 hsoz hcells
  -- The frame from `F + 24` to `F + 48` and from `F + 56`: `dz`'s at `M1`.
  have hfrA : ∀ q, InRange (fb m0) 312 q → ((fb m0).toNat + 32 ≤ q.toNat ∧ q.toNat < (fb m0).toNat + 56 ∨
      (fb m0).toNat + 64 ≤ q.toNat) → M1.get? q = dz.get? q := fun q hq hr ↦ by
    have hq0 := hb0.fb_scratch hq
    have hns := (hmid.stack hb0 hq0).2.2.1
    refine hM1.agree q (fun he ↦ hns (he ▸ hitS)) fun hb ↦ hb.elim (fun ⟨_, hlt⟩ ↦ by omega)
      fun hpo ↦ hns (hPMs hpo.poolMem.2)
  have hfrW : ∀ {o v : Nat}, (32 ≤ o ∧ o + 8 ≤ 56 ∨ 64 ≤ o ∧ o + 8 ≤ 312) →
      WordAt dz (fb m0 + BitVec.ofNat 64 o) 8 v → WordAt M1 (fb m0 + BitVec.ofNat 64 o) 8 v :=
    fun {o v} ho hw ↦ hw.of_agree fun i hi ↦ by
      rw [FillDbl.addr_ofNat_add]
      have he' := fb_off hb0 (o := o + i) (by omega)
      exact hfrA _ (FillTab.inRange_add_of_lt (by omega)) (by rw [he']; omega)
  have hinv1 : MleInv y M1 := (h.mleInv he hj hb0).of_agree hkd1 fun q hq ↦ by
    rcases hq with ⟨w, hw, hq⟩ | hq | hq | hq
    · obtain ⟨o, ho1, ho2, he'⟩ := mleY_word_frame hw
      rw [he'] at hq
      obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hq
      rw [FillDbl.addr_ofNat_add]
      have he'' := fb_off hb0 (o := o + j) (by omega)
      exact hfrA _ (FillTab.inRange_add_of_lt (by omega)) (by rw [he'']; omega)
    · have hq72 : InRange (fb m0 + BitVec.ofNat 64 72) 8 q := by
        unfold InRange at hq ⊢; simp only [mleY] at hq; omega
      obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hq72
      rw [FillDbl.addr_ofNat_add]
      have he'' := fb_off hb0 (o := 72 + j) (by omega)
      exact hfrA _ (FillTab.inRange_add_of_lt (by omega)) (by rw [he'']; omega)
    · exact hareaAg hj.cA hq
    · exact hareaAg hj.wtA hq
  exact ⟨hDP, hinv1, allReady_true _ _ _ _, heapPre_nil, hrt1, htls1,
    fun q hq ↦ h.offRt he hj hb0 (hq.imp_right hscD), fun q hq ↦ h.stack_not_J he hj hb0 hrspm hTd hq⟩

/-- **The pool's path**: from `POOL`'s test with two rows and two threads, to the tail's end. `E` and `hro` are facts of the entry
(`MleEvalParPre.entryOk`, `.ro_free`). -/
theorem pool_path (hp : Placed code k) {kt kE St : Nat}
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpE : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kE) (hbud : rt.budget ≤ St) (h24 : 24 ≤ St)
    (hfree : FreeSpec rt Sc) {Sd : Nat} (hd : DrainSpecMachine rt Sd X.cell X.off)
    (hSd : Sd + drainFrame ≤ Sc) (hSt : St + 152 ≤ Sd)
    (hb0 : Base rt S Sc σ X lines m0) (he : Ent rt S Sc σ X lines m0 table pt) (hj : EntJ S σ X lines m0)
    (E : EntryOk rt S σ X.T X.p X.wp X.cell ⟨X.tbs, X.off, lines⟩ [] (addrOf mleEvalVtableLabel) m0)
    (hro : ∀ q, InRange (addrOf mleConst) 16 q ∨ InRange (addrOf mleTlsIndex) 16 q →
      ¬ PoolBytes σ X.T X.p X.wp X.cell X.tbs m0.dmem q)
    {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {p hi sl : BitVec 64} {dz : DataMem} {st : MachineState}
    (hT : 2 ≤ X.T) (h : AtGo 220 k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st) :
    Eventually (step1 Host.exe) (TailGoal rt S σ X lines table pt m0) st := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hFnw := hb0.fb_noWrap
  have hfbW : (fb m0).toNat + 312 ≤ 2 ^ 64 := hFnw
  have hTd : Sd + drainFrame + 304 ≤ S := by omega
  have hmid := h.mid
  have hdisp := hmid.disp
  have hpp := hdisp.pool hT
  have hpz := hpp.pool
  have hpnw := (PoolAt.bytes hpz).2
  have hanw := (PoolAt.array hpz).2
  have hthr0 : σ.thr = X.thr := hb0.disp.thr
  set y := mleY m0 pt table.length p hi sl X.T with hy
  have hok : MleOk y := h.mleOk he
  have hsr : ∀ {q : BitVec 64}, scratch m0 S q → scratchRet m0 S q := fun hq ↦
    FillTab.scratchRet_of_scratch hq
  have hitS : ∀ {ls : Nat → BitVec 64 × Nat} {d : DataMem}, X.Shared ls d X.it :=
    .inr (.inl (.inr (.inl (FillTab.inRange_self _))))
  have hPMs : ∀ {q : BitVec 64}, PoolMem X.p X.wp X.T dz q → X.Shared linesc dz q := fun hq ↦
    .inl (.inl ⟨hT, .inl hq⟩)
  have hPp : ∀ {q : BitVec 64}, InRange X.p poolBytes q → PoolMem X.p X.wp X.T dz q := fun hq ↦ ⟨hT, .inl hq⟩
  have hAp : ∀ {q : BitVec 64}, InRange X.wp (workerBytes * X.T) q → PoolMem X.p X.wp X.T dz q := fun hq ↦ ⟨hT, .inr (.inl hq)⟩
  have hanp : ∀ {q : BitVec 64}, InRange X.wp (workerBytes * X.T) q → ¬ InRange X.p poolBytes q := fun hq ↦
    not_inRange_of_apart hpp.workers hpnw hanw hq
  have hnscD : ∀ q, scratchRet m0 S q → ¬ X.Shared linesc dz q := fun q hq ↦ (hmid.stack hb0 hq).2.2.1
  have hStat : ∀ {q : BitVec 64}, Statics q → X.Shared linesc dz q ∧ ¬ PoolMem X.p X.wp X.T dz q ∧
      q ≠ X.it := fun {q} hq ↦
    ⟨.inr (.inl (.inl hq)), fun hm ↦ hpp.not_statics hm hq, fun he ↦ hdisp.pub.itStatics (he ▸ hq)⟩
  have hgpcS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (FillTab.inRange_add_of_lt hi))
  -- To the opening.
  refine Eventually.bind (pool_lock hp hb0 he hT h) fun st0 h0 ↦ ?_
  have hM0 := h0.mem
  set d := st0.data.dmem with hd0
  -- The sequential view of `drain`'s call.
  let KO := openCtx X m0 Sd σc.thr st0.data
  set m := KO.view openFin (Host.addrOf (k + 262)) st0.data with hm
  set M1 := m.dmem with hM1d
  have hvr := Open.viewRegs_get (K := KO) (fin := openFin) st0.data.regs
  have hF8 : fb m0 + 8#64 - 8#64 = fb m0 := BitVec.add_sub_cancel _ _
  have hrspm : rspOf m = fb m0 := hvr.2.1.trans hF8
  have hrdi : reg m .rdi = X.p := hvr.1
  have hret1 : retOf m = Host.addrOf (k + 262) := Open.view_ret
  have hmr : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → openFin.regs.lookup r = some v → reg m r = v.eval (KO.E 0 1#64) := fun r v hr hv ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hv]
    rfl
  have hr13m : reg m .r13 = X.p := hmr .r13 (.var 1) (by simp [Open.callee]) open_pool
  have hrbpm : reg m .rbp = BitVec.ofNat 64 (2 ^ 63) :=
    (hmr .rbp (.var 27) (by simp [Open.callee]) open_bit).trans h0.rbp
  have hk1 : Kept d M1 := fun q hq ↦ Open.view_kept hq
  have hs01 : SameOutside d M1 (fun q ↦ InRange (fb m0) 8 q ∨ InRange X.p 8 q ∨ InRange (X.p + BitVec.ofNat 64 256) 8 q) :=
    fun q hq ↦ Open.viewMem_off fun hs ↦ by
      rcases hs with ⟨o, ho, -⟩ | hs | hs | hs
      · exact absurd ho List.not_mem_nil
      · exact hq (.inr (.inr hs))
      · exact hq (.inr (.inl hs))
      · have hs : InRange (fb m0 + 8#64 - 8#64) 8 q := hs
        rw [hF8] at hs
        exact hq (.inl hs)
  have hdfm : m.df = false := by
    rw [hm, Open.view_df]
    exact h0.df
  clear_value m
  have hfs : ∀ q, InRange (fb m0) 312 q → scratchRet m0 S q ∧ ¬ InRange X.p poolBytes q ∧ q ≠ X.it := fun q hq ↦
    have hs := hb0.fb_scratch hq
    ⟨hs, fun hin ↦ hnscD q hs (hPMs (hPp hin)), fun e ↦ hnscD q hs (e ▸ hitS)⟩
  have hM1 : PubMem S m0 X dz y.data y.rows M1 := hM0.view hT hfbW hpnw hfs
    (fun q hq ↦ hb0.fb_scratch' (by unfold InRange at hq ⊢; omega)) (fun hin ↦ hpp.itApart (hPp hin)) hk1 hs01
  have hkd1 : Kept dz M1 := hM1.kept
  have hL0 : CallSince X.T X.p X.wp [] σ lines m0.dmem σc linesc d := h.callSince hb0 hT hM0
  have hL : CallSince X.T X.p X.wp [] σ lines m0.dmem σc linesc M1 := h.callSince hb0 hT hM1
  -- A shared byte off the pool's memory and `IN_TASK` is `dz`'s at `M1`.
  have hnPB : ∀ q, X.Shared linesc dz q → ¬ PoolMem X.p X.wp X.T dz q → ¬ PB S m0 X dz q :=
    fun q hs hnp hb ↦ hb.elim (fun ⟨hsc, _⟩ ↦ (hmid.stack hb0 (hsr hsc)).2.2.1 hs) fun hpo ↦
      hnp hpo.poolMem.2
  have hag1 : ∀ q, X.Shared linesc dz q → ¬ PoolMem X.p X.wp X.T dz q → q ≠ X.it →
      M1.get? q = dz.get? q := fun q hs hnp hqi ↦ hM1.agree q hqi (hnPB q hs hnp)
  have hscD : ∀ {q : BitVec 64}, scratchRet m (Sd + drainFrame) q → scratchRet m0 S q := fun hq ↦
    (hb0.callee_scratchRet hrspm hTd hq).1
  -- `drain`'s precondition.
  obtain ⟨hDP, hinv1, -, -, hrt1, htls1, hoff1, -⟩ := drain_pre hb0 he hj hT h hSd hrspm hrdi hdfm hM1
  rw [hdisp.w0E] at hDP
  have hlive : ∀ b ∈ σ.live, (∀ i < X.T, b ≠ lineBlock (lines i)) → b ∉ ([] : List (BitVec 64 × Nat)) → b ∈ σc.live :=
    fun b hb hne _ ↦ hmid.live b hb (hb0.rt.2.2.1.2.2 b hb).2.2.2.2.1 hne
  have hwo : ∀ {o v : Nat}, 560 ≤ o ∧ o + 8 ≤ poolBytes → WordAt dz (X.p + BitVec.ofNat 64 o) 8 v →
      ∀ {d'' : DataMem}, PubMem S m0 X dz y.data y.rows d'' → WordAt d'' (X.p + BitVec.ofNat 64 o) 8 v :=
    fun {o v} ho hw d'' hM ↦ hw.of_agree fun i hi ↦ by
      rw [FillDbl.addr_ofNat_add]
      exact hM.pool _ (by omega) (by unfold PubOff; omega)
  have hwp := (PoolAt.workers hpz).1
  have hwl := (PoolAt.workers hpz).2
  -- The words that a worker's start only reads are the entry's.
  have hro1 : ∀ q, ThreadRo q → M1.get? q = m0.dmem.get? q := fun q hq ↦ by
    have hs : X.Shared linesc dz q := FillTab.Disp.shared_of_ro hT hq
    have h1 := hmid.there hb0 hT
    refine (hag1 q hs (fun hm ↦ h1.ro_not_W hdisp hT hq (.inl ⟨hT, .inl hm⟩)) fun he ↦ h1.itRo (he ▸ hq)).trans (hmid.keep_ro hb0 hT hq)
  -- The pool at the dispatch.
  let K := waitCtx X.p m
  have hKS : ∀ q, ¬ K.Slot q := fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hSO : SiteOn m0 m S Sd X.p K.Slot (fun _ ↦ False) :=
    ⟨hrdi, hDP.1, fun q hq ↦ hscD hq, fun q hq ↦ hq.elim (fun hq ↦ absurd hq (hKS q)) False.elim⟩
  have hthere : PoolThere Sd X.T X.tbs X.off X.cell σc linesc (mleJob y (addrOf vtLabel)) X.wp m :=
    poolThere_of_since (sc := ⟨X.tbs, X.off, lines⟩) hT E hL hSO (fun q hq ↦ by
        obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hq
        have hn := (FillTab.AreaRo.off hj.vtA hj').2.2
        exact ⟨fun hm ↦ hn (.inl ⟨hT, .inl hm⟩), fun hl ↦ hn (.inl ⟨hT, .inr ((FillTab.Disp.late_iff hthr0).mpr hl)⟩)⟩)
      hlive (hwo (by decide) hwp hM1) (hwo (by decide) hwl hM1) hro1
  -- The site at the opening.
  have hgs : ∀ q, scratchRet m (Sd + drainFrame) q → GotApart q 1 := fun q hq ↦ (hmid.stack hb0 (hscD hq)).2.2.2
  have hF9 : (fb m0 + 8#64).toNat = (fb m0).toNat + 8 := EqTabSer.toNat_add (i := 8) (by omega)
  have hrt0 := hM0.rtAt h hb0
  have hKOk : KO.Ok := Open.ctx_ok_of (K := KO) hrt0 hthere hrdi (hrspm.trans hF8.symm) rfl rfl hpp.workers hgs
    (by show Sd + drainFrame + 8 ≤ (fb m0 + 8#64).toNat; rw [hF9]; omega) (fun _ ho ↦ absurd ho List.not_mem_nil) (fun _ ho ↦ absurd ho List.not_mem_nil)
    fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hentry1 : WordAt M1 (X.p + BitVec.ofNat 64 poolEntry) 8 0 := by
    show WordAt m.dmem _ 8 0
    rw [hm]
    exact (Open.view_entry hKOk).wordAt (by decide)
  have hTb : 24 * X.T ≤ 2 ^ 64 := by unfold NoWrap workerBytes at hanw; omega
  have hMem : Open.Mem KO d := Open.mem_of hrt0 (since_facts (sc := ⟨X.tbs, X.off, lines⟩) hT E hL0 hlive).live rfl hTb
    (hwo (by decide) hwp hM0) (hwo (by decide) hwl hM0)
    (fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil) fun q hq ↦ by
      have hq : InRange (fb m0 + 8#64 - 8#64 - BitVec.ofNat 64 (Sd + drainFrame)) (Sd + drainFrame + 8) q := hq
      refine hM0.kept q (hmid.stack hb0 (hscD ?_)).1
      unfold scratchRet
      rw [hrspm, ← hF8]
      exact hq
  have hgen : Open.Bytes d X.p 8 KO.g0 := by
    have hw : WordAt d X.p 8 (wordOf d X.p 8) :=
      ⟨fun i hi ↦ hM0.kept _ ((PoolAt.bytes hpz).1 i (by unfold poolBytes; omega)), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hSat : Open.Sat KO 0 1#64 (Open.openSt .r13 [] openCert) st0.data :=
    Open.sat_open (K := KO) (pR := .r13) (ps := []) hMem h0.rsp h0.r13 rfl hgen (fun _ ho ↦ absurd ho List.not_mem_nil) (fun _ ho ↦ absurd ho List.not_mem_nil) h0.df
  have hfrag : Quiet.Frag code k := by
    have := Quiet.Frag.of_placed hp 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  let JO : MachineState → Prop := fun st' ↦ ∃ r, Open.Pos (KO.seen openFin (Host.addrOf (k + 262)) st0.data) openFin code k openHead 60 r st'
  have hopen : QuietOpen Host.exe rt Sd X.T X.wp σc K.Slot (fun _ ↦ False) st0 m JO
      (Open.bound (KO.seen openFin (Host.addrOf (k + 262)) st0.data) openFin code k openHead 60) := by
    rw [hm]
    exact Open.quietOpen_view (K := KO) hfrag hKOk open_check open_fixed h0.pc hSat rfl rfl (by omega) hpp.align (fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil)
      (fun q ↦ ⟨False.elim, fun ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil⟩) h0.shut
  have hKok : K.Ok := ⟨hr13m, show Reg64.r13 ≠ .rsp from nofun, by
    show X.p.toNat + (poolExited + 8) ≤ 2 ^ 64
    unfold NoWrap poolBytes at hpnw
    unfold poolExited
    omega,
    fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil⟩
  -- The job.
  have hcellB : ∀ i < 8, PoolBytes σ X.T X.p X.wp X.cell X.tbs m0.dmem (X.cell + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (.inr (.inr (.inr (.inl (FillTab.inRange_add_of_lt hi)))))
  have hcellR : ∀ i < 8, ¬ y.Slots (X.cell + BitVec.ofNat 64 i) ∧ ¬ MleR y (X.cell + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨fun hs ↦ h.job_free he hb0 hro (.inl hs) (hcellB i hi), fun hr ↦ h.job_free he hb0 hro (.inr hr) (hcellB i hi)⟩
  have hcell : ∀ i < 8, ¬ y.Slots (X.cell + BitVec.ofNat 64 i) ∧ ¬ y.Reads (X.cell + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨(hcellR i hi).1, fun hr ↦ (hcellR i hi).2 (.inl hr)⟩
  have hids : ∀ w < y.T, NoWrap (X.tbs w + addrOf workerIdDtpoffLabel) 8 := fun w hw ↦ by
    rcases Nat.eq_zero_or_pos w with rfl | h0
    · rw [← hb0.disp.cellE]
      exact E.ready.1.2.2.2.2.2.1
    · exact (E.shared.2.2.2.2.2 hT).2.1.2 w h0 hw
  have hroom : CounterRoom X.T y.rows 0 := by
    have hr1 : y.rows ≤ table.length := Nat.div_le_self table.length (2 ^ lvOf pt)
    have hr2 := he.tbA.2.1
    unfold NoWrap at hr2
    refine ⟨Nat.zero_le _, ?_⟩
    show y.rows + max X.T (y.rows / 4) < 2 ^ 64
    have := h.T57
    rcases Nat.le_total X.T (y.rows / 4) with hle | hle
    · rw [Nat.max_eq_right hle]; omega
    · rw [Nat.max_eq_left hle]; omega
  have hDA : DispatchAt rt Sd y.T X.tbs X.off (mleJob y (addrOf vtLabel)) X.cell σc linesc X.wp st0 m K.Slot (fun _ ↦ False)
      (Host.addrOf (k + 280)) JO (Quiet.Inv K (k + 262) waitTable) (fun _ ↦ False) := {
    pre := hDP
    cellEq := hb0.disp.cellE
    rtAt := hrt1
    tls := htls1
    cells := hb0.disp.cellsGot
    loc := fun q hq ↦ hoff1 q (.inr hq)
    there := hthere
    room := hroom
    entry0 := by rw [hrdi]; exact hentry1
    exited0 := by rw [hrdi]; exact hM1.exited
    opened := ⟨_, hopen⟩
    quiet := by
      rw [hrdi]
      have hal : (reg (KO.view openFin (Host.addrOf (k + 262)) st0.data) .rdi).toNat % 128 = 0 := by
        rw [show reg (KO.view openFin (Host.addrOf (k + 262)) st0.data) .rdi = X.p from hvr.1]
        exact hpp.align
      refine mle_quiet hp ?_ hKok hrbpm hret1
      rw [hm]
      exact Open.saved_of (K := KO.seen openFin (Host.addrOf (k + 262)) st0.data) hal hvr.1 hvr.2.1
    stops := ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩
    slots := fun _ _ q hq ↦ hq.elim (fun h ↦ (hKS q h).elim) False.elim
    pool := fun _ _ ↦ barFix_of_since (sc := ⟨X.tbs, X.off, lines⟩) hT E hL hSO }
  refine Eventually.bind (mle_dispatch hpT hpE hd hbud h24 hSt hDA hinv1 hcellR
    (fun stk mem ↦ h.jobOk he hj hb0 hT E hro hTd hrspm hinv1 hL hSO (fun _ h ↦ h.elim) _ stk mem) hids) fun st3 h3 ↦ ?_
  rcases h3 with hstop | ⟨hpc3, hI3, ⟨_, hwait⟩, ⟨σ', lines', hend⟩, hwoken⟩
  · exact hstop.elim
  obtain ⟨hrsp3, hr13_3, hdf3⟩ := mle_out hp hI3 hpc3
  -- After the wait.
  set M2 := st3.data.dmem with hM2d
  have hpost := hend.post (Keep := True)
  obtain ⟨hran, -, -⟩ := DrainPost.ranInOrder (upToBlocks_eq _) (mle_commute (mleEv y) (mleEv_local hok) hcell hok).upTo hpost
  have hstep := hend.step
  have hnew := hend.new
  have hhole := hend.hole
  have hk12 : KeptOff (RtMem σc X.T linesc M1) M1 M2 := hend.saved.2
  obtain ⟨cs, -, hso⟩ := hend.run
  replace hso : SameOutside _ M2 _ := hso
  -- What the pool's threads may write.
  have hfreeW : ∀ q, LateFree σc X.wp X.T X.tbs q → X.PoolW dz q ∧ ¬ InRange X.p poolBytes q := fun q hq ↦ by
    rcases hq with hq | ⟨i, -, hi, hq⟩
    · refine ⟨⟨hT, .inr ((FillTab.Disp.late_iff hdisp.thr).mpr hq)⟩, (E.ready.2.2.1 hT q ?_).1⟩
      exact lateMem_same hL.threads hq
    · have ha : InRange X.wp (workerBytes * X.T) q := by
        have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
        unfold NoWrap workerBytes at hanw
        unfold InRange workerBytes at hq ⊢
        unfold workerBytes at h1
        bv_omega
      exact ⟨⟨hT, .inl (hAp ha)⟩, hanp ha⟩
  have hWs : ∀ q, X.PoolW dz q → X.Shared linesc dz q := fun q hq ↦ .inl (.inl hq)
  have hnRt : ∀ q, (X.Fixed dz q ∨ scratchRet m0 S q) → ¬ RtMem σc X.T linesc M1 q := by
    rintro q (hf | hs) (hr | hr | hr)
    · exact (hdisp.own q (Disp.shared_iff.mpr (.inl hf))).1 hr
    · exact KeccakGkr.not_isNone_of_isSome (hkd1 q (hdisp.mapped q (Disp.shared_iff.mpr (.inl hf)))) hr
    · obtain ⟨i, hi, hl⟩ := hr
      exact hdisp.linesApart i hi q hl hf
    · exact (hmid.stack hb0 hs).2.1 hr
    · exact KeccakGkr.not_isNone_of_isSome (hkd1 q (hmid.stack hb0 hs).1) hr
    · exact hnscD q hs (Disp.shared_iff.mpr (.inr hr))
  have hnSlS : ∀ q, (X.Shared linesc dz q ∨ scratchRet m0 S q) → ¬ y.Slots q := fun q hq hsl ↦ by
    obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hsl
    exact hq.elim (hmid.gf_not_shared hb0 (h.slots.gf j hj') fun ⟨i', hi', hl⟩ ↦ h.slots.offLines i' hi' j hj' hl)
      (hb0.gf_not_stack (h.slots.gf j hj'))
  -- What `drain` keeps.
  have hkD : ∀ q, ¬ scratch m (Sd + drainFrame) q → ¬ InRange (X.p + BitVec.ofNat 64 poolCounter) 8 q → ¬ Counts X.p q →
      ¬ RtMem σc X.T linesc M1 q → ¬ LateFree σc X.wp X.T X.tbs q → ¬ y.Slots q → M2.get? q = M1.get? q := fun q e1 e2 e0 e3 e5 e4 ↦ by
    classical
    rw [hso q fun hc ↦ by
      rcases hc with hc | (hc | hc) | hc | hc
      · exact e1 hc
      · rw [hrdi] at hc; exact e2 hc
      · rw [hrdi] at hc; exact e0 hc
      · exact e5 hc
      · exact e3 hc.1]
    exact runClaims_get?_of (W := fun _ ↦ y.Slots) (fun c d q hq ↦ by
        rw [get?_mleEff, ite_eq_right_iff]; intro h; exact absurd (slot_in hok h.1.2.2 h.2) hq) (fun _ hc ↦ e4 hc) cs M1
  have hkDs : ∀ q, X.Fixed dz q → ¬ InRange X.p poolBytes q → ¬ X.PoolW dz q → M2.get? q = M1.get? q := fun q hf hnp hnl ↦ by
    have hs : X.Shared linesc dz q := Disp.shared_iff.mpr (.inl hf)
    exact hkD q (fun hsc ↦ hnscD q (hscD (FillTab.scratchRet_of_scratch hsc)) hs) (fun hc ↦ hnp (word_pool (by decide) hc))
      (fun hc ↦ hnp (counts_pool hc)) (hnRt q (.inl hf)) (fun hl ↦ hnl (hfreeW q hl).1) (hnSlS q (.inl hs))
  -- The pool's own words but the counts.
  have hkDp : ∀ i < poolBytes, 392 ≤ i → M2.get? (X.p + BitVec.ofNat 64 i) = M1.get? (X.p + BitVec.ofNat 64 i) := fun i hi h392 ↦ by
    have hin : InRange X.p poolBytes (X.p + BitVec.ofNat 64 i) := FillTab.inRange_add_of_lt hi
    have hs := hPMs (hPp hin)
    exact hkD _ (fun hsc ↦ hnscD _ (hscD (FillTab.scratchRet_of_scratch hsc)) hs)
      (not_word hpnw hi (by decide) (.inr (by unfold poolCounter; omega))) (not_counts hpnw hi (.inr (by omega)) (.inr h392))
      (hnRt _ (.inl (.inl ⟨hT, hPp hin⟩))) (fun hl ↦ (hfreeW _ hl).2 hin) (hnSlS _ (.inl hs))
  have hkDf : ∀ q, scratchRet m0 S q → (fb m0).toNat ≤ q.toNat → M2.get? q = M1.get? q := fun q hq hle ↦
    hkD q (fun hsc ↦ by
        rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by rw [hrspm, h5]; omega), hrspm] at hsc
        omega)
      (fun hc ↦ hnscD q hq (hPMs (hPp (word_pool (by decide) hc)))) (fun hc ↦ hnscD q hq (hPMs (hPp (counts_pool hc))))
      (hnRt q (.inr hq)) (fun hl ↦ hnscD q hq (hWs q (hfreeW q hl).1)) (hnSlS q (.inr hq))
  have hStat2 : ∀ q, Statics q ∨ InRange X.cell 8 q → M2.get? q = dz.get? q := fun q hq ↦ by
    have hf : X.Fixed dz q := .inr (.inr (.inl (hq.imp id .inr)))
    have hs : X.Shared linesc dz q := Disp.shared_iff.mpr (.inl hf)
    have hnW : ¬ X.PoolW dz q := fun hw ↦ have ha := hdisp.apart q (.inl hw); hq.elim ha.1 ha.2.1
    have hqi : q ≠ X.it := fun e ↦ hq.elim (e ▸ hdisp.pub.itStatics) (e ▸ hdisp.pub.itCell)
    exact (hkDs q hf (fun hin ↦ hnW ⟨hT, .inl (hPp hin)⟩) hnW).trans (hag1 q hs (fun hm ↦ hnW ⟨hT, .inl hm⟩) hqi)
  have hJ1 : JoinAt X.p M1 := JoinAt.of_lock hpz hkd1 (fun i hi hn ↦ hM1.pool i hi hn)
    (fun i hi ↦ by
      obtain ⟨a, b, c⟩ := hStat (hgpcS i hi)
      exact hag1 _ a b c) hdisp.pub.panicNw hentry1 hM1.exited hM1.lock
  have hPW : ∀ {o n v : Nat}, 392 ≤ o → o + n ≤ poolBytes → WordAt M1 (X.p + BitVec.ofNat 64 o) n v →
      WordAt M2 (X.p + BitVec.ofNat 64 o) n v := fun {o n v} h1' h2' hw ↦ hw.of_agree fun j hj ↦ by
    rw [FillDbl.addr_ofNat_add]
    exact hkDp _ (by omega) (by omega)
  have hFW : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 312 → WordAt M1 (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt M2 (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} h1' h2' hw ↦ hw.of_agree fun j hj ↦ by
    rw [FillDbl.addr_ofNat_add]
    exact hkDf _ (hb0.fb_scratch (FillTab.inRange_add_of_lt (by omega))) (by rw [fb_off hb0 (by omega)]; omega)
  have hfrA : ∀ q, InRange (fb m0) 312 q → ((fb m0).toNat + 32 ≤ q.toNat ∧ q.toNat < (fb m0).toNat + 56 ∨
      (fb m0).toNat + 64 ≤ q.toNat) → M1.get? q = dz.get? q := fun q hq hr ↦ by
    have hns := hnscD q (hb0.fb_scratch hq)
    refine hM1.agree q (fun he ↦ hns (he ▸ hitS)) fun hb ↦ hb.elim (fun ⟨_, hlt⟩ ↦ by omega)
      fun hpo ↦ hns (hPMs hpo.poolMem.2)
  have hfrW : ∀ {o v : Nat}, (32 ≤ o ∧ o + 8 ≤ 56 ∨ 64 ≤ o ∧ o + 8 ≤ 312) →
      WordAt dz (fb m0 + BitVec.ofNat 64 o) 8 v → WordAt M1 (fb m0 + BitVec.ofNat 64 o) 8 v :=
    fun {o v} ho hw ↦ hw.of_agree fun i hi ↦ by
      rw [FillDbl.addr_ofNat_add]
      have he' := fb_off hb0 (o := o + i) (by omega)
      exact hfrA _ (FillTab.inRange_add_of_lt (by omega)) (by rw [he']; omega)
  have hgpcM2 : NoPanic M2 := hJ1.noPanic.of_agree fun i hi ↦ by
    obtain ⟨a, b, c⟩ := hStat (hgpcS i hi)
    rw [hStat2 _ (.inl (hgpcS i hi)), hag1 _ a b c]
  have hrsp3' : rspOf st3.data = fb m0 + 8#64 := by rw [hrsp3, hrspm]
  have hr13_3' : reg st3.data .r13 = X.p := hr13_3.trans hr13m
  -- The release's walk (280).
  let env5 : Env := { Env.ofMachine st3.data [(fb m0, 312), (X.p, poolBytes),
    (addrOf globalPanicCountLabel, 8)] with roRegions := [2] }
  have hfm5 : Mapped M2 (fb m0) 312 := fun i hi ↦
    hk12 _ (hnRt _ (.inr (hb0.fb_scratch (FillTab.inRange_add_of_lt hi)))) (hkd1 _ (hmid.fb_mapped hb0 i hi))
  have hwf5 : env5.WFRo := by
    refine Env.wf_of_ro (env := env5) ⟨⟨hfm5, hFnw⟩,
      ⟨fun i hi ↦ hk12 _ (hnRt _ (.inl (.inl ⟨hT, hPp (FillTab.inRange_add_of_lt hi)⟩))) (hJ1.mapped i hi), hpnw⟩,
      ⟨hgpcM2.1, hJ1.panicNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1' h2'
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1').1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2').1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env5, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h01 : Apart (fb m0) 312 X.p poolBytes :=
      EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦
        hnscD _ (hb0.fb_scratch hin) (hPMs (hPp (FillTab.inRange_add_of_lt hj)))
    have h02 : Apart (fb m0) 312 (addrOf globalPanicCountLabel) 8 :=
      EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦
        hnscD _ (hb0.fb_scratch hin) (hStat (hgpcS j hj)).1
    have h12 : Apart X.p poolBytes (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ hpp.not_statics ⟨hT, .inl hin⟩ (hgpcS i hi)
    rcases hr01 with rfl | rfl <;> cases h1'
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2'
      · exact h01
      · exact h02
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2'
      · exact apart_symm h01
      · exact h12
  have hw32 : WordAt M1 (fb m0 + BitVec.ofNat 64 32) 8 sl.toNat :=
    hfrW (.inl ⟨by decide, by decide⟩) (h.words (fb m0 + BitVec.ofNat 64 32, sl.toNat) (by simp [goWords, tlsWords]))
  have hw40 : WordAt M1 (fb m0 + BitVec.ofNat 64 40) 8 X.T :=
    hfrW (.inl ⟨by decide, by decide⟩) (h.words (fb m0 + BitVec.ofNat 64 40, X.T) (by simp [goWords, tlsWords]))
  have hL56 : env5.load 0 56 8 = X.p + BitVec.ofNat 64 poolDispatchLock := by
    rw [eval_load (hFW (o := 56) (by decide) (by decide) hM1.lockW), Trace.ofNat_toNat']
  have hL16 : env5.load 0 16 8 = X.it := by
    rw [eval_load (hFW (o := 16) (by decide) (by decide) hM1.itW), Trace.ofNat_toNat']
  have hL32 : env5.load 0 32 8 = sl := by
    rw [eval_load (hFW (o := 32) (by decide) (by decide) hw32), Trace.ofNat_toNat']
  have hL40 : env5.load 0 40 8 = BitVec.ofNat 64 X.T := eval_load (hFW (o := 40) (by decide) (by decide) hw40)
  have hLg : env5.load 2 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt M2 (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
                  rw [BitVec.add_zero]; exact hgpcM2)
  have hL544 : env5.load 1 544 4 = BitVec.ofNat 64 0 := eval_load (hPW (by decide) (by decide) hJ1.panicFutex)
  have hL548 : env5.load 1 548 1 = BitVec.ofNat 64 0 := eval_load (hPW (by decide) (by decide) hJ1.panicPoison)
  have hL536 : env5.load 1 536 4 = BitVec.ofNat 64 1 := eval_load (hPW (by decide) (by decide) hJ1.lock)
  have hL552 : env5.load 1 552 8 = BitVec.ofNat 64 0 := eval_load (hPW (by decide) (by decide) hJ1.payload)
  have hm5' : Match env5 unlockS st3.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · exact hrsp3'
    · show reg st3.data .r13 = X.p + BitVec.ofInt 64 0
      rw [hr13_3', Trace.add_ofInt_zero]
    · show env5.load 0 56 8 = X.p + BitVec.ofInt 64 536
      rw [hL56]; rfl
  have c_g : gpcU.eval env5 = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 (env5.load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (env5.load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLg]; decide
  have c_pp : ppU.eval env5 = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env5.load 1 548 1))
      (UnOp.apply (.zext .W8) .W32 (env5.load 1 548 1))) (BitVec.ofNat 64 0)) = false
    rw [hL548]; decide
  have c_pl : plU.eval env5 = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env5.load 1 544 4) = true
    rw [hL544]; decide
  have c_l2 : l2U.eval env5 = false := by
    show CmpOp.apply .eq .W32 (env5.load 1 536 4) (BitVec.ofNat 64 2) = false
    rw [hL536]; decide
  have c_np : npU.eval env5 = true := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env5.load 1 552 8) (env5.load 1 552 8))
      (BitVec.ofNat 64 0) = true
    rw [hL552]; decide
  refine walk_cases hp wUnlock hwf5
    (fun lf hlf ↦ retOk_of_isAt (unlockLeaves _ wUnlock lf hlf).1) hpc3 hm5' fun lf hlf st6 h6 ↦ ?_
  obtain ⟨hm6, hcs6, hpc6⟩ := h6
  rcases (unlockLeaves _ wUnlock lf hlf).2 with ⟨hst6, hsp6, hbx6, h13_6, h14_6, hmem6, hwi6⟩ | ⟨c, hc, hcin⟩
  swap
  · have hev' := mem_of_allOf hcs6 hcin
    simp only [unlockBad, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [c_g] at hev'; cases hev'
    · rw [c_pp] at hev'; cases hev'
    · rw [c_pl] at hev'; cases hev'
    · rw [c_l2] at hev'; cases hev'
    · rw [c_np] at hev'; cases hev'
  rw [hst6] at hpc6
  -- At the dispatch's end (340).
  set M6 := st6.data.dmem with hM6d
  have hb1 : env5.regions[1]? = some (X.p, poolBytes) := rfl
  have h26o : ∀ q, ¬ InRange X.p poolBytes q → M6.get? q = M2.get? q := fun q hq ↦
    get?_of_unwritten hm6 hwf5 hwi6 fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; rw [hb1] at hb; cases hb; exact hq hin
  have hd6p : ∀ i < poolBytes, ¬ JoinOff i ∨ i < 536 →
      M6.get? (X.p + BitVec.ofNat 64 i) = M2.get? (X.p + BitVec.ofNat 64 i) := fun i hi hj ↦ by
    unfold JoinOff at hj
    exact region_byte hm6 hb1 hi (by
      rw [hmem6]
      simp only [findWrite, true_and, show ¬ (536 ≤ i ∧ i < 536 + 4) by omega,
        show ¬ (544 ≤ i ∧ i < 544 + 4) by omega, show ¬ (552 ≤ i ∧ i < 552 + 8) by omega, ite_false])
  have hk26 : Kept M2 M6 := fun q hq ↦ hm6.kept_ro hwf5 q hq
  have hw6 : ∀ {o n : Nat}, o + n ≤ poolBytes → n ≤ 8 → wroteAt 1 o n (.lit 0) lf.S.mem = true →
      WordAt M6 (X.p + BitVec.ofNat 64 o) n 0 := fun ho hn hw ↦ by
    have := wordAt_of_bytesAt_n (x := BitVec.ofNat 64 0) (n := _)
      (hm6.bytesAt_write hb1 ho (v := .lit 0) (wroteAt_get hw)) (Nat.pow_pos (by decide))
    exact this
  have hP6 : ∀ {o n v : Nat}, o + n ≤ poolBytes ∧ (o + n ≤ 536 ∨ 540 ≤ o ∧ o + n ≤ 544 ∨ 548 ≤ o ∧ o + n ≤ 552 ∨ 560 ≤ o) →
      WordAt M2 (X.p + BitVec.ofNat 64 o) n v → WordAt M6 (X.p + BitVec.ofNat 64 o) n v := fun hon hw ↦ hw.of_agree fun j hj ↦ by
    rw [FillDbl.addr_ofNat_add]
    exact hd6p _ (by omega) (by unfold JoinOff; omega)
  -- The workers' array: workers may have started.
  have hentry0 : ∀ q, InRange X.wp workerBytes q → M6.get? q = dz.get? q := fun q hq ↦ by
    have ha : InRange X.wp (workerBytes * X.T) q := by
      have := Nat.mul_le_mul_left workerBytes hT
      unfold InRange workerBytes at hq ⊢
      unfold workerBytes at this
      omega
    have hsh := hPMs (hAp ha)
    have hnl : ¬ LateFree σc X.wp X.T X.tbs q := by
      rintro (hl | ⟨i, h0, hi, hl⟩)
      · exact (E.ready.2.2.1 hT q (lateMem_same hL.threads hl)).2.1 ha
      · have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
        unfold NoWrap workerBytes at hanw
        unfold InRange workerBytes at hq hl
        unfold workerBytes at h1
        bv_omega
    rw [h26o q (hanp ha), hkD q (fun hsc ↦ hnscD q (hscD (FillTab.scratchRet_of_scratch hsc)) hsh)
      (fun hc ↦ hanp ha (word_pool (by decide) hc)) (fun hc ↦ hanp ha (counts_pool hc)) (hnRt q (.inl (.inl ⟨hT, hAp ha⟩))) hnl
      (hnSlS q (.inl hsh))]
    exact hM1.arr hT hpp (fun q hsc hm ↦ hnscD q (hsr hsc) (hPMs hm)) ha
  have hwkn : Woken X.T X.wp σc.thr dz M6 :=
    ((Woken.of_kept fun q hq ↦ hM1.arr hT hpp (fun q hsc hm ↦ hnscD q (hsr hsc) (hPMs hm)) hq).trans hwoken).trans
      (Woken.of_kept fun q hq ↦ h26o q (hanp hq))
  have hwords : ∀ i < 8, M6.get? (X.p + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) =
      dz.get? (X.p + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add]
    have hw : poolWorkers = 576 := rfl
    have hpb : poolBytes = 640 := rfl
    rw [hd6p _ (by omega) (by unfold JoinOff; omega), hkDp _ (by omega) (by omega)]
    exact hM1.pool _ (by omega) (by unfold PubOff; omega)
  have hsiZ : CallSince X.T X.p X.wp [] σc linesc dz σc linesc M6 :=
    ⟨fun q hn hq ↦ hk26 q (hk12 q (fun h ↦ hn (.inl (h.imp_right (·.imp_left (KeccakGkr.isNone_of_kept hkd1))))) (hkd1 q hq)), fun q hq ↦ .inl (.inl hq), fun w hw q hq ↦ .inl (.inr (.inr ⟨w, hw, hq⟩)), ⟨rfl, rfl⟩,
      wordOf_congr hwords, fun i hi ho ↦ hwkn.started hentry0 hi ho⟩
  -- The runtime after the dispatch, and the pool ready again.
  obtain ⟨hrt2, htls2, hnl2, hlv2, hown2, -, hthr2⟩ := id hstep
  have hL6 : CallSince X.T X.p X.wp [] σ lines m0.dmem σ' lines' M6 :=
    ((hmid.since hT).trans hsiZ).at_end (fun q hq ↦ hL.loose (.inl (hown2 q hq))) (fun w hw q hq ↦ hL.loose (.inl (hnl2 w hw q hq)))
      ⟨hthr2.1.trans hL.threads.1, hthr2.2.trans hL.threads.2⟩
  have j5 : ∀ {o : Nat}, WordAt M6 (X.p + BitVec.ofNat 64 o) 4 0 → WordAt M6 (X.p + BitVec.ofNat 64 (o + 4)) 1 0 →
      WordAt M6 (X.p + BitVec.ofNat 64 o) 5 0 := fun h1 h2 ↦
    ProverX64V3Clmul.Runtime.WordAt.zero_append h1 (by rw [FillDbl.addr_ofNat_add]; exact h2)
  have hidle : PoolIdle X.p X.wp X.T M6 := by
    have hwe := hwait.1
    rw [hrdi] at hwe
    exact ⟨j5 (hw6 (by decide) (by decide) (by rw [hmem6]; decide)) (hP6 (by decide) (hPW (by decide) (by decide) hJ1.poison)),
      j5 (hw6 (by decide) (by decide) (by rw [hmem6]; decide)) (hP6 (by decide) (hPW (by decide) (by decide) hJ1.panicPoison)),
      hw6 (by decide) (by decide) (by rw [hmem6]; decide), ⟨_, Nat.le_add_right _ _, hP6 (by decide) hwe⟩,
      hwp.of_agree hwords, hP6 (by decide) (hPW (by decide) (by decide) (hwo (by decide) hwl hM1))⟩
  have htls6 : TlsScratch σ' X.T X.tbs X.off lines' M6 :=
    FillTab.TlsScratch.of_sameOutside htls2 hk26 (R := InRange X.p poolBytes) (fun q hq ↦ h26o q hq) fun i hi q hq hin ↦
      (hdisp.apart q (.inl ⟨hT, .inl (hPp hin)⟩)).2.2.2.1 i hi hq
  have hstat6 : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨ InRange X.cell 8 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q → (m0.dmem.get? q).isSome → M6.get? q = m0.dmem.get? q := fun q hq hm ↦ by
    have hq' : Statics q ∨ InRange X.cell 8 q := by
      rcases hq with hq | hq | hq | hq
      · exact .inl (.inl hq)
      · exact .inl (.inr (.inl hq))
      · exact .inr hq
      · exact .inl (.inr (.inr hq))
    have hs0 : X.Shared lines m0.dmem q := .inr (.inl (hq'.imp id .inr))
    have ho0 := (hb0.disp.own q hs0).1
    have hnW : ¬ X.W lines m0.dmem q := fun hw ↦ have ha := hb0.disp.apart q hw; hq'.elim ha.1 ha.2.1
    have hnp : ¬ InRange X.p poolBytes q := fun hin ↦ hnW (.inl ⟨hT, .inl ⟨hT, .inl hin⟩⟩)
    refine ((h26o q hnp).trans (hStat2 q hq')).trans (hmid.keep hm ho0 fun hw ↦ ?_)
    rcases hw with hw | hw | hw | hw
    · exact hb0.stack q (hsr hw) hs0
    · obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hw
      exact (hb0.out.off hj').2.2 hs0
    · exact hnW hw
    · exact hw.elim ho0 (KeccakGkr.not_isNone_of_isSome hm)
  have hready : PoolReady σ' X.T X.p X.wp X.cell ⟨X.tbs, X.off, lines'⟩ M6 :=
    poolReady_of_since (sc := ⟨X.tbs, X.off, lines⟩) E (fun _ ↦ hL6) hL6.threads
      (fun b hb hne hn ↦ hlv2 b (hlive b hb hne hn) fun i hi ↦ hmid.live_ne_line hb0 hb
        (hb0.rt.2.2.1.2.2 b hb).2.2.2.2.1 hne i hi) htls6 (fun _ ↦ hidle) hstat6
  have hpool6 : 2 ≤ X.T → PoolPre X.p X.wp X.T X.it X.cell σ' M6 := fun _ ↦
    { hready.1.2.1 hT with
      itApart := fun hq ↦ hdisp.it_poolW (Disp.poolW_since (fun _ ↦ .of_since hsiZ hdisp.thr) ⟨hT, .inl hq⟩) }
  have hrsp6 : rspOf st6.data = fb m0 + 8#64 := by
    show st6.data.regs.get64 .rsp = _
    rw [hm6.regs _ _ hsp6]
    rfl
  have hdone := claims_done hb0 he h (B := PB S m0 X dz)
    (fun q hq ↦ hq.imp (fun ⟨hsc, hlt⟩ ↦ ⟨hsc, by omega⟩) PoolOwn.poolW) (d1 := m) (d2 := { m with dmem := M2 })
    (fun q hqi hb ↦ hM1.agree q hqi hb) hkd1 (fun q hq ↦ ?_) hran hstep hnew hk12 hhole (st2 := st6)
    (fun q hqi hb ↦ h26o q fun hin ↦ hb (.inr ⟨hT, .inl hin⟩)) hk26 hpool6 (fun _ ↦ hsiZ) hpc6 hrsp6 (hm6.df.trans hdf3)
    ((hm6.regs _ _ h14_6).trans hL16) ((hm6.regs _ _ hbx6).trans hL40) ((hm6.regs _ _ h13_6).trans hL32)
  · exact tail_spec hp hfree hb0 he.rsp16 hdone
  · rcases hq with (hsc | (hc | hc) | hrm) | hf
    · have hq0 := hscD (FillTab.scratchRet_of_scratch hsc)
      rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by rw [hrspm, h5]; omega), hrspm] at hsc
      refine .inl ⟨?_, hsc.2⟩
      rw [hb0.scratchRet_iff] at hq0
      rw [hb0.scratch_iff']
      rw [h5] at hsc
      omega
    · rw [hrdi] at hc
      exact .inr (.inl ⟨hT, .inl (hPp (word_pool (by decide) hc))⟩)
    · rw [hrdi] at hc
      exact .inr (.inl ⟨hT, .inl (hPp (counts_pool hc))⟩)
    · exact .inr (.inr hrm)
    · exact .inr (.inl (hfreeW q hf).1)

end

#guard_axioms pool_path

end ProverX64V3Clmul.Mle.EvalPar
