module

public import ProverX64V3Clmul.Mle.FillTab.Layout
public import ProverX64V3Clmul.Mle.FillTab.Model

/-!
# `fill_eq_table`'s dispatch, after the claims (x86-64)

Both paths of the dispatch, the inline one and the pool's, end the same way: from `AtDisp`'s
memory `dz` the dispatch writes its own bytes `B` (the return slot; on the pool's path also the
frame's words, the futex wake's stack, the `Pool` and the started workers' parker words), the claims
run in index order from `d1` to `d2` outside `K` (the callee's stack, the `Pool`'s counter, the
runtime's memory) with the runtime stepped, and the dispatch writes `B` again before the frees
(directive 278). `claims_tail` takes that to `Goal` through `tail_spec`.

`PoolOwn` is the pool's memory but the workers' array: the `Pool` and the started workers' parker
words.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearFillEqTable
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Mle.EqTabSer (eq_add_of_inRange)

@[expose] public section

/-- The pool's memory but the workers' array, with two threads: the `Pool` and the started workers'
parker words. -/
def PoolOwn [Kraken.Labels] (X : Disp) (d : DataMem) (q : BitVec 64) : Prop :=
  2 ≤ X.T ∧ (InRange X.p poolBytes q ∨ Parkers X.wp X.T d q)

end

public section

/-- The workers' scratches survive a change of memory away from their cells. -/
theorem TlsScratch.of_sameOutside [Kraken.Labels] {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64}
    {off : Nat} {lines : Nat → BitVec 64 × Nat} {d d' : DataMem} {R : BitVec 64 → Prop}
    (h : TlsScratch σ T tbs off lines d) (hk : Kept d d') (hs : SameOutside d d' R)
    (hr : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → ¬ R q) :
    TlsScratch σ T tbs off lines d' := fun i hi ↦
  ⟨(h i hi).1.of_sameOutside hk hs fun j hj _ ↦ hr i hi _ (Runtime.inRange_add (by decide) hj),
    (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.1,
    fun p hp ↦ ((h i hi).2.2.2.2.2.1 p hp).imp_left (hk p), (h i hi).2.2.2.2.2.2⟩

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}

omit [Host] in
/-- The task count is positive. -/
theorem layout_tasks_pos {m0 : MachineData} {lo hi : BitVec 64} {R : Nat} {r : List E} (hR : 0 < R) :
    0 < (layout m0 lo hi R r).tasks := by
  unfold FillLayout.tasks
  simp only [layout, FillLayout.width]
  have := Nat.two_pow_pos r.length
  exact Nat.div_pos (by omega) (by omega)

omit [Host] in
theorem layout_tasks_le {m0 : MachineData} {lo hi : BitVec 64} {R : Nat} {r : List E} (hR : 0 < R) :
    (layout m0 lo hi R r).tasks ≤ 2 ^ r.length := by
  unfold FillLayout.tasks
  simp only [layout, FillLayout.width]
  have hN := Nat.two_pow_pos r.length
  have hW : 1 ≤ R * 1024 := by omega
  refine Nat.div_le_of_le_mul ?_
  generalize 2 ^ r.length = N at hN ⊢
  generalize R * 1024 = W at hW ⊢
  have h1 : W * (N - 1) ≥ 1 * (N - 1) := Nat.mul_le_mul_right _ hW
  have e : W * N = W * (N - 1) + W := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

omit [Host] in
theorem PoolOwn.poolMem [Kraken.Labels] {d : DataMem} {q : BitVec 64} (h : PoolOwn X d q) :
    2 ≤ X.T ∧ PoolMem X.p X.wp X.T d q :=
  ⟨h.1, h.1, h.2.elim .inl fun ⟨i, hi, ho, hin⟩ ↦ .inr (.inr ⟨i, hi, ho, hin⟩)⟩

omit [Host] in
theorem PoolOwn.poolW [Kraken.Labels] {d : DataMem} {q : BitVec 64} (h : PoolOwn X d q) : X.PoolW d q :=
  ⟨h.1, .inl h.poolMem.2⟩

/-- **After the claims**, on either path: from `AtDisp`'s memory `dz`, the dispatch's own writes
`B` before (`d1`) and after (`st2`) the claims, the claims run in index order from `d1` to `d2`
outside `K` with the runtime stepped and the hole left alone, the pool between two dispatches again (`hpool`), its workers' entries as
`CallSince` says (`hsi`);
at the frees (directive 278) with RBX `IN_TASK`, the machine reaches `Goal`. -/
theorem claims_tail (hp : Placed code k) (hfree : FreeSpec rt Sc)
    (hpre : FillTabPre rt S Sc σ X lines r m0) {i : Nat} {σc : RtState}
    {linesc : Nat → BitVec 64 × Nat} {lo hi : BitVec 64} {R : Nat} {dz : DataMem}
    {st : MachineState} (h : AtDisp i k rt S σ X lines r m0 σc linesc lo hi R dz st)
    {B K : BitVec 64 → Prop}
    (hB : ∀ q, B q → (scratch m0 S q ∧ q.toNat < (fb m0).toNat + 32) ∨ X.PoolW dz q)
    {d1 d2 : MachineData} (hag1 : ∀ q, q ≠ X.it → ¬ B q → d1.dmem.get? q = dz.get? q)
    (hk1 : Kept dz d1.dmem)
    (hK : ∀ q, K q → (scratch m0 S q ∧ q.toNat < (fb m0).toNat) ∨ X.PoolW dz q ∨
      RtMem σc X.T linesc d1.dmem q)
    (hran : RanInOrder X.T (layout m0 lo hi R r).tasks (fillEff fieldMul (layout m0 lo hi R r)) Eq
      d1.dmem K d2.dmem)
    {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hstep : RtStep rt X.T X.tbs X.off σc linesc σ' lines' d1 d2)
    (hnew : NewLiveIn σc σ' X.T linesc lines' [])
    (hk12 : KeptOff (RtMem σc X.T linesc d1.dmem) d1.dmem d2.dmem) (hhk : HoleKept d1 d2)
    {st2 : MachineState} (hag2 : ∀ q, q ≠ X.it → ¬ B q → st2.data.dmem.get? q = d2.dmem.get? q)
    (hk2 : Kept d2.dmem st2.data.dmem)
    {σp : RtState} (hpool : 2 ≤ X.T → PoolPre X.p X.wp X.T X.it X.cell σp st2.data.dmem)
    (hsi : 2 ≤ X.T → CallSince X.T X.p X.wp [] σc linesc dz σc linesc st2.data.dmem)
    (hpc : st2.pc = Host.addrOf (k + 278)) (hrsp : rspOf st2.data = fb m0 + 8#64)
    (hdf : st2.data.df = false) (hrbx : reg st2.data .rbx = X.it) :
    Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st2 := by
  obtain ⟨hS, hSc, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hFnw : NoWrap (fb m0) 248 := by unfold NoWrap; rw [hfb]; omega
  have hmid := h.mid
  have hdisp := hmid.disp
  set y := layout m0 lo hi R r with hy
  have hok := h.fillOk hpre
  set M2 := st2.data.dmem with hM2
  set dz2 := clearIt X M2 with hdz2
  have hitS : ∀ {ls : Nat → BitVec 64 × Nat} {d : DataMem}, X.Shared ls d X.it :=
    .inr (.inl (.inr (.inl (inRange_self _))))
  have hdzit : dz.get? X.it = some 0 := by
    have := hdisp.pub.inTask.byte (i := 0) (by decide)
    rwa [BitVec.add_zero] at this
  have hsr : ∀ {q : BitVec 64}, scratch m0 S q → scratchRet m0 S q := fun hq ↦
    Trace.scratchRet_of_scratch hq
  have hPS : ∀ {q : BitVec 64}, X.PoolW dz q → X.Shared linesc dz q := fun hq ↦
    .inl (.inl hq)
  have hPF : ∀ {q : BitVec 64}, X.PoolW dz q → X.Fixed dz q := Disp.fixed_of_poolW
  -- The dispatch's own bytes and the claims' are not shared but the pool's.
  have hBi : ∀ q, B q → q ≠ X.it := fun q hq he ↦ by
    subst he
    rcases hB _ hq with ⟨hsc, -⟩ | hpo
    · exact (hmid.stack hpre (hsr hsc)).2.2.1 hitS
    · exact hdisp.it_poolW hpo
  -- The claims write the output; the rest of `K` is the stack's, the pool's or the runtime's.
  set A : BitVec 64 → Prop := fun q ↦ y.Out q ∨ (scratch m0 S q ∧ q.toNat < (fb m0).toNat) ∨
    X.PoolW dz q with hA
  have hso12 : SameOutside d1.dmem d2.dmem (fun q ↦ A q ∨ RtMem σc X.T linesc d1.dmem q) := by
    classical
    obtain ⟨cs, d', -, hd', hso⟩ := hran
    subst hd'
    intro q hq
    rw [hso q fun h' ↦ hq ((hK q h').elim (fun h ↦ .inl (.inr (.inl h)))
      fun h ↦ h.elim (fun h ↦ .inl (.inr (.inr h))) .inr)]
    exact runClaims_get?_of (W := fillW y) (fun c d q hq ↦ by
        rw [get?_fillEff fieldMul hok, ite_eq_right_iff]; intro h; exact absurd h hq)
      (fun c hc ↦ hq (.inl (.inl hc.out))) _ _
  -- A byte of `dz` mapped, not the runtime's and in no line is not the runtime's at `σ'`.
  have hown' : ∀ q, (dz.get? q).isSome → ¬ σc.own q →
      ¬ (∃ j < X.T, InRange (lineBlock (linesc j)).1 (lineBlock (linesc j)).2 q) → ¬ σ'.own q :=
    fun q hm ho hl hq ↦ by
      rcases hstep.2.2.2.2.1 q hq with h' | h' | h'
      · exact ho h'
      · exact KeccakGkr.not_isNone_of_isSome (hk1 _ hm) h'
      · exact hl h'
  -- A fixed shared byte stays mapped across the claims: the runtime may not unmap it.
  have hkF : ∀ q, X.Fixed dz q → (d2.dmem.get? q).isSome := fun q hf ↦ by
    have hs : X.Shared linesc dz q := Disp.shared_iff.mpr (.inl hf)
    refine hk12 _ (fun hr ↦ ?_) (hk1 q (hdisp.mapped q hs))
    rcases hr with ho | hn | ⟨j, hj, hl⟩
    · exact (hdisp.own q hs).1 ho
    · exact KeccakGkr.not_isNone_of_isSome (hk1 _ (hdisp.mapped q hs)) hn
    · exact hdisp.linesApart j hj q hl hf
  -- A fixed shared byte, but the pool's own, is kept by everything before `st2`.
  have hfix : ∀ q, X.Fixed dz q → ¬ X.PoolW dz q → q ≠ X.it → M2.get? q = dz.get? q :=
    fun q hf hpo hqi ↦ by
      have hs : X.Shared linesc dz q := Disp.shared_iff.mpr (.inl hf)
      have hnB : ¬ B q := fun hb ↦
        (hB q hb).elim (fun ⟨hsc, _⟩ ↦ (hmid.stack hpre (hsr hsc)).2.2.1 hs) hpo
      rw [hag2 q hqi hnB, hso12 q fun h' ↦ ?_, hag1 q hqi hnB]
      rcases h' with (hout | ⟨hsc, -⟩ | hp') | hrm
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hout
        obtain ⟨h1, h2, h3⟩ := hpre.out.off hj
        exact hmid.not_shared h1 h2 h3 hs
      · exact (hmid.stack hpre (hsr hsc)).2.2.1 hs
      · exact hpo hp'
      · rcases hrm with ho | hn | ⟨j, hj, hl⟩
        · exact (hdisp.own q hs).1 ho
        · exact KeccakGkr.not_isNone_of_isSome (hk1 _ (hdisp.mapped q hs)) hn
        · exact hdisp.linesApart j hj q hl hf
  -- A stack byte above the dispatch's frame words is kept by everything before `st2`.
  have hstk : ∀ q, scratchRet m0 S q → (fb m0).toNat + 32 ≤ q.toNat → dz2.get? q = dz.get? q :=
    fun q hq hle ↦ by
      obtain ⟨hmq, hoq, hsq, -⟩ := hmid.stack hpre hq
      have hqi : q ≠ X.it := fun he ↦ hsq (he ▸ hitS)
      have hnB : ¬ B q := fun hb ↦ (hB q hb).elim (fun ⟨_, hlt⟩ ↦ by omega) fun hpo ↦ hsq (hPS hpo)
      rw [clearIt_ne hqi, hag2 q hqi hnB, hso12 q fun h' ↦ ?_, hag1 q hqi hnB]
      rcases h' with (hout | ⟨_, hlt⟩ | hp') | hrm
      · obtain ⟨j, hj, he⟩ := eq_add_of_inRange hout
        exact (hpre.out.byte hpre hj).2 (he ▸ hq)
      · omega
      · exact hsq (hPS hp')
      · rcases hrm with h1 | h1 | h1
        · exact hoq h1
        · exact KeccakGkr.not_isNone_of_isSome (hk1 _ hmq) h1
        · exact hsq (Disp.shared_iff.mpr (.inr h1))
  have hpp2 : 2 ≤ X.T → PoolPre X.p X.wp X.T X.it X.cell σp dz2 := fun hT ↦
    (hpool hT).of_agree hT (d' := dz2) (σ' := σp) (fun q hq ↦ clearIt_ne fun he ↦ by
      subst he
      exact hq.elim (hpool hT).itApart hdisp.pub.itStatics) (hpool hT).own
  -- The entries of the workers' array are as at `st2`, where some may have been published since `dz`.
  have hsi2 : 2 ≤ X.T → CallSince X.T X.p X.wp [] σc linesc dz σc linesc dz2 := fun hT ↦
    (hsi hT).trans (.write kept_clearIt (PoolAt.array (hdisp.pool hT).pool).2 fun q hq ↦ clearIt_ne fun he ↦ (hdisp.pool hT).itApart
      (he ▸ hq.elim (fun h ↦ ⟨hT, .inl (BarFix.sub h (show poolWorkers + 8 ≤ poolBytes by decide)
        (show poolBytes ≤ 2 ^ 32 by decide))⟩) fun h ↦ ⟨hT, .inr (.inl h)⟩))
  have hk2z : Kept d2.dmem dz2 := fun q hq ↦ kept_clearIt q (hk2 q hq)
  have hso2z : SameOutside d2.dmem dz2 (fun q ↦ B q ∨ q = X.it) := fun q hq ↦
    (clearIt_ne fun he ↦ hq (.inr he)).trans (hag2 q (fun he ↦ hq (.inr he)) fun hb ↦ hq (.inl hb))
  have hcellB : ∀ j < X.T, ∀ q, InRange (scratchCell (X.tbs j) X.off) scratchCellBytes q →
      ¬ (B q ∨ q = X.it) := fun j hj q hq h' ↦ by
    have hs : X.Shared linesc dz q := .inr (.inr (.inr (.inl ⟨j, hj, hq⟩)))
    rcases h' with hb | he
    · rcases hB q hb with ⟨hsc, -⟩ | hpo
      · exact (hmid.stack hpre (hsr hsc)).2.2.1 hs
      · exact (hdisp.apart q (.inl hpo)).2.2.2.1 j hj hq
    · exact (hdisp.apart _ (.inr (.inl (inRange_self _)))).2.2.2.1 j hj (he ▸ hq)
  have hdisp2 : DispAt X σ' lines' dz2 := by
    refine hdisp.of_step_pool hstep.2.2.2.2.2.2 (fun q hf ↦ hk2z q (hkF q hf)) (fun q hf hnp ↦ ?_)
      (fun hT ↦ .of_since (hsi2 hT) hdisp.thr) hpp2
      (fun q hf ↦ hown' q (hdisp.mapped q (Disp.shared_iff.mpr (.inl hf)))
        (hdisp.own q (Disp.shared_iff.mpr (.inl hf))).1 fun ⟨j, hj, hl⟩ ↦ hdisp.linesApart j hj q hl hf)
      (TlsScratch.of_sameOutside hstep.2.1 hk2z hso2z hcellB)
      (fun j hj q hq ↦ (hstep.2.2.1 j hj q hq).imp_right
        (Or.imp_left (KeccakGkr.isNone_of_kept hk1)))
      (LiveApart.of_kept hstep.1.2.1 hk2z)
      (GotSlots.of_sameOutside hstep.1.2.2 hso2z fun l hl j hj h' ↦ ?_)
    · by_cases hqi : q = X.it
      · subst hqi; rw [clearIt_it, hdzit]
      · rw [clearIt_ne hqi]
        exact hfix q hf hnp hqi
    · rcases h' with hb | he
      · rcases hB _ hb with ⟨hsc, -⟩ | hpo
        · exact (hmid.stack hpre (hsr hsc)).2.2.2 l hl j hj (inRange_self _)
        · exact (hdisp.own_W (.inl hpo)).2 l hl j hj (inRange_self _)
      · exact hdisp.pub.itGot l hl j hj (by rw [← he]; exact inRange_self _)
  -- What the dispatch and the claims write is the run's.
  have hnsave : ∀ q, X.Shared linesc dz q → ¬ InRange (fb m0 + BitVec.ofNat 64 192) 56 q :=
    fun q hs hin ↦ (hmid.stack hpre (hpre.fb_scratch (by
      rw [Runtime.inRange_iff (by rw [fb_off hpre (by omega)]; omega), fb_off hpre (by omega)] at hin
      rw [Runtime.inRange_iff hFnw]
      omega))).2.2.1 hs
  have hpoW : ∀ q, X.PoolW dz q → Wf S σ X lines r m0 q := fun q hpo ↦
    .inr (.inr (.inl (.inl (Disp.poolW_since hmid.started hpo))))
  have hscW : ∀ q, scratch m0 S q → q.toNat < (fb m0).toNat + 32 →
      Wf S σ X lines r m0 q ∧ GotApart q 1 ∧ ¬ σc.own q ∧
        ¬ InRange (fb m0 + BitVec.ofNat 64 192) 56 q := fun q hsc hlt ↦ by
    obtain ⟨-, h2, -, h4⟩ := hmid.stack hpre (hsr hsc)
    refine ⟨.inl hsc, h4, h2, fun hin ↦ ?_⟩
    rw [Runtime.inRange_iff (by rw [fb_off hpre (by omega)]; omega), fb_off hpre (by omega)] at hin
    omega
  have hmid2 : Mid rt S σ X lines r m0 σ' lines' { st2.data with dmem := dz2 } := by
    refine hmid.of_rtStep hpre (mM := d1) (mM' := d2) (B := B) rfl hag1 hk1 hstep hk12 hhk
      (fun q hq ↦ (hB q hq).elim (fun h' ↦ (hmid.stack hpre (hsr h'.1)).1) fun h' ↦
        hdisp.mapped q (hPS h')) hso12
      (fun q hq ↦ ?_) (fun q hq ↦ ?_) rfl (fun q hq hb ↦ hso2z q fun h' ↦ h'.elim hb hq) hk2z hdisp2
      hsi2
    · rcases hq with hout | ⟨hsc, hlt⟩ | hpo
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hout
        obtain ⟨h1, h2, h3⟩ := hpre.out.off hj
        refine ⟨.inr (.inl hout), gotApart_byte hpre.out.2.2.2.1 hpre.out.2.1 hj,
          hmid.not_own h1 h2 h3, fun hin ↦ (hpre.out.byte hpre hj).2 (hpre.fb_scratch ?_)⟩
        have hrdx0 : y.base = reg m0 .rdx := rfl
        simp only [hrdx0] at hin
        rw [Runtime.inRange_iff (by rw [fb_off hpre (by omega)]; omega), fb_off hpre (by omega)] at hin
        rw [Runtime.inRange_iff hFnw]
        omega
      · exact hscW q hsc (by omega)
      · exact ⟨hpoW q hpo, (hdisp.own_W (.inl hpo)).2, (hdisp.own q (hPS hpo)).1,
          hnsave q (hPS hpo)⟩
    · rcases hB q hq with ⟨hsc, hlt⟩ | hpo
      · obtain ⟨h1, h2, h3, h4⟩ := hscW q hsc hlt
        obtain ⟨hmq, -, hsq, -⟩ := hmid.stack hpre (hsr hsc)
        exact ⟨h1, h2, hown' q hmq h3 fun hl ↦ hsq (Disp.shared_iff.mpr (.inr hl)), h4⟩
      · have hf := hPF hpo
        exact ⟨hpoW q hpo, (hdisp.own_W (.inl hpo)).2,
          hown' q (hdisp.mapped q (hPS hpo)) (hdisp.own q (hPS hpo)).1
            (fun ⟨j, hj, hl⟩ ↦ hdisp.linesApart j hj q hl hf), hnsave q (hPS hpo)⟩
  -- The frame's words from offset `48`: as in `dz`.
  have hw2 : ∀ {o v : Nat}, 48 ≤ o → o + 8 ≤ 192 → WordAt dz (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt dz2 (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} h1 h2 hw ↦ hw.of_agree fun j hj ↦ by
    have he : (fb m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (fb m0).toNat + (o + j) := by
      rw [FillDbl.addr_ofNat_add, fb_off hpre (by omega)]
    exact hstk _ (hpre.fb_scratch (by rw [Runtime.inRange_iff hFnw, he]; omega)) (by rw [he]; omega)
  have hword : ∀ {w : BitVec 64 × Nat}, w ∈ y.words → WordAt dz w.1 8 w.2 := fun hw ↦ h.words _ hw
  have hlowPtr : WordAt dz (fb m0 + BitVec.ofNat 64 56) 8 lo.toNat := by
    have := hword (w := (fb m0 + BitVec.ofNat 64 48 + 8#64, lo.toNat)) (by simp [FillLayout.words, y, layout])
    rwa [show fb m0 + BitVec.ofNat 64 48 + 8#64 = fb m0 + BitVec.ofNat 64 56 from
      FillDbl.addr_ofNat_add _ _ _] at this
  have hhighPtr : WordAt dz (fb m0 + BitVec.ofNat 64 88) 8 hi.toNat := by
    have := hword (w := (fb m0 + BitVec.ofNat 64 80 + 8#64, hi.toNat)) (by simp [FillLayout.words, y, layout])
    rwa [show fb m0 + BitVec.ofNat 64 80 + 8#64 = fb m0 + BitVec.ofNat 64 88 from
      FillDbl.addr_ofNat_add _ _ _] at this
  -- A table's bytes, as in `dz`, at the claims' start.
  have hlen : (r.take 10).length = 10 := by simp; have := h.n16; omega
  have hdl : (r.drop 10).length = r.length - 10 := by simp
  have htab1 : ∀ {a : BitVec 64} {rr : List E}, Table σ m0 X σc linesc dz a rr →
      ∀ x < 2 ^ rr.length, EAt d1.dmem (a + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight rr x) :=
    fun {a rr} ht x hx ↦ FillDbl.eAt_of_agree (ht.val x hx) fun t htt ↦ by
      rw [FillDbl.addr_ofNat_add]
      have hb := ht.born (24 * x + t) (by omega)
      have hns : ¬ X.Shared linesc dz (a + BitVec.ofNat 64 (24 * x + t)) :=
        hmid.born_not_shared hpre hb fun ⟨j, hj, hin⟩ ↦ ht.offLines j hj _ (by omega) hin
      refine hag1 _ (fun he ↦ hns (he ▸ hitS)) fun hB' ↦ ?_
      rcases hB _ hB' with ⟨hsc, -⟩ | hpo
      · exact hpre.born_not_stack hb (hsr hsc)
      · exact hns (hPS hpo)
  -- The output.
  have hval : ∀ x < 2 ^ r.length,
      EAt dz2 (reg m0 .rdx + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x) := by
    intro x hx
    have hw := ran_entry hok hran (j := x) hx fun j hj hK' ↦ by
      have hj' : 24 * x + j < 24 * 2 ^ r.length := by omega
      obtain ⟨h1, h2, h3⟩ := hpre.out.off hj'
      have hns := hmid.not_shared h1 h2 h3
      rcases hK _ hK' with ⟨hsc, -⟩ | hpo | hrm
      · exact (hpre.out.byte hpre hj').2 (hsr hsc)
      · exact hns (hPS hpo)
      · rcases hrm with h' | h' | h'
        · exact hmid.not_own h1 h2 h3 h'
        · exact KeccakGkr.not_isNone_of_isSome (hk1 _ (hmid.kept_at h1 h2 h3)) h'
        · exact hns (Disp.shared_iff.mpr (.inr h'))
    rw [fillEntry_eq (y := y) (d := d1.dmem) (by have := h.n16; omega) rfl (htab1 h.low)
      (htab1 h.high) hx] at hw
    refine eAt_iff.mpr (hw.of_agree fun j hj ↦ ?_)
    have hj' : 24 * x + j < 24 * 2 ^ r.length := by omega
    obtain ⟨h1, h2, h3⟩ := hpre.out.off hj'
    have hns := hmid.not_shared h1 h2 h3
    rw [FillDbl.addr_ofNat_add]
    have hqi : reg m0 .rdx + BitVec.ofNat 64 (24 * x + j) ≠ X.it := fun he ↦ hns (he ▸ hitS)
    refine (clearIt_ne hqi).trans (hag2 _ hqi fun hB' ↦ ?_)
    rcases hB _ hB' with ⟨hsc, -⟩ | hpo
    · exact (hpre.out.byte hpre hj').2 (hsr hsc)
    · exact hns (hPS hpo)
  -- The tables' blocks.
  have hblock : ∀ {a : BitVec 64} {rr : List E} {n : Nat}, Table σ m0 X σc linesc dz a rr →
      n = 24 * 2 ^ rr.length → Block σ m0 X σ' lines' a n := fun {a rr n} ht hn ↦ by
    subst hn
    have hla := hmid.frame.2.2.1
    refine ⟨by positivity, hstep.2.2.2.1 _ ht.live fun j hj he ↦
        ht.offLines j hj 0 (by positivity) (by rw [← he]; unfold InRange; simp),
      ht.born, fun j hj t ht' hin ↦ ?_⟩
    rcases hstep.2.2.1 j hj _ hin with h' | h' | ⟨j', hj', h'⟩
    · exact hla.1 _ ht.live t ht' h'
    · exact KeccakGkr.not_isNone_of_isSome (hk1 _ ((hla.2.2 _ ht.live).1 t ht')) h'
    · exact ht.offLines j' hj' t ht' h'
  exact tail_spec hp hfree hpre {
    pc := hpc
    rsp := hrsp
    df := hdf
    rbx := hrbx
    agree := fun q hq ↦ (clearIt_ne hq).symm
    itMapped := hk2 _ (hkF _ (.inr (.inl (inRange_self _))))
    n16 := h.n16
    mid := hmid2
    val := hval
    lowCap := hw2 (by decide) (by decide) h.lowCap
    lowPtr := hw2 (by decide) (by decide) hlowPtr
    highCap := hw2 (by decide) (by decide) h.highCap
    highPtr := hw2 (by decide) (by decide) hhighPtr
    low := hblock h.low (by rw [hlen]; rfl)
    high := hblock h.high (by rw [hdl])
    distinct := h.distinct
    fresh := (h.fresh.trans hnew).weaken fun b hb _ ↦ by
      unfold tableBlocks at hb
      rw [hlen, hdl] at hb
      simpa using hb }

end

end ProverX64V3Clmul.Mle.FillTab
