module

public import ProverX64V3Clmul.Mle.FillTab.Layout
public import ProverX64V3Clmul.Mle.FillTab.Model
public import ProverX64V3Clmul.Pool.FillEq.Trampoline
public meta import ProverX64V3Clmul.Mle.FillTab.Exec

/-!
# `fill_eq_table`'s inline path (x86-64)

With fewer than two tasks or threads (`AtDisp 271`), the dispatcher calls the trampoline itself on
the tasks `[0, n)` (`inline_spec` under `fillTrampoline_spec`), then the tail (`tail_spec`):
`inline_path`.

`AtDisp.claims` holds what both paths share after the claims: from the machine's memory `M1` at
the claims' start (`dz` but at `IN_TASK` and the calls' return slot) to `M2` after them, the claims
run in index order and the runtime stepped, the tail's state `AtFree`.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearFillEqTable
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add eq_add_of_inRange)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

public section

/-- The workers' scratches survive a change of memory away from their cells. -/
theorem TlsScratch.of_sameOutside {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {d d' : DataMem} {R : BitVec 64 → Prop}
    (h : TlsScratch σ T tbs off lines d) (hk : Kept d d') (hs : SameOutside d d' R)
    (hr : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → ¬ R q) :
    TlsScratch σ T tbs off lines d' := fun i hi ↦
  ⟨(h i hi).1.of_sameOutside hk hs fun j hj _ ↦ hr i hi _ (Runtime.inRange_add (by decide) hj),
    (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2⟩

end

/-! ## The inline path -/

public section

variable [Host] {k kt : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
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

/-- **The inline path**: the trampoline on `[0, n)`, then the tail. -/
theorem inline_path (hp : Placed code k)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kt) (hdk : DfKept)
    (hfree : FreeSpec rt Sc) (hpre : FillTabPre rt S Sc σ X lines r m0) {σc : RtState}
    {linesc : Nat → BitVec 64 × Nat} {lo hi : BitVec 64} {R : Nat} {dz : DataMem}
    {st : MachineState} (h : AtDisp 271 k rt S σ X lines r m0 σc linesc lo hi R dz st) :
    Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st := by
  obtain ⟨hS, hSc, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hFnw : NoWrap (fb m0) 248 := by unfold NoWrap; rw [hfb]; omega
  have hT : Sc + levelBytes ≤ S := by unfold levelBytes; omega
  have hmid := h.mid
  have hdisp := hmid.disp
  set y := layout m0 lo hi R r with hy
  have hok := h.fillOk hpre
  have hinv := h.fillInv hpre
  have htpos : 0 < y.tasks := layout_tasks_pos (m0 := m0) (lo := lo) (hi := hi) (r := r) h.rows.1
  have htle : y.tasks ≤ 2 ^ r.length := layout_tasks_le (m0 := m0) (lo := lo) (hi := hi) (r := r) h.rows.1
  have hN64 : 2 ^ r.length < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := hpre.len_lt; omega)
  have hitS : ∀ {ls : Nat → BitVec 64 × Nat} {d : DataMem}, X.Shared ls d X.it :=
    .inr (.inl (.inr (.inl (inRange_self _))))
  have hstk_it : ∀ q, scratchRet m0 S q → q ≠ X.it := fun q hq he ↦
    (hmid.stack hpre hq).2.2.1 (he ▸ hitS)
  have hfr_it : ∀ q, InRange (fb m0) 248 q → q ≠ X.it := fun q hq ↦ hstk_it q (hpre.fb_scratch hq)
  have hfm : Mapped st.data.dmem (fb m0) 248 := fun i hi ↦ by
    rw [h.agree _ (hfr_it _ (EqTabSer.inRange_add hFnw hi))]; exact hmid.fb_mapped hpre i hi
  obtain ⟨hdi1, hsi1, hdx1, hsp1, hmem1, hkeep1⟩ := inlineFacts
  refine fr_then hp inlineLabel h.pc h.rsp hfm hFnw (fun _ ↦ 0) (Host.addrOf (k + 278)).toBitVec
    (by simp [AllOf, Stop.RetOk]) ⟨fun st1 h1 _ _ ↦ ?_, fun st1 h1 hk1 hu1 ↦ ?_, trivial⟩
  · -- No task: there is one.
    obtain ⟨-, ⟨hc, -⟩, -⟩ := h1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r15) (reg st.data .r15))
      (BitVec.ofNat 64 0) = true at hc
    have hr15 : reg st.data .r15 = BitVec.ofNat 64 y.tasks := h.r15
    rw [and64_self_apply, hr15, Trace.eq_apply (by omega) (by decide)] at hc
    exact absurd (of_decide_eq_true hc) (by omega)
  -- The trampoline's call.
  obtain ⟨hm1, -, hpc1, hret1⟩ := h1
  set M0 := st.data.dmem with hM0
  set M1 := st1.data.dmem with hM1
  have hrsp1 : rspOf st1.data = fb m0 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hsp1]
    exact Trace.add_ofInt_zero _
  have hs01 : SameOutside M0 M1 (InRange (fb m0) 8) := fun q hq ↦
    hu1 q (not_written_below (N := 8) rfl (by rw [hmem1]; decide) (by decide) (by rw [hfb]; omega) hq)
  have hdzit : dz.get? X.it = some 0 := by
    have := hdisp.pub.inTask.byte (i := 0) (by decide)
    rwa [BitVec.add_zero] at this
  have hitM1 : M1.get? X.it = some 1 := by
    rw [← h.itSet]
    exact hs01 _ fun hin ↦ hfr_it _ (by unfold InRange at hin ⊢; omega) rfl
  -- `M1` is `dz` but at `IN_TASK` and the return slot.
  have hag1 : ∀ q, q ≠ X.it → ¬ InRange (fb m0) 8 q → M1.get? q = dz.get? q := fun q hq hr ↦ by
    rw [hs01 q hr, h.agree q hq]
  have hagS : ∀ q, X.Shared linesc dz q → q ≠ X.it → M1.get? q = dz.get? q := fun q hs hq ↦
    hag1 q hq fun hin ↦ (hmid.stack hpre (hpre.fb_scratch (by unfold InRange at hin ⊢; omega))).2.2.1 hs
  set dz1 := clearIt X M1 with hdz1
  have hkdz1 : Kept dz dz1 := fun q hq ↦ by
    by_cases hqi : q = X.it
    · subst hqi; rw [clearIt_it]; rfl
    · rw [clearIt_ne hqi]
      by_cases hr : InRange (fb m0) 8 q
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hr
        exact hk1 _ (hfm j (by omega))
      · rw [hag1 q hqi hr]; exact hq
  have hsdz1 : SameOutside dz dz1 (InRange (fb m0) 192) := fun q hq ↦ by
    by_cases hqi : q = X.it
    · subst hqi; rw [clearIt_it, hdzit]
    · rw [clearIt_ne hqi, hag1 q hqi fun hin ↦ hq (by unfold InRange at hin ⊢; omega)]
  have hmid1 : Mid rt S σ X lines r m0 σc linesc { st1.data with dmem := dz1 } :=
    hmid.frame_writes hpre hkdz1 hsdz1
  have hit1 : (M1.get? X.it).isSome := by rw [hitM1]; rfl
  have hk1M : Kept dz1 M1 := fun q hq ↦ by
    by_cases hqi : q = X.it
    · subst hqi; exact hit1
    · rwa [clearIt_ne hqi] at hq
  have hso1M : SameOutside dz1 M1 (fun q ↦ q = X.it) := fun q hq ↦ (clearIt_ne hq).symm
  have hitOwn : ¬ σc.own X.it := (hmid1.disp.own _ hitS).1
  have hrtpre : RtPre rt Sc σc st1.data :=
    RtPre.of_same (m := { st1.data with dmem := dz1 }) (hmid1.rtPre hpre hrsp1 hT) rfl hk1M hso1M
      (fun p hp ↦ hp ▸ hitOwn) fun l hl i hi he ↦ hdisp.pub.itGot l hl i hi (by rw [he]; exact inRange_self _)
  have hrdi1 : reg st1.data .rdi = y.data := by
    show st1.data.regs.get64 .rdi = _
    rw [hm1.regs _ _ hdi1]
    rfl
  have hrsi1 : reg st1.data .rsi = 0#64 := hm1.regs _ _ hsi1
  have hrdx1 : reg st1.data .rdx = BitVec.ofNat 64 y.tasks := (hm1.regs _ _ hdx1).trans h.r15
  -- The trampoline's precondition.
  have hconst_it : ∀ q, InRange (addrOf fillConst) 32 q → q ≠ X.it := fun q hq he ↦
    (hdisp.apart _ (.inr (.inl (inRange_self _)))).2.2.2.2.2 (he ▸ hq)
  have hinv1 : FillInv y M1 := ProverX64V3Clmul.Mle.FillTab.FillInv.of_agree hinv (fun q hq ↦ hk1M q (hkdz1 q hq)) fun q hq ↦ by
    rcases hq with ⟨w, hw, hq⟩ | hq
    · have ⟨hfr, hs⟩ := layout_word_byte hpre hw hq
      refine hag1 q (hstk_it q hs) fun hin ↦ ?_
      rw [Runtime.inRange_iff (by rw [fb_off hpre (by omega)]; omega), fb_off hpre (by omega)] at hfr
      rw [Runtime.inRange_iff (by rw [hfb]; omega)] at hin
      omega
    · exact hagS q (.inr (.inr (.inr (.inr (.inr hq))))) (hconst_it q hq)
  have hcell : WordAt M1 X.cell 8 X.w0 := hdisp.pub.cellW.of_agree fun i hi ↦
    hagS _ (.inr (.inl (.inr (.inr (Runtime.inRange_add (by decide) hi))))) fun he ↦
      hdisp.pub.itCell (by rw [← he]; exact Runtime.inRange_add (by decide) hi)
  have htls1 : TlsScratch σc X.T X.tbs X.off linesc M1 :=
    ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside hmid1.disp.tls hk1M hso1M fun i hi q hq he ↦
      (hdisp.apart _ (.inr (.inl (inRange_self _)))).2.2.2.1 i hi (he ▸ hq)
  have hrsp16 : (rspOf st1.data).toNat % 16 = 8 := by
    have := hpre.rsp16
    rw [hrsp1, hfb]
    omega
  have hjob := ProverX64V3Clmul.Pool.FillEq.fillTrampoline_spec hpT hdk rt X.tbs X.off
    (S := Sc) (T := X.T) (by omega) y (addrOf vtLabel) X.cell (fun _ _ ↦ True)
  have hpreJ : ClaimPre Sc (fillJob y (addrOf vtLabel)) X.cell (FillInv y) (FillJ y) (fun _ _ ↦ True)
      ⟨0, (fillJob y (addrOf vtLabel)).tasks, X.w0⟩ st1.data :=
    ⟨hrdi1, by rw [hrsi1]; rfl, by
      rw [hrdx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl,
      hrtpre.1, hrsp16, fun p hp ↦ h.stack_not_J hpre hrsp1 hT hp, hcell, hinv1, trivial,
      hm1.df.trans h.df⟩
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1
  subst hpc1
  refine Eventually.bind (inline_spec hjob hdisp.pub.w0 htpos σc linesc d1
    ⟨hpreJ, heapPre_nil, ⟨hrtpre.2.1, hrtpre.2.2.1, hrtpre.2.2.2.2.1⟩, htls1,
      fun p hp ↦ hp.elim (fun hJ ↦ h.offRt hpre (.inl hJ))
        fun hs ↦ h.offRt hpre (.inr (hpre.callee_scratchRet hrsp1 hT hs))⟩) fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, hrsp2, hran, ⟨σ', lines', hstep⟩, hsv2, hdf2⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  -- After the claims.
  set M2 := st2.data.dmem with hM2
  set dz2 := clearIt X M2 with hdz2
  have hrdx0 : y.base = reg m0 .rdx := rfl
  have hk12 : Kept M1 M2 := hsv2.2
  have hitM2 : (M2.get? X.it).isSome := hk12 _ hit1
  -- The claims write only the output.
  have hso12 : SameOutside M1 M2
      (fun q ↦ (y.Out q ∨ scratch d1 Sc q) ∨ RtMem σc X.T linesc M1 q) := by
    classical
    obtain ⟨cs, d', -, hd', hso⟩ := hran
    subst hd'
    intro q hq
    rw [hso q fun h' ↦ hq (h'.elim (fun h ↦ .inl (.inr h)) .inr)]
    exact runClaims_get?_of (W := fillW y) (fun c d q hq ↦ by
        rw [get?_fillEff fieldMul hok, ite_eq_right_iff]; intro h; exact absurd h hq)
      (fun c hc ↦ hq (.inl (.inl hc.out))) _ _
  have hscr : ∀ {q : BitVec 64}, scratch d1 Sc q → scratchRet m0 S q ∧ q.toNat < (fb m0).toNat :=
    fun {q} hsc ↦ by
      have h1 : scratchRet d1 Sc q := by unfold scratch at hsc; unfold scratchRet; unfold InRange at *; omega
      refine ⟨hpre.callee_scratchRet hrsp1 hT h1, ?_⟩
      rw [scratch_iff (by rw [hrsp1, hfb]; omega), hrsp1] at hsc
      exact hsc.2
  -- The fixed shared bytes are kept.
  have hfixkeep : ∀ q, X.Fixed dz1 q → dz2.get? q = dz1.get? q := fun q hf ↦ by
    have hs : X.Shared linesc dz1 q := Disp.shared_iff.mpr (.inl hf)
    by_cases hqi : q = X.it
    · subst hqi; rw [clearIt_it, clearIt_it]
    rw [clearIt_ne hqi, clearIt_ne hqi]
    refine hso12 q fun h' ↦ ?_
    rcases h' with (hout | hsc) | hrm
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hout
      obtain ⟨h1, h2, h3⟩ := hpre.out.off hj
      exact hmid1.not_shared h1 h2 h3 hs
    · exact (hmid1.stack hpre (hscr hsc).1).2.2.1 hs
    · rcases hrm with ho | hn | hl
      · exact (hmid1.disp.own q hs).1 ho
      · exact KeccakGkr.not_isNone_of_isSome (hk1M _ (hmid1.disp.mapped q hs)) hn
      · obtain ⟨i, hi, hl⟩ := hl
        exact hmid1.disp.linesApart i hi q hl hf
  have hso2 : SameOutside M2 dz2 (fun q ↦ q = X.it) := fun q hq ↦ clearIt_ne hq
  have hk2 : Kept M2 dz2 := kept_clearIt
  have hdisp2 : DispAt X σ' lines' dz2 := by
    refine DispAt.of_step hmid1.disp (fun q hq ↦ hk2 q (hk12 q (hk1M q hq))) hfixkeep
      (fun q hf ho ↦ ?_)
      (ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside hstep.2.1 hk2 hso2
        fun i hi q hq he ↦ (hdisp.apart _ (.inr (.inl (inRange_self _)))).2.2.2.1 i hi (he ▸ hq))
      (fun i hi q hq ↦ ?_) (LiveApart.of_kept hstep.1.2.1 hk2)
      (GotSlots.of_sameOutside hstep.1.2.2 hso2 fun l hl i hi he ↦
        hdisp.pub.itGot l hl i hi (by rw [he]; exact inRange_self _))
    · have hs : X.Shared linesc dz1 q := Disp.shared_iff.mpr (.inl hf)
      rcases hstep.2.2.2.2 q ho with h' | h' | ⟨i, hi, hl⟩
      · exact (hmid1.disp.own q hs).1 h'
      · exact KeccakGkr.not_isNone_of_isSome (hk1M _ (hmid1.disp.mapped q hs)) h'
      · exact hmid1.disp.linesApart i hi q hl hf
    · rcases hstep.2.2.1 i hi q hq with h' | h' | h'
      · exact .inl h'
      · by_cases hqi : q = X.it
        · subst hqi; exact absurd h' (KeccakGkr.not_isNone_of_isSome hit1)
        · exact .inr (.inl (by rwa [clearIt_ne hqi]))
      · exact .inr (.inr h')
  have hmid2 : Mid rt S σ X lines r m0 σ' lines' { st2.data with dmem := dz2 } := by
    refine hmid1.of_rtStep hpre (mM := d1) (mM' := st2.data) rfl (fun q hq ↦ (clearIt_ne hq).symm)
      hk1M hstep hk12 hso12 (fun q hq ↦ ?_) rfl (fun q hq ↦ clearIt_ne hq) hk2 hdisp2
      (fun hT2 q hq ↦ (hfixkeep q (.inl ⟨hT2, .inr (.inl hq)⟩)).trans (hmid1.arr hT2 q hq))
    rcases hq with hout | hsc
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hout
      obtain ⟨h1, h2, h3⟩ := hpre.out.off hj
      refine ⟨.inr (.inl hout), gotApart_byte hpre.out.2.2.2.1 hpre.out.2.1 hj,
        hmid1.not_own h1 h2 h3, fun hin ↦ (hpre.out.byte hpre hj).2 (hpre.fb_scratch ?_)⟩
      simp only [hrdx0] at hin
      rw [Runtime.inRange_iff (by rw [fb_off hpre (by omega)]; omega), fb_off hpre (by omega)] at hin
      rw [Runtime.inRange_iff hFnw]
      omega
    · obtain ⟨hq0, hlt⟩ := hscr hsc
      obtain ⟨-, h2, -, h4⟩ := hmid1.stack hpre hq0
      have hsc0 : scratch m0 S q := by
        rw [hpre.scratchRet_iff] at hq0
        rw [scratch_iff (by omega)]
        rw [hfb] at hlt
        omega
      refine ⟨.inl hsc0, h4, h2, fun hin ↦ ?_⟩
      rw [Runtime.inRange_iff (by rw [fb_off hpre (by omega)]; omega), fb_off hpre (by omega)] at hin
      omega
  -- The frame's words from offset `48`: as in `dz`.
  have hframe2 : ∀ q, InRange (fb m0 + BitVec.ofNat 64 48) 144 q → dz2.get? q = dz.get? q := by
    intro q hq
    rw [Runtime.inRange_iff (by rw [fb_off hpre (by omega)]; omega), fb_off hpre (by omega)] at hq
    have hfr : InRange (fb m0) 248 q := by rw [Runtime.inRange_iff hFnw]; omega
    have hq0 := hpre.fb_scratch hfr
    have hqi := hfr_it q hfr
    obtain ⟨hmq, hoq, hsq, -⟩ := hmid1.stack hpre hq0
    rw [clearIt_ne hqi, hso12 q fun h' ↦ ?_, hag1 q hqi fun hin ↦ by
      rw [Runtime.inRange_iff (by rw [hfb]; omega)] at hin; omega]
    rcases h' with (hout | hsc) | hrm
    · obtain ⟨j, hj, he⟩ := eq_add_of_inRange hout
      have he' : q = reg m0 .rdx + BitVec.ofNat 64 j := he
      exact (hpre.out.byte hpre hj).2 (he' ▸ hq0)
    · have := (hscr hsc).2; omega
    · rcases hrm with h1 | h1 | h1
      · exact hoq h1
      · exact KeccakGkr.not_isNone_of_isSome (hk1M _ hmq) h1
      · exact hsq (Disp.shared_iff.mpr (.inr h1))
  have hw2 : ∀ {o v : Nat}, 48 ≤ o → o + 8 ≤ 192 → WordAt dz (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt dz2 (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} h1 h2 hw ↦ hw.of_agree fun i hi ↦
    hframe2 _ (by
      rw [FillDbl.addr_ofNat_add, show o + i = 48 + (o - 48 + i) by omega, ← FillDbl.addr_ofNat_add]
      exact Runtime.inRange_add (by decide) (by omega))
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
  have htabM1 : ∀ {a : BitVec 64} {rr : List E}, Table σ m0 X σc linesc dz a rr →
      ∀ x < 2 ^ rr.length, EAt M1 (a + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight rr x) :=
    fun {a rr} ht x hx ↦ FillDbl.eAt_of_agree (ht.val x hx) fun t htt ↦ by
      rw [FillDbl.addr_ofNat_add]
      have hb := ht.born (24 * x + t) (by omega)
      refine hag1 _ (fun he ↦ ?_) fun hin ↦ hpre.born_not_stack hb (hpre.fb_scratch (by
        unfold InRange at hin ⊢; omega))
      have hs : X.Shared linesc dz (a + BitVec.ofNat 64 (24 * x + t)) := he ▸ hitS
      exact hmid.born_not_shared hpre hb (fun ⟨i, hi, hl⟩ ↦ ht.offLines i hi _ (by omega) hl) hs
  -- The output.
  have hval : ∀ x < 2 ^ r.length,
      EAt dz2 (reg m0 .rdx + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x) := by
    intro x hx
    have hw := ran_entry hok hran (j := x) hx fun i hi hX ↦ by
      have hj : 24 * x + i < 24 * 2 ^ r.length := by omega
      obtain ⟨h1, h2, h3⟩ := hpre.out.off hj
      rcases hX with hsc | hrm
      · exact (hpre.out.byte hpre hj).2 (hscr hsc).1
      · rcases hrm with h' | h' | h'
        · exact hmid1.not_own h1 h2 h3 h'
        · exact KeccakGkr.not_isNone_of_isSome (hk1M _ (hmid1.frame.1 _ h1)) h'
        · exact hmid1.not_shared h1 h2 h3 (Disp.shared_iff.mpr (.inr h'))
    rw [fillEntry_eq (y := y) (d := M1) (by have := h.n16; omega) rfl (htabM1 h.low)
      (htabM1 h.high) hx] at hw
    refine eAt_iff.mpr (hw.of_agree fun i hi ↦ ?_)
    have hj : 24 * x + i < 24 * 2 ^ r.length := by omega
    rw [FillDbl.addr_ofNat_add]
    exact clearIt_ne fun he ↦ (hpre.out.off hj).2.2 (he ▸ hitS)
  -- The tables' blocks.
  have hblock : ∀ {a : BitVec 64} {rr : List E} {n : Nat}, Table σ m0 X σc linesc dz a rr →
      n = 24 * 2 ^ rr.length → Block σ m0 X σ' lines' a n := fun {a rr n} ht hn ↦ by
    subst hn
    have hla := hmid1.frame.2.2.1
    refine ⟨by positivity, hstep.2.2.2.1 _ ht.live fun i hi he ↦
        ht.offLines i hi 0 (by positivity) (by rw [← he]; unfold InRange; simp),
      ht.born, fun i hi j hj hin ↦ ?_⟩
    rcases hstep.2.2.1 i hi _ hin with h' | h' | ⟨i', hi', h'⟩
    · exact hla.1 _ ht.live j hj h'
    · exact KeccakGkr.not_isNone_of_isSome (hk1M _ ((hla.2.2 _ ht.live).1 j hj)) h'
    · exact ht.offLines i' hi' j hj h'
  have hrbx : reg st2.data .rbx = X.it :=
    (hsv2.1 .rbx rfl).trans ((reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep1 (by simp)).trans h.rbx)
  exact tail_spec hp hfree hpre {
    pc := hpc2.trans hret1
    rsp := by rw [hrsp2, hrsp1]
    df := hdf2
    rbx := hrbx
    agree := fun q hq ↦ (clearIt_ne hq).symm
    itMapped := hitM2
    n16 := h.n16
    mid := hmid2
    val := hval
    lowCap := hw2 (by decide) (by decide) h.lowCap
    lowPtr := hw2 (by decide) (by decide) hlowPtr
    highCap := hw2 (by decide) (by decide) h.highCap
    highPtr := hw2 (by decide) (by decide) hhighPtr
    low := hblock h.low (by rw [hlen]; rfl)
    high := hblock h.high (by rw [hdl])
    distinct := h.distinct }

end

end ProverX64V3Clmul.Mle.FillTab
