module

public import ProverX64V3Clmul.Mle.FillTab.Claims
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

/-! ## The inline path -/

public section

variable [Host] {k kt : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}

/-- **The inline path**: the trampoline on `[0, n)`, then the tail. -/
theorem inline_path (hp : Placed code k)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kt)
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
    · exact hagS q (.inr (.inr (.inr (.inr (.inr (.inl hq)))))) (hconst_it q hq)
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
  have hjob := ProverX64V3Clmul.Pool.FillEq.fillTrampoline_live hpT rt X.tbs X.off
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
  refine Eventually.bind (inline_spec hjob hdisp.pub.w0 htpos σc linesc hdisp.cellsGot d1
    ⟨hpreJ, heapPre_nil, ⟨hrtpre.2.1, hrtpre.2.2.1, hrtpre.2.2.2.2.1⟩, htls1,
      fun p hp ↦ hp.elim (fun hJ ↦ h.offRt hpre (.inl hJ))
        fun hs ↦ h.offRt hpre (.inr (hpre.callee_scratchRet hrsp1 hT hs))⟩) fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, hrsp2, hran, ⟨σ', lines', hstep, hnew⟩, hsv2, hdf2, hhk2⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  -- After the claims.
  set M2 := st2.data.dmem with hM2
  have hk1 : Kept dz M1 := fun q hq ↦ hk1M q (hkdz1 q hq)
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
  have hscr : ∀ {q : BitVec 64}, scratch d1 Sc q → scratch m0 S q ∧ q.toNat < (fb m0).toNat :=
    fun {q} hsc ↦ by
      have h1 : scratchRet d1 Sc q := by unfold scratch at hsc; unfold scratchRet; unfold InRange at *; omega
      have hq0 := hpre.callee_scratchRet hrsp1 hT h1
      rw [scratch_iff (by rw [hrsp1, hfb]; omega), hrsp1] at hsc
      rw [hpre.scratchRet_iff] at hq0
      refine ⟨?_, hsc.2⟩
      rw [scratch_iff (by omega)]
      rw [hfb] at hsc
      omega
  -- The return slot is the stack's.
  have hslot : ∀ q, InRange (fb m0) 8 q → scratch m0 S q ∧ q.toNat < (fb m0).toNat + 32 :=
    fun q hq ↦ by
      have hq0 := hpre.fb_scratch (q := q) (by unfold InRange at hq ⊢; omega)
      rw [Runtime.inRange_iff (by rw [hfb]; omega)] at hq
      rw [hpre.scratchRet_iff] at hq0
      refine ⟨?_, by omega⟩
      rw [scratch_iff (by omega)]
      rw [hfb] at hq
      omega
  -- The pool is untouched.
  have hpag : ∀ (_ : 2 ≤ X.T) q, PoolMem X.p X.wp X.T dz q ∨ Statics q → M2.get? q = dz.get? q := fun hT q hq ↦ by
    have hf : X.Fixed dz q := hq.elim (fun h ↦ .inl ⟨hT, h⟩) fun h ↦ .inr (.inr (.inl (.inl h)))
    have hs : X.Shared linesc dz q := Disp.shared_iff.mpr (.inl hf)
    have hqi : q ≠ X.it := fun he ↦ by
      subst he
      exact hq.elim (hdisp.pool hT).itApart hdisp.pub.itStatics
    have hnf : ¬ InRange (fb m0) 8 q := fun hin ↦
      (hmid.stack hpre (hpre.fb_scratch (by unfold InRange at hin ⊢; omega))).2.2.1 hs
    rw [hso12 q fun h' ↦ ?_, hag1 q hqi hnf]
    rcases h' with (hout | hsc) | hrm
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hout
      obtain ⟨h1, h2, h3⟩ := hpre.out.off hj
      exact hmid.not_shared h1 h2 h3 hs
    · exact (hmid.stack hpre (Trace.scratchRet_of_scratch (hscr hsc).1)).2.2.1 hs
    · rcases hrm with ho | hn | ⟨j, hj, hl⟩
      · exact (hdisp.own q hs).1 ho
      · exact KeccakGkr.not_isNone_of_isSome (hk1 _ (hdisp.mapped q hs)) hn
      · exact hdisp.linesApart j hj q hl hf
  have hpool : 2 ≤ X.T → PoolPre X.p X.wp X.T X.it X.cell σc M2 := fun hT ↦
    (hdisp.pool hT).of_agree hT (d' := M2) (σ' := σc) (hpag hT) (hdisp.pool hT).own
  have hsi : 2 ≤ X.T → CallSince X.T X.p X.wp [] σc linesc dz σc linesc M2 := fun hT ↦
    .write_off (fun q hn hq ↦ hsv2.2 q (fun h ↦ hn (.inl (h.imp_right (·.imp_left (KeccakGkr.isNone_of_kept hk1))))) (hk1 q hq)) (PoolAt.array (hdisp.pool hT).pool).2 fun q hq ↦ hpag hT q (.inl
      (hq.elim (fun h ↦ ⟨hT, .inl (BarFix.sub h (show poolWorkers + 8 ≤ poolBytes by decide)
        (show poolBytes ≤ 2 ^ 32 by decide))⟩) fun h ↦ ⟨hT, .inr (.inl h)⟩))
  have hrbx : reg st2.data .rbx = X.it :=
    (hsv2.1 .rbx rfl).trans ((reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep1 (by simp)).trans h.rbx)
  exact claims_tail hp hfree hpre h (B := InRange (fb m0) 8) (d1 := d1) (d2 := st2.data)
    (fun q hq ↦ .inl (hslot q hq)) hag1 hk1
    (fun q hq ↦ hq.elim (fun hsc ↦ .inl (hscr hsc)) fun h' ↦ .inr (.inr h')) hran hstep hnew hsv2.2 hhk2
    (fun _ _ _ ↦ rfl) (fun _ h ↦ h) hpool hsi (hpc2.trans hret1) (by rw [hrsp2, hrsp1]) hdf2 hrbx

end

end ProverX64V3Clmul.Mle.FillTab
