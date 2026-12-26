module

public import ProverX64V3Clmul.Mle.EvalPar.Claims
public import ProverX64V3Clmul.Pool.MleEvalPar.Job
public meta import ProverX64V3Clmul.Mle.EvalPar.Exec

/-!
# `mle_eval_par`'s inline path (x86-64)

With fewer than two rows or threads (`AtGo 333`), the dispatcher calls the trampoline itself on the
rows `[0, rows)` (`inline_spec` under `mle_jobSpec_live`), then the combine and the tail
(`claims_done`, `tail_spec`): `inline_path`.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area Born Gf clearIt)
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add eq_add_of_inRange)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Field.MultilinearMleEvalPar (code)

public section

variable [Host] {k i : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {σc : RtState}
  {linesc : Nat → BitVec 64 × Nat} {pt : List E} {table : List K} {p hi sl : BitVec 64}
  {dz : DataMem} {st : MachineState}

/-- **The callees' stack holds none of the job's bytes.** -/
theorem AtGo.stack_not_J (h : AtGo i k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st)
    (he : Ent rt S Sc σ X lines m0 table pt) (hj : EntJ S σ X lines m0) (hb0 : Base rt S Sc σ X lines m0)
    {m : MachineData} (hrsp : rspOf m = fb m0) {T : Nat} (hT : T + 304 ≤ S) {q : BitVec 64}
    (hq : scratchRet m T q) : ¬ MleJ (mleY m0 pt table.length p hi sl X.T) X.cell q := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  have hq0 := (hb0.callee_scratchRet hrsp hT hq).1
  have hlt : q.toNat < (fb m0).toNat + 8 := by
    rw [KeccakGkr.scratchRet_iff (by rw [hrsp, h5]; omega) (by rw [hrsp, h5]; omega), hrsp] at hq
    exact hq.2
  have hFnw := hb0.fb_noWrap
  unfold NoWrap at hFnw
  have harea : ∀ {a : BitVec 64} {n : Nat}, FillTab.AreaRo S σ X lines m0 a n → ¬ InRange a n q := fun ha hin ↦ by
    obtain ⟨j, hj', he'⟩ := eq_add_of_inRange hin
    exact ha.2.2.1 j hj' (he' ▸ hq0)
  have hblk : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → ¬ InRange a n q := fun hb hin ↦ by
    obtain ⟨j, hj', he'⟩ := eq_add_of_inRange hin
    exact hb0.gf_not_stack (he' ▸ hb.gf j hj') hq0
  have hframe : ∀ {o : Nat}, 72 ≤ o → o + 8 ≤ 312 → ¬ InRange (fb m0 + BitVec.ofNat 64 o) 8 q := fun ho1 ho2 hin ↦ by
    rw [Runtime.inRange_iff (by rw [fb_off hb0 (by omega)]; omega), fb_off hb0 (by omega)] at hin
    omega
  unfold MleJ
  rintro ((hJ | hJ | ⟨w, hw, hJ⟩ | hJ | hJ | hJ | hJ))
  · exact hblk h.slots hJ
  · rcases hJ with hJ | hJ | hJ
    · exact hblk h.high hJ
    · exact hblk h.low hJ
    · exact harea he.tbA.ro hJ
  · obtain ⟨o, ho1, ho2, he'⟩ := mleY_word_frame hw
    rw [he'] at hJ
    exact hframe ho1 (by omega) hJ
  · have : InRange (fb m0 + BitVec.ofNat 64 72) 8 q := by
      unfold InRange at hJ ⊢; simp only [mleY] at hJ; omega
    exact hframe (o := 72) (by decide) (by decide) this
  · exact harea hj.cA hJ
  · exact harea hj.wtA hJ
  · exact (h.mid.stack hb0 hq0).2.2.1 (.inr (.inl (.inr (.inr hJ))))

/-- **The inline path**: the trampoline on `[0, rows)`, the combine and the tail. -/
theorem inline_path (hp : Placed code k) {kt kE St : Nat}
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpE : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kE)
    (htlsT : TlsGetAddrSpec rt St X.tb) (hpltT : PltJmp "__tls_get_addr") (hSt : St + 152 ≤ Sc)
    (h24 : 24 ≤ St) (hfree : FreeSpec rt Sc) (hb0 : Base rt S Sc σ X lines m0)
    (he : Ent rt S Sc σ X lines m0 table pt) (hj : EntJ S σ X lines m0)
    (h : AtGo 333 k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st) :
    Eventually (step1 Host.exe) (TailGoal rt S σ X lines table pt m0) st := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hFnw := hb0.fb_noWrap
  have hfbW : (fb m0).toNat + 312 ≤ 2 ^ 64 := hFnw
  have hTc : Sc + 304 ≤ S := by omega
  have hmid := h.mid
  have hdisp := hmid.disp
  set y := mleY m0 pt table.length p hi sl X.T with hy
  have hok : MleOk y := h.mleOk he
  have hinv : MleInv y dz := h.mleInv he hj hb0
  have hitS : ∀ {ls : Nat → BitVec 64 × Nat} {d : DataMem}, X.Shared ls d X.it :=
    .inr (.inl (.inr (.inl (FillTab.inRange_self _))))
  have hstk_it : ∀ q, scratchRet m0 S q → q ≠ X.it := fun q hq he' ↦
    (hmid.stack hb0 hq).2.2.1 (he' ▸ hitS)
  have hfr_it : ∀ q, InRange (fb m0) 312 q → q ≠ X.it := fun q hq ↦ hstk_it q (hb0.fb_scratch hq)
  have hfm : Mapped st.data.dmem (fb m0) 312 := fun i hi' ↦ by
    rw [h.agree _ (hfr_it _ (FillTab.inRange_add_of_lt hi'))]; exact hmid.fb_mapped hb0 i hi'
  have hrowsP : 0 < y.rows := by
    show 0 < table.length / 2 ^ lvOf pt
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he.len_ne) (Nat.dvd_of_mod_eq_zero he.dvd))
      (Nat.two_pow_pos _)
  have hrows64 : y.rows < 2 ^ 64 := by
    have := (reg m0 .rdx).isLt
    rw [he.len] at this
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this
  obtain ⟨hdi1, hsi1, hdx1, hsp1, hmem1, hkeep1⟩ := inlineFacts
  refine fr_then hp wInline h.pc h.rsp hfm hFnw (fun _ ↦ 0) (Host.addrOf (k + 340)).toBitVec
    (by simp [AllOf, Stop.RetOk]) ⟨fun st1 h1' _ _ ↦ ?_, fun st1 h1' hk1 hu1 ↦ ?_, trivial⟩
  · -- No row: there is one.
    obtain ⟨-, ⟨hc, -⟩, -⟩ := h1'
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r12) (reg st.data .r12))
      (BitVec.ofNat 64 0) = true at hc
    rw [FillTab.and64_self_apply, h.r12] at hc
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at hc
    have h0 := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show table.length / 2 ^ lvOf pt < 2 ^ 64 from hrows64)] at h0
    exact absurd (by simpa using h0) (show table.length / 2 ^ lvOf pt ≠ 0 from Nat.pos_iff_ne_zero.mp hrowsP)
  -- The trampoline's call.
  obtain ⟨hm1, -, hpc1, hret1⟩ := h1'
  have hrsp1 : rspOf st1.data = fb m0 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hsp1]
    exact Trace.add_ofInt_zero _
  have hs01 : SameOutside st.data.dmem st1.data.dmem (InRange (fb m0) 8) := fun q hq ↦
    hu1 q (not_written_below (N := 8) rfl (by rw [hmem1]; decide) (by decide) hfbW hq)
  have hdzit : dz.get? X.it = some 0 := by
    have := hdisp.pub.inTask.byte (i := 0) (by decide)
    rwa [BitVec.add_zero] at this
  have hitM1 : st1.data.dmem.get? X.it = some 1 := by
    rw [← h.itSet]
    exact hs01 _ fun hin ↦ hfr_it _ (by unfold InRange at hin ⊢; omega) rfl
  -- `st1`'s memory is `dz` but at `IN_TASK` and the return slot.
  have hag1 : ∀ q, q ≠ X.it → ¬ InRange (fb m0) 8 q → st1.data.dmem.get? q = dz.get? q := fun q hq hr ↦ by
    rw [hs01 q hr, h.agree q hq]
  set dz1 := clearIt X st1.data.dmem with hdz1
  have hkdz1 : Kept dz dz1 := fun q hq ↦ by
    by_cases hqi : q = X.it
    · subst hqi; rw [FillTab.clearIt_it]; rfl
    · rw [FillTab.clearIt_ne hqi]
      by_cases hr : InRange (fb m0) 8 q
      · obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hr
        exact hk1 _ (hfm j (by omega))
      · rw [hag1 q hqi hr]; exact hq
  have hsdz1 : SameOutside dz dz1 (InRange (fb m0) 256) := fun q hq ↦ by
    by_cases hqi : q = X.it
    · subst hqi; rw [FillTab.clearIt_it, hdzit]
    · rw [FillTab.clearIt_ne hqi, hag1 q hqi fun hin ↦ hq (by unfold InRange at hin ⊢; omega)]
  have hmid1 : Mid rt S σ X lines m0 σc linesc { st1.data with dmem := dz1 } :=
    hmid.frame_writes hb0 hkdz1 hsdz1
  have hit1 : (st1.data.dmem.get? X.it).isSome := by rw [hitM1]; rfl
  have hk1M : Kept dz1 st1.data.dmem := fun q hq ↦ by
    by_cases hqi : q = X.it
    · subst hqi; exact hit1
    · rwa [FillTab.clearIt_ne hqi] at hq
  have hkd1 : Kept dz st1.data.dmem := fun q hq ↦ hk1M q (hkdz1 q hq)
  have hso1M : SameOutside dz1 st1.data.dmem (fun q ↦ q = X.it) := fun q hq ↦ (FillTab.clearIt_ne hq).symm
  have hitOwn : ¬ σc.own X.it := (hmid1.disp.own _ hitS).1
  have hrtpre : RtPre rt Sc σc st1.data :=
    RtPre.of_same (m := { st1.data with dmem := dz1 }) (hmid1.rtPre hb0 hrsp1 hTc) rfl hk1M hso1M
      (fun p hp ↦ hp ▸ hitOwn) fun l hl i hi he' ↦
        hdisp.pub.itGot l hl i hi (by rw [he']; exact FillTab.inRange_self _)
  have hrdi1 : reg st1.data .rdi = y.data := by
    show st1.data.regs.get64 .rdi = _
    rw [hm1.regs _ _ hdi1]
    rfl
  have hrsi1 : reg st1.data .rsi = 0#64 := hm1.regs _ _ hsi1
  have hrdx1 : reg st1.data .rdx = BitVec.ofNat 64 y.rows := (hm1.regs _ _ hdx1).trans h.r12
  -- The trampoline's precondition.
  have hnf : ∀ q, ¬ scratchRet m0 S q → ¬ InRange (fb m0) 8 q := fun q hs hin ↦
    hs (hb0.fb_scratch (by unfold InRange at hin ⊢; omega))
  have hareaAg : ∀ {a : BitVec 64} {n : Nat}, FillTab.AreaRo S σ X lines m0 a n → ∀ q, InRange a n q →
      st1.data.dmem.get? q = dz.get? q := fun ha q hq ↦ by
    obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hq
    obtain ⟨o1, o2, o3⟩ := FillTab.AreaRo.off ha hj'
    exact hag1 _ (fun he' ↦ hmid.not_W o1 o2 o3 (he' ▸ .inr (.inl (FillTab.inRange_self _))))
      (hnf _ (ha.2.2.1 j hj'))
  have hfrw : ∀ {o : Nat} {q : BitVec 64}, 8 ≤ o → o + 8 ≤ 312 → InRange (fb m0 + BitVec.ofNat 64 o) 8 q →
      st1.data.dmem.get? q = dz.get? q := fun {o q} ho1 ho2 hq ↦ by
    rw [Runtime.inRange_iff (by rw [fb_off hb0 (by omega)]; omega), fb_off hb0 (by omega)] at hq
    refine hag1 q (hfr_it q (by rw [Runtime.inRange_iff hFnw]; omega)) fun hin ↦ ?_
    rw [Runtime.inRange_iff (by omega)] at hin
    omega
  have hinv1 : MleInv y st1.data.dmem := hinv.of_agree hkd1 fun q hq ↦ by
    rcases hq with ⟨w, hw, hq⟩ | hq | hq | hq
    · obtain ⟨o, ho1, ho2, he'⟩ := mleY_word_frame hw
      rw [he'] at hq
      exact hfrw (by omega) (by omega) hq
    · refine hfrw (o := 72) (by decide) (by decide) ?_
      unfold InRange at hq ⊢; simp only [hy, mleY] at hq; omega
    · exact hareaAg hj.cA q hq
    · exact hareaAg hj.wtA q hq
  have hcell1 : WordAt st1.data.dmem X.cell 8 X.w0 := hdisp.pub.cellW.of_agree fun i hi' ↦ by
    have hin : InRange X.cell 8 (X.cell + BitVec.ofNat 64 i) := FillTab.inRange_add_of_lt hi'
    have hs : X.Shared linesc dz (X.cell + BitVec.ofNat 64 i) := .inr (.inl (.inr (.inr hin)))
    exact hag1 _ (fun he' ↦ hdisp.pub.itCell (he' ▸ hin)) fun hr ↦
      (hmid.stack hb0 (hb0.fb_scratch (by unfold InRange at hr ⊢; omega))).2.2.1 hs
  have htls1 : TlsScratch σc X.T X.tbs X.off linesc st1.data.dmem :=
    FillTab.TlsScratch.of_sameOutside hmid1.disp.tls hk1M hso1M fun i hi q hq he' ↦
      (hdisp.apart _ (.inr (.inl (FillTab.inRange_self _)))).2.2.2.1 i hi (he' ▸ hq)
  have hrsp16 : (rspOf st1.data).toNat % 16 = 8 := by
    have := he.rsp16
    rw [hrsp1, h5]
    omega
  have hcellS : ∀ i < 8, ¬ y.Slots (X.cell + BitVec.ofNat 64 i) := fun i hi' hsl ↦ by
    obtain ⟨j, hj', he'⟩ := eq_add_of_inRange hsl
    exact hmid.gf_not_shared hb0 (h.slots.gf j hj') (fun ⟨i', hi'', hl⟩ ↦ h.slots.offLines i' hi'' j hj' hl)
      (he' ▸ .inr (.inl (.inr (.inr (FillTab.inRange_add_of_lt hi')))))
  have hjob := ProverX64V3Clmul.Pool.MleEvalPar.mle_jobSpec_live (S := Sc) (y := y) (vt := addrOf vtLabel)
    (tbs := X.tbs) (off := X.off) hpT htlsT hpltT hj.cellE hj.cellNW hcellS hSt hpE h24 rfl
  have hpreJ : ClaimPre Sc (mleJob y (addrOf vtLabel)) X.cell (MleInv y) (MleJ y X.cell) (fun _ _ ↦ True)
      ⟨0, (mleJob y (addrOf vtLabel)).tasks, X.w0⟩ st1.data :=
    ⟨hrdi1, by rw [hrsi1]; rfl, by
      rw [hrdx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrows64]; rfl,
      hrtpre.1, hrsp16, fun q hq ↦ h.stack_not_J he hj hb0 hrsp1 hTc hq, hcell1, hinv1, trivial,
      hm1.df.trans h.df⟩
  have hoff : ∀ q, MleJ y X.cell q ∨ scratchRet st1.data Sc q → OffRt σc X.T X.tbs X.off linesc q :=
    fun q hq ↦ hq.elim (fun hJ ↦ h.offRt he hj hb0 (.inl hJ))
      fun hs ↦ h.offRt he hj hb0 (.inr (hb0.callee_scratchRet hrsp1 hTc hs).1)
  -- The registers the claims keep.
  have hkeep : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep1 hr
  have hr14 := (hkeep .r14 (by simp)).trans h.r14
  have hrbx := (hkeep .rbx (by simp)).trans h.rbx
  have hr13 := (hkeep .r13 (by simp)).trans h.r13
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1 hret1 hrsp1 hr14 hrbx hr13
  subst hpc1
  refine Eventually.bind (inline_spec hjob hdisp.pub.w0 hrowsP σc linesc hdisp.cellsGot d1
    ⟨hpreJ, heapPre_nil, ⟨hrtpre.2.1, hrtpre.2.2.1, hrtpre.2.2.2.2.1⟩, htls1, hoff⟩) fun st2 h2' ↦ ?_
  rcases h2' with ⟨hpc2, hrsp2, hran, ⟨σ', lines', hstep, hnew⟩, hsv2, hdf2, hhk2⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  -- The claims write only the slots, the callee's stack and the runtime's memory.
  have hscr : ∀ {q : BitVec 64}, scratch d1 Sc q → scratch m0 S q ∧ q.toNat < (fb m0).toNat := fun {q} hsc ↦ by
    have hq0 := hb0.callee_scratchRet hrsp1 hTc (FillTab.scratchRet_of_scratch hsc)
    rw [scratch_iff (by rw [hrsp1, h5]; omega), hrsp1] at hsc
    exact ⟨hq0.2 (by omega), hsc.2⟩
  have hso12 : SameOutside d1.dmem st2.data.dmem
      (fun q ↦ (y.Slots q ∨ scratch d1 Sc q) ∨ RtMem σc X.T linesc d1.dmem q) := by
    classical
    obtain ⟨cs, d', -, hd', hso⟩ := id hran
    subst hd'
    intro q hq
    rw [hso q fun h' ↦ hq (h'.elim (fun h ↦ .inl (.inr h)) .inr)]
    exact runClaims_get?_of (W := fun _ ↦ y.Slots) (fun c d q hq ↦ by
        rw [get?_mleEff, ite_eq_right_iff]; intro h; exact absurd (slot_in hok h.1.2.2 h.2) hq)
      (fun c hc ↦ hq (.inl (.inl hc))) _ _
  -- The pool is untouched.
  have hpag : ∀ (_ : 2 ≤ X.T) q, PoolMem X.p X.wp X.T dz q ∨ Statics q → st2.data.dmem.get? q = dz.get? q := fun hT q hq ↦ by
    have hf : X.Fixed dz q := hq.elim (fun h ↦ .inl ⟨hT, h⟩) fun h ↦ .inr (.inr (.inl (.inl h)))
    have hs : X.Shared linesc dz q := Disp.shared_iff.mpr (.inl hf)
    have hqi : q ≠ X.it := fun he' ↦ by
      subst he'
      exact hq.elim (hdisp.pool hT).itApart hdisp.pub.itStatics
    have hnf' : ¬ InRange (fb m0) 8 q := fun hin ↦
      (hmid.stack hb0 (hb0.fb_scratch (by unfold InRange at hin ⊢; omega))).2.2.1 hs
    rw [hso12 q fun h' ↦ ?_, hag1 q hqi hnf']
    rcases h' with (hsl | hsc) | hrm
    · obtain ⟨j, hj', he'⟩ := eq_add_of_inRange hsl
      exact hmid.gf_not_shared hb0 (h.slots.gf j hj')
        (fun ⟨i', hi', hl⟩ ↦ h.slots.offLines i' hi' j hj' hl) (he' ▸ hs)
    · exact (hmid.stack hb0 (FillTab.scratchRet_of_scratch (hscr hsc).1)).2.2.1 hs
    · rcases hrm with ho | hn | ⟨j, hj', hl⟩
      · exact (hdisp.own q hs).1 ho
      · exact KeccakGkr.not_isNone_of_isSome (hkd1 _ (hdisp.mapped q hs)) hn
      · exact hdisp.linesApart j hj' q hl hf
  have hpool : 2 ≤ X.T → PoolPre X.p X.wp X.T X.it X.cell σc st2.data.dmem := fun hT ↦
    (hdisp.pool hT).of_agree hT (d' := st2.data.dmem) (σ' := σc) (hpag hT) (hdisp.pool hT).own
  have hsi : 2 ≤ X.T → CallSince X.T X.p X.wp [] σc linesc dz σc linesc st2.data.dmem := fun hT ↦
    .write_off (fun q hn hq ↦ hsv2.2 q (fun h ↦ hn (.inl (h.imp_right (·.imp_left (KeccakGkr.isNone_of_kept hkd1))))) (hkd1 q hq)) (PoolAt.array (hdisp.pool hT).pool).2 fun q hq ↦ hpag hT q (.inl
      (hq.elim (fun h ↦ ⟨hT, .inl (BarFix.sub h (show poolWorkers + 8 ≤ poolBytes by decide)
        (show poolBytes ≤ 2 ^ 32 by decide))⟩) fun h ↦ ⟨hT, .inr (.inl h)⟩))
  have hB : ∀ q, InRange (fb m0) 8 q → (scratch m0 S q ∧ q.toNat < (fb m0).toNat + 64) ∨
      X.PoolW dz q := fun q hq ↦ by
    refine .inl ⟨hb0.fb_scratch' (by unfold InRange at hq ⊢; omega), ?_⟩
    rw [Runtime.inRange_iff (by omega)] at hq
    omega
  have hK : ∀ q, (scratch d1 Sc q ∨ RtMem σc X.T linesc d1.dmem q) →
      (scratch m0 S q ∧ q.toNat < (fb m0).toNat) ∨ X.PoolW dz q ∨
        RtMem σc X.T linesc d1.dmem q := fun q hq ↦
    hq.elim (fun hsc ↦ .inl (hscr hsc)) fun h' ↦ .inr (.inr h')
  have hdone := claims_done hb0 he h (B := InRange (fb m0) 8) hB (d1 := d1) (d2 := st2.data) hag1 hkd1 hK
    hran hstep hnew hsv2.2 hhk2 (st2 := st2) (fun _ _ _ ↦ rfl) (fun _ h ↦ h) hpool hsi (hpc2.trans hret1)
    (by rw [hrsp2, hrsp1]) hdf2 ((hsv2.1 .r14 rfl).trans hr14) ((hsv2.1 .rbx rfl).trans hrbx)
    ((hsv2.1 .r13 rfl).trans hr13)
  exact tail_spec hp hfree hb0 he.rsp16 hdone

end

end ProverX64V3Clmul.Mle.EvalPar
