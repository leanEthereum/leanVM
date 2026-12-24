module

public import ProverX64V3Clmul.Mle.FillTab.Step

/-!
# The dispatch's job from the frame

At the dispatch (`AtDisp`) the layout `layout m0 lo hi R r` meets the job's conditions (`FillOk`)
and invariant (`FillInv`); its bytes (`FillJ`) are the output, the two tables, the frame's words and
the trampoline's constant, none of them the callees' stack, all off the runtime's state (`OffRt`).
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff inRange_num)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add eq_add_of_inRange)

public section

/-- The invariant survives memory that keeps mapped memory and agrees on the words and the
constant. -/
theorem FillInv.of_agree [Kraken.Labels] {y : FillLayout} {d d' : DataMem} (h : FillInv y d)
    (hk : Kept d d')
    (hag : ∀ q, (∃ w ∈ y.words, InRange w.1 8 q) ∨ InRange (addrOf fillConst) 32 q →
      d'.get? q = d.get? q) : FillInv y d' :=
  ⟨fun w hw ↦ (h.words w hw).of_agree fun i hi ↦ hag _ (.inl ⟨w, hw, Runtime.inRange_add (by decide) hi⟩),
    h.ok, fun i hi ↦ hk _ (h.out_mapped i hi), fun i hi ↦ hk _ (h.high_mapped i hi),
    fun i hi ↦ hk _ (h.low_mapped i hi),
    h.const_word.of_agree fun i hi ↦ hag _ (.inr (Runtime.inRange_add (by decide) hi)),
    h.const_aligned, h.words_apart, h.const_apart, h.env_lt⟩

variable [Host] {k i : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData} {σc : RtState}
  {linesc : Nat → BitVec 64 × Nat} {lo hi : BitVec 64} {R : Nat} {dz : DataMem}
  {st : MachineState}

/-- The frame's offset `o`, as a number. -/
theorem fb_off (hpre : FillTabPre rt S Sc σ X lines r m0) {o : Nat} (ho : o < 248) :
    (fb m0 + BitVec.ofNat 64 o).toNat = (fb m0).toNat + o := by
  obtain ⟨hS, -, hR, hR8, hfb, -⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact toNat_add (by rw [hfb]; omega)

omit [Host] in
/-- A word of the layout is in the frame, from its offset `48` to `192`. -/
theorem layout_word_frame {w : BitVec 64 × Nat}
    (hw : w ∈ (layout m0 lo hi R r).words) :
    ∃ o, 48 ≤ o ∧ o + 8 ≤ 192 ∧ w.1 = fb m0 + BitVec.ofNat 64 o := by
  simp only [FillLayout.words, layout, List.mem_cons, List.not_mem_nil, or_false] at hw
  have e : ∀ o j : Nat, fb m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 j = fb m0 + BitVec.ofNat 64 (o + j) :=
    fun o j ↦ FillDbl.addr_ofNat_add _ _ _
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨72, by decide, by decide, rfl⟩
  · exact ⟨152, by decide, by decide, rfl⟩
  · exact ⟨160, by decide, by decide, e 152 8⟩
  · exact ⟨128, by decide, by decide, rfl⟩
  · exact ⟨136, by decide, by decide, e 128 8⟩
  · exact ⟨144, by decide, by decide, e 128 16⟩
  · exact ⟨120, by decide, by decide, rfl⟩
  · exact ⟨168, by decide, by decide, rfl⟩
  · exact ⟨176, by decide, by decide, e 168 8⟩
  · exact ⟨184, by decide, by decide, e 168 16⟩
  · exact ⟨112, by decide, by decide, rfl⟩
  · exact ⟨56, by decide, by decide, e 48 8⟩
  · exact ⟨64, by decide, by decide, e 48 16⟩
  · exact ⟨88, by decide, by decide, e 80 8⟩
  · exact ⟨96, by decide, by decide, e 80 16⟩

/-- A byte of a layout's word is a byte of the frame, from its offset `48` to `192`. -/
theorem layout_word_byte (hpre : FillTabPre rt S Sc σ X lines r m0) {w : BitVec 64 × Nat}
    (hw : w ∈ (layout m0 lo hi R r).words) {q : BitVec 64} (hq : InRange w.1 8 q) :
    InRange (fb m0 + BitVec.ofNat 64 48) 144 q ∧ scratchRet m0 S q := by
  obtain ⟨hS, -, hR, hR8, hfb, -⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨o, ho1, ho2, he⟩ := layout_word_frame hw
  rw [he, Runtime.inRange_iff (by rw [fb_off hpre (by omega)]; omega), fb_off hpre (by omega)] at hq
  refine ⟨?_, ?_⟩
  · rw [Runtime.inRange_iff (by rw [fb_off hpre (by omega)]; omega), fb_off hpre (by omega)]; omega
  · rw [hpre.scratchRet_iff]; omega

/-- **The layout's conditions.** -/
theorem AtDisp.fillOk (h : AtDisp i k rt S σ X lines r m0 σc linesc lo hi R dz st)
    (hpre : FillTabPre rt S Sc σ X lines r m0) : FillOk (layout m0 lo hi R r) := by
  have hla := h.mid.frame.2.2.1
  have hlen : (r.take 10).length = 10 := by simp; have := h.n16; omega
  have hdl : (r.drop 10).length = r.length - 10 := by simp
  have hlo := (hla.2.2 _ h.low.live).2.1
  have hhi := (hla.2.2 _ h.high.live).2.1
  rw [hlen] at hlo
  rw [hdl] at hhi
  refine ⟨?_, show 0 < 1024 by decide, show 1024 % 4 = 0 by decide, h.rows.1, hpre.out.2.1, hhi, hlo,
    fun p hp hr ↦ ?_⟩
  · show 2 ^ r.length = 2 ^ (r.length - 10) * 1024
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← pow_add]; congr 1; have := h.n16; omega
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    obtain ⟨h1, h2, -⟩ := hpre.out.off hj
    have hb : ∀ {a : BitVec 64} {rr : List E}, Table σ m0 X σc linesc dz a rr →
        ¬ InRange a (24 * 2 ^ rr.length) (reg m0 .rdx + BitVec.ofNat 64 j) := fun ht hin ↦ by
      obtain ⟨x, hx, he⟩ := eq_add_of_inRange hin
      rcases ht.born x hx with h' | h'
      · exact h2 (he ▸ h')
      · exact KeccakGkr.not_isNone_of_isSome h1 (he ▸ h')
    rcases hr with hr | hr
    · exact hb h.high (by rwa [hdl])
    · exact hb h.low (by rwa [hlen])

/-- **The job's invariant**, in the run's memory. -/
theorem AtDisp.fillInv (h : AtDisp i k rt S σ X lines r m0 σc linesc lo hi R dz st)
    (hpre : FillTabPre rt S Sc σ X lines r m0) : FillInv (layout m0 lo hi R r) dz := by
  obtain ⟨hS, -, hR, hR8, hfb, -⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hok := h.fillOk hpre
  have hmid := h.mid
  have hla := hmid.frame.2.2.1
  have hlen : (r.take 10).length = 10 := by simp; have := h.n16; omega
  have hdl : (r.drop 10).length = r.length - 10 := by simp
  have hout : ∀ q, (layout m0 lo hi R r).Out q → ¬ scratchRet m0 S q ∧ ¬ X.Shared lines m0.dmem q :=
    fun q hq ↦ by
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      exact ⟨(hpre.out.byte hpre hj).2, (hpre.out.off hj).2.2⟩
  refine ⟨h.words, hok, fun j hj ↦ hmid.frame.1 _ (hpre.out.1 j hj),
    by have := ((hla.2.2 _ h.high.live).1); rwa [hdl] at this,
    by have := ((hla.2.2 _ h.low.live).1); rwa [hlen] at this,
    hmid.disp.const.1, hmid.disp.const.2.1, fun w hw ↦ ⟨?_, fun j hj hj' ↦ ?_⟩, fun j hj hj' ↦ ?_, ?_⟩
  · obtain ⟨o, -, ho, he⟩ := layout_word_frame hw
    rw [he, fb_off hpre (by omega)]; omega
  · exact (hout _ hj').1 (layout_word_byte hpre hw (Runtime.inRange_add (by decide) hj)).2
  · have hs : X.Shared linesc dz (addrOf fillConst + BitVec.ofNat 64 j) :=
      .inr (.inr (.inr (.inr (.inr (Runtime.inRange_add (by decide) hj)))))
    obtain ⟨jj, hjj, he⟩ := eq_add_of_inRange hj'
    have ⟨h1, h2, h3⟩ := hpre.out.off hjj
    rw [he] at hs
    exact hmid.not_shared h1 h2 h3 hs
  · simp only [layout]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [fb_off hpre (by omega)]; omega)
      | (rw [FillDbl.addr_ofNat_add, fb_off hpre (by omega)]; omega)

/-- A byte not shared is in no scratch. -/
theorem not_inScratch {X : Disp} {ls : Nat → BitVec 64 × Nat} {d : DataMem} {q : BitVec 64}
    (h : ¬ X.Shared ls d q) : ∀ i < X.T, ¬ InScratch (scratchCell (X.tbs i) X.off) (ls i) q :=
  fun i hi hin ↦ h (Disp.shared_iff.mpr (hin.elim
    (fun hc ↦ .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, hc⟩)))))) fun hl ↦ .inr ⟨i, hi, hl⟩))

/-- **The job's bytes and the callees' stack are off the runtime's state.** -/
theorem AtDisp.offRt (h : AtDisp i k rt S σ X lines r m0 σc linesc lo hi R dz st)
    (hpre : FillTabPre rt S Sc σ X lines r m0) {q : BitVec 64}
    (hq : FillJ (layout m0 lo hi R r) q ∨ scratchRet m0 S q) :
    OffRt σc X.T X.tbs X.off linesc q := by
  have hmid := h.mid
  have hla := hmid.frame.2.2.1
  have hgs := hmid.frame.2.2.2.2.2
  have hlen : (r.take 10).length = 10 := by simp; have := h.n16; omega
  have hdl : (r.drop 10).length = r.length - 10 := by simp
  have hstack : ∀ q, scratchRet m0 S q → OffRt σc X.T X.tbs X.off linesc q := fun q hq ↦ by
    obtain ⟨-, h2, h3, h4⟩ := hmid.stack hpre hq
    exact ⟨h2, h4, not_inScratch h3⟩
  have htab : ∀ {a : BitVec 64} {rr : List E}, Table σ m0 X σc linesc dz a rr →
      ∀ q, InRange a (24 * 2 ^ rr.length) q → OffRt σc X.T X.tbs X.off linesc q := fun ht q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact ⟨hla.1 _ ht.live j hj, gotApart_byte (hgs.2.1 _ ht.live) (hla.2.2 _ ht.live).2.1 hj,
      not_inScratch (hmid.born_not_shared hpre (ht.born j hj) fun ⟨i', hi', hin⟩ ↦
        ht.offLines i' hi' j hj hin)⟩
  rcases hq with ((hq | hq | ⟨w, hw, hq⟩ | hq) | hq)
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    obtain ⟨h1, h2, h3⟩ := hpre.out.off hj
    exact ⟨hmid.not_own h1 h2 h3, gotApart_byte hpre.out.2.2.2.1 hpre.out.2.1 hj,
      not_inScratch (hmid.not_shared h1 h2 h3)⟩
  · rcases hq with hq | hq
    · exact htab h.high q (by rwa [hdl])
    · exact htab h.low q (by rwa [hlen])
  · exact hstack q (layout_word_byte hpre hw hq).2
  · have hs : X.Shared linesc dz q := .inr (.inr (.inr (.inr (.inr hq))))
    obtain ⟨h1, h2⟩ := hmid.disp.own q hs
    refine ⟨h1, h2, fun i' hi' hin ↦ hin.elim (fun hc ↦ ?_) fun hl ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      exact hmid.disp.constCell i' hi' j hj hc
    · exact hmid.disp.linesApart i' hi' q hl (.inr (.inr (.inr (.inr (.inr (.inr hq))))))
  · exact hstack q hq

/-- **The callees' stack holds none of the job's bytes.** -/
theorem AtDisp.stack_not_J (h : AtDisp i k rt S σ X lines r m0 σc linesc lo hi R dz st)
    (hpre : FillTabPre rt S Sc σ X lines r m0) {m : MachineData} (hrsp : rspOf m = fb m0)
    {T : Nat} (hT : T + levelBytes ≤ S) {q : BitVec 64} (hq : scratchRet m T q) :
    ¬ FillJ (layout m0 lo hi R r) q := by
  obtain ⟨hS, -, hR, hR8, hfb, -⟩ := hpre.geo
  unfold levelBytes at hS hT
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hq0 := hpre.callee_scratchRet hrsp hT hq
  have hlt : q.toNat < (fb m0).toNat + 8 := by
    rw [KeccakGkr.scratchRet_iff (by rw [hrsp, hfb]; omega) (by rw [hrsp, hfb]; omega), hrsp] at hq
    exact hq.2
  have hlen : (r.take 10).length = 10 := by simp; have := h.n16; omega
  have hdl : (r.drop 10).length = r.length - 10 := by simp
  have htab : ∀ {a : BitVec 64} {rr : List E}, Table σ m0 X σc linesc dz a rr →
      ¬ InRange a (24 * 2 ^ rr.length) q := fun ht hin ↦ by
    obtain ⟨j, hj, he⟩ := eq_add_of_inRange hin
    exact hpre.born_not_stack (he ▸ ht.born j hj) hq0
  rintro (hJ | hJ | ⟨w, hw, hJ⟩ | hJ)
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hJ
    exact (hpre.out.byte hpre hj).2 hq0
  · rcases hJ with hJ | hJ
    · exact htab h.high (by rwa [hdl])
    · exact htab h.low (by rwa [hlen])
  · have := (layout_word_byte hpre hw hJ).1
    rw [Runtime.inRange_iff (by rw [fb_off hpre (by omega)]; omega), fb_off hpre (by omega)] at this
    omega
  · exact (h.mid.stack hpre hq0).2.2.1 (.inr (.inr (.inr (.inr (.inr hJ)))))

end

end ProverX64V3Clmul.Mle.FillTab
