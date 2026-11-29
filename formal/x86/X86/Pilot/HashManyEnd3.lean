module

public import X86.Pilot.HashManyEnd2

/-!
# Pilot: `hash_many_from_state_uninit`, a remaining digest and the epilogue

A remaining input's digest copied to its slot (`wQ2`, the slot a region of its own at the frame's word 16); to the next
remaining input or the epilogue (`q2step`). The epilogue pops the saves and returns (`xstep`).
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit

@[expose] public section

section
variable [Host]

/-- The digest's copy's environment: the frame, the pushes, digest `i`'s slot. -/
def ED (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(G m, 2112), (SA m, 56), (outOf m + BitVec.ofNat 64 (32 * i), 32)] (fun _ => 0) 0

theorem eD_nat {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < nOf m) :
    (outOf m + BitVec.ofNat 64 (32 * i)).toNat = (outOf m).toNat + 32 * i := by
  have P := pn hpre
  have := P.o1; have := P.ol
  exact toNat_add_ofNat _ _ (by omega)

theorem ed_wf {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hQ : Q349 k m i st) :
    (ED m st.data i).WF := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hlt := hQ.lt
  have hk := hQ.rc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have o1 := P.o1; have oT := P.oT; have ol := P.ol; have t1 := P.t1
  have eO := eD_nat hpre hlt
  obtain ⟨hmO, hnO⟩ := part_ok (b := outOf m + BitVec.ofNat 64 (32 * i)) (n := 32) hpre.oMap hpre.oNw hk
    (by omega) (by omega)
  simp only [ED]
  env_wf

theorem ed_match {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hQ : Q349 k m i st) :
    Match (ED m st.data i) SD st.data := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  obtain ⟨hmG, -⟩ := mapG hpre hQ.rc.cf.kept (n := 2112) (by decide)
  have hz0 : BitVec.ofInt 64 0 = 0#64 := by decide
  have h0 : Match (ED m st.data i) (init [2112, 56, 32] [(.rsp, .ptr 0 1024)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hQ.rc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩
      trivial trivial trivial
  refine (h0.withAlias (x := .load 0 1040 8) (r := 2) (o := 0) ?_).withAlign (r := 0) (k := 5) (by align_omega)
  show (ED m st.data i).load 0 1040 8 = _
  rw [ED, load_eq (r := 0) rfl hmG (by decide), hQ.w16,
    Env.base_eq (b := outOf m + BitVec.ofNat 64 (32 * i)) (n := 32) rfl, hz0, BitVec.add_zero]

/-- What the digest's copy gives, whichever way it leaves. -/
theorem q2rc {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st st' : MachineState} (hQ : Q349 k m i st)
    (hm' : Match (ED m st.data i) wQ2.S0 st'.data) : RC m (i + 1) st' := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hc := hQ.rc
  have hlt := hQ.lt
  have hk := hc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  have o1 := P.o1; have oT := P.oT; have ol := P.ol; have t1 := P.t1
  have eO := eD_nat hpre hlt
  have hnO : NoWrap (outOf m + BitVec.ofNat 64 (32 * i)) 32 := by unfold NoWrap; omega
  have hwf := ed_wf hpre hQ
  ok_split wQ2_ok with hsp hcx hsi hkp hdg hww hr
  have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m + BitVec.ofNat 64 (32 * i)) 32) := by
    have h := hm'.sameOutside_range hwf hww (r := 2) (sz := 32) (lo := 0) (hi := 32) rfl hnO (by decide)
    simpa only [BitVec.add_zero, Nat.sub_zero, ED, Env.ofMachine_mem0] using h
  have c0 : CallFrame m (G m) (rs m ++ [(1056, stOf m)]) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hc.rw.words p) fun hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact hc.w32, hc.cf.df, hc.cf.kept⟩
  have c1 := c0.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  refine ⟨by have := hc.ge; omega, hc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap),
    ⟨fun p hp => c1.words p (List.mem_append_left _ hp), c1.df, c1.kept⟩,
    (hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024), (hkq .rbp (by simp)).trans hc.rbp,
    (hkq .r12 (by simp)).trans hc.r12, c1.word_at (by simp), fun i' hi' j hj => ?_, ?_⟩
  · by_cases hii : i' < i
    · rw [hf.word fun t ht hin => ?_]
      · exact hc.done i' hii j hj
      · rw [← add_ofNat_add, inRange_iff (by omega), eO, toNat_add_ofNat _ _ (by omega)] at hin
        omega
    · have he : i' = i := by omega
      subst he
      rw [add_ofNat_add, hm'.word hwf (r := 2) (sz := 32) (b := outOf m + BitVec.ofNat 64 (32 * i')) (o := 8 * j)
        (by rw [hr]; rfl) rfl (by omega), beq_iff_eq.mp (List.all_eq_true.mp hdg j (List.mem_range.mpr hj))]
      show (ED m st.data i').load 0 (1312 + 8 * j) 8 = _
      rw [ED, load_eq (r := 0) (off := 1312 + 8 * j) rfl hmG (by omega)]
      exact hQ.dg j hj
  · refine (hc.frame.trans hf).mono fun p h => ?_
    rcases h with (h | h) | h
    · exact .inl (h.mono (by omega))
    · exact .inr h
    · left
      rw [inRange_iff (by omega)]
      rw [inRange_iff (by omega), eO] at h
      omega

/-- **A remaining input's digest copied**: to the next remaining input, or to the epilogue. -/
theorem q2step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hQ : Q349 k m i st) :
    Eventually (step1 Host.exe) (fun st' => Q324 k m (i + 1) st' ∨ X356 k m st') st := by
  have P := pn hpre
  have hc := hQ.rc
  have hlt := hQ.lt
  obtain ⟨hmG, -⟩ := mapG hpre hc.cf.kept (n := 2112) (by decide)
  have olt := P.olt; have ol := P.ol
  have h1048 : (ED m st.data i).load 0 1048 8 = BitVec.ofNat 64 (i + 1) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans hQ.w24
  have h1104 : (ED m st.data i).load 0 1104 8 = BitVec.ofNat 64 (nOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hc.rw.word_at (by simp [rs]))
  have h1112 : (ED m st.data i).load 0 1112 8 = m.regs.get64 .rsi :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hc.rw.word_at (by simp [rs]))
  have hcond : (SBool.cmp .ult .W64 (.load 0 1048 8) (.load 0 1104 8)).eval (ED m st.data i) =
      decide (i + 1 < nOf m) := by
    show CmpOp.apply .ult .W64 ((ED m st.data i).load 0 1048 8) ((ED m st.data i).load 0 1104 8) = _
    rw [h1048, h1104, ultN (by omega) (by omega)]
  ok_split wQ2_ok with hsp hcx hsi hkp hdg hww hr
  refine walk_then hp wQ2 (ed_wf hpre hQ) (by walk_ret) hQ.pc (ed_match hpre hQ)
    ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hc1 : (SBool.cmp .ult .W64 (.load 0 1048 8) (.load 0 1104 8)).eval (ED m st.data i) = true := hc'.1
    rw [hcond] at hc1
    have hl : i + 1 < nOf m := of_decide_eq_true hc1
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    refine ⟨hpc', q2rc hpre hQ hm', hl, (hm'.regs .rcx _ hcx).trans h1048, (hm'.regs .rsi _ hsi).trans h1112,
      (hkq .r15 (by simp)).trans (hQ.r15.trans (by rw [Nat.mul_add, Nat.mul_one])),
      (hkq .rbx (by simp)).trans (hQ.rbx.trans (congrArg _ (by omega))), (hkq .r13 (by simp)).trans hQ.r13,
      (hkq .r14 (by simp)).trans (hQ.r14.trans (by rw [show nOf m - (i + 1) + 1 = nOf m - i by omega]))⟩
  · have hc1 : (SBool.cmp .ult .W64 (.load 0 1048 8) (.load 0 1104 8)).eval (ED m st.data i) = false := hc'.1
    rw [hcond] at hc1
    have hl : i + 1 = nOf m := by have := of_decide_eq_false hc1; omega
    have h := q2rc hpre hQ hm'
    refine ⟨hpc', h.cf, (hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hkp .rbp (by simp)))).trans hc.rbp,
      ?_, ?_⟩
    · rw [← hl]; exact h.done
    · rw [← hl]; exact h.frame

/-- **The epilogue**: the saves popped, the return. -/
theorem xstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : X356 k m st) : Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨hmS, hnS⟩ := mapSA hpre hX.cf.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with hsp hpo hmem
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  refine ⟨exit_ret rfl hmS (by decide) (hX.cf.word_at (by simp [ws])) hpc',
    exit_rsp hm' rfl hsp (by rw [← sa_add m, BitVec.add_assoc]; rfl),
    hd ▸ hX.done, hd ▸ hX.frame, exit_saved hm' rfl hmS hpo (fun p hp => ?_)
      (fun q hq hn => (hn (by cases q <;> simp_all [calleeSaved])).elim), hd ▸ hX.cf.kept,
    hm'.df.trans (hX.cf.df.trans rfl)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩

end

end

end X86.Pilot.HashMany
