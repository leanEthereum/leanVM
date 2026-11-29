module

public import X86.Pilot.LiftSteps2d
public import X86.Pilot.LiftWalksO

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): the `out` update

`out[c0 + j] ^= weight` at directive 297 (`oStep`: `wO c0`, one walk of the family `o_ok` decides, `c0` the run's
slice in `out` and `j` the walk's variable 0): `out` one absolute index further in ring `i` (`out_upd`, from the
walk's writes by `oW_eval`); then the run's next element, the next run, the next ring or the copy-out.
-/

namespace X86.Pilot.LiftSteps2e

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1e
  X86.Pilot.LiftSteps2 X86.Pilot.LiftSteps2b

@[expose] public section

/-- `x > y` as numbers. -/
theorem gtE [Labels] {E : Env} {x y : Sym} {a b : Nat} (hx : x.eval E = BitVec.ofNat 64 a)
    (hy : y.eval E = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))).eval E = decide (b < a) := by
  simp only [SBool.eval, hx, hy, ultN ha hb, eqN ha hb]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem itT {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by simp [h]

theorem itF {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by simp [h]

section
variable [Host]

/-- `out` one absolute index `t` further in ring `i`: the element at `t` gets ring `i`'s weight. -/
theorem out_upd {m : MachineData} {h i t c0 j : Nat} {d d' : DataMem} (hO : OutW m d (ringTo m h i t))
    (ht : 64 * h + (c0 + j) = t) (hlo : loN m h i ≤ t) (hhi : t < hiN m h i)
    (hupd : ∀ x < 64, ∀ w < 2, fwd m d' (736 + 16 * x + 8 * w) = if x = c0 + j then
      fwd m d (736 + 16 * x + 8 * w) ^^^ ringT m i (t - rOff m i) w else fwd m d (736 + 16 * x + 8 * w)) :
    OutW m d' (ringTo m h i (t + 1)) := by
  intro x hx w hw
  rw [hupd x hx w hw, ringTo_step, hO x hx w hw]
  by_cases hxe : x = c0 + j
  · subst hxe
    rw [itT rfl, itT ht, ringC_in hlo hhi]
  · rw [itF hxe, itF (show ¬(64 * h + x = t) by omega), xz]

omit [Host] in
/-- The update's writes, element by element. -/
theorem upd_of [Labels] {m : MachineData} {st st' : MachineState} {S : SState} {c0 j : Nat} {f : Nat → BitVec 64}
    (hm' : Match (Env.ofMachine st.data [(G m, 2816)] (fun _ => BitVec.ofNat 64 j) 0) S st'.data)
    (hwf : (Env.ofMachine st.data [(G m, 2816)] (fun _ => BitVec.ofNat 64 j) 0).WF)
    (hww : writesWithin S [(0, 736 + 16 * c0, 1760)] = true) (hrg : S.regions = [2816])
    (hall : (List.range (64 - c0)).all (fun i => loadSym S.mem 0 (736 + 16 * (c0 + i)) 8 == oW c0 i 0 &&
      loadSym S.mem 0 (744 + 16 * (c0 + i)) 8 == oW c0 i 1) = true) (hj : j < 64 - c0)
    (hmG : Mapped st.data.dmem (G m) 2816)
    (hreg : ∀ w < 2, (Env.ofMachine st.data [(G m, 2816)] (fun _ => BitVec.ofNat 64 j) 0).regs
      (if w = 0 then .rax else .rcx) = f w) :
    ∀ x < 64, ∀ w < 2, fwd m st'.data.dmem (736 + 16 * x + 8 * w) = if x = c0 + j then
      fwd m st.data.dmem (736 + 16 * x + 8 * w) ^^^ f w else fwd m st.data.dmem (736 + 16 * x + 8 * w) := by
  intro x hx w hw
  rcases Nat.lt_or_ge x c0 with hxc | hxc
  · rw [walk_one hm' hwf hww rfl (o := 736 + 16 * x + 8 * w) (by omega) (by decide) (.inl (by omega)) (by omega),
      itF (show ¬x = c0 + j by omega)]
  · obtain ⟨i, rfl⟩ : ∃ i, x = c0 + i := ⟨x - c0, by omega⟩
    have hv : (Env.ofMachine st.data [(G m, 2816)] (fun _ => BitVec.ofNat 64 j) 0).vars 0 = BitVec.ofNat 64 j := rfl
    have hl := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hall i (List.mem_range.mpr
      (by omega)))).1
    have hl1 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hall i (List.mem_range.mpr
      (by omega)))).2
    have ew : fwd m st'.data.dmem (736 + 16 * (c0 + i) + 8 * w) = (oW c0 i w).eval
        (Env.ofMachine st.data [(G m, 2816)] (fun _ => BitVec.ofNat 64 j) 0) := by
      unfold fwd
      rw [hm'.word hwf (r := 0) (sz := 2816) (by rw [hrg]; rfl) rfl (o := 736 + 16 * (c0 + i) + 8 * w)
        (by omega)]
      rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
      · rw [Nat.mul_zero, Nat.add_zero, hl]
      · rw [show 736 + 16 * (c0 + i) + 8 * 1 = 744 + 16 * (c0 + i) by omega, hl1]
    rw [ew, oW_eval hv hj (show i < 64 by omega)]
    have eL : ∀ i' o, i' < 64 - c0 → o < 2 → (oL c0 i' o).eval
        (Env.ofMachine st.data [(G m, 2816)] (fun _ => BitVec.ofNat 64 j) 0) =
        fwd m st.data.dmem (736 + 16 * (c0 + i') + 8 * o) := fun i' o h1 h2 => ldG rfl hmG (by omega)
    by_cases hij : i = j
    · subst hij
      rw [itT rfl, itT rfl, eL i w (by omega) hw, hreg w hw]
    · rw [itF hij, itF (show ¬c0 + i = c0 + j by omega), eL i w (by omega) hw]

/-- **The `out` update** of the run's element `j`: the next element, the next run, the next ring, or the copy-out. -/
theorem oStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h i done j : Nat}
    (st : MachineState) (hO : AtO k m h i done j st) :
    Eventually (step1 Host.exe) (fun st' => AtJ k m h i done (j + 1) st' ∨ AtD k m h i (done + runN m h i done) st' ∨
      AtR k m h (i + 1) st' ∨ AtE k m h st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hO.base
  have hb := hO.blk
  have hk := hB.cf.kept
  have hrf := hO.rf
  have hjw := hO.jw
  have hi := hrf.lt
  have hne := hrf.ne
  have hdl := hjw.dl
  have hjl := hjw.jl
  have hrunL : runN m h i done ≤ lenN m h i - done := Nat.min_le_right _ _
  have hsl := start_len hne
  have hrE := hpre.rEnd i hi
  have hlo64 : 64 * h ≤ loN m h i := Nat.le_max_left _ _
  have hhi64 : hiN m h i ≤ 64 * h + 64 := Nat.min_le_left _ _
  have hlh : loN m h i + lenN m h i = hiN m h i := by unfold lenN; omega
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = loN m h i - 64 * h + done := ⟨_, rfl⟩
  have hcj : c0 + j < 64 := by omega
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => BitVec.ofNat 64 j) 0
  have hwf : E.WF := envG hpre hk _ _
  have hmG := (mapG0 hpre hk).1
  have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have hm : Match E (SO c0) st.data := by
    have h0 : Match E (init [2816] [(.rsp, .ptr 0 32), (.r15, .bin .shl .W64 (.var 0) (.lit 4)),
        (.r14, .ptr 0 (736 + 16 * c0))]) st.data := by
      refine match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, ?_, ?_, trivial⟩ trivial trivial
        trivial
      · exact hO.r15.trans (by
          show BitVec.ofNat 64 (16 * j) = BinOp.apply .shl .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 4)
          rw [shl4N])
      · exact hjw.r14.trans (by rw [hc0]; exact (eval_ptr rfl _).symm)
    refine (h0.withBound (x := .var 0) (B := 64 - c0) ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
    show (BitVec.ofNat 64 j).toNat < 64 - c0
    rw [BitVec.toNat_ofNat]
    omega
  -- The exits' tests.
  have hrun64 : runN m h i done < 2 ^ 64 := by omega
  have eJ : cJ.eval E = decide (j + 1 < runN m h i done) := by
    show CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 1)) (E.regs .r13) = _
    rw [show E.regs .rbx = _ from hjw.rbx, show E.regs .r13 = _ from hjw.r13, addN,
      ultN (show j + 1 < 2 ^ 64 by omega) hrun64]
  have eD : cD.eval E = decide (done + runN m h i done < lenN m h i) :=
    gtE ((hL0 176 (by decide)).trans hrf.w176) ((hL0 64 (by decide)).trans hjw.w64) (by omega) (by omega)
  have hcr := cond_ring hpre (E := E) hi (x := .load 0 88 8) ((hL0 88 (by decide)).trans hrf.w88)
    ((hL0 112 (by decide)).trans hrf.rw.w112)
  -- The `out` after the update.
  have hupd : ∀ (S : SState) (st' : MachineState), Match E S st'.data → oWr c0 ⟨[], S, .at 0⟩ = true →
      OutW m st'.data.dmem (ringTo m h i (loN m h i + done + j + 1)) ∧ SameOutside st.data.dmem st'.data.dmem (LW m) ∧
        (∀ o ∈ rfW ++ jwW, fwd m st'.data.dmem o = fwd m st.data.dmem o) ∧ Base m st' ∧ Blk m h st' ∧
        st'.data.regs.get64 .rbx = BitVec.ofNat 64 (j + 1) ∧
        st'.data.regs.get64 .r12 = st.data.regs.get64 .r12 ∧ st'.data.regs.get64 .r13 = st.data.regs.get64 .r13 := by
    intro S st' hm' hw
    unfold oWr at hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨⟨⟨⟨⟨hsp, hbx⟩, hkp⟩, hall⟩, hww⟩, hrg⟩ := hw
    have hww' : writesWithin S [(0, 736 + 16 * c0, 1760)] = true := hww
    have hf := walk_lw hm' hwf hww' rfl (by simp [lwOk] <;> omega)
    have ht : 64 * h + (c0 + j) = loN m h i + done + j := by omega
    have hrx : ∀ w < 2, E.regs (if w = 0 then .rax else .rcx) =
        ringT m i (loN m h i + done + j - rOff m i) w := fun w hw => by
      rw [show loN m h i + done + j - rOff m i = startN m h i + done + j by
        have := lo_start (m := m) (h := h) (i := i) (done + j); omega]
      rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
      · exact hO.rax
      · exact hO.rcx
    refine ⟨out_upd hO.out ht (by omega) (by omega)
      (upd_of hm' hwf hww' hrg hall (by omega) hmG hrx), hf, ?_, ?_, blk_keep hpre hb hf fun p h => lw_T hpre h, ?_,
      kp_reg hm' hkp .r12 (by simp), kp_reg hm' hkp .r13 (by simp)⟩
    · intro o ho
      have h1 : o + 8 ≤ 736 := by
        simp only [rfW, jwW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        omega
      exact walk_one hm' hwf hww' rfl (by omega) (by decide) (.inl (by omega)) (by omega)
    · exact base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32))
        (kp_reg hm' hkp .rbp (by simp)) hm'.df (hm'.kept hwf)
    · rw [hm'.regs .rbx _ hbx]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
      rw [hjw.rbx, addN]
  have hv := o_ok c0 (by omega)
  unfold oOk at hv
  split at hv
  · rename_i l0 l1 l2 l3 hlf
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0, hc0'⟩, h014⟩, hs1⟩, hc1⟩, hs2⟩, hc2⟩, hs3⟩, hc3⟩, ⟨⟨⟨hax1, h81⟩, h91⟩, h141⟩,
      ⟨⟨⟨hax2, h82⟩, h92⟩, h142⟩, ⟨⟨⟨hax3, h83⟩, h93⟩, h143⟩⟩, hdx2, hdx3⟩, hw0, hw1, hw2, hw3⟩ := hv
    have wr : ∀ lf : Leaf, oWr c0 lf = true → oWr c0 ⟨[], lf.S, .at 0⟩ = true := fun lf h => h
    refine walk_cases hp hlf hwf (fun lf hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · rw [hs0]; trivial
      · rw [hs1]; trivial
      · rw [hs2]; trivial
      · rw [hs3]; trivial) hO.pc hm fun lf hl st' ⟨hm', hc, hpc'⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · -- The run's next element.
      rw [hs0] at hpc'
      rw [hc0'] at hc
      have hn : j + 1 < runN m h i done := by
        have := eJ.symm.trans hc.1
        simpa using this
      obtain ⟨hout, -, hkeep, hbase, hblk, hbx, h12, h13⟩ := hupd _ st' hm' (wr _ hw0)
      refine .done _ (.inl ⟨hpc', ⟨hdl, hn, hbx, h13.trans hjw.r13, ?_, (hkeep 64 (by simp [jwW])).trans hjw.w64,
        (hkeep 192 (by simp [jwW])).trans hjw.w192, (hkeep 288 (by simp [jwW])).trans hjw.w288,
        (hkeep 320 (by simp [jwW])).trans hjw.w320⟩,
        rf_keep hrf (fun o ho => hkeep o (List.mem_append_left _ ho)) h12, ?_, hblk, hbase⟩)
      · exact (hm'.regs .r14 _ h014).trans (by rw [hc0]; exact eval_ptr rfl _)
      · rw [show loN m h i + done + (j + 1) = loN m h i + done + j + 1 by omega]
        exact hout
    · -- The next run.
      rw [hs1] at hpc'
      rw [hc1] at hc
      have hd := eD.symm.trans hc.1
      have hj1 : ¬j + 1 < runN m h i done := by
        have := eJ.symm.trans hc.2.1
        simpa using this
      simp only [decide_eq_true_eq] at hd
      obtain ⟨hout, -, hkeep, hbase, hblk, -, h12, -⟩ := hupd _ st' hm' (wr _ hw1)
      have hrf' := rf_keep hrf (fun o ho => hkeep o (List.mem_append_left _ ho)) h12
      refine .done _ (.inr (.inl ⟨hpc', hd, ?_, ?_, ?_, hrf', ?_, hblk, hbase⟩))
      · rw [hm'.regs .rax _ hax1, hL0 64 (by decide), hjw.w64]
      · rw [hm'.regs .r8 _ h81, hL0 176 (by decide), hrf.w176]
      · rw [hm'.regs .r9 _ h91, hL0 168 (by decide), hrf.w168]
      · rw [show loN m h i + (done + runN m h i done) = loN m h i + done + j + 1 by omega]
        exact hout
    · -- The next ring.
      rw [hs2] at hpc'
      rw [hc2] at hc
      have hn := (hcr _ hc.1).mp rfl
      have hd := eD.symm.trans hc.2.1
      have hj1 : ¬j + 1 < runN m h i done := by
        have := eJ.symm.trans hc.2.2.1
        simpa using this
      simp only [decide_eq_false_iff_not] at hd
      obtain ⟨hout, -, hkeep, hbase, hblk, -, -, -⟩ := hupd _ st' hm' (wr _ hw2)
      have hend : loN m h i + done + j + 1 = hiN m h i := by omega
      refine .done _ (.inr (.inr (.inl ⟨hpc', hn, ?_, ?_, ⟨(hkeep 40 (by simp [rfW])).trans hrf.rw.w40,
        (hkeep 80 (by simp [rfW])).trans hrf.rw.w80, (hkeep 112 (by simp [rfW])).trans hrf.rw.w112,
        (hkeep 120 (by simp [rfW])).trans hrf.rw.w120⟩, fun x hx w hw => ?_, hblk, hbase⟩)))
      · rw [hm'.regs .rdx _ hdx2]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 88) ((Sym.load 0 88 8).eval E) = _
        rw [hL0 88 (by decide), hrf.w88, ring_add]
      · rw [hm'.regs .r14 _ h142, hL0 40 (by decide), hrf.rw.w40]
      · rw [hout x hx w hw, hend, ringTo_hi m h i hx]
    · -- The copy-out.
      rw [hs3] at hpc'
      rw [hc3] at hc
      have hn : i + 1 = ringsN m := by
        have := hcr _ hc.1
        simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at this
        omega
      have hd := eD.symm.trans hc.2.1
      have hj1 : ¬j + 1 < runN m h i done := by
        have := eJ.symm.trans hc.2.2.1
        simpa using this
      simp only [decide_eq_false_iff_not] at hd
      obtain ⟨hout, -, hkeep, hbase, hblk, -, -, -⟩ := hupd _ st' hm' (wr _ hw3)
      have hend : loN m h i + done + j + 1 = hiN m h i := by omega
      refine .done _ (.inr (.inr (.inr ⟨hpc', ?_, (hkeep 40 (by simp [rfW])).trans hrf.rw.w40, fun x hx w hw => ?_,
        hblk, hbase⟩)))
      · rw [hm'.regs .r14 _ h143, hL0 40 (by decide), hrf.rw.w40]
      · unfold liftW
        rw [hout x hx w hw, hend, ringTo_hi m h i hx, hn]
  · exact absurd hv (by decide)

end

end

end X86.Pilot.LiftSteps2e
