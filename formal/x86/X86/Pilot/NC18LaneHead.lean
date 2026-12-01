module

public import X86.Pilot.NC18OutConts

/-!
# `build_leaves`' pool task: a lane's head

`laneStep`: lane `j` of row `r`; past `len` its slot `ONE` (to lane `j + 1`, or for lane 7 the row out), else the
second search started (or its last step for one formula).
-/

namespace X86.Pilot.NC18LaneHead

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Pilot.NC18After X86.Pilot.NC18Lane X86.Pilot.NC18RowOut X86.Pilot.NC18LaneStep
open X86.Pilot.NC18LaneSrch X86.Pilot.NC18OutConts X86.Cfg

@[expose] public section

variable [XHostV]

/-- A frame offset as a number. -/
theorem bo {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o : Nat} (ho : o < 360) :
    (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := by
  have hb := (mapB hpre hk).2
  unfold NoWrap at hb
  exact toNat_add_ofNat _ _ (by omega)

/-- A slot of a lane before `j` outside lane `j`'s. -/
theorem slot_out {m : MachineData} (hpre : Pre m) {l j c i : Nat} (hl : l < j) (hj : j < 8) (hc : c < 2) (hi : i < 8) :
    ¬InRange (B m + BitVec.ofNat 64 (176 + 16 * j)) (192 + 16 * j - (176 + 16 * j))
      (B m + BitVec.ofNat 64 (176 + 16 * l + 8 * c) + BitVec.ofNat 64 i) := by
  have hb := (mapB hpre (Kept.refl _)).2
  unfold NoWrap at hb
  rw [← add_ofNat_add, inRange_iff (by rw [bo hpre (Kept.refl _) (by omega)]; omega), bo hpre (Kept.refl _) (by omega),
    bo hpre (Kept.refl _) (by omega)]
  omega

/-- The lane head's match. -/
theorem matchL {k : Nat} {m : MachineData} (hpre : Pre m) {r j : Nat} {st : MachineState} (hL : Lane k m r j st) :
    Match (EL m r st.data) (SL j) st.data := by
  have hfx := hL.fx
  have hk := hfx.cf.kept
  have h0 : Match (EL m r st.data) (init [360, 8, 24, 8, 128] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r13, .ptr 3 0),
      (.r15, .lit j)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm,
      hfx.rbx.trans (ptr0 rfl).symm, hfx.r13.trans (ptr0 rfl).symm, hL.r15, trivial⟩ trivial trivial trivial
  refine (h0.withAlias ?_).withAlias ?_
  · show (EL m r st.data).load 1 0 8 = (EL m r st.data).base 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := hdrP m) (n := 24) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
      load_eq (r := 1) rfl (hpre.aMap.of_kept hk) (by decide), BitVec.add_zero]
    exact atW hpre (Nat.le_of_lt hfx.lt) hfx.fr
  · rw [Env.base_eq (b := rowP m r) (n := 128) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    refine rowE ?_ hfx.r14
    rw [load_eq (r := 0) rfl (mapB hpre hk).1 (by decide)]
    exact hfx.cf.word_at (by simp [ws])

/-- **A lane's head**: past `len` its slot `ONE` (to the next lane, or the row out), else the search. -/
theorem laneStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r j : Nat} (st : MachineState)
    (hL : Lane k m r j st) :
    Eventually (stepX) (fun st' => Lane k m r (j + 1) st' ∨ (Ret m st' ∨ Row k m (r + 1) st') ∨
      Srch2 k m r j 0 (nF m) st' ∨ Last2 k m r j st') st := by
  have hfx := hL.fx
  have hk := hfx.cf.kept
  have h1 := hfx.ge
  have h2 := hfx.lt
  obtain ⟨bM, bW⟩ := mapB hpre hk
  obtain ⟨rM, rNw, -, -⟩ := mapRow hpre hk h1 h2
  have hwf : (EL m r st.data).WF := Env.wf_of ⟨⟨bM, bW⟩, ⟨hpre.aMap.of_kept hk, hpre.aNw⟩,
    ⟨hpre.hMap.of_kept hk, hpre.hNw⟩, ⟨hpre.lMap.of_kept hk, hpre.lNw⟩, ⟨rM, rNw⟩, trivial⟩ (sepL hpre h1 h2)
  have hm := matchL hpre hL
  have hv := lvals hpre hL
  have hks : ∀ (S : SState) (st' : MachineState), Match (EL m r st.data) S st'.data →
      regsAre S (keptL.take 4).tail = true →
      reg st'.data .rbx = atP m ∧ reg st'.data .r12 = ncolsW m ∧ reg st'.data .r13 = lenP m := by
    intro S st' hm' h
    simp only [keptL, List.take, List.tail, regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      beq_iff_eq] at h
    exact ⟨(hm'.regs .rbx _ h.1).trans (ptr0 rfl), (hm'.regs .r12 _ h.2.1).trans hfx.r12,
      (hm'.regs .r13 _ h.2.2).trans (ptr0 rfl)⟩
  rcases Nat.lt_or_ge j 7 with hj | hj
  · obtain ⟨l0, l1, l2, l3, hw, hn, hs⟩ := wL_lt hj
    obtain ⟨c1, c2, c3⟩ := srchConts hpre hL hwf hs
      (R := fun st' => Lane k m r (j + 1) st' ∨ (Ret m st' ∨ Row k m (r + 1) st') ∨ Srch2 k m r j 0 (nF m) st' ∨
        Last2 k m r j st') (fun _ h => .inr (.inr (.inr h))) (fun _ h => .inr (.inr (.inl h)))
    have hs' := hs
    unfold srch at hs'
    ok_split hs' with xc1 xc2 xc3 s1 xg1 xk1 xm1 s2 s3 xg3 xk3 xm3
    unfold nextOk at hn
    ok_split hn with a0 a1 a2 a3 a4 a5 a6
    refine walk_then hp hw hwf ⟨by simp only [a1, Stop.RetOk], by simp only [s1, Stop.RetOk],
      by simp only [s2, Stop.RetOk], by simp only [s3, Stop.RetOk],
      trivial⟩ hL.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), c1, c2, c3, trivial⟩
    rw [a0] at hc
    have q : (pastS j).eval (EL m r st.data) = true := hc.1
    rw [hv.past, decide_eq_true_eq] at q
    rw [a1] at hpc'
    simp only [regsAre, keptL, memIs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      beq_iff_eq] at a3 a4 a5
    obtain ⟨sp, r15'⟩ := a3
    obtain ⟨kbp, kbx, k12, k13, k14⟩ := a4
    obtain ⟨w0, w1⟩ := a5
    obtain ⟨hF, hf⟩ := Fix.walk0 hpre hfx hm' hwf rfl a6 (by omega) (by omega) (by omega)
      ((hm'.regs .rbx _ kbx).trans ((ptr0 rfl).trans hfx.rbx.symm)) (hm'.regs .r12 _ k12)
      ((hm'.regs .r13 _ k13).trans ((ptr0 rfl).trans hfx.r13.symm)) (hm'.regs .r14 _ k14)
      ((hm'.regs .rsp _ sp).trans ((eval_ptr rfl 8).trans hfx.rsp.symm))
    refine ⟨hpc', hF, by omega, hm'.regs .r15 _ r15', (hm'.regs .rbp _ kbp).trans hL.rbp, hL.small,
      fun l hl c hc => ?_⟩
    rcases Nat.lt_or_ge l j with hlj | hlj
    · rw [hf.word fun i hi hx => slot_out hpre hlj hL.j8 hc hi hx]
      exact hL.slots l hlj c hc
    · obtain rfl : l = j := by omega
      rw [hm'.word hwf (r := 0) (sz := 360) a2 rfl (by omega), row_one hL.small q]
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · rw [show 176 + 16 * l + 8 * 0 = 176 + 16 * l by omega, w0]
        exact oneE _ (by decide)
      · rw [show 176 + 16 * l + 8 * 1 = 184 + 16 * l by omega, w1]
        exact oneE _ (by decide)
  · obtain rfl : j = 7 := by have := hL.j8; omega
    obtain ⟨l0, l0', l1, l2, l3, hw, hn, hr, hs⟩ := wL_7
    obtain ⟨c1, c2, c3⟩ := srchConts hpre hL hwf hs
      (R := fun st' => Lane k m r (7 + 1) st' ∨ (Ret m st' ∨ Row k m (r + 1) st') ∨ Srch2 k m r 7 0 (nF m) st' ∨
        Last2 k m r 7 st') (fun _ h => .inr (.inr (.inr h))) (fun _ h => .inr (.inr (.inl h)))
    have hs' := hs
    unfold srch at hs'
    ok_split hs' with xc1 xc2 xc3 s1 xg1 xk1 xm1 s2 s3 xg3 xk3 xm3
    have hn' := hn
    unfold rowNext at hn'
    ok_split hn' with xnc ns xnr0 xnrr xnrg xnks xnrow xnww
    have hr' := hr
    unfold rowRet at hr'
    ok_split hr' with xrc rs xrrr xrsp xrpop xrrow xrww
    have hsrc : CondsOk (EL m r st.data) [(pastS 7, true)] →
        ∀ e < 8, ∀ c < 2, (lanesRow oneS (2 * e + c)).eval (EL m r st.data) = rowW m r e c := by
      intro hc e he c hc2
      have q : (pastS 7).eval (EL m r st.data) = true := hc.1
      rw [hv.past, decide_eq_true_eq] at q
      unfold lanesRow
      split
      · show (EL m r st.data).load 0 (176 + 8 * (2 * e + c)) 8 = _
        rw [load_eq (r := 0) rfl bM (by omega), show 176 + 8 * (2 * e + c) = 176 + 16 * e + 8 * c by omega]
        exact hL.slots e (by omega) c hc2
      · obtain rfl : e = 7 := by omega
        rw [row_one hL.small q, show 2 * 7 + c - 14 = c by omega]
        exact oneE _ hc2
    obtain ⟨o1, o2⟩ := outConts hpre hfx hwf rfl (by decide) rfl hsrc hks hn hr
    refine walk_then hp hw hwf ⟨by simp only [ns, Stop.RetOk], by simp only [rs, Stop.RetOk],
      by simp only [s1, Stop.RetOk], by simp only [s2, Stop.RetOk], by simp only [s3, Stop.RetOk], trivial⟩ hL.pc hm
      ⟨fun st' h => Eventually.mono (o1 st' h) fun _ h => .inr (.inl h),
      fun st' h => Eventually.mono (o2 st' h) fun _ h => .inr (.inl h), c1, c2, c3, trivial⟩

end

end X86.Pilot.NC18LaneHead
