module

public import X86.Pilot.NC18Lane3

/-!
# `build_leaves`' pool task: a lane's leaf stored

`after2Step`: the lane's call's first leaf into lane `j`'s slot, to lane `j + 1`, or for lane 7 the row out.
-/

namespace X86.Pilot.NC18Lane4

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Pilot.NC18After X86.Pilot.NC18Lane X86.Pilot.NC18RowOut X86.Pilot.NC18OutConts
open X86.Pilot.NC18LaneHead X86.Pilot.NC18Lane2 X86.Pilot.NC18Lane3 X86.Cfg

@[expose] public section

variable [XHostV]

/-- **A lane's leaf stored**: to lane `j + 1`, or for lane 7 the row out. -/
theorem after2Step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r j : Nat} (st : MachineState)
    (hA : After2 k m r j st) :
    Eventually (stepX) (fun st' => Lane k m r (j + 1) st' ∨ (Ret m st' ∨ Row k m (r + 1) st')) st := by
  have hlf := hA.lf
  have hfx := hlf.fx
  have hk := hfx.cf.kept
  have h1 := hfx.ge
  have h2 := hfx.lt
  obtain ⟨bM, bW⟩ := mapB hpre hk
  obtain ⟨rM, rNw, -, -⟩ := mapRow hpre hk h1 h2
  let E := Env.ofMachine st.data [(B m, 360), (rowP m r, 128)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨bM, bW⟩, ⟨rM, rNw⟩, trivial⟩ (List.pairwise_pair.mpr (apRow hpre h1 h2))
  have hm : Match E (SC j) st.data := by
    have h0 : Match E (init [360, 128] [(.rsp, .ptr 0 8), (.r15, .lit j)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm, hlf.r15, trivial⟩ trivial trivial
        trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := rowP m r) (n := 128) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    refine rowE ?_ hfx.r14
    rw [load_eq (r := 0) rfl bM (by decide)]
    exact hfx.cf.word_at (by simp [ws])
  have hcall : ∀ c < 2, (callS c).eval E = rowW m r j c := fun c hc => by
    show E.load 0 (40 + 8 * c) 8 = _
    rw [load_eq (r := 0) rfl bM (by omega)]
    exact hA.lv c hc
  rcases Nat.lt_or_ge j 7 with hj | hj
  · obtain ⟨l0, hw, hn⟩ := wC_lt hj
    unfold nextOk at hn
    ok_split hn with a0 a1 a2 a3 a4 a5 a6
    refine walk_then hp hw hwf ⟨by simp only [a1, Stop.RetOk], trivial⟩ hA.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
    rw [a1] at hpc'
    simp only [regsAre, keptC, memIs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      beq_iff_eq] at a3 a4 a5
    obtain ⟨sp, r15'⟩ := a3
    obtain ⟨kbp, kbx, k12, k13, k14⟩ := a4
    obtain ⟨w0, w1⟩ := a5
    obtain ⟨hF, hf⟩ := Fix.walk0 hpre hfx hm' hwf rfl a6 (by omega) (by omega) (by omega) (hm'.regs .rbx _ kbx)
      (hm'.regs .r12 _ k12) (hm'.regs .r13 _ k13) (hm'.regs .r14 _ k14)
      ((hm'.regs .rsp _ sp).trans ((eval_ptr rfl 8).trans hfx.rsp.symm))
    refine ⟨hpc', hF, by omega, hm'.regs .r15 _ r15', (hm'.regs .rbp _ kbp).trans hlf.rbp, hlf.small,
      fun l hl c hc => ?_⟩
    rcases Nat.lt_or_ge l j with hlj | hlj
    · rw [hf.word fun i hi hx => slot_out hpre hlj hlf.j8 hc hi hx]
      exact hlf.slots l hlj c hc
    · obtain rfl : l = j := by omega
      rw [hm'.word hwf (r := 0) (sz := 360) a2 rfl (by omega)]
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · rw [show 176 + 16 * l + 8 * 0 = 176 + 16 * l by omega, w0]
        exact hcall 0 (by decide)
      · rw [show 176 + 16 * l + 8 * 1 = 184 + 16 * l by omega, w1]
        exact hcall 1 (by decide)
  · obtain rfl : j = 7 := by have := hlf.j8; omega
    obtain ⟨l0, l0', hw, hn, hr⟩ := wC_7
    have hn' := hn
    unfold rowNext at hn'
    ok_split hn' with xnc ns xnr0 xnrr xnrg xnks xnrow xnww
    have hr' := hr
    unfold rowRet at hr'
    ok_split hr' with xrc rs xrrr xrsp xrpop xrrow xrww
    have hsrc : CondsOk E [] → ∀ e < 8, ∀ c < 2, (lanesRow callS (2 * e + c)).eval E = rowW m r e c := by
      intro _ e he c hc2
      unfold lanesRow
      split
      · show E.load 0 (176 + 8 * (2 * e + c)) 8 = _
        rw [load_eq (r := 0) rfl bM (by omega), show 176 + 8 * (2 * e + c) = 176 + 16 * e + 8 * c by omega]
        exact hlf.slots e (by omega) c hc2
      · obtain rfl : e = 7 := by omega
        rw [show 2 * 7 + c - 14 = c by omega]
        exact hcall c hc2
    have hks : ∀ (S : SState) (st' : MachineState), Match E S st'.data → regsAre S (keptC.take 4).tail = true →
        reg st'.data .rbx = atP m ∧ reg st'.data .r12 = ncolsW m ∧ reg st'.data .r13 = lenP m := by
      intro S st' hm' h
      simp only [keptC, List.take, List.tail, regsAre, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨(hm'.regs .rbx _ h.1).trans hfx.rbx, (hm'.regs .r12 _ h.2.1).trans hfx.r12,
        (hm'.regs .r13 _ h.2.2).trans hfx.r13⟩
    obtain ⟨o1, o2⟩ := outConts hpre hfx hwf rfl (by decide) rfl hsrc hks hn hr
    refine walk_then hp hw hwf ⟨by simp only [ns, Stop.RetOk], by simp only [rs, Stop.RetOk], trivial⟩ hA.pc hm
      ⟨fun st' h => Eventually.mono (o1 st' h) fun _ h => .inr h,
        fun st' h => Eventually.mono (o2 st' h) fun _ h => .inr h, trivial⟩

end

end X86.Pilot.NC18Lane4
