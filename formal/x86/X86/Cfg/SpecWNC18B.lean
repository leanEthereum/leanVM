module

public import X86.Cfg.SpecWNC18A

/-!
# `build_leaves`' pool task, every step's writes confined: the lanes

The pilot's `srchConts`, `outConts`, `laneStep`, `srch2Step`, `last2Step`, `disp2Step`, `after2Step` over
`wstep (Wt m)`.
-/

namespace X86.Pilot.NC18LaneSrch

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Pilot.NC18After X86.Pilot.NC18Lane X86.Pilot.NC18RowOut X86.Pilot.NC18LaneStep X86.Cfg

@[expose] public section

section
variable [XHostV]

/-- **The lane head's search leaves.** -/
theorem srchContsW {k : Nat} {m : MachineData} (hpre : Pre m) {r j : Nat} {st : MachineState}
    (hL : Lane k m r j st) (hwf : (EL m r st.data).WF) {l1 l2 l3 : Leaf} (hs : srch j l1 l2 l3 = true)
    {R : MachineState → Prop} (hR2 : ∀ st', Last2 k m r j st' → R st')
    (hR3 : ∀ st', Srch2 k m r j 0 (nF m) st' → R st') :
    (∀ st', l1.Holds (EL m r st.data) k st' → Eventually (wstep (Wt m)) R st') ∧
    (∀ st', l2.Holds (EL m r st.data) k st' → Eventually (wstep (Wt m)) R st') ∧
    (∀ st', l3.Holds (EL m r st.data) k st' → Eventually (wstep (Wt m)) R st') := by
  have hv := lvals hpre hL
  have hnL := nF_lt m
  have hnP := hpre.nPos
  unfold srch at hs
  ok_split hs with c1 c2 c3 s1 g1 k1' m1 s2 s3 g3 k3 m3
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at g1 g3
  obtain ⟨ax1, cx1, dx1, sp1, r81, r151⟩ := g1
  obtain ⟨ax3, cx3, dx3, si3, sp3, r83, r153⟩ := g3
  refine ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (hR2 _ ?_), fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (hR3 _ ?_)⟩
  · rw [c1] at hc
    have q1 : oneF.eval (EL m r st.data) = true := hc.1
    have q2 : (pastS j).eval (EL m r st.data) = false := hc.2.1
    rw [hv.one, decide_eq_true_eq] at q1
    rw [hv.past, decide_eq_false_iff_not] at q2
    rw [s1] at hpc'
    refine ⟨hpc', laneFx_of hL hm' hwf m1 k1' sp1 r151 (by omega), (hm'.regs .rax _ ax1).trans hv.fs,
      (hm'.regs .rcx _ cx1).trans hv.nfv, (hm'.regs .r8 _ r81).trans hv.z, (hm'.regs .rdx _ dx1).trans ?_⟩
    rw [q1]
    rfl
  · exfalso
    rw [c2] at hc
    have q1 : zeroF.eval (EL m r st.data) = true := hc.1
    rw [hv.zero, decide_eq_true_eq] at q1
    omega
  · rw [c3] at hc
    have q1 : zeroF.eval (EL m r st.data) = false := hc.1
    have q2 : oneF.eval (EL m r st.data) = false := hc.2.1
    have q3 : (pastS j).eval (EL m r st.data) = false := hc.2.2.1
    rw [hv.zero, decide_eq_false_iff_not] at q1
    rw [hv.one, decide_eq_false_iff_not] at q2
    rw [hv.past, decide_eq_false_iff_not] at q3
    rw [s3] at hpc'
    exact ⟨hpc', laneFx_of hL hm' hwf m3 k3 sp3 r153 (by omega), (hm'.regs .rax _ ax3).trans hv.fs,
      (hm'.regs .rcx _ cx3).trans hv.nfv, (hm'.regs .r8 _ r83).trans hv.z, (hm'.regs .rdx _ dx3).trans rfl,
      (hm'.regs .rsi _ si3).trans hv.nfv, ⟨nF m, rfl, by omega⟩, by omega, by omega⟩

end

end

end X86.Pilot.NC18LaneSrch

namespace X86.Pilot.NC18OutConts

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Pilot.NC18After X86.Pilot.NC18Lane X86.Pilot.NC18RowOut X86.Cfg

@[expose] public section

section
variable [XHostV]

/-- **A walk putting row `r` out from the lanes**: its two leaves, to row `r + 1`'s head or the return. -/
theorem outContsW {k : Nat} {m : MachineData} (hpre : Pre m) {r : Nat} {st : MachineState} (hfx : Fix m r st.data)
    {R : List (BitVec 64 × Nat)} (hwf : (Env.ofMachine st.data R (fun _ => 0) 0).WF) (hR0 : R[0]? = some (B m, 360))
    {rr : Nat} (hrr : rr ≠ 0) (hRr : R[rr]? = some (rowP m r, 128)) {v : Nat → Sym} {cs : List (SBool × Bool)}
    (hsrc : CondsOk (Env.ofMachine st.data R (fun _ => 0) 0) cs →
      ∀ e < 8, ∀ c < 2, (lanesRow v (2 * e + c)).eval (Env.ofMachine st.data R (fun _ => 0) 0) = rowW m r e c)
    {ks : List (Reg64 × Sym)}
    (hks : ∀ (S : SState) (st' : MachineState), Match (Env.ofMachine st.data R (fun _ => 0) 0) S st'.data →
      regsAre S (ks.take 4).tail = true → reg st'.data .rbx = atP m ∧ reg st'.data .r12 = ncolsW m ∧
        reg st'.data .r13 = lenP m)
    {l0 l0' : Leaf}
    (hn : rowNext ((endS (.load 0 24 8), true) :: cs) ks rr v l0 = true)
    (hr : rowRet ((endS (.load 0 24 8), false) :: cs) rr v l0' = true) :
    (∀ st', l0.Holds (Env.ofMachine st.data R (fun _ => 0) 0) k st' →
      Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ Row k m (r + 1) st') st') ∧
    (∀ st', l0'.Holds (Env.ofMachine st.data R (fun _ => 0) 0) k st' →
      Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ Row k m (r + 1) st') st') := by
  have bM := (mapB hpre hfx.cf.kept).1
  have h24 : (Env.ofMachine st.data R (fun _ => 0) 0).load 0 24 8 = reg m .rdx := by
    rw [load_eq (r := 0) hR0 bM (by decide)]
    exact hfx.cf.word_at (by simp [ws])
  have he := endE hpre hfx (E := Env.ofMachine st.data R (fun _ => 0) 0) rfl h24
  unfold rowNext at hn
  unfold rowRet at hr
  ok_split hn with nc ns nr0 nrr nrg nks nrow nww
  ok_split hr with rc rs rrr rsp rpop rrow rww
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at nrg
  obtain ⟨nsp, n14, n15⟩ := nrg
  refine ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_)⟩
  · rw [nc] at hc
    have q : (endS (.load 0 24 8)).eval (Env.ofMachine st.data R (fun _ => 0) 0) = true := hc.1
    rw [he] at q
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at q
    rw [ns] at hpc'
    obtain ⟨hcf, hd, hf⟩ := outLeaf hpre hfx hm' hwf hR0 hrr hRr nww (rowW_of hwf hm' nrr hRr nrow (hsrc hc.2))
    obtain ⟨kbx, k12, k13⟩ := hks _ st' hm' nks
    have hlt := hfx.lt
    refine ⟨hpc', ⟨hcf, kbx, k12, k13, (hm'.regs .r14 _ n14).trans ?_,
      (hm'.regs .rsp _ nsp).trans (eval_ptr hR0 8), by have := hfx.ge; omega, by omega, hd, hf⟩,
      (hm'.regs .r15 _ n15).trans h24⟩
    simp only [k1, Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r14 = _ from hfx.r14, addN]
  · rw [rc] at hc
    have q : (endS (.load 0 24 8)).eval (Env.ofMachine st.data R (fun _ => 0) 0) = false := hc.1
    rw [he] at q
    simp only [Bool.not_eq_false', decide_eq_true_eq] at q
    rw [rs] at hpc'
    obtain ⟨hcf, hd, hf⟩ := outLeaf hpre hfx hm' hwf hR0 hrr hRr rww (rowW_of hwf hm' rrr hRr rrow (hsrc hc.2))
    obtain ⟨e1, e2, e3⟩ := exitOk hpre hfx.cf hR0 hm' hpc' rsp rpop
    exact ⟨e1, e2, post_of (fun k' g1 g2 => hd k' g1 (by omega)) (by rw [← q]; exact hf) ⟨e3, hcf.kept, hcf.df⟩⟩

end

end

end X86.Pilot.NC18OutConts

namespace X86.Pilot.NC18LaneHead

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Pilot.NC18After X86.Pilot.NC18Lane X86.Pilot.NC18RowOut X86.Pilot.NC18LaneStep
open X86.Pilot.NC18LaneSrch X86.Pilot.NC18OutConts X86.Cfg

@[expose] public section

section
variable [XHostV]

/-- **A lane's head**: past `len` its slot `ONE` (to the next lane, or the row out), else the search. -/
theorem laneStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r j : Nat} (st : MachineState)
    (hL : Lane k m r j st) :
    Eventually (wstep (Wt m)) (fun st' => Lane k m r (j + 1) st' ∨ (Ret m st' ∨ Row k m (r + 1) st') ∨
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
    obtain ⟨c1, c2, c3⟩ := srchContsW hpre hL hwf hs
      (R := fun st' => Lane k m r (j + 1) st' ∨ (Ret m st' ∨ Row k m (r + 1) st') ∨ Srch2 k m r j 0 (nF m) st' ∨
        Last2 k m r j st') (fun _ h => .inr (.inr (.inr h))) (fun _ h => .inr (.inr (.inl h)))
    have hs' := hs
    unfold srch at hs'
    ok_split hs' with xc1 xc2 xc3 s1 xg1 xk1 xm1 s2 s3 xg3 xk3 xm3
    unfold nextOk at hn
    ok_split hn with a0 a1 a2 a3 a4 a5 a6
    refine walk_thenW hp hw hwf ⟨by simp only [a1, Stop.RetOk], by simp only [s1, Stop.RetOk],
      by simp only [s2, Stop.RetOk], by simp only [s3, Stop.RetOk],
      trivial⟩ (NC15Model.cov2 hw (wL_w j (by omega)) rfl rfl (covF hpre) (covRow hpre h1 h2)) hL.pc hm
        ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), c1, c2, c3, trivial⟩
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
    obtain ⟨c1, c2, c3⟩ := srchContsW hpre hL hwf hs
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
    obtain ⟨o1, o2⟩ := outContsW hpre hfx hwf rfl (by decide) rfl hsrc hks hn hr
    refine walk_thenW hp hw hwf ⟨by simp only [ns, Stop.RetOk], by simp only [rs, Stop.RetOk],
      by simp only [s1, Stop.RetOk], by simp only [s2, Stop.RetOk], by simp only [s3, Stop.RetOk], trivial⟩
        (NC15Model.cov2 hw (wL_w 7 (by decide)) rfl rfl (covF hpre) (covRow hpre h1 h2)) hL.pc hm
      ⟨fun st' h => Eventually.monoW (o1 st' h) fun _ h => .inr (.inl h),
      fun st' h => Eventually.monoW (o2 st' h) fun _ h => .inr (.inl h), c1, c2, c3, trivial⟩

end

end

end X86.Pilot.NC18LaneHead

namespace X86.Pilot.NC18Lane2

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Lane X86.Cfg

@[expose] public section

section
variable [XHostV]

/-- **A halving turn of the second search.** -/
theorem srch2StepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r j base size : Nat}
    (st : MachineState) (hS : Srch2 k m r j base size st) :
    Eventually (wstep (Wt m)) (fun st' => (∃ b' s', Srch2 k m r j b' s' st' ∧ s' < size) ∨ Last2 k m r j st')
      st := by
  have hlf := hS.lf
  have hfx := hlf.fx
  have hk := hfx.cf.kept
  have h2 := hS.two
  have hle := hS.le
  have hnL := nF_lt m
  have hmid : base + size / 2 < nF m := by omega
  obtain ⟨bM, bW⟩ := mapB hpre hk
  obtain ⟨fM, fNw, -, -⟩ := mapF hpre hk hmid
  let E := Env.ofMachine st.data [(B m, 360), (fA m (base + size / 2), 64)] (fun _ => 0) 0
  have eR : ∀ q, E.regs q = reg st.data q := fun _ => rfl
  have hwf : E.WF := Env.wf_of ⟨⟨bM, bW⟩, ⟨fM, fNw⟩, trivial⟩ (List.pairwise_pair.mpr (apF hpre hmid))
  have hm : Match E S81 st.data := by
    have h0 : Match E (init [360, 64] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := fA m (base + size / 2)) (n := 64) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [mid2S, Sym.eval, eR]
    rw [hS.rax, hS.rsi, hS.rdx]
    exact midE (by omega)
  have ho := offE hpre hfx hmid (E := E) rfl
  ok_split wS2_ok with kp sp mm
  ok_split wS2_regs with hrd hrs
  simp only [NC18Walks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at kp
  obtain ⟨kax, kcx, k8, kbp, kbx, k12, k13, k14, k15⟩ := kp
  have hsz : sz2S.eval E = BitVec.ofNat 64 (size - size / 2) := by
    simp only [sz2S, Sym.eval, eR]
    rw [hS.rsi, ev_shr1 (by omega), subN (by omega)]
  have hi := i64 hpre hlf
  have hb' : nb2S.eval E =
      BitVec.ofNat 64 (if 8 * r + j < off m (base + size / 2) then base else base + size / 2) := by
    rw [nb2S, Sym.eval, gtS, ev_gt]
    simp only [Sym.eval, eR, ho, hS.r8, hS.rdx, hS.rsi]
    rw [ev_shr1 (by omega), addN]
    simp only [BitVec.toNat_ofNat]
    have ho' : off m (base + size / 2) < 2 ^ 64 := (word m.dmem _).isLt
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt ho', Nat.add_comm (size / 2) base]
    by_cases hc : 8 * r + j < off m (base + size / 2) <;> simp [hc]
  have hd : ∀ st' : MachineState, Match E wS2.S0 st'.data → LaneFx m r j st'.data ∧
      reg st'.data .rax = fsP m ∧ reg st'.data .rcx = BitVec.ofNat 64 (nF m) ∧
      reg st'.data .r8 = BitVec.ofNat 64 (8 * r + j) := fun st' hm' =>
    ⟨LaneFx.of_eq hlf (Match.dmem_eq hm' hwf mm) hm'.df (hm'.regs .rbx _ kbx) (hm'.regs .r12 _ k12)
      (hm'.regs .r13 _ k13) (hm'.regs .r14 _ k14) ((hm'.regs .rsp _ sp).trans ((eval_ptr rfl 8).trans hfx.rsp.symm))
      (hm'.regs .r15 _ k15) (hm'.regs .rbp _ kbp), (hm'.regs .rax _ kax).trans hS.rax,
      (hm'.regs .rcx _ kcx).trans hS.rcx, (hm'.regs .r8 _ k8).trans hS.r8⟩
  obtain ⟨f, hf, hfs⟩ := hS.fuel
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hstep := hs_step (off m) (8 * r + j) (f := f) (base := base) h2
  refine walk_thenW hp wS2 hwf (by walk_ret)
    (allWithin_cov wS2 wS2_w (fun _ h => by simp at h)) hS.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hgt : (gtS sz2S (.lit 1)).eval E = true := hc.1
    rw [gtS, ev_gt, hsz] at hgt
    simp only [Sym.eval, BitVec.toNat_ofNat, decide_eq_true_eq] at hgt
    obtain ⟨hF, hax, hcx, h8⟩ := hd st' hm'
    refine ⟨_, size - size / 2, ⟨hpc', hF, hax, hcx, h8, (hm'.regs .rdx _ hrd).trans hb',
      (hm'.regs .rsi _ hrs).trans hsz, ⟨f, hf ▸ hstep.symm, by omega⟩, by omega, ?_⟩, by omega⟩
    split <;> omega
  · have hgt : (gtS sz2S (.lit 1)).eval E = false := hc.1
    rw [gtS, ev_gt, hsz] at hgt
    simp only [Sym.eval, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hgt
    obtain ⟨hF, hax, hcx, h8⟩ := hd st' hm'
    refine ⟨hpc', hF, hax, hcx, h8, (hm'.regs .rdx _ hrd).trans ?_⟩
    rw [hb', ← hf, hstep, hs_one _ _ (by omega)]

/-- **The second search's last step**: `at(8r + j)` found. -/
theorem last2StepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r j : Nat} (st : MachineState)
    (hL : Last2 k m r j st) : Eventually (wstep (Wt m)) (Disp2 k m r j) st := by
  have hlf := hL.lf
  have hfx := hlf.fx
  have hk := hfx.cf.kept
  have hnL := nF_lt m
  have hi := i64 hpre hlf
  obtain ⟨hb, hob⟩ := hsB hpre (8 * r + j)
  have hfb := fi_eq hpre (8 * r + j)
  have hrd0 := hL.rdx
  generalize hs (off m) (8 * r + j) (nF m) 0 (nF m) = b at hb hob hrd0 hfb
  obtain ⟨bM, bW⟩ := mapB hpre hk
  obtain ⟨fM, fNw, -, -⟩ := mapF hpre hk hb
  let E := Env.ofMachine st.data [(B m, 360), (fA m b, 64)] (fun _ => 0) 0
  have eR : ∀ q, E.regs q = reg st.data q := fun _ => rfl
  have hwf : E.WF := Env.wf_of ⟨⟨bM, bW⟩, ⟨fM, fNw⟩, trivial⟩ (List.pairwise_pair.mpr (apF hpre hb))
  have hm : Match E S100 st.data := by
    have h0 : Match E (init [360, 64] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := fA m b) (n := 64) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [b2S, Sym.eval, eR]
    rw [hL.rax, hrd0]
    exact baseE b
  have ho := offE hpre hfx hb (E := E) rfl
  have hoL : off m b < 2 ^ 64 := (word m.dmem _).isLt
  have hlast : last2S.eval E = BitVec.ofNat 64 b := by
    simp only [last2S, Sym.eval, SBool.eval, eR, ho, hrd0, hL.r8, CmpOp.apply, low_W64, BitVec.ult,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hoL, show ¬8 * r + j < off m b by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [ev_last (c := 0) (by omega) (by omega) (by omega), Nat.sub_zero]
  ok_split wF2_ok with kp sp mm
  ok_split wF2_regs with hrd
  simp only [NC18Walks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at kp
  obtain ⟨kax, kcx, k8, kbp, kbx, k12, k13, k14, k15⟩ := kp
  refine walk_thenW hp wF2 hwf (by walk_ret)
    (allWithin_cov wF2 wF2_w (fun _ h => by simp at h)) hL.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, trivial⟩
  · exfalso
    have hu : (SBool.not (SBool.cmp .ult .W64 last2S (.reg .rcx))).eval E = true := hc.1
    simp only [SBool.eval, Bool.not_eq_true', CmpOp.apply, low_W64, BitVec.ult, hlast, Sym.eval, eR, hL.rcx,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnL, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      decide_eq_false_iff_not] at hu
    exact hu hb
  · refine ⟨hpc', LaneFx.of_eq hlf (Match.dmem_eq hm' hwf mm) hm'.df (hm'.regs .rbx _ kbx) (hm'.regs .r12 _ k12)
      (hm'.regs .r13 _ k13) (hm'.regs .r14 _ k14) ((hm'.regs .rsp _ sp).trans ((eval_ptr rfl 8).trans hfx.rsp.symm))
      (hm'.regs .r15 _ k15) (hm'.regs .rbp _ kbp), (hm'.regs .rax _ kax).trans hL.rax,
      (hm'.regs .r8 _ k8).trans hL.r8, (hm'.regs .rdx _ hrd).trans ?_⟩
    rw [hlast, hfb]

end

end

end X86.Pilot.NC18Lane2

namespace X86.Pilot.NC18Lane3

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Pilot.NC18After X86.Pilot.NC18Lane X86.Pilot.NC18RowOut X86.Pilot.NC18OutConts
open X86.Pilot.NC18LaneHead X86.Pilot.NC18Lane2 X86.Cfg

@[expose] public section

section
variable [XHostV]

/-- **A lane's call**: `leaves` for `at(8r + j)` at `8r + j - offset`, its first leaf at 40. -/
theorem disp2StepW {k : Nat} (hp : Placed code k)
    (hlv : SpecW (Labels.label leavesL) LeavesModel.Pre LeavesModel.Wt LeavesModel.Post)
    {m : MachineData} (hpre : Pre m) {r j : Nat} (st : MachineState) (hD : Disp2 k m r j st) :
    Eventually (wstep (Wt m)) (After2 k m r j) st := by
  have hlf := hD.lf
  have hfx := hlf.fx
  have hk := hfx.cf.kept
  have hr : r ≤ hiN m := Nat.le_of_lt hfx.lt
  obtain ⟨hfn, hof⟩ := hsB hpre (8 * r + j)
  rw [← fi_eq hpre] at hfn hof
  have hrd0 := hD.rdx
  obtain ⟨f, hfe⟩ : ∃ f, fi m (8 * r + j) = f := ⟨_, rfl⟩
  rw [hfe] at hfn hof hrd0
  obtain ⟨bM, bW⟩ := mapB hpre hk
  obtain ⟨fM, fNw, -, -⟩ := mapF hpre hk hfn
  let E := Env.ofMachine st.data [(B m, 360), (fA m f, 64)] (fun _ => 0) (Host.addrOf (k + 116)).toBitVec
  have eR : ∀ q, E.regs q = reg st.data q := fun _ => rfl
  have hwf : E.WF := Env.wf_of ⟨⟨bM, bW⟩, ⟨fM, fNw⟩, trivial⟩ (List.pairwise_pair.mpr (apF hpre hfn))
  have hm : Match E S108 st.data := by
    have h0 : Match E (init [360, 64] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := fA m f) (n := 64) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [b2S, Sym.eval, eR]
    rw [hD.rax, hrd0]
    exact baseE f
  have ho := offE hpre hfx hfn (E := E) rfl
  ok_split wG2_ok with rg kp ww
  simp only [regsAre, NC18Walks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at rg kp
  obtain ⟨cx1, dx1, si1, di1, sp1, r81⟩ := rg
  obtain ⟨kbp, kbx, k12, k13, k14, k15⟩ := kp
  refine walk_thenW hp wG2 hwf (by walk_ret)
    (allWithin_box wG2 wG2_w (r := 0) (lo := 0) (hi := 352) rfl (by decide) (covF hpre)) hD.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  have hcf1 : CallFrame m (B m) (ws m) st'.data :=
    hfx.cf.walk hm' hwf ww (r := 0) (sz := 360) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne
  have hf1 : SameOutside st.data.dmem st'.data.dmem (InRange (B m + BitVec.ofNat 64 0) 8) :=
    hm'.sameOutside_range hwf ww (r := 0) (sz := 360) (lo := 0) (hi := 8) rfl (bW.mono (by omega)) (by decide)
  have hfr1 : SameOutside m.dmem st'.data.dmem (Xk m r) := (hfx.fr.trans hf1).mono fun q h =>
    h.elim id fun h => .inl (inK hpre h (by omega))
  have hz : reg st'.data .r8 = zOf m (8 * r + j) := by
    refine (hm'.regs .r8 _ r81).trans ?_
    simp only [Sym.eval, eR, ho, hD.r8]
    rw [subN hof]
    unfold zOf
    rw [hfe]
  have hW16 : E.load 0 16 8 = colsW m := by
    rw [load_eq (r := 0) rfl bM (by decide)]
    exact hfx.cf.word_at (by simp [ws])
  have hsi : reg st'.data .rsi = fA m f := by
    refine (hm'.regs .rsi _ si1).trans ?_
    simp only [b2S, Sym.eval, eR]
    rw [hD.rax, hrd0]
    exact baseE f
  refine leavesCallW hpre hlv hpc' hr hcf1 hfr1 hfn (z := zOf m (8 * r + j))
    ((hm'.regs .rsp _ sp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
    ((hm'.regs .rdi _ di1).trans (eval_ptr rfl 40)) hsi ((hm'.regs .rdx _ dx1).trans hW16)
    ((hm'.regs .rcx _ cx1).trans hfx.r12) hz fun st2 hpc2 hsp2 hcf2 hcs2 hfr2 hf2 hw2 => .done _ ?_
  have hr1 : ∀ q, calleeSaved q = true → reg st'.data q = reg st.data q →
      reg st2.data q = reg st.data q := fun q hq h => (hcs2 q hq).trans h
  have hd1 := done_keep hpre hr hfx.done hf1 fun q h => inK360 hpre (h.widen0 (by omega) bW)
  refine ⟨hpc2, ⟨⟨hcf2, (hr1 .rbx rfl (hm'.regs .rbx _ kbx)).trans hfx.rbx,
    (hr1 .r12 rfl (hm'.regs .r12 _ k12)).trans hfx.r12, (hr1 .r13 rfl (hm'.regs .r13 _ k13)).trans hfx.r13,
    (hr1 .r14 rfl (hm'.regs .r14 _ k14)).trans hfx.r14, hsp2, hfx.ge, hfx.lt,
    done_keep hpre hr hd1 hf2 fun q h => ?_, hfr2⟩, hlf.j8, (hr1 .r15 rfl (hm'.regs .r15 _ k15)).trans hlf.r15,
    (hr1 .rbp rfl (hm'.regs .rbp _ kbp)).trans hlf.rbp, hlf.small, fun l hl c hc => ?_, hlf.live⟩, fun c hc => ?_⟩
  · rcases h with h | h
    · exact inK360 hpre (h.widen (by omega) bW (by decide))
    · rw [tK hpre] at h
      exact h.mono (by omega)
  · have hl8 : l < 8 := by have := hlf.j8; omega
    rw [hf2.word fun i hi hx => slot_keep hpre hl8 hc hi hx, hf1.word fun i hi hx => slot_keep0 hpre hl8 hc hi hx]
    exact hlf.slots l hl c hc
  · have := hw2 0 (by decide) c hc
    rw [show 40 + 16 * 0 + 8 * c = 40 + 8 * c by omega] at this
    rw [this, rowW, hfe]
    simp only [show ¬8 ≤ size m (fi m (8 * r)) by have := hlf.small; omega, hlf.live, ↓reduceIte]

end

end

end X86.Pilot.NC18Lane3

namespace X86.Pilot.NC18Lane4

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Pilot.NC18After X86.Pilot.NC18Lane X86.Pilot.NC18RowOut X86.Pilot.NC18OutConts
open X86.Pilot.NC18LaneHead X86.Pilot.NC18Lane2 X86.Pilot.NC18Lane3 X86.Cfg

@[expose] public section

section
variable [XHostV]

/-- **A lane's leaf stored**: to lane `j + 1`, or for lane 7 the row out. -/
theorem after2StepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r j : Nat} (st : MachineState)
    (hA : After2 k m r j st) :
    Eventually (wstep (Wt m)) (fun st' => Lane k m r (j + 1) st' ∨ (Ret m st' ∨ Row k m (r + 1) st')) st := by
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
    refine walk_thenW hp hw hwf ⟨by simp only [a1, Stop.RetOk], trivial⟩
      (NC15Model.cov2 hw (wC_w j (by omega)) rfl rfl (covF hpre) (covRow hpre h1 h2)) hA.pc hm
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
    obtain ⟨o1, o2⟩ := outContsW hpre hfx hwf rfl (by decide) rfl hsrc hks hn hr
    refine walk_thenW hp hw hwf ⟨by simp only [ns, Stop.RetOk], by simp only [rs, Stop.RetOk], trivial⟩
      (NC15Model.cov2 hw (wC_w 7 (by decide)) rfl rfl (covF hpre) (covRow hpre h1 h2)) hA.pc hm
      ⟨fun st' h => Eventually.monoW (o1 st' h) fun _ h => .inr h,
        fun st' h => Eventually.monoW (o2 st' h) fun _ h => .inr h, trivial⟩

end

end

end X86.Pilot.NC18Lane4
