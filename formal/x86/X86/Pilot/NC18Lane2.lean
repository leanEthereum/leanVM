module

public import X86.Pilot.NC18LaneHead

/-!
# `build_leaves`' pool task: the second search

`LaneFx.of_eq`: a walk that writes nothing keeps the lane. `srch2Step`: one halving turn at `8r + j`;
`last2Step`: `at(8r + j)` found.
-/

namespace X86.Pilot.NC18Lane2

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Lane X86.Cfg

@[expose] public section

variable [XHostV]

/-- A walk that writes nothing and keeps the lane's registers keeps the lane. -/
theorem LaneFx.of_eq {m d d' : MachineData} {r j : Nat} (h : LaneFx m r j d) (hd : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) (hbx : reg d' .rbx = reg d .rbx) (h12 : reg d' .r12 = reg d .r12)
    (h13 : reg d' .r13 = reg d .r13) (h14 : reg d' .r14 = reg d .r14) (hsp : rspOf d' = rspOf d)
    (h15 : reg d' .r15 = reg d .r15) (hbp : reg d' .rbp = reg d .rbp) : LaneFx m r j d' :=
  ⟨Fix.of_eq h.fx hd hdf hbx h12 h13 h14 hsp, h.j8, h15.trans h.r15, hbp.trans h.rbp, h.small,
    fun l hl c hc => by rw [hd]; exact h.slots l hl c hc, h.live⟩

theorem i64 {m : MachineData} (hpre : Pre m) {r j : Nat} {d : MachineData} (h : LaneFx m r j d) :
    8 * r + j < 2 ^ 64 := by
  have := h.fx.lt; have := hpre.hiLt; have := h.j8; omega

/-- **A halving turn of the second search.** -/
theorem srch2Step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r j base size : Nat}
    (st : MachineState) (hS : Srch2 k m r j base size st) :
    Eventually (stepX) (fun st' => (∃ b' s', Srch2 k m r j b' s' st' ∧ s' < size) ∨ Last2 k m r j st')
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
  refine walk_then hp wS2 hwf (by walk_ret) hS.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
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
theorem last2Step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r j : Nat} (st : MachineState)
    (hL : Last2 k m r j st) : Eventually (stepX) (Disp2 k m r j) st := by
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
  refine walk_then hp wF2 hwf (by walk_ret) hL.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_,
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

end X86.Pilot.NC18Lane2
