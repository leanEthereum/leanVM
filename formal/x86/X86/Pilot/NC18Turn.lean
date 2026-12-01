module

public import X86.Pilot.NC18Search

/-!
# `build_leaves`' pool task: the first search's turn and last step

`srchStep`: one halving turn, to the head with fewer formulas left or to the last step; `lastStep`: `at(8r)` found.
-/

namespace X86.Pilot.NC18Turn

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Cfg

@[expose] public section

variable [XHostV]

/-- A formula's region apart from the frame. -/
theorem apF {m : MachineData} (hpre : Pre m) {f : Nat} (hf : f < nF m) : Apart (B m) 360 (fA m f) 64 := by
  obtain ⟨g1, -, -, -⟩ := geo hpre
  obtain ⟨-, -, fK, -⟩ := mapF hpre (Kept.refl _) hf
  unfold Apart at fK ⊢
  omega

/-- Formula `f`'s offset read by a walk. -/
theorem offE {m : MachineData} (hpre : Pre m) {r : Nat} {d : MachineData} (hfx : Fix m r d) {f : Nat}
    (hf : f < nF m) {E : Env} {ret : BitVec 64} (hE : E = Env.ofMachine d [(B m, 360), (fA m f, 64)] (fun _ => 0) ret) :
    E.load 1 24 8 = BitVec.ofNat 64 (off m f) := by
  subst hE
  rw [load_eq (r := 1) rfl (mapF hpre hfx.cf.kept hf).1 (by decide), fW hpre (Nat.le_of_lt hfx.lt) hfx.fr hf
    (by decide)]
  exact (toN _).symm

/-- **A halving turn**: to the head with fewer formulas left, or to the last step. -/
theorem srchStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r base size : Nat}
    (st : MachineState) (hS : Srch k m r base size st) :
    Eventually (stepX) (fun st' => (∃ b' s', Srch k m r b' s' st' ∧ s' < size) ∨ Last k m r st') st := by
  have hfx := hS.fx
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
  have hm : Match E S31 st.data := by
    have h0 : Match E (init [360, 64] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := fA m (base + size / 2)) (n := 64) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [midS, Sym.eval, eR]
    rw [hS.rsi, hS.rdx, hS.rcx]
    exact midE (by omega)
  have ho := offE hpre hfx hmid (E := E) rfl
  ok_split wS_ok with kp sp mm
  ok_split wS_regs with hrc hrd
  simp only [NC18Walks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at kp
  obtain ⟨kax, ksi, kbp, kbx, k12, k13, k14, k15⟩ := kp
  have hsz : szS.eval E =
      BitVec.ofNat 64 (size - size / 2) := by
    simp only [szS, Sym.eval, eR]
    rw [hS.rdx, ev_shr1 (by omega), subN (by omega)]
  have hb' : nbS.eval E =
      BitVec.ofNat 64 (if 8 * r < off m (base + size / 2) then base else base + size / 2) := by
    rw [nbS, Sym.eval, gtS, ev_gt]
    simp only [Sym.eval, eR, ho, hS.rbp, hS.rcx, hS.rdx]
    rw [ev_shr1 (by omega), addN]
    simp only [BitVec.toNat_ofNat]
    have h8 : 8 * r < 2 ^ 64 := by have := hfx.lt; have := hpre.hiLt; omega
    have ho' : off m (base + size / 2) < 2 ^ 64 := (word m.dmem _).isLt
    rw [Nat.mod_eq_of_lt h8, Nat.mod_eq_of_lt ho', Nat.add_comm (size / 2) base]
    by_cases hc : 8 * r < off m (base + size / 2) <;> simp [hc]
  have hd : ∀ st' : MachineState, Match E wS.S0 st'.data → Fix m r st'.data ∧ reg st'.data .r15 = reg m .rdx ∧
      reg st'.data .rsi = fsP m ∧ reg st'.data .rax = BitVec.ofNat 64 (nF m) ∧
      reg st'.data .rbp = BitVec.ofNat 64 (8 * r) := fun st' hm' =>
    ⟨Fix.of_eq hfx (Match.dmem_eq hm' hwf mm) hm'.df (hm'.regs .rbx _ kbx) (hm'.regs .r12 _ k12)
      (hm'.regs .r13 _ k13) (hm'.regs .r14 _ k14) ((hm'.regs .rsp _ sp).trans ((eval_ptr rfl 8).trans hfx.rsp.symm)),
      (hm'.regs .r15 _ k15).trans hS.r15, (hm'.regs .rsi _ ksi).trans hS.rsi, (hm'.regs .rax _ kax).trans hS.rax,
      (hm'.regs .rbp _ kbp).trans hS.rbp⟩
  obtain ⟨f, hf, hfs⟩ := hS.fuel
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hstep := hs_step (off m) (8 * r) (f := f) (base := base) h2
  refine walk_then hp wS hwf (by walk_ret) hS.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hgt : (gtS szS (.lit 1)).eval E = true := hc.1
    rw [gtS, ev_gt, hsz] at hgt
    simp only [Sym.eval, BitVec.toNat_ofNat, decide_eq_true_eq] at hgt
    obtain ⟨hF, h15, hsi, hax, hbp⟩ := hd st' hm'
    refine ⟨_, size - size / 2, ⟨hpc', hF, h15, hsi, hax, hbp, (hm'.regs .rcx _ hrc).trans hb',
      (hm'.regs .rdx _ hrd).trans hsz, ⟨f, hf ▸ hstep.symm, by omega⟩, by omega, ?_⟩, by omega⟩
    split <;> omega
  · have hgt : (gtS szS (.lit 1)).eval E = false := hc.1
    rw [gtS, ev_gt, hsz] at hgt
    simp only [Sym.eval, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hgt
    obtain ⟨hF, h15, hsi, hax, hbp⟩ := hd st' hm'
    refine ⟨hpc', hF, h15, hsi, hax, hbp, (hm'.regs .rcx _ hrc).trans ?_⟩
    rw [hb', ← hf, hstep, hs_one _ _ (by omega)]

/-- The halving's base is below the count and its offset at most `i`. -/
theorem hsB {m : MachineData} (hpre : Pre m) (i : Nat) :
    hs (off m) i (nF m) 0 (nF m) < nF m ∧ off m (hs (off m) i (nF m) 0 (nF m)) ≤ i := by
  refine ⟨by have := hs_lt (off m) i (nF m) 0 (nF m) hpre.nPos (by omega); omega, ?_⟩
  have := atF_off hpre.off0 (nF m) i
  rwa [show atF (off m) (nF m) i = fi m i from rfl, fi_eq hpre] at this

/-- **The last step**: `at(8r)` found. -/
theorem lastStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState)
    (hL : Last k m r st) : Eventually (stepX) (Disp k m r) st := by
  have hfx := hL.fx
  have hk := hfx.cf.kept
  have hnL := nF_lt m
  obtain ⟨hb, hob⟩ := hsB hpre (8 * r)
  have hfb := fi_eq hpre (8 * r)
  have hrc0 := hL.rcx
  generalize hs (off m) (8 * r) (nF m) 0 (nF m) = b at hb hob hrc0 hfb
  obtain ⟨bM, bW⟩ := mapB hpre hk
  obtain ⟨fM, fNw, -, -⟩ := mapF hpre hk hb
  let E := Env.ofMachine st.data [(B m, 360), (fA m b, 64)] (fun _ => 0) 0
  have eR : ∀ q, E.regs q = reg st.data q := fun _ => rfl
  have hwf : E.WF := Env.wf_of ⟨⟨bM, bW⟩, ⟨fM, fNw⟩, trivial⟩ (List.pairwise_pair.mpr (apF hpre hb))
  have hm : Match E S46 st.data := by
    have h0 : Match E (init [360, 64] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := fA m b) (n := 64) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [baseS, Sym.eval, eR]
    rw [hL.rsi, hrc0]
    exact baseE b
  have ho := offE hpre hfx hb (E := E) rfl
  have h8 : 8 * r < 2 ^ 64 := by have := hfx.lt; have := hpre.hiLt; omega
  have hoL : off m b < 2 ^ 64 := (word m.dmem _).isLt
  have hlast : lastS.eval E = BitVec.ofNat 64 b := by
    simp only [lastS, Sym.eval, SBool.eval, eR, ho, hrc0, hL.rbp, CmpOp.apply, low_W64, BitVec.ult,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8, Nat.mod_eq_of_lt hoL, show ¬8 * r < off m b by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [ev_last (c := 0) (by omega) (by omega) (by omega), Nat.sub_zero]
  ok_split wF_ok with kp sp mm
  ok_split wF_regs with hrc
  simp only [NC18Walks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at kp
  obtain ⟨kax, ksi, kbp, kbx, k12, k13, k14, k15⟩ := kp
  refine walk_then hp wF hwf (by walk_ret) hL.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, trivial⟩
  · exfalso
    have hu : (SBool.not (SBool.cmp .ult .W64 lastS (.reg .rax))).eval E = true := hc.1
    simp only [SBool.eval, Bool.not_eq_true', CmpOp.apply, low_W64, BitVec.ult, hlast, Sym.eval, eR, hL.rax,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnL, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      decide_eq_false_iff_not] at hu
    exact hu hb
  · refine ⟨hpc', Fix.of_eq hfx (Match.dmem_eq hm' hwf mm) hm'.df (hm'.regs .rbx _ kbx) (hm'.regs .r12 _ k12)
      (hm'.regs .r13 _ k13) (hm'.regs .r14 _ k14) ((hm'.regs .rsp _ sp).trans ((eval_ptr rfl 8).trans hfx.rsp.symm)),
      (hm'.regs .r15 _ k15).trans hL.r15, (hm'.regs .rsi _ ksi).trans hL.rsi, (hm'.regs .rbp _ kbp).trans hL.rbp,
      (hm'.regs .rcx _ hrc).trans ?_⟩
    rw [hlast, hfb]

end

end X86.Pilot.NC18Turn
