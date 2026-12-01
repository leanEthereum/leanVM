module

public import X86.Cfg.SpecWNC18Kit

/-!
# `build_leaves`' pool task, every step's writes confined: the entry, the row head, the searches, the call

The pilot's `entry`, `rowStep`, `srchStep`, `lastStep`, `leavesCall` (`leaves` confined to its output and the
stack below its frame), `dispStep`, `after1Step` over `wstep (Wt m)`.
-/

namespace X86.Pilot.NC18Entry

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit

@[expose] public section

section
variable [XHostV]

/-- **The entry**: the return for an empty range, else row `lo`'s head. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => Ret m st ∨ Row k m (loN m) st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨bM, bW⟩ := mapB hpre (Kept.refl m.dmem)
  let E := Env.ofMachine m [(B m, 360), (cloP m, 40)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨bM, bW⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩ (List.pairwise_pair.mpr (cB hpre).symm)
  have hm : Match E SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 352).trans (b352 m)).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hsp0 hcs0 hww0 hr0 hrg1 hkp1 hm1 hpush1 hww1 hr1
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ hiN m ≤ loN m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have hfr : ∀ (S : SState) (st' : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st'.data →
      writesWithin S lim = true → lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 352)) = true →
      SameOutside m.dmem st'.data.dmem (InRange (K m) 1456) := fun S st' lim hm' hww hl =>
    (hm'.sameOutside_range hwf hww (r := 0) (lo := 0) (hi := 352) rfl (bW.mono (by omega)) hl).mono
      fun q h => inK hpre h (by omega)
  simp only [regsAre, memIs, pushL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hrg1 hm1 hpush1
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hrg1
  obtain ⟨q1, q2, q3⟩ := hm1
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpush1
  refine walk_thenW hp wA hwf (by walk_ret)
    (allWithin_box wA wA_w (r := 0) (lo := 0) (hi := 352) rfl (by decide) (covF hpre)) rfl hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    have hf := hfr _ st' _ hm' hww0 (by decide)
    exact ⟨exit_ret (r := 0) rfl bM (o := 352) (by decide) (by rw [b352]) hpc',
      exit_rsp hm' rfl hsp0 (k := 360) (by rw [← b352 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun r h1 h2 => absurd h2 (by omega), hf.mono fun q h => .inr h, hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
  · have hlt : loN m < hiN m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hW : ∀ o, o + 8 ≤ 360 → word st'.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym wA.S1.mem 0 o 8).eval E := fun o ho => hm'.word hwf (r := 0) (sz := 360) (by rw [hr1]; rfl) rfl ho
    have hcf : CallFrame m (B m) (ws m) st'.data := by
      refine ⟨fun p hp' => ?_, hm'.df, hm'.kept hwf⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine (hW 16 (by decide)).trans ?_
        rw [q1]
        exact (load_eq (r := 1) rfl hpre.cMap (by decide)).trans rfl
      · exact (hW 24 (by decide)).trans (by rw [q2]; rfl)
      · refine (hW 32 (by decide)).trans ?_
        rw [q3]
        exact (load_eq (r := 1) rfl hpre.cMap (by decide)).trans rfl
      · exact (hW 304 (by decide)).trans (by rw [p1]; rfl)
      · exact (hW 312 (by decide)).trans (by rw [p2]; rfl)
      · exact (hW 320 (by decide)).trans (by rw [p3]; rfl)
      · exact (hW 328 (by decide)).trans (by rw [p4]; rfl)
      · exact (hW 336 (by decide)).trans (by rw [p5]; rfl)
      · exact (hW 344 (by decide)).trans (by rw [p6]; rfl)
      · refine (hW 352 (by decide)).trans ?_
        show (loadSym wA.S1.mem 0 352 8).eval E = _
        rw [beq_iff_eq.mp wA_r352]
        show E.load 0 352 8 = word m.dmem (rspOf m)
        rw [load_eq (r := 0) rfl bM (by decide), b352]
    refine ⟨hpc', ⟨hcf, ?_, ?_, ?_, ?_, ?_, Nat.le_refl _, hlt, fun r h1 h2 => absurd h2 (by omega), ?_⟩, ?_⟩
    · exact (hm'.regs .rbx _ s1).trans ((load_eq (r := 1) rfl hpre.cMap (by decide)).trans rfl)
    · exact (hm'.regs .r12 _ s3).trans ((load_eq (r := 1) rfl hpre.cMap (by decide)).trans rfl)
    · exact (hm'.regs .r13 _ s4).trans ((load_eq (r := 1) rfl hpre.cMap (by decide)).trans rfl)
    · refine (hm'.regs .r14 _ s5).trans ?_
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (reg m .rsi).isLt).symm)
    · exact (hm'.regs .rsp _ s2).trans (eval_ptr rfl 8)
    · exact (hfr _ st' _ hm' hww1 (by decide)).mono fun q h => .inl h
    · exact hm'.regs .r15 _ s6

end

end

end X86.Pilot.NC18Entry

namespace X86.Pilot.NC18Row

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry

@[expose] public section

section
variable [XHostV]

/-- **The row head**: the first search started, or its last step for one formula. -/
theorem rowStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState)
    (hR : Row k m r st) :
    Eventually (wstep (Wt m)) (fun st' => Srch k m r 0 (nF m) st' ∨ Last k m r st') st := by
  have hfx := hR.fx
  have hk := hfx.cf.kept
  have hr : r ≤ hiN m := Nat.le_of_lt hfx.lt
  obtain ⟨bM, bW⟩ := mapB hpre hk
  let E := Env.ofMachine st.data [(B m, 360), (atP m, 8), (hdrP m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨bM, bW⟩, ⟨hpre.aMap.of_kept hk, hpre.aNw⟩, ⟨hpre.hMap.of_kept hk, hpre.hNw⟩, trivial⟩
    (sepR hpre)
  have hm : Match E SR st.data := by
    have h0 : Match E (init [360, 8, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm,
        hfx.rbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show E.load 1 0 8 = E.base 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := hdrP m) (n := 24) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    have := load_eq (m := st.data) (R := [(B m, 360), (atP m, 8), (hdrP m, 24)]) (vars := fun _ => 0) (ret := 0)
      (r := 1) rfl (hpre.aMap.of_kept hk) (off := 0) (by decide)
    rw [this, BitVec.add_zero]
    exact atW hpre hr hfx.fr
  ok_split wR_ok with r0 b0 k0 m0 r2 b2 k2 m2
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at r0 r2
  obtain ⟨a0, c0, s0, rb0, p0⟩ := r0
  obtain ⟨a2, c2, d2, s2, rb2, p2⟩ := r2
  have hn : E.load 2 16 8 = BitVec.ofNat 64 (nF m) := by
    rw [load_eq (r := 2) rfl (hpre.hMap.of_kept hk) (by decide), hdrW hpre hr hfx.fr (by decide)]
    exact (toN _).symm
  have hs : E.load 2 8 8 = fsP m := by
    rw [load_eq (r := 2) rfl (hpre.hMap.of_kept hk) (by decide), hdrW hpre hr hfx.fr (by decide)]
    rfl
  have hp8 : (Sym.bin .mul .W64 (.reg .r14) (.lit 8)).eval E = BitVec.ofNat 64 (8 * r) := by
    show BinOp.apply .mul .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 8) = _
    rw [show st.data.regs.get64 .r14 = _ from hfx.r14, mul8]
  have hnL := nF_lt m
  have hnP := hpre.nPos
  simp only [NC18Walks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at k0 k2
  obtain ⟨k12, k13, k14, k15⟩ := k0
  obtain ⟨l12, l13, l14, l15⟩ := k2
  refine walk_thenW hp wR hwf (by walk_ret)
    (allWithin_cov wR wR_w (fun _ h => by simp at h)) hR.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- One formula.
    have h1 : nF m = 1 := by
      have := hc.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, hn, beq_iff_eq] at this
      have := congrArg BitVec.toNat this
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hd := Match.dmem_eq hm' hwf m0
    refine ⟨hpc', Fix.of_eq hfx hd hm'.df ((hm'.regs .rbx _ b0).trans ((ptr0 rfl).trans hfx.rbx.symm))
      (hm'.regs .r12 _ k12) (hm'.regs .r13 _ k13) (hm'.regs .r14 _ k14)
      ((hm'.regs .rsp _ p0).trans ((eval_ptr rfl 8).trans hfx.rsp.symm)),
      (hm'.regs .r15 _ k15).trans hR.r15, (hm'.regs .rsi _ s0).trans hs, (hm'.regs .rax _ a0).trans hn,
      (hm'.regs .rbp _ rb0).trans hp8, (hm'.regs .rcx _ c0).trans ?_⟩
    rw [h1]
    rfl
  · -- No formula: refuted.
    exfalso
    have := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, hn, BitVec.and_self,
      beq_iff_eq] at this
    have := congrArg BitVec.toNat this
    simp only [BitVec.toNat_ofNat] at this
    omega
  · -- The search.
    have h2 : 2 ≤ nF m := by
      have q1 := hc.1
      have q2 := hc.2.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, hn, BitVec.and_self] at q1 q2
      have e1 : BitVec.ofNat 64 (nF m) ≠ 0#64 := by simpa using q1
      have e2 : BitVec.ofNat 64 (nF m) ≠ BitVec.ofNat 64 1 := by simpa using q2
      have f1 : nF m ≠ 0 := fun h => e1 (by rw [h])
      have f2 : nF m ≠ 1 := fun h => e2 (by rw [h])
      omega
    have hd := Match.dmem_eq hm' hwf m2
    refine ⟨hpc', Fix.of_eq hfx hd hm'.df ((hm'.regs .rbx _ b2).trans ((ptr0 rfl).trans hfx.rbx.symm))
      (hm'.regs .r12 _ l12) (hm'.regs .r13 _ l13) (hm'.regs .r14 _ l14)
      ((hm'.regs .rsp _ p2).trans ((eval_ptr rfl 8).trans hfx.rsp.symm)),
      (hm'.regs .r15 _ l15).trans hR.r15, (hm'.regs .rsi _ s2).trans hs, (hm'.regs .rax _ a2).trans hn,
      (hm'.regs .rbp _ rb2).trans hp8, (hm'.regs .rcx _ c2).trans rfl, (hm'.regs .rdx _ d2).trans hn,
      ⟨nF m, rfl, by omega⟩, h2, by omega⟩

end

end

end X86.Pilot.NC18Row

namespace X86.Pilot.NC18Turn

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Cfg

@[expose] public section

section
variable [XHostV]

/-- **A halving turn**: to the head with fewer formulas left, or to the last step. -/
theorem srchStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r base size : Nat}
    (st : MachineState) (hS : Srch k m r base size st) :
    Eventually (wstep (Wt m)) (fun st' => (∃ b' s', Srch k m r b' s' st' ∧ s' < size) ∨ Last k m r st') st := by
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
  refine walk_thenW hp wS hwf (by walk_ret)
    (allWithin_cov wS wS_w (fun _ h => by simp at h)) hS.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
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

/-- **The last step**: `at(8r)` found. -/
theorem lastStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState)
    (hL : Last k m r st) : Eventually (wstep (Wt m)) (Disp k m r) st := by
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
  refine walk_thenW hp wF hwf (by walk_ret)
    (allWithin_cov wF wF_w (fun _ h => by simp at h)) hL.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_,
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

end

end X86.Pilot.NC18Turn

namespace X86.Pilot.NC18Call

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Cfg

@[expose] public section

section
variable [XHostV]

/-- **A call to `leaves`** for formula `f` at row `z`, from the frame with RSP at `B`, its output at `B + 40`. -/
theorem leavesCallW {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    (hpre : Pre m) (hlv : SpecW (Labels.label leavesL) LeavesModel.Pre LeavesModel.Wt LeavesModel.Post)
    (hpc : Stop.Ok env k st (.call leavesL i)) {r : Nat} (hr : r ≤ hiN m) (hcf : CallFrame m (B m) (ws m) st.data)
    (hfr : SameOutside m.dmem st.data.dmem (Xk m r)) {f : Nat} (hf : f < nF m) {z : BitVec 64}
    (hsp : rspOf st.data = B m) (hdi : reg st.data .rdi = B m + BitVec.ofNat 64 40) (hsi : reg st.data .rsi = fA m f)
    (hdx : reg st.data .rdx = colsW m) (hcx : reg st.data .rcx = ncolsW m) (h8 : reg st.data .r8 = z)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + BitVec.ofNat 64 8 →
      CallFrame m (B m) (ws m) st'.data → (∀ q, calleeSaved q = true → reg st'.data q = reg st.data q) →
      SameOutside m.dmem st'.data.dmem (Xk m r) →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange (B m + BitVec.ofNat 64 40) 128 q ∨
        InRange (B m - BitVec.ofNat 64 1104) 1104 q) →
      (∀ e < 8, ∀ c < 2, word st'.data.dmem (B m + BitVec.ofNat 64 (40 + 16 * e + 8 * c)) =
        LeavesModel.leafW (vm m f z) e c) → Eventually (wstep (Wt m)) R st') :
    Eventually (wstep (Wt m)) R st := by
  obtain ⟨vdi, vsi, vdx, vcx, v8, vsp⟩ := vm_reg m f z
  have hsame : NC18Leaves.Same (vm m f z) st.data (X m) := by
    refine ⟨fun q hq => ?_, ?_, (hpre.lv f hf z).2⟩
    · simp only [NC18Leaves.args, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hdi, vdi, b40 hpre]
      · rw [hsi, vsi]
      · rw [hdx, vdx]
      · rw [hcx, vcx]
      · rw [h8, v8]
      · exact hsp.trans vsp.symm
    · rw [vm_dmem]
      exact hfr.mono fun q h => h.elim (fun h => .inl (h.mono (by decide)))
        fun h => .inr (h.mono (by unfold outN; omega))
  have hP : LeavesModel.Pre st.data := hsame.e_pre (by rw [vm_dmem]; exact hcf.kept)
    (by rw [vm_df]; exact hcf.df) (hpre.lv f hf z).1
  have hT : LeavesModel.T st.data = B m - BitVec.ofNat 64 1104 := by unfold LeavesModel.T; rw [hsp]
  have hO : LeavesModel.outP st.data = B m + BitVec.ofNat 64 40 := hdi
  refine CallFrame.stepW hcf hpc hlv hP (fun p h => lvWin hpre p (by simp only [LeavesModel.Wt, hT, hO] at h; exact h))
    (X := fun q => InRange (B m + BitVec.ofNat 64 40) 128 q ∨ InRange (B m - BitVec.ofNat 64 1104) 1104 q)
    (fun d' hq => ⟨by rw [← hT, ← hO]; exact hq.2.1, hq.2.2⟩) (ws_off hpre)
    fun st' hpc' hsp' hq hcf' hcs' => ?_
  obtain ⟨hw, hf', -⟩ := hq
  rw [hT, hO] at hf'
  have hb := (mapB hpre (Kept.refl _)).2
  have hfr' : SameOutside m.dmem st'.data.dmem (Xk m r) := (hfr.trans hf').mono fun q h => h.elim id fun h => by
    refine .inl ?_
    rcases h with h | h
    · exact inK hpre h (by omega)
    · obtain ⟨g1, g2, -, -⟩ := geo hpre
      rw [tK hpre] at h
      exact h.mono (by omega)
  refine cont st' hpc' (by rw [hsp', hsp]) hcf' hcs' hfr' hf' fun e he c hc => ?_
  rw [show 40 + 16 * e + 8 * c = 40 + (16 * e + 8 * c) by omega, add_ofNat_add, ← hO, hw e he c hc]
  exact hsame.e_leafW he hc

end

end

end X86.Pilot.NC18Call

namespace X86.Pilot.NC18Disp

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Cfg

@[expose] public section

section
variable [XHostV]

/-- **The dispatch**: the row by one call for a block of eight rows or more, else the lanes. -/
theorem dispStepW {k : Nat} (hp : Placed code k)
    (hlv : SpecW (Labels.label leavesL) LeavesModel.Pre LeavesModel.Wt LeavesModel.Post)
    {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState) (hD : Disp k m r st) :
    Eventually (wstep (Wt m)) (fun st' => After1 k m r st' ∨ Lane k m r 0 st') st := by
  have hfx := hD.fx
  have hk := hfx.cf.kept
  have hr : r ≤ hiN m := Nat.le_of_lt hfx.lt
  obtain ⟨hfn, hof⟩ := hsB hpre (8 * r)
  rw [← fi_eq hpre] at hfn hof
  have hrc0 := hD.rcx
  obtain ⟨f, hfe⟩ : ∃ f, fi m (8 * r) = f := ⟨_, rfl⟩
  rw [hfe] at hfn hof hrc0
  obtain ⟨bM, bW⟩ := mapB hpre hk
  obtain ⟨fM, fNw, -, -⟩ := mapF hpre hk hfn
  let E := Env.ofMachine st.data [(B m, 360), (fA m f, 64)] (fun _ => 0) (Host.addrOf (k + 65)).toBitVec
  have eR : ∀ q, E.regs q = reg st.data q := fun _ => rfl
  have hwf : E.WF := Env.wf_of ⟨⟨bM, bW⟩, ⟨fM, fNw⟩, trivial⟩ (List.pairwise_pair.mpr (apF hpre hfn))
  have hm : Match E S54 st.data := by
    have h0 : Match E (init [360, 64] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := fA m f) (n := 64) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      simp only [baseS, Sym.eval, eR]
      rw [hD.rsi, hrc0]
      exact baseE f
    · rw [Env.base_eq (b := fA m f) (n := 64) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      simp only [base2S, Sym.eval, eR]
      rw [hD.rsi, hrc0]
      exact base2E f
  have hsz : E.load 1 32 8 = BitVec.ofNat 64 (size m f) := by
    rw [load_eq (r := 1) rfl fM (by decide), fW hpre hr hfx.fr hfn (by decide)]
    exact (toN _).symm
  have ho := offE hpre hfx hfn (E := E) rfl
  have hszL : size m f < 2 ^ 64 := (word m.dmem _).isLt
  ok_split wG_ok with k0 sp0 r150 mm0 rg1 kp1 ww1
  ok_split wG_rsi with hsi1
  simp only [NC18Walks.keeps, regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at k0 rg1 kp1
  obtain ⟨ksi, kbp, kbx, k12, k13, k14⟩ := k0
  obtain ⟨cx1, dx1, di1, sp1, r81⟩ := rg1
  obtain ⟨lbx, l12, l13, l14, l15⟩ := kp1
  refine walk_thenW hp wG hwf (by walk_ret)
    (allWithin_box wG wG_w (r := 0) (lo := 0) (hi := 352) rfl (by decide) (covF hpre)) hD.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have hle : (SBool.or (.cmp .ult .W64 (.load 1 32 8) (.lit 7)) (.cmp .eq .W64 (.load 1 32 8) (.lit 7))).eval E =
        true := hc.1
    rw [ev_le E _ (by decide), show (Sym.load 1 32 8).eval E = E.load 1 32 8 from rfl, hsz, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hszL] at hle
    have hs7 : size m f < 8 := by simpa [Nat.lt_succ_iff] using hle
    exact ⟨hpc', Fix.of_eq hfx (Match.dmem_eq hm' hwf mm0) hm'.df (hm'.regs .rbx _ kbx) (hm'.regs .r12 _ k12)
      (hm'.regs .r13 _ k13) (hm'.regs .r14 _ k14) ((hm'.regs .rsp _ sp0).trans ((eval_ptr rfl 8).trans hfx.rsp.symm)),
      by decide, (hm'.regs .r15 _ r150), (hm'.regs .rbp _ kbp).trans hD.rbp, by rw [hfe]; exact hs7,
      fun l hl => absurd hl (by omega)⟩
  · have hle : (SBool.or (.cmp .ult .W64 (.load 1 32 8) (.lit 7)) (.cmp .eq .W64 (.load 1 32 8) (.lit 7))).eval E =
        false := hc.1
    rw [ev_le E _ (by decide), show (Sym.load 1 32 8).eval E = E.load 1 32 8 from rfl, hsz, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hszL] at hle
    have hs8 : 8 ≤ size m f := by simp only [decide_eq_false_iff_not, Nat.not_le] at hle; omega
    have hcf1 : CallFrame m (B m) (ws m) st'.data :=
      hfx.cf.walk hm' hwf ww1 (r := 0) (sz := 360) rfl rfl fun q hq hne => by
        simp only [List.mem_singleton] at hq
        subst hq
        exact absurd rfl hne
    have hf1 : SameOutside st.data.dmem st'.data.dmem (InRange (B m + BitVec.ofNat 64 0) 8) :=
      hm'.sameOutside_range hwf ww1 (r := 0) (sz := 360) (lo := 0) (hi := 8) rfl (bW.mono (by omega)) (by decide)
    have hfr1 : SameOutside m.dmem st'.data.dmem (Xk m r) := (hfx.fr.trans hf1).mono fun q h =>
      h.elim id fun h => .inl (inK hpre h (by omega))
    have h8r : 8 * r < 2 ^ 64 := by have := hfx.lt; have := hpre.hiLt; omega
    have hz : reg st'.data .r8 = zOf m (8 * r) := by
      refine (hm'.regs .r8 _ r81).trans ?_
      simp only [Sym.eval, eR, ho, hD.rbp]
      rw [subN hof]
      unfold zOf
      rw [hfe]
    have hW16 : E.load 0 16 8 = colsW m := by
      rw [load_eq (r := 0) rfl bM (by decide)]
      exact hfx.cf.word_at (by simp [ws])
    have hsi : reg st'.data .rsi = fA m f := by
      refine (hm'.regs .rsi _ hsi1).trans ?_
      simp only [base2S, Sym.eval, eR]
      rw [hD.rsi, hrc0]
      exact base2E f
    refine leavesCallW hpre hlv hpc' hr hcf1 hfr1 hfn (z := zOf m (8 * r))
      ((hm'.regs .rsp _ sp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
      ((hm'.regs .rdi _ di1).trans (eval_ptr rfl 40)) hsi ((hm'.regs .rdx _ dx1).trans hW16)
      ((hm'.regs .rcx _ cx1).trans hfx.r12) hz fun st2 hpc2 hsp2 hcf2 hcs2 hfr2 hf2 hw2 => .done _ (.inl ?_)
    have hr1 : ∀ q, calleeSaved q = true → reg st'.data q = reg st.data q →
        reg st2.data q = reg st.data q := fun q hq h => (hcs2 q hq).trans h
    have hd1 := done_keep hpre hr hfx.done hf1 fun q h => inK360 hpre (h.widen0 (by omega) bW)
    refine ⟨hpc2, ⟨hcf2, (hr1 .rbx rfl (hm'.regs .rbx _ lbx)).trans hfx.rbx,
      (hr1 .r12 rfl (hm'.regs .r12 _ l12)).trans hfx.r12, (hr1 .r13 rfl (hm'.regs .r13 _ l13)).trans hfx.r13,
      (hr1 .r14 rfl (hm'.regs .r14 _ l14)).trans hfx.r14, hsp2, hfx.ge, hfx.lt,
      done_keep hpre hr hd1 hf2 fun q h => ?_, hfr2⟩, (hr1 .r15 rfl (hm'.regs .r15 _ l15)).trans hD.r15,
      fun e he c hc => ?_⟩
    · rcases h with h | h
      · exact inK360 hpre (h.widen (by omega) bW (by decide))
      · rw [tK hpre] at h
        exact h.mono (by omega)
    · rw [hw2 e he c hc, rowW, hfe]
      simp only [hs8, ↓reduceIte]

end

end

end X86.Pilot.NC18Disp

namespace X86.Pilot.NC18After

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Cfg

@[expose] public section

section
variable [XHostV]

/-- **The row's call's leaves out**: into `out[r]`, to row `r + 1`'s head or the return. -/
theorem after1StepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState)
    (hA : After1 k m r st) : Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ Row k m (r + 1) st') st := by
  have hfx := hA.fx
  have hk := hfx.cf.kept
  have h1 := hfx.ge
  have h2 := hfx.lt
  obtain ⟨bM, bW⟩ := mapB hpre hk
  obtain ⟨rM, rNw, -, -⟩ := mapRow hpre hk h1 h2
  let E := Env.ofMachine st.data [(B m, 360), (rowP m r, 128)] (fun _ => 0) 0
  have eR : ∀ q, E.regs q = reg st.data q := fun _ => rfl
  have hwf : E.WF := Env.wf_of ⟨⟨bM, bW⟩, ⟨rM, rNw⟩, trivial⟩ (List.pairwise_pair.mpr (apRow hpre h1 h2))
  have hl32 : E.load 0 32 8 = outB m := by
    rw [load_eq (r := 0) rfl bM (by decide)]
    exact hfx.cf.word_at (by simp [ws])
  have hm : Match E S65 st.data := by
    have h0 : Match E (init [360, 128] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := rowP m r) (n := 128) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    exact rowE hl32 ((eR _).trans hfx.r14)
  have hsrc : ∀ e < 8, ∀ c < 2, (Sym.load 0 (40 + 8 * (2 * e + c)) 8).eval E = rowW m r e c := by
    intro e he c hc
    show E.load 0 (40 + 8 * (2 * e + c)) 8 = _
    rw [load_eq (r := 0) rfl bM (by omega), show 40 + 8 * (2 * e + c) = 40 + 16 * e + 8 * c by omega]
    exact hA.lv e he c hc
  ok_split wB_ok with rg0 kp0 row0 ww0 rr0 sp1 pop1 row1 ww1 rr1
  simp only [regsAre, NC18Walks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at rg0 kp0
  obtain ⟨r140, sp0⟩ := rg0
  obtain ⟨kbx, k12, k13, k15⟩ := kp0
  have hnext : ∀ (S : SState) (st' : MachineState), Match E S st'.data → writesWithin S [(1, 0, 128)] = true →
      S.regions = [360, 128] → rowOk S 1 (fun i => .load 0 (40 + 8 * i) 8) = true →
      CallFrame m (B m) (ws m) st'.data ∧
      (∀ k', loN m ≤ k' → k' < r + 1 → ∀ e < 8, ∀ c < 2, word st'.data.dmem (rowA m k' e c) = rowW m k' e c) ∧
      SameOutside m.dmem st'.data.dmem (Xk m (r + 1)) := by
    intro S st' hm' hww hrr hrow
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (rowP m r + BitVec.ofNat 64 0) 128) :=
      hm'.sameOutside_range hwf hww (r := 1) (sz := 128) (lo := 0) (hi := 128) rfl rNw (by decide)
    rw [BitVec.add_zero] at hf
    refine ⟨hfx.cf.walk hm' hwf hww (r := 0) (sz := 360) rfl rfl fun q hq hne b sz' hb => ?_,
      fixNext hpre hfx (hf.mono fun q h => .inr h) (rowW_of hwf hm' (by rw [hrr]; rfl) rfl hrow hsrc)⟩
    simp only [List.mem_singleton] at hq
    subst hq
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    rw [← hb.1]
    exact (apRow hpre h1 h2).symm
  have hend : ∀ b : Bool, (endS (.reg .r15)).eval E = b → (b = true ↔ r + 1 ≠ hiN m) := by
    intro b hb
    have hr1 : r + 1 < 2 ^ 64 := by have := hpre.hiLt; omega
    simp only [endS, k1, SBool.eval, CmpOp.apply, low_W64, Sym.eval, eR, hfx.r14, hA.r15, addN] at hb
    rw [← hb]
    constructor
    · intro h he
      rw [he] at h
      simp [hiN] at h
    · intro h
      have : BitVec.ofNat 64 (r + 1) ≠ reg m .rdx := fun he => h (by
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1] at this
        exact this)
      simp [this]
  refine walk_thenW hp wB hwf (by walk_ret)
    (allWithin_box wB wB_w (r := 1) (lo := 0) (hi := 128) rfl (by decide) (covRow hpre h1 h2)) hA.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hne := (hend _ hc.1).mp rfl
    obtain ⟨hcf, hd, hf⟩ := hnext _ st' hm' ww0 rr0 row0
    refine ⟨hpc', ⟨hcf, (hm'.regs .rbx _ kbx).trans hfx.rbx, (hm'.regs .r12 _ k12).trans hfx.r12,
      (hm'.regs .r13 _ k13).trans hfx.r13, (hm'.regs .r14 _ r140).trans ?_,
      (hm'.regs .rsp _ sp0).trans (eval_ptr rfl 8), by omega, by omega, hd, hf⟩, (hm'.regs .r15 _ k15).trans hA.r15⟩
    simp only [k1, Sym.eval, eR, hfx.r14, addN]
  · have heq : r + 1 = hiN m := by
      have := hend _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hcf, hd, hf⟩ := hnext _ st' hm' ww1 rr1 row1
    obtain ⟨e1, e2, e3⟩ := exitOk hpre hfx.cf rfl hm' hpc' sp1 pop1
    refine ⟨e1, e2, post_of (fun k' g1 g2 => hd k' g1 (by omega)) (by rw [← heq]; exact hf) ⟨e3, hcf.kept, ?_⟩⟩
    exact hcf.df.trans rfl

end

end

end X86.Pilot.NC18After
