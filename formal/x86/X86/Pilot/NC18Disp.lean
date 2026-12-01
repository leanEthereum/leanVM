module

public import X86.Pilot.NC18Call

/-!
# `build_leaves`' pool task: the dispatch

`rowsK`: the rows miss the stack, so the rows written survive the walks and calls (`done_keep`). `dispStep`: the
formula `at(8r)`; a block of eight rows or more gives the row by one call (`After1`), else the lanes start (`Lane`).
-/

namespace X86.Pilot.NC18Disp

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Cfg

@[expose] public section

variable [XHostV]

/-- A row's word misses the stack. -/
theorem rowsK {m : MachineData} (hpre : Pre m) {k' e c : Nat} (h1 : loN m ≤ k') (h2 : k' < hiN m) (he : e < 8)
    (hc : c < 2) : ∀ j < 8, ¬InRange (K m) 1464 (rowA m k' e c + BitVec.ofNat 64 j) := by
  intro j hj
  obtain ⟨-, n, a, -⟩ := mapRow hpre (Kept.refl _) h1 h2
  rw [rowA_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact not_inRange_of_apart a n (hpre.kNw) (by omega)

/-- The rows written survive a change inside the stack. -/
theorem done_keep {m d d' : MachineData} (hpre : Pre m) {r : Nat} (hr : r ≤ hiN m)
    (hd : ∀ k', loN m ≤ k' → k' < r → ∀ e < 8, ∀ c < 2, word d.dmem (rowA m k' e c) = rowW m k' e c)
    {Y : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem Y) (hY : ∀ q, Y q → InRange (K m) 1464 q) :
    ∀ k', loN m ≤ k' → k' < r → ∀ e < 8, ∀ c < 2, word d'.dmem (rowA m k' e c) = rowW m k' e c :=
  fun k' h1 h2 e he c hc => by
    rw [hf.word fun j hj hy => rowsK hpre h1 (by omega) he hc j hj (hY _ hy)]
    exact hd k' h1 h2 e he c hc

/-- The frame's region, numbered. -/
theorem inK360 {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 360 q) : InRange (K m) 1464 q := by
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  have hb := (mapB hpre (Kept.refl _)).2
  unfold NoWrap at hb
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by omega)]
  omega

omit [XHostV] in
theorem ev_le [Labels] (E : Env) (x : Sym) {n : Nat} (hn : n < 2 ^ 64) :
    (SBool.or (.cmp .ult .W64 x (.lit n)) (.cmp .eq .W64 x (.lit n))).eval E = decide ((x.eval E).toNat ≤ n) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Sym.eval, BitVec.toNat_ofNat]
  generalize x.eval E = a
  have hb : (a == BitVec.ofNat 64 n) = decide (a.toNat = n) := by
    by_cases h : a = BitVec.ofNat 64 n
    · subst h
      simp [Nat.mod_eq_of_lt hn]
    · have : a.toNat ≠ n := fun h' => h (BitVec.eq_of_toNat_eq (by rw [h', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]))
      simp [h, this]
  rw [hb, Nat.mod_eq_of_lt hn]
  by_cases h1 : a.toNat < n <;> by_cases h2 : a.toNat = n <;> simp [h1, h2] <;> omega

/-- **The dispatch**: the row by one call for a block of eight rows or more, else the lanes. -/
theorem dispStep {k : Nat} (hp : Placed code k) (hlv : Spec (Labels.label leavesL) LeavesModel.Pre LeavesModel.Post)
    {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState) (hD : Disp k m r st) :
    Eventually (stepX) (fun st' => After1 k m r st' ∨ Lane k m r 0 st') st := by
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
  refine walk_then hp wG hwf (by walk_ret) hD.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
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
    refine leavesCall hpre hlv hpc' hr hcf1 hfr1 hfn (z := zOf m (8 * r))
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

end X86.Pilot.NC18Disp
