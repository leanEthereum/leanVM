module

public import X86.Pilot.NC35FinRing735
import all X86.Pilot.NC35FinRingWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): a sum's slices stored

From 740 at sum `j` (`R740`): the eight reduced elements copied to frame `3744 + 128 j` (the walk family `w740`), to the
next sum's head (735) or, past the last, the 64 slices copied to frame 4768 by `memcpy` (760) (`s740`); with
`s735a`, the step `S735` (`s735`).
-/

namespace X86.Pilot.NC35FinRing740

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs
open X86.Pilot.NC35FinKit X86.Pilot.NC35FinRingKit X86.Pilot.NC35FinRingWalks X86.Pilot.NC35FinRing735

@[expose] public section

variable [AllocModel] [XHost]

theorem matchJ {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = G m) {j : Nat}
    (h12 : d.regs.get64 .r12 = BitVec.ofNat 64 (128 * j)) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    Match (Env.ofMachine d [(F m, 5920)] vars ret) (W740 j) d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hrsp : d.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  match_with using [W740] [hrsp, h12] [hal]

/-- **A sum's slices stored** (740 to 735 or 760). -/
theorem s740 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} {b j : Nat}
    (st : MachineState) (hR : R740 k m t d0 A rc rp b j st) :
    Eventually stepX (fun st' => C735 k m t d0 A rc rp b (j + 1) st' ∨ C760 k m t d0 A rc rp b st')
      st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hR.fb
  have hk := hF.bd.k0.trans hF.bd.kp
  have hj := hR.jlt
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 760)).toBitVec
  have hwf : E.WF := envF hpre hk _ _
  have hm : Match E (W740 j) st.data := matchJ hpre hF.bd.rsp hR.r12 _ _
  have hok := j_ok j hj
  unfold jOk at hok
  split at hok
  rotate_left
  · exact absurd hok Bool.false_ne_true
  rename_i lf hlf
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hcp, hrg⟩, hkp⟩, hif⟩ := hok
  have hrg' : lf.S.regions = [5920] := beq_iff_eq.mp hrg
  have hcp' : ∀ i < 16, loadSym lf.S.mem 0 (3776 + 128 * j + 8 * i) 8 = .load 0 (4800 + 8 * i) 8 := fun i hi =>
    beq_iff_eq.mp (List.all_eq_true.mp hcp i (List.mem_range.mpr hi))
  -- the slices `< 8 (j + 1)` after the walk, given the earlier ones kept
  have hsl1 : ∀ st1 : MachineState, Match E lf.S st1.data → (∀ n < 8 * j, ∀ c < 2,
      fwd m st1.data.dmem (3744 + 16 * n + 8 * c) = fwd m st.data.dmem (3744 + 16 * n + 8 * c)) →
      ∀ n < 8 * (j + 1), ∀ c < 2, fwd m st1.data.dmem (3744 + 16 * n + 8 * c) = slice (rnB m t b) n c := by
    intro st1 hm1 hpres n hn c hc
    by_cases hn' : n < 8 * j
    · rw [hpres n hn' c hc]; exact hR.sl n hn' c hc
    · have ho := hR.out (n - 8 * j) (by omega_only [hn, hn']) c hc
      rw [show 8 * j + (n - 8 * j) = n by omega_only [hn']] at ho
      rw [fwdW hm1 hwf hrg' _ (by omega_only [hn, hj, hc]),
        show 3744 + 16 * n + 8 * c + 32 = 3776 + 128 * j + 8 * (2 * (n - 8 * j) + c) by omega_only [hn'],
        hcp' _ (by omega_only [hn, hn', hc])]
      show E.load 0 (4800 + 8 * (2 * (n - 8 * j) + c)) 8 = _
      rw [show 4800 + 8 * (2 * (n - 8 * j) + c) = 4768 + 16 * (n - 8 * j) + 8 * c + 32 by omega_only [],
        ldF hpre hk _ (by omega_only [hn, hn', hc]), ho]
  by_cases hj7 : j < 7
  · simp only [hj7, ↓reduceIte] at hif
    ok_split hif with hstop hsi h12 hsp hkp2 hww
    walk_open hp hlf hwf hR.pc hm stops [hstop] [] [] as st1 hm1 hc1 hpc1
    have hk1 := hm1.kept hwf
    have hfp := walk_win hpre (frR hm1 hwf hww (r := 0) rfl rfl) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]; omega_only [hj7])
    have hfc : SameOutside st.data.dmem st1.data.dmem (InWin m [(3744, 4768)]) := win_cover hfp fun w hw => by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; exact ⟨_, .head _, by omega_only [], by omega_only [hj7], by omega_only []⟩
    have hav : ∀ o, o + 8 ≤ 3744 → ∀ w ∈ [(3744, 4768)], o + 8 ≤ w.1 ∨ w.2 ≤ o := fun o ho w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact .inl ho
    have hr : ∀ q ∈ [Reg64.rbp, .r15, .r13], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact reg_all hm1 hkp (.head _)
      · exact reg_all hm1 hkp (.tail _ (.head _))
      · exact reg_all hm1 hkp2 (.head _)
    refine .done _ (.inl ⟨hpc1, fb_win hpre hF hfc (by decide) hk1 hm1.df
      ((reg_of hm1 hsp).trans ((eval_ptr rfl 32).trans (f32 m))) ((hr .rbp (.head _)).trans hF.bd.rbp)
      ((hr .r15 (by simp)).trans hF.bd.r15), hR.lt, by omega_only [hj7],
      (reg_of hm1 h12).trans (congrArg (BitVec.ofNat 64) (by omega_only [])), (reg_of hm1 hsi).trans hR.r14,
      (hr .r13 (by simp)).trans hR.r13, ws_win hpre hfc hR.wr [96, 224, 256, 416, 128] rfl (by decide),
      fun i hi => (fwd_winP hpre hfc (by omega_only [hi]) (hav _ (by omega_only [hi]))).trans (hR.cp i hi),
      hsl1 st1 hm1 fun n hn c hc => fwd_winP hpre hfp (by omega_only [hn, hc, hj]) fun w hw => by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw; exact .inl (by omega_only [hn, hc]),
      row_win hpre hF hfc hR.row⟩)
  · have hj7' : j = 7 := by omega_only [hj, hj7]
    simp only [hj7, ↓reduceIte] at hif
    ok_split hif with hstop hbx hdx hsi hdi hsp h13 h14 hww
    walk_open hp hlf hwf hR.pc hm stops [hstop] [] [] as st1 hm1 hc1 hpc1
    have hk1 := hm1.kept hwf
    have hf1 := walkW hpre hm1 hwf hww (by decide) (by decide)
    have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
    have hsp1n : (rspOf st1.data).toNat + 8 = (G m).toNat := by
      rw [hsp1, f_add hpre (by decide)]; omega_only [f0, g3]
    have hdst : Memcpy.dst st1.data = G m + BitVec.ofNat 64 4768 := (reg_of hm1 hdi).trans hR.r13
    have hsrc : Memcpy.src st1.data = G m + BitVec.ofNat 64 3744 :=
      (reg_of hm1 hsi).trans ((eval_ptr rfl 3776).trans (f_g m 3744))
    have hlen : Memcpy.len st1.data = 1024 := by
      show (st1.data.regs.get64 .rdx).toNat = _
      rw [reg_of hm1 hdx]; rfl
    have hdf1 : st1.data.df = false := hm1.df.trans (hF.bd.cf.df.trans hpre.df)
    obtain ⟨sM, sN, sd, sz⟩ := mc_src hpre (hk.trans hk1) (o := 4768) (a := 3744) (n := 1024) (by decide)
      (by decide) hsrc (.inr (by decide)) hsp1n
    have hP1 := mc_pre hpre (hk.trans hk1) (by decide) hdst hlen hsp1n hdf1 sM sN sd sz
    refine call_leaf hpc1 hmc hP1 fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨hby, -, hf2, hsv2⟩ := hQ
    have hf2' : SameOutside st1.data.dmem st2.data.dmem (InWin m [(4768, 4768 + 1024)]) :=
      hf2.mono fun q h => call_win hpre (by decide) hsp1n q (by rw [hdst, hlen] at h; exact h)
    have hf : SameOutside st.data.dmem st2.data.dmem (InWin m ([(0, 0), (4640, 4768)] ++ [(4768, 4768 + 1024)])) :=
      win_app hf1 hf2'
    have hr : ∀ q ∈ [Reg64.rbp, .r15], st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
      have hcq : calleeSaved q = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl
      rw [hsv2.1 q hcq]; exact reg_all hm1 hkp hq
    have h96 : E.load 0 128 8 = BitVec.ofNat 64 b := (ldF hpre hk 96 (by decide)).trans (hR.wr _ (.head _))
    have hbl : b < 2 ^ 64 := by
      have h1 : rgN m < 2 ^ 64 := (ew m (tmP m) 64).isLt
      have h2 := hR.lt
      omega_only [h1, h2]
    refine .done _ (.inr ⟨hpc2, fb_win hpre hF hf (by decide) (hk1.trans hsv2.2.1) (hsv2.2.2.trans hm1.df)
      ((rsp_back hsp1 hsp2).trans (f32 m)) ((hr .rbp (.head _)).trans hF.bd.rbp)
      ((hr .r15 (by simp)).trans hF.bd.r15), hR.lt, ?_, ?_, ?_, ws_win hpre hf hR.wr [96, 224, 256, 416, 128] rfl
      (by decide), ?_, row_win hpre hF hf hR.row⟩)
    · rw [hsv2.1 .rbx rfl, reg_of hm1 hbx]; exact h96
    · rw [hsv2.1 .r14 rfl, reg_of hm1 h14]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [h96]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
      omega_only [hbl]
    · rw [hsv2.1 .r13 rfl, reg_of hm1 h13]; exact (eval_ptr rfl 3776).trans (f_g m 3744)
    · intro n hn c hc
      have hdM : Mapped st2.data.dmem (Memcpy.dst st1.data) (Memcpy.len st1.data) := hP1.dMap.of_kept hsv2.2.1
      have hs := hsl1 st1 hm1 (fun n hn c hc => fwd_winP hpre hf1 (by omega_only [hn, hc, hj]) fun w hw => by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hj7'
        rcases hw with rfl | rfl
        · exact .inr (by omega_only [])
        · exact .inl (by omega_only [hn, hc])) n (by omega_only [hn, hj7']) c hc
      unfold fwd at hs ⊢
      rw [show 4768 + 16 * n + 8 * c = 4768 + (16 * n + 8 * c) by omega_only [], ← add_off, ← hdst,
        word_of_bytesOf hby hP1.sMap hdM (by rw [hlen]; omega_only [hn, hc]), hsrc, add_off,
        show 3744 + (16 * n + 8 * c) = 3744 + 16 * n + 8 * c by omega_only []]
      exact hs

/-- **A sum reduced** (735 to 735 or 760). -/
theorem s735 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) : S735 k :=
  fun _ hpre hP _ _ _ _ _ _ _ st hC => Eventually.bind (s735a hp hred hpre hP st hC) fun st' h => s740 hp hmc hpre st' h

end

end X86.Pilot.NC35FinRing740
