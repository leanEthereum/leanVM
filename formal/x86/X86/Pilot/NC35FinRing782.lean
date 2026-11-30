module

public import X86.Pilot.NC35FinRingKit
public import X86.Pilot.NC35FinRingBits
public import X86.Pilot.NC35FinRingWalks
import all X86.Pilot.NC35FinRingWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): a slice's bit

From the transposition's inner head (782) with the bits `lo`, `hi` left: the lowest set bit's index (to 790), bit `n`
set at that word of the table, the bit cleared; to 782 with fewer bits, or with none left to the next slice's head
(775) or past the last the table copied to frame 1728 by `memcpy` (809) (`s782`).
-/

namespace X86.Pilot.NC35FinRing782

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinRingKit X86.Pilot.NC35FinRingWalks
open X86.Pilot.NC35FinRingBits

@[expose] public section

variable [XHost]

omit [XHost] in
theorem idx_val {lo hi : BitVec 64} (hne : lo ≠ 0 ∨ hi ≠ 0) :
    (if (!(BinOp.apply .and .W64 lo lo == 0#64)) = true then ext .W32 (low .W32 (ext .W64 (low .W64 lo).ctz))
      else ext .W32 (low .W32 (BitVec.ofNat 64 64) + low .W32 (ext .W64 (low .W64 hi).ctz))) =
      BitVec.ofNat 64 (idx lo hi) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  unfold idx
  by_cases hl : lo = 0
  · have hc := ctz_lt64 (hne.resolve_left fun h' => h' hl)
    subst hl
    have hb0 : ((0 : BitVec 64) == 0#64) = true := rfl
    simp only [hb0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    apply BitVec.eq_of_toNat_eq
    simp only [ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  · have hc := ctz_lt64 hl
    have hb : (lo == 0#64) = false := by simpa using hl
    simp only [hb, Bool.not_false, ↓reduceIte, ne_eq, hl, not_false_eq_true]
    apply BitVec.eq_of_toNat_eq
    simp only [ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
    omega

omit [XHost] in
theorem clo_val (lo : BitVec 64) :
    BinOp.apply .and .W64 lo (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615) lo) = clo lo := by
  rw [dec_eq]; simp only [BinOp.apply, low_W64, ext_W64, clo]

omit [XHost] in
theorem chi_val (lo hi : BitVec 64) :
    BinOp.apply .and .W64 hi
      (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615) hi)
      (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) lo then BitVec.ofNat 64 1
        else BitVec.ofNat 64 0)) = chi lo hi := by
  have e1 : BitVec.ofNat 64 1 = 1 := rfl
  rw [dec_eq, addC_eq, e1]
  unfold chi
  by_cases hl : lo = 0
  · simp only [hl, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_zero]
  · simp only [hl, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.sub_add_cancel, BitVec.and_self]

theorem idx_eval {env : Env} {lo hi : BitVec 64} (hd : env.regs .rdx = lo) (hs : env.regs .rsi = hi)
    (hne : lo ≠ 0 ∨ hi ≠ 0) : idxS.eval env = BitVec.ofNat 64 (idx lo hi) := by
  simp only [idxS, Sym.eval, SBool.eval, hd, hs]
  rw [← idx_val hne]
  simp only [CmpOp.apply, UnOp.apply, low_W64, ext_W64, BinOp.apply, BitVec.and_self]

theorem lo_eval {env : Env} {lo : BitVec 64} (hd : env.regs .rdx = lo) : loS.eval env = clo lo := by
  simp only [loS, m1S, Sym.eval, hd]; exact clo_val lo

theorem hi_eval {env : Env} {lo hi : BitVec 64} (hd : env.regs .rdx = lo) (hs : env.regs .rsi = hi) :
    hiS.eval env = chi lo hi := by
  simp only [hiS, m1S, Sym.eval, SBool.eval, hd, hs]; exact chi_val lo hi

theorem slot_eval {env : Env} {i : Nat} {v : BitVec 64} (h9 : env.regs .r9 = BitVec.ofNat 64 i) (hi : i < 128)
    (hdi : env.regs .rdi = v) {k : Nat} (hk : k < 128) :
    (Sym.ite (.cmp .eq .W64 (.reg .r9) (.lit k)) (.bin .or .W64 (.loadx 0 3776 (.bin .mul .W64 (.reg .r9) (.lit 8)) 8)
      (.reg .rdi)) (.load 0 (3776 + 8 * k) 8)).eval env =
      if i = k then env.load 0 (3776 + 8 * i) 8 ||| v else env.load 0 (3776 + 8 * k) 8 := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, h9, hdi]
  have e8 : (BitVec.ofNat 64 i * BitVec.ofNat 64 8).toNat = 8 * i := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    show i % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 = 8 * i
    omega
  rw [e8]
  by_cases h : i = k
  · subst h; simp
  · have hne : (BitVec.ofNat 64 i == BitVec.ofNat 64 k) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      omega
    simp [hne, h]

variable [AllocModel]

/-- **A slice's bit** (782 to 782, 775 or 809). -/
theorem s782 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    S782 k := by
  intro m hpre hP t d0 A rc rp b n lo hi st hC
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hC.fb
  have hk := hF.bd.k0.trans hF.bd.kp
  have hn := hC.nlt
  have hne := hC.ne
  have hil := idx_lt hne
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) 0
  have hwf : E.WF := envF hpre hk _ _
  have hm : Match E SF st.data := matchF hpre hF.bd.rsp _ _
  ok_split w782_ok with h9 hsp hkp hww
  walk_open hp w782 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have h01 := walk0 hm1 hwf hww
  have hr1 : ∀ q ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r12, .r13, .r14, .r15],
      st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 hkp hq
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 hsp).trans ((eval_ptr rfl 32).trans (f32 m))
  have hi9 : st1.data.regs.get64 .r9 = BitVec.ofNat 64 (idx lo hi) :=
    (reg_of hm1 h9).trans (idx_eval hC.rdx hC.rsi hne)
  let E1 := Env.ofMachine st1.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 809)).toBitVec
  have hk01 := hk.trans hk1
  have hwf1 : E1.WF := envF hpre hk01 _ _
  have hrsp1 : st1.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hsp1, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have h9n : (st1.data.regs.get64 .r9).toNat = idx lo hi := by
    rw [hi9, BitVec.toNat_ofNat]; show idx lo hi % 2 ^ 64 = _; omega_only [hil]
  have hm1' : Match E1 W790 st1.data := by
    match_with using [W790, SF] [hrsp1] [hal]
    all_goals (show (st1.data.regs.get64 Reg64.r9).toNat < 128; omega_only [h9n, hil])
  have e9 : E1.regs .r9 = BitVec.ofNat 64 (idx lo hi) := hi9
  have edi : E1.regs .rdi = BitVec.ofNat 64 (2 ^ n) := (hr1 .rdi (by simp)).trans hC.rdi
  have edx : E1.regs .rdx = lo := (hr1 .rdx (by simp)).trans hC.rdx
  have esi : E1.regs .rsi = hi := (hr1 .rsi (by simp)).trans hC.rsi
  have hld1 : ∀ o, o + 8 ≤ 5888 → E1.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho =>
    (ldF hpre hk01 o ho).trans (by unfold fwd; rw [h01])
  -- the table after the `OR`
  have htab : ∀ (S : SState) (st2 : MachineState), Match E1 S st2.data → S.regions = [5920] → orOk S = true →
      ∀ x < 128, fwd m st2.data.dmem (3744 + 8 * x) = tX (rnB m t b) n (clo lo) (chi lo hi) x := by
    intro S st2 hm2 hrg hok x hx
    have hs := beq_iff_eq.mp (List.all_eq_true.mp hok x (List.mem_range.mpr hx))
    rw [fwdW hm2 hwf1 hrg _ (by omega_only [hx]), show 3744 + 8 * x + 32 = 3776 + 8 * x by omega_only [], hs,
      slot_eval e9 hil edi hx, tX_clr hne hC.sub hx]
    by_cases h : idx lo hi = x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h.symm),
        show 3776 + 8 * idx lo hi = 3744 + 8 * idx lo hi + 32 by omega_only [], hld1 _ (by omega_only [hil]),
        hC.tb _ hil, h]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false fun e => h e.symm),
        show 3776 + 8 * x = 3744 + 8 * x + 32 by omega_only [], hld1 _ (by omega_only [hx]), hC.tb x hx]
      simp
  have hnz : (BinOp.apply .or .W64 (clo lo) (chi lo hi) == BitVec.ofNat 64 0) = true ↔
      clo lo = 0 ∧ chi lo hi = 0 := by
    simp only [BinOp.apply, low_W64, ext_W64, beq_iff_eq]
    exact BitVec.or_eq_zero_iff
  have eor : (Sym.bin .or .W64 loS hiS).eval E1 = BinOp.apply .or .W64 (clo lo) (chi lo hi) := by
    show BinOp.apply _ _ (loS.eval E1) (hiS.eval E1) = _
    rw [lo_eval edx, hi_eval edx esi]
  simp only [loS, hiS, m1S] at eor
  have hl0 : (Sym.lit 0).eval E1 = BitVec.ofNat 64 0 := rfl
  have hav : ∀ o, (o + 8 ≤ 3744 ∨ 4768 ≤ o) → ∀ w ∈ [(3744, 4768)], o + 8 ≤ w.1 ∨ w.2 ≤ o :=
      fun o ho w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact ho
  have hadd : (Sym.bin .add .W64 (.lit 16) (.reg .rcx)).eval E1 = BitVec.ofNat 64 (16 * (n + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st1.data.regs.get64 .rcx) = _
    rw [hr1 .rcx (by simp), hC.rcx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega_only [])
  have hl1024 : (Sym.lit 1024).eval E1 = BitVec.ofNat 64 1024 := rfl
  have hzero : ∀ c : SBool, c = .not (.cmp .eq .W64 (.bin .or .W64 loS hiS) (.lit 0)) → c.eval E1 = false →
      clo lo = 0 ∧ chi lo hi = 0 := by
    intro c hc h
    subst hc
    simp only [loS, hiS, m1S, SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false'] at h
    rw [eor, hl0] at h
    exact hnz.mp h
  have hw0 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) := fun q _ =>
    (frR hm1 hwf hww (r := 0) rfl rfl) q fun ⟨_, hp, _⟩ => by simp at hp
  ok_split w790_ok with dx0 si0 sp0 kp0 or0 ww0 rg0 ax1 cx1 sp1 kp1 or1 ww1 rg1 dx2 si2 di2 sp2 kp2 or2 ww2 rg2
  walk_open hp w790 hwf1 hpc1 hm1' [] [] as st2 hm2 hc2 hpc2
  · -- bits left
    have hne' : clo lo ≠ 0 ∨ chi lo hi ≠ 0 := by
      have h := hc2.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true'] at h
      rw [eor, hl0] at h
      by_cases h0 : clo lo = 0
      · refine .inr fun h1 => ?_
        have := hnz.mpr ⟨h0, h1⟩
        rw [this] at h; exact Bool.false_ne_true h.symm
      · exact .inl h0
    have hf := walkW hpre hm2 hwf1 ww0 (by decide) (by decide)
    have hf0 : SameOutside st.data.dmem st2.data.dmem (InWin m [(3744, 4768)]) := fun q hq => by
      rw [hf q hq]; exact (frR hm1 hwf hww (r := 0) rfl rfl) q fun ⟨_, hp, _⟩ => by simp at hp
    have hsub : ∀ q ∈ [Reg64.rax, .rcx, .rdi, .rbp, .r10, .r12, .r13, .r14, .r15],
        q ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r12, .r13, .r14, .r15] := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with h | h | h | h | h | h | h | h | h <;> simp [h]
    have hr2 : ∀ q ∈ [Reg64.rax, .rcx, .rdi, .rbp, .r10, .r12, .r13, .r14, .r15],
        st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq => (reg_all hm2 kp0 hq).trans (hr1 q (hsub q hq))
    refine .done _ (.inl ⟨clo lo, chi lo hi, clr_lt hne, hpc2, fb_win hpre hF hf0 (by decide)
      (hk1.trans (hm2.kept hwf1)) (hm2.df.trans hm1.df) ((reg_of hm2 sp0).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((hr2 .rbp (by simp)).trans hF.bd.rbp) ((hr2 .r15 (by simp)).trans hF.bd.r15), hC.lt, hn, hne',
      fun w hw hx => hC.sub w hw (by rw [xclr hne hw] at hx; exact ((Bool.and_eq_true _ _).mp hx).1),
      (hr2 .rax (by simp)).trans hC.rax, (hr2 .rcx (by simp)).trans hC.rcx, (reg_of hm2 dx0).trans (lo_eval edx),
      (reg_of hm2 si0).trans (hi_eval edx esi), (hr2 .rdi (by simp)).trans hC.rdi,
      (hr2 .r10 (by simp)).trans hC.r10, (hr2 .r12 (by simp)).trans hC.r12, (hr2 .r13 (by simp)).trans hC.r13,
      (hr2 .r14 (by simp)).trans hC.r14, ws_win hpre hf0 hC.wr [96, 224, 256, 416, 128] rfl (by decide),
      fun n' hn' c hc => (fwd_winP hpre hf0 (by omega_only [hn', hc]) (hav _ (.inr (by omega_only [])))).trans
        (hC.sl n' hn' c hc), htab _ _ hm2 rg0 or0, row_win hpre hF hf0 hC.row⟩)
  · -- no bit left, more slices
    have hz := hzero _ rfl hc2.2.1
    have hne1 : n + 1 < 64 := Classical.byContradiction fun hc => by
      have h := hc2.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, hadd] at h
      exact h (by rw [show n + 1 = 64 by omega_only [hc, hn]]; rfl)
    have hf := walkW hpre hm2 hwf1 ww1 (by decide) (by decide)
    have hf0 : SameOutside st.data.dmem st2.data.dmem (InWin m [(3744, 4768)]) := fun q hq => by
      rw [hf q hq]; exact hw0 q id
    have hsub : ∀ q ∈ [Reg64.rdi, .rbp, .r10, .r12, .r13, .r14, .r15],
        q ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r12, .r13, .r14, .r15] := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with h | h | h | h | h | h | h <;> simp [h]
    have hr2 : ∀ q ∈ [Reg64.rdi, .rbp, .r10, .r12, .r13, .r14, .r15],
        st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq => (reg_all hm2 kp1 hq).trans (hr1 q (hsub q hq))
    refine .done _ (.inr (.inl ⟨hpc2, fb_win hpre hF hf0 (by decide)
      (hk1.trans (hm2.kept hwf1)) (hm2.df.trans hm1.df) ((reg_of hm2 sp1).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((hr2 .rbp (by simp)).trans hF.bd.rbp) ((hr2 .r15 (by simp)).trans hF.bd.r15), hC.lt, hne1, ?_,
      (reg_of hm2 cx1).trans hadd, (hr2 .r10 (by simp)).trans hC.r10, (hr2 .r12 (by simp)).trans hC.r12,
      (hr2 .r13 (by simp)).trans hC.r13, (hr2 .r14 (by simp)).trans hC.r14,
      ws_win hpre hf0 hC.wr [96, 224, 256, 416, 128] rfl (by decide),
      fun n' hn' c hc => (fwd_winP hpre hf0 (by omega_only [hn', hc]) (hav _ (.inr (by omega_only [])))).trans
        (hC.sl n' hn' c hc),
      fun w hw => (htab _ _ hm2 rg1 or1 w hw).trans (by rw [hz.1, hz.2]; exact tX_done hn),
      row_win hpre hF hf0 hC.row⟩))
    rw [reg_of hm2 ax1]
    show BinOp.apply .add .W64 (st1.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
    rw [hr1 .rax (by simp), hC.rax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  · -- no bit left, the last slice: the table copied
    have hz := hzero _ rfl hc2.2.1
    have h63 : n = 63 := by
      have h := hc2.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq, hadd, hl1024] at h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega_only [this, hn]
    subst h63
    have hk2 := hm2.kept hwf1
    have hf2 := walkW hpre hm2 hwf1 ww2 (by decide) (by decide)
    have hf02 : SameOutside st.data.dmem st2.data.dmem (InWin m [(0, 0), (3744, 4768)]) := fun q hq => by
      rw [hf2 q hq]; exact hw0 q id
    have hsp2 : rspOf st2.data = F m + BitVec.ofNat 64 24 := (reg_of hm2 sp2).trans (eval_ptr rfl 24)
    have hsp2n : (rspOf st2.data).toNat + 8 = (G m).toNat := by
      rw [hsp2, f_add hpre (by decide)]; omega_only [f0, g3]
    have hdst : Memcpy.dst st2.data = G m + BitVec.ofNat 64 1728 :=
      (reg_of hm2 di2).trans ((eval_ptr rfl 1760).trans (f_g m 1728))
    have hsrc : Memcpy.src st2.data = G m + BitVec.ofNat 64 3744 :=
      (reg_of hm2 si2).trans ((eval_ptr rfl 3776).trans (f_g m 3744))
    have hlen : Memcpy.len st2.data = 1024 := by
      show (st2.data.regs.get64 .rdx).toNat = _
      rw [reg_of hm2 dx2]; rfl
    have hdf2 : st2.data.df = false := hm2.df.trans (hm1.df.trans (hF.bd.cf.df.trans hpre.df))
    have hk02 := hk01.trans hk2
    obtain ⟨sM, sN, sd, sz⟩ := mc_src hpre hk02 (o := 1728) (a := 3744) (n := 1024) (by decide)
      (by decide) hsrc (.inl (by decide)) hsp2n
    have hP2 := mc_pre hpre hk02 (by decide) hdst hlen hsp2n hdf2 sM sN sd sz
    refine call_leaf hpc2 hmc hP2 fun st3 hpc3 hsp3 hQ => ?_
    obtain ⟨hby, -, hf3, hsv3⟩ := hQ
    have hf3' : SameOutside st2.data.dmem st3.data.dmem (InWin m [(1728, 1728 + 1024)]) :=
      hf3.mono fun q h => call_win hpre (by decide) hsp2n q (by rw [hdst, hlen] at h; exact h)
    have hf : SameOutside st.data.dmem st3.data.dmem (InWin m ([(0, 0), (3744, 4768)] ++ [(1728, 1728 + 1024)])) :=
      win_app hf02 hf3'
    have hsub : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15],
        q ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r12, .r13, .r14, .r15] := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with h | h | h | h | h <;> simp [h]
    have hr : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st3.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => by
        have hcq : calleeSaved q = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hsv3.1 q hcq]; exact (reg_all hm2 kp2 hq).trans (hr1 q (hsub q hq))
    refine .done _ (.inr (.inr ⟨hpc3, fb_win hpre hF hf (by decide) (hk1.trans (hk2.trans hsv3.2.1))
      (hsv3.2.2.trans (hm2.df.trans hm1.df)) ((rsp_back hsp2 hsp3).trans (f32 m))
      ((hr .rbp (.head _)).trans hF.bd.rbp) ((hr .r15 (by simp)).trans hF.bd.r15), hC.lt,
      (hr .r12 (by simp)).trans hC.r12, (hr .r14 (by simp)).trans hC.r14, (hr .r13 (by simp)).trans hC.r13,
      ws_win hpre hf hC.wr [96, 224, 256, 416, 128] rfl (by decide), fun w hw => ?_, row_win hpre hF hf hC.row⟩))
    have hdM : Mapped st3.data.dmem (Memcpy.dst st2.data) (Memcpy.len st2.data) := hP2.dMap.of_kept hsv3.2.1
    have ht := htab _ _ hm2 rg2 or2 w hw
    rw [hz.1, hz.2, tX_done (by decide)] at ht
    unfold fwd at ht ⊢
    rw [← add_off, ← hdst, word_of_bytesOf hby hP2.sMap hdM (by rw [hlen]; omega_only [hw]), hsrc, add_off, ht,
      sHat_eq]

end

end X86.Pilot.NC35FinRing782
