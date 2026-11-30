module

public import X86.Pilot.NC35FinRingKit
public import X86.Pilot.NC35FinRingWalks
import all X86.Pilot.NC35FinRingWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): to the ring's row loop

From 809 (the table copied to frame 1728): with no term of the ring in the row (`first` the row's length) to the next
ring's head (724) or the row's end (835), else to the row loop's head (818) at term 0 (`s809`).
-/

namespace X86.Pilot.NC35FinRing809

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinRingKit X86.Pilot.NC35FinRingWalks

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
/-- Ring `b` with no term in the row leaves it. -/
theorem ringA_none {m : MachineData} {R : Run} {b w : Nat} (h : nT m ≤ fst m b) (row : Nat → BitVec 64) :
    ringA m R b w row = row := by
  funext a
  unfold ringA
  simp only [show ¬(fst m b ≤ a / 2 ∧ a / 2 < fst m b + w ∧ a / 2 < nT m) by omega_only [h], ↓reduceIte]

omit [AllocModel] in
/-- The row after ring `b` with no term in the row. -/
theorem rowR_none {m : MachineData} {t b : Nat} (h : nT m ≤ fst m b) : rowR m t (b + 1) = rowR m t b := by
  unfold rowR
  rw [rowRB_succ]
  exact ringA_none h _

/-- **To the ring's row loop** (809 to 818, 724 or 835). -/
theorem s809 {k : Nat} (hp : Placed code k) : S809 k := by
  intro m hpre hP t d0 A rc rp b st hC
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hC.fb
  have hk := hF.bd.k0.trans hF.bd.kp
  have hb := hC.lt
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) 0
  have hwf : E.WF := envF hpre hk _ _
  have hm : Match E SF st.data := matchF hpre hF.bd.rsp _ _
  have l128 : E.load 0 128 8 = BitVec.ofNat 64 (b + 1) :=
    (ldF hpre hk 96 (by decide)).trans (hC.wr (96, BitVec.ofNat 64 (b + 1)) (.head _))
  have l64 : E.load 0 64 8 = ew m (tmP m) 64 :=
    (ldF hpre hk 32 (by decide)).trans (hF.bd.ws (32, ew m (tmP m) 64) (.tail _ (.head _)))
  have l56 : E.load 0 56 8 = A.rp := (ldF hpre hk 24 (by decide)).trans (hF.bd.ws (24, A.rp) (.head _))
  have l448 : E.load 0 448 8 = rp :=
    (ldF hpre hk 416 (by decide)).trans (hC.wr (416, rp) (.tail _ (.tail _ (.tail _ (.head _)))))
  have l288 : E.load 0 288 8 = rp + BitVec.ofNat 64 (16 * nT m) :=
    (ldF hpre hk 256 (by decide)).trans
      (hC.wr (256, rp + BitVec.ofNat 64 (16 * nT m)) (.tail _ (.tail _ (.head _))))
  have er12 : E.regs .r12 = BitVec.ofNat 64 (fst m b) := hC.r12
  have er14 : E.regs .r14 = nTW m := hC.r14
  have hfst := hP.fst b hb
  have hnt := nT_eq hP
  have hntl : nT m < 2 ^ 64 := (nTW m).isLt
  have hrgl : rgN m < 2 ^ 64 := (ew m (tmP m) 64).isLt
  have hfn : fst m b ≤ nT m := by omega_only [hfst, hnt]
  -- the two tests as numbers
  have teq : ∀ v : Bool, CmpOp.apply .eq .W64 (BitVec.ofNat 64 (fst m b)) (nTW m) = v →
      (v = true ↔ fst m b = nT m) := by
    intro v hv
    rw [← hv]
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    constructor
    · intro e
      have h' : fst m b % 2 ^ 64 = nT m := by
        have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat] at this; exact this
      omega_only [h', hfn, hntl]
    · intro e; rw [e]; exact (toN _).symm
  have tb1 : ∀ v : Bool, CmpOp.apply .eq .W64 (BitVec.ofNat 64 (b + 1)) (ew m (tmP m) 64) = v →
      (v = true ↔ b + 1 = rgN m) := by
    intro v hv
    rw [← hv]
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    constructor
    · intro e
      have h' : (b + 1) % 2 ^ 64 = rgN m := by
        have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat] at this; exact this
      omega_only [h', hb, hrgl]
    · intro e; rw [e]; exact (toN _).symm
  ok_split w809_ok with ax0 cx0 di0 sp0 kp0 ww0 rg0 ax1 si1 r121 sp1 kp1 ww1 rg1
  walk_open hp w809 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- no term, more rings
    have hf := walkW hpre hm1 hwf ww0 (by decide) (by decide)
    have h1 := (teq _ (by have := hc1.2.1; simp only [SBool.eval, Sym.eval, er12, er14] at this; exact this)).mp rfl
    have h2 : b + 1 ≠ rgN m := fun e => by
      have := hc1.1
      simp only [SBool.eval, Sym.eval, l128, l64, Bool.not_eq_true'] at this
      exact absurd ((tb1 _ this).mpr e) Bool.false_ne_true
    refine .done _ (.inr (.inl ⟨hpc1, fb_win hpre hF hf (by decide) (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans (f32 m))) ((reg_all hm1 kp0 (.head _)).trans hF.bd.rbp)
      ((reg_all hm1 kp0 (by simp)).trans hF.bd.r15), by omega_only [hb, h2], (reg_of hm1 ax0).trans l128,
      (reg_of hm1 di0).trans l56, (reg_all hm1 kp0 (by simp)).trans hC.r13,
      ws_win hpre hf (tbl := tbR m rp) (fun p hp => hC.wr p (.tail _ hp)) [224, 256, 416, 128] rfl (by decide),
      ?_⟩))
    rw [rowR_none (by omega_only [h1])]
    exact row_win hpre hF hf hC.row
  · -- no term, the last ring
    have hf := walkW hpre hm1 hwf ww0 (by decide) (by decide)
    have h1 := (teq _ (by have := hc1.2.1; simp only [SBool.eval, Sym.eval, er12, er14] at this; exact this)).mp rfl
    have h2 : b + 1 = rgN m := by
      have := hc1.1
      simp only [SBool.eval, Sym.eval, l128, l64, Bool.not_eq_false'] at this
      exact (tb1 _ this).mp rfl
    refine .done _ (.inr (.inr ⟨hpc1, fb_win hpre hF hf (by decide) (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans (f32 m))) ((reg_all hm1 kp0 (.head _)).trans hF.bd.rbp)
      ((reg_all hm1 kp0 (by simp)).trans hF.bd.r15), ?_, (reg_of hm1 di0).trans l56⟩))
    show RowAt m st1.data.dmem rp (rowR m t (rgN m))
    rw [← h2, rowR_none (by omega_only [h1])]
    exact row_win hpre hF hf hC.row
  · -- terms in the row
    have hf := walkW hpre hm1 hwf ww1 (by decide) (by decide)
    have h1 : fst m b ≠ nT m := fun e => by
      have := hc1.1
      simp only [SBool.eval, Sym.eval, er12, er14] at this
      exact absurd ((teq _ this).mpr e) Bool.false_ne_true
    have hav : ∀ o, o + 8 ≤ 2752 → ∀ w ∈ [(2752, 2768)], o + 8 ≤ w.1 ∨ w.2 ≤ o := fun o ho w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact .inl ho
    refine .done _ (.inl ⟨hpc1, fb_win hpre hF hf (by decide) (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp1).trans ((eval_ptr rfl 32).trans (f32 m))) ((reg_all hm1 kp1 (.head _)).trans hF.bd.rbp)
      ((reg_all hm1 kp1 (by simp)).trans hF.bd.r15), hb, by omega_only [], by omega_only [hfn, h1],
      reg_of hm1 ax1, ?_, (reg_of hm1 si1).trans l288, (reg_all hm1 kp1 (by simp)).trans hC.r13,
      ws_win hpre hf hC.wr [96, 224, 256, 416, 128] rfl (by decide),
      fun w hw => (fwd_winP hpre hf (by omega_only [hw]) (hav _ (by omega_only [hw]))).trans (hC.tb w hw), ?_⟩)
    · rw [reg_of hm1 r121]
      show BinOp.apply .add .W64 (E.load 0 448 8) (BinOp.apply .shl .W64 (E.regs .r12) (BitVec.ofNat 64 4)) = _
      rw [l448, er12, shl4]
      simp only [BinOp.apply, low_W64, ext_W64]
    · have hr := row_win hpre hF hf hC.row
      intro a ha
      rw [hr a ha]
      unfold ringA
      simp only [show ¬(fst m b ≤ a / 2 ∧ a / 2 < fst m b + 0 ∧ a / 2 < nT m) by omega_only [], ↓reduceIte]

end

end X86.Pilot.NC35FinRing809
