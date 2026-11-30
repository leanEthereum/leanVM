module

public import X86.Pilot.NC35FinRingRow
public import X86.Pilot.NC35FinRingWalks
import all X86.Pilot.NC35FinRingWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): a term of the ring

From the ring's row loop (818) at term `w`: past the ring's 128 terms, or after writing the row's last term, to the
next ring's head (724) or the row's end (835); else term `w` written (the low limb `transpose_s_hat`'s word, the high
limb zero) and back at 818 (`s818`).
-/

namespace X86.Pilot.NC35FinRing818

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinRingKit X86.Pilot.NC35FinRingWalks
open X86.Pilot.NC35FinRingRow

@[expose] public section

/-- Term `w` added to ring `b`'s terms. -/
theorem ringA_succ {m : MachineData} {R : Run} {b w : Nat} (hlt : fst m b + w < nT m) (row : Nat → BitVec 64)
    (a : Nat) : ringA m R b (w + 1) row a =
      if a / 2 = fst m b + w then (if a % 2 = 0 then sHat R w else 0) else ringA m R b w row a := by
  unfold ringA
  by_cases h1 : a / 2 = fst m b + w
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (show fst m b ≤ a / 2 ∧ a / 2 < fst m b + (w + 1) ∧ a / 2 < nT m by
      omega_only [h1, hlt])), ite_eq_left_of_eq_true _ _ (eq_true h1), h1, Nat.add_sub_cancel_left]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases c : fst m b ≤ a / 2 ∧ a / 2 < fst m b + w ∧ a / 2 < nT m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true c), ite_eq_left_of_eq_true _ _ (eq_true (show fst m b ≤ a / 2 ∧
        a / 2 < fst m b + (w + 1) ∧ a / 2 < nT m by omega_only [c]))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false c),
        ite_eq_right_of_eq_false _ _ (eq_false (show ¬(fst m b ≤ a / 2 ∧
        a / 2 < fst m b + (w + 1) ∧ a / 2 < nT m) by omega_only [c, h1]))]

/-- Ring `b`'s terms past the row's end change nothing. -/
theorem ringA_cap {m : MachineData} {R : Run} {b w w' : Nat} (h1 : nT m ≤ fst m b + w) (h2 : nT m ≤ fst m b + w')
    (row : Nat → BitVec 64) : ringA m R b w row = ringA m R b w' row := by
  funext a
  unfold ringA
  by_cases c : fst m b ≤ a / 2 ∧ a / 2 < fst m b + w ∧ a / 2 < nT m
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c), ite_eq_left_of_eq_true _ _ (eq_true (show fst m b ≤ a / 2 ∧
      a / 2 < fst m b + w' ∧ a / 2 < nT m by omega_only [c, h1, h2]))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c),
      ite_eq_right_of_eq_false _ _ (eq_false (show ¬(fst m b ≤ a / 2 ∧
      a / 2 < fst m b + w' ∧ a / 2 < nT m) by omega_only [c, h1, h2]))]

variable [AllocModel] [XHost]

/-- **A term of the ring** (818 to 818, 724 or 835). -/
theorem s818 {k : Nat} (hp : Placed code k) : S818 k := by
  intro m hpre hP t d0 A rc rp b w st hC
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hC.fb
  have hk := hF.bd.k0.trans hF.bd.kp
  have hb := hC.lt
  have hw := hC.wlt
  have hft := hC.ft
  have hcap := hF.rcap
  have h0 : rc ≠ 0 := fun e => by rw [e] at hcap; simp at hcap; omega_only [hcap, hft]
  have hrb := hF.rb h0
  have hrn : rp.toNat + 16 * rc.toNat ≤ 2 ^ 64 := hrb.nw
  -- the row's block misses the stack
  have hap : rp.toNat + 16 * rc.toNat ≤ (Z m).toNat ∨ (Z m).toNat + (stack + 8200) ≤ rp.toNat := by
    have ha := apart_fresh (hpre.kMap.of_kept hF.bd.k0) hpre.kNw (by omega_only []) hrb.fresh hrb.nw
      (by omega_only [hcap, hft])
    unfold Apart at ha; omega_only [ha]
  let P := rp + BitVec.ofNat 64 (16 * (fst m b + w))
  have eP : P.toNat = rp.toNat + 16 * (fst m b + w) := toNat_add_ofNat _ _ (by omega_only [hrn, hcap, hft])
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hmP : Mapped st.data.dmem P 16 :=
    mapped_sub hrb.map hrb.nw (by rw [eP]; omega_only []) (by rw [eP]; omega_only [hcap, hft])
  let E := Env.ofMachine st.data [(F m, 5920), (P, 16)] (fun _ => 0) 0
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hmP, by unfold NoWrap; rw [eP]; omega_only [hrn, hcap, hft]⟩, trivial⟩
    (List.pairwise_pair.mpr (by unfold Apart; rw [eP]; omega_only [hap, hcap, hft, f0, f1, f2, g3, g4, g0, g1]))
  have hld : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hF.bd.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hax : (st.data.regs.get64 .rax).toNat = 8 * w := by
    rw [hC.rax, BitVec.toNat_ofNat]; show 8 * w % 2 ^ 64 = 8 * w; omega_only [hw]
  have hal1 : (Sym.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .rax) (.lit 2))).eval E = P := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .r12)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 2)) = _
    rw [hC.r12, hC.rax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun x => rp + BitVec.ofNat 64 x) (by omega_only [])
  have hm : Match E W818 st.data := by
    match_with using [W818] [hrsp] [hal]
    · show (st.data.regs.get64 Reg64.rax).toNat < 1025; omega_only [hax, hw]
    · rw [hal1, Env.base_eq (show E.regions[1]? = some (P, 16) from rfl)]; simp
  have l128 : E.load 0 128 8 = BitVec.ofNat 64 (b + 1) :=
    (hld 96 (by decide)).trans (hC.wr (96, BitVec.ofNat 64 (b + 1)) (.head _))
  have l64 : E.load 0 64 8 = ew m (tmP m) 64 :=
    (hld 32 (by decide)).trans (hF.bd.ws (32, ew m (tmP m) 64) (.tail _ (.head _)))
  have l56 : E.load 0 56 8 = A.rp := (hld 24 (by decide)).trans (hF.bd.ws (24, A.rp) (.head _))
  have hrgl : rgN m < 2 ^ 64 := (ew m (tmP m) 64).isLt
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
  have t1024 : ∀ v : Bool, CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1024) = v →
      (v = true ↔ w = 128) := by
    intro v hv
    rw [← hv]
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    constructor
    · intro e
      have h' := congrArg BitVec.toNat e
      rw [hax] at h'
      have h'' : 8 * w = 1024 := h'
      omega_only [h'']
    · intro e; apply BitVec.eq_of_toNat_eq; rw [hax, e]; rfl
  have tnx : ∀ v : Bool, CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) P)
      (rp + BitVec.ofNat 64 (16 * nT m)) = v → (v = true ↔ fst m b + w + 1 = nT m) := by
    intro v hv
    rw [← hv]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, beq_iff_eq]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, eP, Width.bits, Nat.reducePow] at this
      omega_only [this, hrn, hcap, hft]
    · intro e
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, eP, Width.bits, Nat.reducePow]
      omega_only [e, hrn, hcap, hft]
  -- after the store: the row's element, the rest of memory kept
  have post : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → writesWithin S [(1, 0, 16)] = true →
      S.regions = [5920, 16] → loadSym S.mem 1 0 8 = .loadx 0 1760 (.reg .rax) 8 → loadSym S.mem 1 8 8 = .lit 0 →
      w < 128 → SameOutside st.data.dmem st1.data.dmem (InRange rp (16 * rc.toNat)) ∧
        (∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = fwd m st.data.dmem o) ∧
        RowAt m st1.data.dmem rp (ringA m (rnB m t b) b (w + 1) (rowR m t b)) := by
    intro S st1 hm1 hww hrg hw0 hw1 hw128
    have hf1 := frR hm1 hwf hww (r := 1) rfl (by decide)
    have hX : ∀ q, (∃ p ∈ [(1, 0, 16)], P.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < P.toNat + p.2.2) →
        InRange rp (16 * rc.toNat) q := fun q ⟨p, hp, a, c⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      rw [inRange_iff hrn]
      rw [eP] at a c
      omega_only [a, c, hcap, hft]
    have hf := hf1.mono hX
    refine ⟨hf, fun o ho => ?_, fun a ha => ?_⟩
    · unfold fwd
      refine hf.word fun i hi hin => nb_out hpre hF.bd.k0 hrb (.inl ?_) hin
      rw [inRange_iff (by omega_only [g5]), add_off, g_add hpre (by omega_only [ho, hi])]
      omega_only [ho, hi, g3, g4, g0, g1, hpre.sp]
    · rw [ringA_succ hft]
      have ea : (rp + BitVec.ofNat 64 (8 * a)).toNat = rp.toNat + 8 * a :=
        toNat_add_ofNat _ _ (by omega_only [ha, hrn, hcap])
      by_cases h1 : a / 2 = fst m b + w
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        have e : rp + BitVec.ofNat 64 (8 * a) = P + BitVec.ofNat 64 (8 * (a % 2)) := by
          show _ = rp + BitVec.ofNat 64 (16 * (fst m b + w)) + _
          rw [add_off]
          exact congrArg (fun x => rp + BitVec.ofNat 64 x) (by omega_only [h1])
        rw [e, hm1.word hwf (r := 1) (sz := 16) (by rw [hrg]; rfl) rfl (by omega_only [])]
        by_cases h2 : a % 2 = 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), h2, show 8 * 0 = 0 from rfl, hw0]
          show E.load 0 (1760 + (st.data.regs.get64 .rax).toNat) 8 = _
          rw [hax, show 1760 + 8 * w = 1728 + 8 * w + 32 by omega_only [], hld _ (by omega_only [hw128])]
          exact hC.tb w hw128
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), show a % 2 = 1 by omega_only [h2],
            show 8 * 1 = 8 from rfl, hw1]
          rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        refine (hf1.word fun i hi ⟨p, hp, c1, c2⟩ => ?_).trans (hC.row a ha)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        rw [toNat_add_ofNat (rp + BitVec.ofNat 64 (8 * a)) i (by omega_only [ea, ha, hrn, hcap, hi]), ea] at c1 c2
        simp only [eP] at c1 c2
        omega_only [c1, c2, h1, hi]
  have hcs : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → kps S [.rbp, .r13, .r15] = true →
      st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 ∧ st1.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544 ∧
        st1.data.regs.get64 .r13 = G m + BitVec.ofNat 64 4768 := fun S st1 hm1 hkp =>
    ⟨(reg_all hm1 hkp (.head _)).trans hF.bd.rbp, (reg_all hm1 hkp (by simp)).trans hF.bd.r15,
      (reg_all hm1 hkp (by simp)).trans hC.r13⟩
  have hnxe : (Sym.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .rax) (.lit 2)))).eval E
      = BinOp.apply .add .W64 (BitVec.ofNat 64 16) P := by
    show BinOp.apply _ _ _ _ = _; rw [hal1]; rfl
  have tnx' : ∀ v : Bool, CmpOp.apply .eq .W64
      ((Sym.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .rax) (.lit 2)))).eval E)
      (st.data.regs.get64 .rsi) = v → (v = true ↔ fst m b + w + 1 = nT m) := fun v hv => by
    rw [hnxe, hC.rsi] at hv; exact tnx v hv
  have tb1' : ∀ v : Bool, CmpOp.apply .eq .W64 (E.load 0 128 8) (E.load 0 64 8) = v →
      (v = true ↔ b + 1 = rgN m) :=
    fun v hv => by rw [l128, l64] at hv; exact tb1 v hv
  have nt : ∀ {x : Bool}, (!x) = true → x = false := fun h => by simpa using h
  have nf : ∀ {x : Bool}, (!x) = false → x = true := fun h => by simpa using h
  have wrK : ∀ {d' : DataMem} {x : BitVec 64}, (∀ o, o + 8 ≤ 5888 → fwd m d' o = fwd m st.data.dmem o) →
      WordsAt st.data.dmem (G m) ((96, x) :: tbR m rp) → WordsAt d' (G m) ((96, x) :: tbR m rp) := by
    intro d' x hK hW p hp
    have h8 : p.1 + 8 ≤ 5888 := by
      simp only [tbR, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    exact (hK p.1 h8).trans (hW p hp)
  ok_split w818_ok with ax0 cx0 di0 sp0 kp0 ww0 ax1 sp1 kp1 m10 m18 ww1 rg1 ax2 cx2 di2 sp2 kp2 m20 m28 ww2 rg2
  walk_open hp w818 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- past the 128 terms, more rings
    have hk0 := frR hm1 hwf ww0 (r := 0) rfl rfl
    have h00 : ∀ a, word st1.data.dmem a = word st.data.dmem a := fun a =>
      hk0.word fun _ _ ⟨_, hp, _⟩ => by simp at hp
    have h128 : w = 128 := (t1024 _ hc1.2.1).mp rfl
    have h2 : b + 1 ≠ rgN m := fun e => absurd ((tb1' _ (nt hc1.1)).mpr e) Bool.false_ne_true
    obtain ⟨r1, r2, r3⟩ := hcs _ _ hm1 kp0
    have hf0 : SameOutside st.data.dmem st1.data.dmem (InWin m []) := fun q _ =>
      hk0 q fun ⟨_, hp, _⟩ => by simp at hp
    subst h128
    refine .done _ (.inr (.inl ⟨hpc1, fb_win hpre hF hf0 (by decide) (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans (f32 m))) r1 r2, by omega_only [hb, h2],
      (reg_of hm1 ax0).trans l128, (reg_of hm1 di0).trans l56, r3,
      fun p hp => (h00 _).trans (hC.wr p (.tail _ hp)), fun a ha => ?_⟩))
    rw [h00]
    unfold rowR; rw [rowRB_succ]
    exact hC.row a ha
  · -- past the 128 terms, the last ring
    have hk0 := frR hm1 hwf ww0 (r := 0) rfl rfl
    have h00 : ∀ a, word st1.data.dmem a = word st.data.dmem a := fun a =>
      hk0.word fun _ _ ⟨_, hp, _⟩ => by simp at hp
    have h128 : w = 128 := (t1024 _ hc1.2.1).mp rfl
    have h2 : b + 1 = rgN m := (tb1' _ (nf hc1.1)).mp rfl
    obtain ⟨r1, r2, -⟩ := hcs _ _ hm1 kp0
    have hf0 : SameOutside st.data.dmem st1.data.dmem (InWin m []) := fun q _ =>
      hk0 q fun ⟨_, hp, _⟩ => by simp at hp
    subst h128
    refine .done _ (.inr (.inr ⟨hpc1, fb_win hpre hF hf0 (by decide) (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans (f32 m))) r1 r2, ?_, (reg_of hm1 di0).trans l56⟩))
    show RowAt m st1.data.dmem rp (rowR m t (rgN m))
    intro a ha
    rw [h00, ← h2]
    unfold rowR; rw [rowRB_succ]
    exact hC.row a ha
  · -- term `w` written, more terms
    have h128 : w ≠ 128 := fun e => absurd ((t1024 _ hc1.2.1).mpr e) Bool.false_ne_true
    have hnx : fst m b + w + 1 ≠ nT m := fun e => absurd ((tnx' _ (nt hc1.1)).mpr e) Bool.false_ne_true
    obtain ⟨hf, hkF, hrow⟩ := post _ st1 hm1 ww1 rg1 m10 m18 (by omega_only [hw, h128])
    have r1 := (reg_all hm1 kp1 (q := .rbp) (by simp)).trans hF.bd.rbp
    have r2 := (reg_all hm1 kp1 (q := .r15) (by simp)).trans hF.bd.r15
    refine .done _ (.inl ⟨hpc1, fb_row hpre hF h0 hf (fun _ h => h) (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp1).trans ((eval_ptr rfl 32).trans (f32 m))) r1 r2, hb, by omega_only [hw, h128],
      by omega_only [hft, hnx], ?_, (reg_all hm1 kp1 (by simp)).trans hC.r12,
      (reg_all hm1 kp1 (.head _)).trans hC.rsi, (reg_all hm1 kp1 (by simp)).trans hC.r13, wrK hkF hC.wr,
      fun w' hw' => (hkF _ (by omega_only [hw'])).trans (hC.tb w' hw'), hrow⟩)
    rw [reg_of hm1 ax1]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .rax) = _
    rw [hC.rax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega_only [])
  · -- the row's last term written, more rings
    have h128 : w ≠ 128 := fun e => absurd ((t1024 _ hc1.2.2.1).mpr e) Bool.false_ne_true
    have hnx : fst m b + w + 1 = nT m := (tnx' _ (nf hc1.2.1)).mp rfl
    have h2 : b + 1 ≠ rgN m := fun e => absurd ((tb1' _ (nt hc1.1)).mpr e) Bool.false_ne_true
    obtain ⟨hf, hkF, hrow⟩ := post _ st1 hm1 ww2 rg2 m20 m28 (by omega_only [hw, h128])
    obtain ⟨r1, r2, r3⟩ := hcs _ _ hm1 kp2
    refine .done _ (.inr (.inl ⟨hpc1, fb_row hpre hF h0 hf (fun _ h => h) (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp2).trans ((eval_ptr rfl 32).trans (f32 m))) r1 r2, by omega_only [hb, h2],
      (reg_of hm1 ax2).trans l128, (reg_of hm1 di2).trans l56, r3,
      fun p hp => wrK hkF hC.wr p (.tail _ hp), ?_⟩))
    have e : rowR m t (b + 1) = ringA m (rnB m t b) b (w + 1) (rowR m t b) := by
      unfold rowR; rw [rowRB_succ]; exact ringA_cap (by omega_only [hnx, hw, h128]) (by omega_only [hnx]) _
    rw [e]; exact hrow
  · -- the row's last term written, the last ring
    have h128 : w ≠ 128 := fun e => absurd ((t1024 _ hc1.2.2.1).mpr e) Bool.false_ne_true
    have hnx : fst m b + w + 1 = nT m := (tnx' _ (nf hc1.2.1)).mp rfl
    have h2 : b + 1 = rgN m := (tb1' _ (nf hc1.1)).mp rfl
    obtain ⟨hf, hkF, hrow⟩ := post _ st1 hm1 ww2 rg2 m20 m28 (by omega_only [hw, h128])
    obtain ⟨r1, r2, -⟩ := hcs _ _ hm1 kp2
    refine .done _ (.inr (.inr ⟨hpc1, fb_row hpre hF h0 hf (fun _ h => h) (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp2).trans ((eval_ptr rfl 32).trans (f32 m))) r1 r2, ?_, (reg_of hm1 di2).trans l56⟩))
    show RowAt m st1.data.dmem rp (rowR m t (rgN m))
    have e : rowR m t (b + 1) = ringA m (rnB m t b) b (w + 1) (rowR m t b) := by
      unfold rowR; rw [rowRB_succ]; exact ringA_cap (by omega_only [hnx, hw, h128]) (by omega_only [hnx]) _
    rw [← h2, e]; exact hrow

end

end X86.Pilot.NC35FinRing818
