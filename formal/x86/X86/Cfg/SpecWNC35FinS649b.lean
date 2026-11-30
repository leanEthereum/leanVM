module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35FinS649b
public import X86.Cfg.SpecWNC35FinS649c
public import X86.Cfg.SpecWFieldDot
import all X86.Pilot.NC35FinWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35FinS649b`

`step664` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35FinS649b

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinKit2
open X86.Pilot.NC35FinWalks X86.Pilot.NC35FinS649c
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **Past the range's `min`** (664 to 649, 633 or 702 for an empty range, else through `dot` and its store). -/
theorem step664W {k : Nat} (hp : Placed code k) (hdot : SpecWX Alloc.Reg (Labels.label dotL) FieldDot.Pre
    FieldDot.Wt FieldDot.Post)
    {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} {p i : Nat}
    (st : MachineState) (hA : C664 k m t d0 A rc rp p i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C649 k m t d0 A rc rp p (i + 1) st' ∨ C633 k m t d0 A rc
        rp (p + 1) st' ∨
      C702 k m t d0 A rc rp st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hs := hpre.sp
  have hSl := (SA m).isLt
  have hF := hA.fb
  have hB := hF.bd
  have hk0 := hB.k0
  have hk : Kept m.dmem st.data.dmem := hk0.trans hB.kp
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hcl := hP.pcl p hA.lt i hA.ilt
  have rr := rr_facts m t (pcl m p i)
  have hgam := hP.gam _ hcl
  have hne := hP.ne t hB.lo hB.hi
  have hbE : bE m t ≤ (nbW m).toNat := Nat.min_le_right _ _
  have hnb := hP.nb57
  have hbl : bL m t = bE m t - bS m t := rfl
  have hcS : cS m (pcl m p i) < 2 ^ 64 := (ew m (cla m (pcl m p i)) 24).isLt
  have hgN : gamN m (pcl m p i) < 2 ^ 64 := (ew m (cla m (pcl m p i)) 16).isLt
  have hrs64 : rsOf m t (pcl m p i) < 2 ^ 64 := by omega_only [rr, hcS, hne, hbE, hnb]
  have hre64 : reOf m t (pcl m p i) < 2 ^ 64 := by omega_only [rr, hne, hbE, hnb]
  have hbL64 : bL m t < 2 ^ 64 := by omega_only [hbl, hne, hbE, hnb]
  let E := Env.ofMachine st.data (R4 m p i) (fun _ => 0) (Host.addrOf (k + 684)).toBitVec
  obtain ⟨hwf, -, -, l3⟩ := env4 hpre hP hB hA.lt hA.ilt (Host.addrOf (k + 684)).toBitVec
  have hm : Match E S659 st.data := m659 hpre hP hB hA.lt hA.ilt _ hA.r8 hA.r13 hA.r14 hA.rcx hA.rdx
  have ld : ∀ o v, (o, v) ∈ tbl m t A ∨ (o, v) ∈ tbC m rp ∨
      (o, v) ∈ [(96, A.qp + BitVec.ofNat 64 (16 * (p * bL m t))), (256, BitVec.ofNat 64 p)] →
      E.load 0 (o + 32) 8 = v := fun o v h => by
    have ho : o + 32 + 8 ≤ 5920 := by
      rcases h with h | h | h <;>
        simp only [tbl, tbC, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;> omega
    rw [load_eq (r := 0) rfl hmF ho, f_g m o]
    rcases h with h | h | h
    · exact hB.ws (o, v) h
    · exact hA.wc (o, v) h
    · exact hA.wp (o, v) h
  have lg : E.load 3 8 8 = gamP m (pcl m p i) := l3 8 (by decide)
  have lN : E.load 3 16 8 = BitVec.ofNat 64 (gamN m (pcl m p i)) := (l3 16 (by decide)).trans (toN _)
  have l112 : E.load 0 112 8 = BitVec.ofNat 64 (bL m t) := ld 80 _ (.inl (by simp [tbl]))
  have l128 : E.load 0 128 8 = A.qp + BitVec.ofNat 64 (16 * (p * bL m t)) := ld 96 _ (.inr (.inr (by simp)))
  have l288 : E.load 0 288 8 = BitVec.ofNat 64 p := ld 256 _ (.inr (.inr (by simp)))
  have l544 : E.load 0 544 8 = BitVec.ofNat 64 (paN m) := ld 512 _ (.inr (.inl (by simp [tbC])))
  have hp8 := pcN8 hpre hP hA.lt
  have hpa : paN m < 2 ^ 64 := (ew m (tmP m) 40).isLt
  have hnx := nx_eval (E := E) hp8 hA.ilt hA.rbx hA.r14
  have hpa' := pa_eval (E := E) hpa hA.lt l288 l544
  have cSkip : (SBool.or (.cmp .ult .W64 (.reg .rax) (.reg .rdi)) (.cmp .eq .W64 (.reg .rax) (.reg .rdi))).eval E =
      decide (reOf m t (pcl m p i) ≤ rsOf m t (pcl m p i)) := by
    rw [le_eval]
    show decide ((st.data.regs.get64 .rax).toNat ≤ (st.data.regs.get64 .rdi).toNat) = _
    rw [hA.rax, hA.rdi, lt64 hre64, lt64 hrs64]
  have cGam : (SBool.and (.not (.cmp .ult .W64 (.reg .rax) (.load 3 16 8)))
      (.not (.cmp .eq .W64 (.reg .rax) (.load 3 16 8)))).eval E =
      decide (gamN m (pcl m p i) < reOf m t (pcl m p i)) := by
    rw [gt_eval]
    show decide ((E.load 3 16 8).toNat < (st.data.regs.get64 .rax).toNat) = _
    rw [lN, hA.rax, lt64 hre64, lt64 hgN]
  have dT : (SBool.or (.cmp .ult .W64 (.reg .rax) (.reg .rdi)) (.cmp .eq .W64 (.reg .rax) (.reg .rdi))).eval E =
      true → ¬rsOf m t (pcl m p i) < reOf m t (pcl m p i) := fun h => by
    rw [cSkip] at h; have := of_decide_eq_true h; omega_only [this]
  have dF : (SBool.or (.cmp .ult .W64 (.reg .rax) (.reg .rdi)) (.cmp .eq .W64 (.reg .rax) (.reg .rdi))).eval E =
      false → rsOf m t (pcl m p i) < reOf m t (pcl m p i) := fun h => by
    rw [cSkip] at h; have := of_decide_eq_false h; omega_only [this]
  ok_split w664_ok with s0 s1 s1ax c5sp c5kp c5di c5si c5dx c5cx c5ww c5rg
  have skip : ∀ (S : SState) (st' : MachineState), Match E S st'.data → sk664 S = true →
      ¬rsOf m t (pcl m p i) < reOf m t (pcl m p i) →
      FB m t d0 A rc rp st' ∧ WordsAt st'.data.dmem (G m) (tbC m rp) ∧
      WordsAt st'.data.dmem (G m) [(96, A.qp + BitVec.ofNat 64 (16 * (p * bL m t))), (256, BitVec.ofNat 64 p)] ∧
      RowAt m st'.data.dmem rp (rowPI m t (fS m t).q p (i + 1)) ∧
      st'.data.regs.get64 .r8 = tmP m ∧ st'.data.regs.get64 .r9 = BitVec.ofNat 64 (bE m t) ∧
      st'.data.regs.get64 .r10 = BitVec.ofNat 64 (bS m t) ∧ st'.data.regs.get64 .r13 = pcP m p ∧
      st'.data.regs.get64 .r14 = BitVec.ofNat 64 (8 * (i + 1)) ∧
      st'.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * pcN m p) := by
    intro S st' hm' hS hns
    simp only [sk664, Bool.and_eq_true, beq_iff_eq] at hS
    obtain ⟨⟨⟨⟨hsp, hkp⟩, h14⟩, hmem⟩, -⟩ := hS
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
    have hsp' : rspOf st'.data = G m := (reg_of hm' hsp).trans ((eval_ptr rfl 32).trans (f32 m))
    refine ⟨fb_mv hpre hF hd hm'.df hsp' (reg_all hm' hkp (q := .rbp) (by simp))
      (reg_all hm' hkp (q := .r15) (by simp)), by rw [hd]; exact hA.wc, by rw [hd]; exact hA.wp,
      by rw [hd, rowPI_succ, clStep_skip hns]; exact hA.row, (reg_all hm' hkp (q := .r8) (by simp)).trans hA.r8,
      (reg_all hm' hkp (q := .r9) (by simp)).trans hA.r9, (reg_all hm' hkp (q := .r10) (by simp)).trans hA.r10,
      (reg_all hm' hkp (q := .r13) (by simp)).trans hA.r13, ?_, (reg_all hm' hkp (q := .rbx) (by simp)).trans hA.rbx⟩
    rw [reg_of hm' h14]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .r14) = _
    rw [hA.r14, addN, show 8 + 8 * i = 8 * (i + 1) by omega]
  walk_openWX hp w664 hwf (allWithin_box w664 w664_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hA.pc
      hm [] [] as st1 hm1 hc1 hpc1
  · -- An empty range, the next claim.
    have hns := dT hc1.2.1
    obtain ⟨hF1, hwc1, hwp1, hrow1, h8, h9, h10, h13, h14, hbx⟩ := skip _ _ hm1 s0 hns
    have h : (!(SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 8) (.reg .r14))).eval E) = true := hc1.1
    rw [hnx] at h
    have hi1 : i + 1 < pcN m p := by
      have := hA.ilt; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; omega_only [this, h]
    exact .done _ (.inl ⟨hpc1, hF1, hA.lt, hi1, h8, h9, h10, h13, h14, hbx, hwc1, hwp1, hrow1⟩)
  · -- An empty range, the next pattern.
    have hns := dT hc1.2.2.1
    obtain ⟨hF1, hwc1, -, hrow1, h8, h9, h10, -, -, -⟩ := skip _ _ hm1 s1 hns
    have h : (!(SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 8) (.reg .r14))).eval E) = false := hc1.2.1
    rw [hnx] at h
    have hi1 : i + 1 = pcN m p := by simpa only [Bool.not_eq_false', decide_eq_true_eq] using h
    have h' : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 288 8) (.lit 1)) (.load 0 544 8)).eval E = true := hc1.1
    rw [hpa'] at h'
    have hax : st1.data.regs.get64 .rax = BitVec.ofNat 64 (p + 1) := by
      rw [reg_of hm1 s1ax]
      show BinOp.apply .add .W64 (E.load 0 288 8) (BitVec.ofNat 64 1) = _
      rw [l288, addN]
    refine .done _ (.inr (.inl ⟨hpc1, hF1, of_decide_eq_true h', hax, h8, h9, h10, hwc1, ?_⟩))
    rw [rowP_succ, ← hi1]; exact hrow1
  · -- An empty range, the claims' end.
    have hns := dT hc1.2.2.1
    obtain ⟨hF1, -, -, hrow1, h8, -, -, -, -, -⟩ := skip _ _ hm1 s1 hns
    have h : (!(SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 8) (.reg .r14))).eval E) = false := hc1.2.1
    rw [hnx] at h
    have hi1 : i + 1 = pcN m p := by simpa only [Bool.not_eq_false', decide_eq_true_eq] using h
    have h' : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 288 8) (.lit 1)) (.load 0 544 8)).eval E = false :=
      hc1.1
    rw [hpa'] at h'
    have hp1 : p + 1 = paN m := by have := of_decide_eq_false h'; omega_only [this, hA.lt]
    refine .done _ (.inr (.inr ⟨hpc1, hF1, h8, ?_⟩))
    rw [rowClaims_eq, ← hp1, rowP_succ, ← hi1]; exact hrow1
  · -- `re` past `gamma`: refuted by `BP.gam`.
    exfalso
    have h : (SBool.and (.not (.cmp .ult .W64 (.reg .rax) (.load 3 16 8)))
      (.not (.cmp .eq .W64 (.reg .rax) (.load 3 16 8)))).eval E = true := hc1.1
    rw [cGam] at h
    have := of_decide_eq_true h
    omega_only [this, rr, hgam]
  · -- `re - start < rs - start`: refuted, `rs < re`.
    exfalso
    have hd' := dF hc1.2.2.1
    have h : (SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .rax) (.reg .r10))
      (.bin .sub .W64 (.reg .rdi) (.reg .r10))).eval E = true := hc1.1
    rw [ult_eval] at h
    change decide ((BinOp.apply .sub .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .r10)).toNat <
      (BinOp.apply .sub .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .r10)).toNat) = true at h
    rw [hA.rax, hA.rdi, hA.r10, subN (show bS m t ≤ reOf m t (pcl m p i) by omega_only [rr, hd']),
      subN (show bS m t ≤ rsOf m t (pcl m p i) by omega_only [rr]),
      lt64 (show reOf m t (pcl m p i) - bS m t < 2 ^ 64 by omega_only [hre64]),
      lt64 (show rsOf m t (pcl m p i) - bS m t < 2 ^ 64 by omega_only [hrs64])] at h
    have := of_decide_eq_true h
    omega_only [this, rr, hd']
  · -- `re - start` past the task's blocks: refuted, `re ≤ end`.
    exfalso
    have hd' := dF hc1.2.2.2.1
    have h : (SBool.and (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg .rax) (.reg .r10)) (.load 0 112 8)))
      (.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .rax) (.reg .r10)) (.load 0 112 8)))).eval E = true := hc1.1
    rw [gt_eval] at h
    change decide ((E.load 0 112 8).toNat <
      (BinOp.apply .sub .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .r10)).toNat) = true at h
    rw [l112, hA.rax, hA.r10, subN (show bS m t ≤ reOf m t (pcl m p i) by omega_only [rr, hd']), lt64 hbL64,
      lt64 (show reOf m t (pcl m p i) - bS m t < 2 ^ 64 by omega_only [hre64])] at h
    have := of_decide_eq_true h
    omega_only [this, rr, hd', hbl]
  · -- `dot`.
    have hd' := dF hc1.2.2.2.1
    have hbs : bS m t ≤ rsOf m t (pcl m p i) := rr.1
    have hbr : bS m t ≤ reOf m t (pcl m p i) := by omega_only [rr, hd']
    have hf1 := frR hm1 hwf c5ww (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hX1 : ∀ q : BitVec 64, (∃ w ∈ [(0, 24, 32)], (F m).toNat + w.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + w.2.2) → (Z m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat := fun q h => by
      have := inLim (lo := 24) (hi := 32) (by decide) h
      exact ⟨by omega_only [this, f1], by omega_only [this, f0, g3]⟩
    have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 c5sp).trans (eval_ptr rfl 24)
    have hcf1 := hB.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (by have := hX1 q h; omega_only [this, g4]))
      hm1.df hk1
    have hfr1 : SameOutside d0 st1.data.dmem (W0 m d0) := (hB.fr.trans hf1).mono fun q h =>
      h.elim id fun h => .inl (stk_z hpre (X := fun q => (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat)
        (fun _ h => h) (by have := hX1 q h; exact ⟨this.1, by omega_only [this, g4]⟩))
    have hps1 := ps_stk hpre hf1 (fun q h => by have := hX1 q h; exact ⟨this.1, by omega_only [this, g4]⟩) hk0
      hB.heap hF.ps
    have ha1 : FieldDot.aP st1.data = gamP m (pcl m p i) + BitVec.ofNat 64 (16 * rsOf m t (pcl m p i)) := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 c5di]
      show BinOp.apply .add .W64 (E.load 3 8 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .rdi)
        (BitVec.ofNat 64 4)) = _
      rw [lg, hA.rdi]
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, shl4]
    have hsi1 : FieldDot.nOf st1.data = reOf m t (pcl m p i) - rsOf m t (pcl m p i) := by
      unfold FieldDot.nOf
      rw [reg_of hm1 c5si]
      show (BinOp.apply .sub .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rdi)).toNat = _
      rw [hA.rax, hA.rdi, subN (Nat.le_of_lt hd'),
        lt64 (show reOf m t (pcl m p i) - rsOf m t (pcl m p i) < 2 ^ 64 by omega_only [hre64])]
    have hcx1 : FieldDot.mOf st1.data = reOf m t (pcl m p i) - rsOf m t (pcl m p i) := by
      unfold FieldDot.mOf
      rw [reg_of hm1 c5cx]
      show (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .r10))
        (BinOp.apply .sub .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .r10))).toNat = _
      rw [hA.rax, hA.rdi, hA.r10, subN hbr, subN hbs,
        subN (show rsOf m t (pcl m p i) - bS m t ≤ reOf m t (pcl m p i) - bS m t by omega_only [hd']),
        show reOf m t (pcl m p i) - bS m t - (rsOf m t (pcl m p i) - bS m t) =
          reOf m t (pcl m p i) - rsOf m t (pcl m p i) by omega_only [hbs, hd'],
        lt64 (show reOf m t (pcl m p i) - rsOf m t (pcl m p i) < 2 ^ 64 by omega_only [hre64])]
    have hb1 : FieldDot.bP st1.data = A.qp + BitVec.ofNat 64 (16 * (p * bL m t)) +
        BitVec.ofNat 64 (16 * (rsOf m t (pcl m p i) - bS m t)) := by
      show st1.data.regs.get64 .rdx = _
      rw [reg_of hm1 c5dx]
      show BinOp.apply .add .W64 (E.load 0 128 8) (BinOp.apply .shl .W64 (BinOp.apply .sub .W64
        (st.data.regs.get64 .rdi) (st.data.regs.get64 .r10)) (BitVec.ofNat 64 4)) = _
      rw [l128, hA.rdi, hA.r10, subN hbs]
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, shl4]
    have hPre := pre664 hpre hP hB hk1 hA.lt hA.ilt hd' hsp1 ha1 hsi1 hcx1 hb1
    have hv := val664 hpre hP hB hA.lt hA.ilt hd' hfr1 hps1 ha1 hsi1 hcx1 hb1
    have hT : (FieldDot.T st1.data).toNat = (F m).toNat - 920 := by
      unfold FieldDot.T
      rw [BitVec.toNat_sub, hsp1, f_add hpre (by decide), BitVec.toNat_ofNat]
      omega_only [f1, f2, g0, g1]
    have hXd : ∀ q, InRange (FieldDot.T st1.data) 944 q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat :=
      fun q h => by
        rw [inRange_iff (by rw [hT]; omega_only [f1, f2, hSl]), hT] at h
        omega_only [h, f1, f0, g3]
    refine CallFrame.stepWX hcf1 hpc1 hdot hPre (fun q h => wtZG hpre (hXd q h)) (X := InRange
        (FieldDot.T st1.data) 944)
      (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) (sv_safe hpre (hk.trans hk1) fun q h => .inl (by
        have := hXd q h; omega_only [this, g4])) fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
    have hS : ∀ q, ((∃ w ∈ [(0, 24, 32)], (F m).toNat + w.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + w.2.2) ∨
        InRange (FieldDot.T st1.data) 944 q) → StkW m [] q := fun q h => by
      have : (Z m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat := h.elim (hX1 q) (hXd q)
      exact ⟨⟨this.1, by omega_only [this, g4]⟩, .inr (.inl this.2)⟩
    have hf12 := hf1.trans hq2.2.2.1
    have hk2 : Kept st1.data.dmem st2.data.dmem := hq2.2.2.2.2.1
    have kG := hpre.kG
    have hbw := AllocModel.base_nw
    unfold Apart at kG
    unfold NoWrap at hbw
    have hlv : ∀ q, live st2.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf12 fun j hj h => by
      have := (hS _ h).1
      rw [toNat_add_ofNat _ _ (by omega_only [hbw, hj])] at this
      omega_only [this, kG, hj, g0, g1, hs]
    have hsp2' : rspOf st2.data = G m := by rw [rsp_back hsp1 hsp2]; exact f32 m
    have hF2 : FB m t d0 A rc rp st2 := fb_gen hpre hF hf12 (lim := []) (fun q h => .inl (hS q h)) (by decide)
      (hk1.trans hk2) (fun q _ => hlv q) (hq2.2.2.2.2.2.trans hm1.df) hsp2'
      (by rw [hcs2 .rbp rfl, reg_all hm1 c5kp (q := .rbp) (by simp)]; exact hB.rbp)
      (by rw [hcs2 .r15 rfl, reg_all hm1 c5kp (q := .r15) (by simp)]; exact hB.r15)
    have hr : ∀ q, calleeSaved q = true → q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] →
        st2.data.regs.get64 q = st.data.regs.get64 q := fun q hc hq => (hcs2 q hc).trans (reg_all hm1 c5kp hq)
    exact step684W hp hpre hP st2 ⟨hpc2, hF2, hA.lt, hA.ilt, hd', hq2.1.trans (hv 0), hq2.2.1.trans (hv 1),
      (hr .r12 rfl (by simp)).trans hA.r12, (hr .r13 rfl (by simp)).trans hA.r13,
      (hr .r14 rfl (by simp)).trans hA.r14, (hr .rbx rfl (by simp)).trans hA.rbx,
      ws_keep hpre hA.wc hf12 [] (fun q h => (hS q h).2) [224, 128, 416, 512] rfl (by decide),
      ws_keep hpre hA.wp hf12 [] (fun q h => (hS q h).2) [96, 256] rfl (by decide),
      row_gen hpre hk0 hf12 (fun q h => .inl (hS q h).1) hF.rcap hF.rb hA.row⟩

end

end X86.Pilot.NC35FinS649b

end
