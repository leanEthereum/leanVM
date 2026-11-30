module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35FinS649a
public import X86.Cfg.SpecWNC35FinS649b
public import X86.Cfg.SpecWNC35FinS649c
import all X86.Pilot.NC35FinWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35FinS649a`

`step659`, `step649`, `s649` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35FinS649a

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinKit2
open X86.Pilot.NC35FinWalks X86.Pilot.NC35FinS649c X86.Pilot.NC35FinS649b
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The range's end** (659 to 664, then `step664`). -/
theorem step659W {k : Nat} (hp : Placed code k) (hdot : SpecWX Alloc.Reg (Labels.label dotL) FieldDot.Pre
    FieldDot.Wt FieldDot.Post)
    {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} {p i : Nat}
    (st : MachineState) (hA : C659 k m t d0 A rc rp p i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C649 k m t d0 A rc rp p (i + 1) st' ∨ C633 k m t d0 A rc
        rp (p + 1) st' ∨
      C702 k m t d0 A rc rp st') st := by
  have hF := hA.fb
  have hB := hF.bd
  have hbE : bE m t ≤ (nbW m).toNat := Nat.min_le_right _ _
  have hnb := hP.nb57
  have hbE64 : bE m t < 2 ^ 64 := by omega_only [hbE, hnb]
  have hcE : cE m (pcl m p i) < 2 ^ 64 := (ew m (cla m (pcl m p i)) 32).isLt
  let E := Env.ofMachine st.data (R4 m p i) (fun _ => 0) 0
  obtain ⟨hwf, -, -, l3⟩ := env4 hpre hP hB hA.lt hA.ilt 0
  have hm : Match E S659 st.data := m659 hpre hP hB hA.lt hA.ilt _ hA.r8 hA.r13 hA.r14 hA.rcx hA.rdx
  have lE : E.load 3 32 8 = BitVec.ofNat 64 (cE m (pcl m p i)) := (l3 32 (by decide)).trans (toN _)
  have cc : (SBool.cmp .ult .W64 (.load 3 32 8) (.reg .r9)).eval E = decide (cE m (pcl m p i) < bE m t) := by
    rw [ult_eval]
    show decide ((E.load 3 32 8).toNat < (st.data.regs.get64 .r9).toNat) = _
    rw [lE, hA.r9, lt64 hcE, lt64 hbE64]
  ok_split w659_ok with s0 s1 s0ax s1ax
  have go : ∀ (S : SState) (st' : MachineState), Match E S st'.data → st659 S = true →
      st'.pc = Host.addrOf (k + 664) → st'.data.regs.get64 .rax = BitVec.ofNat 64 (reOf m t (pcl m p i)) →
      Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C649 k m t d0 A rc rp p (i + 1) st' ∨ C633 k m t d0 A rc
          rp (p + 1) st' ∨
        C702 k m t d0 A rc rp st') st' := by
    intro S st' hm' hS hpc' hax
    simp only [st659, Bool.and_eq_true, beq_iff_eq] at hS
    obtain ⟨⟨hsp, hkp⟩, hmem⟩ := hS
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
    have hsp' : rspOf st'.data = G m := (reg_of hm' hsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hr : ∀ q ∈ [Reg64.rbx, .rbp, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r12, .r13, .r14, .r15],
        st'.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm' hkp hq
    exact step664W hp hdot hpre hP st' ⟨hpc', fb_mv hpre hF hd hm'.df hsp' (hr .rbp (by simp)) (hr .r15 (by simp)),
      hA.lt, hA.ilt, (hr .r8 (by simp)).trans hA.r8, (hr .r9 (by simp)).trans hA.r9,
      (hr .r10 (by simp)).trans hA.r10, (hr .r13 (by simp)).trans hA.r13, (hr .r14 (by simp)).trans hA.r14,
      (hr .rbx (by simp)).trans hA.rbx, by rw [hd]; exact hA.wc, by rw [hd]; exact hA.wp, by rw [hd]; exact hA.row,
      (hr .r12 (by simp)).trans hA.r12, (hr .rcx (by simp)).trans hA.rcx, (hr .rdx (by simp)).trans hA.rdx,
      (hr .rdi (by simp)).trans hA.rdi, hax⟩
  walk_openWX hp w659 hwf (allWithin_box w659 w659_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hA.pc
      hm [] [] as st1 hm1 hc1 hpc1
  · have h : (SBool.cmp .ult .W64 (.load 3 32 8) (.reg .r9)).eval E = true := hc1.1
    rw [cc] at h
    have := of_decide_eq_true h
    refine go _ _ hm1 s0 hpc1 ?_
    rw [reg_of hm1 s0ax, show reOf m t (pcl m p i) = cE m (pcl m p i) from by
      unfold reOf; exact Nat.min_eq_left (Nat.le_of_lt this)]
    exact lE
  · have h : (SBool.cmp .ult .W64 (.load 3 32 8) (.reg .r9)).eval E = false := hc1.1
    rw [cc] at h
    have := of_decide_eq_false h
    refine go _ _ hm1 s1 hpc1 ?_
    rw [reg_of hm1 s1ax, show reOf m t (pcl m p i) = bE m t from by
      unfold reOf; exact Nat.min_eq_right (Nat.le_of_not_lt this)]
    exact hA.r9

/-- **A claim's head** (649 to 659, then `step659`): the claim's index inside the claims (`BP.pcl`). -/
theorem step649W {k : Nat} (hp : Placed code k) (hdot : SpecWX Alloc.Reg (Labels.label dotL) FieldDot.Pre
    FieldDot.Wt FieldDot.Post)
    {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} {p i : Nat}
    (st : MachineState) (hA : C649 k m t d0 A rc rp p i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C649 k m t d0 A rc rp p (i + 1) st' ∨ C633 k m t d0 A rc
        rp (p + 1) st' ∨
      C702 k m t d0 A rc rp st') st := by
  have hF := hA.fb
  have hB := hF.bd
  have hcl := hP.pcl p hA.lt i hA.ilt
  have hne := hP.ne t hB.lo hB.hi
  have hbE : bE m t ≤ (nbW m).toNat := Nat.min_le_right _ _
  have hnb := hP.nb57
  have hbS64 : bS m t < 2 ^ 64 := by omega_only [hne, hbE, hnb]
  have hcS : cS m (pcl m p i) < 2 ^ 64 := (ew m (cla m (pcl m p i)) 24).isLt
  have hclN : clN m < 2 ^ 64 := (ew m (tmP m) 16).isLt
  have hc64 : pcl m p i < 2 ^ 64 := (ew m (pcP m p) (8 * i)).isLt
  let E := Env.ofMachine st.data (R4 m p i) (fun _ => 0) 0
  obtain ⟨hwf, l1, l2, l3⟩ := env4 hpre hP hB hA.lt hA.ilt 0
  have hm : Match E S649 st.data := m649 hpre hP hB hA.lt hA.ilt _ hA.r8 hA.r13 hA.r14
  have l1' : E.load 1 0 8 = BitVec.ofNat 64 (pcl m p i) := l1
  have l2' : E.load 2 16 8 = BitVec.ofNat 64 (clN m) := (l2 16 (by decide)).trans (toN _)
  have lS : E.load 3 24 8 = BitVec.ofNat 64 (cS m (pcl m p i)) := (l3 24 (by decide)).trans (toN _)
  have cG : (SBool.and (.not (.cmp .ult .W64 (.load 3 24 8) (.reg .r10)))
      (.not (.cmp .eq .W64 (.load 3 24 8) (.reg .r10)))).eval E = decide (bS m t < cS m (pcl m p i)) := by
    rw [gt_eval]
    show decide ((st.data.regs.get64 .r10).toNat < (E.load 3 24 8).toNat) = _
    rw [hA.r10, lS, lt64 hbS64, lt64 hcS]
  ok_split w649_ok with s1 s2 s1di s2di
  have go : ∀ (S : SState) (st' : MachineState), Match E S st'.data → st649 S = true →
      st'.pc = Host.addrOf (k + 659) → st'.data.regs.get64 .rdi = BitVec.ofNat 64 (rsOf m t (pcl m p i)) →
      Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C649 k m t d0 A rc rp p (i + 1) st' ∨ C633 k m t d0 A rc
          rp (p + 1) st' ∨
        C702 k m t d0 A rc rp st') st' := by
    intro S st' hm' hS hpc' hdi
    simp only [st649, Bool.and_eq_true, beq_iff_eq] at hS
    obtain ⟨⟨⟨⟨⟨hsp, hkp⟩, hcx⟩, hdx⟩, h12⟩, hmem⟩ := hS
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
    have hsp' : rspOf st'.data = G m := (reg_of hm' hsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r8, .r9, .r10, .r13, .r14, .r15],
        st'.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm' hkp hq
    have hdx' : st'.data.regs.get64 .rdx = BitVec.ofNat 64 (5 * pcl m p i) := by
      rw [reg_of hm' hdx]
      show BinOp.apply .add .W64 (E.load 1 0 8) (BinOp.apply .mul .W64 (E.load 1 0 8) (BitVec.ofNat 64 4)) = _
      rw [l1', mulN, addN, show pcl m p i + pcl m p i * 4 = 5 * pcl m p i by omega]
    exact step659W hp hdot hpre hP st' ⟨hpc', fb_mv hpre hF hd hm'.df hsp' (hr .rbp (by simp)) (hr .r15 (by simp)),
      hA.lt, hA.ilt, (hr .r8 (by simp)).trans hA.r8, (hr .r9 (by simp)).trans hA.r9,
      (hr .r10 (by simp)).trans hA.r10, (hr .r13 (by simp)).trans hA.r13, (hr .r14 (by simp)).trans hA.r14,
      (hr .rbx (by simp)).trans hA.rbx, by rw [hd]; exact hA.wc, by rw [hd]; exact hA.wp, by rw [hd]; exact hA.row,
      (reg_of hm' h12).trans l1', (reg_of hm' hcx).trans (l2 8 (by decide)), hdx', hdi⟩
  walk_openWX hp w649 hwf (allWithin_box w649 w649_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hA.pc
      hm [] [] as st1 hm1 hc1 hpc1
  · -- The claim's index past the claims: refuted by `BP.pcl`.
    exfalso
    have h : (SBool.not (.cmp .ult .W64 (.load 1 0 8) (.load 2 16 8))).eval E = true := hc1.1
    rw [nult_eval] at h
    change decide ((E.load 2 16 8).toNat ≤ (E.load 1 0 8).toNat) = true at h
    rw [l2', l1', lt64 hclN, lt64 hc64] at h
    have := of_decide_eq_true h
    omega_only [this, hcl]
  · have h : (SBool.and (.not (.cmp .ult .W64 (.load 3 24 8) (.reg .r10)))
      (.not (.cmp .eq .W64 (.load 3 24 8) (.reg .r10)))).eval E = true := hc1.1
    rw [cG] at h
    have := of_decide_eq_true h
    refine go _ _ hm1 s1 hpc1 ?_
    rw [reg_of hm1 s1di, show rsOf m t (pcl m p i) = cS m (pcl m p i) from by
      unfold rsOf; exact Nat.max_eq_left (Nat.le_of_lt this)]
    exact lS
  · have h : (SBool.and (.not (.cmp .ult .W64 (.load 3 24 8) (.reg .r10)))
      (.not (.cmp .eq .W64 (.load 3 24 8) (.reg .r10)))).eval E = false := hc1.1
    rw [cG] at h
    have := of_decide_eq_false h
    refine go _ _ hm1 s2 hpc1 ?_
    rw [reg_of hm1 s2di, show rsOf m t (pcl m p i) = bS m t from by
      unfold rsOf; exact Nat.max_eq_right (Nat.le_of_not_lt this)]
    exact hA.r10

/-- **`S649`**, `dot`'s contract given. -/
theorem s649W {k : Nat} (hp : Placed code k) (hdot : SpecWX Alloc.Reg (Labels.label dotL) FieldDot.Pre FieldDot.Wt
    FieldDot.Post) :
    S649W k := fun _ hpre hP _ _ _ _ _ _ _ st h => step649W hp hdot hpre hP st h

end

end X86.Pilot.NC35FinS649a

end
