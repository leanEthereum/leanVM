module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35FinS649c
import all X86.Pilot.NC35FinWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35FinS649c`

`step684` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35FinS649c

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinKit2
open X86.Pilot.NC35FinWalks X86.Pilot.NC35FinRingRow
open X86.Model
open X86.Pilot.FieldDot (xs)
open X86.Pilot.ReduceMap (red64)
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **Back from `dot`** (684 to 649, 633 or 702): the element stored, the loops' tests. -/
theorem step684W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat}
    {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} {p i : Nat} (st : MachineState)
    (hA : C684 k m t d0 A rc rp p i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C649 k m t d0 A rc rp p (i + 1) st' ∨ C633 k m t d0 A rc
        rp (p + 1) st' ∨
      C702 k m t d0 A rc rp st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hA.fb
  have hB := hF.bd
  have hk0 := hB.k0
  have hk : Kept m.dmem st.data.dmem := hk0.trans hB.kp
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hcl : pcl m p i < clN m := hP.pcl p hA.lt i hA.ilt
  have hnT := nT_eq hP
  have hcap := hF.rcap
  have hrc : rc ≠ 0 := fun e => by rw [e] at hcap; simp at hcap; omega_only [hcap, hcl, hnT]
  have hrb := hF.rb hrc
  have hrn := hrb.nw
  unfold NoWrap at hrn
  have hc16 : (rp + BitVec.ofNat 64 (16 * pcl m p i)).toNat = rp.toNat + 16 * pcl m p i :=
    toNat_add_ofNat _ _ (by omega_only [hrn, hcap, hcl, hnT])
  have hm1 : Mapped st.data.dmem (rp + BitVec.ofNat 64 (16 * pcl m p i)) 16 :=
    mapped_sub hrb.map hrb.nw (by omega_only [hc16]) (by omega_only [hc16, hcap, hcl, hnT])
  have hn1 : NoWrap (rp + BitVec.ofNat 64 (16 * pcl m p i)) 16 := by
    unfold NoWrap; omega_only [hc16, hrn, hcap, hcl, hnT]
  obtain ⟨hmF0, hnF0⟩ := mapF hpre hk0
  have ap := apart_fresh hmF0 hnF0 (by decide) hrb.fresh hrb.nw (by omega_only [hcap, hcl, hnT])
  unfold Apart at ap
  have fresh : ∀ q, InRange rp (16 * rc.toNat) q → d0.get? q = none := fun q h => by
    obtain ⟨j, hj, rfl⟩ := in_off h
    exact hrb.fresh j hj
  let E := Env.ofMachine st.data [(F m, 5920), (rp + BitVec.ofNat 64 (16 * pcl m p i), 16)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hmF, hnF⟩, ⟨hm1, hn1⟩] [ap, hc16, hcap, hcl, hnT]
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have ld : ∀ o v, (o, v) ∈ tbl m t A ∨ (o, v) ∈ cstT m ∨ (o, v) ∈ tbC m rp ∨
      (o, v) ∈ [(96, A.qp + BitVec.ofNat 64 (16 * (p * bL m t))), (256, BitVec.ofNat 64 p)] →
      E.load 0 (o + 32) 8 = v := fun o v h => by
    have ho : o + 32 + 8 ≤ 5920 := by
      rcases h with h | h | h | h <;>
        simp only [tbl, cstT, tbC, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;> omega
    rw [load_eq (r := 0) rfl hmF ho, f_g m o]
    rcases h with h | h | h | h
    · exact hB.ws (o, v) h
    · exact cst_ws hB.cst (o, v) h
    · exact hA.wc (o, v) h
    · exact hA.wp (o, v) h
  have hm : Match E S684 st.data := by
    match_with using [S684] [hrsp] [hal]
    rw [Env.base_eq (r := 1) rfl]
    show BinOp.apply .add .W64 (E.load 0 256 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r12)
      (BitVec.ofNat 64 4)) = _
    rw [show E.load 0 256 8 = rp from ld 224 rp (.inr (.inr (.inl (by simp [tbC])))), hA.r12]
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, shl4,
      BitVec.ofInt_ofNat, BitVec.add_zero]
  have l160 : E.load 0 160 8 = BitVec.ofNat 64 (nT m) :=
    (ld 128 _ (.inr (.inr (.inl (by simp [tbC]))))).trans (toN _)
  have hT64 : nT m < 2 ^ 64 := (nTW m).isLt
  have hc64 : pcl m p i < 2 ^ 64 := (ew m (pcP m p) (8 * i)).isLt
  ok_split w684_ok with s1 s2 s2ax
  have post : ∀ (S : SState) (st' : MachineState), Match E S st'.data → st684 S = true →
      FB m t d0 A rc rp st' ∧ WordsAt st'.data.dmem (G m) (tbC m rp) ∧
      WordsAt st'.data.dmem (G m) [(96, A.qp + BitVec.ofNat 64 (16 * (p * bL m t))), (256, BitVec.ofNat 64 p)] ∧
      RowAt m st'.data.dmem rp (rowPI m t (fS m t).q p (i + 1)) ∧
      st'.data.regs.get64 .r8 = tmP m ∧ st'.data.regs.get64 .r9 = BitVec.ofNat 64 (bE m t) ∧
      st'.data.regs.get64 .r10 = BitVec.ofNat 64 (bS m t) ∧ st'.data.regs.get64 .r13 = pcP m p ∧
      st'.data.regs.get64 .r14 = BitVec.ofNat 64 (8 * (i + 1)) ∧
      st'.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * pcN m p) := by
    intro S st' hm' hS
    simp only [st684, Bool.and_eq_true, beq_iff_eq] at hS
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hkp⟩, h8⟩, h9⟩, h10⟩, h14⟩, hw0⟩, hw8⟩, hww⟩, hrg⟩ := hS
    have hf' := frR hm' hwf hww (r := 1) rfl (by decide)
    have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hX : ∀ q, (∃ w ∈ [(1, 0, 16)], (rp + BitVec.ofNat 64 (16 * pcl m p i)).toNat + w.2.1 ≤ q.toNat ∧
        q.toNat < (rp + BitVec.ofNat 64 (16 * pcl m p i)).toNat + w.2.2) → InRange rp (16 * rc.toNat) q := by
      intro q hq
      have h := inLim (lo := 0) (hi := 16) (by decide) hq
      rw [hc16] at h
      rw [inRange_iff hrn]
      omega_only [h, hcap, hcl, hnT]
    have hsp' : rspOf st'.data = G m := (reg_of hm' hsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hF' := fb_row hpre hF hrc hf' hX hk' hm'.df hsp' ((reg_all hm' hkp (q := .rbp) (by simp)).trans hB.rbp)
      ((reg_all hm' hkp (q := .r15) (by simp)).trans hB.r15)
    refine ⟨hF', ws_keep hpre hA.wc hf' [] (fun q h => .inr (out_frame hpre hk0 (.inl (fresh q (hX q h)))))
      [224, 128, 416, 512] rfl (by decide), ws_keep hpre hA.wp hf' [] (fun q h => .inr (out_frame hpre hk0
      (.inl (fresh q (hX q h))))) [96, 256] rfl (by decide), ?_, ?_, ?_, ?_,
      (reg_all hm' hkp (q := .r13) (by simp)).trans hA.r13, ?_, (reg_all hm' hkp (q := .rbx) (by simp)).trans hA.rbx⟩
    · rw [rowPI_succ, clStep_dot hA.dot]
      intro a ha
      have hw : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (rp + BitVec.ofNat 64 (16 * pcl m p i) + BitVec.ofNat 64 o) =
          (loadSym S.mem 1 o 8).eval E := fun o ho => hm'.word hwf (r := 1) (sz := 16) (by rw [hrg]; rfl) rfl ho
      by_cases h0 : a = 2 * pcl m p i
      · subst h0
        rw [upd2_0, show 8 * (2 * pcl m p i) = 16 * pcl m p i + 0 by omega, ← add_off, hw 0 (by decide), hw0]
        exact hA.rax
      by_cases h1 : a = 2 * pcl m p i + 1
      · subst h1
        rw [upd2_1, show 8 * (2 * pcl m p i + 1) = 16 * pcl m p i + 8 by omega, ← add_off, hw 8 (by decide), hw8]
        exact hA.rdx
      rw [upd2_ne _ _ _ h0 h1, hf'.word fun j hj hx => ?_]
      · exact hA.row a ha
      · rw [add_off] at hx
        have h := inLim (lo := 0) (hi := 16) (by decide) hx
        rw [hc16, toNat_add_ofNat _ _ (by omega_only [hrn, ha, hj, hcap])] at h
        omega_only [h, h0, h1, hj]
    · rw [reg_of hm' h8]; exact ld 16 (cw m 24) (.inr (.inl (by simp [cstT])))
    · rw [reg_of hm' h9]; exact ld 72 _ (.inl (by simp [tbl]))
    · rw [reg_of hm' h10]; exact ld 64 _ (.inl (by simp [tbl]))
    · rw [reg_of hm' h14]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .r14) = _
      rw [hA.r14, addN, show 8 + 8 * i = 8 * (i + 1) by omega]
  have hp8 := pcN8 hpre hP hA.lt
  have hpa : paN m < 2 ^ 64 := (ew m (tmP m) 40).isLt
  have l288 : E.load 0 288 8 = BitVec.ofNat 64 p := ld 256 _ (.inr (.inr (.inr (by simp))))
  have l544 : E.load 0 544 8 = BitVec.ofNat 64 (paN m) := ld 512 _ (.inr (.inr (.inl (by simp [tbC]))))
  have hnx := nx_eval (E := E) hp8 hA.ilt hA.rbx hA.r14
  have hpa' := pa_eval (E := E) hpa hA.lt l288 l544
  walk_openWX hp w684 hwf (allWithin_box w684 w684_w (r := 1) (lo := 0) (hi := 16) rfl (by decide) (fun a h1 h2
      => covNB (lo := 0)
      (hi := 16 * rc.toNat) hk0 hrb (Nat.le_refl _) a (by omega_only [h1, hc16])
      (by omega_only [h2, hc16, hcap, hcl, hnT]))) hA.pc hm [hA.r12, l160] [hcl, hnT, hT64, hc64] as st1 hm1 hc1 hpc1
  · obtain ⟨hF1, hwc1, hwp1, hrow1, h8, h9, h10, h13, h14, hbx⟩ := post _ _ hm1 s1
    have h : (!(SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 8) (.reg .r14))).eval E) = true := hc1.1
    rw [hnx] at h
    have hi1 : i + 1 < pcN m p := by
      have := hA.ilt; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; omega_only [this, h]
    exact .done _ (.inl ⟨hpc1, hF1, hA.lt, hi1, h8, h9, h10, h13, h14, hbx, hwc1, hwp1, hrow1⟩)
  · obtain ⟨hF1, hwc1, -, hrow1, h8, h9, h10, -, -, -⟩ := post _ _ hm1 s2
    have h : (!(SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 8) (.reg .r14))).eval E) = false := hc1.2.1
    rw [hnx] at h
    have hi1 : i + 1 = pcN m p := by simpa only [Bool.not_eq_false', decide_eq_true_eq] using h
    have h' : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 288 8) (.lit 1)) (.load 0 544 8)).eval E = true := hc1.1
    rw [hpa'] at h'
    have hax : st1.data.regs.get64 .rax = BitVec.ofNat 64 (p + 1) := by
      rw [reg_of hm1 s2ax]
      show BinOp.apply .add .W64 (E.load 0 288 8) (BitVec.ofNat 64 1) = _
      rw [l288, addN]
    refine .done _ (.inr (.inl ⟨hpc1, hF1, of_decide_eq_true h', hax, h8, h9, h10, hwc1, ?_⟩))
    rw [rowP_succ, ← hi1]; exact hrow1
  · obtain ⟨hF1, -, -, hrow1, h8, -, -, -, -, -⟩ := post _ _ hm1 s2
    have h : (!(SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 8) (.reg .r14))).eval E) = false := hc1.2.1
    rw [hnx] at h
    have hi1 : i + 1 = pcN m p := by simpa only [Bool.not_eq_false', decide_eq_true_eq] using h
    have h' : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 288 8) (.lit 1)) (.load 0 544 8)).eval E = false :=
      hc1.1
    rw [hpa'] at h'
    have hp1 : p + 1 = paN m := by have := hA.lt; have := of_decide_eq_false h'; omega_only [this, hA.lt]
    refine .done _ (.inr (.inr ⟨hpc1, hF1, h8, ?_⟩))
    rw [rowClaims_eq, ← hp1, rowP_succ, ← hi1]; exact hrow1

end

end X86.Pilot.NC35FinS649c

end
