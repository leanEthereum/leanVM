module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnPatT4
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWNC35TurnPat0
public import X86.Cfg.SpecWNC35TurnPatT0
public import X86.Cfg.SpecWNC35TurnPatT1
public import X86.Cfg.SpecWNC35TurnPatT2
public import X86.Cfg.SpecWNC35TurnPatT3
public import X86.Cfg.SpecWNC35TurnPfx1
public import X86.Cfg.SpecWNC35Kit3
import all X86.Pilot.NC35TurnWalks
import all X86.Pilot.NC35TurnPatTW

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnPatT4`

`step318` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnPatT4

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit
open X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnConst X86.Pilot.NC35TurnPatTM
open X86.Pilot.NC35TurnPatTC X86.Pilot.NC35TurnPatTW X86.Pilot.NC35TurnPatT0 X86.Pilot.NC35TurnPatT1
open X86.Pilot.NC35TurnPatT2 X86.Pilot.NC35TurnPatT3 X86.Pilot.NC35TurnPfx1
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The second scan's body** (318). -/
theorem step318W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {p j : Nat} (st : MachineState) (hpc : st.pc = Host.addrOf (k + 318))
    (hS : Sc2 m t h d0 A p j st) (hj : j < pcN m p) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => (st'.pc = Host.addrOf (k + 315) ∧ Sc2 m t h d0 A p (j + 1) st') ∨
      Gl k m t h d0 A p st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hK := hS.pk
  have hB := hK.fb.bd
  have hk := hB.cf.kept
  have hlt := hK.lt
  have hH := hB.heap
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmF0, hnF0⟩ := mapF hpre hB.k0
  obtain ⟨⟨m1, n1⟩, ⟨m2, n2⟩, a01, a02, a12, e1, e2⟩ := scanRegions hpre hP hk hlt hj
  obtain ⟨⟨m10, n10⟩, ⟨m20, n20⟩, -, -, -, -, -⟩ := scanRegions hpre hP hB.k0 hlt hj
  have hcl := hP.pcl p hlt j hj
  -- `q`'s elements `i - 1` and `i`.
  have hb : bS m t < h := Classical.byContradiction fun hc => by
    have := sm_false0 hK.fb.lo hc
    rw [hS.smt] at this
    exact absurd this (by decide)
  have hinq := qi_lt hlt hK.fb.lo hK.fb.hi
  have hi1 : 1 ≤ qi m t h p := by unfold qi; omega_only [hb]
  have hil : qi m t h p - 1 < nq m t := by omega_only [hinq]
  obtain ⟨m3, n3, e3⟩ := qEl hH hil
  obtain ⟨m4, n4, e4⟩ := qEl hH hinq
  have a34 : Apart (A.qp + BitVec.ofNat 64 (16 * (qi m t h p - 1))) 16
      (A.qp + BitVec.ofNat 64 (16 * qi m t h p)) 16 := by
    unfold Apart; rw [e3, e4]; omega_only [hi1]
  let E := Env.ofMachine st.data [(F m, 5920), (pcP m p + BitVec.ofNat 64 (8 * j), 8), (cla m (pcl m p j), 40),
    (A.qp + BitVec.ofNat 64 (16 * (qi m t h p - 1)), 16), (A.qp + BitVec.ofNat 64 (16 * qi m t h p), 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨m1, n1⟩, ⟨m2, n2⟩, ⟨m3, n3⟩, ⟨m4, n4⟩, trivial⟩
    (.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact a01
      · exact a02
      · exact q_apart hH hil hmF0 hnF0 (by simp)
      · exact q_apart hH hinq hmF0 hnF0 (by simp)) (.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact a12
      · exact q_apart hH hil m10 n10 (by simp)
      · exact q_apart hH hinq m10 n10 (by simp)) (.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact q_apart hH hil m20 n20 (by simp)
      · exact q_apart hH hinq m20 n20 (by simp)) (.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact a34) (.cons (fun _ h => absurd h List.not_mem_nil) .nil)))))
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have l10 : E.load 1 0 8 = ew m (pcP m p) (8 * j) := by
    rw [load_eq (r := 1) rfl m1 (by decide), BitVec.add_zero]
    exact pcl_w hpre hP hB hlt hj
  have hwd0 : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  have l88 : E.load 0 88 8 = A.qp := (hwd0 56 (by decide)).trans (hB.ws _ (.tail _ (.tail _ (.head _))))
  have l216 : E.load 0 216 8 = BitVec.ofNat 64 (qi m t h p) := (hwd0 184 (by decide)).trans hS.w184
  have l120 : E.load 0 120 8 = BitVec.ofNat 64 (nq m t) :=
    (hwd0 88 (by decide)).trans (hB.ws _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have hrax := hS.rax
  have hrdi := hS.rdi
  have hrdx := hS.rdx
  have hm : Match E S318 st.data := by
    match_with using [S318] [hrsp] [hal]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rdi) = _
      rw [hrax, hrdi, Env.base_eq rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      rfl
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdx)
        (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.load 1 0 8) (BinOp.apply .mul .W64 (E.load 1 0 8)
          (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) = _
      rw [five8, l10, hrdx, Env.base_eq rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      rfl
    · show BinOp.apply .add .W64 (E.load 0 88 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.load 0 216 8)
        (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 4)) = _
      rw [l88, l216, sub1 hi1, shl4, Env.base_eq rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      rfl
    · show BinOp.apply .add .W64 (E.load 0 88 8) (BinOp.apply .shl .W64 (E.load 0 216 8) (BitVec.ofNat 64 4)) = _
      rw [l88, l216, shl4, Env.base_eq rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      rfl
  have l10' : E.load 1 0 8 = BitVec.ofNat 64 (pcl m p j) := l10.trans (toN _)
  have hrsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (clN m) := hS.rsi.trans (toN _)
  have l224 : E.load 2 24 8 = BitVec.ofNat 64 (cS m (pcl m p j)) := by
    rw [load_eq (r := 2) rfl m2 (by decide), cl_w hpre hP hB hcl (by decide)]
    exact toN _
  have l232 : E.load 2 32 8 = BitVec.ofNat 64 (cE m (pcl m p j)) := by
    rw [load_eq (r := 2) rfl m2 (by decide), cl_w hpre hP hB hcl (by decide)]
    exact toN _
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (h - 1) := by
    have e : BitVec.ofNat 64 h = BitVec.ofNat 64 (h - 1) + 1 := by
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
        Nat.sub_add_cancel (by omega_only [hb] : 1 ≤ h)]
    rw [hS.r14, e, BitVec.add_sub_cancel]
  have hh57 := h57 hP hK.fb.hi
  have c64 : pcl m p j < 2 ^ 64 := (ew m (pcP m p) (8 * j)).isLt
  have n64 : clN m < 2 ^ 64 := (ew m (tmP m) 16).isLt
  have s64 : cS m (pcl m p j) < 2 ^ 64 := (ew m (cla m (pcl m p j)) 24).isLt
  have t64 : cE m (pcl m p j) < 2 ^ 64 := (ew m (cla m (pcl m p j)) 32).isLt
  have hq64 : nq m t < 2 ^ 64 := by
    have := hP.q16 t hB.lo hB.hi
    omega_only [this]
  have hsub := sub1 hi1
  ok_split w318_ok with adi asp akp avk aww bdi bsp bkp bvk bww cax csp ckp cvk c40 c48 cww crg
  walk_openWX hp w318 hwf (allWithin_box w318 w318_w (r := 4) (lo := 0) (hi := 16) rfl (by decide) (qCov hB.k0 hH hinq
      e4)) hpc hm [l10', hrsi, l216, l120, hsub] [hcl, c64, n64, hil, hinq, hq64, hi1] as st1 hm1 hc1 hpc1
  · -- The claim starts past `h - 1`: on to claim `j + 1`.
    have hgt : h - 1 < cS m (pcl m p j) := by leaf_only hc1 [l10', hrsi, l224, hr14] [hh57, s64, c64, n64]
    have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ kNoDi, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 akp hq
    have hK1 := pk_none hpre hK hf1 (hm1.kept hwf) hm1.df hsp1 ((kND hkr).2.2.2.2.2.2.2.2.2.2.2.1.trans hB.rbp)
      ((kND hkr).2.2.2.2.2.2.2.2.2.2.2.2.trans hB.r15)
    refine .done _ (.inl ⟨hpc1, sc2_next hS hK1 (fun r hr => hm1.vregs r (.reg r)
      (beq_iff_eq.mp (List.all_eq_true.mp avk r hr))) hkr ?_ (fwd_keep hpre hf1 (lo := 0) (hi := 5888) (by decide)
      (fun q ⟨p, hp, _⟩ => absurd hp List.not_mem_nil) (Nat.zero_le _) (by decide)) hj
      (fun hc => by omega_only [hc.1, hgt])⟩)
    rw [reg_of hm1 adi]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (E.regs .rdi) = _
    rw [show E.regs .rdi = _ from hrdi, rdi8]
  · -- The claim ends at or before `h - 1`: on to claim `j + 1`.
    have hge : cE m (pcl m p j) ≤ h - 1 := by leaf_only hc1 [l10', hrsi, l232, hr14] [hh57, t64, c64, n64]
    have hf1 := frR hm1 hwf bww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 bsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ kNoDi, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 bkp hq
    have hK1 := pk_none hpre hK hf1 (hm1.kept hwf) hm1.df hsp1 ((kND hkr).2.2.2.2.2.2.2.2.2.2.2.1.trans hB.rbp)
      ((kND hkr).2.2.2.2.2.2.2.2.2.2.2.2.trans hB.r15)
    refine .done _ (.inl ⟨hpc1, sc2_next hS hK1 (fun r hr => hm1.vregs r (.reg r)
      (beq_iff_eq.mp (List.all_eq_true.mp bvk r hr))) hkr ?_ (fwd_keep hpre hf1 (lo := 0) (hi := 5888) (by decide)
      (fun q ⟨p, hp, _⟩ => absurd hp List.not_mem_nil) (Nat.zero_le _) (by decide)) hj
      (fun hc => by omega_only [hc.2, hge])⟩)
    rw [reg_of hm1 bdi]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (E.regs .rdi) = _
    rw [show E.regs .rdi = _ from hrdi, rdi8]
  all_goals
    -- The claim holds `h - 1`: `q[i] = q[i - 1]`, the turn's end.
    have hc := hc1
    simp only [CondsOk, AllOf] at hc
    have hlt' : h - 1 < cE m (pcl m p j) := by
      have h3 : (E.regs .r14).toNat < (E.load 2 32 8).toNat := ultF hc.2.2.2.1
      rw [show E.regs .r14 = _ from hr14, l232, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt t64, Nat.mod_eq_of_lt (show h - 1 < 2 ^ 64 by omega_only [hh57])] at h3
      omega_only [h3]
    have hle' : cS m (pcl m p j) ≤ h - 1 := by
      have h3 : (E.load 2 24 8).toNat ≤ (E.regs .r14).toNat := claimF hc.2.2.2.2.1
      rw [show E.regs .r14 = _ from hr14, l224, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt s64, Nat.mod_eq_of_lt (show h - 1 < 2 ^ 64 by omega_only [hh57])] at h3
      omega_only [h3]
    have hact' : active m p (h - 1) = true := act_true hj ⟨hle', hlt'⟩
    have hf1 := frR hm1 hwf cww (r := 4) rfl (by decide)
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 csp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ [Reg64.rbx, .r10, .r11, .r12, .r13, .r14, .rbp, .r15],
        st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 ckp hq
    have hvk : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r := fun r hr =>
      hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp cvk r hr))
    have hw4 : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (A.qp + BitVec.ofNat 64 (16 * qi m t h p) + BitVec.ofNat 64 o) =
        (loadSym w318.S5.mem 4 o 8).eval E := fun o ho => hm1.word hwf (r := 4) (sz := 16) (by rw [crg]; rfl) rfl ho
    have hq3 : ∀ c < 2, E.load 3 (8 * c) 8 = (pq m t h p).q (2 * (qi m t h p - 1) + c) := fun c hc2 => by
      rw [load_eq (r := 3) rfl m3 (by omega_only [hc2]), add_off,
        ← hK.ps.q (2 * (qi m t h p - 1) + c) (by omega_only [hc2, hil]),
        show 16 * (qi m t h p - 1) + 8 * c = 8 * (2 * (qi m t h p - 1) + c) by omega]
    refine .done _ (.inr (finStore hpre hK (vk_keep hS.vk hvk (hkr .r11 (by simp)))
      ((hkr .r12 (by simp)).trans hS.r12) ((hkr .r14 (by simp)).trans hS.r14) ((hkr .r10 (by simp)).trans hS.r10)
      ((hkr .rbx (by simp)).trans hS.rbx) ?_ hf1 (fun q ⟨p, hp, a, b⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at a b
        rw [e4] at a b
        exact ⟨by omega_only [a], by omega_only [b]⟩) (hm1.kept hwf) hm1.df hsp1
      ((hkr .rbp (by simp)).trans hB.rbp) ((hkr .r15 (by simp)).trans hB.r15)
      (qs_copy hS.act hS.smt hact') ?_ ?_ ?_))
    · rw [reg_of hm1 cax]
      show E.load 0 440 8 = _
      exact (hwd0 408 (by decide)).trans hK.w408
    · have h0' := hw4 0 (by decide)
      rw [BitVec.add_zero, c40] at h0'
      rw [h0']
      exact hq3 0 (by decide)
    · rw [← add_off, hw4 8 (by decide), c48]
      exact hq3 1 (by decide)
    · first
      | (have hne : ¬(pat m (p + 1)).toNat = (pat m (paN m)).toNat := by
          have h3 : (E.regs .rbx).toNat ≠ (E.regs .r10).toNat := neT hc.1
          rwa [show E.regs .rbx = _ from hS.rbx, show E.regs .r10 = _ from hS.r10] at h3
         exact .inl ⟨hpc1, by
          have : p + 1 ≠ paN m := fun e => hne ((pat_eq hP hlt).mpr e)
          omega_only [this, hlt]⟩)
      | (have heq : (pat m (p + 1)).toNat = (pat m (paN m)).toNat := by
          have h3 : (E.regs .rbx).toNat = (E.regs .r10).toNat := neF hc.1
          rwa [show E.regs .rbx = _ from hS.rbx, show E.regs .r10 = _ from hS.r10] at h3
         exact .inr ⟨hpc1, (pat_eq hP hlt).mp heq⟩)

end

end X86.Pilot.NC35TurnPatT4

end
