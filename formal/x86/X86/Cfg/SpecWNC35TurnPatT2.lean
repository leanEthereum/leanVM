module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnPatT2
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
import all X86.Pilot.NC35TurnWalks
import all X86.Pilot.NC35TurnPatTW

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnPatT2`

`step300` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnPatT2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit
open X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnConst X86.Pilot.NC35TurnPatTM
open X86.Pilot.NC35TurnPatTC X86.Pilot.NC35TurnPatTW X86.Pilot.NC35TurnPatT0 X86.Pilot.NC35TurnPatT1
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The first scan's body** (300). -/
theorem step300W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {p j : Nat} (st : MachineState) (hpc : st.pc = Host.addrOf (k + 300))
    (hS : Sc m t h d0 A p j st) (hj : j < pcN m p) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => (st'.pc = Host.addrOf (k + 297) ∧ Sc m t h d0 A p (j + 1) st') ∨
      L349 k m t h d0 A p 0 st' ∨ (st'.pc = Host.addrOf (k + 315) ∧ Sc2 m t h d0 A p 0 st')) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hK := hS.pk
  have hB := hK.fb.bd
  have hk := hB.cf.kept
  have hlt := hK.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨⟨m1, n1⟩, ⟨m2, n2⟩, a01, a02, a12, e1, e2⟩ := scanRegions hpre hP hk hlt hj
  have hcl := hP.pcl p hlt j hj
  let E := Env.ofMachine st.data [(F m, 5920), (pcP m p + BitVec.ofNat 64 (8 * j), 8), (cla m (pcl m p j), 40)]
    (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨m1, n1⟩, ⟨m2, n2⟩, trivial⟩
    (.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact a01
      · exact a02) (.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact a12) (.cons (fun _ h => absurd h List.not_mem_nil) .nil)))
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have l10 : E.load 1 0 8 = ew m (pcP m p) (8 * j) := by
    rw [load_eq (r := 1) rfl m1 (by decide), BitVec.add_zero]
    exact pcl_w hpre hP hB hlt hj
  have hrax := hS.rax
  have hrdi := hS.rdi
  have hrdx := hS.rdx
  have hm : Match E S300 st.data := by
    match_with using [S300] [hrsp] [hal]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rdi) = _
      rw [hrax, hrdi, Env.base_eq rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      rfl
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdx)
        (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.load 1 0 8) (BinOp.apply .mul .W64 (E.load 1 0 8)
          (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) = _
      rw [five8, l10, hrdx, Env.base_eq rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      rfl
  have l10' : E.load 1 0 8 = BitVec.ofNat 64 (pcl m p j) := l10.trans (toN _)
  have hrsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (clN m) := hS.rsi.trans (toN _)
  have l224 : E.load 2 24 8 = BitVec.ofNat 64 (cS m (pcl m p j)) := by
    rw [load_eq (r := 2) rfl m2 (by decide), cl_w hpre hP hB hcl (by decide)]
    exact toN _
  have l232 : E.load 2 32 8 = BitVec.ofNat 64 (cE m (pcl m p j)) := by
    rw [load_eq (r := 2) rfl m2 (by decide), cl_w hpre hP hB hcl (by decide)]
    exact toN _
  have hr12 := hS.r12
  have hh57 := h57 hP hK.fb.hi
  have c64 : pcl m p j < 2 ^ 64 := (ew m (pcP m p) (8 * j)).isLt
  have n64 : clN m < 2 ^ 64 := (ew m (tmP m) 16).isLt
  have s64 : cS m (pcl m p j) < 2 ^ 64 := (ew m (cla m (pcl m p j)) 24).isLt
  have t64 : cE m (pcl m p j) < 2 ^ 64 := (ew m (cla m (pcl m p j)) 32).isLt
  have hfl : E.load 0 76 1 = if sm m t h then 1 else 0 := ld_flag (by
    rw [Env.base_eq rfl, show F m + BitVec.ofNat 64 76 = G m + BitVec.ofNat 64 44 from f_g m 44]
    exact hK.fb.b44)
  have hwd0 : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  ok_split w300_ok with adi asp akp avk aww bdi bsp bkp bvk bww cbx c12 c14 csp ckp cvz c432 c216 cww crg ddi dsp dkp
    dvk d216 dww drg
  walk_openWX hp w300 hwf (allWithin_box w300 w300_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hpc
      hm [l10', hrsi] [hcl, c64, n64] as st1 hm1 hc1 hpc1
  · -- The claim starts past `h`: on to claim `j + 1`.
    have hgt : h < cS m (pcl m p j) := by leaf_only hc1 [l10', hrsi, l224, hr12] [hh57, s64, c64, n64]
    have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ kNoDi, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 akp hq
    have hK1 := pk_none hpre hK hf1 (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp [kNoDi])).trans hB.rbp)
      ((hkr .r15 (by simp [kNoDi])).trans hB.r15)
    have hvk : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r := fun r hr =>
      hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp avk r hr))
    refine .done _ (.inl ⟨hpc1, ⟨hK1, vk_keep hS.vk hvk (hkr .r11 (by simp [kNoDi])),
      (hkr .r12 (by simp [kNoDi])).trans hr12, (hkr .r14 (by simp [kNoDi])).trans hS.r14,
      (hkr .r10 (by simp [kNoDi])).trans hS.r10, (hkr .rbx (by simp [kNoDi])).trans hS.rbx,
      (hkr .r13 (by simp [kNoDi])).trans hS.r13, (hkr .rax (by simp [kNoDi])).trans hrax,
      (hkr .rcx (by simp [kNoDi])).trans hS.rcx, (hkr .rdx (by simp [kNoDi])).trans hrdx,
      (hkr .rsi (by simp [kNoDi])).trans hS.rsi, ?_, (hkr .r9 (by simp [kNoDi])).trans hS.r9,
      by omega_only [hj], fun i hi => ?_⟩⟩)
    · rw [reg_of hm1 adi]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (E.regs .rdi) = _
      rw [show E.regs .rdi = _ from hrdi, rdi8]
    · rcases Nat.lt_or_ge i j with c | c
      · exact hS.miss i c
      · obtain rfl : i = j := by omega_only [hi, c]
        exact fun hc => by omega_only [hc.1, hgt]
  · -- The claim ends at or before `h`: on to claim `j + 1`.
    have hge : cE m (pcl m p j) ≤ h := by leaf_only hc1 [l10', hrsi, l232, hr12] [hh57, t64, c64, n64]
    have hf1 := frR hm1 hwf bww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 bsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ kNoDi, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 bkp hq
    have hK1 := pk_none hpre hK hf1 (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp [kNoDi])).trans hB.rbp)
      ((hkr .r15 (by simp [kNoDi])).trans hB.r15)
    have hvk : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r := fun r hr =>
      hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp bvk r hr))
    refine .done _ (.inl ⟨hpc1, ⟨hK1, vk_keep hS.vk hvk (hkr .r11 (by simp [kNoDi])),
      (hkr .r12 (by simp [kNoDi])).trans hr12, (hkr .r14 (by simp [kNoDi])).trans hS.r14,
      (hkr .r10 (by simp [kNoDi])).trans hS.r10, (hkr .rbx (by simp [kNoDi])).trans hS.rbx,
      (hkr .r13 (by simp [kNoDi])).trans hS.r13, (hkr .rax (by simp [kNoDi])).trans hrax,
      (hkr .rcx (by simp [kNoDi])).trans hS.rcx, (hkr .rdx (by simp [kNoDi])).trans hrdx,
      (hkr .rsi (by simp [kNoDi])).trans hS.rsi, ?_, (hkr .r9 (by simp [kNoDi])).trans hS.r9,
      by omega_only [hj], fun i hi => ?_⟩⟩)
    · rw [reg_of hm1 bdi]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (E.regs .rdi) = _
      rw [show E.regs .rdi = _ from hrdi, rdi8]
    · rcases Nat.lt_or_ge i j with c | c
      · exact hS.miss i c
      · obtain rfl : i = j := by omega_only [hi, c]
        exact fun hc => by omega_only [hc.2, hge]
  · -- The claim holds `h`, the block differs from `last`: `dot_block`.
    have hlt' : h < cE m (pcl m p j) := by leaf_only hc1 [l10', hrsi, l232, hr12] [hh57, t64, c64, n64]
    have hc := hc1
    simp only [CondsOk, AllOf] at hc
    have hle' : cS m (pcl m p j) ≤ h := by
      have h3 : (E.load 2 24 8).toNat ≤ (E.regs .r12).toNat := claimF hc.2.2.1
      rw [show E.regs .r12 = _ from hr12, l224, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt s64, Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega_only [hh57])] at h3
      omega_only [h3]
    have hsm : sm m t h = false := flagT hfl hc.1
    have hact : active m p h = true := act_true hj ⟨hle', hlt'⟩
    have hf1 := frR hm1 hwf cww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 csp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ [Reg64.r13, .rbp, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      reg_all hm1 ckp hq
    have hK1 := pk_fr hpre hK hf1 [(184, 192), (400, 408)] (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp)).trans hB.rbp) ((hkr .r15 (by simp)).trans hB.r15)
    have hwd : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = (loadSym w300.S3.mem 0 (o + 32) 8).eval E := fun o ho => by
      unfold fwd
      rw [← f_g]
      exact hm1.word hwf (r := 0) (sz := 5920) (by rw [crg]; rfl) rfl (by omega_only [ho])
    refine .done _ (.inr (.inl ⟨hpc1, hK1, ?_, ?_, hact, by rw [hsm]; rfl, (hkr .r13 (by simp)).trans hS.r13,
      (reg_of hm1 c12).trans ((eval_ptr rfl 1728).trans (f_g m 1696)),
      (reg_of hm1 c14).trans ((eval_ptr rfl 3776).trans (f_g m 3744)), (reg_of hm1 cbx).trans rfl, by decide,
      fun u hu => (hm1.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp cvz u (List.mem_range.mpr hu)))).trans rfl⟩))
    · rw [hwd 184 (by decide), show 184 + 32 = 216 from rfl, c216]
      show BinOp.apply .add .W64 (E.load 0 424 8) (BinOp.apply .mul .W64 (E.regs .r9) (E.load 0 112 8)) = _
      rw [show E.load 0 424 8 = _ from (hwd0 392 (by decide)).trans hK.w392, show E.regs .r9 = _ from hS.r9,
        show E.load 0 112 8 = _ from (hwd0 80 (by decide)).trans (hB.ws _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.head _))))))), qi_eval]
    · rw [hwd 400 (by decide), show 400 + 32 = 432 from rfl, c432]
      exact hS.rbx
  · -- The claim holds `h`, the block equals `last`: the second scan.
    have hlt' : h < cE m (pcl m p j) := by leaf_only hc1 [l10', hrsi, l232, hr12] [hh57, t64, c64, n64]
    have hc := hc1
    simp only [CondsOk, AllOf] at hc
    have hle' : cS m (pcl m p j) ≤ h := by
      have h3 : (E.load 2 24 8).toNat ≤ (E.regs .r12).toNat := claimF hc.2.2.1
      rw [show E.regs .r12 = _ from hr12, l224, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt s64, Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega_only [hh57])] at h3
      omega_only [h3]
    have hsm : sm m t h = true := flagT hfl hc.1
    have hact : active m p h = true := act_true hj ⟨hle', hlt'⟩
    have hf1 := frR hm1 hwf dww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 dsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .r10, .r11, .r12, .r13, .r14, .rbp, .r15],
        st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 dkp hq
    have hK1 := pk_fr hpre hK hf1 [(184, 192)] (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp)).trans hB.rbp) ((hkr .r15 (by simp)).trans hB.r15)
    have hwd : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = (loadSym w300.S4.mem 0 (o + 32) 8).eval E := fun o ho => by
      unfold fwd
      rw [← f_g]
      exact hm1.word hwf (r := 0) (sz := 5920) (by rw [drg]; rfl) rfl (by omega_only [ho])
    have hvk : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r := fun r hr =>
      hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp dvk r hr))
    refine .done _ (.inr (.inr ⟨hpc1, ⟨hK1, vk_keep hS.vk hvk (hkr .r11 (by simp)), (hkr .r12 (by simp)).trans hr12,
      (hkr .r14 (by simp)).trans hS.r14, (hkr .r10 (by simp)).trans hS.r10, (hkr .rbx (by simp)).trans hS.rbx,
      (hkr .r13 (by simp)).trans hS.r13, (hkr .rax (by simp)).trans hrax, (hkr .rcx (by simp)).trans hS.rcx,
      (hkr .rdx (by simp)).trans hrdx, (hkr .rsi (by simp)).trans hS.rsi, (reg_of hm1 ddi).trans rfl, ?_, hact, hsm,
      Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩))
    rw [hwd 184 (by decide), show 184 + 32 = 216 from rfl, d216]
    show BinOp.apply .add .W64 (E.load 0 424 8) (BinOp.apply .mul .W64 (E.regs .r9) (E.load 0 112 8)) = _
    rw [show E.load 0 424 8 = _ from (hwd0 392 (by decide)).trans hK.w392, show E.regs .r9 = _ from hS.r9,
      show E.load 0 112 8 = _ from (hwd0 80 (by decide)).trans (hB.ws _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.head _))))))), qi_eval]

end

end X86.Pilot.NC35TurnPatT2

end
