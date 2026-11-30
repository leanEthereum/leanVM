module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnPatT3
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
import all X86.Pilot.NC35TurnWalks
import all X86.Pilot.NC35TurnPatTW

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnPatT3`

`step315` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnPatT3

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit
open X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnConst X86.Pilot.NC35TurnPatTM
open X86.Pilot.NC35TurnPatTC X86.Pilot.NC35TurnPatTW X86.Pilot.NC35TurnPatT0 X86.Pilot.NC35TurnPatT1
open X86.Pilot.NC35TurnPatT2 X86.Pilot.NC35BodyPre6
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The second scan's end test** (315). -/
theorem step315W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {p j : Nat} (st : MachineState) (hpc : st.pc = Host.addrOf (k + 315))
    (hS : Sc2 m t h d0 A p j st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => (st'.pc = Host.addrOf (k + 318) ∧ Sc2 m t h d0 A p j st'
        ∧ j < pcN m p) ∨
      L349 k m t h d0 A p 0 st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hK := hS.pk
  have hB := hK.fb.bd
  have hk := hB.cf.kept
  have hlt := hK.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have h8 := pc8 hpre hP hlt
  have hle := hS.le
  have hrcx := hS.rcx
  have hrdi := hS.rdi
  ok_split w315_ok with abx a12 a14 asp akp avz a432 aww arg bsp bkp bvk bww
  walk_openWX hp w315 hwf (allWithin_box w315 w315_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hpc
      hm [] [] as st1 hm1 hc1 hpc1
  · -- Past the claims: `h - 1` not active, `dot_block`.
    have hj : j = pcN m p := by leaf_only hc1 [hrcx, hrdi] [h8, hle]
    have hact' : active m p (h - 1) = false := act_false fun i hi => hS.miss i (by omega_only [hi, hj])
    have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ [Reg64.r13, .rbp, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      reg_all hm1 akp hq
    have hK1 := pk_fr hpre hK hf1 [(400, 408)] (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp)).trans hB.rbp) ((hkr .r15 (by simp)).trans hB.r15)
    have hwd : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = (loadSym w315.S0.mem 0 (o + 32) 8).eval E := fun o ho => by
      unfold fwd
      rw [← f_g]
      exact hm1.word hwf (r := 0) (sz := 5920) (by rw [arg]; rfl) rfl (by omega_only [ho])
    refine .done _ (.inr ⟨hpc1, hK1, ?_, ?_, hS.act, by rw [hact', Bool.and_false], (hkr .r13 (by simp)).trans hS.r13,
      (reg_of hm1 a12).trans ((eval_ptr rfl 1728).trans (f_g m 1696)),
      (reg_of hm1 a14).trans ((eval_ptr rfl 3776).trans (f_g m 3744)), (reg_of hm1 abx).trans rfl, by decide,
      fun u hu => (hm1.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp avz u (List.mem_range.mpr hu)))).trans rfl⟩)
    · rw [hwd 184 (by decide), show 184 + 32 = 216 from rfl]
      have : loadSym w315.S0.mem 0 216 8 = .load 0 216 8 := by decide +kernel
      rw [this]
      show E.load 0 216 8 = _
      rw [load_eq (r := 0) rfl hmF (by decide), show F m + BitVec.ofNat 64 216 = G m + BitVec.ofNat 64 184 from
        f_g m 184]
      exact hS.w184
    · rw [hwd 400 (by decide), show 400 + 32 = 432 from rfl, a432]
      exact hS.rbx
  · -- Claims left: to the body.
    have hj : j ≠ pcN m p := by leaf_only hc1 [hrcx, hrdi] [h8, hle]
    have hf1 := frR hm1 hwf bww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 bsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ kAll, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 bkp hq
    have hK1 := pk_none hpre hK hf1 (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp [kAll])).trans hB.rbp)
      ((hkr .r15 (by simp [kAll])).trans hB.r15)
    have hvk : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r := fun r hr =>
      hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp bvk r hr))
    have kw : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho =>
      fwd_keep hpre hf1 (lo := 0) (hi := 5888) (by decide) (fun q ⟨p, hp, _⟩ => absurd hp List.not_mem_nil)
        (Nat.zero_le _) ho
    refine .done _ (.inl ⟨hpc1, ⟨hK1, vk_keep hS.vk hvk (hkr .r11 (by simp [kAll])),
      (hkr .r12 (by simp [kAll])).trans hS.r12, (hkr .r14 (by simp [kAll])).trans hS.r14,
      (hkr .r10 (by simp [kAll])).trans hS.r10, (hkr .rbx (by simp [kAll])).trans hS.rbx,
      (hkr .r13 (by simp [kAll])).trans hS.r13, (hkr .rax (by simp [kAll])).trans hS.rax,
      (hkr .rcx (by simp [kAll])).trans hrcx, (hkr .rdx (by simp [kAll])).trans hS.rdx,
      (hkr .rsi (by simp [kAll])).trans hS.rsi, (hkr .rdi (by simp [kAll])).trans hrdi,
      (kw 184 (by decide)).trans hS.w184, hS.act, hS.smt, hle, hS.miss⟩, by omega_only [hj, hle]⟩)

end

end X86.Pilot.NC35TurnPatT3

end
