module

public import X86.Pilot.NC35TurnPatT0
public import X86.Pilot.NC35TurnPat0
import all X86.Pilot.NC35TurnWalks
import all X86.Pilot.NC35TurnPatTW

/-!
# `Terms::project`'s pool task (`New_call_35`): a pattern's turn, the first scan's end test

`pk_none`: `PK` through a walk that writes nothing. From the first scan's head at claim `j` (297, `step297`): past the
pattern's claims, `h` is not active, `q` is kept and the turn ends (284 or 457); else to the scan's body (300).
-/

namespace X86.Pilot.NC35TurnPatT1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit
open X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnConst X86.Pilot.NC35TurnPatTM
open X86.Pilot.NC35TurnPatTC X86.Pilot.NC35TurnPatTW X86.Pilot.NC35TurnPatT0 X86.Pilot.NC35TurnPat0

@[expose] public section

variable [AllocModel] [XHost]

/-- **`PK` through a walk that writes nothing.** -/
theorem pk_none {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {p : Nat}
    {st st' : MachineState} (hK : PK m t h d0 A p st)
    (hf : SameOutside st.data.dmem st'.data.dmem fun q => ∃ p ∈ ([] : List (Nat × Nat × Nat)),
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : PK m t h d0 A p st' :=
  pk_stk hpre hK hf (fun q ⟨p, hp, _⟩ => absurd hp List.not_mem_nil) []
    (fun q ⟨p, hp, _⟩ => absurd hp List.not_mem_nil) (by decide +kernel) (by decide +kernel) (by decide) hk hdf hsp
    hbp h15

/-- `8` times the pattern's claims count does not wrap. -/
theorem pc8 {m : MachineData} (hpre : Pre m) (hP : BP m) {p : Nat} (hp : p < paN m) : 8 * pcN m p < 2 ^ 64 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  rcases Nat.eq_zero_or_pos (pcN m p) with h0 | h0
  · rw [h0]; decide
  have hn := (hP.ro (.pcl p) hp (by simp only [oAt]; omega_only [h0])).2.1
  have hz := (hP.ro (.pcl p) hp (by simp only [oAt]; omega_only [h0])).2.2.1
  dsimp only [oAt] at hn hz
  unfold NoWrap at hn
  unfold Apart at hz
  omega_only [hn, hz, g1, g5]

/-- **The first scan's end test** (297). -/
theorem step297 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {p j : Nat} (st : MachineState) (hpc : st.pc = Host.addrOf (k + 297))
    (hS : Sc m t h d0 A p j st) :
    Eventually (stepX) (fun st' => (st'.pc = Host.addrOf (k + 300) ∧ Sc m t h d0 A p j st' ∧ j < pcN m p) ∨
      Gl k m t h d0 A p st') st := by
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
  have hrbx := hS.rbx
  have hr10 := hS.r10
  ok_split w297_ok with arax arsp akp avk aww arg bsp bkp bvk bww
  walk_open hp w297 hwf hpc hm [] [] as st1 hm1 hc1 hpc1
  · -- Past the claims, more patterns.
    have hj : j = pcN m p := by leaf_only hc1 [hrcx, hrdi] [h8, hle]
    have hne : ¬(pat m (p + 1)).toNat = (pat m (paN m)).toNat := by leaf_only hc1 [hrbx, hr10] []
    have hp1 : p + 1 < paN m := by
      have : p + 1 ≠ paN m := fun e => hne ((pat_eq hP hlt).mpr e)
      omega_only [this, hlt]
    have hact : active m p h = false := act_false fun i hi => hS.miss i (by omega_only [hi, hj])
    have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 arsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ kAll.drop 1, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 akp hq
    have hK1 := pk_none hpre hK hf1 (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp [kAll])).trans hB.rbp)
      ((hkr .r15 (by simp [kAll])).trans hB.r15)
    have hvk : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r := fun r hr =>
      hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp avk r hr))
    refine .done _ (.inr (.inl ⟨hpc1, hK1.fb.fd ((hkr .r12 (by simp [kAll])).trans hS.r12),
      vk_keep hS.vk hvk (hkr .r11 (by simp [kAll])), hp1, ?_, (hkr .rbx (by simp [kAll])).trans hrbx,
      (hkr .r10 (by simp [kAll])).trans hr10, (hkr .r14 (by simp [kAll])).trans hS.r14, hK1.w384, hK1.w392,
      hK1.w376, hK1.w176, ?_⟩))
    · rw [reg_of hm1 arax]
      show E.load 0 440 8 = _
      rw [load_eq (r := 0) rfl hmF (by decide), show F m + BitVec.ofNat 64 440 = G m + BitVec.ofNat 64 408 from
        f_g m 408]
      exact hS.pk.w408
    · rw [pq_succ, qs_inact hact]
      exact hK1.ps
  · -- Past the claims, the last pattern.
    have hj : j = pcN m p := by leaf_only hc1 [hrcx, hrdi] [h8, hle]
    have heq : (pat m (p + 1)).toNat = (pat m (paN m)).toNat := by leaf_only hc1 [hrbx, hr10] []
    have hp1 : p + 1 = paN m := (pat_eq hP hlt).mp heq
    have hact : active m p h = false := act_false fun i hi => hS.miss i (by omega_only [hi, hj])
    have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 arsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ kAll.drop 1, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 akp hq
    have hK1 := pk_none hpre hK hf1 (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp [kAll])).trans hB.rbp)
      ((hkr .r15 (by simp [kAll])).trans hB.r15)
    have hvk : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r := fun r hr =>
      hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp avk r hr))
    refine .done _ (.inr (.inr ⟨hpc1, hK1.fb.fd ((hkr .r12 (by simp [kAll])).trans hS.r12),
      vk_keep hS.vk hvk (hkr .r11 (by simp [kAll])), hK1.w176, ?_⟩))
    rw [pr_zero, ← hp1, pq_succ, qs_inact hact]
    exact hK1.ps
  · -- Claims left: to the body.
    have hj : j ≠ pcN m p := by leaf_only hc1 [hrcx, hrdi] [h8, hle]
    have hf1 := frR hm1 hwf bww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 bsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ kAll, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm1 bkp hq
    have hK1 := pk_none hpre hK hf1 (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp [kAll])).trans hB.rbp)
      ((hkr .r15 (by simp [kAll])).trans hB.r15)
    have hvk : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r := fun r hr =>
      hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp bvk r hr))
    refine .done _ (.inl ⟨hpc1, ⟨hK1, vk_keep hS.vk hvk (hkr .r11 (by simp [kAll])),
      (hkr .r12 (by simp [kAll])).trans hS.r12, (hkr .r14 (by simp [kAll])).trans hS.r14,
      (hkr .r10 (by simp [kAll])).trans hr10, (hkr .rbx (by simp [kAll])).trans hrbx,
      (hkr .r13 (by simp [kAll])).trans hS.r13, (hkr .rax (by simp [kAll])).trans hS.rax,
      (hkr .rcx (by simp [kAll])).trans hrcx, (hkr .rdx (by simp [kAll])).trans hS.rdx,
      (hkr .rsi (by simp [kAll])).trans hS.rsi,
      (hkr .rdi (by simp [kAll])).trans hrdi, (hkr .r9 (by simp [kAll])).trans hS.r9, hle, hS.miss⟩,
      by omega_only [hj, hle]⟩)

end

end X86.Pilot.NC35TurnPatT1
