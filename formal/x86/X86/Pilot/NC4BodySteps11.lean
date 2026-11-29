module

public import X86.Pilot.NC4BodySteps10
public import X86.Pilot.NC4BodyTurnsF

/-!
# `skip::sums`' fold body (`New_call_4`), stage 4: a turn of the mixed points' loop

The turn's environment and starting `Match` (`m_match`: the frame, the pushes, the two tables at their labels, known);
a turn before the last to the next turn's head (`mstepA`); the last to the next step's head, the next row's or the
end of `block_sums`' loops, by the branch conditions on RBX and the row count (`mstepB`).
-/

namespace X86.Pilot.NC4BodySteps11

open X86.Sym X86.Cfg X86.Code.F.New_call_4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyModel3 X86.Pilot.NC4BodyModel4
open X86.Pilot.NC4BodyModel5 X86.Pilot.NC4BodyWalks4 X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2
open X86.Pilot.NC4BodySteps6 X86.Pilot.EmbedRunModel X86.Pilot.NC4BodyEval X86.Pilot.NC4BodySteps10

@[expose] public section

theorem mixB_len : mixB.length = 2080 := by decide +kernel
theorem chiB_len : chiB.length = 80 := by decide +kernel
theorem mixB_known : knownOk 2 mixB (knownOf 2 mixB) = true := by decide +kernel
theorem chiB_known : knownOk 3 chiB (knownOf 3 chiB) = true := by decide +kernel

section
variable [Host]

/-- **A turn's environment and starting `Match`.** -/
theorem m_match {c : Cf} {m : MachineData} (hpre : Pre m) (hb : BP4 m) {k i j r z t : Nat}
    {ra : Nat → Nat → BitVec 64} {st : MachineState} (hH : H254 k c m i j r z ra t st) :
    (Env.ofMachine st.data (R4 m) (fun _ => 0) 0).WF ∧
      Match (Env.ofMachine st.data (R4 m) (fun _ => 0) 0) (SM t) st.data := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hH.rz.kz.bk.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmB : BytesAt st.data.dmem tab2 mixB := fun o ho =>
    (rdB hpre hle hI.dn.frame hb.mNw hb.mK hb.mO (o := o) (by rw [mixB_len] at ho; exact ho)).trans (hb.mAt o ho)
  have hcB : BytesAt st.data.dmem tab5 chiB := fun o ho =>
    (rdB hpre hle hI.dn.frame hb.cNw hb.cK hb.cO (o := o) (by rw [chiB_len] at ho; exact ho)).trans (hb.cAt o ho)
  have hmM : Mapped st.data.dmem tab2 2080 := by have := Mapped.of_bytesAt hmB; rwa [mixB_len] at this
  have hcM : Mapped st.data.dmem tab5 80 := by have := Mapped.of_bytesAt hcB; rwa [chiB_len] at this
  have mN := hb.mNw
  have cN := hb.cNw
  have mK := hb.mK
  have cK := hb.cK
  have mc := hb.mc
  rw [NoWrap] at hnF hnS mN cN
  unfold Apart at mK cK mc
  pre_facts hpre
  have hwf : (Env.ofMachine st.data (R4 m) (fun _ => 0) 0).WF := by env_auto
  refine ⟨hwf, ?_⟩
  have h0 : Match (Env.ofMachine st.data (R4 m) (fun _ => 0) 0) (init [92032, 56, 2080, 80] [(.rsp, .ptr 0 32),
      (.rbp, .ptr 1 40), (.rcx, .lit t), (.r10, .ptr 0 6784)] [(lab2, 2), (lab5, 3)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 32).symm,
      hI.fx.rbp.trans (eval_ptr rfl 40).symm, hH.rcx, hH.r10.trans (eval_ptr rfl 6784).symm, trivial⟩
      ⟨rfl, rfl, trivial⟩ trivial trivial
  have h1 := ((h0.withAlign (r := 0) (k := 5) (by apply align_nat rfl; omega)).withKnownTable (r := 3) (bs := chiB)
    hcB chiB_known).withKnownTable (r := 2) (bs := mixB) hmB mixB_known
  have heq : NC4BodyWalks4.SM t = (((init [92032, 56, 2080, 80] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.rcx, .lit t),
      (.r10, .ptr 0 6784)] [(lab2, 2), (lab5, 3)]).withAlign 0 5).withKnownList (knownOf 3 chiB)).withKnownList
      (knownOf 2 mixB) := by
    unfold NC4BodyWalks4.SM SState.withKnownList
    rw [List.append_assoc]
  rw [heq]
  exact h1

omit [Host] in
/-- RBX kept by a turn. -/
theorem m_rbx {t : Nat} {S : SState} (h : memOk t S = true) : S.reg .rbx = some (.reg .rbx) := by
  unfold memOk at h
  ok_split h with h1 h2 hkp h4 h5 h6
  unfold kp at hkp
  exact beq_iff_eq.mp (List.all_eq_true.mp hkp .rbx (by simp))

/-- **A turn before the last.** -/
theorem mstepA {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb : BP4 m)
    {i j r z t : Nat} {ra : Nat → Nat → BitVec 64} (st : MachineState) (hH : H254 k c m i j r z ra t st)
    (ht : t < 129) : Eventually (step1 Host.exe) (H254 k c m i j r z ra (t + 1)) st := by
  obtain ⟨hwf, hm⟩ := m_match hpre hb hH
  obtain ⟨lv, hlv, hall⟩ := wM_some hH.lt
  refine walk_cases hp hlv hwf (fun lf hlf => mLeaf_ret (hall lf hlf) _ k) hH.pc hm
    fun lf hlf st' ⟨hm', _, hpc'⟩ => ?_
  have hL := hall lf hlf
  unfold mLeaf at hL
  obtain ⟨hmem, hif⟩ := Bool.and_eq_true_iff.mp hL
  rw [ite_eq_left_of_eq_true _ _ (eq_true ht)] at hif
  ok_split hif with hstop hrcx hr10
  obtain ⟨h1, h2, h3⟩ := mpost rowEval hpre hH rfl hwf hm' hmem
  rw [hstop] at hpc'
  exact .done _ ⟨hpc', h1, by omega, by rw [reg_of hm' hrcx]; rfl,
    by rw [reg_of hm' hr10]; exact eval_ptr rfl 6784, by rw [reg_of hm' (m_rbx hmem)]; exact hH.rbx, h2, h3⟩

/-- **The last turn**: the next step, the next row, or the end. -/
theorem mstepB {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb : BP4 m)
    {i j r z : Nat} {ra : Nat → Nat → BitVec 64} (st : MachineState) (hH : H254 k c m i j r z ra 129 st) :
    Eventually (step1 Host.exe) (fun st' => (z < 7 ∧ H126 k c m i j r (z + 1) (rowMix m j r z ra 130) st') ∨
      (z = 7 ∧ r < 4 ∧ H120 k c m i j (r + 1) (rowMix m j r z ra 130) st') ∨
      (z = 7 ∧ r = 4 ∧ H367 k c m i j (rowMix m j r z ra 130) st')) st := by
  have hR := hH.rz
  have hI := hR.kz.bk.it
  have hr := hR.lr
  have hz := hR.lz
  obtain ⟨hmF, -⟩ := mapF hpre hI.fx.cf.kept
  obtain ⟨hwf, hm⟩ := m_match hpre hb hH
  obtain ⟨lv, hlv, hall⟩ := wMF_some
  refine walk_cases hp hlv hwf (fun lf hlf => mLeaf_ret (hall lf hlf).1 _ k) hH.pc hm
    fun lf hlf st' ⟨hm', hc, hpc'⟩ => ?_
  obtain ⟨hL, hF⟩ := hall lf hlf
  unfold mLeaf at hL
  obtain ⟨hmem, hif⟩ := Bool.and_eq_true_iff.mp hL
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))] at hif
  obtain ⟨h1, -, -⟩ := mpost rowEval hpre hH rfl hwf hm' hmem
  have hbx := m_rbx hmem
  have hl104 : (Env.ofMachine st.data (R4 m) (fun _ => 0) 0).load 0 104 8 = BitVec.ofNat 64 (r + 1) :=
    (load_eq rfl hmF (by decide)).trans hR.w104
  have hl112 : (Env.ofMachine st.data (R4 m) (fun _ => 0) 0).load 0 112 8 = BitVec.ofNat 64 (320 * r) :=
    (load_eq rfl hmF (by decide)).trans hR.w112
  have hl120 : (Env.ofMachine st.data (R4 m) (fun _ => 0) 0).load 0 120 8 = BitVec.ofNat 64 (jsN r z 0) :=
    (load_eq rfl hmF (by decide)).trans hR.w120
  have hrb : (Env.ofMachine st.data (R4 m) (fun _ => 0) 0).regs .rbx = BitVec.ofNat 64 (7 - z) := hH.rbx
  have hrbx : st'.data.regs.get64 .rbx = BitVec.ofNat 64 (7 - z) := by rw [reg_of hm' hbx]; exact hH.rbx
  unfold condsF at hF
  rcases Bool.or_eq_true_iff.mp hF with hF | hF
  · rcases Bool.or_eq_true_iff.mp hF with hF | hF
    · ok_split hF with hstop hcs
      rw [hcs] at hc
      simp only [NC4BodyWalks4.cB] at hc
      rw [hstop] at hpc'
      have hz7 : z < 7 := by leaf_nat hc [hrb]
      have hrax : lf.S.reg .rax = some (.bin .add .W64 (.lit 8) (.load 0 120 8)) := by
        rcases Bool.or_eq_true_iff.mp hif with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
          · have h' := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
            rw [hstop] at h'
            exact absurd (beq_iff_eq.mp h') (by simp)
        · rw [hstop] at h
          exact absurd (beq_iff_eq.mp h) (by simp)
      refine .done _ (.inl ⟨hz7, hpc', h1.kz, hr, by omega, ?_, ?_, h1.w104, h1.w112⟩)
      · rw [hrbx, show 7 - z = 8 - (z + 1) by omega]
      · rw [reg_of hm' hrax]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (Env.load _ 0 120 8) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [hl120, ← BitVec.ofNat_add, show 8 + jsN r z 0 = jsN r (z + 1) 0 by unfold jsN; omega]
    · ok_split hF with hstop hcs
      rw [hcs] at hc
      simp only [NC4BodyWalks4.cB, NC4BodyWalks4.c104] at hc
      rw [hstop] at hpc'
      have hz7 : z = 7 := by leaf_nat hc [hrb, hl104]
      have hr4 : r < 4 := by leaf_nat hc [hrb, hl104]
      have hreg : lf.S.reg .rax = some (.bin .add .W64 (.lit 320) (.load 0 112 8)) ∧
          lf.S.reg .rcx = some (.load 0 104 8) := by
        rcases Bool.or_eq_true_iff.mp hif with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · have h' := (Bool.and_eq_true_iff.mp h).1
            rw [hstop] at h'
            exact absurd (beq_iff_eq.mp h') (by simp)
          · obtain ⟨⟨-, ha⟩, hc'⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
            exact ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hc'⟩
        · rw [hstop] at h
          exact absurd (beq_iff_eq.mp h) (by simp)
      refine .done _ (.inr (.inl ⟨hz7, hr4, hpc', h1.kz, by omega, ?_, ?_⟩))
      · rw [reg_of hm' hreg.2]
        exact hl104
      · rw [reg_of hm' hreg.1]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 320) (Env.load _ 0 112 8) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [hl112, ← BitVec.ofNat_add, show 320 + 320 * r = 320 * (r + 1) by omega]
  · ok_split hF with hstop hcs
    rw [hcs] at hc
    simp only [NC4BodyWalks4.cB, NC4BodyWalks4.c104] at hc
    rw [hstop] at hpc'
    have hz7 : z = 7 := by leaf_nat hc [hrb, hl104]
    have hr4 : r = 4 := by leaf_nat hc [hrb, hl104]
    exact .done _ (.inr (.inr ⟨hz7, hr4, hpc', h1.kz⟩))

end

end

end X86.Pilot.NC4BodySteps11
