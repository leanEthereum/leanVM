module

public import X86.Pilot.NC4BodyEval2
public import X86.Pilot.NC4BodySteps10

/-!
# `skip::sums`' fold body (`New_call_4`), stage 5: into the sums' loop

What the loop's points keep (`k8_keep`, `accT_keep`), and from the end of `block_sums` (367) to turn 0's head
(`s367`): `tasks.len`, the tables, `min(len, 24)` and `&tasks[j]` in registers.
-/

namespace X86.Pilot.NC4BodySteps12

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyModel5 X86.Pilot.NC4BodyStage2
open X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2 X86.Pilot.NC4BodyModel6 X86.Pilot.NC4BodyWalks5

@[expose] public section

/-- A write the loop's points survive: below the aligned area, off the constants, the frame words 40 to 80 and the
rows. -/
def W8 (m : MachineData) (p : BitVec 64) : Prop :=
  Lo m p ∧ Cs m p ∧ (p.toNat < (F m).toNat + 40 ∨ (F m).toNat + 80 ≤ p.toNat) ∧
    (p.toNat < (F m).toNat + 58592 ∨ (F m).toNat + 91872 ≤ p.toNat)

/-- **What the loop's points keep.** -/
theorem k8_keep {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {st st' : MachineState} (hK : K8 c m i j st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → W8 m p)
    (hsp : rspOf st'.data = F m + BitVec.ofNat 64 32) (h12 : st'.data.regs.get64 .r12 = 0)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : K8 c m i j st' := by
  have hI := hK.it
  have hw : ∀ o, (40 ≤ o ∧ o + 8 ≤ 80 ∨ 58592 ≤ o ∧ o + 8 ≤ 91872) →
      fw m st'.data.dmem o = fw m st.data.dmem o := fun o h0 => fw_keep hpre hf (by omega) fun p hp => by
    have := hX p hp
    unfold W8 at this
    omega
  exact ⟨⟨hI.ge, hI.lt, hsp, h12, fx_keep hpre hI.fx hf (fun p hp => ⟨(hX p hp).1, (hX p hp).2.1⟩) hrbp hdf hk,
    dn_keep hpre (Nat.le_of_lt hI.lt) hI.dn hf (fun p hp => (hX p hp).1)⟩, hK.ge, hK.lt,
    (hw 40 (by omega)).trans hK.w40, (hw 48 (by omega)).trans hK.w48, (hw 56 (by omega)).trans hK.w56,
    (hw 64 (by omega)).trans hK.w64, (hw 72 (by omega)).trans hK.w72,
    fun t ht x hx => (hw _ (by omega)).trans (hK.rows t ht x hx)⟩

/-- The accumulator kept through writes missing it. -/
theorem accT_keep {c : Cf} {m : MachineData} (hpre : Pre m) {i j t : Nat} {d d' : DataMem}
    (hA : AccT c m i j t d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → p.toNat < (F m).toNat + 1568 ∨ (F m).toNat + 6752 ≤ p.toNat) : AccT c m i j t d' :=
  fun w hw => (fw_keep hpre hf (by omega) fun p hp => by have := hX p hp; omega).trans (hA w hw)

/-- `min(len, 24)` as the binary computes it. -/
theorem min24 (x : BitVec 64) : (if x.toNat < 24 then x else 24#64) = BitVec.ofNat 64 (min x.toNat 24) := by
  apply BitVec.eq_of_toNat_eq
  split
  · rw [BitVec.toNat_ofNat, Nat.min_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.toNat_ofNat, Nat.min_eq_right (by omega)]
    rfl

theorem shl4 (j : Nat) : BitVec.ofNat 64 j <<< 4 = BitVec.ofNat 64 (16 * j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

section
variable [XHostV]

/-- **From the end of `block_sums`' loops to turn 0's head.** -/
theorem s367 {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb1 : BP1 m) (hb5 : BP5 m)
    {i j : Nat} (st : MachineState) (hH : H367 k c m i j (rowAcc m j 40) st) :
    Eventually (stepX) (H381 k c m i j 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hH.kz
  have hI := hK.bk.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmC : Mapped st.data.dmem (fcP m) 40 := hb1.fMap.of_kept hk
  have hmA : Mapped st.data.dmem (atP m) 48 := hb5.aMap.of_kept hk
  have hwA : word st.data.dmem (fcP m + BitVec.ofNat 64 16) = atP m :=
    rdW hpre hle hI.dn.frame hb1.fNw hb1.fK hb1.fO (by omega)
  have fN := hb1.fNw
  have aN := hb5.aNw
  have fK := hb1.fK
  have aK := hb5.aK
  have af := hb5.af
  rw [NoWrap] at hnF hnS fN aN
  unfold Apart at fK aK af
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56), (fcP m, 40), (atP m, 48)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E S367 st.data := by
    have h0 : Match E (fr [40, 48]) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
    exact (h0.withAlias (alias_ld (r0 := 0) (r := 2) rfl hmF (by decide) rfl hI.fx.c32)).withAlias
      (alias_ld (r0 := 2) (r := 3) rfl hmC (by decide) rfl hwA)
  ok_split w367_ok with f0 rax0 rcx0 rdx0 rsi0 rdi0 r80 r130 kp0 ww0 rg0
  unfold frOk at f0
  ok_split f0 with hsp hbp
  unfold kp at kp0
  have hlC : ∀ o, o + 8 ≤ 40 → E.load 2 o 8 = word m.dmem (fcP m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq rfl hmC ho).trans (rdW hpre hle hI.dn.frame hb1.fNw hb1.fK hb1.fO ho)
  have hlA : ∀ o, o + 8 ≤ 48 → E.load 3 o 8 = word m.dmem (atP m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq rfl hmA ho).trans (rdW hpre hle hI.dn.frame hb5.aNw hb5.aK hb5.aO ho)
  have hl72 : E.load 0 72 8 = BitVec.ofNat 64 j := (load_eq rfl hmF (by decide)).trans hK.w72
  walk_leaves hp w367 hwf hH.pc hm []
  have hf1 := frW hm' hwf ww0 rfl (by decide)
  have hX : ∀ p, ¬limF m [] p := fun p ⟨q, hq, _⟩ => absurd hq List.not_mem_nil
  have hK0 : K8 c m i j st := ⟨hI, hK.bk.ge, hK.bk.lt, hK.bk.w40, hK.bk.w48, hK.bk.w56, hK.w64, hK.w72, hK.rows⟩
  refine .done _ ⟨hpc', k8_keep hpre hK0 hf1 (fun p hp => absurd hp (hX p)) (by reg_auto [hI.rsp])
    (by reg_auto [hI.r12]) (by reg_auto [hI.fx.rbp]) hm'.df (hm'.kept hwf), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by decide,
    by rw [reg_of hm' r80]; rfl, fun w hw => ?_⟩
  · rw [reg_of hm' rax0]
    exact hlC 32 (by omega)
  · rw [reg_of hm' rcx0]
    exact hlA 32 (by omega)
  · rw [reg_of hm' rdx0]
    exact hlA 40 (by omega)
  · rw [reg_of hm' rsi0]
    show (if (SBool.cmp .ult .W64 (.load 3 40 8) (.lit 24)).eval E then E.load 3 40 8 else BitVec.ofNat 64 24) = _
    rw [hlA 40 (by omega)]
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    rw [hlA 40 (by omega)]
    exact min24 (tbL m)
  · rw [reg_of hm' rdi0]
    show BinOp.apply .add .W64 (E.load 2 24 8) (BinOp.apply .shl .W64 (E.load 0 72 8) (BitVec.ofNat 64 4)) = _
    rw [hlC 24 (by omega), hl72]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount Width.W64 4#64 = 4 from rfl, shl4]
    rfl
  · rw [reg_of hm' r130]
    exact hl72
  · rw [fw_keep hpre hf1 (by omega) fun p hp => absurd hp (hX p), hK.bk.acc w hw]
    exact BitVec.xor_zero.symm

end

end

end X86.Pilot.NC4BodySteps12
