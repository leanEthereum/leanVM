module

public import X86.Pilot.NewCall0XKit
import all X86.Pilot.NewCall0W4
import all X86.Pilot.NewCall0W5
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's register-only steps

`s1522`: to the chain values' loop (R14 the layer's values, R15 zero). `s1184`: the error's store.
-/

namespace X86.Pilot.NewCall0XSteps1

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0W4 X86.Pilot.NewCall0W5

@[expose] public section

theorem add256 (T : BitVec 64) (a : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 256) (T + BitVec.ofNat 64 a) = T + BitVec.ofNat 64 (a + 256) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem chP_zero (d : DataMem) (T : BitVec 64) (l : Nat) (hs : List ADCallees.Strm) : chP d T l hs 0 = hs := by
  simp only [chP, List.range_zero, List.foldl_nil]

variable [AllocModel]

/-- The frame's environment: region 0 the frame. -/
theorem env0 {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) :
    (Env.ofMachine d [(R m, 3392)] (fun _ => 0) ret).WF := by
  obtain ⟨hmR, hnR⟩ := mapR hpre hk
  exact Env.wf_of ⟨⟨hmR, hnR⟩, trivial⟩ (List.pairwise_singleton _ _)

variable [XHost]

/-- **To the chain values' loop** (1522 to 1524). -/
theorem s1522 {k : Nat} (hp : Placed code k) : S1522 k := by
  intro m hpre _ i d0 l st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.xh.xb.cf.kept 0
  have hm : Match E S1522 st.data := by
    have h0 : Match E (init [3392] [(.r15, .ptr 0 592), (.rbx, .ptr 0 192), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r15.trans (sp_r m 576)).trans (eval_ptr rfl 592).symm,
        (hX.rbx.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm, hX.xh.xb.rsp.trans (eval_ptr rfl 16).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1522_ok with kp bx sp r14 r15 mem rg
  walk_open hp w1522 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  refine .done _ ⟨hpc1, ⟨xb_dmem hX.xh.xb he hm1.df hsp, by rw [he, chP_zero]; exact hX.xh.h⟩,
    by rw [he]; exact hX.xl,
    by decide, ?_, reg_of hm1 r15, (reg_of hm1 bx).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm),
    (reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12, (reg_all hm1 kp (q := .r13) (by simp)).trans hX.r13,
    (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp⟩
  rw [reg_of hm1 r14]
  show BinOp.apply .add .W64 (BitVec.ofNat 64 256) (st.data.regs.get64 .r14) = _
  rw [hX.r14, sibA, add256, cvA]

/-- **The error's store** (1184 to 1628). -/
theorem s1184 {k : Nat} (hp : Placed code k) : S1184 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.xb.cf.kept 0
  have hm : Match E S1184 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.r13.trans (sp_r m 1231)).trans (eval_ptr rfl 1247).symm, hX.xb.rsp.trans (eval_ptr rfl 16).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1184_ok with kp sp r8 r9 r12 r13 r15 mem rg
  walk_open hp w1184 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  have hB := xb_dmem hX.xb he hm1.df hsp
  refine .done _ ⟨hpc1, (reg_of hm1 r12).trans (eval_ptr rfl 1232), (reg_of hm1 r13).trans (eval_ptr rfl 1247),
    (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp, hsp, hB.cf, hB.cst, hB.c1176, hB.fr, hB.kp, hB.lv, ?_,
    fun x hx => ?_⟩
  · simp only [RVx, hX.bad]
    show [st1.data.regs.get64 .r15, st1.data.regs.get64 .r8] = _
    rw [reg_of hm1 r15, reg_of hm1 r8]
    rfl
  · simp only [BLx, hX.bad, List.not_mem_nil] at hx

end

end X86.Pilot.NewCall0XSteps1
