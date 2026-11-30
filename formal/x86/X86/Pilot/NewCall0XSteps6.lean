module

public import X86.Pilot.NewCall0XKit7
public import X86.Pilot.NewCall0XSteps5
import all X86.Pilot.NewCall0W5
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's digits pushed

Given `Hints::push` on the streams with liveness (`STHLv.PH 328`): `s1517`, `digit_hints`' vector at frame 576 pushed
as stream `lx_digits`'s entry.
-/

namespace X86.Pilot.NewCall0XSteps6

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.ADCallees X86.Code.F.New_call
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit7
  X86.Pilot.NewCall0XPacked X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XSteps5 X86.Pilot.NewCall0W5

@[expose] public section

variable [AllocModel] [XHost]

/-- **Pushing the digits** (1517 to 1522). -/
theorem s1517 {k : Nat} (hp : Placed code k) (hph : STHLv.PH 328) : S1517 k := by
  intro m hpre hx i d0 l st h0 hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1522)).toBitVec
  have hwf : E.WF := env0 hpre hX.xh.xb.cf.kept _
  have hm : Match E S1517 st.data := by
    have h0' : Match E (init [3392] [(.r15, .ptr 0 592), (.rbx, .ptr 0 192), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r15.trans (sp_r m 576)).trans (eval_ptr rfl 592).symm,
        (hX.rbx.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        hX.xh.xb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1517_ok with kp bx cx dx si di sp r15 ra ww rg
  walk_open hp w1517 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  refine ph_call hph hpre hx h0 hX.xh.xb hX.xh.h
    (fit_push (n := 1) (fit_pathP _ _ _ (n := 2) (fit_mono (fit_hsL _ _ _) (by omega))) _ _) hX.dv hX.dsep
    (frR hm1 hwf ww (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)) size18 (name18 hx.img)
    (by decide +kernel) (by decide) (by decide) (lab_lt hx (j := 18) (by simp))
    ((reg_of hm1 si).trans (trunc_lab _ (lab_lt hx (j := 18) (by simp))))
    (reg_of hm1 dx) ((reg_of hm1 cx).trans ((eval_ptr rfl 592).trans (sp_r m 576).symm)) hpc1
    fun st2 hpc2 hB2 hH2 hcs hfk => .done _ ⟨hpc2, ⟨hB2, hH2⟩, xl_fk hX.xl hfk,
      (hcs .r14 rfl).trans ((reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14),
      (hcs .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 592).trans (sp_r m 576).symm)),
      (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)),
      (hcs .r12 rfl).trans ((reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12),
      (hcs .r13 rfl).trans ((reg_all hm1 kp (q := .r13) (by simp)).trans hX.r13),
      (hcs .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp)⟩

end

end X86.Pilot.NewCall0XSteps6
