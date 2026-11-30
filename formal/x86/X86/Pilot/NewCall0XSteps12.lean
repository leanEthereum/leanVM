module

public import X86.Pilot.NewCall0XKit11
public import X86.Pilot.NewCall0XKit13
public import X86.Pilot.NewCall0XSteps5
import all X86.Pilot.NewCall0W0

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's `lx_windows`

Given `Hints::push` on the streams with liveness (`STHLv.PH 328`): `s199`, the windows' vector at frame 824 pushed as
stream `lx_windows`'s entry (`ph_callO`).
-/

namespace X86.Pilot.NewCall0XSteps12

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.ADCallees X86.Code.F.New_call
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit11
  X86.Pilot.NewCall0XKit13 X86.Pilot.NewCall0XPacked X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XSteps5
  X86.Pilot.NewCall0W0

@[expose] public section

theorem name16 [XHost] {m : MachineData} (h : X86.Code.ImageLoaded m) :
    BytesAt m.dmem (Labels.label (anonL 16)).toBitVec (nm "lx_windows") := Loaded.bytesAt h (by decide +kernel)

theorem size16 : ((X86.Code.image.find (anonL 16)).map fun p => usizes p.1) = some 10 := by decide +kernel

variable [AllocModel] [XHost]

/-- **Pushing `lx_windows`** (199 to 204). -/
theorem s199 {k : Nat} (hp : Placed code k) (hph : STHLv.PH 328) : S199 k := by
  intro m hpre hx i d0 _ st h0 hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 204)).toBitVec
  have hwf : E.WF := env0 hpre hX.xh.xb.cf.kept _
  have hm : Match E NewCall0W0.S199 st.data := by
    have h0' : Match E (init [3392] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.rbx.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        hX.xh.xb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w199_ok with kp bx cx dx si di sp ra ww rg
  walk_open hp w199 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  refine ph_callO hph hpre hx h0 hX.xh.xb hX.xh.h (fit_push (n := 1) (fit_nil (by decide)) _ _) (by decide)
    (by decide) hX.vw hX.dsep (frR hm1 hwf ww (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df
    ((reg_of hm1 sp).trans (eval_ptr rfl 8)) ((reg_of hm1 di).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm))
    size16 (name16 hx.img) (by decide +kernel) (by decide) (by decide) (lab_lt hx (j := 16) (by simp))
    ((reg_of hm1 si).trans (trunc_lab _ (lab_lt hx (j := 16) (by simp))))
    (reg_of hm1 dx) ((reg_of hm1 cx).trans ((eval_ptr rfl 840).trans (sp_r m 824).symm)) hpc1
    fun st2 hpc2 hB2 hH2 hcs hfk => .done _ ⟨hpc2, ⟨hB2, hH2⟩, ws_keep hX.ws fun p hp' j hj => ?_,
      (hcs .r13 rfl).trans ((reg_all hm1 kp (q := .r13) (by simp)).trans hX.r13),
      (hcs .r14 rfl).trans ((reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14),
      (hcs .r15 rfl).trans ((reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15),
      (hcs .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp),
      (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm))⟩
  have hp1 : p.1 = 16 ∨ p.1 = 24 := by
    simp only [tbT, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;> simp
  exact hfk _ (by omega) (by omega) (by omega)

end

end X86.Pilot.NewCall0XSteps12
