module

public import X86.Pilot.NewCall0SSteps14
public import X86.Pilot.NewCall0SSteps16
import all X86.Pilot.NewCall0W2
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `sp_unused`'s and `sp_counter`'s pushes

Given `Hints::push` on the streams with liveness (`STHLv.PH 328`, from a nonempty registry): `s628`, `exponent_bytes`'
vector at 1216 pushed as `sp_unused`'s entry; `s1019`, the counter's at 2240 as `sp_counter`'s (`ph_callS`).
-/

namespace X86.Pilot.NewCall0SSteps17

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.ADCallees X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XPacked X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts
  X86.Pilot.NewCall0SComp X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit6 X86.Pilot.NewCall0SKit7
  X86.Pilot.NewCall0SKit8 X86.Pilot.NewCall0SKit9 X86.Pilot.NewCall0SKit10 X86.Pilot.NewCall0SSteps13
  X86.Pilot.NewCall0SSteps14

@[expose] public section

variable [AllocModel] [XHost]

/-- **`sp_unused`'s push** (628 to 634). -/
theorem s628 {k : Nat} (hp : Placed code k) (hph : 0 < size → STHLv.PH 328) : S628 k := by
  intro m hpre hP i d0 _ st hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 634)).toBitVec
  have hwf : E.WF := env0 hpre hX.sh.sb.cf.kept _
  have hm : Match E NewCall0W2.S628 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 912), (.r15, .ptr 0 272), (.rsp, .ptr 0 16)])
        st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.fk.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
        (hX.r15.trans (sp_r m 256)).trans (eval_ptr rfl 272).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split NewCall0W2.w628_ok with kp cx dx si di sp r12 r13 r14 r15 ra ww rg
  walk_open hp NewCall0W2.w628 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hlab := hP.lab 22 (by simp)
  refine ph_callS (hph hP.sz) hpre hP hX.sh (fit_push (fit_nil (by decide)) _ _) (by decide) (by decide) hX.v
    hX.dsep (frR hm1 hwf ww (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm)) sizeS22
    (nameS 22 "sp_unused" (by simp) hP.img) (by decide +kernel) (by decide) (by decide) hlab
    ((reg_of hm1 si).trans (NewCall0XSteps5.trunc_lab _ hlab)) (reg_of hm1 dx)
    ((reg_of hm1 cx).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)) hpc1
    fun st2 hpc2 hsh2 hcs hfk _ _ => .done _ ?_
  have hfA := fks_wz hpre hfk
  have e : hsSec m.dmem (sT m i) 0 = hPush (hsR m i) (nm "sp_unused") (expB m.dmem (((dgS m i).drop 34).take 6)) := by
    simp only [hsSec, List.range_zero, List.foldl_nil]
    rfl
  refine ⟨hpc2, by rw [e]; exact hsh2,
    ⟨ws_wz hpre hfA hX.fk.ws (by simp only [tF, List.all_cons, List.all_nil, Bool.and_true]; decide),
      lv_wz hpre hfA (by decide) hX.fk.lv,
      (hcs .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hX.fk.rbp),
      (hcs .r13 rfl).trans ((reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm))⟩, by decide,
    ws_wz hpre hfA hX.w32 (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide), fun h => absurd rfl h,
    (hcs .r12 rfl).trans ((reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)),
    (hcs .r14 rfl).trans ((reg_of hm1 r14).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm)),
    (hcs .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 272).trans (sp_r m 256).symm))⟩

/-- **`sp_counter`'s push** (1019 to 1024). -/
theorem s1019 {k : Nat} (hp : Placed code k) (hph : 0 < size → STHLv.PH 328) : S1019 k := by
  intro m hpre hP i d0 l st hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hl3 := hX.pk.lf.lt
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1024)).toBitVec
  have hwf : E.WF := env0 hpre hX.sh.sb.cf.kept _
  have hm : Match E NewCall0W4.S1019 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r14, .ptr 0 2256),
        (.r15, .ptr 0 192), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.pr.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.pr.r13.trans (sp_r m 1231)).trans (eval_ptr rfl 1247).symm,
        (hX.pr.r14.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        (hX.pr.r15.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        (hX.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split NewCall0W4.w1019_ok with kp bx cx dx si di sp r12 r13 r14 r15 ra ww rg
  walk_open hp NewCall0W4.w1019 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hlab := hP.lab 23 (by simp)
  refine ph_callS (hph hP.sz) hpre hP hX.sh (fit_ctr m i hl3) (by decide) (by decide) hX.v
    hX.dsep (frR hm1 hwf ww (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm)) sizeS23
    (nameS 23 "sp_counter" (by simp) hP.img) (by decide +kernel) (by decide) (by decide) hlab
    ((reg_of hm1 si).trans (NewCall0XSteps5.trunc_lab _ hlab)) (reg_of hm1 dx)
    ((reg_of hm1 cx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) hpc1
    fun st2 hpc2 hsh2 hcs hfk _ _ => .done _ ?_
  have hfA := fks_wz hpre hfk
  have e : hsDig m.dmem (sT m i) l (enL m i l) 0 (hsOf m i l) =
      hPush (hsOf m i l) (nm "sp_counter") (expB m.dmem (be32 (ctS m i l))) := by
    simp only [hsDig, List.range_zero, List.foldl_nil]
    rfl
  refine ⟨hpc2, by rw [e]; exact hsh2,
    ⟨lf_wz hpre hfA hX.pk.lf (by decide) (by decide), kf_wz hpre hfA hX.pk.kf (by decide) (by decide) (by decide),
      hX.pk.cw, ws_wz hpre hfA hX.pk.ws (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
      by rw [bytes_wz hpre hfA (by decide)]; exact hX.pk.leaf, dg_wz hpre hfA (by decide) hX.pk.dg,
      (hcs .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hX.pk.rbp)⟩,
    ⟨(hcs .r13 rfl).trans ((reg_of hm1 r13).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm)),
      (hcs .r14 rfl).trans ((reg_of hm1 r14).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)),
      (hcs .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)),
      (hcs .r12 rfl).trans ((reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))⟩,
    (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))⟩

end

end X86.Pilot.NewCall0SSteps17
