module

public import X86.Pilot.NewCall0SKit11
public import X86.Pilot.NewCall0SSteps17
import all X86.Pilot.NewCall0W2
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): the secrets' and the chain values' `push_packed`

Given `push_packed` on the streams (`NewCall0XPacked.PPk`, from a nonempty registry): `s635`, FORS secret `c` pushed as
`sp_fors_secrets`'s entry; `s1067`, layer `l`'s chain value `c` as `chain_starts`' (`pp_callS`).
-/

namespace X86.Pilot.NewCall0SSteps18

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.ADCallees X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XPacked X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts
  X86.Pilot.NewCall0SComp X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit6 X86.Pilot.NewCall0SKit7
  X86.Pilot.NewCall0SKit8 X86.Pilot.NewCall0SKit9 X86.Pilot.NewCall0SKit10 X86.Pilot.NewCall0SKit11
  X86.Pilot.NewCall0SKit4 X86.Pilot.NewCall0SSteps13 X86.Pilot.NewCall0SSteps14

@[expose] public section

theorem hsSec_succ [XHost] (d : DataMem) (T : BitVec 64) (c : Nat) :
    hsSec d T (c + 1) = hPush (hsSec d T c) (nm "sp_fors_secrets") [word128 d (secA T c)] := by
  simp only [hsSec, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

variable [AllocModel] [XHost]

/-- **Secret `c`'s push** (635 to 641). -/
theorem s635 {k : Nat} (hp : Placed code k) (hpp : 0 < size → PPk) : S635 k := by
  intro m hpre hP i d0 c st hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hc := hX.lt
  have hbx := hX.rbx (by decide)
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 641)).toBitVec
  have hwf : E.WF := env0 hpre hX.sh.sb.cf.kept _
  have hm : Match E NewCall0W2.S635 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 912), (.r14, .ptr 0 112), (.r15, .ptr 0 272),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.fk.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
        (hX.r14.trans (sp_r m 96)).trans (eval_ptr rfl 112).symm,
        (hX.r15.trans (sp_r m 256)).trans (eval_ptr rfl 272).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split NewCall0W2.w635_ok with kp cx dx si di sp r12 r13 r14 r15 ra ww rg
  walk_open hp NewCall0W2.w635 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hlab := hP.lab 25 (by simp)
  have hrcx : reg st1.data .rcx = sT m i + BitVec.ofNat 64 (64 + 176 * c + 160) := by
    refine (reg_of hm1 cx).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .rbp) = _
    rw [hbx, hX.fk.rbp]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, show 224 + 176 * c = 64 + 176 * c + 160 by omega]
  refine NewCall0SKit11.pp_callS (hpp hP.sz) hpre hP hX.sh (fit_hsSec _ _ (by omega))
    (frR hm1 hwf ww (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm)) sizeS25
    (nameS 25 "sp_fors_secrets" (by simp) hP.img) (by decide +kernel) (by decide) (by decide) hlab
    ((reg_of hm1 si).trans (NewCall0XSteps5.trunc_lab _ hlab)) (reg_of hm1 dx) (by omega) hrcx hpc1
    fun st2 hpc2 hsh2 hcs hfk => .done _ ?_
  have hfA := fks_wz hpre hfk
  refine ⟨hpc2, by rw [hsSec_succ]; exact hsh2,
    ⟨ws_wz hpre hfA hX.fk.ws (by simp only [tF, List.all_cons, List.all_nil, Bool.and_true]; decide),
      lv_wz hpre hfA (by decide) hX.fk.lv,
      (hcs .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hX.fk.rbp),
      (hcs .r13 rfl).trans ((reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm))⟩, hc,
    ws_wz hpre hfA hX.w32 (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
    fun _ => (hcs .rbx rfl).trans ((reg_all hm1 kp (q := .rbx) (by simp)).trans hbx),
    (hcs .r12 rfl).trans ((reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)),
    (hcs .r14 rfl).trans ((reg_of hm1 r14).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm)),
    (hcs .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 272).trans (sp_r m 256).symm))⟩

/-- **Chain value `c`'s push** (1067 to 1074). -/
theorem s1067 {k : Nat} (hp : Placed code k) (hpp : 0 < size → PPk) : S1067 k := by
  intro m hpre hP i d0 ⟨l, c⟩ st hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hc := hX.lt
  have hl3 := hX.lf.lt
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1074)).toBitVec
  have hwf : E.WF := env0 hpre hX.sh.sb.cf.kept _
  have hm : Match E NewCall0W4.S1067 st.data := by
    have h0 : Match E (init [3392] [(.r15, .ptr 0 112), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r15.trans (sp_r m 96)).trans (eval_ptr rfl 112).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split NewCall0W4.w1067_ok with kp bx cx dx si di sp r15 ra ww rg
  walk_open hp NewCall0W4.w1067 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hlab := hP.lab 19 (by simp)
  have hrcx : reg st1.data .rcx = sT m i + BitVec.ofNat 64 (4720 + 1028 * l + 16 * c) := by
    refine (reg_of hm1 cx).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (st.data.regs.get64 .rbx) = _
    rw [hX.r12, hX.rbx, add_r, lyA, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine NewCall0SKit11.pp_callS (hpp hP.sz) hpre hP hX.sh (fit_cs m i hl3 hc)
    (frR hm1 hwf ww (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm)) sizeS19
    (nameS 19 "chain_starts" (by simp) hP.img) (by decide +kernel) (by decide) (by decide) hlab
    ((reg_of hm1 si).trans (NewCall0XSteps5.trunc_lab _ hlab)) (reg_of hm1 dx) (by omega) hrcx hpc1
    fun st2 hpc2 hsh2 hcs hfk => .done _ ?_
  have hfA := fks_wz hpre hfk
  have e : hsC m i l (c + 1) = hPush (hsC m i l c) (nm "chain_starts")
      [word128 m.dmem (sT m i + BitVec.ofNat 64 (4720 + 1028 * l + 16 * c))] := by
    simp only [hsC]
    rw [hsCs_succ]
    rfl
  refine ⟨hpc2, by rw [e]; exact hsh2, lf_wz hpre hfA hX.lf (by decide) (by decide),
    kf_wz hpre hfA hX.kf (by decide) (by decide) (by decide), hX.cw,
    ws_wz hpre hfA hX.ws (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
    by rw [bytes_wz hpre hfA (by decide)]; exact hX.leaf, hc, ?_,
    (hcs .r12 rfl).trans ((reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12),
    (hcs .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm))⟩
  refine (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ?_)
  show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rbx) = _
  rw [hX.rbx, NewCall0XSteps5.add_lit, show 16 + 16 * c = 16 * (c + 1) by omega]

end

end X86.Pilot.NewCall0SSteps18
