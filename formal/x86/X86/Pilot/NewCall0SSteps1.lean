module

public import X86.Pilot.NewCall0SKit
import all X86.Pilot.NewCall0W2
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS slot's walk-only steps (`H_msg`, the secrets)

`s544`: `H_msg`'s outputs zeroed, to its loop. `s634`: to the secrets' loop.
-/

namespace X86.Pilot.NewCall0SSteps1

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0W2

@[expose] public section

theorem zB_length (d : DataMem) (T : BitVec 64) : (zB d T).length = 80 := by
  simp only [zB, seedB, rootS, msgS, List.length_append, HasherModel.bytesOf_length]

variable [AllocModel] [XHost]

/-- **To the secrets' loop** (634 to 635). -/
theorem s634 {k : Nat} (hp : Placed code k) : S634 k := by
  intro m hpre _ i d0 _ st hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.sh.sb.cf.kept 0
  have hm : Match E S634 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 912), (.r14, .ptr 0 112), (.r15, .ptr 0 272),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.fk.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
        (hX.r14.trans (sp_r m 96)).trans (eval_ptr rfl 112).symm,
        (hX.r15.trans (sp_r m 256)).trans (eval_ptr rfl 272).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w634_ok with kp bx sp r12 r13 r14 r15 mem rg
  walk_open hp w634 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  refine .done _ ⟨hpc1, sh_dmem hX.sh he hm1.df hsp,
    ⟨by rw [he]; exact hX.fk.ws, by rw [he]; exact hX.fk.lv, (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.fk.rbp,
      (reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm)⟩,
    by decide, by rw [he]; exact hX.w32, fun _ => by rw [reg_of hm1 bx]; rfl,
    (reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
    (reg_of hm1 r14).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm),
    (reg_of hm1 r15).trans ((eval_ptr rfl 272).trans (sp_r m 256).symm)⟩

/-- **To `H_msg`'s loop** (544 to 549): its outputs zeroed. -/
theorem s544 {k : Nat} (hp : Placed code k) : S544 k := by
  intro m hpre _ i d0 _ st hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.sh.sb.cf.kept 0
  have hm : Match E S544 st.data := by
    have h0 : Match E (init [3392] [(.r13, .ptr 0 912), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
        (hX.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w544_ok with kp bx sp r12 r13 z1 z2 z3 z4 z5 z6 z7 z8 ww rg
  walk_open hp w544 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  have hf : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 336, 400)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hws : WordsAt st.data.dmem (SP m) [(56, sT m i)] := fun p hp => hX.ws p (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp)
  refine .done _ ⟨hpc1, ⟨sh_walk hpre hX.sh hm1 hwf ww (by decide) hsp, by decide,
    ws_walk hpre hws hf (by simp [tblLim]), ?_, fun _ h => absurd h (Nat.not_lt_zero _),
    (reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
    (reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm), by rw [reg_of hm1 bx]; rfl⟩,
    (reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14⟩
  have hv := hv_walk hpre hf hX.hv (by decide)
  rwa [zP, List.take_of_length_le (Nat.le_of_eq (zB_length _ _))] at hv

end

end X86.Pilot.NewCall0SSteps1
