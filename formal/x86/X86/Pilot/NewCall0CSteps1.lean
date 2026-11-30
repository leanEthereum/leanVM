module

public import X86.Pilot.NewCall0CKit
import all X86.Pilot.NewCall0W0
import all X86.Pilot.NewCall0W9
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: a child slot's walk-only steps

`s87`: the transcript's offsets and the announced scalars' buffer cleared, to the announced loop (97). `s2052`,
`s2086`, `s2114`, `s2234`: to the stream's copy (2058), the taus' maximum (2089), the table logs' loop (2122) and the
block members' loop (2241).
-/

namespace X86.Pilot.NewCall0CSteps1

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0W0 X86.Pilot.NewCall0W9

@[expose] public section

variable [AllocModel] [XHost]

/-- **To the announced scalars' loop** (87 to 97). -/
theorem s87 {k : Nat} (hp : Placed code k) : S87 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S87 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r12.trans (eval_ptr rfl 1232).symm, hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.r15.trans (eval_ptr rfl 592).symm, hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w87_ok with kp bx sp r12 r13 r15 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20
    ww rg
  walk_open hp w87 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  exact .done _ ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww rfl (by decide) hsp, by decide,
    (reg_of hm1 r12).trans (eval_ptr rfl 1232), (reg_of hm1 r13).trans (eval_ptr rfl 1247),
    (reg_of hm1 r15).trans (eval_ptr rfl 592)⟩

/-- **To the stream's copy** (2052 to 2058). -/
theorem s2052 {k : Nat} (hp : Placed code k) : S2052 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S2052 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w2052_ok with cs kp ax cx dx si sp mem rg
  walk_open hp w2052 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  exact .done _ ⟨hpc1, cb_dmem hX.cb (hm1.dmem_eq hwf mem) hm1.df hsp, by decide⟩

/-- **To the taus' maximum** (2086 to 2089). -/
theorem s2086 {k : Nat} (hp : Placed code k) : S2086 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S2086 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w2086_ok with cs kp ax cx dx sp mem rg
  walk_open hp w2086 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  exact .done _ ⟨hpc1, cb_dmem hX.cb (hm1.dmem_eq hwf mem) hm1.df hsp, by decide⟩

/-- **To the table logs' loop** (2114 to 2122). -/
theorem s2114 {k : Nat} (hp : Placed code k) : S2114 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S2114 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w2114_ok with kp ax bx cx sp r12 r14 mem rg
  walk_open hp w2114 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  exact .done _ ⟨hpc1, cb_dmem hX.cb (hm1.dmem_eq hwf mem) hm1.df hsp, by decide⟩

/-- **To the block members' loop** (2234 to 2241). -/
theorem s2234 {k : Nat} (hp : Placed code k) : S2234 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S2234 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w2234_ok with kp ax bx sp l1 l2 l3 l4 ww rg
  walk_open hp w2234 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  exact .done _ ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww rfl (by decide) hsp, by decide⟩

end

end X86.Pilot.NewCall0CSteps1
