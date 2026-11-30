module

public import X86.Pilot.NewCall0CFc
public import X86.Pilot.NewCall0CSteps3
import all X86.Pilot.NewCall0W6
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: a child slot's error after the rows' block

`s1617`: `free` of the rows' block, to 1620. `s1620`: the error's store (`InvalidChild`), the replay failed.
-/

namespace X86.Pilot.NewCall0CSteps5

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0W6 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0CSteps3

@[expose] public section

variable [AllocModel] [XHost]

/-- **The error's store** (1620 to 1628). -/
theorem s1620 {k : Nat} (hp : Placed code k) : S1620 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S1620 st.data := by
    have h0 : Match E (init [3392] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1620_ok with kp0 sp0 r80 r90 r120 r130 r140 r150 mem0 rg0
  walk_open hp w1620 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
  exact .done _ (toJ hpc1 (cb_dmem hX.cb (hm1.dmem_eq hwf mem0) hm1.df hsp)
    ((reg_of hm1 r120).trans (eval_ptr rfl 1232)) ((reg_of hm1 r130).trans (eval_ptr rfl 1247))
    ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r150).trans (by rfl))
    ((reg_of hm1 r80).trans (by rfl)) hX.nr)

/-- **The rows' block freed** (1617 to 1620). -/
theorem s1617 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : S1617 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1620)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1617 st.data := by
    have h0 : Match E (init [3392] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1617_ok with kp0 di0 sp0 r130 ra0 ww0 rg0
  walk_open hp w1617 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  exact fc_call hfree hpre hX.cb (lim := [(0, 8, 16)]) (by decide) hX.blk (hf1.mono fun _ h => .inl h) (hm1.kept hwf)
    hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (by rfl)) hpc1
    fun st2 hpc2 hB2 hcs _ _ _ => .done _ ⟨hpc2, hB2,
      (hcs .r13 rfl).trans ((reg_of hm1 r130).trans (eval_ptr rfl 1247)),
      (hcs .rbp rfl).trans ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp), hX.nr⟩

end

end X86.Pilot.NewCall0CSteps5
