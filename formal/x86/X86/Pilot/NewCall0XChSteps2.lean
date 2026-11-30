module

public import X86.Pilot.NewCall0XChSteps1
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, steps without calls

`t317e`: none ran, to the round's end (the ends unchanged, `chAt_none`). `t367`: the scatter's start.
-/

namespace X86.Pilot.NewCall0XChSteps2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW

@[expose] public section

variable [AllocModel] [XHost]

/-- **None ran: to the round's end** (317 to 401). -/
theorem t317e {k : Nat} (hp : Placed code k) : T317e k := by
  intro m hpre _ i d0 f st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yb.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 321)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E I317e st.data := by
    have h0 : Match E (init [3392] [(.r12, .lit 0), (.rbp, .lit 0), (.r14, .lit 58), (.rsp, .ptr 0 16)])
        st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r12, hX.rbp, hX.r14, hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
        trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have l72 : E.load 0 72 8 = 0 := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 56]
    exact hX.w56
  ok_split w317e_ok with r12 r13 sp w56 ww rg
  walk_open hp w317e hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  rotate_left
  · walk_conds at hc1
    replace hc1 : ¬E.load 0 72 8 = BitVec.ofNat 64 0 := hc1
    exact absurd l72 hc1
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
  refine .done _ ⟨hpc1, yb_walk hpre hX.yb hm1 hwf ww rfl (by decide) rfl hsp hX.yb.lt,
    ds_walk hpre hf1 (o := 1216) (n := 58) (by decide) fun j hj => (hX.ends j hj).trans (chAt_none (hX.none j hj)).symm,
    (word_walk hpre hf1 (by decide)).trans hX.f48,
    (reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
    (reg_of hm1 r13).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm)⟩

/-- **The scatter's start** (367 to 374). -/
theorem t367 {k : Nat} (hp : Placed code k) : T367 k := by
  intro m hpre _ i d0 f st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yg.yr.yb.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hB.cf.kept 0
  have hm : Match E F0 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w367_ok with kp ax cx r14 r12 sp mem rg
  walk_open hp w367 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · walk_conds at hc1
    replace hc1 : st.data.regs.get64 .r14 = BitVec.ofNat 64 58 := hc1
    have := hX.r14
    rw [hc1] at this
    exact absurd this (by decide)
  · have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
    have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp hq
    have hY := hX.yg
    have hpR : E.load 0 48 8 = pR m st1.data.dmem := by
      rw [load_eq (r := 0) rfl hmR (by decide), he, ← sp_r m 32]
    have hn := nR_le m i f
    refine .done _ ⟨hpc1, ⟨⟨yb_dmem hY.yr.yb he hm1.df hsp, by rw [he]; exact hY.yr.f48,
      by rw [hr .r13 (by simp), he]; exact hY.yr.r13, hY.yr.ne, by rw [he]; exact hY.yr.rb⟩,
      by rw [hr .rbp (by simp)]; exact hY.rbp, by rw [hr .rbx (by simp), he]; exact hY.gblk,
      by rw [hr .rbx (by simp), he]; exact hY.sepG, by rw [hr .rbx (by simp), he]; exact hY.cp⟩,
      by rw [he]; exact fun c hc => (hX.ends c hc).trans (endsK_zero m i f c).symm,
      Nat.pos_of_ne_zero fun h => hY.yr.ne (List.eq_nil_of_length_eq_zero h), reg_of hm1 ax, ?_, ?_,
      (reg_of hm1 r14).trans hpR⟩
    · rw [reg_of hm1 cx]
      show E.load 0 48 8 = _
      rw [hpR]
      exact (BitVec.add_zero _).symm
    · rw [reg_of hm1 r12]
      show BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 4) = _
      rw [hX.r12, shlN _ (by decide)]
      congr 1
      omega
end

end X86.Pilot.NewCall0XChSteps2
