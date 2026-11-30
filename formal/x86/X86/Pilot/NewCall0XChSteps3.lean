module

public import X86.Pilot.NewCall0XChSteps1
public import X86.Pilot.NewCall0XChKit2
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, a block's start

`t329`: the digests' block to RBX, the copy's start. `t474`: the hashes' block to R15, the zero fill's start. Each
refutes the null trap by the allocation's nonzero pointer.
-/

namespace X86.Pilot.NewCall0XChSteps3

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChKit2 X86.Pilot.NewCall0XChW

@[expose] public section

variable [AllocModel] [XHost]

/-- **The copy's start** (329 to 334). -/
theorem t329 {k : Nat} (hp : Placed code k) : T329 k := by
  intro m hpre _ i d0 f st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yh.yr.yb.xh.xb
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hB.cf.kept 0
  have hm : Match E F0 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w329_ok with kp ax bx cx sp mem rg
  walk_open hp w329 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · walk_conds at hc1
    exact absurd hc1 (and_self_ne hX.nz)
  · have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
    have hr : ∀ q ∈ [Reg64.r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        rcases hq with h | h | h | h <;> simp [h])
    have hrbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rax := reg_of hm1 bx
    have hn := nR_le m i f
    refine .done _ ⟨hpc1, yh_same hX.yh he hm1.df hsp hr,
      Nat.pos_of_ne_zero fun h => hX.yh.yr.ne (List.eq_nil_of_length_eq_zero h), reg_of hm1 ax,
      (reg_of hm1 cx).trans hX.yh.r12, by rw [hrbx, he]; exact hX.gblk,
      by rw [hrbx, hr .r15 (by simp)]; exact hX.sepH, by rw [hrbx, he]; exact hX.sepG,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- **The zero fill's start** (474 to 478). -/
theorem t474 {k : Nat} (hp : Placed code k) : T474 k := by
  intro m hpre _ i d0 f st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yd.yr.yb.xh.xb
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hB.cf.kept 0
  have hm : Match E F0 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w474_ok with kp ax r15 sp mem rg
  walk_open hp w474 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · walk_conds at hc1
    exact absurd hc1 (and_self_ne hX.nz)
  · have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
    have hr : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        rcases hq with h | h | h | h <;> simp [h])
    have hr15 : st1.data.regs.get64 .r15 = st.data.regs.get64 .rax := reg_of hm1 r15
    refine .done _ ⟨hpc1, yd_same hX.yd he hm1.df hsp hr, by rw [he]; exact hX.zt,
      Nat.pos_of_ne_zero fun h => hX.yd.yr.ne (List.eq_nil_of_length_eq_zero h),
      by rw [reg_all hm1 kp (q := .rbp) (by simp)]; exact hX.rbp, reg_of hm1 ax, by rw [hr15, he]; exact hX.blk,
      by rw [hr15, he]; exact hX.sepD, by rw [hr15, he]; exact hX.sepR, rfl⟩

end

end X86.Pilot.NewCall0XChSteps3
