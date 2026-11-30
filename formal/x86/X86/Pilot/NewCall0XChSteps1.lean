module

public import X86.Pilot.NewCall0XChComp
public import X86.Pilot.NewCall0XChKit
public import X86.Pilot.NewCall0XChW
public import X86.Pilot.NewCall0XSteps1
import all X86.Pilot.NewCall0W0
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the round's head

`t241`: round 0's head, the ends the signature's chain values (`chAt_zero`). `t242`: the digit scan's start, frame 48
the round's successor.
-/

namespace X86.Pilot.NewCall0XChSteps1

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW

@[expose] public section

variable [AllocModel] [XHost]

/-- **Round 0's head** (241 to 242). -/
theorem t241 {k : Nat} (hp : Placed code k) : T241 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.xh.xb
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hB.cf.kept 0
  have hm : Match E NewCall0W0.S241 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.rbx, .ptr 0 192), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.rbx.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm, hB.rsp.trans (eval_ptr rfl 16).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split NewCall0W0.w241_ok with kp bx sp r12 mem rg
  walk_open hp NewCall0W0.w241 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  refine .done _ ⟨hpc1, ⟨⟨xb_dmem hB he hm1.df hsp, by rw [he]; exact hX.xh.h⟩, by rw [he]; exact hX.ws, hX.ok,
    by rw [he]; exact hX.tag, by rw [he]; exact hX.cw1, by rw [he]; exact hX.cw2, by decide⟩,
    by rw [he]; exact fun j hj => (hX.cv j hj).trans (chAt_zero m i j).symm, reg_of hm1 bx⟩

/-- **The digit scan's start** (242 to 247). -/
theorem t242 {k : Nat} (hp : Placed code k) : T242 k := by
  intro m hpre _ i d0 f st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yb.xh.xb
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hB.cf.kept 0
  have hm : Match E F0 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w242_ok with kp ax r13 sp w64 ww rg
  walk_open hp w242 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hrbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp (q := .rbx) (by simp)
  refine .done _ ⟨hpc1, yb_walk hpre hX.yb hm1 hwf ww rfl (by decide) rfl hsp hX.yb.lt,
    ds_walk hpre hf1 (o := 1216) (n := 58) (by decide) hX.ends, ?_, hrbx.trans hX.rbx, reg_of hm1 r13,
    reg_of hm1 ax, by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  show word st1.data.dmem (SP m + BitVec.ofNat 64 48) = _
  rw [sp_r, hm1.word hwf (r := 0) (o := 16 + 48) (sz := 3392) (by rw [rg]; rfl) rfl (by omega), w64]
  show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
  rw [hX.rbx]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

end

end X86.Pilot.NewCall0XChSteps1
