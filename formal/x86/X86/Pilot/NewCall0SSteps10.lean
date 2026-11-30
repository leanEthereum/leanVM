module

public import X86.Pilot.NewCall0SKit4
public import X86.Pilot.NewCall0SLemmas
import all X86.Pilot.NewCall0W2
import all X86.Pilot.NewCall0W3
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): walk-only steps (to the path, to the layers, to the chain values)

`s678`: from tree `c`'s leaf to its path's head; `s775`: from the FORS key to the layers' head (layer 0's signature
and the paths stored); `s1063`: to the chain values' loop.
-/

namespace X86.Pilot.NewCall0SSteps10

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model X86.Pilot.ADCallees
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit4 X86.Pilot.NewCall0SLemmas X86.Pilot.NewCall0W2 X86.Pilot.NewCall0W3
  X86.Pilot.NewCall0W4

@[expose] public section

variable [AllocModel] [XHost]

/-- **To the path** (678 to 682): `10 - 1` at 16, the opening at 72, R14 1. -/
theorem s678 {k : Nat} (hp : Placed code k) : S678 k := by
  intro m hpre _ i d0 c st hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.sh.sb.cf.kept 0
  have hm : Match E S678 st.data := by
    have h0 : Match E (init [3392] [(.r13, .ptr 0 912), (.r15, .ptr 0 272), (.rbx, .ptr 0 2256),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.ft.fk.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
        (hX.ft.r15.trans (sp_r m 256)).trans (eval_ptr rfl 272).symm,
        (hX.ft.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w678_ok with kp ax bx sp r13 r14 r15 l88 l32 ww rg
  walk_open hp w678 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 32, 40), (0, 88, 96)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  have e13 : st1.data.regs.get64 .r13 = st.data.regs.get64 .r13 :=
    (reg_of hm1 r13).trans ((eval_ptr rfl 912).trans ((sp_r m 896).symm.trans hX.ft.fk.r13.symm))
  have e15 : st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 :=
    (reg_of hm1 r15).trans ((eval_ptr rfl 272).trans ((sp_r m 256).symm.trans hX.ft.r15.symm))
  have ebx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx :=
    (reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans ((sp_r m 2240).symm.trans hX.ft.rbx.symm))
  have e12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp (q := .r12) (by simp)
  refine .done _ ⟨hpc1,
    by rw [show 1 - 1 = 0 from rfl, hsNode_zero]; exact sh_walk hpre hX.sh hm1 hwf ww (by decide) hsp,
    ⟨ft_walk hpre hf1 hX.ft (by decide) (by decide) (by decide) (by decide)
      (reg_all hm1 kp (q := .rbp) (by simp)) e13 ebx e15, Nat.le_refl _, by decide, fun p hp => ?_,
      by rw [reg_of hm1 r14]; rfl, e12.trans hX.r12⟩,
    by rw [bytes_walk hpre hf1 (by decide), show 1 - 1 = 0 from rfl, fcur_zero]; exact hX.cur, e13.trans hX.ft.fk.r13⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> dsimp only
  · rw [sp_r, hm1.word hwf (r := 0) (o := 32) (sz := 3392) (by rw [rg]; rfl) rfl (by decide), l32]
    rfl
  · rw [word_walk hpre hf1 (by decide)]
    exact hX.ws (24, BitVec.ofNat 64 (leafS m.dmem (sT m i) c)) (by simp)
  · rw [word_walk hpre hf1 (by decide)]
    exact hX.ws (48, BitVec.ofNat 64 c) (by simp)
  · rw [sp_r, hm1.word hwf (r := 0) (o := 88) (sz := 3392) (by rw [rg]; rfl) rfl (by decide), l88]
    exact hX.r12

/-- **To the layers** (775 to 782): layer 0's signature at 80, the paths at 440. -/
theorem s775 {k : Nat} (hp : Placed code k) : S775 k := by
  intro m hpre _ i d0 _ st hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.sh.sb.cf.kept 0
  have hm : Match E S775 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 912), (.r15, .ptr 0 272),
        (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.fk.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
        (hX.r15.trans (sp_r m 256)).trans (eval_ptr rfl 272).symm,
        (hX.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w775_ok with kp ax bx di bp sp r12 r13 r15 l456 l96 ww rg
  walk_open hp w775 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 96, 104), (0, 456, 464)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  refine .done _ ⟨hpc1, by rw [hsOf_zero]; exact sh_walk hpre hX.sh hm1 hwf ww (by decide) hsp,
    ⟨by decide, stL_zero_ne m i, fun p hp => ?_, by rw [bytes_walk hpre hf1 (by decide), sgOf_zero]; exact hX.sg⟩,
    by rw [reg_of hm1 di]; rfl, by rw [reg_of hm1 r15]; rfl,
    by rw [reg_of hm1 bp]; rfl, (reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
    (reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> dsimp only
  · rw [word_walk hpre hf1 (by decide)]
    exact hX.fk.ws (56, sT m i) (by simp [tF])
  · rw [sp_r, hm1.word hwf (r := 0) (o := 96) (sz := 3392) (by rw [rg]; rfl) rfl (by decide), l96]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 4720) = _
    rw [hX.fk.rbp, add_r]
    rfl
  · rw [word_walk hpre hf1 (by decide)]
    exact hX.fk.ws (248, BitVec.ofNat 64 (ixS m i)) (by simp [tF])
  · rw [sp_r, hm1.word hwf (r := 0) (o := 456) (sz := 3392) (by rw [rg]; rfl) rfl (by decide), l456]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 4288) = _
    rw [hX.fk.rbp, add_r]
    rfl

/-- **To the chain values** (1063 to 1067). -/
theorem s1063 {k : Nat} (hp : Placed code k) : S1063 k := by
  intro m hpre _ i d0 l st hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  obtain ⟨hmR, -⟩ := mapR hpre hX.sh.sb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.sh.sb.cf.kept 0
  have hm : Match E S1063 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1063_ok with kp bx sp r12 r15 mem rg
  walk_open hp w1063 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  refine .done _ ⟨hpc1, by rw [hsC_zero]; exact sh_dmem hX.sh he hm1.df hsp, by rw [he]; exact hX.pk.lf,
    by rw [he]; exact hX.pk.kf,
    hX.pk.cw, by rw [he]; exact hX.pk.ws, by rw [he]; exact hX.pk.leaf, by decide, by rw [reg_of hm1 bx]; rfl,
    ?_, (reg_of hm1 r15).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm)⟩
  rw [reg_of hm1 r12]
  show E.load 0 96 8 = _
  rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 80]
  exact hX.pk.lf.ws (80, lyA (sT m i) l) (by simp)

omit [AllocModel] [XHost] in
theorem tcur_zero (d : DataMem) (T : BitVec 64) (l : Nat) (lf : List UInt8) : tcur d T l lf 0 = lf := by
  simp only [tcur, List.range_zero, List.foldl_nil]

omit [AllocModel] in
theorem hsT_zero (m : MachineData) (i l : Nat) : hsT m i l 0 = hsC m i l 64 := by
  simp only [hsT, hsSib, List.range_zero, List.foldl_nil]

/-- **To `tree_fold`** (1079 to 1092): RBP `-height`, R12 1, R13 the leaf index, R15 the first sibling. -/
theorem s1079 {k : Nat} (hp : Placed code k) : S1079 k := by
  intro m hpre _ i d0 l st hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  obtain ⟨hmR, -⟩ := mapR hpre hX.sh.sb.cf.kept
  have hl := hX.lf.lt
  have h8 : 8 ≤ hL l := by unfold hL; split <;> omega
  have h10 : hL l ≤ 10 := by unfold hL; split <;> omega
  have hax : st.data.regs.get64 .rax = BitVec.ofNat 64 (8 * l) := hX.rax
  have hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (8 * l + hL l) := hX.rdx
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.sh.sb.cf.kept 0
  have hm : Match E S1079 st.data := by
    have h0 : Match E (init [3392] [(.r15, .ptr 0 112), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r15.trans (sp_r m 96)).trans (eval_ptr rfl 112).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1079_ok with kp0 sp0 r150 mem0 rg0 kp1 sp1 r151 mem1 rg1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b0 b1
    b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
    c15 c16 c17 c18 c19 kp5 bx5 bp5 sp5 r125 r135 r155 mem5 rg5
  walk_open hp w1079 hwf hX.pc hm [hax, hdx] [hl, h8, h10] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem5
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp5).trans (eval_ptr rfl 16)
  have hcs : ∀ {x : Nat}, x < 3 → BinOp.apply .sub .W64 (BitVec.ofNat 64 (8 * x)) (BitVec.ofNat 64 (8 * x + hL x)) =
      BitVec.ofNat 64 (2 ^ 64 - hL x) ∧
      BinOp.apply .shl .W64 (BitVec.ofNat 64 (8 * x)) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * (8 * x)) := by
    intro x hx
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  refine .done _ ⟨hpc1, by rw [show 1 - 1 = 0 from rfl, hsT_zero]; exact sh_dmem hX.sh he hm1.df hsp,
    ⟨⟨by rw [he]; exact hX.lf, by rw [he]; exact hX.kf, hX.cw, by rw [he]; exact hX.ws, ?_, ?_,
      (reg_all hm1 kp5 (q := .r14) (by simp)).trans hX.r14,
      (reg_of hm1 bx5).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)⟩, Nat.le_refl _,
      by omega, by rw [reg_of hm1 r125]; rfl, ?_⟩,
    by rw [he, show 1 - 1 = 0 from rfl, tcur_zero]; exact hX.leaf⟩
  · rw [reg_of hm1 r135]
    show E.load 0 472 8 = _
    rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 456]
    exact hX.kf.ws (456, BitVec.ofNat 64 (lfS m i l)) (by simp)
  · rw [reg_of hm1 bp5]
    show BinOp.apply .sub .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rdx) = _
    rw [hax, hdx]
    exact (hcs hl).1
  · rw [reg_of hm1 r155]
    show BinOp.apply .add .W64 (E.load 0 456 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .rax)
      (BitVec.ofNat 64 4)) = _
    rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 440, hX.lf.ws (440, tO m i 4288) (by simp), hax,
      (hcs hl).2, add_r, tO, pnA, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [sL, Nat.sub_self, Nat.add_zero]

end

end X86.Pilot.NewCall0SSteps10
