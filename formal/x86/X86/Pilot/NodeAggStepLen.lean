module

public import X86.Pilot.NodeAggKit
public import X86.Pilot.NodeAggWalks56
import all X86.Pilot.NodeAggWalks
import all X86.Pilot.NodeAggWalks56
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the points' lengths (56)

A turn (`w56`, child `i < n`): its point's length word against `vars` (the mismatch's exit refuted by `ok_points`), to
56 with child `i + 1`. Past the last child (`w56e`): the frame words stored, to the root's search at 81 or, with no
child, the empty lists' vector and to the sort at 174.
-/

namespace X86.Pilot.NodeAggStepLen

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] {F : Fns} {k K Kc : Nat} {m : MachineData}

theorem daPick_zero (h : nCh m = 0) : daPick m = 0 := by
  unfold daPick
  rw [nC_eq, h]
  simp [inOf, h]

omit [XHost] in
theorem rcx_zero (h : nCh m = 0) : reg m .rcx = BitVec.ofNat 64 0 := by
  rw [rcx_eq, h]

omit [XHost] in
theorem daRoot_zero (h : nCh m = 0) : daRoot m = none := by
  unfold daRoot
  simp [inOf, h]

variable [AllocModel]

/-- **A turn** (56 to 56): child `i`'s point checked. -/
theorem turn (hp : Placed code k) (hpre : Pre K Kc F m) {i : Nat} (hi : i < nCh m) {st : MachineState}
    (hA : At k K m 56 (ILen m i) st) : Eventually stepX (At k K m 56 (ILen m (i + 1))) st := by
  obtain ⟨-, -, L⟩ := hA.inv
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  have hC := ro_kept hpre hA.bd (r := (chP m, 160 * nCh m)) (by simp [roL])
  have hCn := (hpre.roMap (chP m, 160 * nCh m) (by simp [roL])).2
  obtain ⟨ca1, ca2, ca3⟩ := ro_ap hpre (r := (chP m, 160 * nCh m)) (by simp [roL]) (by dsimp only; omega)
  dsimp only at hC hCn ca1 ca2 ca3
  obtain ⟨oa1, oa2⟩ := out_ap hpre
  have hon := hpre.oMap.2
  have hal := hpre.al
  unfold Apart at oa1 oa2 ca1 ca2 ca3
  unfold NoWrap at hon hCn
  have hci : (chA m i).toNat = (chP m).toNat + 160 * i := by
    unfold chA; exact toNat_add_ofNat _ _ (by omega)
  have hCi := part_ok hC (by unfold NoWrap; omega) (Kept.refl _) (b := chA m i) (n := 112) (by omega) (by omega)
  have hO : Mapped st.data.dmem (outOf m) 16 ∧ NoWrap (outOf m) 16 :=
    ⟨(out_kept hpre hA.bd).mono (by decide), hpre.oMap.2.mono (by decide)⟩
  let E := Env.ofMachine st.data [(R0 m, 1424), (chA m i, 112), (outOf m, 16)] (fun _ => 0)
    (Host.addrOf (k + 56)).toBitVec
  have hwf : E.WF := by
    env_with [hR, hCi, hO] [h1, h2, h3, hw, hr, h8, oa1, oa2, ca1, ca2, ca3, hon, hCn, hci, hi]
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hA.bd.rsp.trans (r0_g m).symm
  have hm : Match E S56 st.data := by match_with using [S56] [hrsp, L.rcx, L.r13] [hr, hal, h1, h2]
  have hL : E.load 1 104 8 = BitVec.ofNat 64 (vars (inOf m)) := by
    rw [load_eq (r := 1) rfl hCi.1 (by decide), child_word hpre hA.bd hi (by decide)]
    exact pt_len hpre hi
  have hax := L.rax
  have hr10 := L.r10
  have hn16 := nch_le hpre
  have hv := vars_lt m
  ok_split w56_ok with a0 cs2 k2 ax2 cx2 sp2 mem2 rg2 t1 t2 t3 t4 t5 t6 t7 t8 t9
  walk_open hp w56 hwf hA.pc hm [hax, hr10, hL, andZ] [hi, hn16, hv] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m []) := frR hm1 hwf w56_s2 (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp2).trans ((eval_ptr rfl 32).trans (r0_g m))
  have hlt : nCh m - i < 17 := by omega
  refine .done _ ⟨hpc1, body_r0 hpre hA.bd hf1 (by decide) hk1 hm1.df hsp1,
    by rw [nC_eq]; omega, fun j hj => pts_all hpre j (by rw [nC_eq]; omega), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg_of hm1 ax2]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551456) (st.data.regs.get64 .rax) = _
    rw [hax, sub160 _ hlt (by omega), Nat.sub_sub]
  · rw [reg_of hm1 cx2]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 160) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [L.rcx, chA, chA, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [reg_all hm1 k2 (q := .rdx) (by simp)]; exact L.rdx
  · rw [reg_all hm1 k2 (q := .rsi) (by simp)]; exact L.rsi
  · rw [reg_all hm1 k2 (q := .rdi) (by simp)]; exact L.rdi
  · rw [reg_all hm1 k2 (q := .r8) (by simp)]; exact L.r8
  · rw [reg_all hm1 k2 (q := .r9) (by simp)]; exact L.r9
  · rw [reg_all hm1 k2 (q := .r10) (by simp)]; exact L.r10
  · rw [reg_all hm1 k2 (q := .r11) (by simp)]; exact L.r11
  · rw [reg_cs hm1 cs2 (q := .r13) rfl]; exact L.r13
  · rw [reg_cs hm1 cs2 (q := .r14) rfl]; exact L.r14
  · rw [reg_cs hm1 cs2 (q := .r15) rfl]; exact L.r15
  · rw [keepW hf1 (by rw [fa_nat hpre (by decide)]; omega) fun q ⟨p, hp, _⟩ => absurd hp (List.not_mem_nil)]
    exact L.w56
  · exfalso
    have hc' := hc1
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, eqN, andZ, and_true, hL] at hc'
    simp +zetaDelta only [Env.ofMachine_regs, hr10] at hc'
    simp at hc'

end

end X86.Pilot.NodeAggStepLen
