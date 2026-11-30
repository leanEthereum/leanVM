module

public import X86.Pilot.NodeAggStepLen
import all X86.Pilot.NodeAggWalks
import all X86.Pilot.NodeAggWalks56
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: past the last point (56 to 81 or 174), and `LenOk`

Walk `w56e` with every child checked: the frame words stored (`ws66`), then with a child the root's search set up
(81), with none the lists' empty vector (capacity 0, pointer 8), its length 0, `da_pick` 0 and no root (174).
-/

namespace X86.Pilot.NodeAggStepLen

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc : Nat} {m : MachineData}

/-- **Past the last point** (56 to 81, or with no child to 174). -/
theorem exit (hp : Placed code k) (hpre : Pre K Kc F m) {st : MachineState} (hA : At k K m 56 (ILen m (nCh m)) st) :
    Eventually stepX (fun st' => At k K m 81 (IDa m 0) st' ∨ (nC m = 0 ∧ At k K m 174 (ISort m 0) st')) st := by
  obtain ⟨-, -, L⟩ := hA.inv
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  have hal := hpre.al
  let E := Env.ofMachine st.data [(R0 m, 1424)] (fun _ => 0) (Host.addrOf (k + 56)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hA.bd.rsp.trans (r0_g m).symm
  have hm : Match E S56e st.data := by match_with using [S56e] [hrsp] [hr, hal, h1, h2]
  have hax := L.rax
  have hn16 := nch_le hpre
  ok_split w56e_ok with k0 ax0 cx0 dx0 sp0 r120 l40 l48 l352 l344 l336 l38 l432 l208 l424 l416 l128 l120 l216 l280
    l272 l672 l56 ww0 rg0 k1 ax1 cx1 sp1 r121 m112 m80 m128 m120 m216 m280 m272 m672 m56 ww1 rg1
  walk_open hp w56e hwf hA.pc hm [hax, andZ] [hn16] as st1 hm1 hc1 hpc1
  · -- no child: the lists' empty vector, to 174
    have hn0 : nCh m = 0 := by
      have hr8 := L.r8
      unfold nCh
      leaf_only hc1 [hr8, andZ] [hn16]
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 38, 39), (0, 40, 64), (0, 120, 136),
        (0, 208, 224), (0, 272, 288), (0, 336, 360), (0, 416, 440), (0, 672, 680)]) :=
      frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans (r0_g m))
    have hwG : ∀ o, o + 40 ≤ 1424 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym w56e.S0.mem 0 (o + 32) 8).eval E := fun o ho => by
      rw [show G m + BitVec.ofNat 64 o = R0 m + BitVec.ofNat 64 (o + 32) from (r0_fa m o).symm]
      exact hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg0]; rfl) rfl (by omega)
    have h312 : word st1.data.dmem (fa m 312) = BitVec.ofNat 64 8 := by
      show word st1.data.dmem (G m + BitVec.ofNat 64 312) = _
      rw [hwG 312 (by decide), l344]; rfl
    have hz : reg m .rcx = BitVec.ofNat 64 0 := rcx_zero hn0
    refine .done _ (.inr ⟨by rw [nC_eq]; exact hn0, hpc1, body_r0 hpre hA.bd hf1 (by decide) hk1 hm1.df hsp1,
      Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hn0]; exact ListsAt.zero _ _ _ _, fun h => absurd hn0 h⟩
    · rw [reg_of hm1 dx0, h312, Nat.mul_zero, BitVec.add_zero]; rfl
    · rw [reg_of hm1 ax0, h312, hn0, Nat.mul_zero, BitVec.add_zero]; rfl
    · rw [reg_of hm1 r120, daPick_zero hn0]; rfl
    · rw [reg_all hm1 k0 (q := .r13) (by simp)]; exact L.r13
    · rw [reg_all hm1 k0 (q := .r14) (by simp)]; exact L.r14
    · rw [reg_all hm1 k0 (q := .r15) (by simp)]; exact L.r15
    · intro p hp
      simp only [ws66, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · rw [hwG 8 (by decide), l40]; exact h312.symm
      · rw [hwG 16 (by decide), l48, hz]; rfl
      · rw [hwG 304 (by decide), l336, hz]; rfl
      · rw [hwG 320 (by decide), l352, hz]; rfl
      · rw [hwG 24 (by decide), l56]; exact L.r11
      · show word st1.data.dmem (fa m 56) = _
        rw [keepW hf1 (by rw [fa_nat hpre (by decide)]; omega) fun q h => by
          have := outLim (o := 88) (n := 8) (by decide) h
          rw [fa_nat hpre (by decide), hg]; rw [hr] at this; omega]
        exact L.w56
      · rw [hwG 88 (by decide), l120]; exact L.r8
      · rw [hwG 96 (by decide), l128]; exact L.rdx
      · rw [hwG 184 (by decide), l216]; exact L.rsi
      · rw [hwG 240 (by decide), l272]; exact L.rdi
      · rw [hwG 248 (by decide), l280]; exact L.r9
      · rw [hwG 640 (by decide), l672]; exact L.r10
    · rw [show fa m 6 = R0 m + BitVec.ofNat 64 38 from (r0_fa m 6).symm,
        byte_walk hm1 hwf (r := 0) (sz := 1424) rfl (by decide), l38, hn0]
      have hr8 : E.regs .r8 = BitVec.ofNat 64 0 := L.r8.trans hz
      simp only [Sym.eval, SBool.eval, hr8]
      decide
    · have hb : (st1.data.dmem.get? (fa m 176)).getD 0 = 0 := by
        have hM : Mapped st1.data.dmem (fa m 176) 8 := by
          rw [show fa m 176 = R0 m + BitVec.ofNat 64 208 from (r0_fa m 176).symm]
          exact (hR.1.of_kept hk1).shift (by decide)
        have := get?_of_word hM (i := 0) (by decide)
        rw [BitVec.add_zero] at this
        rw [this]
        show byteOf (word st1.data.dmem (G m + BitVec.ofNat 64 176)) 0 = 0
        rw [hwG 176 (by decide), l208]
        show byteOf (BitVec.ofNat 64 0) 0 = 0
        decide
      unfold daFr
      rw [ite_eq_left hb, daRoot_zero hn0]
  · -- a child at least: the root's search, to 81
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 56, 64), (0, 80, 88), (0, 112, 136),
        (0, 216, 224), (0, 272, 288), (0, 672, 680)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp1).trans ((eval_ptr rfl 32).trans (r0_g m))
    have hwG : ∀ o, o + 40 ≤ 1424 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym w56e.S1.mem 0 (o + 32) 8).eval E := fun o ho => by
      rw [show G m + BitVec.ofNat 64 o = R0 m + BitVec.ofNat 64 (o + 32) from (r0_fa m o).symm]
      exact hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg1]; rfl) rfl (by omega)
    have hlt : nCh m < 17 := Nat.lt_succ_of_le hn16
    have hn0 : 0 < nCh m := by
      have hr8 := L.r8
      unfold nCh
      leaf_only hc1 [hr8, andZ] [hn16]
    refine .done _ (.inl ⟨hpc1, body_r0 hpre hA.bd hf1 (by decide) hk1 hm1.df hsp1, pts_all hpre,
      by rw [nC_eq]; exact hn0,
      fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [reg_of hm1 ax1]; rfl
    · rw [reg_of hm1 r121]; rfl
    · rw [reg_of hm1 cx1]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r11) (BinOp.apply .mul .W64 (st.data.regs.get64 .r11)
        (BitVec.ofNat 64 4)) = _
      rw [L.r11, (shl5 _ hlt).2]
    · rw [reg_all hm1 k1 (q := .rdx) (by simp)]; exact L.rdx
    · rw [reg_all hm1 k1 (q := .r8) (by simp)]; exact L.r8
    · rw [reg_all hm1 k1 (q := .r15) (by simp)]; exact L.r15
    · intro p hp
      simp only [ws66, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · rw [hwG 48 (by decide), m80]; exact L.r14
      · rw [hwG 80 (by decide), m112]; exact L.r13
      · rw [hwG 24 (by decide), m56]; exact L.r11
      · show word st1.data.dmem (fa m 56) = _
        rw [keepW hf1 (by rw [fa_nat hpre (by decide)]; omega) fun q h => by
          have := outLim (o := 88) (n := 8) (by decide) h
          rw [fa_nat hpre (by decide), hg]; rw [hr] at this; omega]
        exact L.w56
      · rw [hwG 88 (by decide), m120]; exact L.r8
      · rw [hwG 96 (by decide), m128]; exact L.rdx
      · rw [hwG 184 (by decide), m216]; exact L.rsi
      · rw [hwG 240 (by decide), m272]; exact L.rdi
      · rw [hwG 248 (by decide), m280]; exact L.r9
      · rw [hwG 640 (by decide), m672]; exact L.r10

/-- **A point's length** (56). -/
theorem lenOk {D : Nat} : LenOk F k K Kc D := by
  intro hp _ m hpre i st hA
  have hle : i ≤ nCh m := by have := hA.inv.1; rwa [nC_eq] at this
  by_cases hi : i < nCh m
  · exact Eventually.mono (turn hp hpre hi hA) fun _ h => .inl h
  · have he : i = nCh m := by omega
    subst he
    exact Eventually.mono (exit hp hpre hA) fun _ h => .inr h

end

end X86.Pilot.NodeAggStepLen
