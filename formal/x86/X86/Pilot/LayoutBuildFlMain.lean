module

public import X86.Pilot.LayoutBuildFlStep

/-!
# `cpu::layout::build`: `FillOk`

`fillOk`: from `AtC tw`, `wK0` to the fill's dispatch (the other four leaves refuted: at the slice's end the head
cursor is null and the tail cursor the end), `dispatch`'s contract over `flF` (`flPre`), and back at 529 the turn's
`TS` with the table's columns written (`TS.keepQP`, `flCols`), the tasks' vector's words kept.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildKWalks X86.Cfg
open X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.Pilot.DispatchAllocRg
open X86.Code.F.Layout_build (code jumps)
open X86.End (stackWin dispatchLabel)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The fill's dispatch** (449 to 529), given `dispatch`'s contract for allocating families keeping `RegInv`, the
fill's tasks' contract and `New_call_10`'s label below `2^32`. -/
theorem fillOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) (hdA : ADispatchSpecRg D)
    (hft : FillTasks D TP V) (hlab : (Labels.label X86.Code.F.New_call_10.sym).toBitVec.toNat < 2 ^ 32) :
    FillOk D TP V k := by
  intro m B t Pd pcap T vp st h hA
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have t6 := hT.t6
  obtain ⟨tsum, etb, etw, sse, sew, tws, stw⟩ := lcol_fin ⟨t, t6⟩
  dsimp only at tsum etb etw sse sew tws stw
  have hW := fun x (hx : x < 158) => (wpN h hT.bd (x := x) hx).1
  obtain ⟨-, w1, wnw⟩ := wpN h hT.bd (x := 0) (by decide)
  let E := Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 529)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match E SK0 st.data := by match_with using [SK0] [hrsp] []
  have l80 : E.load 0 80 8 = B.Wp + BitVec.ofNat 64 (16 * (tbase t + twid t)) := by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by decide), show 80 = 72 + 8 from rfl, ← f_b0]
    exact hT.fw (72, _) (by simp)
  have hrdx : st.data.regs.get64 .rdx = 0#64 := hA.rdx.trans (hd_zero (by omega))
  have hrcx : st.data.regs.get64 .rcx = B.Wp + BitVec.ofNat 64 (16 * (tbase t + skipS t)) := hA.rcx
  have hr14 : st.data.regs.get64 .r14 = B.Wp + BitVec.ofNat 64 (16 * (tbase t + twid t)) := by
    rw [show st.data.regs.get64 .r14 = rs B t (tw t) from hA.r14]
    unfold rs
    congr 2
    omega
  have rcx0 : B.Wp + BitVec.ofNat 64 (16 * (tbase t + skipS t)) ≠ 0#64 := fun e => by
    have := congrArg BitVec.toNat e
    rw [hW _ (by omega)] at this
    simp at this
    omega
  ok_split wK0_ok with a_cs a_k a_ax a_dx a_si a_di a_sp a_ra a_368 a_360 a_352 a_344 a_336 a_328 a_320 a_312
    a_304 a_296 a_288 a_280 a_272 a_ww a_rg b_k b_dx b_sp b_88 b_56 b_ww b_rg c_k c_sp c_56 c_88 c_ww c_rg
  walk_open hp wK0 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- The fill's dispatch.
    have hD := flD h hA hlab hm1 hwf
    have hP := flPre h hD hft
    have hT1 := hD.ts
    have hb1 := hT1.bd
    have hk1 : Kept m.dmem st1.data.dmem := hb1.cf.kept
    obtain ⟨-, -, wIn, wWin, wFr, -⟩ := dwinS h hD.rsp hk1 flS_le
    have offs : ∀ p ∈ ws m ++ (fws m B ++ LT m t Pd pcap ++ [(16, BitVec.ofNat 64 (nT m t))]),
        16 ≤ p.1 ∧ p.1 ≤ 744 := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact wsx_off p (List.mem_append_left _ hp)
      · rcases List.mem_append.mp hp with hp | hp
        · exact fwsLT_off p hp
        · rw [List.mem_singleton] at hp
          subst hp
          exact ⟨by show 16 ≤ 16; omega, by show 16 ≤ 744; omega⟩
    have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ [(16, BitVec.ofNat 64 (nT m t))]))
        st1.data := by
      refine ⟨fun p hp => (List.mem_append.mp hp).elim (hb1.cf.words p) fun hp => ?_, hb1.cf.df, hk1⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact hT1.fw p (List.mem_append_left _ hp)
      · rw [List.mem_singleton] at hp
        subst hp
        exact hT1.fw _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
    refine adispatchRg_step hdA (flF D m V B t) cfx hpc1 hP (fun p hp j hj hx => ?_)
      (fun p hp j hj => hk1 _ (frameByteR h (offs p hp) hj).1) fun st2 hpc2 hsp2 hpost _ hcf2 hcs => ?_
    · obtain ⟨hs, hg, -⟩ := frameByteR h (offs p hp) hj
      rcases hx with ho | hw | hr
      · rw [(fl_none h hb1 t6 ho).1] at hs
        exact absurd hs (by decide)
      · exact wFr p.1 j (offs p hp).1 (offs p hp).2 hj hw
      · exact hg hr
    -- Back at 529.
    obtain ⟨hj, hfr, hrk, hsv⟩ := hpost
    have hwin : ∀ p, DispatchKit.Win D (flF D m V B t) st1.data p → (m.dmem.get? p).isSome :=
      fun p hw => (wIn p (inMono hw (by show D + flS ≤ D + flS + 8; omega))).2.1
    have hX : QPX m B st1.data.dmem (AX D (flF D m V B t) st1.data) := fun a ha => by
      rcases ha with ho | hw | hr | hn
      · exact .inr (.inr (.inr (fl_none h hb1 t6 ho).2.2))
      · exact .inl (hwin a hw)
      · exact .inr (.inl hr)
      · exact .inr (.inr (.inl hn))
    have mNone : ∀ a, st1.data.dmem.get? a = none → m.dmem.get? a = none := fun a hn => by
      rcases hq : m.dmem.get? a with _ | x
      · rfl
      · have := hk1 a (by rw [hq]; rfl)
        rw [hn] at this
        exact absurd this (by decide)
    have kp : Keep D m st2.data.dmem := ⟨(hb1.kp.fr.trans hfr).mono fun a ha => ha.elim id fun hx => by
        rcases hx with ho | hw | hr | hn
        · exact .inr (.inr (fl_none h hb1 t6 ho).1)
        · exact .inl (wWin a hw)
        · exact .inr (.inl hr)
        · exact .inr (.inr (mNone a hn)), fun q hq => (hrk q (hk1 q hq)).trans (hb1.kp.lv q hq)⟩
    have ord : OrdAt t st2.data.dmem (F m) := hT1.ordAt.keep fun o ho => by
      have ho' : ∃ o' j, 16 ≤ o' ∧ o' ≤ 744 ∧ j < 8 ∧ o = o' + j := by
        rcases ho with rfl | ho | ho
        · exact ⟨120, 0, by decide, by decide, by decide, rfl⟩
        · exact ⟨128, o - 128, by decide, by decide, by omega, by omega⟩
        · exact ⟨152, o - 152, by decide, by decide, by omega, by omega⟩
      obtain ⟨o', j, h1, h2, hj8, rfl⟩ := ho'
      obtain ⟨hs, hg, -⟩ := frameByteR h ⟨h1, h2⟩ hj8
      rw [show F m + BitVec.ofNat 64 (o' + j) = F m + BitVec.ofNat 64 o' + BitVec.ofNat 64 j by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      refine hfr _ fun hx => ?_
      rcases hx with hx | hx | hx | hx
      · rw [(fl_none h hb1 t6 hx).1] at hs
        exact absurd hs (by decide)
      · exact wFr o' j h1 h2 hj8 hx
      · exact hg hx
      · have := hk1 _ hs
        rw [hx] at this
        exact absurd this (by decide)
    have hl : ∀ b ∈ B.list m ++ (Pd, 8 * pcap) :: ((T, 24 * nT m t) :: vecs vp (nT m t) (tw t)), b.2 ≠ 0 →
        live st2.data.dmem b.1 = live st1.data.dmem b.1 := fun b hb hn => by
      have bO : Own m st1.data.dmem b.1 b.2 := by
        rcases List.mem_append.mp hb with hb | hb
        · exact hb1.own b hb
        · exact hT1.xo b hb
      have := (bO.2 hn).2.2.1 0 (by omega)
      rw [BitVec.add_zero] at this
      exact hrk _ this
    have hT2 := TS.keepQP (L' := [(16, BitVec.ofNat 64 (nT m t))]) h hT1
      ⟨fun p hp => hcf2.words p (List.mem_append_left _ hp), hcf2.df, hcf2.kept⟩ hsv.2.1 hfr hX hl kp
      (fun p hp => hcf2.words p (List.mem_append_right _ hp)) ord (flCols h hb1 t6 hD.nn hT1.cols hj hfr hwin)
    -- The tasks' vector's words.
    have tO := hT1.xo (T, 24 * nT m t) (List.mem_cons_of_mem _ List.mem_cons_self)
    have qO := hb1.own' (p := B.Q) (n := 8 * qn m) (by simp [Bufs.list])
    have pO := hb1.own' (p := B.P) (n := 8 * B.Pc) (by simp [Bufs.list])
    have tq : 24 * nT m t ≠ 0 → 8 * qn m ≠ 0 → Apart T (24 * nT m t) B.Q (8 * qn m) := fun h1 h2 =>
      disj_idx hT1.xd (i := 7) (j := 1) (by simp [Bufs.list]) (by simp [Bufs.list]) (by decide) h1 h2
    have tp : 24 * nT m t ≠ 0 → 8 * B.Pc ≠ 0 → Apart T (24 * nT m t) B.P (8 * B.Pc) := fun h1 h2 =>
      disj_idx hT1.xd (i := 7) (j := 3) (by simp [Bufs.list]) (by simp [Bufs.list]) (by decide) h1 h2
    have tk := fun i (hi : 8 * i + 8 ≤ 24 * nT m t) => ownWordQP tO qO pO tq tp hfr hX hi
    have r12 : reg st2.data .r12 = T :=
      (hcs .r12 rfl).trans ((keepR' hm1 wK0_keeps (by simp)).trans hA.r12)
    have r13 : reg st2.data .r13 = layP m :=
      (hcs .r13 rfl).trans ((keepR' hm1 wK0_keeps (by simp)).trans hA.r13)
    refine .done _ ⟨hpc2, hsp2.trans (by rw [hD.rsp]; exact fB hN), r12, r13, hT2, fun i hi => ?_⟩
    obtain ⟨a1, a2, -⟩ := hD.tasks i hi
    have k0 := tk (3 * i) (by omega)
    have k1 := tk (3 * i + 1) (by omega)
    rw [show 8 * (3 * i) = 24 * i by omega] at k0
    rw [show 8 * (3 * i + 1) = 24 * i + 8 by omega] at k1
    exact ⟨k0.trans a1, k1.trans a2⟩
  · exfalso
    have c1 := cmpF (show CmpOp.apply .eq .W64 (st.data.regs.get64 .r14) (E.load 0 80 8) = false from hc1.1)
    rw [hr14, l80] at c1
    exact c1 rfl
  · exfalso
    have er := cmpT (show CmpOp.apply .eq .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rcx) = true
      from hc1.2.1)
    rw [hrdx, hrcx] at er
    exact rcx0 er.symm
  · exfalso
    have er := cmpT (show CmpOp.apply .eq .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rcx) = true
      from hc1.2.1)
    rw [hrdx, hrcx] at er
    exact rcx0 er.symm
  · exfalso
    have e0 := andF (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rdx)
      (st.data.regs.get64 .rdx)) (BitVec.ofNat 64 0) = false from hc1.2.1)
    exact e0 hrdx

end

end

end X86.Pilot.LayoutBuild
