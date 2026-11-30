module

public import X86.Pilot.NodeAggPlan14
import all X86.Pilot.NodeAggWalksPlan3
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: 474 to 544

Walk `wQ474`: with no child (byte 6 zero) to 544, the vectors at 256 and 280 `{0, 8, 0}`; with a child,
`__rust_alloc(80 n, 8)` (`after_ra`), then walk `wQ487` (null refuted) to 544, the deferred claims' vector
`{2 n, block, 0}` at 256. Both reach `A544`.
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

theorem lim256_safe (hpre : Pre K Kc F m) {d : DataMem} : SafeG BadB m d (InLim m [(0, 288, 336)]) :=
  lim_safeG hpre fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨by decide, by decide, fun x a b => .inr (by unfold BadB; dsimp only at a b; omega)⟩

theorem lim24_safe (hpre : Pre K Kc F m) {d : DataMem} : SafeG BadB m d (InLim m [(0, 24, 32)]) :=
  lim_safeG hpre fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨by decide, by decide, fun x a b => .inl (by dsimp only at a b; omega)⟩

/-- **From 474 to 544.** -/
theorem from474 (hp : Placed code k) (hc : Calls F Kc D) (hpre : Pre K Kc F m) {st : MachineState}
    (hA : At k K m 474 (IPlan2 F m) st) {Q : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 544) → A544 F K m st' → Eventually stepX Q st') :
    Eventually stepX Q st := by
  have hB := hA.bd
  have hL := hA.inv.2
  have hM3 := hL.mem.mp.mem
  have M0 := mk_of474 hL.mem
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hn16 := nch_le hpre
  have hwf := envB (k := k) hpre hB 487
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hm : Match (EB k m st 487) B474 st.data := by match_with using [B474] [hrsp] [hr, hal, h1, h2]
  have ld := ldB (k := k) hpre hB 487
  have w8 : word st.data.dmem (fa m 8) = word st.data.dmem (fa m 312) := hM3.ws (8, _) (.head _)
  have w16 : word st.data.dmem (fa m 16) = reg m .rcx :=
    hM3.ws (16, _) (by (iterate 1 apply List.Mem.tail); exact .head _)
  have w56 : word st.data.dmem (fa m 56) = BitVec.ofNat 64 (160 * nCh m) :=
    hM3.ws (56, _) (by (iterate 10 apply List.Mem.tail); exact .head _)
  have x24 : word st.data.dmem (fa m 24) = BitVec.ofNat 64 (32 * nCh m) := hM3.ws (24, _)
    (by (iterate 9 apply List.Mem.tail); exact .head _)
  have x32 : word st.data.dmem (fa m 32) = rxH m := M0.ws (32, _) (.head _)
  have x48 : word st.data.dmem (fa m 48) = rsH m := M0.ws (48, _) (by (iterate 1 apply List.Mem.tail); exact .head _)
  have x88 : word st.data.dmem (fa m 88) = reg m .rcx :=
    M0.ws (88, _) (by (iterate 3 apply List.Mem.tail); exact .head _)
  ok_split wQ474_ok with k0 ax0 bx0 cx0 dx0 sp0 r140 l288 l296 l304 l312 l320 l328 ww0 rg0 k1 bx1 cx1 si1 di1 sp1
    r141 r151 l24 ww1 rg1
  refine walk_then hp wQ474 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at hm1 hc1 hpc1
  · -- No child: to 544.
    have c : SBool.eval (EB k m st 487) (.cmp .eq .W8 (.load 0 38 1) (.lit 0)) = true := hc1.1
    rw [byte6 hpre hB M0] at c
    have hn : nCh m = 0 := of_decide_eq_true c
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 288, 336)]) :=
      frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_lim hpre hf1 (by decide)
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans (r0_g m))
    have wr : ∀ (o x : Nat) (s : Sym), x = o + 32 → o + 40 ≤ 1424 → loadSym wQ474.S0.mem 0 x 8 = s →
        word st1.data.dmem (fa m o) = s.eval (EB k m st 487) := fun o x s hx ho e => by
      rw [← r0_fa m o, ← hx, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg0]; rfl) rfl (by omega), e]
    have kw : ∀ o, o + 8 ≤ 1376 → (o + 40 ≤ 288 ∨ 336 ≤ o + 32) →
        word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
      fun o ho h => wkeepLim hpre hf1 (lo := 288) (hi := 336) (by decide) ho h
    obtain ⟨MK1, -⟩ := mkw_keep hpre badB_free M0 hB.ko (lim256_safe hpre) hf1 hk1 fun q _ => hlv q
    refine cont st1 hpc1 ⟨body_r0 hpre hB hf1 (by decide) hk1 hm1.df hsp1, ?_,
      (reg_of hm1 bx0).trans ((ld 32 64 rfl (by omega)).trans x32),
      (reg_of hm1 cx0).trans ((ld 88 120 rfl (by omega)).trans x88),
      (reg_all hm1 k0 (q := .r12) (by simp)).trans hL.r12,
      (reg_of hm1 r140).trans ((ld 48 80 rfl (by omega)).trans x48),
      (kw 8 (by omega) (by omega)).trans (w8.trans (kw 312 (by omega) (by omega)).symm),
      (kw 16 (by omega) (by omega)).trans w16, (kw 56 (by omega) (by omega)).trans w56,
      (kw 24 (by omega) (by omega)).trans x24, (wr 256 288 _ rfl (by omega) l288).trans (by rw [hn]; rfl),
      (wr 272 304 _ rfl (by omega) l304).trans rfl,
      (wr 280 312 _ rfl (by omega) l312).trans rfl, (wr 288 320 _ rfl (by omega) l320).trans rfl,
      (wr 296 328 _ rfl (by omega) l328).trans rfl, MK1, fun h => absurd hn h, fun _ _ h => absurd hn h⟩
    rw [reg_of hm1 ax0]
    unfold PushKit.ptrAt
    rw [fa_add]
    exact (wr 264 296 _ rfl (by omega) l296).symm
  · -- A child: `__rust_alloc(80 n, 8)`, then `wQ487`.
    have c : SBool.eval (EB k m st 487) (.cmp .eq .W8 (.load 0 38 1) (.lit 0)) = false := hc1.1
    rw [byte6 hpre hB M0] at c
    have hn : nCh m ≠ 0 := of_decide_eq_false c
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 24, 32)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_lim hpre hf1 (by decide)
    have hsp1 : rspOf st1.data = R0 m + BitVec.ofNat 64 24 := (reg_of hm1 sp1).trans (eval_ptr rfl 24)
    have kw1 : ∀ o, o + 8 ≤ 1376 → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
      fun o ho => wkeepLim hpre hf1 (lo := 24) (hi := 32) (by decide) ho (by omega)
    obtain ⟨MK1, -⟩ := mkw_keep hpre badB_free M0 hB.ko (lim24_safe hpre) hf1 hk1 fun q _ => hlv1 q
    have hr15 : st1.data.regs.get64 .r15 = reg m .rcx := (reg_of hm1 r151).trans ((ld 88 120 rfl (by omega)).trans x88)
    have hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 (80 * nCh m) := by
      rw [reg_of hm1 di1]
      simp only [Sym.eval]
      rw [ld 88 120 rfl (by omega), x88, rcx_eq]
      exact shl80 _ (by omega)
    refine after_ra hc hpre hB hpc1 (lim := [(0, 24, 32)]) (by decide) hf1 hk1 hm1.df hsp1 (N := 80 * nCh m)
      (by omega) (by omega) hdi ((reg_of hm1 si1).trans rfl) fun st2 hpc2 hR => ?_
    have hB2 := hR.bd
    have hwf2 := envB (k := k) hpre hB2 487
    have hrsp2 : st2.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB2.rsp.trans (r0_g m).symm
    have hm2 : Match (EB k m st2 487) B474 st2.data := by match_with using [B474] [hrsp2] [hr, hal, h1, h2]
    have hk12 : Kept m.dmem st1.data.dmem := hB.ko.trans hk1
    obtain ⟨MK2, E2⟩ := mkw_keep hpre badB_free MK1 hk12 (ra_safe hpre hsp1 hR.fr1 BadB) hR.f hR.sv.2.1 hR.lv
    have kw2 : ∀ o, o + 8 ≤ 1376 → word st2.data.dmem (fa m o) = word st1.data.dmem (fa m o) :=
      fun o ho => wkeepRA hpre hR hsp1 hk12 ho
    have hp0 : (st2.data.regs.get64 .rax).toNat ≠ 0 := fun h => hR.blk.nz (BitVec.eq_of_toNat_eq h)
    have hcs := hR.sv.1
    ok_split wQ487_ok with k3 cx3 dx3 sp3 m288 m296 m304 m312 m320 m328 ww3 rg3
    refine walk_then hp wQ487 hwf2 ?_ hpc2 hm2 ?_
    · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
      all_goals first | exact trivial | with_reducible rfl | rfl
    simp only [AllOf, and_true]
    repeat' apply And.intro
    all_goals
      intro st3 hl
      have hm3 := hl.1
      have hc3 := hl.2.1
      have hpc3 := hl.2.2
      clear hl
      dsimp -failIfUnchanged only at hm3 hc3 hpc3
    · exfalso
      have c3 : SBool.eval (EB k m st2 487) (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)) =
        true := hc3.1
      have z : (0#64 : BitVec 64).toNat = 0 := rfl
      simp only [SBool.eval, Sym.eval] at c3
      rw [andZ, eqN, z] at c3
      exact hp0 (of_decide_eq_true c3)
    · have hf3 : SameOutside st2.data.dmem st3.data.dmem (InLim m [(0, 288, 336)]) :=
        frR hm3 hwf2 ww3 (r := 0) rfl (by decide)
      have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf2
      have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_lim hpre hf3 (by decide)
      have hsp3 : rspOf st3.data = G m := (reg_of hm3 sp3).trans ((eval_ptr rfl 32).trans (r0_g m))
      have wr : ∀ (o x : Nat) (s : Sym), x = o + 32 → o + 40 ≤ 1424 → loadSym wQ487.S1.mem 0 x 8 = s →
          word st3.data.dmem (fa m o) = s.eval (EB k m st2 487) := fun o x s hx ho e => by
        rw [← r0_fa m o, ← hx, hm3.word hwf2 (r := 0) (sz' := 1424) (by rw [rg3]; rfl) rfl (by omega), e]
      have kw : ∀ o, o + 8 ≤ 1376 → (o + 40 ≤ 288 ∨ 336 ≤ o + 32) →
          word st3.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho h =>
        (wkeepLim hpre hf3 (lo := 288) (hi := 336) (by decide) ho h).trans ((kw2 o ho).trans (kw1 o ho))
      obtain ⟨MK3, E3⟩ := mkw_keep hpre badB_free MK2 hB2.ko (lim256_safe hpre) hf3 hk3 fun q _ => hlv3 q
      have hax : st3.data.regs.get64 .rax = st2.data.regs.get64 .rax := reg_all hm3 k3 (q := .rax) (by simp)
      have hP : ptrAt st3.data.dmem (fa m 256) = st2.data.regs.get64 .rax := by
        unfold PushKit.ptrAt; rw [fa_add]; exact wr 264 296 _ rfl (by omega) m296
      have h2r15 : st2.data.regs.get64 .r15 = BitVec.ofNat 64 (nCh m) := (hcs .r15 rfl).trans (hr15.trans (rcx_eq m))
      refine cont st3 hpc3 ⟨body_r0 hpre hB2 hf3 (by decide) hk3 hm3.df hsp3, hax.trans hP.symm,
        (reg_all hm3 k3 (q := .rbx) (by simp)).trans ((hcs .rbx rfl).trans ((reg_of hm1 bx1).trans
          ((ld 32 64 rfl (by omega)).trans x32))),
        (reg_of hm3 cx3).trans ((hcs .r15 rfl).trans hr15),
        (reg_all hm3 k3 (q := .r12) (by simp)).trans ((hcs .r12 rfl).trans
          ((reg_all hm1 k1 (q := .r12) (by simp)).trans hL.r12)),
        (reg_all hm3 k3 (q := .r14) (by simp)).trans ((hcs .r14 rfl).trans ((reg_of hm1 r141).trans
          ((ld 48 80 rfl (by omega)).trans x48))),
        (kw 8 (by omega) (by omega)).trans (w8.trans (kw 312 (by omega) (by omega)).symm),
        (kw 16 (by omega) (by omega)).trans w16, (kw 56 (by omega) (by omega)).trans w56,
        (kw 24 (by omega) (by omega)).trans x24, ?_,
        (wr 272 304 _ rfl (by omega) m304).trans rfl, (wr 280 312 _ rfl (by omega) m312).trans rfl,
        (wr 288 320 _ rfl (by omega) m320).trans rfl, (wr 296 328 _ rfl (by omega) m328).trans rfl, MK3,
        fun _ => by rw [hP]; exact blk_keep hR.blk hk3 (hlv3 _), ?_⟩
      · rw [wr 256 288 _ rfl (by omega) m288]
        simp only [Sym.eval]
        rw [show (EB k m st2 487).regs .r15 = BitVec.ofNat 64 (nCh m) from h2r15, addN]
        congr 1
        omega
      · rw [E3, E2, hP]
        exact fun r hr _ h0 => mk_apart MK1 hR.fr1 hR.blk.nw r hr (by omega) h0

end

end X86.Pilot.NodeAggPlan
