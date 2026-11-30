module

public import X86.Pilot.NodeAggPlan16
import all X86.Pilot.NodeAggWalksPlan3
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: 551 to 564, `Plan2bOk`

Walk `wQ551` (null refuted): the statements' vector `{n, block, 0}` at 192, the count left plus one at 16, the first
child's root's address at 40, to 564 (`L564` at child 0). `plan2bOk`: 474 to `Mid`.
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
/-- `VSep` before the first child, from the two blocks' apartness with `MK`'s, the sums' vector empty. -/
theorem vsep_init {d : DataMem} {L P S : BitVec 64} (hc : capAt d (fa m 280) = 0)
    (h : ∀ r ∈ mkBlks m d L P S, Sep [(ptrAt d (fa m 192), 32 * nCh m), (ptrAt d (fa m 256), 80 * nCh m), r]) :
    VSep m d L P S 0 := by
  have hs : (blkR d (fa m 280) 16).2 = 0 := by simp [blkR, blkAt, hc]
  have hr0 : (S, if nRs m = 0 then 0 else 64 * nRs m) ∈ mkBlks m d L P S := List.mem_cons_self ..
  have hab := (List.pairwise_cons.mp (h _ hr0)).1 (ptrAt d (fa m 256), 80 * nCh m) (by simp)
  refine ⟨?_, fun r hr b hb => ?_⟩
  · simp only [List.nil_append, vsBlks, List.range_zero, List.map_nil]
    refine .cons (fun x hx => ?_) (.cons (fun x hx => ?_) (List.pairwise_singleton _ _))
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hab
      · rw [List.mem_singleton.mp hx]; exact fun _ h0 => absurd hs h0
    · rw [List.mem_singleton.mp hx]; exact fun _ h0 => absurd hs h0
  · have p1 := List.pairwise_cons.mp (h r hr)
    simp only [List.nil_append, vsBlks, List.range_zero, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact p1.1 r (by simp)
    · exact (List.pairwise_cons.mp p1.2).1 r (by simp)
    · exact fun h0 => absurd hs h0

/-- **From 551 to 564** (child 0 next). -/
theorem from551 (hp : Placed code k) (hpre : Pre K Kc F m) {st : MachineState} (hA : A551 F K m st)
    (hpc : st.pc = Host.addrOf (k + 551)) : Eventually stepX (Mid F k K m) st := by
  have hB := hA.bd
  have M0 := hA.km
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hn16 := nch_le hpre
  have hwf := envB (k := k) hpre hB 551
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hm : Match (EB k m st 551) B474 st.data := by match_with using [B474] [hrsp] [hr, hal, h1, h2]
  have ld := ldB (k := k) hpre hB 551
  have x88 : word st.data.dmem (fa m 88) = reg m .rcx :=
    M0.ws (88, _) (by (iterate 3 apply List.Mem.tail); exact .head _)
  have x96 : word st.data.dmem (fa m 96) = chP m :=
    M0.ws (96, _) (by (iterate 4 apply List.Mem.tail); exact .head _)
  have hp0 : (st.data.regs.get64 .rax).toNat ≠ 0 := fun h => hA.blk.nz (BitVec.eq_of_toNat_eq h)
  ok_split wQ551_ok with k3 ax3 cx3 dx3 si3 bp3 sp3 r143 m48 m72 m224 m232 m240 ww3 rg3
  refine walk_then hp wQ551 hwf ?_ hpc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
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
  · exfalso
    have c : SBool.eval (EB k m st 551) (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)) =
      true := hc1.1
    have z : (0#64 : BitVec 64).toNat = 0 := rfl
    simp only [SBool.eval, Sym.eval] at c
    rw [andZ, eqN, z] at c
    exact hp0 (of_decide_eq_true c)
  · have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 48, 56), (0, 72, 80), (0, 224, 248)]) :=
      frR hm1 hwf ww3 (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_lim hpre hf1 (by decide)
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp3).trans ((eval_ptr rfl 32).trans (r0_g m))
    have hS : SafeG BadB m st.data.dmem (InLim m [(0, 48, 56), (0, 72, 80), (0, 224, 248)]) :=
      lim_safeG hpre fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;>
          exact ⟨by decide, by decide, fun x a b => .inr (by unfold BadB; dsimp only at a b; omega)⟩
    have wr : ∀ (o x : Nat) (s : Sym), x = o + 32 → o + 40 ≤ 1424 → loadSym wQ551.S1.mem 0 x 8 = s →
        word st1.data.dmem (fa m o) = s.eval (EB k m st 551) := fun o x s hx ho e => by
      rw [← r0_fa m o, ← hx, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg3]; rfl) rfl (by omega), e]
    have kw : ∀ o, o + 8 ≤ 1376 → (o + 8 ≤ 16 ∨ (24 ≤ o ∧ o + 8 ≤ 40) ∨ (48 ≤ o ∧ o + 8 ≤ 192) ∨ 216 ≤ o) →
        word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
      fun o ho h => wkeepL hpre hf1 ho fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> (dsimp only; omega)
    obtain ⟨MK1, E1⟩ := mkw_keep hpre badB_free M0 hB.ko hS hf1 hk1 fun q _ => hlv q
    have hP1 : ptrAt st1.data.dmem (fa m 192) = st.data.regs.get64 .rax := by
      unfold PushKit.ptrAt; rw [fa_add]; exact wr 200 232 _ rfl (by omega) m232
    have hP2 : ptrAt st1.data.dmem (fa m 256) = ptrAt st.data.dmem (fa m 256) := by
      unfold PushKit.ptrAt; rw [fa_add]; exact kw 264 (by omega) (by omega)
    have hv := vec0 (e := 16) ((kw 280 (by omega) (by omega)).trans hA.s0)
      (by rw [fa_add]; exact (kw 296 (by omega) (by omega)).trans hA.s16)
    have hc0 : capAt st1.data.dmem (fa m 280) = 0 := by unfold capAt; rw [kw 280 (by omega) (by omega), hA.s0]; rfl
    refine .done _ (.inl ⟨hpc1, body_r0 hpre hB hf1 (by decide) hk1 hm1.df hsp1,
      by rw [nC_eq]; exact Nat.pos_of_ne_zero hA.hn,
      (reg_of hm1 si3).trans ((ld 96 128 rfl (by omega)).trans x96), (reg_of hm1 bp3).trans rfl,
      (reg_all hm1 k3 (q := .r12) (by simp)).trans hA.r12, (reg_of hm1 r143).trans rfl,
      (kw 8 (by omega) (by omega)).trans (hA.w8.trans ((kw 312 (by omega) (by omega)).symm.trans
        (add_ofNat_zero _).symm)), ?_, ?_, (kw 56 (by omega) (by omega)).trans (hA.w56.trans (by rw [Nat.sub_zero])),
      MK1, ⟨⟨?_, ?_, fun _ => by rw [hP1]; exact blk_keep hA.blk hk1 (hlv _),
      fun j hj => absurd hj (Nat.not_lt_zero _), ?_, ?_,
      fun _ => by rw [hP2]; exact blk_keep hA.cblk hk1 (hlv _), (kw 72 (by omega) (by omega)).trans
        (hA.w72.trans hP2.symm), fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩, hv.1, by unfold vecV elV; rw [hv.2]; rfl,
      fun j hj => absurd hj (by simp [blkR, blkAt, hc0]),
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩, vsep_init hc0 fun r hr => ?_⟩)
    · rw [wr 16 48 _ rfl (by omega) m48, Nat.sub_zero]
      simp only [Sym.eval]
      rw [ld 16 48 rfl (by omega), hA.w16, rcx_eq, addN]
    · rw [wr 40 72 _ rfl (by omega) m72, show 160 * 0 + 48 = 48 from rfl]
      simp only [Sym.eval]
      rw [ld 96 128 rfl (by omega), x96, addBB]
    · unfold capAt; rw [wr 192 224 _ rfl (by omega) m224]; simp only [Sym.eval]; rw [ld 88 120 rfl (by omega), x88]
      rfl
    · unfold lenAt; rw [fa_add, wr 208 240 _ rfl (by omega) m240]; rfl
    · unfold capAt; rw [kw 256 (by omega) (by omega), hA.c0]; exact lt64 (by omega)
    · unfold lenAt; rw [fa_add, kw 272 (by omega) (by omega), hA.c16]; rfl
    · rw [E1] at hr
      rw [hP1, hP2]
      exact hA.sep r hr

/-- **The vectors** (474 to `Mid`). -/
theorem plan2bOk : Plan2bOk F k K Kc D := fun hp hc _ hpre _ hA =>
  from474 hp hc hpre hA fun _ hpc1 h1 => from544 hp hc hpre h1 hpc1 fun _ hpc2 h2 => from551 hp hpre h2 hpc2

end

end X86.Pilot.NodeAggPlan
