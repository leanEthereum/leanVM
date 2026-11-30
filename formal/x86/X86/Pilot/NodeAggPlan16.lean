module

public import X86.Pilot.NodeAggPlan15
import all X86.Pilot.NodeAggWalksPlan3
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: 544 to 691 or 551

Walk `wQ544`: with no child (byte 6 zero) the statements' vector `{0, 8, 0}` at 192, the deferred claims' block at
72, to 691 (`L691`); with a child, the block at 72 and `__rust_alloc(32 n, 8)`, back at 551 (`A551`: the statements'
block fresh, apart from the deferred claims' and `MK`'s).
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

theorem addBB (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- Three ranges pairwise apart. -/
theorem sep3 {a b r : BitVec 64 × Nat} (hab : a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2)
    (har : a.2 ≠ 0 → r.2 ≠ 0 → Apart a.1 a.2 r.1 r.2) (hbr : b.2 ≠ 0 → r.2 ≠ 0 → Apart b.1 b.2 r.1 r.2) :
    Sep [a, b, r] := by
  refine List.Pairwise.cons (fun x hx => ?_) (List.Pairwise.cons (fun x hx => ?_) (List.pairwise_singleton _ _))
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hab
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact har
      · simp at hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hbr
    · simp at hx

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

omit [XHost] in
/-- An empty vector `{0, _, 0}`. -/
theorem vec0 {d : DataMem} {v : BitVec 64} {e : Nat} (h0 : word d v = 0) (h16 : word d (v + BitVec.ofNat 64 16) = 0) :
    VecAt d v e ∧ lenAt d v = 0 := by
  have hc : capAt d v = 0 := by unfold capAt; rw [h0]; rfl
  have hl : lenAt d v = 0 := by unfold lenAt; rw [h16]; rfl
  exact ⟨⟨by omega, by rw [hc]; omega, fun h => absurd hc h⟩, hl⟩

/-- A frame word outside each of a walk's written ranges, kept. -/
theorem wkeepL (hpre : Pre K Kc F m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (InLim m lim)) {o : Nat} (ho : o + 8 ≤ 1376)
    (hout : ∀ p ∈ lim, o + 40 ≤ p.2.1 ∨ p.2.2 ≤ o + 32) : word d' (fa m o) = word d (fa m o) :=
  hf.word fun i hi ⟨p, hp, a, b⟩ => by
    obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
    rw [fa_add, fa_nat hpre (by omega)] at a b
    have := hout p hp
    omega

/-- **Back from `__rust_alloc(32 n, 8)` at 551**: the statements' block in RAX, fresh, apart from the deferred
claims' (256) and `MK`'s; `da_pick` in R12; the words at 8, 16, 56, 72 and the vectors at 256, 280; `MK`. -/
structure A551 (F : Fns) (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  bd : Body K m st
  hn : nCh m ≠ 0
  blk : Blk m st.data.dmem (st.data.regs.get64 .rax) (32 * nCh m)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  w8 : word st.data.dmem (fa m 8) = word st.data.dmem (fa m 312)
  w16 : word st.data.dmem (fa m 16) = reg m .rcx
  w56 : word st.data.dmem (fa m 56) = BitVec.ofNat 64 (160 * nCh m)
  w72 : word st.data.dmem (fa m 72) = ptrAt st.data.dmem (fa m 256)
  c0 : word st.data.dmem (fa m 256) = BitVec.ofNat 64 (2 * nCh m)
  c16 : word st.data.dmem (fa m 272) = 0
  s0 : word st.data.dmem (fa m 280) = 0
  s16 : word st.data.dmem (fa m 296) = 0
  km : MK F m st.data.dmem (word st.data.dmem (fa m 312)) (word st.data.dmem (fa m 560))
    (word st.data.dmem (fa m 104))
  cblk : Blk m st.data.dmem (ptrAt st.data.dmem (fa m 256)) (80 * nCh m)
  sep : ∀ r ∈ mkBlks m st.data.dmem (word st.data.dmem (fa m 312)) (word st.data.dmem (fa m 560))
    (word st.data.dmem (fa m 104)),
    Sep [(st.data.regs.get64 .rax, 32 * nCh m), (ptrAt st.data.dmem (fa m 256), 80 * nCh m), r]

/-- **From 544**: no child to 691; a child to the statements' block (551). -/
theorem from544 (hp : Placed code k) (hc : Calls F Kc D) (hpre : Pre K Kc F m) {st : MachineState}
    (hA : A544 F K m st) (hpc : st.pc = Host.addrOf (k + 544))
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 551) → A551 F K m st2 →
      Eventually stepX (Mid F k K m) st2) :
    Eventually stepX (Mid F k K m) st := by
  have hB := hA.bd
  have M0 := hA.km
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hn16 := nch_le hpre
  have hwf := envB (k := k) hpre hB 551
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hm : Match (EB k m st 551) B474 st.data := by match_with using [B474] [hrsp] [hr, hal, h1, h2]
  have ld := ldB (k := k) hpre hB 551
  have x24 : word st.data.dmem (fa m 24) = BitVec.ofNat 64 (32 * nCh m) := hA.w24
  have x96 : word st.data.dmem (fa m 96) = chP m :=
    M0.ws (96, _) (by (iterate 4 apply List.Mem.tail); exact .head _)
  ok_split wQ544_ok with k0 ax0 si0 sp0 l96 l104 l200 l224 l232 l240 ww0 rg0 k1 si1 di1 sp1 l24 n104 ww1 rg1
  refine walk_then hp wQ544 hwf ?_ hpc hm ?_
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
  · -- No child: to 691.
    have c : SBool.eval (EB k m st 551) (.cmp .eq .W8 (.load 0 38 1) (.lit 0)) = true := hc1.1
    rw [byte6 hpre hB M0] at c
    have hn : nCh m = 0 := of_decide_eq_true c
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 96, 112), (0, 200, 208), (0, 224, 248)]) :=
      frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_lim hpre hf1 (by decide)
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans (r0_g m))
    have hS : SafeG BadB m st.data.dmem (InLim m [(0, 96, 112), (0, 200, 208), (0, 224, 248)]) :=
      lim_safeG hpre fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;>
          exact ⟨by decide, by decide, fun x a b => .inr (by unfold BadB; dsimp only at a b; omega)⟩
    have wr : ∀ (o x : Nat) (s : Sym), x = o + 32 → o + 40 ≤ 1424 → loadSym wQ544.S0.mem 0 x 8 = s →
        word st1.data.dmem (fa m o) = s.eval (EB k m st 551) := fun o x s hx ho e => by
      rw [← r0_fa m o, ← hx, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg0]; rfl) rfl (by omega), e]
    have kw : ∀ o, o + 8 ≤ 1376 → 216 ≤ o → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
      fun o ho h => wkeepLim hpre hf1 (lo := 96) (hi := 248) (by decide) ho (.inr (by omega))
    obtain ⟨MK1, -⟩ := mkw_keep hpre badB_free M0 hB.ko hS hf1 hk1 fun q _ => hlv q
    have hv := vec0 (e := 16) ((kw 280 (by omega) (by omega)).trans hA.s0)
      (by rw [fa_add]; exact (kw 296 (by omega) (by omega)).trans hA.s16)
    have hP : ptrAt st1.data.dmem (fa m 256) = ptrAt st.data.dmem (fa m 256) := by
      unfold PushKit.ptrAt; rw [fa_add]; exact kw 264 (by omega) (by omega)
    have hc0 : capAt st1.data.dmem (fa m 280) = 0 := by unfold capAt; rw [kw 280 (by omega) (by omega), hA.s0]; rfl
    refine .done _ (.inr ⟨(nC_eq m).trans hn, hpc1, body_r0 hpre hB hf1 (by decide) hk1 hm1.df hsp1,
      (reg_all hm1 k0 (q := .rbx) (by simp)).trans hA.rbx, (reg_all hm1 k0 (q := .rcx) (by simp)).trans hA.rcx,
      (reg_of hm1 si0).trans ((ld 96 128 rfl (by omega)).trans x96),
      (reg_all hm1 k0 (q := .r12) (by simp)).trans hA.r12, (reg_all hm1 k0 (q := .r14) (by simp)).trans hA.r14,
      (wr 64 96 _ rfl (by omega) l96).trans (by rw [hn]; rfl), MK1, ⟨⟨?_, ?_, fun h => absurd hn h,
      fun j hj => absurd hj (by omega), ?_, ?_, fun h => absurd hn h,
      (wr 72 104 _ rfl (by omega) l104).trans (hA.rax.trans hP.symm), fun j hj => absurd hj (by omega),
      fun j hj => absurd hj (by omega)⟩, hv.1, by unfold vecV elV; rw [hv.2, hn]; rfl,
      fun j hj => absurd hj (by simp [blkR, blkAt, hc0]),
      fun j hj => absurd hj (by rw [hn]; exact Nat.not_lt_zero _)⟩, by rw [hn]; exact vsep_zero hn hc0⟩)
    · unfold capAt; rw [wr 192 224 _ rfl (by omega) l224, hn]; rfl
    · unfold lenAt; rw [fa_add, wr 208 240 _ rfl (by omega) l240, hn]; rfl
    · unfold capAt; rw [kw 256 (by omega) (by omega), hA.c0, hn]; rfl
    · unfold lenAt; rw [fa_add, kw 272 (by omega) (by omega), hA.c16, hn]; rfl
  · -- A child: `__rust_alloc(32 n, 8)`.
    have c : SBool.eval (EB k m st 551) (.cmp .eq .W8 (.load 0 38 1) (.lit 0)) = false := hc1.1
    rw [byte6 hpre hB M0] at c
    have hn : nCh m ≠ 0 := of_decide_eq_false c
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 24, 32), (0, 104, 112)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_lim hpre hf1 (by decide)
    have hsp1 : rspOf st1.data = R0 m + BitVec.ofNat 64 24 := (reg_of hm1 sp1).trans (eval_ptr rfl 24)
    have hS : SafeG BadB m st.data.dmem (InLim m [(0, 24, 32), (0, 104, 112)]) :=
      lim_safeG hpre fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨by decide, by decide, fun x a b => .inl (by dsimp only at a b; omega)⟩
        · exact ⟨by decide, by decide, fun x a b => .inr (by unfold BadB; dsimp only at a b; omega)⟩
    have kw1 : ∀ o, o + 8 ≤ 1376 → (o + 8 ≤ 72 ∨ 80 ≤ o) → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
      fun o ho h => wkeepL hpre hf1 ho fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> (dsimp only; omega)
    obtain ⟨MK1, E1⟩ := mkw_keep hpre badB_free M0 hB.ko hS hf1 hk1 fun q _ => hlv1 q
    have hk01 : Kept m.dmem st1.data.dmem := hB.ko.trans hk1
    have C1 : Blk m st1.data.dmem (ptrAt st.data.dmem (fa m 256)) (80 * nCh m) :=
      blk_keep (hA.cblk hn) hk1 (hlv1 _)
    have hP1 : ptrAt st1.data.dmem (fa m 256) = ptrAt st.data.dmem (fa m 256) := by
      unfold PushKit.ptrAt; rw [fa_add]; exact kw1 264 (by omega) (by omega)
    have wr1 : ∀ (o x : Nat) (s : Sym), x = o + 32 → o + 40 ≤ 1424 → loadSym wQ544.S1.mem 0 x 8 = s →
        word st1.data.dmem (fa m o) = s.eval (EB k m st 551) := fun o x s hx ho e => by
      rw [← r0_fa m o, ← hx, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg1]; rfl) rfl (by omega), e]
    have h72 : word st1.data.dmem (fa m 72) = ptrAt st.data.dmem (fa m 256) :=
      (wr1 72 104 _ rfl (by omega) n104).trans hA.rax
    refine after_ra hc hpre hB hpc1 (lim := [(0, 24, 32), (0, 104, 112)]) (by decide) hf1 hk1 hm1.df hsp1
      (N := 32 * nCh m) (by omega) (by omega) ((reg_of hm1 di1).trans ((ld 24 56 rfl (by omega)).trans x24))
      ((reg_of hm1 si1).trans rfl) fun st2 hpc2 hR => cont st2 hpc2 ?_
    obtain ⟨MK2, E2⟩ := mkw_keep hpre badB_free MK1 hk01 (ra_safe hpre hsp1 hR.fr1 BadB) hR.f hR.sv.2.1 hR.lv
    have kw : ∀ o, o + 8 ≤ 1376 → (o + 8 ≤ 72 ∨ 80 ≤ o) → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
      fun o ho h => (wkeepRA hpre hR hsp1 hk01 ho).trans (kw1 o ho h)
    have hP : ptrAt st2.data.dmem (fa m 256) = ptrAt st.data.dmem (fa m 256) := by
      unfold PushKit.ptrAt; rw [fa_add]; exact kw 264 (by omega) (by omega)
    have C2 : Blk m st2.data.dmem (ptrAt st.data.dmem (fa m 256)) (80 * nCh m) :=
      blk_keep C1 hR.sv.2.1 (hR.lv _ (blk_some C1 (by omega)))
    have hcs := hR.sv.1
    refine ⟨hR.bd, hn, hR.blk, (hcs .r12 rfl).trans ((reg_all hm1 k1 (q := .r12) (by simp)).trans hA.r12),
      (kw 8 (by omega) (by omega)).trans (hA.w8.trans (kw 312 (by omega) (by omega)).symm),
      (kw 16 (by omega) (by omega)).trans hA.w16, (kw 56 (by omega) (by omega)).trans hA.w56,
      ((wkeepRA hpre hR hsp1 hk01 (by omega)).trans h72).trans hP.symm,
      (kw 256 (by omega) (by omega)).trans hA.c0, (kw 272 (by omega) (by omega)).trans hA.c16,
      (kw 280 (by omega) (by omega)).trans hA.s0, (kw 296 (by omega) (by omega)).trans hA.s16, MK2,
      by rw [hP]; exact C2, fun r hr => ?_⟩
    rw [E2] at hr
    have hr0 : r ∈ mkBlks m st.data.dmem (word st.data.dmem (fa m 312)) (word st.data.dmem (fa m 560))
        (word st.data.dmem (fa m 104)) := by rw [← E1]; exact hr
    rw [hP]
    exact sep3 (fun a b => apart_fresh hR.fr1 C1.map hR.blk.nw (Nat.pos_of_ne_zero a) (Nat.pos_of_ne_zero b))
      (fun a b => mk_apart MK1 hR.fr1 hR.blk.nw r hr a b) (fun _ b => hA.csep r hr0 hn b)

end

end X86.Pilot.NodeAggPlan
