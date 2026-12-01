module

public import X86.Cfg.SimBoundaryEnd

/-!
# `boundary_blocks`, the blocks pairwise apart: the edges again

`SimBoundarySteps`' edges with the target `RetAp` (the contract with its four blocks pairwise apart), the same proofs:
no edge before the exit returns.
-/

namespace X86.Cfg.Boundary

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit
open X86.Code.F.Layout_boundary_blocks_9b0efd2c (code jumps)

@[expose] public section

section
variable [AllocModel] [XHostV] {k : Nat} {m : MachineData}

/-- `Post`'s body under its ghosts `G`. -/
def PostG (m m' : MachineData) (G : Nat → BitVec 64) : Prop :=
  (∀ r : Reg64, G r.idx = reg m r) ∧ G 17 = rspOf m - BitVec.ofNat 64 128 ∧ G 18 = aT ∧
    G 19 = cT ∧ flagF m G ∧ G 27 = 16 ∧
    (∀ q ∈ blocks, live m'.dmem (G q.1) = some q.2 ∧ Mapped m'.dmem (G q.1) q.2 ∧ NoWrap (G q.1) q.2 ∧
      Apart (G q.1) q.2 base size ∧ ∀ i < q.2, m.dmem.get? (G q.1 + BitVec.ofNat 64 i) = none) ∧
    (∀ w ∈ cX.words, ∀ i < w.n, m'.dmem.get? ((cX.env G m' 0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (cX.env G m' 0)) i)) ∧
    LiveKeep m m' ∧
    SameOutside m.dmem m'.dmem (fun a => InRange (outOf m) 24 a ∨ (∃ q ∈ blocks, InRange (G q.1) q.2 a) ∨
      InRange base size a ∨ InRange (W m) (stack + 328) a) ∧
    Saved m m'

/-- **The postcondition with the blocks apart**: `Post`, and its four blocks pairwise apart. -/
def PostAp (m m' : MachineData) : Prop :=
  ∃ G : Nat → BitVec 64, PostG m m' G ∧ blocks.Pairwise fun p q => Apart (G p.1) p.2 (G q.1) q.2

theorem post_iff {m m' : MachineData} : Post m m' ↔ ∃ G, PostG m m' G := Iff.rfl

theorem PostAp.post {m m' : MachineData} (h : PostAp m m') : Post m m' :=
  let ⟨G, hG, _⟩ := h
  ⟨G, hG⟩

omit [AllocModel] [XHostV] in
/-- Two distinct blocks are apart. -/
theorem PostAp.apart {G : Nat → BitVec 64}
    (h : blocks.Pairwise fun p q => Apart (G p.1) p.2 (G q.1) q.2) {p q : Nat × Nat} (hp : p ∈ blocks)
    (hq : q ∈ blocks) (hne : p ≠ q) : Apart (G p.1) p.2 (G q.1) q.2 := by
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  simp [blocks] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := h
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> (try dsimp only) <;>
    first | exact absurd rfl hne | assumption | exact Apart.symm (by assumption)

def RetAp (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostAp m st.data

abbrev NextAp (k : Nat) (m : MachineData) (j : Nat) (st' : MachineState) : Prop :=
  RetAp m st' ∨ ∃ j' g', AtB k m j' g' st' ∧ 8 - j' < 8 - j

theorem cut0Ap (hp : Placed code k) (hpre : Pre m) (hg : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtB k m 0 g st) : Eventually (stepX) (NextAp k m 0) st := by
  have hst : st.data = m := hA.p
  have hw := hpre.win
  have h4 : g 4 = reg m .rsi := hA.fixed.regs .rsi
  have hfr0 : (c0.regions g)[0]? = some (rspOf m - BitVec.ofNat 64 128, 136) := frame_reg hA rfl
  refine hA.walk hp w0 (by walk_ret) ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨2, _,
    hA.next (B := node 2) (P' := fact m 2) hm hpc ok04 (fresh2_none (by decide)) (fun q hq => by cases hq) ⟨?_, ?_⟩,
    by decide⟩), fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · intro q _
    rw [live_leaf hA hm (lim := fr) ww0.1 (by decide +kernel), hst]
  · have hc1 := hc.1
    change CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (g 4) (g 4)) (BitVec.ofNat 64 0) = true at hc1
    rw [pull_eval, h4] at hc1
    have hnp : ¬pull m := by simpa using hc1
    exact ⟨fun h => absurd h hnp, fun _ => ⟨(g'_of (A := node 0) (B := node 2) inf04.1).trans rfl,
      (g'_of (A := node 0) (B := node 2) inf04.2.1).trans rfl,
      (g'_of (A := node 0) (B := node 2) inf04.2.2.1).trans rfl,
      (g'_of (A := node 0) (B := node 2) inf04.2.2.2).trans rfl⟩⟩
  · have hc1 := hc.1
    change CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (g 4) (g 4)) (BitVec.ofNat 64 0) = false at hc1
    rw [pull_eval, h4] at hc1
    have hpl : pull m := by simpa using hc1
    have hfc : frameCall c0.toCut w0.S1 128 = true := fc0.1
    obtain ⟨hK, hKm, hKn, hKg, -⟩ := hA.win hw hm hfc (K := 104) (by omega)
    have hr := hA.rsp_call hm hfc
    obtain ⟨hWn, hFn⟩ := frame_nat hw
    have hsp := hw.sp
    have hal := hpre.al
    have hk1 := hm.kept hA.wf
    have hso := hm.sameOutside_within hA.wf (lim := fr) ww0.2.1
    have hnot : ∀ {x : BitVec 64} {n : Nat}, NoWrap x n → Apart x n (W m) (stack + 336) → ∀ i < n,
        ¬InLim (c0.envAt k g st.data) fr (x + BitVec.ofNat 64 i) := by
      intro x n hx hap i hi ⟨q, hq, b, sz, hb, h1, h2⟩
      simp only [fr, List.mem_singleton] at hq
      subst hq
      rw [show (c0.envAt k g st.data).regions = c0.regions g from rfl] at hb
      simp only at hb
      rw [hfr0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have := apart_frame hw hap
      unfold NoWrap at hx
      unfold Apart at this
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      simp only at h1 h2
      omega
    have hF1 : (GPow.F st1.data).toNat = (rspOf m).toNat - 128 - 104 := by
      unfold GPow.F
      rw [hr, toNat_below (by rw [hFn]; omega), hFn]
    have hsub : ∀ {x : BitVec 64} {n : Nat}, Apart x n (W m) (stack + 336) → Apart x n (GPow.F st1.data) 112 :=
      fun h => apart_sub h (by rw [hF1, hWn]; omega) (by rw [hF1, hWn]; omega)
    have htab : (∀ i < 65536, GPow.gLo st1.data i = GPow.gLo m i) ∧ (∀ i < 65536, GPow.gHi st1.data i = GPow.gHi m i) :=
      ⟨fun i hi => by
        unfold GPow.gLo
        rw [← hst]
        refine hso.word fun j hj => ?_
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hnot hpre.lNw hpre.lW (8 * i + j) (by omega),
      fun i hi => by
        unfold GPow.gHi
        rw [← hst]
        refine hso.word fun j hj => ?_
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hnot hpre.hNw hpre.hW (8 * i + j) (by omega)⟩
    have hgpre : GPow.Pre st1.data := ⟨hK, by rw [hr, hFn]; omega, hKm, hKn,
      hpre.lMap.of_kept (hst ▸ hA.kept.trans hk1), hpre.lNw, hpre.hMap.of_kept (hst ▸ hA.kept.trans hk1), hpre.hNw,
      fun i hi => by rw [hso _ (hnot hpre.mNw hpre.mW i (by simpa [GPow.mBytes] using hi)), hst]; exact hpre.mAt i hi,
      hpre.mNw, hsub hpre.lW, hsub hpre.hW, hsub hpre.mW, hpre.lh⟩
    refine (hA.call (B := node 1) (P' := fact m 1) hm hpc hg hgpre rfl ok0G fun st2 hq => ⟨effSaved hA hw hm hfc
      (K := 104) (by omega) hq.2.1 hq.2.2, fun c hc => (by cases hc), fresh2_none (by decide),
      fun q hq => (by cases hq), fun q _ => ?_, hpl, ?_⟩).mono fun st2 h => .inr ⟨1, _, h, by decide⟩
    · have h1 := live_leaf hA hm (lim := fr) ww0.2.1 (by decide +kernel) q
      rw [live_congr fun i hi => hq.2.1 _ (hKg.notIn0 hKn base_nw (by omega) hi), h1, hst]
    · show st2.data.regs.get64 .rax = stV m
      have h3 : g 3 = reg m .rdx := hA.fixed.regs .rdx
      have he : GPow.eOf st1.data = eFin m := by
        show (st1.data.regs.get64 .rdi).toNat % 2 ^ 32 = eFin m
        rw [hm.regs .rdi _ rdi0]
        show (UnOp.apply .not .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (g 3))).toNat %
          2 ^ 32 = eFin m
        rw [h3]
        rfl
      rw [hq.1, GPowersTask.gpowM_eq, GPowersTask.gpowE_congr htab.1 htab.2 (e := GPow.eOf st1.data)
        (Nat.mod_lt _ (by decide)), he]
      unfold stV
      split
      · rfl
      · contradiction

theorem cut1Ap (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState} (hA : AtB k m 1 g st) :
    Eventually (stepX) (NextAp k m 1) st := by
  obtain ⟨hlk, hpl, h20⟩ := hA.p
  refine hA.walk hp wG (by walk_ret) ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inr ⟨2, _,
    hA.next (B := node 2) (P' := fact m 2) hm hpc okG4 (fresh2_none (by decide)) (fun q hq => (by cases hq))
      ⟨fun q hq => by rw [live_leaf hA hm (lim := fr) ww0.2.2.1 (by decide +kernel)]; exact hlk q hq,
        fun _ => ⟨(g'_of (A := node 1) (B := node 2) infG4.1).trans rfl,
          (g'_of (A := node 1) (B := node 2) infG4.2.1).trans rfl,
          (g'_of (A := node 1) (B := node 2) infG4.2.2.1).trans rfl,
          (g'_of (A := node 1) (B := node 2) infG4.2.2.2).trans h20⟩, fun h => absurd hpl h⟩, by decide⟩), trivial⟩

theorem cut2Ap (hp : Placed code k) (hpre : Pre m)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k m 2 g st) : Eventually (stepX) (NextAp k m 2) st := by
  obtain ⟨hlk, hff⟩ := hA.p
  refine hA.walk hp wC4 (by walk_ret) ⟨fun st1 ⟨hm, _, hpc⟩ => X86.Eventually.mono
    (hA.malloc (B := node 3) (P' := fact m 3) hpre.win (by decide) hm hpc hmal rfl ok4M shM.1 fun st2 hq => ?_)
    fun st2 h => .inr ⟨3, _, h, by decide⟩, trivial⟩
  obtain ⟨h0, hl, hk⟩ := mallocLive hA hm (lim := fr) ww0.2.2.2.1 (by decide +kernel) (rdi_of_shape shM.1)
    (by decide) (by decide) hq
  exact ⟨fun q hq => (hk q (kept_leaf hA hm hq)).trans (hlk q hq),
    flagF_congr (gC_var (by decide) (by decide) inf4M (by decide)) (gC_var (by decide) (by decide) inf4M (by decide))
      (gC_var (by decide) (by decide) inf4M (by decide)) (gC_var (by decide) (by decide) inf4M (by decide)) hff,
    by rw [gC_res]; exact h0, by rw [gC_res]; exact hl⟩

theorem cut4Ap (hp : Placed code k) (hpre : Pre m)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k m 4 g st) : Eventually (stepX) (NextAp k m 4) st := by
  obtain ⟨hlk, hff, h31, h27, h26⟩ := hA.p
  refine hA.walk hp wGA (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => X86.Eventually.mono
    (hA.malloc (B := node 5) (P' := fact m 5) hpre.win (by decide) hm hpc hmal rfl okGM shM.2.1 fun st2 hq => ?_)
    fun st2 h => .inr ⟨5, _, h, by decide⟩, trivial⟩
  · have h := hc.1
    change (!(CmpOp.apply .eq .W64 (g 31) (BitVec.ofNat 64 18446744073709551615))) = true at h
    rw [h31] at h
    exact absurd h (by decide)
  · obtain ⟨h0, hl, hk⟩ := mallocLive hA hm (lim := fr ++ [(4, 0, 512)]) ww0.2.2.2.2.2.1 (by decide +kernel)
      (rdi_of_shape shM.2.1) (by decide) (by decide) hq
    have v : ∀ j, [(Reg64.rax, 28)].find? (fun q => q.2 == j) = none → j ∈ gs →
        gC [] [(.rax, 28)] [] (node 4) (node 5) wGA.S1 ((node 4).envAt k g st.data) st2.data j = g j :=
      fun j h1 hj => gC_var h1 rfl infGM hj
    exact ⟨fun q hq => (hk q (kept_leaf hA hm hq)).trans (hlk q hq),
      flagF_congr (v 21 (by decide) (by decide)) (v 22 (by decide) (by decide)) (v 23 (by decide) (by decide))
        (v 24 (by decide) (by decide)) hff, (v 27 (by decide) (by decide)).trans h27,
      by rw [v 26 (by decide) (by decide)]; exact (hk _ (base_leaf hA hm (r := 4) rfl (by decide))).trans h26,
      by rw [gC_res]; exact h0, by rw [gC_res]; exact hl⟩

theorem cut5Ap (hp : Placed code k) (hpre : Pre m)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k m 5 g st) : Eventually (stepX) (NextAp k m 5) st := by
  obtain ⟨hlk, hff, h27, h26, h28⟩ := hA.p
  refine hA.walk hp wM2 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => (trapNull (c := node 5) (r := 5) rfl hc.1 h28.1).elim,
    fun st1 ⟨hm, _, hpc⟩ => X86.Eventually.mono
    (hA.malloc (B := node 6) (P' := fact m 6) hpre.win (by decide) hm hpc hmal rfl okM3 shM.2.2.1 fun st2 hq => ?_)
    fun st2 h => .inr ⟨6, _, h, by decide⟩, trivial⟩
  obtain ⟨h0, hl, hk⟩ := mallocLive hA hm (lim := fr) ww0.2.2.2.2.2.2.1 (by decide +kernel)
    (rdi_of_shape shM.2.2.1) (by decide) (by decide) hq
  have v : ∀ j, [(Reg64.rax, 29)].find? (fun q => q.2 == j) = none → j ∈ gs →
      gC [] [(.rax, 29)] [] (node 5) (node 6) wM2.S1 ((node 5).envAt k g st.data) st2.data j = g j :=
    fun j h1 hj => gC_var h1 rfl infM3 hj
  exact ⟨fun q hq => (hk q (kept_leaf hA hm hq)).trans (hlk q hq),
    flagF_congr (v 21 (by decide) (by decide)) (v 22 (by decide) (by decide)) (v 23 (by decide) (by decide))
      (v 24 (by decide) (by decide)) hff, (v 27 (by decide) (by decide)).trans h27,
    by rw [v 26 (by decide) (by decide)]; exact (hk _ (base_leaf hA hm (r := 4) rfl (by decide))).trans h26,
    ⟨by rw [v 28 (by decide) (by decide)]; exact h28.1,
      by rw [v 28 (by decide) (by decide)]; exact (hk _ (base_leaf hA hm (r := 5) rfl (by decide))).trans h28.2⟩,
    by rw [gC_res]; exact h0, by rw [gC_res]; exact hl⟩

theorem cut6Ap (hp : Placed code k) (hpre : Pre m)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k m 6 g st) : Eventually (stepX) (NextAp k m 6) st := by
  obtain ⟨hlk, hff, h27, h26, h28, h29⟩ := hA.p
  refine hA.walk hp wM3 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => (trapNull (c := node 6) (r := 6) rfl hc.1 h29.1).elim,
    fun st1 ⟨hm, _, hpc⟩ => X86.Eventually.mono
    (hA.malloc (B := node 7) (P' := fact m 7) hpre.win (by decide) hm hpc hmal rfl okM4 shM.2.2.2 fun st2 hq => ?_)
    fun st2 h => .inr ⟨7, _, h, by decide⟩, trivial⟩
  obtain ⟨h0, hl, hk⟩ := mallocLive hA hm (lim := fr ++ [(6, 0, 96)]) ww0.2.2.2.2.2.2.2.1 (by decide +kernel)
    (rdi_of_shape shM.2.2.2) (by decide) (by decide) hq
  have v : ∀ j, [(Reg64.rax, 30)].find? (fun q => q.2 == j) = none → j ∈ gs →
      gC [] [(.rax, 30)] [] (node 6) (node 7) wM3.S1 ((node 6).envAt k g st.data) st2.data j = g j :=
    fun j h1 hj => gC_var h1 rfl infM4 hj
  exact ⟨fun q hq => (hk q (kept_leaf hA hm hq)).trans (hlk q hq),
    flagF_congr (v 21 (by decide) (by decide)) (v 22 (by decide) (by decide)) (v 23 (by decide) (by decide))
      (v 24 (by decide) (by decide)) hff, (v 27 (by decide) (by decide)).trans h27,
    by rw [v 26 (by decide) (by decide)]; exact (hk _ (base_leaf hA hm (r := 4) rfl (by decide))).trans h26,
    ⟨by rw [v 28 (by decide) (by decide)]; exact h28.1,
      by rw [v 28 (by decide) (by decide)]; exact (hk _ (base_leaf hA hm (r := 5) rfl (by decide))).trans h28.2⟩,
    ⟨by rw [v 29 (by decide) (by decide)]; exact h29.1,
      by rw [v 29 (by decide) (by decide)]; exact (hk _ (base_leaf hA hm (r := 6) rfl (by decide))).trans h29.2⟩,
    by rw [gC_res]; exact h0, by rw [gC_res]; exact hl⟩

end

end

end X86.Cfg.Boundary
