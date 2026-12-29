module

public import ProverAsm.Bus.X64.LayoutTables.Counted.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Term.Alloc

/-!
# `counted`'s closure: the entry state

What `CountedClosurePre` gives, unpacked: the regions it has pairwise apart (`pre_disj`), the trees' blocks
(`pre_blk`), the frame context with the counter's tree as the region only `drop_glue` writes (`ctx`). Every
cut's regions are `rs0` and its label region `labsAt` (`Std`): the frame, the result (RDI), the closure (RSI),
the counter (RDX), `malloc`'s GOT slot; regions 1 to 4 are the function's to read (`Mine`), so a `Std` cut is a
`StdCut` with `N = 5` and the result (`W = [1]`) apart from the GOT slots (`std_cut`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Counted

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- The regions the function reads, from RDI, RSI, RDX. -/
abbrev rsA (m0 : MachineData) : List (BitVec 64 × Nat) := [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)]

/-- The precondition's regions: those, and the two slices. -/
abbrev rsP (m0 : MachineData) (p s : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) :=
  rsA m0 ++ [(p, 48), (s, 24 * n)]

/-- The trees' blocks: the prefix's, the suffix's, the counter's. -/
abbrev blks (tp ts : List (Option Node)) (tc : Option Node) : List (BitVec 64 × Nat) :=
  tp.flatMap formBlocks ++ ts.flatMap formBlocks ++ formBlocks tc

/-- **What the function may release of the entry's data memory**: the runtime's memory at the entry, and the
counter's tree's blocks, which `drop_glue` gives back. -/
def TRel (σ0 : RtState) (tc : Option Node) : BitVec 64 → Prop :=
  fun a => σ0.own a ∨ InRegions (formBlocks tc) a

/-- A `usize`'s bytes are data memory. -/
theorem usize_mapped {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : Mapped d a 8 :=
  fun i hi => by rw [bytes_of_usizeAt h i hi]; rfl

/-- Three words' bytes are data memory. -/
theorem mapped24 {d : DataMem} {a : BitVec 64} {x y z : Nat} (h0 : UsizeAt d a x) (h8 : UsizeAt d (off a 8) y)
    (h16 : UsizeAt d (off a 16) z) : Mapped d a 24 := fun i hi => by
  have e : ∀ o j, off a o + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (o + j) := fun o j => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rcases Nat.lt_or_ge i 8 with h | h
  · exact usize_mapped h0 i h
  rcases Nat.lt_or_ge i 16 with h' | h'
  · have := usize_mapped h8 (i - 8) (by omega)
    rwa [e, show 8 + (i - 8) = i by omega] at this
  · have := usize_mapped h16 (i - 16) (by omega)
    rwa [e, show 16 + (i - 16) = i by omega] at this

section
variable [Host] {rt : Runtime} {S H : Nat} {σ0 : RtState} {p s : BitVec 64} {pre suf : List FormRs}
  {tp ts : List (Option Node)} {fc : FormRs} {tc : Option Node} {m0 : MachineData}

theorem pre_rt (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) : RtPre rt S σ0 m0 := h.1

/-- The pairwise apart regions of the precondition. -/
theorem pre_disj (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) :
    Statement.TranscriptTier.Disjoint (rsP m0 p s suf.length ++ stackRegion m0 S :: blks tp ts tc) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The precondition's regions are none of the runtime's. -/
theorem pre_notOwned (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) :
    NotOwned σ0 (rsP m0 p s suf.length) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **The precondition's regions**: not wrapping, off the stack, apart from each other and from the trees'
blocks. -/
theorem pre_rs (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) :
    (∀ r ∈ rsP m0 p s suf.length, NoWrap r.1 r.2 ∧ Apart r.1 r.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      ∀ b ∈ blks tp ts tc, Apart r.1 r.2 b.1 b.2) ∧
    (rsP m0 p s suf.length).Pairwise (fun a b => Apart a.1 a.2 b.1 b.2) := by
  obtain ⟨hnw, hpw⟩ := pre_disj h
  rw [List.pairwise_append] at hpw
  obtain ⟨hA, hB, hAB⟩ := hpw
  refine ⟨fun r hr => ⟨hnw r (List.mem_append_left _ hr), hAB r hr _ (List.mem_cons_self ..),
    fun b hb => hAB r hr b (List.mem_cons_of_mem _ hb)⟩, hA⟩

/-- **The trees' blocks**: live, mapped, not wrapping, apart from each other and from the stack. -/
theorem pre_blk (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) {b : BitVec 64 × Nat}
    (hb : b ∈ blks tp ts tc) :
    b ∈ σ0.live ∧ Mapped m0.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧
      Apart b.1 b.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
  have hlive := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b hb
  obtain ⟨-, hpw⟩ := pre_disj h
  rw [List.pairwise_append] at hpw
  have hst := (List.pairwise_cons.mp hpw.2.1).1 b hb
  simp only [stackRegion] at hst
  refine ⟨hlive.1, hlive.2.1, hlive.2.2, ?_⟩
  unfold Apart at hst ⊢
  omega

omit [Host] in
/-- `TRel` holds the runtime's memory. -/
theorem trel_own {a : BitVec 64} (h : σ0.own a) : TRel σ0 tc a := .inl h

omit [Host] in
/-- `TRel` lies in the outer memory (`Out`). -/
theorem trel_out {S : Nat} {a : BitVec 64} (h : TRel σ0 tc a) : Out 144 (formBlocks tc) σ0 S m0 a ∨ Unm m0 a :=
  h.elim (fun h => .inl (.inl h)) fun h => .inl (.inr (.inr h))

/-- Off the runtime's memory, `TRel` lies in blocks live at the entry. -/
theorem trel_live (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) {a : BitVec 64} (ha : TRel σ0 tc a) :
    σ0.own a ∨ ∃ x ∈ σ0.live, InRange x.1 x.2 a :=
  ha.imp id fun ⟨x, hx, hin⟩ => ⟨x, (pre_blk h (List.mem_append_right _ hx)).1, hin⟩

/-- The trees' blocks are pairwise apart. -/
theorem pre_blks_pw (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) :
    (blks tp ts tc).Pairwise (fun a b => Apart a.1 a.2 b.1 b.2) := by
  obtain ⟨-, hpw⟩ := pre_disj h
  rw [List.pairwise_append] at hpw
  exact (List.pairwise_cons.mp hpw.2.1).2

/-- **A tree's byte**: data memory, none of the runtime's, off the stack. -/
theorem blk_mine (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) {a : BitVec 64}
    (ha : InRegions (blks tp ts tc) a) : (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a := by
  obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases ha
  obtain ⟨hl, hm, hnw, hap⟩ := pre_blk h hb
  exact ⟨hm i hi, (pre_rt h).2.2.1.1 b hl i hi,
    not_scratchRet_of_apart hnw hap (pre_rt h).1.1 (pre_rt h).1.2.1 hi⟩

/-- **The frame's context**: the counter's tree only `drop_glue` writes. -/
theorem ctx (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) (hS : 144 ≤ S) :
    Ctx 144 S (formBlocks tc) σ0 m0 :=
  Ctx.of_pre (pre_rt h) hS fun _ ha => blk_mine h (by
    obtain ⟨b, hb, hin⟩ := ha
    exact ⟨b, List.mem_append_right _ hb, hin⟩)

/-- The regions `rsA` are data memory at the entry. -/
theorem rsA_mapped (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) {r : BitVec 64 × Nat}
    (hr : r ∈ rsA m0) : Mapped m0.dmem r.1 r.2 := by
  simp only [rsA, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact h.2.2.2.2.1
  · exact mapped24 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
  · have hf := h.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hh, hH, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (by omega)
    rcases tc with _ | n
    · exact mapped24 hf.1 hH hf.2.1
    · obtain ⟨_, h0, -, h16, -⟩ := hf
      exact mapped24 h0 hH h16

/-- **The regions read from RDI, RSI and RDX are the function's.** -/
theorem rsA_mine (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0)
    (hC : Ctx 144 S (formBlocks tc) σ0 m0) {r : BitVec 64 × Nat} (hr : r ∈ rsA m0) {j : Nat} (hj : j < r.2) :
    NoWrap r.1 r.2 ∧ Mine (formBlocks tc) σ0 S m0 (r.1 + BitVec.ofNat 64 j) := by
  have hrP : r ∈ rsP m0 p s suf.length := List.mem_append_left _ hr
  obtain ⟨hnw, hst, hbl⟩ := (pre_rs h).1 r hrP
  have hin : ∀ i < r.2, InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := fun i hi => by
    unfold NoWrap at hnw
    unfold InRange
    rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
    exact hi
  refine ⟨hnw, mine_of_region hC (rsA_mapped h hr) ⟨hnw, hst⟩
    (fun i hi => pre_notOwned h _ ⟨r, hrP, hin i hi⟩) (fun i hi hx => ?_) hj⟩
  obtain ⟨b, hb, i', hi', he⟩ := InRegions.cases hx
  have hb' : b ∈ blks tp ts tc := List.mem_append_right _ hb
  have hap := hbl b hb'
  have hnwb := (pre_blk h hb').2.2.1
  unfold Apart at hap
  unfold NoWrap at hnw hnwb
  have e1 := toNat_add_ofNat r.1 i (by omega)
  have e2 := toNat_add_ofNat b.1 i' (by omega)
  rw [he] at e1
  omega

/-- **The GOT slot is the function's to read.** -/
theorem got_mine (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) {i : Nat} (hi : i < 8) :
    Mine (formBlocks tc) σ0 S m0 (gotAddr "malloc" + BitVec.ofNat 64 i) := by
  have hgs := (pre_rt h).2.2.2.2.1
  have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  refine ⟨by rw [GotSlots.byte hgs hm hi]; rfl, (hgs.1 _ hm).2.2 i hi, (pre_rt h).2.2.2.2.2 _ hm i hi,
    fun hx => ?_⟩
  obtain ⟨b, hb, i', hi', he⟩ := InRegions.cases hx
  have hpb := pre_blk h (b := b) (List.mem_append_right _ hb)
  have hnwb := hpb.2.2.1
  unfold NoWrap at hnwb
  have hin : InRange b.1 b.2 (gotAddr "malloc" + BitVec.ofNat 64 i) := by
    rw [he]
    unfold InRange
    rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
    exact hi'
  exact hgs.2.1 b hpb.1 "malloc" hm i hi hin

end

/-- A cut whose regions are `rs0` and whose label regions are `labsAt`. -/
def Std (c : Cut2) : Bool := c.rs == rs0 && c.labels == labsAt

section
variable [Host] {k : Nat} {rt : Runtime} {S H : Nat} {σ0 : RtState} {p s : BitVec 64} {pre suf : List FormRs}
  {tp ts : List (Option Node)} {fc : FormRs} {tc : Option Node} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem region_get (hc : Std c = true) (i : Nat) :
    (c.regions g)[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  rw [Cut.regions_get, hc.1]

/-- **The bases of the regions every cut has.** -/
theorem base0 (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) c P g st (rtRel (TRel σ0 tc)))
    (hc : Std c = true) :
    g 17 = rspOf m0 - BitVec.ofNat 64 144 ∧ g 5 = reg m0 .rdi ∧ g 4 = reg m0 .rsi ∧ g 3 = reg m0 .rdx ∧
      g 18 = gotAddr "malloc" := by
  have hl : c.labels = labsAt := by simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  have h4 := hA.m.labels (gotLabel "malloc") 4 (by
    show c.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; rfl)
  rw [Env.base_eq (env := c.envAt k g st.data) (region_get hc 4)] at h4
  exact ⟨base17 hA, hA.fixed.regs .rdi, hA.fixed.regs .rsi, hA.fixed.regs .rdx, h4⟩

/-- **A `Std` cut is standard**: `N = 5`, the result apart from the GOT slots. -/
theorem std_cut (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0)
    (hC : Ctx 144 S (formBlocks tc) σ0 m0)
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) c P g st (rtRel (TRel σ0 tc))) (hc : Std c = true) :
    StdCut 144 5 [1] (formBlocks tc) σ0 S m0 c g := by
  obtain ⟨h17, h5, h4, h3, h18⟩ := base0 hA hc
  have hA' : ∀ r ∈ rsA m0, ∀ j < r.2, NoWrap r.1 r.2 ∧ Mine (formBlocks tc) σ0 S m0 (r.1 + BitVec.ofNat 64 j) :=
    fun r hr j hj => rsA_mine h hC hr hj
  refine ⟨by rw [region_get hc 0, ← h17]; rfl, fun i b n hi0 hi hb => ?_, fun i hi b n hb => ?_,
    fun i hi => by simp only [List.mem_singleton] at hi; subst hi; decide⟩
  · rw [region_get hc i] at hb
    match i, hi0, hi with
    | 1, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h5]
      have hm : (reg m0 .rdi, 24) ∈ rsA m0 := by simp [rsA]
      exact ⟨by decide, (hA' _ hm 0 (by simp)).1, fun j hj => (hA' _ hm j hj).2⟩
    | 2, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h4]
      have hm : (reg m0 .rsi, 24) ∈ rsA m0 := by simp [rsA]
      exact ⟨by decide, (hA' _ hm 0 (by simp)).1, fun j hj => (hA' _ hm j hj).2⟩
    | 3, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h3]
      have hm : (reg m0 .rdx, 24) ∈ rsA m0 := by simp [rsA]
      exact ⟨by decide, (hA' _ hm 0 (by simp)).1, fun j hj => (hA' _ hm j hj).2⟩
    | 4, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h18]
      exact ⟨by decide, ((pre_rt h).2.2.2.2.1.1 "malloc" (by simp [runtimeSyms])).2.1, fun j hj => got_mine h hj⟩
  · simp only [List.mem_singleton] at hi
    subst hi
    rw [region_get hc 1] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h5]
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end

end ProverAsm.Bus.X64.LayoutTables.Counted
