module

public import ProverAsm.Bus.X64.LayoutTables.Placed.W3
public import ProverAsm.Bus.X64.LayoutTables.Placed.Occ
public import ProverAsm.Bus.X64.LayoutTables.Recs.Callee
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Live

/-!
# `placed`: the entry state

The function's frame is 384 bytes (`Term`'s `Ctx` with `F = 384`). `base`'s tree's blocks are the caller's, live;
the first `add` takes them back. So the frame's runtime at the entry is `σB`: the entry's with those blocks added
to its memory and taken off its live blocks, which makes `base`'s tree a record built of blocks new at the entry
(`NewBlk`). `KeccakPlacedPre` unpacked: the three arguments and the tree's blocks apart from each other and from the
stack (`pre_*`), the frame's context (`ctx`), the label regions and the arguments the function's to read (`lab_ok`,
`arg_mine`), the regions every cut has (`Std`, `std_cut`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- The runtime at the entry with the blocks `bs` (`base`'s tree) its own and off its live blocks. -/
def σB (σ0 : RtState) (bs : List (BitVec 64 × Nat)) : RtState :=
  { σ0 with own := fun a => σ0.own a ∨ InRegions bs a, live := bs.foldl List.erase σ0.live }

section
variable [Kraken.Labels]

/-- At a cut of `placed`. -/
abbrev AtP [Host] (k S : Nat) (σ0 : RtState) (tb : Option Node) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 384 (Out 384 [] (σB σ0 (formBlocks tb)) S m0) (Hp (σB σ0 (formBlocks tb)) m0) c P g st
      (rtRel (σB σ0 (formBlocks tb)).own)

/-- The arguments: the result, `place`, `base`. -/
abbrev args (m0 : MachineData) : List (BitVec 64 × Nat) := [(reg m0 .rdi, 24), (reg m0 .rsi, 64), (reg m0 .rdx, 24)]

/-- The label regions, as addresses and sizes. -/
def labRegs : List (BitVec 64 × Nat) := labs.map fun q => ((Kraken.Labels.label! q.1).toBitVec, q.2)

/-- A range the function only reads: data memory at the entry, off the stack, none of it the runtime's. -/
def LabOk (σ0 : RtState) (S : Nat) (m0 : MachineData) (r : BitVec 64 × Nat) : Prop :=
  Mapped m0.dmem r.1 r.2 ∧ OffStack m0 S r.1 r.2 ∧ ∀ i < r.2, ¬σ0.own (off r.1 i)

end

/-- A cut whose first regions are `rs0` and whose label regions are `labsAt`. -/
def Std (c : Cut2) : Bool := c.rs.take 8 == rs0 && c.labels == labsAt

theorem labs_pos : ∀ t ∈ flushesRodata, 0 < t.2.length := by decide

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {place : List Nat} {fb : FormRs}
  {tb : Option Node} {m0 : MachineData}

/-! ## The precondition -/

theorem pre_rt (h : KeccakPlacedPre rt S σ0 place fb tb m0) : RtPre rt S σ0 m0 := h.1.1

theorem pre_disj (h : KeccakPlacedPre rt S σ0 place fb tb m0) :
    Statement.TranscriptTier.Disjoint (args m0 ++ stackRegion m0 S :: formBlocks tb) := h.2.2.2.2.2.2.2.2.2.2.1

theorem pre_live (h : KeccakPlacedPre rt S σ0 place fb tb m0) : BlocksLive σ0 m0.dmem (formBlocks tb) :=
  h.2.2.2.2.2.2.2.1

/-- The tree's blocks: none empty, not wrapping, pairwise apart. -/
theorem tb_facts (h : KeccakPlacedPre rt S σ0 place fb tb m0) :
    (∀ b ∈ formBlocks tb, 0 < b.2 ∧ NoWrap b.1 b.2) ∧
      (formBlocks tb).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
  obtain ⟨hnw, hpw⟩ := pre_disj h
  refine ⟨fun b hb => ⟨Tables.formBlocks_pos hb, hnw b (by simp [hb])⟩, ?_⟩
  exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).2

/-- The tree's blocks are apart from the stack and from the arguments. -/
theorem tb_apart (h : KeccakPlacedPre rt S σ0 place fb tb m0) {b : BitVec 64 × Nat} (hb : b ∈ formBlocks tb) :
    Apart b.1 b.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧ ∀ r ∈ args m0, Apart r.1 r.2 b.1 b.2 := by
  obtain ⟨-, hpw⟩ := pre_disj h
  rw [List.pairwise_append] at hpw
  refine ⟨?_, fun r hr => hpw.2.2 r hr b (List.mem_cons_of_mem _ hb)⟩
  have := (List.pairwise_cons.mp hpw.2.1).1 b hb
  unfold Apart at this ⊢
  simp only [stackRegion] at this
  omega

/-- The arguments: not wrapping, apart from the stack and from each other. -/
theorem args_facts (h : KeccakPlacedPre rt S σ0 place fb tb m0) :
    (∀ r ∈ args m0, OffStack m0 S r.1 r.2) ∧ (args m0).Pairwise fun r r' => Apart r.1 r.2 r'.1 r'.2 := by
  obtain ⟨hnw, hpw⟩ := pre_disj h
  rw [List.pairwise_append] at hpw
  refine ⟨fun r hr => ⟨hnw r (List.mem_append_left _ hr), ?_⟩, hpw.1⟩
  have := hpw.2.2 r hr _ List.mem_cons_self
  simpa [stackRegion] using this

/-- A byte of the tree's blocks is not on the stack. -/
theorem tb_not_stack (h : KeccakPlacedPre rt S σ0 place fb tb m0) {a : BitVec 64}
    (ha : InRegions (formBlocks tb) a) : ¬scratchRet m0 S a := by
  obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases ha
  exact not_scratchRet_of_apart ((tb_facts h).1 b hb).2 (tb_apart h hb).1 (pre_rt h).1.1 (pre_rt h).1.2.1 hi

/-- A byte of an argument is in none of the tree's blocks. -/
theorem arg_not_tb (h : KeccakPlacedPre rt S σ0 place fb tb m0) {r : BitVec 64 × Nat} (hr : r ∈ args m0)
    {i : Nat} (hi : i < r.2) : ¬InRegions (formBlocks tb) (r.1 + BitVec.ofNat 64 i) := fun ⟨b, hb, hin⟩ =>
  Tables.apart_ne (x := r) (y := b) ((tb_apart h hb).2 r hr) ((args_facts h).1 r hr).1 ((tb_facts h).1 b hb).2
    (inRange_add hi) hin

/-! ## The frame's context -/

/-- **The frame's context**: the entry's runtime with the tree's blocks added. -/
theorem ctx (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) :
    Ctx 384 S [] (σB σ0 (formBlocks tb)) m0 :=
  ⟨(pre_rt h).1, fun p hp ho => ho.elim ((pre_rt h).2.2.2.1 p hp) fun hb => tb_not_stack h hb hp,
    (pre_rt h).2.2.2.2.2, hS, fun _ ha => (not_inRegions_nil ha).elim⟩

/-- The live blocks at the entry: the tree's, then `σB`'s. -/
theorem live_perm (h : KeccakPlacedPre rt S σ0 place fb tb m0) :
    σ0.live.Perm (formBlocks tb ++ (σB σ0 (formBlocks tb)).live) := by
  have hnd : (formBlocks tb).Nodup :=
    ProverAsm.Bus.X64.LayoutOf.DyingNext.nodup_of_apart (tb_facts h).2 fun b hb => ((tb_facts h).1 b hb).1
  refine List.perm_iff_count.mpr fun b => ?_
  rw [List.count_append]
  show σ0.live.count b = (formBlocks tb).count b + ((formBlocks tb).foldl List.erase σ0.live).count b
  rw [count_foldl_erase]
  by_cases hb : b ∈ formBlocks tb
  · have h1 : (formBlocks tb).count b = 1 := List.count_eq_one_of_mem hnd hb
    have h2 : 1 ≤ σ0.live.count b := List.count_pos_iff.mpr ((pre_live h) b hb).1
    omega
  · rw [List.count_eq_zero_of_not_mem hb]
    omega

/-- **The runtime at the entry**, its memory `σB`'s. -/
theorem rtOk0 (h : KeccakPlacedPre rt S σ0 place fb tb m0) : RtOk rt (σB σ0 (formBlocks tb)) m0 σ0 m0 :=
  ⟨⟨(pre_rt h).2.1, (pre_rt h).2.2.1, (pre_rt h).2.2.2.2.1⟩, fun _ ha => .inl (.inl ha), HoleKept.refl m0, ⟨rfl, rfl⟩⟩

/-- **The tree's blocks are new** at the entry, for `σB`. -/
theorem tb_new (h : KeccakPlacedPre rt S σ0 place fb tb m0) :
    ∀ x ∈ formBlocks tb, NewBlk (σB σ0 (formBlocks tb)) m0 σ0 m0 x.1 x.2 := fun x hx =>
  ⟨((pre_live h) x hx).2.1, ((pre_live h) x hx).2.2, fun i hi =>
    ⟨.inl (.inr ⟨x, hx, inRange_add hi⟩), (pre_rt h).2.2.1.1 x ((pre_live h) x hx).1 i hi⟩⟩

/-! ## What the function only reads -/

/-- **The label regions are the function's to read.** -/
theorem lab_ok (h : KeccakPlacedPre rt S σ0 place fb tb m0) :
    ∀ r ∈ labRegs, LabOk (σB σ0 (formBlocks tb)) S m0 r := by
  have hgs := (pre_rt h).2.2.2.2.1
  have hgo := (pre_rt h).2.2.2.2.2
  have hS0 := (pre_rt h).1.1
  have hS1 := (pre_rt h).1.2.1
  have hcon := h.2.2.2.2.2.2.2.2.2.2.2
  have hnotb : ∀ {a : BitVec 64} {n : Nat}, (∀ b ∈ formBlocks tb, Apart a n b.1 b.2) → NoWrap a n →
      ∀ i < n, ¬InRegions (formBlocks tb) (off a i) := fun {a n} hap hnw i hi ⟨b, hb, hin⟩ =>
    Tables.apart_ne (x := (a, n)) (y := b) (hap b hb) hnw ((tb_facts h).1 b hb).2 (by rw [off]; exact inRange_add hi)
      hin
  have hgot : ∀ l ∈ runtimeSyms, LabOk (σB σ0 (formBlocks tb)) S m0 (gotAddr l, 8) := fun l hl => by
    obtain ⟨hw, hnw, hown⟩ := hgs.1 l hl
    refine ⟨fun i hi => by rw [GotSlots.byte hgs hl hi]; rfl, ⟨hnw, ?_⟩, fun i hi ho => ?_⟩
    · exact apart_of_pt (n := 8) (by decide) (by omega) fun i hi j hj he => hgo _ hl i hi (by
        rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)
    · rcases ho with ho | ⟨b, hb, hin⟩
      · exact hown i hi (by rw [off] at ho; exact ho)
      · exact hgs.2.1 b ((pre_live h) b hb).1 l hl i hi (by rw [off] at hin; exact hin)
  intro r hr
  simp only [labRegs, labs, gotLabs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hgot "malloc" (by simp [runtimeSyms])
  · exact hgot "free" (by simp [runtimeSyms])
  · obtain ⟨hes, hoff, hap, hown⟩ := hcon.1 (oneLabel, eNew 1 0 0) (by simp)
    exact ⟨esAt_mapped hes, hoff, fun i hi ho => ho.elim (hown i hi)
      (hnotb (fun b hb => hap b (by simp [hb])) hoff.1 i hi)⟩
  · obtain ⟨hT, hA, hown⟩ := hcon.2 flushesRodata (by simp)
    have hm : (swLabel, swBytes.map Nat.toUInt8) ∈ flushesRodata := by decide
    obtain ⟨-, hmap, hnw, hap⟩ := hT _ hm
    have hlen : (swBytes.map Nat.toUInt8).length = 25 := by decide
    rw [hlen] at hmap hnw hap
    refine ⟨hmap, ⟨hnw, hap⟩, fun i hi ho => ho.elim (hown _ hm i (by rw [hlen]; exact hi)) ?_⟩
    refine hnotb (fun b hb => ?_) hnw i hi
    have := hA b (by simp [hb]) _ hm
    rw [hlen] at this
    unfold Apart at this ⊢
    omega

/-- **An argument's bytes are the function's to read.** -/
theorem arg_mine (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hC : Ctx 384 S [] (σB σ0 (formBlocks tb)) m0)
    {r : BitVec 64 × Nat} (hr : r ∈ args m0) {i : Nat} (hi : i < r.2) :
    Mine [] (σB σ0 (formBlocks tb)) S m0 (r.1 + BitVec.ofNat 64 i) := by
  refine mine_of_region hC (h.2.2.2.2.2.2.2.2.1 r hr).1 ((args_facts h).1 r hr) (fun j hj ho => ?_)
    (fun _ _ => not_inRegions_nil) hi
  rcases ho with ho | ho
  · exact h.2.2.2.2.2.2.2.2.2.1 _ ⟨r, hr, by rw [off]; exact inRange_add hj⟩ ho
  · exact arg_not_tb h hr hj (by rw [off] at ho; exact ho)

/-- A label region's byte is the function's to read. -/
theorem lab_mine (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hC : Ctx 384 S [] (σB σ0 (formBlocks tb)) m0)
    {r : BitVec 64 × Nat} (hr : r ∈ labRegs) {i : Nat} (hi : i < r.2) :
    Mine [] (σB σ0 (formBlocks tb)) S m0 (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hoff, hown⟩ := lab_ok h r hr
  exact mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil) hi

/-! ## The regions of a cut -/

omit [Host] in
set_option linter.deprecated false in
theorem rs_get {c : Cut2} (hc : Std c = true) {i : Nat} (hi : i < 8) : c.rs[i]? = rs0[i]? := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, List.getElem?_take, if_pos hi]

omit [Host] in
theorem region_get {c : Cut2} (hc : Std c = true) {g : Nat → BitVec 64} {i : Nat} (hi : i < 8) :
    (c.regions g)[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  rw [Cut.regions_get, rs_get hc hi]

/-- **The bases of the label regions** at a cut: their labels' addresses. -/
theorem base_lab {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 c P g st) (hc : Std c = true) {j : Nat} (hj : j < 4) :
    g (18 + j) = (Kraken.Labels.label! (labs[j]'(by simp [labs, gotLabs]; omega)).1).toBitVec := by
  have hl : c.labels = labsAt := by simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  have hlk : labsAt.lookup (labs[j]'(by simp [labs, gotLabs]; omega)).1 = some (4 + j) := by
    interval_cases j <;> rfl
  have h1 := hA.m.labels _ (4 + j) (by show c.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; exact hlk)
  rw [Env.base_eq (env := c.envAt k g st.data) (b := g (18 + j)) (n := (labs[j]'(by simp [labs, gotLabs]; omega)).2)
    (by show (c.regions g)[4 + j]? = _
        rw [region_get hc (by omega)]
        interval_cases j <;> rfl)] at h1
  exact h1

/-- **A `Std` cut is standard**: `N = 8`, region 3 (the result) the only writable one besides the frame. -/
theorem std_cut (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hC : Ctx 384 S [] (σB σ0 (formBlocks tb)) m0)
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 c P g st) (hc : Std c = true) :
    StdCut 384 8 [3] [] (σB σ0 (formBlocks tb)) S m0 c g := by
  have hreg : ∀ r : Reg64, g r.idx = reg m0 r := fun r => hA.fixed.regs r
  refine ⟨(by rw [region_get hc (by decide), ← base17 hA]; rfl), fun i b n hi0 hi hb => ?_,
    fun i hi b n hb => ?_, fun i hi => ?_⟩
  · rw [region_get hc hi] at hb
    match i, hi0, hi with
    | 1, _, _ | 2, _, _ | 3, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      first
        | (have hm : (reg m0 .rsi, 64) ∈ args m0 := by simp
           rw [show g 4 = reg m0 .rsi from hreg .rsi]
           exact ⟨by decide, ((args_facts h).1 _ hm).1, fun j hj => arg_mine h hC hm hj⟩)
        | (have hm : (reg m0 .rdx, 24) ∈ args m0 := by simp
           rw [show g 3 = reg m0 .rdx from hreg .rdx]
           exact ⟨by decide, ((args_facts h).1 _ hm).1, fun j hj => arg_mine h hC hm hj⟩)
        | (have hm : (reg m0 .rdi, 24) ∈ args m0 := by simp
           rw [show g 5 = reg m0 .rdi from hreg .rdi]
           exact ⟨by decide, ((args_facts h).1 _ hm).1, fun j hj => arg_mine h hC hm hj⟩)
    | j + 4, _, _ =>
      have hj : j < 4 := by omega
      have hbase := base_lab hA hc hj
      have hmem : ((Kraken.Labels.label! (labs[j]'(by simp [labs, gotLabs]; omega)).1).toBitVec,
          (labs[j]'(by simp [labs, gotLabs]; omega)).2) ∈ labRegs :=
        List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
      have hbn : b = g (18 + j) ∧ n = (labs[j]'(by simp [labs, gotLabs]; omega)).2 := by
        interval_cases j <;> simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hb <;> exact ⟨hb.1.symm, hb.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hbn
      rw [hbase]
      obtain ⟨hmap, ⟨hnw, -⟩, -⟩ := lab_ok h _ hmem
      exact ⟨by interval_cases j <;> simp [labs, gotLabs], hnw, fun i hi => lab_mine h hC hmem hi⟩
  · rw [List.mem_singleton] at hi
    subst hi
    rw [region_get hc (by decide)] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [show g 5 = reg m0 .rdi from hreg .rdi]
    exact (h.2.2.2.2.2.2.2.2.1 (reg m0 .rdi, 24) (by simp)).2
  · rw [List.mem_singleton] at hi
    subst hi
    decide

end

end

end ProverAsm.Bus.X64.LayoutTables.Placed
