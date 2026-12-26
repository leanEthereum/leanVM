module

public import ProverAsm.Bus.X64.LayoutTables.Concat.Cuts
public import ProverAsm.Bus.X64.LayoutTables.VecExtend

/-!
# `concat`'s entry state and the regions of its cuts

`ConcatFormsPre` unpacked: the frame's context (`ctx`, no callee-only regions), the result and the two vectors
off the stack and the function's to read (`res_mine`, `vecs_mine`), as are the two vectors' blocks
(`blocks_mine`), which no cut writes (`blocks_kept`), so the two `Vec<Form>`s hold at every cut (`forms_at`).
Every cut's regions are `rs0`, standard (`std_cut`, `N = 4`, `W = [1]`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Concat

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- A cut whose regions are `rs0` and whose label regions are `labs`. -/
def Std (c : Cut2) : Bool := c.rs == rs0 && c.labels == labs && DirtyOk 64 c

section
variable [Host] {k : Nat} {rt : Runtime} {S H : Nat} {σ0 : RtState} {fa fb : List FormRs}
  {sa sb : FormsShape} {m0 : MachineData}

/-- The regions the precondition keeps apart: the result, the vectors, the two vectors' blocks. -/
abbrev objs (sa sb : FormsShape) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m .rdi, 24), (reg m .rsi, 48)] ++ (sa.blocks ++ sb.blocks)

/-- **The frame's context**: no callee-only regions. -/
theorem ctx (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) (hS : 64 ≤ S) : Ctx 64 S [] σ0 m0 :=
  Ctx.of_pre hpre.1 hS fun _ h => absurd h not_inRegions_nil

omit [Host] in
/-- A region kept apart from the one in the middle of a pairwise-apart list. -/
theorem apart_mid {l1 l2 : List (BitVec 64 × Nat)} {s : BitVec 64 × Nat}
    (h : (l1 ++ s :: l2).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2)) {x : BitVec 64 × Nat}
    (hx : x ∈ l1 ++ l2) : Apart x.1 x.2 s.1 s.2 := by
  rw [List.pairwise_append] at h
  rcases List.mem_append.mp hx with hx | hx
  · exact h.2.2 x hx s List.mem_cons_self
  · have := (List.pairwise_cons.mp h.2.1).1 x hx
    unfold Apart at this ⊢
    omega

/-- **Each of the objects is off the stack.** -/
theorem objs_offStack (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) {x : BitVec 64 × Nat}
    (hx : x ∈ objs sa sb m0) : OffStack m0 S x.1 x.2 := by
  obtain ⟨hnw, hpw⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hnw x (by simp only [objs, List.mem_append, List.mem_cons] at hx ⊢; tauto), apart_mid hpw hx⟩

/-- **The objects are pairwise apart.** -/
theorem objs_pairwise (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) :
    (objs sa sb m0).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) := by
  have hpw := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [List.pairwise_append] at hpw
  exact List.pairwise_append.mpr ⟨hpw.1, (List.pairwise_cons.mp hpw.2.1).2,
    fun x hx y hy => hpw.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩

omit [Host] in
/-- Two `Vec` headers back to back: 48 bytes of data memory. -/
theorem vecs_mapped {d : DataMem} {v : BitVec 64} {ba bb : Buf} {la lb : Nat} (ha : VecHdrAt d v ba la)
    (hb : VecHdrAt d (off v 24) bb lb) : Mapped d v 48 := by
  have h1 := Counted.mapped24 ha.1 ha.2.1 ha.2.2.1
  have h2 := Counted.mapped24 hb.1 hb.2.1 hb.2.2.1
  intro j hj
  rcases Nat.lt_or_ge j 24 with h | h
  · exact h1 j h
  · have := h2 (j - 24) (by omega)
    rwa [off, addr_add, show 24 + (j - 24) = j by omega] at this

/-- **The objects are the function's to read**: data memory, none of the runtime's, off the stack. -/
theorem objs_mine (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) (hS : 64 ≤ S) {x : BitVec 64 × Nat}
    (hx : x ∈ objs sa sb m0) {i : Nat} (hi : i < x.2) : Mine [] σ0 S m0 (x.1 + BitVec.ofNat 64 i) := by
  have hC := ctx hpre hS
  have hoff := objs_offStack hpre hx
  obtain ⟨hrt, -, -, -, ⟨hva, -⟩, ⟨hvb, -⟩, -, -, hlive, hmapR, -, hno, -⟩ := hpre
  refine mine_of_region hC (n := x.2) ?_ hoff ?_ (fun _ _ => not_inRegions_nil) hi
  · simp only [objs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | hx
    · exact hmapR
    · exact vecs_mapped hva hvb
    · exact (hlive x (List.mem_append.mpr hx)).2.1
  · simp only [objs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    intro j hj ho
    rcases hx with hx | hx
    · exact hno _ ⟨x, by simpa using hx, by rw [off]; exact inRange_add hj⟩ ho
    · exact hrt.2.2.1.1 x (hlive x (List.mem_append.mpr hx)).1 j hj (by rw [off] at ho; exact ho)

/-- The objects' bytes as at the entry. -/
def ObjsKept (sa sb : FormsShape) (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ x ∈ objs sa sb m0, ∀ i < x.2, d.get? (x.1 + BitVec.ofNat 64 i) = m0.dmem.get? (x.1 + BitVec.ofNat 64 i)

/-- **A cut keeps the objects.** -/
theorem objs_kept (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) (hS : 64 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : DirtyOk 64 c = true) :
    ObjsKept sa sb m0 st.data.dmem := fun _ hx _ hi =>
  mine_kept (ctx hpre hS) hA hc (objs_mine hpre hS hx hi)

/-- **A leaf after a cut keeps the objects**, its writes on the frame. -/
theorem objs_leaf (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) (hS : 64 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : DirtyOk 64 c = true) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimOk c lim = true) : ObjsKept sa sb m0 st'.data.dmem :=
  fun _ hx _ hi => mine_leaf (ctx hpre hS) hA hc hm hw hl (objs_mine hpre hS hx hi)

omit [Host] in
theorem ObjsKept.same {d : DataMem} (h : ObjsKept sa sb m0 d) {x : BitVec 64 × Nat} (hx : x ∈ objs sa sb m0)
    {n : Nat} (hn : n ≤ x.2) : Same m0.dmem d x.1 x.1 n := fun i hi => h x hx i (by omega)

omit [Host] in
theorem ObjsKept.agree {d : DataMem} (h : ObjsKept sa sb m0 d) {bs : List (BitVec 64 × Nat)}
    (hbs : ∀ x ∈ bs, x ∈ objs sa sb m0) : Agree m0.dmem d bs := fun p hp => by
  obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases hp
  exact h x (hbs x hx) i hi

/-- **The two vectors at a state that keeps the objects**, and their forms' heights. -/
theorem vecs_at (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) {d : DataMem} (hk : ObjsKept sa sb m0 d) :
    FormsAt d (reg m0 .rsi) fa sa ∧ FormsAt d (off (reg m0 .rsi) 24) fb sb ∧
      HeightsAt d sa.buf.ptr fa.length H ∧ HeightsAt d sb.buf.ptr fb.length H := by
  obtain ⟨-, -, -, -, hfa, hfb, hha, hhb, -⟩ := hpre
  have hv : (reg m0 .rsi, 48) ∈ objs sa sb m0 := by simp [objs]
  have hsa : ∀ x ∈ sa.blocks, x ∈ objs sa sb m0 := fun x hx => by simp [objs, hx]
  have hsb : ∀ x ∈ sb.blocks, x ∈ objs sa sb m0 := fun x hx => by simp [objs, hx]
  have hga := hk.agree hsa
  have hgb := hk.agree hsb
  have hh : ∀ {s : FormsShape} {fs : List FormRs} {a : BitVec 64}, FormsAt m0.dmem a fs s →
      Agree m0.dmem d s.blocks → HeightsAt m0.dmem s.buf.ptr fs.length H →
      HeightsAt d s.buf.ptr fs.length H := fun hf hg hh i hi => by
    obtain ⟨h, hu, hle⟩ := hh i hi
    refine ⟨h, UsizeAt.move hu fun j hj => ?_, hle⟩
    have := hg _ (by
      have := Buf.inElem (size := 24) (j := 8 + j) hf.1.2.2.2.1 hi (by omega)
      simp only [FormsShape.blocks]
      obtain ⟨r, hr, hin⟩ := this
      refine ⟨r, List.mem_append_left _ hr, ?_⟩
      simpa [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc] using hin)
    simpa [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc] using this
  exact ⟨hfa.move (hk.same hv (by simp)) hga,
    hfb.move (fun i hi => by simpa [off, addr_add] using hk _ hv (24 + i) (by simp; omega)) hgb,
    hh hfa hga hha, hh hfb hgb hhb⟩

/-- **The GOT slot is the function's to read.** -/
theorem got_mine (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) {i : Nat} (hi : i < 8) :
    Mine [] σ0 S m0 (gotAddr "malloc" + BitVec.ofNat 64 i) := by
  have hgs := hpre.1.2.2.2.2.1
  have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  exact ⟨by rw [GotSlots.byte hgs hm hi]; rfl, (hgs.1 _ hm).2.2 i hi, hpre.1.2.2.2.2.2 _ hm i hi,
    not_inRegions_nil⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S H : Nat} {σ0 : RtState} {fa fb : List FormRs}
  {sa sb : FormsShape} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem region_get (hc : Std c = true) (i : Nat) :
    (c.regions g)[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  rw [Cut.regions_get, hc.1.1]

omit [Host] in
/-- A `Std` cut has no region from 4 on. -/
theorem std_none (hc : Std c = true) {r : Nat} (hr : 4 ≤ r) : (c.regions g)[r]? = none := by
  rw [region_get hc r, List.getElem?_eq_none (by simp only [rs0, List.length_cons, List.length_nil]; omega)]
  rfl

omit [Host] in
theorem std_dirty (hc : Std c = true) : DirtyOk 64 c = true := by
  simp only [Std, Bool.and_eq_true] at hc
  exact hc.2

/-- **The bases of the regions every cut has.** -/
theorem base0 (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std c = true) :
    g 17 = rspOf m0 - BitVec.ofNat 64 64 ∧ g 5 = reg m0 .rdi ∧ g 4 = reg m0 .rsi ∧
      g 18 = gotAddr "malloc" := by
  have hl : c.labels = labs := by simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2
  have h3 := hA.m.labels (gotLabel "malloc") 3 (by
    show c.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; rfl)
  rw [Env.base_eq (env := c.envAt k g st.data) (region_get hc 3)] at h3
  exact ⟨base17 hA, hA.fixed.regs .rdi, hA.fixed.regs .rsi, h3⟩

/-- **A `Std` cut is standard**: `N = 4`, the result apart from the GOT slots. -/
theorem std_cut (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std c = true) :
    StdCut 64 4 [1] [] σ0 S m0 c g := by
  obtain ⟨h17, h5, h4, h18⟩ := base0 hA hc
  have hO : ∀ x ∈ objs sa sb m0, 0 < x.2 → 0 < x.2 ∧ NoWrap x.1 x.2 ∧
      ∀ j < x.2, Mine [] σ0 S m0 (x.1 + BitVec.ofNat 64 j) :=
    fun x hx h0 => ⟨h0, (objs_offStack hpre hx).1, fun j hj => objs_mine hpre hS hx hj⟩
  refine ⟨by rw [region_get hc 0, ← h17]; rfl, fun i b n hi0 hi hb => ?_, fun i hi b n hb => ?_,
    fun i hi => by simp only [List.mem_singleton] at hi; subst hi; decide⟩
  · rw [region_get hc i] at hb
    match i, hi0, hi with
    | 1, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h5]
      exact hO (reg m0 .rdi, 24) (by simp [objs]) (by simp)
    | 2, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h4]
      exact hO (reg m0 .rsi, 48) (by simp [objs]) (by simp)
    | 3, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h18]
      exact ⟨by decide, (hpre.1.2.2.2.2.1.1 "malloc" (by simp [runtimeSyms])).2.1, fun j hj => got_mine hpre hj⟩
  · simp only [List.mem_singleton] at hi
    subst hi
    rw [region_get hc 1] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h5]
    exact hpre.2.2.2.2.2.2.2.2.2.2.1

end

end

end ProverAsm.Bus.X64.LayoutTables.Concat
