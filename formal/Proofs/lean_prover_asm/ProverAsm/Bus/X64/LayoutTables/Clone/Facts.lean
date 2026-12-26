module

public import ProverAsm.Bus.X64.LayoutTables.Clone.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Clone.Tree
public import ProverAsm.Bus.X64.LayoutTables.Frame

/-!
# `clone_subtree`: memory and the entry state

The function's frame is 192 bytes (`Frame` with `F = 192` and no callee-only regions): its outer
memory `Out 192 []` the runtime's memory at the entry and the stack below the frame, its heap part
`Hp` the runtime's memory at the entry and what was not data memory then, where the clone's blocks
lie. The result, the GOT slots and the source's blocks are the function's to read (`Mine`): no cut's
dirty range reaches them, so the source stays at every cut (`src_at`).

Every cut's first four regions are `rs0`, its label regions the GOT slots and its dirty ranges on
the frame or born regions (`Std0`): their bases (`base0`), and with the source at region 4 a
standard cut (`std_cut`: `N = 5`, the result `W = [1]`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame

set_option Elab.async false

@[expose] public section

/-- A cut's first regions are `rs0`, its label regions the GOT slots, and its dirty ranges are on
the frame or born regions. -/
def Std0 (c : Cut2) : Bool :=
  c.rs.take 4 == rs0 && c.labels == [(gotLabel "malloc", 2), (gotLabel "memcpy", 3)] &&
    DirtyOk 192 c

/-! ## The entry state -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {h : Nat} {par : Option (BitVec 64 × Nat)}
  {n : Node} {m0 : MachineData}

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : ClonePre rt S σ0 h par n m0) :
    RtPre rt S σ0 m0 ∧ m0.df = false ∧ (rspOf m0).toNat % 16 = 8 ∧ reg m0 .rsi = n.addr ∧
      (reg m0 .rdx).toNat = h ∧ NodeAt m0.dmem h par n ∧ count n < 2 ^ 64 ∧
      Mapped m0.dmem (reg m0 .rdi) 24 ∧ (∀ b ∈ n.blocks, b ∈ σ0.live) ∧
      Regions σ0 m0 S ((reg m0 .rdi, 24) :: n.blocks) := hpre

theorem pre_rt (hpre : ClonePre rt S σ0 h par n m0) : RtPre rt S σ0 m0 := hpre.1

/-- **The frame's context.** -/
theorem ctx (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) : Ctx rt 192 S [] σ0 m0 :=
  ⟨pre_rt hpre, hS, fun _ h => (not_inRegions_nil h).elim⟩

/-- **The result is the function's** until the exit: its 24 bytes. -/
theorem res_mine (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) {i : Nat} (hi : i < 24) :
    Mine [] σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, hmap, -, ⟨hall, -⟩⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := hall (reg m0 .rdi, 24) List.mem_cons_self
  exact mine_of_region (ctx hpre hS) hmap hoff hown (fun _ _ => not_inRegions_nil) hi

/-- A source block's bytes are data memory at the entry. -/
theorem src_mapped (hpre : ClonePre rt S σ0 h par n m0) {b : BitVec 64 × Nat} (hb : b ∈ n.blocks) :
    Mapped m0.dmem b.1 b.2 := by
  obtain ⟨hrt, -, -, -, -, -, -, -, hlive, -⟩ := pre_parts hpre
  exact (hrt.2.2.1.2.2 b (hlive b hb)).1

/-- **The source's blocks are the function's to read.** -/
theorem src_mine (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) {b : BitVec 64 × Nat}
    (hb : b ∈ n.blocks) {i : Nat} (hi : i < b.2) : Mine [] σ0 S m0 (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hall, -⟩⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := hall b (List.mem_cons_of_mem _ hb)
  exact mine_of_region (ctx hpre hS) (src_mapped hpre hb) hoff hown (fun _ _ => not_inRegions_nil) hi

omit [Host] in
/-- A GOT slot of `syms` is a runtime slot. -/
theorem syms_runtime {l : Label} (hl : l ∈ syms) : l ∈ runtimeSyms := by
  simp only [syms, List.mem_cons, List.not_mem_nil] at hl
  rcases hl with rfl | rfl | hl <;> simp_all [runtimeSyms]

/-- **The GOT slots are the function's to read.** -/
theorem got_mine (hpre : ClonePre rt S σ0 h par n m0) {l : Label} (hl : l ∈ syms) {i : Nat}
    (hi : i < 8) : Mine [] σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hrt, -⟩ := pre_parts hpre
  have hm := syms_runtime hl
  exact ⟨by rw [GotSlots.byte hrt.2.2.2.2.1 hm hi]; rfl, (hrt.2.2.2.2.1.1 _ hm).2.2 i hi,
    hrt.2.2.2.2.2 _ hm i hi, not_inRegions_nil⟩

end

/-! ## The regions every cut has -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem rs_get (hc : Std0 c = true) {i : Nat} (hi : i < 4) : c.rs[i]? = rs0[i]? := by
  simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1.1, List.getElem?_take, if_pos hi]

theorem region_get (hc : Std0 c = true) {d : MachineData} {i : Nat} (hi : i < 4) :
    (c.envAt k g d).regions[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  show (c.regions g)[i]? = _
  rw [Cut.regions_get, rs_get hc hi]

omit [Host] in
theorem std0_dirty (hc : Std0 c = true) : DirtyOk 192 c = true := by
  simp only [Std0, Bool.and_eq_true] at hc
  exact hc.2

/-- **The bases of the regions every cut has.** -/
theorem base0 (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) :
    g 17 = rspOf m0 - BitVec.ofNat 64 192 ∧ g 5 = reg m0 .rdi ∧ g 18 = gotAddr "malloc" ∧
      g 19 = gotAddr "memcpy" := by
  have hl : c.labels = [(gotLabel "malloc", 2), (gotLabel "memcpy", 3)] := by
    simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2
  have hlab : ∀ l j, [(gotLabel "malloc", 2), (gotLabel "memcpy", 3)].lookup l = some j →
      (c.envAt k g st.data).base j = (Kraken.Labels.label! l).toBitVec :=
    fun l j hj => hA.m.labels l j (by
      show c.S.labels.lookup l = _; simp only [Cut2.S, init]; rw [hl]; exact hj)
  have h2 := hlab (gotLabel "malloc") 2 rfl
  have h3 := hlab (gotLabel "memcpy") 3 rfl
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 2) (by decide))] at h2
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 3) (by decide))] at h3
  exact ⟨base17 hA, hA.fixed.regs .rdi, h2, h3⟩

/-- Two `Std0` cuts with the same ghosts have the same first four regions. -/
theorem region_same {c' : Cut2} (hc : Std0 c = true) (hc' : Std0 c' = true) {d d' : MachineData}
    {i : Nat} (hi : i < 4) : (c'.envAt k g d').regions[i]? = (c.envAt k g d).regions[i]? := by
  rw [region_get hc' hi, region_get hc hi]

/-- **A `Std0` cut is standard**, its region 4 (if any) a block of the source. -/
theorem std_cut (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true)
    (hsrc : ∀ x sz, c.rs[4]? = some (x, sz) → x = 4 ∧ (n.addr, sz) ∈ n.blocks ∧ 0 < sz) :
    StdCut 192 5 [1] [] σ0 S m0 c g := by
  obtain ⟨h17, h5, h18, h19⟩ := base0 hA hc
  obtain ⟨hrt, -, -, hrsi, -, -, -, -, -, ⟨hall, -⟩⟩ := pre_parts hpre
  have hreg : ∀ i, i < 4 → (c.regions g)[i]? = (rs0[i]?).map fun p => (g p.1, p.2) :=
    fun i hi => region_get (k := k) (d := st.data) hc hi
  refine ⟨by rw [hreg 0 (by decide), ← h17]; rfl, fun i b sz hi0 hi hb => ?_, fun i hi b sz hb => ?_,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; decide⟩
  · match i, hi0, hi with
    | 1, _, _ =>
      rw [hreg 1 (by decide)] at hb
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h5]
      exact ⟨by decide, (hall _ List.mem_cons_self).1.1, fun j hj => res_mine hpre hS hj⟩
    | 2, _, _ =>
      rw [hreg 2 (by decide)] at hb
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h18]
      exact ⟨by decide, (hrt.2.2.2.2.1.1 _ (syms_runtime (by simp [syms]))).2.1,
        fun j hj => got_mine hpre (by simp [syms]) hj⟩
    | 3, _, _ =>
      rw [hreg 3 (by decide)] at hb
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h19]
      exact ⟨by decide, (hrt.2.2.2.2.1.1 _ (syms_runtime (by simp [syms]))).2.1,
        fun j hj => got_mine hpre (by simp [syms]) hj⟩
    | 4, _, _ =>
      rw [Cut.regions_get] at hb
      obtain ⟨⟨x, sz'⟩, hx, he⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨rfl, hblk, hpos⟩ := hsrc x sz' hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have h4 : g 4 = n.addr := (hA.fixed.regs .rsi).trans hrsi
      rw [h4]
      obtain ⟨⟨hnw, -⟩, -, -⟩ := hall _ (List.mem_cons_of_mem _ hblk)
      exact ⟨hpos, hnw, fun j hj => src_mine hpre hS hblk hj⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    rw [hreg 1 (by decide)] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h5]
    exact (hall _ List.mem_cons_self).2.2

/-- **The source at every cut.** -/
theorem src_at (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) :
    NodeAt st.data.dmem h par n :=
  nodeAt_congr h (pre_parts hpre).2.2.2.2.2.1 fun p hp => by
    obtain ⟨b, hb, hr⟩ := Classical.byContradiction hp
    have hoff := (pre_parts hpre).2.2.2.2.2.2.2.2.2.1 b (List.mem_cons_of_mem _ hb)
    unfold OffStack NoWrap at hoff
    unfold InRange at hr
    rw [BitVec.toNat_sub] at hr
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b.1) (a := p) (n := b.2) (by omega) (by omega)
    exact mine_kept (ctx hpre hS) hA (std0_dirty hc) (src_mine hpre hS hb hi)

/-- `112(%rsp)`, the frame's offset 120, is 16-byte aligned at a `Std0` cut. -/
theorem align_ok (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) (hc : Std0 c = true)
    {d : MachineData} (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 192) :
    ∀ q ∈ valAligned, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  obtain ⟨hS0, hS1⟩ := (ctx hpre hS).stack
  have h16 := (pre_parts hpre).2.2.1
  have hb : (c.envAt k g d).base 0 = rspOf m0 - BitVec.ofNat 64 192 := by
    rw [Env.base_eq (region_get (k := k) (g := g) (d := d) hc (i := 0) (by decide))]
    exact h17
  have hlo := rsp_sub (x := rspOf m0) (n := 192) (by omega)
  intro q hq
  simp only [valAligned, alignFactAt, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  show (BinOp.apply .and .W64 ((c.envAt k g d).base 0 + BitVec.ofInt 64 120) (BitVec.ofNat 64 15)).toNat < 1
  rw [and15_toNat, hb, show BitVec.ofInt 64 120 = BitVec.ofNat 64 120 from rfl,
    toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
  omega

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
