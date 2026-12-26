module

public import ProverAsm.Bus.X64.LayoutTables.SD.Facts

/-!
# `state_derived`: the regions every cut has

Every cut's first seven regions are `rs0` and its label regions `labsAt` (`Std`): the frame, the `Flushes`
(RDI), the moved forms (RCX, R8), `malloc`'s GOT slot, `E::ONE` and `.LCPI1181_0`. Each of regions 1 to 6
is the function's to read (`Mine`): data memory at the entry, none of the runtime's, off the stack, apart
from the old buffers (`rsA_mine`, `got_mine`, `one_mine`, `lcpi_mine`); so a `Std` cut is a `StdCut` with
`N = 7` and the `Flushes` (`W = [1]`) apart from the GOT slots (`std_cut`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.SD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- A cut whose first regions are `rs0` and whose label regions are `labsAt`. -/
def Std (c : Cut2) : Bool := c.rs.take 7 == rs0 && c.labels == labsAt

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fP fF : FormRs}
  {tP tF : Option Node} {m0 : MachineData}

/-- **The regions read from RDI, RCX and R8 are the function's.** -/
theorem rsA_mine (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    {r : BitVec 64 × Nat} (hr : r ∈ rsA m0) {j : Nat} (hj : j < r.2) :
    NoWrap r.1 r.2 ∧ Mine (old bP bL) σ0 S m0 (r.1 + BitVec.ofNat 64 j) := by
  have hd := pre_disj h
  have hnw : NoWrap r.1 r.2 := hd.1 r (List.mem_append_left _ hr)
  have hd2 := hd.2
  simp only [rsA, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons] at hd2
  obtain ⟨h1, ⟨h2, ⟨h3, -⟩⟩⟩ := hd2
  have hst : Apart r.1 r.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    simp only [rsA, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h1 _ (.inr (.inr (.inl rfl)))
    · exact h2 _ (.inr (.inl rfl))
    · exact h3 _ (.inl rfl)
  have hin : ∀ i < r.2, InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := fun i hi => by
    unfold NoWrap at hnw
    unfold InRange
    rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
    exact hi
  refine ⟨hnw, mine_of_region hC (h.2.2.2.2.2.2.2.2.2.1 r hr).1 ⟨hnw, hst⟩
    (fun i hi => h.2.2.2.2.2.2.2.2.2.2.1 _ ⟨r, hr, hin i hi⟩) (fun i hi hx => ?_) hj⟩
  obtain ⟨b, hb, i', hi', he⟩ := InRegions.cases hx
  have hap := (pre_blk h (b := b) (List.mem_append_left _ (List.mem_append_left _ hb))).2.2.2.1 r hr
  have hnwb := (pre_blk h (b := b) (List.mem_append_left _ (List.mem_append_left _ hb))).2.2.1
  unfold Apart at hap
  unfold NoWrap at hnw hnwb
  have e1 := toNat_add_ofNat r.1 i (by omega)
  have e2 := toNat_add_ofNat b.1 i' (by omega)
  rw [he] at e1
  omega

/-- **The GOT slot is the function's to read.** -/
theorem got_mine (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) {i : Nat} (hi : i < 8) :
    Mine (old bP bL) σ0 S m0 (gotAddr "malloc" + BitVec.ofNat 64 i) := by
  have hgs := (pre_rt h).2.2.2.2.1
  have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  refine ⟨by rw [GotSlots.byte hgs hm hi]; rfl, (hgs.1 _ hm).2.2 i hi, (pre_rt h).2.2.2.2.2 _ hm i hi,
    fun hx => ?_⟩
  obtain ⟨b, hb, i', hi', he⟩ := InRegions.cases hx
  have hpb := pre_blk h (b := b) (List.mem_append_left _ (List.mem_append_left _ hb))
  have hnwb := hpb.2.2.1
  unfold NoWrap at hnwb
  have hin : InRange b.1 b.2 (gotAddr "malloc" + BitVec.ofNat 64 i) := by
    rw [he]
    unfold InRange
    rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
    exact hi'
  exact hgs.2.1 b hpb.1 "malloc" hm i hi hin

/-- `E::ONE`'s facts. -/
theorem one_facts (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) :
    EsAt m0.dmem oneAddr [eNew 1 0 0] ∧ OffStack m0 S oneAddr 24 ∧
      (∀ r ∈ rsA m0 ++ old bP bL, Apart oneAddr 24 r.1 r.2) ∧ ∀ i < 24, ¬ σ0.own (off oneAddr i) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 (oneLabel, eNew 1 0 0) (by simp)

/-- A region apart from the old buffers holds none of their bytes. -/
theorem not_old_of_apart (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) {a : BitVec 64} {n : Nat}
    (hnw : NoWrap a n) (hap : ∀ r ∈ old bP bL, Apart a n r.1 r.2) {i : Nat} (hi : i < n) :
    ¬InRegions (old bP bL) (a + BitVec.ofNat 64 i) := fun hx => by
  obtain ⟨b, hb, i', hi', he⟩ := InRegions.cases hx
  have hnwb := (pre_blk h (b := b) (List.mem_append_left _ (List.mem_append_left _ hb))).2.2.1
  have := hap b hb
  unfold Apart at this
  unfold NoWrap at hnw hnwb
  have e1 := toNat_add_ofNat a i (by omega)
  have e2 := toNat_add_ofNat b.1 i' (by omega)
  rw [he] at e1
  omega

/-- **`E::ONE` is the function's to read.** -/
theorem one_mine (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    {i : Nat} (hi : i < 24) : Mine (old bP bL) σ0 S m0 (oneAddr + BitVec.ofNat 64 i) := by
  obtain ⟨hes, hoff, hap, hown⟩ := one_facts h
  exact mine_of_region hC (esAt_mapped hes) hoff hown
    (fun j hj => not_old_of_apart h hoff.1 (fun r hr => hap r (List.mem_append_right _ hr)) hj) hi

/-- `.LCPI1181_0`'s facts. -/
theorem lcpi_facts (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) :
    Statement.TableAt m0 S (lcpi, wordsLE [0, 0, 8, 0]) ∧
      (∀ r ∈ rsA m0 ++ old bP bL, Apart r.1 r.2 lcpiAddr 32) ∧ ∀ i < 32, ¬ σ0.own (off lcpiAddr i) := by
  have hmem : (lcpi, wordsLE [0, 0, 8, 0]) ∈ stateDerivedRodata := List.mem_singleton_self _
  have ht := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hmem
  have hl : (wordsLE [0, 0, 8, 0]).length = 32 := rfl
  refine ⟨ht, fun r hr => ?_, fun i hi => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hmem i (by rw [hl]; exact hi)⟩
  have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r hr _ hmem
  rwa [hl] at this

/-- **`.LCPI1181_0` is the function's to read.** -/
theorem lcpi_mine (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    {i : Nat} (hi : i < 32) : Mine (old bP bL) σ0 S m0 (lcpiAddr + BitVec.ofNat 64 i) := by
  obtain ⟨⟨-, hmap, hnw, hap⟩, hapr, hown⟩ := lcpi_facts h
  have hl : (wordsLE [0, 0, 8, 0]).length = 32 := by decide
  rw [hl] at hmap hnw hap
  exact mine_of_region hC hmap ⟨hnw, hap⟩ hown (fun j hj => not_old_of_apart h hnw
    (fun r hr => by
      have := hapr r (List.mem_append_right _ hr)
      have e : lcpiAddr = (Kraken.label! (lcpi, wordsLE [0, 0, 8, 0]).1).toBitVec := rfl
      rw [e] at this
      unfold Apart at this ⊢
      omega) hj) hi

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fP fF : FormRs}
  {tP tF : Option Node} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {rel : Option (BitVec 64 → Prop)}
  {g : Nat → BitVec 64} {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem rs_get (hc : Std c = true) {i : Nat} (hi : i < 7) : c.rs[i]? = rs0[i]? := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, List.getElem?_take, if_pos hi]

omit [Host] in
theorem region_get (hc : Std c = true) {i : Nat} (hi : i < 7) :
    (c.regions g)[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  rw [Cut.regions_get, rs_get hc hi]

/-- **The bases of the regions every cut has.** -/
theorem base0 (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) c P g st rel) (hc : Std c = true) :
    g 17 = rspOf m0 - BitVec.ofNat 64 128 ∧ g 5 = reg m0 .rdi ∧ g 2 = reg m0 .rcx ∧ g 8 = reg m0 .r8 ∧
      g 18 = gotAddr "malloc" ∧ g 19 = oneAddr ∧ g 20 = lcpiAddr := by
  have hl : c.labels = labsAt := by simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  have hlab : ∀ l j, labsAt.lookup l = some j →
      (c.envAt k g st.data).base j = (Kraken.Labels.label! l).toBitVec :=
    fun l j h => hA.m.labels l j (by
      show c.S.labels.lookup l = _; simp only [Cut2.S, init]; rw [hl]; exact h)
  have h4 := hlab (gotLabel "malloc") 4 rfl
  have h5 := hlab oneLabel 5 rfl
  have h6 := hlab lcpi 6 rfl
  rw [Env.base_eq (env := c.envAt k g st.data) (region_get hc (i := 4) (by decide))] at h4
  rw [Env.base_eq (env := c.envAt k g st.data) (region_get hc (i := 5) (by decide))] at h5
  rw [Env.base_eq (env := c.envAt k g st.data) (region_get hc (i := 6) (by decide))] at h6
  exact ⟨base17 hA, hA.fixed.regs .rdi, hA.fixed.regs .rcx, hA.fixed.regs .r8, h4, h5, h6⟩

/-- **A moved form's word, loaded at a cut** whose dirty ranges are the frame's or born regions': as at the
entry. -/
theorem mv_load (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) c P g st rel) (hd : DirtyOk 128 c = true)
    {r : Nat} {a : BitVec 64} (hb : (c.envAt k g st.data).regions[r]? = some (a, 24)) (ha : (a, 24) ∈ rsA m0)
    {o : Nat} (ho : o + 8 ≤ 24) : (c.envAt k g st.data).load r o 8 = word m0.dmem (off a o) := by
  have hmine : ∀ i < 8, Mine (old bP bL) σ0 S m0 (a + BitVec.ofNat 64 (o + i)) := fun i hi =>
    (rsA_mine h hC ha (j := o + i) (by simp only; omega)).2
  refine load_of_bytes fun i hi => ?_
  rw [Env.base_eq hb, BitVec.add_assoc, ← BitVec.ofNat_add]
  show st.data.dmem.get? _ = _
  rw [mine_kept hC hA hd (hmine i hi), ← get?_of_word (fun j hj => ?_) hi, off, BitVec.add_assoc,
    ← BitVec.ofNat_add]
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (hmine j hj).1

/-- **A `Std` cut is standard**: `N = 7`, the `Flushes` apart from the GOT slots. -/
theorem std_cut (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) c P g st rel) (hc : Std c = true) :
    StdCut 128 7 [1] (old bP bL) σ0 S m0 c g := by
  obtain ⟨h17, h5, h2, h8, h18, h19, h20⟩ := base0 hA hc
  have hr : ∀ i (hi : i < 7), (c.regions g)[i]? = (rs0[i]?).map fun p => (g p.1, p.2) :=
    fun i hi => region_get hc hi
  have hA' : ∀ r ∈ rsA m0, ∀ j < r.2, NoWrap r.1 r.2 ∧ Mine (old bP bL) σ0 S m0 (r.1 + BitVec.ofNat 64 j) :=
    fun r hr j hj => rsA_mine h hC hr hj
  refine ⟨by rw [hr 0 (by decide), ← h17]; rfl, fun i b n hi0 hi hb => ?_, fun i hi b n hb => ?_,
    fun i hi => by simp only [List.mem_singleton] at hi; subst hi; decide⟩
  · rw [hr i hi] at hb
    match i, hi0, hi with
    | 1, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h5]
      have hm : (reg m0 .rdi, 48) ∈ rsA m0 := by simp [rsA]
      exact ⟨by decide, (hA' _ hm 0 (by simp)).1, fun j hj => (hA' _ hm j hj).2⟩
    | 2, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h2]
      have hm : (reg m0 .rcx, 24) ∈ rsA m0 := by simp [rsA]
      exact ⟨by decide, (hA' _ hm 0 (by simp)).1, fun j hj => (hA' _ hm j hj).2⟩
    | 3, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h8]
      have hm : (reg m0 .r8, 24) ∈ rsA m0 := by simp [rsA]
      exact ⟨by decide, (hA' _ hm 0 (by simp)).1, fun j hj => (hA' _ hm j hj).2⟩
    | 4, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h18]
      exact ⟨by decide, ((pre_rt h).2.2.2.2.1.1 "malloc" (by simp [runtimeSyms])).2.1, fun j hj => got_mine h hj⟩
    | 5, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h19]
      exact ⟨by decide, (one_facts h).2.1.1, fun j hj => one_mine h hC hj⟩
    | 6, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h20]
      exact ⟨by decide, (lcpi_facts h).1.2.2.1, fun j hj => lcpi_mine h hC hj⟩
  · simp only [List.mem_singleton] at hi
    subst hi
    rw [hr 1 (by decide)] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h5]
    exact (h.2.2.2.2.2.2.2.2.2.1 (reg m0 .rdi, 48) (List.mem_cons_self ..)).2


/-- **`.LCPI1181_0` is 32-byte aligned** at a `Std` cut. -/
theorem lcpi_bound (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) c P g st rel) (hc : Std c = true) {B : Cut2}
    (hB : Std B = true) {d : MachineData} : ∀ q ∈ lcpiAligned, (q.1.eval (B.envAt k g d)).toNat < q.2 := by
  intro q hq
  simp only [lcpiAligned, alignFactAt, List.mem_singleton] at hq
  subst hq
  have hb : (B.envAt k g d).base 6 = g 20 := Env.base_eq (env := B.envAt k g d) (region_get hB (by decide))
  show (BinOp.apply .and .W64 ((B.envAt k g d).base 6 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
  rw [hb, (base0 hA hc).2.2.2.2.2.2, show lcpiAddr + BitVec.ofInt 64 0 = lcpiAddr from BitVec.add_zero _]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := (lcpi_facts h).1.1.2
  have e : lcpiAddr = (Kraken.label! (lcpi, wordsLE [0, 0, 8, 0]).1).toBitVec := rfl
  rw [e]
  have h32 : Statement.tableAlign (lcpi, wordsLE [0, 0, 8, 0]).1 = 32 := by decide
  rw [h32] at this
  omega

end

end

end ProverAsm.Bus.X64.LayoutTables.SD
