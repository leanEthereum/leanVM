module

public import ProverAsm.Bus.X64.LayoutTables.Term.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `col` and `prod`: memory and the entry state

What `ColPre` and `ProdPre` share (`TermPre`), and the memory of a function with a frame of `F` bytes
below the return address that builds a `Form::term`.

The function's outer memory `Out` is the runtime's memory at the entry and the stack below the
frame; its heap part `Hp` the runtime's memory at the entry and what was not data memory then (the
blocks it allocates). A byte the function only reads, or writes only at its exit (`Mine`: the
result, `malloc`'s GOT slot, `E::ONE`, `E::GEN`), is data memory at the entry, not the runtime's and
not on the stack: no cut's dirty range reaches it (`mine_kept`).

Every cut's first five regions are `rs0` and its label regions `labsAt` (`Std0`): their bases
(`base0`) and what each is (`reg0_cases`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Term

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-! ## Memory -/

/-- The function's outer memory: the runtime's at the entry and the stack below the frame of `F` bytes. -/
def Out (F : Nat) (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - F) a

/-- The heap part of the frame: the runtime's memory at the entry and what was not data memory then,
where the blocks the function allocates lie. -/
def Hp (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => σ0.own a ∨ Unm m0 a

/-- A byte the function only reads: data memory at the entry, not the runtime's, not the stack's. -/
def Mine (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a

/-- Ranges on the frame (region 0) or on born regions, each within its region. -/
def LimOk (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 || c.born.contains q.1) && decide (q.2.2 ≤ sizeAt c.toCut q.1)

/-- A cut's dirty ranges are on the frame (region 0, the frame's `F + 8` bytes) or on born regions,
each within its region. -/
def DirtyOk (F : Nat) (c : Cut2) : Bool := c.rs[0]? == some (17, F + 8) && LimOk c c.dirty

/-- `E::ONE`'s and `E::GEN`'s addresses. -/
abbrev oneAddr [Kraken.Labels] : BitVec 64 := (Kraken.Labels.label! oneLabel).toBitVec
abbrev genAddr [Kraken.Labels] : BitVec 64 := (Kraken.Labels.label! genLabel).toBitVec

/-! ## The entry state -/

section
variable [Host] {rt : Runtime} {S F : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **What `col`'s and `prod`'s preconditions share**: `RtPre`, the direction flag clear, RSP 8 past a
multiple of 16, the return address not the runtime's, the result's 24 bytes, `E::ONE` and `E::GEN`. -/
def TermPre (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ (∀ i < 8, ¬ σ.own (off (rspOf m) i)) ∧
    Mapped m.dmem (reg m .rdi) 24 ∧ Regions σ m S [(reg m .rdi, 24)] ∧
    ConstsAt σ S [(reg m .rdi, 24)] [(oneLabel, eNew 1 0 0), (genLabel, eGen)] m

theorem _root_.ProverAsm.Bus.X64.LayoutTables.ColPre.term {σ : RtState} {m : MachineData}
    (h : ColPre rt S σ m) : TermPre rt S σ m :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem _root_.ProverAsm.Bus.X64.LayoutTables.ProdPre.term {σ : RtState} {m : MachineData}
    (h : ProdPre rt S σ m) : TermPre rt S σ m :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- A constant's facts. -/
def ConstOk (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) (x : E) : Prop :=
  EsAt m0.dmem a [x] ∧ OffStack m0 S a 24 ∧ Apart a 24 (reg m0 .rdi) 24 ∧ ∀ i < 24, ¬ σ0.own (off a i)

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : TermPre rt S σ0 m0) :
    RtPre rt S σ0 m0 ∧ m0.df = false ∧ (rspOf m0).toNat % 16 = 8 ∧
      Mapped m0.dmem (reg m0 .rdi) 24 ∧ Regions σ0 m0 S [(reg m0 .rdi, 24)] ∧
      GotSlots σ0 m0.dmem ∧ GotOffStack m0 S ∧
      ConstOk σ0 S m0 oneAddr (eNew 1 0 0) ∧ ConstOk σ0 S m0 genAddr eGen := by
  obtain ⟨h1, hdf, h16, -, hmap, hrs, hc⟩ := hpre
  have h1c := hc (oneLabel, eNew 1 0 0) (by simp)
  have h2c := hc (genLabel, eGen) (by simp)
  exact ⟨h1, hdf, h16, hmap, hrs, h1.2.2.2.2.1, h1.2.2.2.2.2,
    ⟨h1c.1, h1c.2.1, h1c.2.2.1 (reg m0 .rdi, 24) (by simp), h1c.2.2.2⟩,
    ⟨h2c.1, h2c.2.1, h2c.2.2.1 (reg m0 .rdi, 24) (by simp), h2c.2.2.2⟩⟩

theorem pre_rt (hpre : TermPre rt S σ0 m0) : RtPre rt S σ0 m0 := (pre_parts hpre).1

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : TermPre rt S σ0 m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨(pre_rt hpre).1.1, (pre_rt hpre).1.2.1⟩

/-- The stack's bytes are data memory at the entry and not the runtime's. -/
theorem stack_ok (hpre : TermPre rt S σ0 m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  refine ⟨?_, (pre_rt hpre).2.2.2.1 a h⟩
  unfold scratchRet at h
  rw [inRange_iff (by omega), hlo] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  exact (pre_rt hpre).1.2.2 i hi

/-- The frame's `F + 8` bytes, from `F` below the entry's RSP. -/
theorem frame_stack (hpre : TermPre rt S σ0 m0) (hS : F ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - F ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A frame byte: data memory at the entry, not the runtime's, not outer memory. -/
theorem frame_ok (hpre : TermPre rt S σ0 m0) (hS : F ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - F ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out F σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hm, ho⟩ := stack_ok hpre (frame_stack hpre hS h1 h2)
  refine ⟨hm, ho, fun h => h.elim ho fun h => ?_⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
  omega

/-- The outer memory is the runtime's at the entry or on the stack. -/
theorem out_cases (hpre : TermPre rt S σ0 m0) {a : BitVec 64} (h : Out F σ0 S m0 a) :
    σ0.own a ∨ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine h.imp id fun h => ?_
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at h ⊢
  omega

/-- The outer memory is the runtime's at the entry or the scratch stack. -/
theorem out_scratch (hpre : TermPre rt S σ0 m0) {a : BitVec 64} (h : Out F σ0 S m0 a) :
    σ0.own a ∨ scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine h.imp id fun h => ?_
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at h ⊢
  omega

/-- A byte the function only reads is not outer memory. -/
theorem Mine.not_out (hpre : TermPre rt S σ0 m0) {a : BitVec 64} (h : Mine σ0 S m0 a) :
    ¬Out F σ0 S m0 a := fun ho => (out_cases hpre ho).elim h.2.1 h.2.2

omit [Host] in
/-- A byte the function only reads is not where the entry had no data memory. -/
theorem Mine.not_unm {a : BitVec 64} (h : Mine σ0 S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- A range of bytes at the entry that is data memory, none the runtime's, off the stack. -/
theorem mine_of_region (hpre : TermPre rt S σ0 m0) {b : BitVec 64} {n : Nat}
    (hmap : Mapped m0.dmem b n) (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ0.own (off b i))
    {i : Nat} (hi : i < n) : Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hnw, hap⟩ := hoff
  refine ⟨hmap i hi, hown i hi, fun hs => ?_⟩
  unfold scratchRet at hs
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega)] at hs
  rw [rsp_sub hS0] at hap
  omega

/-- **The result is the function's** until the exit: its 24 bytes. -/
theorem res_mine (hpre : TermPre rt S σ0 m0) {i : Nat} (hi : i < 24) :
    Mine σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, hmap, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := hall (reg m0 .rdi, 24) (by simp)
  exact mine_of_region hpre hmap hoff hown hi

/-- **The GOT slot is the function's to read.** -/
theorem got_mine (hpre : TermPre rt S σ0 m0) {i : Nat} (hi : i < 8) :
    Mine σ0 S m0 (gotAddr "malloc" + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, hgs, hgo, -⟩ := pre_parts hpre
  have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  exact ⟨by rw [GotSlots.byte hgs hm hi]; rfl, (hgs.1 _ hm).2.2 i hi, hgo _ hm i hi⟩

/-- **A constant is the function's to read.** -/
theorem const_mine (hpre : TermPre rt S σ0 m0) {a : BitVec 64} {x : E} (hc : ConstOk σ0 S m0 a x)
    {i : Nat} (hi : i < 24) : Mine σ0 S m0 (a + BitVec.ofNat 64 i) :=
  mine_of_region hpre (esAt_mapped hc.1) hc.2.1 hc.2.2.2 hi

/-! ## Dirty ranges -/

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- The frame's base. -/
theorem base17 (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) :
    g 17 = rspOf m0 - BitVec.ofNat 64 F := by
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

/-- **A byte of a range on the frame or a born region** (a dirty byte, a leaf's write) is on the
stack, the runtime's at the entry, or was not data memory then. -/
theorem dirty_cases (hpre : TermPre rt S σ0 m0) (hS : F ≤ S)
    (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : DirtyOk F c = true)
    {lim : List (Nat × Nat × Nat)} (hl : LimOk c lim = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) lim a) : scratchRet m0 S a ∨ σ0.own a ∨ Unm m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  simp only [DirtyOk, LimOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at hc hl
  obtain ⟨hrs, -⟩ := hc
  have hd := hl
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  obtain ⟨hr, hsz⟩ := hd q hq
  rw [sizeAt_of hb'] at hsz
  have hnw := hA.wf.noWrap q.1 b sz hb
  rcases hr with h0 | hborn
  · rw [h0] at hb'
    rw [Cut.regions_get, hrs] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [base17 hA, rsp_sub (by omega)] at h1 h2
    exact .inl (frame_stack hpre hS (by omega) (by omega))
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    rcases hA.born q.1 hborn b sz hb' i hi with h | h
    · exact (out_cases hpre h).elim (fun h => .inr (.inl h)) .inl
    · exact .inr (.inr (by unfold Unm; rw [h]; rfl))

/-- **A byte the function only reads is as at the entry.** -/
theorem mine_kept (hpre : TermPre rt S σ0 m0) (hS : F ≤ S)
    (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : DirtyOk F c = true) {a : BitVec 64}
    (ha : Mine σ0 S m0 a) : st.data.dmem.get? a = m0.dmem.get? a := by
  have hl : LimOk c c.dirty = true := by
    simp only [DirtyOk, Bool.and_eq_true] at hc
    exact hc.2
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · rcases dirty_cases hpre hS hA hc hl h with h | h | h
    · exact ha.2.2 h
    · exact ha.2.1 h
    · exact ha.not_unm h
  · exact h.elim ha.2.1 ha.not_unm
  · exact ha.not_out hpre h
  · exact ha.not_unm h

/-- **A byte the function only reads, after a leaf** whose writes are on the frame or born regions,
is as at the entry. -/
theorem mine_leaf (hpre : TermPre rt S σ0 m0) (hS : F ≤ S)
    (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : DirtyOk F c = true) {Sy : SState}
    {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimOk c lim = true) {a : BitVec 64} (ha : Mine σ0 S m0 a) :
    st'.data.dmem.get? a = m0.dmem.get? a := by
  rw [← mine_kept hpre hS hA hc ha]
  refine hm.sameOutside_within hA.wf hw a fun h => ?_
  rcases dirty_cases hpre hS hA hc hl h with h | h | h
  · exact ha.2.2 h
  · exact ha.2.1 h
  · exact ha.not_unm h

end

/-! ## The regions every cut has -/

/-- A cut's ghost in its environment. -/
@[simp] theorem envAt_vars' [Host] (c : Cut2) (k : Nat) (g : Nat → BitVec 64) (d : MachineData)
    (j : Nat) : (c.envAt k g d).vars j = g j := rfl

/-- A cut whose first regions are `rs0` and whose label regions are `labsAt`. -/
def Std0 (F : Nat) (c : Cut2) : Bool := c.rs.take 5 == rs0 F && c.labels == labsAt

section
variable [Host] {k : Nat} {rt : Runtime} {S F : Nat} {σ0 : RtState} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem rs_get (hc : Std0 F c = true) {i : Nat} (hi : i < 5) : c.rs[i]? = (rs0 F)[i]? := by
  simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, List.getElem?_take, if_pos hi]

theorem region_get (hc : Std0 F c = true) {d : MachineData} {i : Nat} (hi : i < 5) :
    (c.envAt k g d).regions[i]? = ((rs0 F)[i]?).map fun p => (g p.1, p.2) := by
  show (c.regions g)[i]? = _
  rw [Cut.regions_get, rs_get hc hi]

/-- **The bases of the regions every cut has.** -/
theorem base0 (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 F c = true) :
    g 17 = rspOf m0 - BitVec.ofNat 64 F ∧ g 5 = reg m0 .rdi ∧ g 18 = gotAddr "malloc" ∧
      g 19 = oneAddr ∧ g 20 = genAddr := by
  have hl : c.labels = labsAt := by simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  have hlab : ∀ l j, labsAt.lookup l = some j →
      (c.envAt k g st.data).base j = (Kraken.Labels.label! l).toBitVec :=
    fun l j h => hA.m.labels l j (by
      show c.S.labels.lookup l = _; simp only [Cut2.S, init]; rw [hl]; exact h)
  have h2 := hlab (gotLabel "malloc") 2 rfl
  have h3 := hlab oneLabel 3 rfl
  have h4 := hlab genLabel 4 rfl
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 2) (by decide))] at h2
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 3) (by decide))] at h3
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 4) (by decide))] at h4
  exact ⟨base17 hA, hA.fixed.regs .rdi, h2, h3, h4⟩

/-- **The regions every cut has**: the frame, or bytes the function only reads. -/
theorem reg0_cases (hpre : TermPre rt S σ0 m0)
    (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 F c = true) {d : MachineData}
    {i : Nat} (hi : i < 5) {b : BitVec 64} {n : Nat} (h : (c.envAt k g d).regions[i]? = some (b, n)) :
    (i = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 F ∧ n = F + 8) ∨
      (0 < i ∧ 0 < n ∧ NoWrap b n ∧ ∀ j < n, Mine σ0 S m0 (b + BitVec.ofNat 64 j)) := by
  obtain ⟨h17, h5, h18, h19, h20⟩ := base0 hA hc
  rw [region_get hc hi] at h
  obtain ⟨-, -, -, -, ⟨hall, -⟩, hgs, -, hone, hgen⟩ := pre_parts hpre
  match i, hi with
  | 0, _ =>
    simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨rfl, h17, rfl⟩
  | 1, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h5]
    exact .inr ⟨by decide, by decide, (hall (reg m0 .rdi, 24) (by simp)).1.1,
      fun j hj => res_mine hpre hj⟩
  | 2, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h18]
    exact .inr ⟨by decide, by decide, (hgs.1 "malloc" (by simp [runtimeSyms])).2.1, fun j hj => got_mine hpre hj⟩
  | 3, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h19]
    exact .inr ⟨by decide, by decide, hone.2.1.1, fun j hj => const_mine hpre hone hj⟩
  | 4, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h20]
    exact .inr ⟨by decide, by decide, hgen.2.1.1, fun j hj => const_mine hpre hgen hj⟩

/-! ## The runtime along the function -/

/-- The runtime owns no byte the function only reads. -/
theorem mine_not_own {σ : RtState} {d : MachineData} (hrt : RtOk rt σ0 m0 σ d) {a : BitVec 64}
    (h : Mine σ0 S m0 a) : ¬σ.own a := fun ho =>
  (hrt.2 a ho).elim h.2.1 h.not_unm

/-- The runtime owns no frame byte. -/
theorem frame_not_own (hpre : TermPre rt S σ0 m0) (hS : F ≤ S) {σ : RtState}
    {d : MachineData} (hrt : RtOk rt σ0 m0 σ d) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - F ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : ¬σ.own a :=
  fun ho => by
    obtain ⟨hm, hn, -⟩ := frame_ok hpre hS h1 h2
    rcases hrt.2 a ho with h | h
    · exact hn h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **The regions every cut has are not the runtime's.** -/
theorem reg0_not_own (hpre : TermPre rt S σ0 m0) (hS : F ≤ S)
    (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 F c = true) {d : MachineData}
    {σ : RtState} {d' : MachineData} (hrt : RtOk rt σ0 m0 σ d') {i : Nat} (hi : i < 5)
    {b : BitVec 64} {n : Nat} (h : (c.envAt k g d).regions[i]? = some (b, n)) {j : Nat} (hj : j < n) :
    ¬σ.own (b + BitVec.ofNat 64 j) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rcases reg0_cases hpre hA hc hi h with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
  · have hlo := rsp_sub (x := rspOf m0) (n := F) (by omega)
    have hfr : (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - F + j :=
      by rw [toNat_add_ofNat _ _ (by omega), hlo]
    exact frame_not_own hpre hS hrt (by rw [hfr]; omega) (by rw [hfr]; omega)
  · exact mine_not_own hrt (hmine j hj)

/-- A block apart from the GOT slots holds none of their bytes. -/
theorem blk_not_got {b : BitVec 64} {n : Nat} (hga : GotApart b n) (hn : n < 2 ^ 64) {j : Nat}
    (hj : j < n) {l : Label} (hl : l ∈ runtimeSyms) {t : Nat} (ht : t < 8) :
    b + BitVec.ofNat 64 j ≠ gotAddr l + BitVec.ofNat 64 t := fun he =>
  hga l hl t ht (by rw [← he]; unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)

/-- **The frame and the result hold no GOT slot's byte.** -/
theorem reg01_not_got (hpre : TermPre rt S σ0 m0) (hS : F ≤ S)
    (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 F c = true) {d : MachineData}
    {i : Nat} (hi : i < 2) {b : BitVec 64} {n : Nat} (h : (c.envAt k g d).regions[i]? = some (b, n))
    {j : Nat} (hj : j < n) {l : Label} (hl : l ∈ runtimeSyms) {t : Nat} (ht : t < 8) :
    b + BitVec.ofNat 64 j ≠ gotAddr l + BitVec.ofNat 64 t := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨-, -, -, -, ⟨hall, -⟩, -, hgo, -⟩ := pre_parts hpre
  rcases reg0_cases hpre hA hc (by omega) h with ⟨-, rfl, rfl⟩ | ⟨hi0, -, -, -⟩
  · have hlo := rsp_sub (x := rspOf m0) (n := F) (by omega)
    have hfr : (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - F + j :=
      by rw [toNat_add_ofNat _ _ (by omega), hlo]
    intro he
    exact hgo l hl t ht (he ▸ frame_stack hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega))
  · obtain rfl : i = 1 := by omega
    rw [region_get hc (by decide)] at h
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(base0 hA hc).2.1]
    exact blk_not_got (hall (reg m0 .rdi, 24) (by simp)).2.2 (by norm_num) hj hl ht

/-- **A leaf's ranges, on the frame, the result or a block, hold neither the runtime's memory nor a
GOT slot's byte.** -/
theorem lim_ok (hpre : TermPre rt S σ0 m0) (hS : F ≤ S)
    (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 F c = true)
    {lim : List (Nat × Nat × Nat)}
    (hl : (lim.all fun q => (decide (q.1 < 2) || decide (5 ≤ q.1)) &&
      decide (q.2.2 ≤ sizeAt c.toCut q.1)) = true)
    {σ : RtState} {d' : MachineData} (hrt : RtOk rt σ0 m0 σ d')
    (hblk : ∀ r, 5 ≤ r → ∀ b n, (c.envAt k g st.data).regions[r]? = some (b, n) →
      n < 2 ^ 64 ∧ GotApart b n ∧ ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i)) :
    ∀ a, InLim (c.envAt k g st.data) lim a →
      ¬σ.own a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t := by
  intro a ⟨q, hq, b, sz, hb, h1, h2⟩
  have hle := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hle
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [sizeAt_of hb'] at hle
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  rcases hle.1 with h2 | h5
  · exact ⟨reg0_not_own hpre hS hA hc hrt (by omega) hb hi,
      fun l hl t ht => reg01_not_got hpre hS hA hc h2 hb hi hl ht⟩
  · obtain ⟨hn, hga, hown⟩ := hblk q.1 h5 b sz hb
    exact ⟨hown i hi, fun l hl t ht => blk_not_got hga hn hi hl ht⟩

/-- **The runtime across a leaf** whose writes are on the frame, the result or blocks. -/
theorem rtOk_leaf (hpre : TermPre rt S σ0 m0) (hS : F ≤ S)
    (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 F c = true) {Sy : SState}
    {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : (lim.all fun q => (decide (q.1 < 2) || decide (5 ≤ q.1)) &&
      decide (q.2.2 ≤ sizeAt c.toCut q.1)) = true)
    {σ : RtState} (hrt : RtOk rt σ0 m0 σ st.data)
    (hblk : ∀ r, 5 ≤ r → ∀ b n, (c.envAt k g st.data).regions[r]? = some (b, n) →
      n < 2 ^ 64 ∧ GotApart b n ∧ ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i)) :
    RtOk rt σ0 m0 σ st'.data :=
  hrt.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf)
    (fun a h => (lim_ok hpre hS hA hc hl hrt hblk a h).1)
    (fun l hl' t ht h => (lim_ok hpre hS hA hc hl hrt hblk _ h).2 l hl' t ht rfl)

/-- The direction flag after a leaf: the cut's. -/
theorem df_leaf {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data) :
    st'.data.df = st.data.df :=
  hm.df

/-- The frame's region at a `Std0` cut. -/
theorem kept_frame (hA : At2 k m0 F (Out F σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 F c = true)
    {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8) := by
  rw [region_get hc (by decide), ← (base0 hA hc).1]
  rfl

end

end

end ProverAsm.Bus.X64.LayoutTables.Term
