module

public import ProverAsm.Bus.X64.LayoutTables.Clone.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Clone.Tree
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `clone_subtree`: memory and the entry state

The function's outer memory `Out` is the runtime's memory at the entry and the stack below the
frame (192 bytes below the entry's RSP); its heap part `Hp` the runtime's memory at the entry and
what was not data memory then, where the clone's blocks lie. A byte the function only reads
(`Mine`: the result, the GOT slots, the source's blocks) is data memory at the entry, not the
runtime's and not on the stack: no cut's dirty range reaches it (`mine_kept`), so the source stays
at every cut (`src_at`).

Every cut's first four regions are `rs0` and its label regions the GOT slots (`Std0`): their bases
(`base0`) and what each is (`reg0_cases`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## Memory -/

/-- The function's outer memory: the runtime's at the entry and the stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 192) a

/-- The heap part of the frame: the runtime's memory at the entry and what was not data memory then,
where the blocks the function allocates lie. -/
def Hp (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => σ0.own a ∨ Unm m0 a

/-- A byte the function only reads: data memory at the entry, not the runtime's, not the stack's. -/
def Mine (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a

/-- Ranges on the frame (region 0), the result (1) or born regions, each within its region. -/
def LimOk (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 || q.1 == 1 || c.born.contains q.1) && decide (q.2.2 ≤ sizeAt c.toCut q.1)

/-- A cut's first regions are `rs0`, its label regions the GOT slots, and its dirty ranges are on
the frame, the result or born regions. -/
def Std0 (c : Cut2) : Bool :=
  c.rs.take 4 == rs0 && c.labels == [(gotLabel "malloc", 2), (gotLabel "memcpy", 3)] &&
    LimOk c c.dirty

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

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : ClonePre rt S σ0 h par n m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨(pre_rt hpre).1.1, (pre_rt hpre).1.2.1⟩

/-- The stack's bytes are data memory at the entry and not the runtime's. -/
theorem stack_ok (hpre : ClonePre rt S σ0 h par n m0) {a : BitVec 64} (hs : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  refine ⟨?_, (pre_rt hpre).2.2.2.1 a hs⟩
  unfold scratchRet at hs
  rw [inRange_iff (by omega), hlo] at hs
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  exact (pre_rt hpre).1.2.2 i hi

/-- The frame's 200 bytes, from 192 below the entry's RSP. -/
theorem frame_stack (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 192 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A frame byte: data memory at the entry, not the runtime's, not outer memory. -/
theorem frame_ok (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 192 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hm, ho⟩ := stack_ok hpre (frame_stack hpre hS h1 h2)
  refine ⟨hm, ho, fun hc => hc.elim ho fun hc => ?_⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hc
  omega

/-- The outer memory is the runtime's at the entry or on the stack. -/
theorem out_cases (hpre : ClonePre rt S σ0 h par n m0) {a : BitVec 64} (ho : Out σ0 S m0 a) :
    σ0.own a ∨ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine ho.imp id fun ho => ?_
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at ho ⊢
  omega

/-- The outer memory is the runtime's at the entry or the scratch stack. -/
theorem out_scratch (hpre : ClonePre rt S σ0 h par n m0) {a : BitVec 64} (ho : Out σ0 S m0 a) :
    σ0.own a ∨ scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine ho.imp id fun ho => ?_
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at ho ⊢
  omega

/-- A byte the function only reads is not outer memory. -/
theorem Mine.not_out (hpre : ClonePre rt S σ0 h par n m0) {a : BitVec 64} (hm : Mine σ0 S m0 a) :
    ¬Out σ0 S m0 a := fun ho => (out_cases hpre ho).elim hm.2.1 hm.2.2

omit [Host] in
/-- A byte the function only reads is not where the entry had no data memory. -/
theorem Mine.not_unm {a : BitVec 64} (hm : Mine σ0 S m0 a) : ¬Unm m0 a := fun hu => by
  have := hm.1
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- A range of bytes at the entry that is data memory, none the runtime's, off the stack. -/
theorem mine_of_region (hpre : ClonePre rt S σ0 h par n m0) {b : BitVec 64} {k : Nat}
    (hmap : Mapped m0.dmem b k) (hoff : OffStack m0 S b k) (hown : ∀ i < k, ¬σ0.own (off b i))
    {i : Nat} (hi : i < k) : Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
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
theorem res_mine (hpre : ClonePre rt S σ0 h par n m0) {i : Nat} (hi : i < 24) :
    Mine σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, hmap, -, ⟨hall, -⟩⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := hall (reg m0 .rdi, 24) List.mem_cons_self
  exact mine_of_region hpre hmap hoff hown hi

/-- A source block's bytes are data memory at the entry. -/
theorem src_mapped (hpre : ClonePre rt S σ0 h par n m0) {b : BitVec 64 × Nat} (hb : b ∈ n.blocks) :
    Mapped m0.dmem b.1 b.2 := by
  obtain ⟨hrt, -, -, -, -, -, -, -, hlive, -⟩ := pre_parts hpre
  exact (hrt.2.2.1.2.2 b (hlive b hb)).1

/-- **The source's blocks are the function's to read.** -/
theorem src_mine (hpre : ClonePre rt S σ0 h par n m0) {b : BitVec 64 × Nat} (hb : b ∈ n.blocks)
    {i : Nat} (hi : i < b.2) : Mine σ0 S m0 (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hall, -⟩⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := hall b (List.mem_cons_of_mem _ hb)
  exact mine_of_region hpre (src_mapped hpre hb) hoff hown hi

/-- **The GOT slots are the function's to read.** -/
theorem got_mine (hpre : ClonePre rt S σ0 h par n m0) {l : Label} (hl : l ∈ syms) {i : Nat}
    (hi : i < 8) : Mine σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hrt, -⟩ := pre_parts hpre
  have hm : l ∈ runtimeSyms := by simp only [syms, List.mem_cons, List.not_mem_nil] at hl; rcases hl with rfl | rfl | h <;> simp_all [runtimeSyms]
  exact ⟨by rw [GotSlots.byte hrt.2.2.2.2.1 hm hi]; rfl, (hrt.2.2.2.2.1.1 _ hm).2.2 i hi,
    hrt.2.2.2.2.2 _ hm i hi⟩

end

/-! ## Dirty ranges and the regions every cut has -/

/-- A cut's ghost in its environment. -/
@[simp] theorem envAt_vars' [Host] (c : Cut2) (k : Nat) (g : Nat → BitVec 64) (d : MachineData)
    (j : Nat) : (c.envAt k g d).vars j = g j := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {c : Cut2}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem rs_get (hc : Std0 c = true) {i : Nat} (hi : i < 4) : c.rs[i]? = rs0[i]? := by
  simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1.1, List.getElem?_take, if_pos hi]

theorem region_get (hc : Std0 c = true) {d : MachineData} {i : Nat} (hi : i < 4) :
    (c.envAt k g d).regions[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  show (c.regions g)[i]? = _
  rw [Cut.regions_get, rs_get hc hi]

/-- The frame's base. -/
theorem base17 (hA : At2 k m0 192 (Out σ0 S m0) H c P g st) :
    g 17 = rspOf m0 - BitVec.ofNat 64 192 := by
  rw [← hA.fixed.base]; bv_omega

/-- **The bases of the regions every cut has.** -/
theorem base0 (hA : At2 k m0 192 (Out σ0 S m0) H c P g st) (hc : Std0 c = true) :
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

/-- **A byte of a range on the frame, the result or a born region** (a dirty byte, a leaf's write)
is on the stack, the result's, the runtime's at the entry, or was not data memory then. -/
theorem dirty_cases (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out σ0 S m0) H c P g st) (hc : Std0 c = true)
    {lim : List (Nat × Nat × Nat)} (hl : LimOk c lim = true) {a : BitVec 64}
    (hin : InLim (c.envAt k g st.data) lim a) :
    scratchRet m0 S a ∨ InRange (reg m0 .rdi) 24 a ∨ σ0.own a ∨ Unm m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨h17, h5, -⟩ := base0 hA hc
  simp only [LimOk, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.contains_eq_mem, decide_eq_true_eq] at hl
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  obtain ⟨hr, hsz⟩ := hl q hq
  rw [sizeAt_of hb'] at hsz
  have hnw := hA.wf.noWrap q.1 b sz hb
  rcases hr with (h0 | h1') | hborn
  · rw [h0] at hb'
    have := region_get (k := k) (g := g) (d := st.data) hc (i := 0) (by decide)
    rw [h0] at hb
    rw [this] at hb
    simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h17, rsp_sub (by omega)] at h1 h2
    exact .inl (frame_stack hpre hS (by omega) (by omega))
  · have := region_get (k := k) (g := g) (d := st.data) hc (i := 1) (by decide)
    rw [h1'] at hb
    rw [this] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 5) (a := a) (n := 24) (by omega) (by omega)
    rw [h5]
    exact .inr (.inl (inRange_add hi))
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    rcases hA.born q.1 hborn b sz hb' i hi with hh | hh
    · exact (out_cases hpre hh).elim (fun hh => .inr (.inr (.inl hh))) .inl
    · exact .inr (.inr (.inr (by unfold Unm; rw [hh]; rfl)))

/-- **A byte the function only reads, outside the result, is as at the entry.** -/
theorem mine_kept (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true) {a : BitVec 64}
    (ha : Mine σ0 S m0 a) (hr : ¬InRange (reg m0 .rdi) 24 a) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  have hl : LimOk c c.dirty = true := by
    simp only [Std0, Bool.and_eq_true] at hc
    exact hc.2
  refine hA.frame a fun hh => ?_
  rcases hh with hh | hh | hh | hh
  · rcases dirty_cases hpre hS hA hc hl hh with hh | hh | hh | hh
    · exact ha.2.2 hh
    · exact hr hh
    · exact ha.2.1 hh
    · exact ha.not_unm hh
  · exact hh.elim ha.2.1 ha.not_unm
  · exact ha.not_out hpre hh
  · exact ha.not_unm hh

/-- A source block is apart from the result. -/
theorem src_not_res (hpre : ClonePre rt S σ0 h par n m0) {b : BitVec 64 × Nat} (hb : b ∈ n.blocks)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬InRange (reg m0 .rdi) 24 p := fun hr => by
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hall, hpw⟩⟩ := pre_parts hpre
  exact not_apart_of hr hp (hall _ List.mem_cons_self).1.1 (hall _ (List.mem_cons_of_mem _ hb)).1.1
    ((List.pairwise_cons.mp hpw).1 b hb)

/-- **The source at every cut.** -/
theorem src_at (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true) :
    NodeAt st.data.dmem h par n :=
  nodeAt_congr h (pre_parts hpre).2.2.2.2.2.1 fun p hp => by
    obtain ⟨b, hb, hr⟩ := Classical.byContradiction hp
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b.1) (a := p) (n := b.2)
      (by have := (pre_parts hpre).2.2.2.2.2.2.2.2.2.1 b (List.mem_cons_of_mem _ hb); unfold InRange at hr; rw [BitVec.toNat_sub] at hr; unfold OffStack NoWrap at this; omega)
      (by have := (pre_parts hpre).2.2.2.2.2.2.2.2.2.1 b (List.mem_cons_of_mem _ hb); unfold InRange at hr; rw [BitVec.toNat_sub] at hr; unfold OffStack NoWrap at this; omega)
    exact mine_kept hpre hS hA hc (src_mine hpre hb hi) (src_not_res hpre hb hr)

/-- **The regions every cut has**: the frame, or bytes the function only reads. -/
theorem reg0_cases (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out σ0 S m0) H c P g st) (hc : Std0 c = true) {d : MachineData}
    {i : Nat} (hi : i < 4) {b : BitVec 64} {sz : Nat} (hb : (c.envAt k g d).regions[i]? = some (b, sz)) :
    (i = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 192 ∧ sz = 200) ∨
      (0 < i ∧ 0 < sz ∧ NoWrap b sz ∧ ∀ j < sz, Mine σ0 S m0 (b + BitVec.ofNat 64 j)) := by
  obtain ⟨h17, h5, h18, h19⟩ := base0 hA hc
  rw [region_get hc hi] at hb
  obtain ⟨hrt, -, -, -, -, -, -, -, -, ⟨hall, -⟩⟩ := pre_parts hpre
  have hgot : ∀ l ∈ syms, NoWrap (gotAddr l) 8 := fun l hl => by
    have hm : l ∈ runtimeSyms := by
      simp only [syms, List.mem_cons, List.not_mem_nil] at hl; rcases hl with rfl | rfl | hl <;> simp_all [runtimeSyms]
    exact (hrt.2.2.2.2.1.1 l hm).2.1
  match i, hi with
  | 0, _ =>
    simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl ⟨rfl, h17, rfl⟩
  | 1, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h5]
    exact .inr ⟨by decide, by decide, (hall _ List.mem_cons_self).1.1, fun j hj => res_mine hpre hj⟩
  | 2, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h18]
    exact .inr ⟨by decide, by decide, hgot _ (by simp [syms]), fun j hj => got_mine hpre (by simp [syms]) hj⟩
  | 3, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h19]
    exact .inr ⟨by decide, by decide, hgot _ (by simp [syms]), fun j hj => got_mine hpre (by simp [syms]) hj⟩

/-- The runtime owns no byte the function only reads. -/
theorem mine_not_own {σ : RtState} {d : MachineData} (hrt : RtOk rt σ0 m0 σ d) {a : BitVec 64}
    (hm : Mine σ0 S m0 a) : ¬σ.own a := fun ho =>
  (hrt.2 a ho).elim hm.2.1 hm.not_unm

/-- The runtime owns no frame byte. -/
theorem frame_not_own (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) {σ : RtState}
    {d : MachineData} (hrt : RtOk rt σ0 m0 σ d) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 192 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : ¬σ.own a :=
  fun ho => by
    obtain ⟨hm, hn, -⟩ := frame_ok hpre hS h1 h2
    rcases hrt.2 a ho with hh | hh
    · exact hn hh
    · unfold Unm at hh; rw [Option.isNone_iff_eq_none.mp hh] at hm; cases hm

/-- **The regions every cut has are not the runtime's.** -/
theorem reg0_not_own (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out σ0 S m0) H c P g st) (hc : Std0 c = true) {d : MachineData}
    {σ : RtState} {d' : MachineData} (hrt : RtOk rt σ0 m0 σ d') {i : Nat} (hi : i < 4)
    {b : BitVec 64} {sz : Nat} (hb : (c.envAt k g d).regions[i]? = some (b, sz)) {j : Nat}
    (hj : j < sz) : ¬σ.own (b + BitVec.ofNat 64 j) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rcases reg0_cases hpre hA hc hi hb with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
  · have hlo := rsp_sub (x := rspOf m0) (n := 192) (by omega)
    have hfr : (rspOf m0 - BitVec.ofNat 64 192 + BitVec.ofNat 64 j).toNat =
        (rspOf m0).toNat - 192 + j := by rw [toNat_add_ofNat _ _ (by omega), hlo]
    exact frame_not_own hpre hS hrt (by rw [hfr]; omega) (by rw [hfr]; omega)
  · exact mine_not_own hrt (hmine j hj)

/-- **The regions every cut has are data memory at the entry, none the runtime's.** -/
theorem reg0_ok (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out σ0 S m0) H c P g st) (hc : Std0 c = true) {d : MachineData}
    {i : Nat} (hi : i < 4) {b : BitVec 64} {sz : Nat} (hb : (c.envAt k g d).regions[i]? = some (b, sz)) :
    0 < sz ∧ ∀ j < sz, (m0.dmem.get? (b + BitVec.ofNat 64 j)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 j) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rcases reg0_cases hpre hA hc hi hb with ⟨-, rfl, rfl⟩ | ⟨-, hn, -, hmine⟩
  · have hlo := rsp_sub (x := rspOf m0) (n := 192) (by omega)
    refine ⟨by decide, fun j hj => ?_⟩
    have hfr : (rspOf m0 - BitVec.ofNat 64 192 + BitVec.ofNat 64 j).toNat =
        (rspOf m0).toNat - 192 + j := by rw [toNat_add_ofNat _ _ (by omega), hlo]
    obtain ⟨h1, h2, -⟩ := frame_ok hpre hS (a := rspOf m0 - BitVec.ofNat 64 192 + BitVec.ofNat 64 j)
      (by rw [hfr]; omega) (by rw [hfr]; omega)
    exact ⟨h1, h2⟩
  · exact ⟨hn, fun j hj => ⟨(hmine j hj).1, (hmine j hj).2.1⟩⟩

/-- Two `Std0` cuts with the same ghosts have the same first four regions. -/
theorem region_same {c' : Cut2} (hc : Std0 c = true) (hc' : Std0 c' = true) {d d' : MachineData}
    {i : Nat} (hi : i < 4) : (c'.envAt k g d').regions[i]? = (c.envAt k g d).regions[i]? := by
  rw [region_get hc' hi, region_get hc hi]

/-- The frame's region at a `Std0` cut. -/
theorem kept_frame (hA : At2 k m0 192 (Out σ0 S m0) H c P g st) (hc : Std0 c = true)
    {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 192, 200) := by
  rw [region_get hc (by decide), ← (base0 hA hc).1]
  rfl

/-- `112(%rsp)`, the frame's offset 120, is 16-byte aligned at a `Std0` cut. -/
theorem align_ok (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) (hc : Std0 c = true)
    {d : MachineData} (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 192) :
    ∀ q ∈ valAligned, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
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


/-- A block apart from the GOT slots holds none of their bytes. -/
theorem blk_not_got {b : BitVec 64} {sz : Nat} (hga : GotApart b sz) (hn : sz < 2 ^ 64) {j : Nat}
    (hj : j < sz) {l : Label} (hl : l ∈ runtimeSyms) {t : Nat} (ht : t < 8) :
    b + BitVec.ofNat 64 j ≠ gotAddr l + BitVec.ofNat 64 t := fun he =>
  hga l hl t ht (by rw [← he]; unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)

/-- **The frame and the result hold no GOT slot's byte.** -/
theorem reg01_not_got (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out σ0 S m0) H c P g st) (hc : Std0 c = true) {d : MachineData}
    {i : Nat} (hi : i < 2) {b : BitVec 64} {sz : Nat} (hb : (c.envAt k g d).regions[i]? = some (b, sz))
    {j : Nat} (hj : j < sz) {l : Label} (hl : l ∈ runtimeSyms) {t : Nat} (ht : t < 8) :
    b + BitVec.ofNat 64 j ≠ gotAddr l + BitVec.ofNat 64 t := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hrt, -, -, -, -, -, -, -, -, ⟨hall, -⟩⟩ := pre_parts hpre
  rcases reg0_cases hpre hA hc (by omega) hb with ⟨-, rfl, rfl⟩ | ⟨hi0, -, -, -⟩
  · have hlo := rsp_sub (x := rspOf m0) (n := 192) (by omega)
    have hfr : (rspOf m0 - BitVec.ofNat 64 192 + BitVec.ofNat 64 j).toNat =
        (rspOf m0).toNat - 192 + j := by rw [toNat_add_ofNat _ _ (by omega), hlo]
    intro he
    exact hrt.2.2.2.2.2 l hl t ht (he ▸ frame_stack hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega))
  · obtain rfl : i = 1 := by omega
    rw [region_get hc (by decide)] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [(base0 hA hc).2.1]
    exact blk_not_got (hall _ List.mem_cons_self).2.2 (by norm_num) hj hl ht

/-- The ranges on the frame, the result or a born region (from index 5), within their regions. -/
def LimW (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (decide (q.1 < 2) || decide (5 ≤ q.1)) && decide (q.2.2 ≤ sizeAt c.toCut q.1)

/-- **A leaf's ranges, on the frame, the result or a block, hold neither the runtime's memory nor a
GOT slot's byte.** -/
theorem lim_ok (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out σ0 S m0) H c P g st) (hc : Std0 c = true)
    {lim : List (Nat × Nat × Nat)} (hl : LimW c lim = true)
    {σ : RtState} {d' : MachineData} (hrt : RtOk rt σ0 m0 σ d')
    (hblk : ∀ r, 5 ≤ r → ∀ b sz, (c.envAt k g st.data).regions[r]? = some (b, sz) →
      sz < 2 ^ 64 ∧ GotApart b sz ∧ ∀ i < sz, ¬σ.own (b + BitVec.ofNat 64 i)) :
    ∀ a, InLim (c.envAt k g st.data) lim a →
      ¬σ.own a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t := by
  intro a ⟨q, hq, b, sz, hb, h1, h2⟩
  have hle := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hle
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [sizeAt_of hb'] at hle
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  rcases hle.1 with h2' | h5
  · exact ⟨reg0_not_own hpre hS hA hc hrt (by omega) hb hi,
      fun l hl t ht => reg01_not_got hpre hS hA hc h2' hb hi hl ht⟩
  · obtain ⟨hn, hga, hown⟩ := hblk q.1 h5 b sz hb
    exact ⟨hown i hi, fun l hl t ht => blk_not_got hga hn hi hl ht⟩

/-- **The runtime across a leaf** whose writes are on the frame, the result or blocks. -/
theorem rtOk_leaf (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out σ0 S m0) H c P g st) (hc : Std0 c = true) {Sy : SState}
    {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : LimW c lim = true)
    {σ : RtState} (hrt : RtOk rt σ0 m0 σ st.data)
    (hblk : ∀ r, 5 ≤ r → ∀ b sz, (c.envAt k g st.data).regions[r]? = some (b, sz) →
      sz < 2 ^ 64 ∧ GotApart b sz ∧ ∀ i < sz, ¬σ.own (b + BitVec.ofNat 64 i)) :
    RtOk rt σ0 m0 σ st'.data :=
  hrt.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf)
    (fun a ha => (lim_ok hpre hS hA hc hl hrt hblk a ha).1)
    (fun l hl' t ht ha => (lim_ok hpre hS hA hc hl hrt hblk _ ha).2 l hl' t ht rfl)

/-- The direction flag after a leaf: the cut's. -/
theorem df_leaf {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data) :
    st'.data.df = st.data.df :=
  hm.df

/-- **A leaf's byte of a word the cut knows** that the leaf did not write. -/
theorem known_byte (hA : At2 k m0 192 (Out σ0 S m0) H c P g st) {Sy : SState} {d' : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d') {w : Write} (hw : w ∈ c.words) {b : BitVec 64} {sz : Nat}
    (hb : (c.envAt k g st.data).regions[w.r]? = some (b, sz)) (hn : w.off + w.n ≤ sz)
    (hnone : ∀ i < w.n, findWrite w.r (w.off + i) Sy.mem = none) :
    ∀ i < w.n, d'.dmem.get? (b + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (c.envAt k g st.data)) i) := by
  intro i hi
  rw [hm.mem w.r b sz hb (w.off + i) (by omega)]
  unfold memByte
  rw [hnone i hi]
  have := hA.m.known w hw i hi
  rwa [Env.base_eq hb] at this

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
