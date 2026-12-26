module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Cuts
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Order
public import ProverAsm.Bus.X64.Coarsen.Push
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `stack_offsets`: the memory its cuts share

As `gkr::coarsen`'s (`ProverAsm.Bus.X64.Coarsen.Facts`, whose generic lemmas this proof uses), with
the frame 80 bytes below the return address. The function's outer memory `Out` is the runtime's
memory at the entry and the stack below the frame; its heap part `Hp` the runtime's memory at the
entry and what was not data memory then (the two buffers it allocates). A byte it only reads (`Mine`:
`sizes`, the GOT slots, the constant pools, the result until the exit) is data memory at the entry,
not the runtime's and not on the stack: no cut's dirty range reaches it (`mine_kept`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-! ## Memory -/

/-- The function's outer memory: the runtime's at the entry and the stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 80) a

/-- The heap part of the frame: the runtime's memory at the entry and what was not data memory
then. -/
def Hp (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => σ0.own a ∨ Unm m0 a

/-- A byte the function only reads: data memory at the entry, not the runtime's, not the stack's. -/
def Mine (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a

/-- A cut's dirty ranges are on the frame (region 0, its 88 bytes) or on born regions, each within
its region. -/
def DirtyOk (c : Cut2) : Bool :=
  c.rs[0]? == some (17, 88) && c.dirty.all fun q =>
    (q.1 == 0 || c.born.contains q.1) && decide (q.2.2 ≤ sizeAt c.toCut q.1)

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {sizes : List Nat} {m0 : MachineData}

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : StackOffsetsPre rt S σ0 sizes m0) :
    RtPre rt S σ0 m0 ∧ Mapped m0.dmem (reg m0 .rdi) 32 ∧ UsizesAt m0.dmem (reg m0 .rsi) sizes ∧
      (reg m0 .rdx).toNat = sizes.length ∧ (∀ s ∈ sizes, s < 64) ∧
      (sizes.map (2 ^ ·)).sum < 2 ^ 64 ∧ 8 * sizes.length < 2 ^ 63 ∧
      Regions σ0 m0 S [(reg m0 .rdi, 32), (reg m0 .rsi, 8 * sizes.length)] ∧
      PoolsAt σ0 S [(reg m0 .rdi, 32), (reg m0 .rsi, 8 * sizes.length)] m0 ∧ m0.df = false := by
  unfold StackOffsetsPre at hpre; exact hpre

/-- The entry state's runtime precondition. -/
theorem pre_rt (hpre : StackOffsetsPre rt S σ0 sizes m0) : RtPre rt S σ0 m0 :=
  (pre_parts hpre).1

/-- The GOT slots of `stackOffsetsGot`, the runtime's (`RtPre`'s `GotSlots`), apart from the
stack and the areas, none of them the runtime's. -/
theorem pre_got (hpre : StackOffsetsPre rt S σ0 sizes m0) :
    GotAt m0 S ([(reg m0 .rdi, 32), (reg m0 .rsi, 8 * sizes.length)].filter fun r => 0 < r.2)
      stackOffsetsGot ∧ ∀ l ∈ stackOffsetsGot, ∀ i < 8, ¬σ0.own (off (gotAddr l) i) :=
  gotAt_of_regions (pre_parts hpre).1 (pre_parts hpre).2.2.2.2.2.2.2.1 (by decide)

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : StackOffsetsPre rt S σ0 sizes m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨(pre_rt hpre).1.1, (pre_rt hpre).1.2.1⟩

/-- The stack's bytes are data memory at the entry and not the runtime's. -/
theorem stack_ok (hpre : StackOffsetsPre rt S σ0 sizes m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) hS0
  refine ⟨?_, (pre_rt hpre).2.2.2.1 a h⟩
  unfold scratchRet at h
  rw [inRange_iff (by omega), hlo] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  exact (pre_rt hpre).1.2.2 i hi

/-- The frame's 88 bytes, from 80 below the entry's RSP. -/
theorem frame_stack (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 80 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratchRet
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
  omega

/-- A frame byte: data memory at the entry, not the runtime's, not outer memory. -/
theorem frame_ok (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 80 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hm, ho⟩ := stack_ok hpre (frame_stack hpre hS h1 h2)
  refine ⟨hm, ho, fun h => h.elim ho fun h => ?_⟩
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at h
  omega

/-- The outer memory is the runtime's at the entry or on the stack. -/
theorem out_cases (hpre : StackOffsetsPre rt S σ0 sizes m0) {a : BitVec 64} (h : Out σ0 S m0 a) :
    σ0.own a ∨ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine h.imp id fun h => ?_
  unfold scratchRet
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h ⊢
  omega

/-- The outer memory is the runtime's or the scratch stack. -/
theorem out_scratch (hpre : StackOffsetsPre rt S σ0 sizes m0) {a : BitVec 64} (h : Out σ0 S m0 a) :
    σ0.own a ∨ scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine h.imp id fun h => ?_
  unfold scratch
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h ⊢
  omega

/-- The frame's 80 bytes below RSP are scratch. -/
theorem frame_scratch (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) {a : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 80) 80 a) : scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratch
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
  omega

/-- A byte the function only reads is not outer memory. -/
theorem Mine.not_out (hpre : StackOffsetsPre rt S σ0 sizes m0) {a : BitVec 64} (h : Mine σ0 S m0 a) :
    ¬Out σ0 S m0 a := fun ho => (out_cases hpre ho).elim h.2.1 h.2.2

omit [Host] in
/-- A byte the function only reads is not where the entry had no data memory. -/
theorem Mine.not_unm {a : BitVec 64} (h : Mine σ0 S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- A range of bytes at the entry that is data memory, none the runtime's, off the stack. -/
theorem mine_of_region (hpre : StackOffsetsPre rt S σ0 sizes m0) {b : BitVec 64} {n : Nat}
    (hmap : Mapped m0.dmem b n) (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ0.own (off b i))
    {i : Nat} (hi : i < n) : Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hnw, hap⟩ := hoff
  refine ⟨hmap i hi, hown i hi, fun hs => ?_⟩
  unfold scratchRet at hs
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0,
    toNat_add_ofNat _ _ (by omega)] at hs
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
  omega

/-! ## The inputs -/

omit [Host] in
/-- The `usize`s' bytes are data memory. -/
theorem usizes_mapped {d : DataMem} {a : BitVec 64} {ns : List Nat} (h : UsizesAt d a ns) :
    Mapped d a (8 * ns.length) := by
  intro i hi
  have := ProverAsm.Bus.X64.bytes_of_usizeAt (h.2 (i / 8) (by omega)) (i % 8) (by omega)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this
  rw [this]; rfl

/-- **`sizes` is the function's to read**: its bytes. -/
theorem sizes_mine (hpre : StackOffsetsPre rt S σ0 sizes m0) {i : Nat} (hi : i < 8 * sizes.length) :
    Mine σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, hs, -, -, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨hoff, hown⟩ := hall (reg m0 .rsi, 8 * sizes.length) (by simp)
  exact mine_of_region hpre (usizes_mapped hs) hoff hown.1 hi

/-- **The result is the function's** until the exit: its 32 bytes. -/
theorem res_mine (hpre : StackOffsetsPre rt S σ0 sizes m0) {i : Nat} (hi : i < 32) :
    Mine σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨-, hmap, -, -, -, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨hoff, hown⟩ := hall (reg m0 .rdi, 32) (by simp)
  exact mine_of_region hpre hmap hoff hown.1 hi

/-- **A GOT slot is the function's to read.** -/
theorem got_mine (hpre : StackOffsetsPre rt S σ0 sizes m0) {l : Label} (hl : l ∈ stackOffsetsGot)
    {i : Nat} (hi : i < 8) : Mine σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hgot, hgown⟩ := pre_got hpre
  obtain ⟨-, hnw, hap, -⟩ := hgot.1 l hl
  exact mine_of_region hpre (GotAt.mapped hgot hl) ⟨hnw, hap⟩ (hgown l hl) hi

/-- **A constant pool is the function's to read.** -/
theorem pool_mine (hpre : StackOffsetsPre rt S σ0 sizes m0) {p : Label × List Nat}
    (hp : p ∈ poolWords) {i : Nat} (hi : i < 8 * p.2.length) :
    Mine σ0 S m0 (labelAddr p.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨hpools, -⟩, -⟩ := pre_parts hpre
  obtain ⟨hw, hoff, -, -, hown⟩ := hpools p hp
  exact mine_of_region hpre (usizes_mapped hw) hoff hown hi

/-- The `8 n` bytes of `sizes` fit below `2^64`. -/
theorem len8 (hpre : StackOffsetsPre rt S σ0 sizes m0) : 8 * sizes.length < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨⟨hnw, hap⟩, -⟩ := hall (reg m0 .rsi, 8 * sizes.length) (by simp)
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
  simp only at hnw hap
  omega

/-! ## Dirty ranges -/

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- The frame's base. -/
theorem base17 {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st rel) :
    g 17 = rspOf m0 - BitVec.ofNat 64 80 := by
  rw [← hA.fixed.base]; bv_omega

/-- **A dirty byte** is on the stack, the runtime's at the entry, or was not data memory then. -/
theorem dirty_cases (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : DirtyOk c = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) c.dirty a) : scratchRet m0 S a ∨ σ0.own a ∨ Unm m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  simp only [DirtyOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at hc
  obtain ⟨hrs, hd⟩ := hc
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
    rw [base17 hA, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h1 h2
    exact .inl (frame_stack hpre hS (by omega) (by omega))
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    rcases hA.born q.1 hborn b sz hb' i hi with h | h
    · exact (out_cases hpre h).elim (fun h => .inr (.inl h)) .inl
    · exact .inr (.inr (by unfold Unm; rw [h]; rfl))

/-- **A byte the function only reads is as at the entry.** -/
theorem mine_kept (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : DirtyOk c = true) {a : BitVec 64}
    (ha : Mine σ0 S m0 a) : st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · rcases dirty_cases hpre hS hA hc h with h | h | h
    · exact ha.2.2 h
    · exact ha.2.1 h
    · exact ha.not_unm h
  · exact h.elim ha.2.1 ha.not_unm
  · exact ha.not_out hpre h
  · exact ha.not_unm h

/-! ## The runtime along the function -/

/-- The runtime owns no byte the function only reads. -/
theorem mine_not_own {σ : RtState} {d : MachineData} (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ d) {a : BitVec 64}
    (h : Mine σ0 S m0 a) : ¬σ.own a := fun ho =>
  (hrt.2.2 a ho).elim h.2.1 h.not_unm

/-- The runtime owns no frame byte. -/
theorem frame_not_own (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) {σ : RtState}
    {d : MachineData} (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ d) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 80 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : ¬σ.own a :=
  fun ho => by
    obtain ⟨hm, hn, -⟩ := frame_ok hpre hS h1 h2
    rcases hrt.2.2 a ho with h | h
    · exact hn h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- The ranges of a leaf's writes in the frame: region 0, within its 88 bytes. -/
def FrOnly (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ 88)

/-- **A byte of a frame range.** -/
theorem inLim_frame {rel : Option (BitVec 64 → Prop)}
    (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st rel) (hrs0 : c.rs[0]? = some (17, 88))
    {lim : List (Nat × Nat × Nat)} (hl : FrOnly lim = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) lim a) :
    (rspOf m0).toNat - 80 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  simp only [FrOnly, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  obtain ⟨hq0, hq88⟩ := hl q hq
  rw [hq0, Cut.regions_get, hrs0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  have hS80 : 80 ≤ (rspOf m0).toNat := by omega
  rw [base17 hA, ProverAsm.Commit.X64.toNat_sub_ofNat hS80] at h1 h2
  exact ⟨by omega, by omega⟩

/-- **The runtime across a leaf** that writes the frame only. -/
theorem rtAt_leaf (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hrs0 : c.rs[0]? = some (17, 88))
    {st' : MachineState} {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : FrOnly lim = true)
    {σ : RtState} (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ st.data) : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ st'.data :=
  hrt.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (fun a ha => by
    obtain ⟨h1, h2⟩ := inLim_frame hpre hS hA hrs0 hl ha
    exact frame_not_own hpre hS hrt h1 h2) fun l hl' i hi ha => by
    obtain ⟨h1, h2⟩ := inLim_frame hpre hS hA hrs0 hl ha
    exact (pre_rt hpre).2.2.2.2.2 l hl' i hi (frame_stack hpre hS h1 h2)

/-! ## The stack of a callee -/

variable {Sr : Nat}

/-- A callee's stack, entered 80 bytes below the entry's RSP with `Sr` bytes, is the function's. -/
theorem callee_stack (hpre : StackOffsetsPre rt S σ0 sizes m0) (hSr : Sr + 80 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 80) {a : BitVec 64} (ha : scratchRet d Sr a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 72 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h80 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 80 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 80 - Sr :=
    by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h80]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack: below the frame, the function's outer memory. -/
theorem callee_scratch (hpre : StackOffsetsPre rt S σ0 sizes m0) (hSr : Sr + 80 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 80) {a : BitVec 64} (ha : scratch d Sr a) :
    Out σ0 S m0 a ∧ a.toNat < (rspOf m0).toNat - 80 ∧ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h80 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 80 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 80 - Sr :=
    by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h80]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr ?_, by omega, ?_⟩
  · rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega

/-- **A callee's runtime precondition**, entered 80 bytes below the entry's RSP. -/
theorem callee_rtPre (hpre : StackOffsetsPre rt S σ0 sizes m0) (hSr : Sr + 80 ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 80)
    (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h80 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  refine ⟨⟨by rw [hd, h80]; omega, by rw [hd, h80]; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1.1,
    fun a ha ho => ?_, hrt.got,
    fun l hl i hi h => (pre_rt hpre).2.2.2.2.2 l hl i hi (callee_stack hpre hSr hd h).1⟩
  · have hmap := (pre_rt hpre).1.2.2 (S - 80 - Sr + i) (by omega)
    have hsc : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 80 - Sr + i)) := by
      unfold scratchRet InRange
      have hcan : ∀ x y : BitVec 64, x + y - x = y := fun x y => by bv_omega
      rw [hcan, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show S - 80 - Sr + i < 2 ^ 64 by omega)]
      omega
    have := hk.getRt (stack_ok hpre hsc).2 hmap
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 80 - Sr + i) =
        rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [hd, toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0,
        toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h80]; omega),
        ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h80]
      omega
    rwa [he] at this
  · obtain ⟨hs, -⟩ := callee_stack hpre hSr hd ha
    obtain ⟨hm, hn⟩ := stack_ok hpre hs
    rcases hrt.2.2 a ho with h | h
    · exact hn h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
