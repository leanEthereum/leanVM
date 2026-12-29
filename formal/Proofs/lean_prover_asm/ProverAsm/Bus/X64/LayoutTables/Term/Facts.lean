module

public import ProverAsm.Bus.X64.LayoutTables.Term.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# A frame's memory, and `col`'s and `prod`'s entry state

The memory of a function with a frame of `F` bytes below the return address, which calls the runtime and
the verifier's own functions from its leaves (`col`, `prod`, `Flushes::state_derived`, ...).

The function's outer memory `Out F xs` is the runtime's memory at the entry, the stack below the frame,
and the regions `xs` only its callees write (`Flushes::pair`'s `Flushes` and buffers); its heap part `Hp`
the runtime's memory at the entry and what was not data memory then (the blocks it allocates). A byte the
function only reads, or writes only at its exit (`Mine`), is data memory at the entry, none of the
runtime's, off the stack and off `xs`: no cut's dirty range reaches it (`mine_kept`). `Ctx` is what the
function's precondition gives of all this: the runtime's precondition, a frame inside the stack, `xs`
off the stack.

A cut's region 0 is the frame, its regions `1` to `N - 1` the function's to read (`Mine`), those of `W`
apart from the runtime's GOT slots, and its regions from `N` on blocks it allocated (`StdCut`), which a
function proves once from its precondition.

`col`'s and `prod`'s precondition share `TermPre`: every cut's first five regions are `rs0` and its label
regions `labsAt` (`Std0`), their bases `base0`, each a `StdCut` with `N = 5`, `W = [1]` (`std0_cut`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Term

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-! ## Memory -/

/-- The function's outer memory: the runtime's at the entry, the stack below the frame of `F` bytes, and the
regions `xs` its callees write. -/
def Out (F : Nat) (xs : List (BitVec 64 × Nat)) (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) :
    Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - F) a ∨ InRegions xs a

/-- The heap part of the frame: the runtime's memory at the entry and what was not data memory then,
where the blocks the function allocates lie. -/
def Hp (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => σ0.own a ∨ Unm m0 a

/-- A byte the function only reads: data memory at the entry, not the runtime's, not the stack's, not in
`xs`. -/
def Mine (xs : List (BitVec 64 × Nat)) (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a ∧ ¬InRegions xs a

/-- Ranges on the frame (region 0) or on born regions, each within its region. -/
def LimOk (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 || c.born.contains q.1) && decide (q.2.2 ≤ sizeAt c.toCut q.1)

/-- A cut's dirty ranges are on the frame (region 0, the frame's `F + 8` bytes) or on born regions,
each within its region. -/
def DirtyOk (F : Nat) (c : Cut2) : Bool := c.rs[0]? == some (17, F + 8) && LimOk c c.dirty

/-- A leaf's ranges: on the frame (region 0), on regions of `W`, or on regions from `N` on, each within its
region. -/
def WriteOk (N : Nat) (W : List Nat) (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 || W.contains q.1 || decide (N ≤ q.1)) && decide (q.2.2 ≤ sizeAt c.toCut q.1)

/-- `E::ONE`'s and `E::GEN`'s addresses. -/
abbrev oneAddr [Kraken.Labels] : BitVec 64 := (Kraken.Labels.label! oneLabel).toBitVec
abbrev genAddr [Kraken.Labels] : BitVec 64 := (Kraken.Labels.label! genLabel).toBitVec

section
variable [Host] {rt : Runtime} {S F : Nat} {xs : List (BitVec 64 × Nat)} {σ0 : RtState} {m0 : MachineData}
  {rel : Option (BitVec 64 → Prop)}

/-- **A frame's context**: at the entry, `S` bytes of stack (`StackOk`), none of them the memory `σ0` owns,
holding no GOT slot's byte; a frame of `F` bytes inside it; the regions `xs` data memory, none of `σ0`'s, off the
stack. `σ0` is the runtime's state at the entry (`Ctx.of_pre`), or that with memory a callee may take back
added. -/
structure Ctx (F S : Nat) (xs : List (BitVec 64 × Nat)) (σ0 : RtState) (m0 : MachineData) : Prop where
  stk : StackOk m0 S
  own : ∀ p, scratchRet m0 S p → ¬σ0.own p
  got : GotOffStack m0 S
  hS : F ≤ S
  xs : ∀ a, InRegions xs a → (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a

/-- The context from the runtime's precondition at the entry. -/
theorem Ctx.of_pre {rt : Runtime} (h : RtPre rt S σ0 m0) (hS : F ≤ S)
    (hxs : ∀ a, InRegions xs a → (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a) :
    Ctx F S xs σ0 m0 :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.2, hS, hxs⟩

/-! ## The stack and the frame -/

/-- The stack's bounds at the entry. -/
theorem Ctx.stack (hC : Ctx F S xs σ0 m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hC.stk.1, hC.stk.2.1⟩

/-- The stack's bytes are data memory at the entry and not the runtime's. -/
theorem stack_ok (hC : Ctx F S xs σ0 m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hlo := rsp_sub (x := rspOf m0) hS0
  refine ⟨?_, hC.own a h⟩
  unfold scratchRet at h
  rw [inRange_iff (by omega), hlo] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  exact hC.stk.2.2 i hi

/-- The frame's `F + 8` bytes, from `F` below the entry's RSP. -/
theorem frame_stack (hC : Ctx F S xs σ0 m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - F ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A frame byte: data memory at the entry, not the runtime's, not outer memory. -/
theorem frame_ok (hC : Ctx F S xs σ0 m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - F ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out F xs σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hs := frame_stack hC h1 h2
  obtain ⟨hm, ho⟩ := stack_ok hC hs
  refine ⟨hm, ho, fun h => h.elim ho fun h => h.elim (fun h => ?_) fun h => (hC.xs a h).2.2 hs⟩
  have := hC.hS
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
  omega

/-- The outer memory is the runtime's at the entry, on the stack, or in `xs`. -/
theorem out_cases (hC : Ctx F S xs σ0 m0) {a : BitVec 64} (h : Out F xs σ0 S m0 a) :
    σ0.own a ∨ scratchRet m0 S a ∨ InRegions xs a := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  refine h.imp id (Or.imp_left fun h => ?_)
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at h ⊢
  omega

/-- The outer memory is the runtime's at the entry, the scratch stack, or in `xs`. -/
theorem out_scratch (hC : Ctx F S xs σ0 m0) {a : BitVec 64} (h : Out F xs σ0 S m0 a) :
    σ0.own a ∨ scratch m0 S a ∨ InRegions xs a := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  refine h.imp id (Or.imp_left fun h => ?_)
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at h ⊢
  omega

/-- A byte the function only reads is not outer memory. -/
theorem Mine.not_out (hC : Ctx F S xs σ0 m0) {a : BitVec 64} (h : Mine xs σ0 S m0 a) :
    ¬Out F xs σ0 S m0 a := fun ho => (out_cases hC ho).elim h.2.1 fun h' => h'.elim h.2.2.1 h.2.2.2

omit [Host] in
/-- A byte the function only reads is not where the entry had no data memory. -/
theorem Mine.not_unm {a : BitVec 64} (h : Mine xs σ0 S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- A range of bytes at the entry that is data memory, none the runtime's, off the stack and off `xs`. -/
theorem mine_of_region (hC : Ctx F S xs σ0 m0) {b : BitVec 64} {n : Nat}
    (hmap : Mapped m0.dmem b n) (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ0.own (off b i))
    (hx : ∀ i < n, ¬InRegions xs (b + BitVec.ofNat 64 i))
    {i : Nat} (hi : i < n) : Mine xs σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨hnw, hap⟩ := hoff
  refine ⟨hmap i hi, hown i hi, fun hs => ?_, hx i hi⟩
  unfold scratchRet at hs
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega)] at hs
  rw [rsp_sub hS0] at hap
  omega

omit [Host] in
/-- **A byte of one of the regions `rs`**: some region's base plus an offset below its size. -/
theorem InRegions.cases {rs : List (BitVec 64 × Nat)} {a : BitVec 64} (h : InRegions rs a) :
    ∃ b ∈ rs, ∃ i < b.2, a = b.1 + BitVec.ofNat 64 i := by
  obtain ⟨b, hb, hin⟩ := h
  exact ⟨b, hb, (a - b.1).toNat, hin, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

omit [Host] in
/-- A byte of a region off the stack is not the stack's. -/
theorem not_scratchRet_of_apart {b : BitVec 64} {n : Nat} (hnw : NoWrap b n)
    (hap : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) (hS0 : S ≤ (rspOf m0).toNat)
    (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {i : Nat} (hi : i < n) :
    ¬scratchRet m0 S (b + BitVec.ofNat 64 i) := fun hs => by
  unfold scratchRet at hs
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega)] at hs
  rw [rsp_sub hS0] at hap
  omega

omit [Host] in
/-- No region of the empty list. -/
theorem not_inRegions_nil {a : BitVec 64} : ¬InRegions ([] : List (BitVec 64 × Nat)) a :=
  fun ⟨_, h, _⟩ => by cases h

/-! ## Dirty ranges -/

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- The frame's base. -/
theorem base17 (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st rel) :
    g 17 = rspOf m0 - BitVec.ofNat 64 F := by
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

/-- **A byte of a range on the frame or a born region** (a dirty byte, a leaf's write) is on the
stack, the runtime's at the entry, in `xs`, or was not data memory then. -/
theorem dirty_cases (hC : Ctx F S xs σ0 m0)
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st rel) (hc : DirtyOk F c = true)
    {lim : List (Nat × Nat × Nat)} (hl : LimOk c lim = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) lim a) :
    scratchRet m0 S a ∨ σ0.own a ∨ Unm m0 a ∨ InRegions xs a := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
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
    exact .inl (frame_stack hC (by omega) (by omega))
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    rcases hA.born q.1 hborn b sz hb' i hi with h | h
    · rcases out_cases hC h with h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl (by unfold Unm; rw [h]; rfl)))

/-- **A byte the function only reads is as at the entry.** -/
theorem mine_kept (hC : Ctx F S xs σ0 m0)
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st rel) (hc : DirtyOk F c = true) {a : BitVec 64}
    (ha : Mine xs σ0 S m0 a) : st.data.dmem.get? a = m0.dmem.get? a := by
  have hl : LimOk c c.dirty = true := by
    simp only [DirtyOk, Bool.and_eq_true] at hc
    exact hc.2
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · rcases dirty_cases hC hA hc hl h with h | h | h | h
    · exact ha.2.2.1 h
    · exact ha.2.1 h
    · exact ha.not_unm h
    · exact ha.2.2.2 h
  · exact h.elim ha.2.1 ha.not_unm
  · exact ha.not_out hC h
  · exact ha.not_unm h

/-- **A byte the function only reads, after a leaf** whose writes are on the frame or born regions,
is as at the entry. -/
theorem mine_leaf (hC : Ctx F S xs σ0 m0)
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st rel) (hc : DirtyOk F c = true) {Sy : SState}
    {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimOk c lim = true) {a : BitVec 64} (ha : Mine xs σ0 S m0 a) :
    st'.data.dmem.get? a = m0.dmem.get? a := by
  rw [← mine_kept hC hA hc ha]
  refine hm.sameOutside_within hA.wf hw a fun h => ?_
  rcases dirty_cases hC hA hc hl h with h | h | h | h
  · exact ha.2.2.1 h
  · exact ha.2.1 h
  · exact ha.not_unm h
  · exact ha.2.2.2 h

end

/-! ## The regions every cut has -/

/-- A cut's ghost in its environment. -/
@[simp] theorem envAt_vars' [Host] (c : Cut2) (k : Nat) (g : Nat → BitVec 64) (d : MachineData)
    (j : Nat) : (c.envAt k g d).vars j = g j := rfl

/-- **A standard cut**: its region 0 the frame of `F` bytes; its regions `1` to `N - 1` the function's to read
(`Mine`), those of `W` apart from the runtime's GOT slots. -/
structure StdCut [Kraken.Labels] (F N : Nat) (W : List Nat) (xs : List (BitVec 64 × Nat)) (σ0 : RtState) (S : Nat)
    (m0 : MachineData) (c : Cut2) (g : Nat → BitVec 64) : Prop where
  frame : (c.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8)
  mine : ∀ i b n, 0 < i → i < N → (c.regions g)[i]? = some (b, n) →
    0 < n ∧ NoWrap b n ∧ ∀ j < n, Mine xs σ0 S m0 (b + BitVec.ofNat 64 j)
  got : ∀ i ∈ W, ∀ b n, (c.regions g)[i]? = some (b, n) → GotApart b n
  wlt : ∀ i ∈ W, 0 < i ∧ i < N

section
variable [Host] {k : Nat} {rt : Runtime} {S F N : Nat} {W : List Nat} {xs : List (BitVec 64 × Nat)}
  {σ0 : RtState} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}
  {rel : Option (BitVec 64 → Prop)}

/-- **The regions every cut has**: the frame, or bytes the function only reads. -/
theorem StdCut.cases (hstd : StdCut F N W xs σ0 S m0 c g) {d : MachineData}
    {i : Nat} (hi : i < N) {b : BitVec 64} {n : Nat} (h : (c.envAt k g d).regions[i]? = some (b, n)) :
    (i = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 F ∧ n = F + 8) ∨
      (0 < i ∧ 0 < n ∧ NoWrap b n ∧ ∀ j < n, Mine xs σ0 S m0 (b + BitVec.ofNat 64 j)) := by
  have h' : (c.regions g)[i]? = some (b, n) := h
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [hstd.frame, Option.some.injEq, Prod.mk.injEq] at h'
    exact .inl ⟨rfl, h'.1.symm, h'.2.symm⟩
  · exact .inr ⟨hi0, hstd.mine i b n hi0 hi h'⟩

/-- The frame's region at a standard cut. -/
theorem StdCut.frame' (hstd : StdCut F N W xs σ0 S m0 c g) {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8) :=
  hstd.frame

/-- A frame pointer's value at a standard cut. -/
theorem StdCut.ptr (hstd : StdCut F N W xs σ0 S m0 c g) {d : MachineData} (o : Nat) :
    (Sym.ptr 0 o).eval (c.envAt k g d) = rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o := by
  show (c.envAt k g d).base 0 + BitVec.ofInt 64 o = _
  rw [Env.base_eq hstd.frame']
  rfl

/-! ## The runtime along the function -/

/-- The runtime owns no byte the function only reads. -/
theorem mine_not_own {σ : RtState} {d : MachineData} (hrt : RtOk rt σ0 m0 σ d) {a : BitVec 64}
    (h : Mine xs σ0 S m0 a) : ¬σ.own a := fun ho =>
  (hrt.2 a ho).elim h.2.1 h.not_unm

/-- The runtime owns no frame byte. -/
theorem frame_not_own (hC : Ctx F S xs σ0 m0) {σ : RtState}
    {d : MachineData} (hrt : RtOk rt σ0 m0 σ d) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - F ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : ¬σ.own a :=
  fun ho => by
    obtain ⟨hm, hn, -⟩ := frame_ok hC h1 h2
    rcases hrt.2 a ho with h | h
    · exact hn h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- A frame byte's address. -/
theorem frame_toNat (hC : Ctx F S xs σ0 m0) {j : Nat} (hj : j < F + 8) :
    (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - F + j := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  have hlo := rsp_sub (x := rspOf m0) (n := F) (by omega)
  rw [toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]

/-- A frame byte is between `F` below the entry's RSP and the return address's end. -/
theorem frame_in (hC : Ctx F S xs σ0 m0) {j : Nat} (hj : j < F + 8) :
    (rspOf m0).toNat - F ≤ (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j).toNat ∧
      (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j).toNat < (rspOf m0).toNat + 8 := by
  have hfr := frame_toNat hC hj
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  omega

/-- **The regions every cut has are not the runtime's.** -/
theorem reg0_not_own (hC : Ctx F S xs σ0 m0) (hstd : StdCut F N W xs σ0 S m0 c g) {d : MachineData}
    {σ : RtState} {d' : MachineData} (hrt : RtOk rt σ0 m0 σ d') {i : Nat} (hi : i < N)
    {b : BitVec 64} {n : Nat} (h : (c.envAt k g d).regions[i]? = some (b, n)) {j : Nat} (hj : j < n) :
    ¬σ.own (b + BitVec.ofNat 64 j) := by
  rcases hstd.cases hi h with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
  · exact frame_not_own hC hrt (frame_in hC hj).1 (frame_in hC hj).2
  · exact mine_not_own hrt (hmine j hj)

/-- A block apart from the GOT slots holds none of their bytes. -/
theorem blk_not_got {b : BitVec 64} {n : Nat} (hga : GotApart b n) (hn : n ≤ 2 ^ 64) {j : Nat}
    (hj : j < n) {l : Label} (hl : l ∈ runtimeSyms) {t : Nat} (ht : t < 8) :
    b + BitVec.ofNat 64 j ≠ gotAddr l + BitVec.ofNat 64 t := fun he =>
  hga l hl t ht (by rw [← he]; unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)

/-- **The frame holds no GOT slot's byte.** -/
theorem frame_not_got (hC : Ctx F S xs σ0 m0) {j : Nat} (hj : j < F + 8) {l : Label}
    (hl : l ∈ runtimeSyms) {t : Nat} (ht : t < 8) :
    rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 j ≠ gotAddr l + BitVec.ofNat 64 t := by
  intro he
  exact hC.got l hl t ht (he ▸ frame_stack hC (frame_in hC hj).1 (frame_in hC hj).2)

/-- **A leaf's ranges, on the frame, regions of `W` or blocks, hold neither the runtime's memory nor a
GOT slot's byte.** -/
theorem lim_ok (hC : Ctx F S xs σ0 m0) (hstd : StdCut F N W xs σ0 S m0 c g)
    {lim : List (Nat × Nat × Nat)} (hl : WriteOk N W c lim = true)
    {σ : RtState} {d' : MachineData} (hrt : RtOk rt σ0 m0 σ d')
    (hblk : ∀ r, N ≤ r → ∀ b n, (c.envAt k g st.data).regions[r]? = some (b, n) →
      n < 2 ^ 64 ∧ GotApart b n ∧ ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i)) :
    ∀ a, InLim (c.envAt k g st.data) lim a →
      ¬σ.own a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t := by
  intro a ⟨q, hq, b, sz, hb, h1, h2⟩
  have hle := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem,
    decide_eq_true_eq] at hle
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [sizeAt_of hb'] at hle
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  rcases hle.1 with (h0 | hw) | hN
  · rw [h0, hstd.frame, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨frame_not_own hC hrt (frame_in hC hi).1 (frame_in hC hi).2,
      fun l hl t ht => frame_not_got hC hi hl ht⟩
  · obtain ⟨hw0, hwN⟩ := hstd.wlt _ hw
    obtain ⟨hsz0, hnw, hmine⟩ := hstd.mine q.1 b sz hw0 hwN hb'
    unfold NoWrap at hnw
    exact ⟨mine_not_own hrt (hmine i hi),
      fun l hl t ht => blk_not_got (hstd.got _ hw _ _ hb') (by omega) hi hl ht⟩
  · obtain ⟨hn, hga, hown⟩ := hblk q.1 hN b sz hb
    exact ⟨hown i hi, fun l hl t ht => blk_not_got hga hn.le hi hl ht⟩

/-- **The runtime across a leaf** whose writes are on the frame, regions of `W` or blocks. -/
theorem rtOk_leaf (hC : Ctx F S xs σ0 m0) (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st rel)
    (hstd : StdCut F N W xs σ0 S m0 c g) {Sy : SState}
    {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : WriteOk N W c lim = true)
    {σ : RtState} (hrt : RtOk rt σ0 m0 σ st.data)
    (hblk : ∀ r, N ≤ r → ∀ b n, (c.envAt k g st.data).regions[r]? = some (b, n) →
      n < 2 ^ 64 ∧ GotApart b n ∧ ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i)) :
    RtOk rt σ0 m0 σ st'.data :=
  hrt.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (holeKept_of_match hm hA.wf rfl)
    (fun a h => (lim_ok hC hstd hl hrt hblk a h).1)
    (fun l hl' t ht h => (lim_ok hC hstd hl hrt hblk _ h).2 l hl' t ht rfl)

/-- The direction flag after a leaf: the cut's. -/
theorem df_leaf {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data) :
    st'.data.df = st.data.df :=
  hm.df

end

/-! ## `col`'s and `prod`'s entry state -/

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

/-- `col`'s and `prod`'s frame context: no callee-only regions. -/
theorem TermPre.ctx (hT : TermPre rt S σ0 m0) (hS : F ≤ S) : Ctx F S [] σ0 m0 :=
  Ctx.of_pre hT.1 hS fun _ h => absurd h not_inRegions_nil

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

/-- **The result is the function's** until the exit: its 24 bytes. -/
theorem res_mine (hT : TermPre rt S σ0 m0) (hC : Ctx F S [] σ0 m0) {i : Nat} (hi : i < 24) :
    Mine [] σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, hmap, ⟨hall, -⟩, -⟩ := pre_parts hT
  obtain ⟨hoff, hown, -⟩ := hall (reg m0 .rdi, 24) (by simp)
  exact mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil) hi

/-- **The GOT slot is the function's to read.** -/
theorem got_mine (hT : TermPre rt S σ0 m0) {i : Nat} (hi : i < 8) :
    Mine [] σ0 S m0 (gotAddr "malloc" + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, hgs, hgo, -⟩ := pre_parts hT
  have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  exact ⟨by rw [GotSlots.byte hgs hm hi]; rfl, (hgs.1 _ hm).2.2 i hi, hgo _ hm i hi, not_inRegions_nil⟩

/-- **A constant is the function's to read.** -/
theorem const_mine (hC : Ctx F S [] σ0 m0) {a : BitVec 64} {x : E} (hc : ConstOk σ0 S m0 a x)
    {i : Nat} (hi : i < 24) : Mine [] σ0 S m0 (a + BitVec.ofNat 64 i) :=
  mine_of_region hC (esAt_mapped hc.1) hc.2.1 hc.2.2.2 (fun _ _ => not_inRegions_nil) hi

end

/-- A cut whose first regions are `rs0` and whose label regions are `labsAt`. -/
def Std0 (F : Nat) (c : Cut2) : Bool := c.rs.take 5 == rs0 F && c.labels == labsAt

section
variable [Host] {k : Nat} {rt : Runtime} {S F : Nat} {σ0 : RtState} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {rel : Option (BitVec 64 → Prop)}

set_option linter.deprecated false in
omit [Host] in
theorem rs_get (hc : Std0 F c = true) {i : Nat} (hi : i < 5) : c.rs[i]? = (rs0 F)[i]? := by
  simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, List.getElem?_take, if_pos hi]

theorem region_get (hc : Std0 F c = true) {d : MachineData} {i : Nat} (hi : i < 5) :
    (c.envAt k g d).regions[i]? = ((rs0 F)[i]?).map fun p => (g p.1, p.2) := by
  show (c.regions g)[i]? = _
  rw [Cut.regions_get, rs_get hc hi]

omit [Host] in
/-- A `Std0` cut's region 0 is the frame. -/
theorem frame0 (hc : Std0 F c = true) (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 F) :
    (c.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8) := by
  rw [Cut.regions_get, rs_get hc (by decide), ← h17]
  rfl

/-- **The bases of the regions every cut has.** -/
theorem base0 (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P g st rel) (hc : Std0 F c = true) :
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

/-- **A `Std0` cut is standard**, with `N = 5` and the result (region 1) apart from the GOT slots. -/
theorem std0_cut (hT : TermPre rt S σ0 m0) (hC : Ctx F S [] σ0 m0)
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P g st rel) (hc : Std0 F c = true) :
    StdCut F 5 [1] [] σ0 S m0 c g := by
  obtain ⟨h17, h5, h18, h19, h20⟩ := base0 hA hc
  obtain ⟨-, -, -, -, ⟨hall, -⟩, hgs, -, hone, hgen⟩ := pre_parts hT
  have hr : ∀ i (hi : i < 5), (c.regions g)[i]? = ((rs0 F)[i]?).map fun p => (g p.1, p.2) :=
    fun i hi => region_get (k := k) (d := st.data) hc hi
  refine ⟨by rw [hr 0 (by decide), ← h17]; rfl, fun i b n hi0 hi h => ?_, fun i hi b n h => ?_,
    fun i hi => by simp only [List.mem_singleton] at hi; subst hi; decide⟩
  · rw [hr i hi] at h
    match i, hi0, hi with
    | 1, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [h5]
      exact ⟨by decide, (hall (reg m0 .rdi, 24) (by simp)).1.1, fun j hj => res_mine hT hC hj⟩
    | 2, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [h18]
      exact ⟨by decide, (hgs.1 "malloc" (by simp [runtimeSyms])).2.1, fun j hj => got_mine hT hj⟩
    | 3, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [h19]
      exact ⟨by decide, hone.2.1.1, fun j hj => const_mine hC hone hj⟩
    | 4, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [h20]
      exact ⟨by decide, hgen.2.1.1, fun j hj => const_mine hC hgen hj⟩
  · simp only [List.mem_singleton] at hi
    subst hi
    rw [hr 1 (by decide)] at h
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h5]
    exact (hall (reg m0 .rdi, 24) (by simp)).2.2

end

end

end ProverAsm.Bus.X64.LayoutTables.Term
