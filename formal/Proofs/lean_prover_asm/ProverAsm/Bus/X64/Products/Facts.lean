module

public import ProverAsm.Bus.X64.Products.Cuts
public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Runtime.X64.GotSlots
public import ProverAsm.Heavy
public import ProverAsm.Transcript.X64Tier.Common
public import ProverAsm.Keccak.X64.ScalarCut
public meta import Bridge.ProverAsm.Statement.Bus.Layout
public meta import ProverAsm.Bus.X64.Products.Cuts

/-!
# `gkr::prove_products_with`: what its cuts carry

- the outer memory (`Out`, for `At2`): the runtime's memory at the entry and the stack below the
  frame; the frame's heap part (`Hp`) what `ProductsPost` lets the body change: `DispatchMem` and
  the arguments' regions;
- the local area's base (`LocOk`): 64-aligned, at most 63 bytes below the frame's 48;
- the entry state's facts the frame needs, from `ProductsPre`'s `RtPre`: the stack (`StackOk`),
  the GOT slots (`got_facts`);
- `Base`: what every cut from `f` on carries.
-/

namespace ProverAsm.Bus.X64.Products

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64

set_option Elab.async false

@[expose] public section

/-! ## Memory -/

/-- The blocks the call may free: the `Leaves`' and the proof's (`ProductsArgs.freed`'s but the
scratches' lines). -/
def freedB (a : ProductsArgs) : List (BitVec 64 × Nat) := a.taken ++ a.ps.proofBlock

/-- The outer memory: the runtime's at the entry, the stack below the frame, the blocks the call
may free (`freedB`) and the scratches' lines at the entry: once freed they are the runtime's, and a
dispatch hands a line back to it, so a later call's footprint is outer memory. A cut's region in one
of those blocks is born. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (T : Nat) (sc : Scratches) (a : ProductsArgs)
    (x : BitVec 64) : Prop :=
  σ0.own x ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) x ∨ InRegions (freedB a) x ∨
    InRegions (sc.blocks T) x

/-- The frame's heap part: what `ProductsPost` lets the body change besides the stack, the frame's
writes `DispatchMem` (the runtime's memory, the unmapped, the pool's, the workers' scratches) and the
arguments' regions. -/
def Hp (S : Nat) (σ0 : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (a : ProductsArgs)
    (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ p => DispatchMem S σ0 pool wp T sc m0 p ∨ InRegions (a.regions m0) p

/-- The local area's base: 64-aligned, its 3072 bytes below the frame's 48, at most 63 bytes
lower. -/
def LocOk (m0 : MachineData) (l : BitVec 64) : Prop :=
  l.toNat % 64 = 0 ∧ l.toNat + 3120 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat ≤ l.toNat + 3183

/-! ## The stack -/

section
variable {S : Nat} {m0 : MachineData}

theorem rsp_sub_toNat (hs : StackOk m0 S) {n : Nat} (hn : n ≤ S) :
    (rspOf m0 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - n :=
  toNat_sub_ofNat (by have := hs.1; omega)

theorem scratchRet_iff (hs : StackOk m0 S) {a : BitVec 64} :
    scratchRet m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  have := hs.1
  have := hs.2.1
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub_toNat hs le_rfl]; omega), rsp_sub_toNat hs le_rfl]
  omega

theorem scratch_iff (hs : StackOk m0 S) {a : BitVec 64} :
    scratch m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  have := hs.1
  have := hs.2.1
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub_toNat hs le_rfl]; omega), rsp_sub_toNat hs le_rfl]
  omega

theorem below_iff (hs : StackOk m0 S) (hS : 48 ≤ S) {a : BitVec 64} :
    InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a ↔
      (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 48 := by
  have := hs.1
  have := hs.2.1
  rw [inRange_iff (by rw [rsp_sub_toNat hs le_rfl]; omega), rsp_sub_toNat hs le_rfl]
  omega

/-- A range of the stack: data memory at the entry. -/
theorem stack_mapped (hs : StackOk m0 S) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m0).toNat - S ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m0).toNat + 8) :
    Mapped m0.dmem b n := by
  have := hs.1
  have := hs.2.1
  intro i hi
  have e : b + BitVec.ofNat 64 i =
      rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (b.toNat - ((rspOf m0).toNat - S) + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by rw [rsp_sub_toNat hs le_rfl]; omega),
      rsp_sub_toNat hs le_rfl]
    omega
  rw [e]
  exact hs.2.2 _ (by omega)

end

/-- `a + i` is in the `n` bytes from `a`, `i < n`. -/
theorem inRange_add_self {a : BitVec 64} {n i : Nat} (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-! ## Mapped words -/

/-- A `usize`'s 8 bytes are data memory. -/
theorem UsizeAt.mapped {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : Mapped d a 8 :=
  fun i hi => by rw [bytes_of_usizeAt h i hi]; rfl

/-- `Mapped` of consecutive pieces. -/
theorem Mapped.append {d : DataMem} {a : BitVec 64} {n n' : Nat} (h : Mapped d a n)
    (h' : Mapped d (off a n) n') : Mapped d a (n + n') := fun i hi => by
  by_cases hin : i < n
  · exact h i hin
  · have := h' (i - n) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show n + (i - n) = i by omega] at this

theorem off_off (a : BitVec 64) (i j : Nat) : off (off a i) j = off a (i + j) := by
  rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A `Vec`'s 24 bytes are data memory. -/
theorem VecAt.mapped {d : DataMem} {a p : BitVec 64} {n : Nat} (h : VecAt d a p n) : Mapped d a 24 := by
  obtain ⟨_, h0, h8, h16, -⟩ := h
  exact Mapped.append (Mapped.append (UsizeAt.mapped h0) (UsizeAt.mapped h8))
    (n' := 8) (UsizeAt.mapped h16)

/-- A `Leaves`' 96 bytes are data memory. -/
theorem LeavesAt.mapped {d : DataMem} {p : BitVec 64} {b : LeavesBufs} {l : LeafVecs}
    (h : LeavesAt d p b l) : Mapped d p 96 := by
  obtain ⟨⟨⟨h0, -⟩, -⟩, ⟨⟨h1, -⟩, -⟩, ⟨⟨h2, -⟩, -⟩, h3, -, -⟩ := h
  exact Mapped.append (Mapped.append (Mapped.append (VecAt.mapped h0) (VecAt.mapped h1))
    (n' := 24) (VecAt.mapped h2)) (n' := 24) (VecAt.mapped h3)

/-! ## The entry state -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tlsIndex dtpoff : BitVec 64}
  {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

theorem pre_rt (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) : RtPre rt S σ0 m0 :=
  hpre.2.2.1

theorem pre_df (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) : m0.df = false := hpre.1

theorem pre_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) : StackOk m0 S :=
  (pre_rt hpre).1

omit [Host] in
theorem gots_sublist : gots.Sublist runtimeSyms := by decide

/-- The `Leaves`' region: 288 bytes at RSI. -/
abbrev leavesR (m0 : MachineData) : BitVec 64 × Nat := (reg m0 .rsi, 288)

/-- The `Leaves`: off the stack, none of the runtime's, apart from its GOT slots. -/
theorem leaves_region (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) :
    OffStack m0 S (reg m0 .rsi) 288 ∧ (∀ i < 288, ¬σ0.own (off (reg m0 .rsi) i)) ∧
      GotApart (reg m0 .rsi) 288 :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 (leavesR m0) (by simp [ProductsArgs.regions, leavesBytes])

/-- The `Leaves`' 288 bytes are data memory. -/
theorem leaves_mapped (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) :
    Mapped m0.dmem (reg m0 .rsi) 288 := by
  have h := hpre.2.2.2.2.2.1
  have h0 := LeavesAt.mapped (h 0).1
  have h1 := LeavesAt.mapped (h 1).1
  have h2 := LeavesAt.mapped (h 2).1
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.mul_zero, leavesBytes] at h0 h1 h2
  rw [off, BitVec.add_zero] at h0
  exact Mapped.append (Mapped.append h0 h1) h2

/-- **An argument's byte** is off the stack. -/
theorem regions_not_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : InRegions (a.regions m0) x) : ¬scratchRet m0 S x := by
  obtain ⟨r, hr, hxr⟩ := hx
  obtain ⟨⟨hnw, hap⟩, -, -⟩ :=
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  intro h
  rw [scratchRet_iff hs] at h
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [rsp_sub_toNat hs le_rfl] at hap
  rw [inRange_iff hnw] at hxr
  omega

omit [Host] in
/-- The blocks the call may free are among the arguments' regions. -/
theorem freed_mem {r : BitVec 64 × Nat} (hr : r ∈ freedB a) : r ∈ a.regions m0 := by
  simp only [freedB, List.mem_append] at hr
  rcases hr with hr | hr <;>
    simp [ProductsArgs.regions, PsArgs.regions, TranscriptTier.PsHeap.blocks, PsArgs.proofBlock] at hr ⊢ <;> tauto

omit [Host] in
theorem freed_regions {x : BitVec 64} (h : InRegions (freedB a) x) : InRegions (a.regions m0) x :=
  let ⟨r, hr, hx⟩ := h
  ⟨r, freed_mem hr, hx⟩

omit [Host] in
/-- No byte lies in two ranges apart. -/
theorem not_both {b c x : BitVec 64} {n m : Nat} (hb : NoWrap b n) (hc : NoWrap c m) (hap : Apart b n c m)
    (h1 : InRange b n x) (h2 : InRange c m x) : False := by
  unfold NoWrap at hb hc
  rw [inRange_iff hb] at h1
  rw [inRange_iff hc] at h2
  unfold Apart at hap
  omega

/-- An argument's region: not wrapping, apart from the GOT slots. -/
theorem region_ok (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {r : BitVec 64 × Nat}
    (hr : r ∈ a.regions m0) : NoWrap r.1 r.2 ∧ GotApart r.1 r.2 := by
  obtain ⟨⟨hnw, -⟩, -, hg⟩ :=
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  exact ⟨hnw, hg⟩

/-- The `Leaves` are apart from the blocks the call may free. -/
theorem leaves_freed (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {r : BitVec 64 × Nat}
    (hr : r ∈ freedB a) : Apart (reg m0 .rsi) (3 * leavesBytes) r.1 r.2 := by
  have hP := (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).1).1).1
  simp only [ProductsArgs.regions, List.pairwise_append] at hP
  have hl : (reg m0 .rsi, 3 * leavesBytes) ∈ [(reg m0 .rdi, productsBytes), (reg m0 .rsi, 3 * leavesBytes)] := by simp
  simp only [freedB, List.mem_append] at hr
  rcases hr with hr | hr
  · exact hP.2.2 _ (List.mem_append_left _ hl) _ hr
  · exact hP.1.2.2 _ hl _ (by
      simp only [PsArgs.regions, TranscriptTier.PsHeap.blocks, PsArgs.proofBlock, List.mem_cons, List.mem_append]
        at hr ⊢
      tauto)

/-- The GOT slots: their words, apart from the stack and the `Leaves`, none of the runtime's. -/
theorem got_facts (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) :
    GotAt m0 S [leavesR m0] gots ∧ ∀ l ∈ gots, ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hos, hown, hga⟩ := leaves_region hpre
  have := gotAt_of_regions (pre_rt hpre) (rs := [leavesR m0])
    ⟨by simp only [List.mem_singleton, forall_eq]; exact ⟨hos, hown, hga⟩, by simp⟩ gots_sublist
  simpa using this

omit [Host] in
/-- The scratches' lines are among their regions. -/
theorem blocks_regions {x : BitVec 64} (h : InRegions (sc.blocks T) x) : InRegions (sc.regions T) x := by
  obtain ⟨r, hr, hx⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩, hx⟩

/-- **A byte of an entry line** is off the stack. -/
theorem line_not_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (h : InRegions (sc.blocks T) x) : ¬scratchRet m0 S x := by
  have hst := pre_stack hpre
  have := hst.1
  have := hst.2.1
  obtain ⟨r, hr, hx⟩ := blocks_regions h
  have ho := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r hr
  have hstk : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap; rw [rsp_sub_toNat hst le_rfl]; omega
  exact ProverAsm.Commit.X64.not_inRange_of_apart' ho.2 ho.1 hstk hx

/-- **A byte of an entry line** is in a live block at the entry. -/
theorem line_live (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (h : InRegions (sc.blocks T) x) : ∃ b ∈ σ0.live, InRange b.1 b.2 x := by
  obtain ⟨r, hr, hx⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  refine ⟨_, (hpre.2.2.2.1.2.2.2 i (List.mem_range.mp hi)).2.1 ?_, hx⟩
  unfold InRange lineBlock at hx
  dsimp only at hx
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hx; omega

/-- **A byte of an entry line** is in no argument's region (`ScratchPre`). -/
theorem line_not_regions (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (h : InRegions (sc.blocks T) x) {r : BitVec 64 × Nat} (hr : r ∈ a.regions m0) (hx : InRange r.1 r.2 x) : False :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (blocks_regions h)
    ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))), hx⟩

/-- **A frame byte**: data memory at the entry, not outer memory. -/
theorem frame_ok (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 48 ≤ S) {x : BitVec 64}
    (h1 : (rspOf m0).toNat - 48 ≤ x.toNat) (h2 : x.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? x).isSome ∧ ¬Out σ0 S m0 T sc a x := by
  have hs := pre_stack hpre
  have := hs.1
  have hx : scratchRet m0 S x := (scratchRet_iff hs).mpr ⟨by omega, h2⟩
  have hm : (m0.dmem.get? x).isSome := by
    simpa using stack_mapped hs (b := x) (n := 1) (by omega) (by omega) 0 (by omega)
  refine ⟨hm, fun h => ?_⟩
  rcases h with h | h | h | h
  · exact (pre_rt hpre).2.2.2.1 x hx h
  · rw [below_iff hs hS] at h
    omega
  · exact regions_not_stack hpre (freed_regions h) hx
  · exact line_not_stack hpre h hx

/-- **A GOT byte** is not outer memory. -/
theorem got_not_out (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 48 ≤ S) {l : Label}
    (hl : l ∈ gots) {i : Nat} (hi : i < 8) : ¬Out σ0 S m0 T sc a (gotAddr l + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  obtain ⟨hg, hown⟩ := got_facts hpre
  obtain ⟨-, hnw, hap, -⟩ := hg.1 l hl
  intro h
  rcases h with h | h | h | h
  · exact hown l hl i hi h
  rotate_left
  · obtain ⟨r, hr, hx⟩ := freed_regions h
    exact (region_ok hpre hr).2 l (gots_sublist.subset hl) i hi hx
  · obtain ⟨b, hb, hx⟩ := line_live hpre h
    exact (pre_rt hpre).2.2.2.2.1.2.1 b hb l (gots_sublist.subset hl) i hi hx
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [rsp_sub_toNat hs le_rfl] at hap
  rw [below_iff hs hS, toNat_add_ofNat _ _ (by omega)] at h
  have := hs.1
  omega

/-- **A `Leaves` byte** is not outer memory. -/
theorem leaves_not_out (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 48 ≤ S) {i : Nat}
    (hi : i < 288) : ¬Out σ0 S m0 T sc a (reg m0 .rsi + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  obtain ⟨⟨hnw, hap⟩, hown, -⟩ := leaves_region hpre
  intro h
  rcases h with h | h | h | h
  · exact hown i hi h
  rotate_left
  · obtain ⟨r, hr, hx⟩ := h
    exact not_both (by unfold leavesBytes; exact hnw) (region_ok hpre (freed_mem hr)).1
      (leaves_freed hpre hr) (by unfold leavesBytes; exact inRange_add_self hi) hx
  · exact line_not_regions hpre h (r := (reg m0 .rsi, 3 * leavesBytes)) (by simp [ProductsArgs.regions])
      (inRange_add_self (by unfold leavesBytes; omega))
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [rsp_sub_toNat hs le_rfl] at hap
  rw [below_iff hs hS, toNat_add_ofNat _ _ (by omega)] at h
  have := hs.1
  omega

/-! ## The constants -/

omit [Host] in
/-- A range none of whose bytes lies in `[lo, hi)` is apart from it. -/
theorem apart_of_bytes {a : BitVec 64} {n lo hi : Nat} (hnw : NoWrap a n) (hn : 0 < n) (hlh : lo < hi)
    (h : ∀ i < n, ¬(lo ≤ (a + BitVec.ofNat 64 i).toNat ∧ (a + BitVec.ofNat 64 i).toNat < hi)) :
    a.toNat + n ≤ lo ∨ hi ≤ a.toNat := by
  unfold NoWrap at hnw
  have := a.isLt
  by_contra hc
  by_cases hlo : lo ≤ a.toNat
  · exact h 0 hn ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  · exact h (lo - a.toNat) (by omega)
      ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩


/-- **A constant's region at the entry** (`consts`): not wrapping, data memory, apart from the stack
and the return address and from the `Leaves`, none of the runtime's, aligned as `tableAlign` says. -/
structure ConstOk (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : ProductsArgs) (c : Label × Nat) : Prop where
  nw : NoWrap (addrOf c.1) c.2
  mapped : Mapped m0.dmem (addrOf c.1) c.2
  stack : Apart (addrOf c.1) c.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8)
  leaves : Apart (addrOf c.1) c.2 (reg m0 .rsi) 288
  own : ∀ i < c.2, ¬σ0.own (addrOf c.1 + BitVec.ofNat 64 i)
  align : (addrOf c.1).toNat % tableAlign c.1 = 0
  regs : ∀ i < c.2, ¬InRegions (a.regions m0) (addrOf c.1 + BitVec.ofNat 64 i)

omit [Host] in
theorem consts_pos : ∀ c ∈ consts, 0 < c.2 := by decide

/-- A static the dispatches read (`DispatchReads`' bytes, `n` of them from `a`, not wrapping, data
memory): a constant's region, from `SharedApart`. -/
theorem static_ok (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {l : Label} {n : Nat}
    (hnw : NoWrap (addrOf l) n) (hn : 0 < n) (hm : Mapped m0.dmem (addrOf l) n)
    (hd : ∀ i < n, DispatchReads pool wp T cell m0.dmem (addrOf l + BitVec.ofNat 64 i))
    (hal : tableAlign l = 1) : ConstOk σ0 S m0 a (l, n) := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  have hsa := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2
  obtain ⟨⟨hlnw, -⟩, -, -⟩ := leaves_region hpre
  unfold NoWrap at hnw hlnw
  have hx : ∀ i < n, (addrOf l + BitVec.ofNat 64 i).toNat = (addrOf l).toNat + i :=
    fun i hi => toNat_add_ofNat _ _ (by omega)
  refine ⟨hnw, hm, ?_, ?_, fun i hi => (hsa _ (hd i hi)).2.1,
    by rw [show tableAlign (l, n).1 = 1 from hal]; exact Nat.mod_one _,
    fun i hi ⟨r, hr, hx⟩ => (hsa _ (hd i hi)).2.2.2 ⟨r, by simp [hr], hx⟩⟩
  · have := apart_of_bytes (lo := (rspOf m0).toNat - S) (hi := (rspOf m0).toNat + 8) hnw hn (by omega) fun i hi h =>
      (hsa _ (hd i hi)).1 ((scratchRet_iff hs).mpr h)
    unfold Apart
    rw [rsp_sub_toNat hs le_rfl]
    dsimp only
    omega
  · have hlr : (reg m0 .rsi, 3 * leavesBytes) ∈ sc.regions T ++ (a.regions m0 ++ [(sc.tbs 0 + dtpoff, 1)] ++
        tlsIndexRegions [tlsIndex] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++
          tableRegions productsRodata) :=
      List.mem_append_right _ (List.mem_append_left _ (by simp [ProductsArgs.regions]))
    have := apart_of_bytes (lo := (reg m0 .rsi).toNat) (hi := (reg m0 .rsi).toNat + 288) hnw hn (by omega) fun i hi h =>
      (hsa _ (hd i hi)).2.2.2 ⟨_, hlr, (inRange_iff (by unfold leavesBytes; omega)).mpr ⟨h.1, h.2⟩⟩
    unfold Apart addrOf at *
    dsimp only at *
    omega

/-- **The constants' regions at the entry.** -/
theorem consts_ok (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) : ∀ c ∈ consts, ConstOk σ0 S m0 a c := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  obtain ⟨hT, hRA⟩ := hpre.2.2.2.2.2.2.2.2.2.1
  have hRS := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPF := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hNT, hNP, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨perf, eff, ht0, ht8, ht16, -⟩, hpool, -, -⟩ := hpre.2.2.2.1
  obtain ⟨⟨hlnw, -⟩, -, -⟩ := leaves_region hpre
  unfold NoWrap at hlnw
  have hlr : (reg m0 .rsi, 3 * leavesBytes) ∈ a.regions m0 := by simp [ProductsArgs.regions]
  intro c hc
  simp only [consts, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨t, ht, rfl⟩ | rfl | rfl | rfl
  · have ht' := List.mem_of_mem_take ht
    have hpos : 0 < t.2.length := consts_pos _ (by
      simp only [consts, List.mem_append, List.mem_map]; exact .inl ⟨t, ht, rfl⟩)
    obtain ⟨-, ⟨hm, hnw, hst⟩, hal⟩ := hT t ht'
    unfold NoWrap at hnw
    have htr : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ tableRegions productsRodata :=
      List.mem_map_of_mem ht'
    refine ⟨hnw, hm, hst, ?_, fun i hi => (hRS _ (List.mem_append_left _ (List.mem_append_left _ htr))).2 i hi |>.1, hal,
      fun i hi => hRA _ ⟨_, htr, inRange_add_self hi⟩⟩
    have := apart_of_bytes (lo := (reg m0 .rsi).toNat) (hi := (reg m0 .rsi).toNat + 288) hnw hpos (by omega)
      fun i hi h => hRA _ ⟨_, htr, inRange_add_self hi⟩
        ⟨_, hlr, (inRange_iff (by unfold leavesBytes; omega)).mpr ⟨h.1, h.2⟩⟩
    unfold Apart addrOf at *
    dsimp only at *
    omega
  · exact static_ok (n := 20) hpre hNT (by decide) (Mapped.append (Mapped.append ht0.1 ht8.1) ht16.1)
      (fun i hi => .inr (.inl (inRange_add_self (by unfold topoBytes; omega)))) (by decide)
  · exact static_ok (n := 12) hpre hNP (by decide) (Mapped.append hpool.1.1 hpool.2.1.1)
      (fun i hi => .inr (.inr (.inl (inRange_add_self (by unfold poolStaticBytes; omega))))) (by decide)
  · obtain ⟨⟨hnw, hst⟩, hra⟩ := hPF
    have hpc : TranscriptTier.panicCountAddr = addrOf globalPanicCountLabel := rfl
    rw [hpc] at hnw hst hra
    unfold NoWrap at hnw
    refine ⟨hnw, hpool.2.2.2.2.2.2.2.2.2.2.2.2.1, hst, ?_,
      fun i hi => (hRS _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))).2 i hi |>.1,
      by rw [show tableAlign globalPanicCountLabel = 1 by decide]; exact Nat.mod_one _,
      fun i hi ⟨r, hr, hx⟩ => hra _ ⟨_, List.mem_singleton_self _, inRange_add_self hi⟩
        ⟨r, List.mem_append_left _ hr, hx⟩⟩
    have := apart_of_bytes (lo := (reg m0 .rsi).toNat) (hi := (reg m0 .rsi).toNat + 288) hnw (by decide) (by omega)
      fun i hi h => hra _ ⟨_, List.mem_singleton_self _, inRange_add_self hi⟩
        ⟨_, List.mem_append_left _ hlr, (inRange_iff (by unfold leavesBytes; omega)).mpr ⟨h.1, h.2⟩⟩
    unfold Apart addrOf at *
    dsimp only at *
    omega

/-- **A constant's byte is no scratch's**: the tables by `ScratchPre`, the statics a dispatch reads
by `SharedApart`, the panic counter by `PanicFree`. -/
theorem const_not_scratch (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {c : Label × Nat}
    (hc : c ∈ consts) {i : Nat} (hi : i < c.2) : ¬InRegions (sc.regions T) (addrOf c.1 + BitVec.ofNat 64 i) := by
  have hsa := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2
  rintro ⟨r, hr, hx⟩
  simp only [consts, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨t, ht, rfl⟩ | rfl | rfl | rfl
  · exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ⟨r, hr, hx⟩
      ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_mem_take ht)), inRange_add_self hi⟩
  · exact (hsa _ (.inr (.inl (inRange_add_self hi)))).2.2.2
      ⟨r, List.mem_append_left _ hr, hx⟩
  · exact (hsa _ (.inr (.inr (.inl (inRange_add_self hi))))).2.2.2
      ⟨r, List.mem_append_left _ hr, hx⟩
  · exact hpre.2.2.2.2.2.2.2.2.2.2.2.1.2 _ ⟨_, List.mem_singleton_self _, inRange_add_self hi⟩
      ⟨r, List.mem_append_right _ hr, hx⟩

/-- **A constant's byte** is not outer memory. -/
theorem const_not_out (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 48 ≤ S) {c : Label × Nat}
    (hc : c ∈ consts) {i : Nat} (hi : i < c.2) : ¬Out σ0 S m0 T sc a (addrOf c.1 + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  obtain ⟨hnw, -, hst, -, hown, -⟩ := consts_ok hpre c hc
  intro h
  rcases h with h | h | h | h
  · exact hown i hi h
  rotate_left
  · exact (consts_ok hpre c hc).regs i hi (freed_regions h)
  · exact const_not_scratch hpre hc hi (blocks_regions h)
  unfold Apart at hst
  unfold NoWrap at hnw
  rw [rsp_sub_toNat hs le_rfl] at hst
  rw [below_iff hs hS, toNat_add_ofNat _ _ (by omega)] at h
  have := hs.1
  omega

omit [Host] in
theorem consts_length : consts.length = 14 := by decide

omit [Host] in
theorem tableAlign_pow (l : Label) : ∃ n ≤ 5, tableAlign l = 2 ^ n := by
  unfold tableAlign
  split
  · exact ⟨5, by decide, rfl⟩
  split
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨0, by decide, rfl⟩

omit [Host] in
/-- A base `2 ^ n`-aligned, `n ≤ 6`: its alignment fact's value is `0`. -/
theorem and_mask_lt {x : BitVec 64} {n : Nat} (hn : n ≤ 6) (h : x.toNat % 2 ^ n = 0) :
    (BinOp.apply .and .W64 (x + BitVec.ofInt 64 0) (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1 := by
  simp only [BinOp.apply, low, ext, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.setWidth_eq]
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **The constants' alignment facts**, their bases from region `r0` their labels. -/
theorem constAl_ok {env : Env} {r0 : Nat}
    (hb : ∀ j (h : j < consts.length), env.base (r0 + j) = addrOf consts[j].1)
    (hal : ∀ c ∈ consts, (addrOf c.1).toNat % tableAlign c.1 = 0) :
    ∀ q ∈ constAl r0, (q.1.eval env).toNat < q.2 := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hq
  obtain ⟨n, hn, he⟩ := tableAlign_pow consts[j].1
  show (BinOp.apply .and .W64 (env.base (r0 + j) + BitVec.ofInt 64 0)
    (BitVec.ofNat 64 (tableAlign consts[j].1 - 1))).toNat < 1
  rw [hb j hj, he]
  exact and_mask_lt (by omega) (he ▸ hal _ (List.getElem_mem hj))

omit [Host] in
/-- The eleven constants' words hold their bytes. -/
theorem constW_bytes : ∀ t ∈ productsRodata.take 11, ∀ i < t.2.length / 8, ∀ b < 8,
    NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 (wordAt8 t.2 (8 * i))) b = t.2.getD (8 * i + b) 0 := by
  heavy_decide

omit [Host] in
theorem consts_take (j : Nat) (h1 : j < consts.length) (h2 : j < (productsRodata.take 11).length) :
    consts[j].1 = (productsRodata.take 11)[j].1 := by
  rw [consts_length] at h1
  have : j < 11 := by have := h2; simp at this; omega
  interval_cases j <;> rfl

/-- **The constants' words**, their bases from region `r0` their labels and their bytes in place
(`TablesAt`). -/
theorem constW_ok {env : Env} {r0 : Nat}
    (hb : ∀ j (h : j < consts.length), env.base (r0 + j) = addrOf consts[j].1)
    (hby : ∀ t ∈ productsRodata, BytesAt env.mem0 (addrOf t.1) t.2) :
    ∀ w ∈ constW r0, ∀ i < w.n, env.mem0.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (NativeRustcX64.Sym.byteOf (w.v.eval env) i) := by
  intro w hw b hb8
  simp only [constW, List.mem_flatten, List.mem_mapIdx] at hw
  obtain ⟨_, ⟨j, hj, rfl⟩, hw⟩ := hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  rw [List.mem_range] at hi
  have hj11 : j < 11 := by have := hj; simp at this; omega
  have ht := List.getElem_mem hj
  show env.mem0.get? (env.base (r0 + j) + BitVec.ofNat 64 (8 * i + b)) =
    some (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 (wordAt8 _ (8 * i))) b)
  replace hb8 : b < 8 := hb8
  have hlt : 8 * i + b < (productsRodata.take 11)[j].2.length := by omega
  rw [hb j (by rw [consts_length]; omega), consts_take j _ hj, constW_bytes _ ht i hi b hb8,
    hby _ (List.mem_of_mem_take ht) _ hlt]
  rw [List.getD_eq_getElem?_getD]
  generalize (productsRodata.take 11)[j].2 = xs at hlt ⊢
  rw [List.getElem?_eq_getElem hlt]
  rfl

/-- A range of the stack below the frame: data memory, apart from the frame, the `Leaves` and the
GOT slots, outer memory. -/
theorem stack_fresh (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 48 ≤ S) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {b : BitVec 64} {n : Nat} (h1 : (rspOf m0).toNat - S ≤ b.toNat)
    (h2 : b.toNat + n ≤ (rspOf m0).toNat - 48) :
    Mapped d.dmem b n ∧ NoWrap b n ∧ Apart b n (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
      Apart b n (reg m0 .rsi) 288 ∧
      (∀ l ∈ gots, Apart b n (gotAddr l) 8) ∧ ∀ i < n, Out σ0 S m0 T sc a (b + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  have h48 := rsp_sub_toNat hs (n := 48) hS
  obtain ⟨⟨-, hlap⟩, -, -⟩ := leaves_region hpre
  unfold Apart at hlap
  rw [rsp_sub_toNat hs le_rfl] at hlap
  refine ⟨fun i hi => hk _ (stack_mapped hs (by omega) (by omega) i hi), by unfold NoWrap; omega,
    by unfold Apart; rw [h48]; omega, by unfold Apart; omega, fun l hl => ?_, fun i hi => .inr (.inl ?_)⟩
  · obtain ⟨-, hnw, hap, -⟩ := (got_facts hpre).1.1 l hl
    unfold Apart at hap ⊢
    rw [rsp_sub_toNat hs le_rfl] at hap
    omega
  · rw [below_iff hs hS, toNat_add_ofNat _ _ (by omega)]; omega

/-! ## The runtime -/

/-- **The runtime at the entry**, as `RtAt` states it. -/
theorem rtAt_entry (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) :
    RtAt rt σ0 m0 σ0 m0 :=
  ⟨(pre_rt hpre).2.1, ⟨(pre_rt hpre).2.2.1, (pre_rt hpre).2.2.2.2.1⟩, fun _ h => .inl h⟩

/-- **The runtime across writes to the stack** (the frame, the local area): its state kept. -/
theorem rtAt_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d d' : MachineData} (hrt : RtAt rt σ0 m0 σ d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ x, R x → scratchRet m0 S x) : RtAt rt σ0 m0 σ d' := by
  have hst := pre_stack hpre
  refine hrt.frame hs hk (fun x hx ho => ?_) fun l hl i hi h => (pre_rt hpre).2.2.2.2.2 l hl i hi (hR _ h)
  have hsr := hR x hx
  rcases hrt.2.2 x ho with h | h
  · exact (pre_rt hpre).2.2.2.1 x hsr h
  · obtain ⟨h1, h2⟩ := (scratchRet_iff hst).mp hsr
    have hm : (m0.dmem.get? x).isSome := by
      simpa using stack_mapped hst (b := x) (n := 1) h1 (by omega) 0 (by omega)
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm

/-! ## A callee's stack -/

/-- A callee entered by a call from the local area's base `l` (`LocOk`), RSP `l - 8`, with `Sr`
bytes of stack: its stack and return address are the function's, below its frame. -/
theorem callee_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d : MachineData} (hd : rspOf d = l - 8#64)
    {x : BitVec 64} (hx : scratchRet d Sr x) :
    scratchRet m0 S x ∧ x.toNat < (rspOf m0).toNat - 48 := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  obtain ⟨-, hl1, hl2⟩ := hl
  have h8 : (l - 8#64).toNat = l.toNat - 8 := toNat_sub_ofNat (by omega)
  unfold scratchRet at hx
  rw [hd, inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at hx
  rw [scratchRet_iff hs]
  omega

/-- A callee's scratch stack is outer memory. -/
theorem callee_out (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d : MachineData} (hd : rspOf d = l - 8#64)
    {x : BitVec 64} (hx : scratch d Sr x) : Out σ0 S m0 T sc a x := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  obtain ⟨-, hl1, hl2⟩ := hl
  have h8 : (l - 8#64).toNat = l.toNat - 8 := toNat_sub_ofNat (by omega)
  unfold scratch at hx
  rw [hd, inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at hx
  exact .inr (.inl ((below_iff hs (by omega)).mpr ⟨by omega, by omega⟩))

/-- **A callee's stack**, entered by a call from the local area's base. -/
theorem callee_stackOk (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d : MachineData}
    (hd : rspOf d = l - 8#64) (hk : Kept m0.dmem d.dmem) : StackOk d Sr := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  obtain ⟨-, hl1, hl2⟩ := hl
  have h8 : (l - 8#64).toNat = l.toNat - 8 := toNat_sub_ofNat (by omega)
  refine ⟨by rw [hd]; omega, by rw [hd]; omega, fun i hi => ?_⟩
  have he : rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i =
      rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (l.toNat - 8 - Sr + i - ((rspOf m0).toNat - S)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega),
      toNat_add_ofNat _ _ (by rw [rsp_sub_toNat hs le_rfl]; omega), rsp_sub_toNat hs le_rfl]
    omega
  rw [he]
  exact hk _ (hs.2.2 _ (by omega))

/-- **A callee's runtime precondition**, entered by a call from the local area's base. -/
theorem callee_rtPre (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {σ : RtState} {d : MachineData}
    (hd : rspOf d = l - 8#64) (hk : Kept m0.dmem d.dmem) (hrt : RtAt rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  refine ⟨callee_stackOk hpre hSr hl hd hk, hrt.1, hrt.2.1.1, fun x hx ho => ?_,
    hrt.2.1.2, fun l' hl' i hi h => (pre_rt hpre).2.2.2.2.2 l' hl' i hi (callee_stack hpre hSr hl hd h).1⟩
  · obtain ⟨hsr, -⟩ := callee_stack hpre hSr hl hd hx
    rcases hrt.2.2 x ho with h | h
    · exact (pre_rt hpre).2.2.2.1 x hsr h
    · obtain ⟨h1, h2⟩ := (scratchRet_iff hs).mp hsr
      have hm : (m0.dmem.get? x).isSome := by
        simpa using stack_mapped hs (b := x) (n := 1) h1 (by omega) 0 (by omega)
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at hm
      cases hm

/-! ## The `Leaves`' words -/

/-- The three `Leaves` at RSI, tree `t`'s at `96 t`. -/
def LeavesIn (a : ProductsArgs) (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ t : Fin 3, LeavesAt d (off (reg m0 .rsi) (leavesBytes * t.val)) (a.bufs t) (a.leaves t)

omit [Host] in
/-- Tree `t`'s `ones` (its length at `88 + 96 t`, its buffer at `80 + 96 t`) and the first tree's
values' length (at `16`), as the `Leaves` hold them. -/
theorem LeavesIn.words {d : DataMem} (h : LeavesIn a m0 d) (t : Fin 3) :
    UsizeAt d (reg m0 .rsi + BitVec.ofNat 64 (88 + 96 * t.val)) (a.leaves t).ones.length ∧
      UsizeAt d (reg m0 .rsi + BitVec.ofNat 64 (80 + 96 * t.val)) (a.bufs t).ones.1.toNat ∧
      UsizeAt d (reg m0 .rsi + BitVec.ofNat 64 16) (a.leaves 0).values.length := by
  obtain ⟨-, -, -, ⟨cap, -, hp, hl, -⟩, -, -⟩ := h t
  obtain ⟨⟨⟨⟨cap0, -, -, hv, -⟩, -⟩, -⟩, -⟩ := h 0
  rw [off_off, off_off] at hp hl
  rw [Fin.val_zero, Nat.mul_zero, off_off, Nat.zero_add] at hv
  refine ⟨?_, ?_, hv⟩
  · rwa [show leavesBytes * t.val + 72 + 16 = 88 + 96 * t.val by unfold leavesBytes; omega] at hl
  · rwa [show leavesBytes * t.val + 72 + 8 = 80 + 96 * t.val by unfold leavesBytes; omega] at hp

/-- The `Leaves`' words at the entry (`LeavesIn.words`). -/
theorem leaves_words (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (t : Fin 3) :
    UsizeAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 (88 + 96 * t.val)) (a.leaves t).ones.length ∧
      UsizeAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 (80 + 96 * t.val)) (a.bufs t).ones.1.toNat ∧
      UsizeAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 16) (a.leaves 0).values.length :=
  LeavesIn.words (fun t => (hpre.2.2.2.2.2.1 t).1) t

omit [Host] in
/-- Two `usize`s at one address are one. -/
theorem UsizeAt.unique {d : DataMem} {a : BitVec 64} {x y : Nat} (hx : UsizeAt d a x) (hy : UsizeAt d a y) :
    x = y := by
  have := congrArg BitVec.toNat ((word_of_usizeAt hx).symm.trans (word_of_usizeAt hy))
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at this

/-- The bytes a `Leaves` at `p` holds: its 96, then its buffers' elements. -/
def leavesFoot (p : BitVec 64) (b : LeavesBufs) (l : LeafVecs) : List (BitVec 64 × Nat) :=
  [(p, 96), (b.values.1, 24 * l.values.length), (b.fours.1, 24 * l.fours.length),
    (b.sixteens.1, 24 * l.sixteens.length), (b.ones.1, 16 * l.ones.length)]

omit [Host] in
/-- **A `Leaves` across writes** that miss its bytes. -/
theorem LeavesAt.keep {d d' : DataMem} {R : BitVec 64 → Prop} {p : BitVec 64} {b : LeavesBufs}
    {l : LeafVecs} (h : LeavesAt d p b l) (hs : SameOutside d d' R)
    (hR : ∀ x, InRegions (leavesFoot p b l) x → (d.get? x).isSome → ¬R x) : LeavesAt d' p b l := by
  let Ok (x : BitVec 64) : Prop := (d.get? x).isSome → ¬R x
  have hin : ∀ r ∈ leavesFoot p b l, ∀ i < r.2, Ok (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi => hR _ ⟨r, hr, inRange_add_self hi⟩
  have hoff : ∀ (a : BitVec 64) (k i : Nat), off a k + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (k + i) :=
    fun a k i => by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ku : ∀ {a : BitVec 64} {n : Nat}, (∀ i < 8, Ok (a + BitVec.ofNat 64 i)) → UsizeAt d a n →
      UsizeAt d' a n := fun hr hu => ⟨hu.1, fun i hi =>
        (hs _ (hr i (by simpa only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] using hi) (by rw [hu.2 i hi]; rfl))).trans (hu.2 i hi)⟩
  have kv : ∀ {a ptr : BitVec 64} {n : Nat}, (∀ i < 24, Ok (a + BitVec.ofNat 64 i)) → VecAt d a ptr n →
      VecAt d' a ptr n := fun hr ⟨cap, h0, h8, h16, hrest⟩ =>
    ⟨cap, ku (fun i hi => hr i (by omega)) h0, ku (fun i hi => by rw [hoff]; exact hr _ (by omega)) h8,
      ku (fun i hi => by rw [hoff]; exact hr _ (by omega)) h16, hrest⟩
  have hlen : ∀ xs : List LeanVM.Parameters.E, (xs.flatMap LeanVM.Parameters.E.toBytes).length = 24 * xs.length := fun xs => by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, LayoutTables.E_toBytes_length, ih, List.length_cons]
      omega
  have ke : ∀ r ∈ leavesFoot p b l, ∀ {xs : List LeanVM.Parameters.E}, 24 * xs.length ≤ r.2 → EsAt d r.1 xs → EsAt d' r.1 xs :=
    fun r hr xs hx he => ⟨he.1, fun i hi =>
      (hs _ (hin r hr i (by rw [hlen] at hi; omega) (by rw [he.2 i hi]; rfl))).trans (he.2 i hi)⟩
  have hp : (p, 96) ∈ leavesFoot p b l := by simp [leavesFoot]
  have hk : ∀ k, k + 24 ≤ 96 → ∀ i < 24, Ok (off p k + BitVec.ofNat 64 i) :=
    fun k hk i hi => by rw [hoff]; exact hin _ hp _ (by omega)
  have h0 : ∀ i < 24, Ok (p + BitVec.ofNat 64 i) := fun i hi => hin _ hp i (by omega)
  have ho : (b.ones.1, 16 * l.ones.length) ∈ leavesFoot p b l := by simp [leavesFoot]
  obtain ⟨⟨⟨hv, hve⟩, hvc⟩, ⟨⟨hf, hfe⟩, hfc⟩, ⟨⟨h16, hse⟩, hsc⟩, hov, hoc, hr⟩ := h
  refine ⟨⟨⟨kv h0 hv, ke (b.values.1, 24 * l.values.length) (by simp [leavesFoot]) le_rfl hve⟩,
      ku (fun i hi => h0 i (by omega)) hvc⟩,
    ⟨⟨kv (hk 24 (by omega)) hf, ke (b.fours.1, 24 * l.fours.length) (by simp [leavesFoot]) le_rfl hfe⟩,
      ku (fun i hi => hk 24 (by omega) i (by omega)) hfc⟩,
    ⟨⟨kv (hk 48 (by omega)) h16, ke (b.sixteens.1, 24 * l.sixteens.length) (by simp [leavesFoot]) le_rfl hse⟩,
      ku (fun i hi => hk 48 (by omega) i (by omega)) hsc⟩,
    kv (hk 72 (by omega)) hov, ku (fun i hi => hk 72 (by omega) i (by omega)) hoc, hr.1, fun i hi => ?_⟩
  obtain ⟨u0, u8⟩ := hr.2 i hi
  exact ⟨ku (fun j hj => by rw [hoff]; exact hin _ ho _ (by omega)) u0,
    ku (fun j hj => by rw [hoff]; exact hin _ ho _ (by omega)) u8⟩

omit [Host] in
/-- **Runs across writes** that miss their `16` bytes each. -/
theorem RangesAt.keep {d d' : DataMem} {R : BitVec 64 → Prop} {b : BitVec 64} {rs : List (Nat × Nat)}
    (h : RangesAt d b rs) (hs : SameOutside d d' R) (hR : ∀ i < 16 * rs.length, ¬R (b + BitVec.ofNat 64 i)) :
    RangesAt d' b rs := by
  have hoff : ∀ k j : Nat, off b k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := fun k j => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ku : ∀ {k n : Nat}, k + 8 ≤ 16 * rs.length → UsizeAt d (off b k) n → UsizeAt d' (off b k) n :=
    fun hk hu => ⟨hu.1, fun j hj => by
      have hj8 : j < 8 := by
        simpa only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] using hj
      exact (hs _ (by rw [hoff]; exact hR _ (by omega))).trans (hu.2 j hj)⟩
  exact ⟨h.1, fun i hi => ⟨ku (by omega) (h.2 i hi).1, ku (by omega) (h.2 i hi).2⟩⟩

/-- **A byte the runtime owned or that was not data memory at the entry** is off the stack. -/
theorem new_not_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : σ0.own x ∨ Unm m0 x) : ¬scratchRet m0 S x := by
  have hst := pre_stack hpre
  intro h
  rcases hx with hx | hx
  · exact (pre_rt hpre).2.2.2.1 x h hx
  · obtain ⟨h1, h2⟩ := (scratchRet_iff hst).mp h
    have hm : (m0.dmem.get? x).isSome := by
      simpa using stack_mapped hst (b := x) (n := 1) h1 (by omega) 0 (by omega)
    unfold Unm at hx
    rw [Option.isNone_iff_eq_none.mp hx] at hm
    cases hm

omit [Host] in
/-- An entry line's byte, as `RtMem` states it, is in the scratches' lines. -/
theorem line_blocks {x : BitVec 64} (h : ∃ i < T, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 x) :
    InRegions (sc.blocks T) x :=
  let ⟨i, hi, hx⟩ := h
  ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hx⟩

/-- **Memory a call may change at the entry** (`RtMem`: the runtime's, not data memory, or an entry
line's) is off the stack. -/
theorem rtMem_not_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : RtMem σ0 T sc.lines m0.dmem x) : ¬scratchRet m0 S x := by
  rcases hx with h | h | h
  · exact new_not_stack hpre (.inl h)
  · exact new_not_stack hpre (.inr h)
  · exact line_not_stack hpre (line_blocks h)

/-- **The runtime's memory along a dispatch** (`RtAtM`: what a call may change at the entry or a
byte of a block the call may free) is off the stack. -/
theorem rtMemT_not_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) : ¬scratchRet m0 S x :=
  hx.elim (rtMem_not_stack hpre) fun h => regions_not_stack hpre (freed_regions h)

/-- **A callee's runtime precondition** (`callee_rtPre`), the runtime along a dispatch (`RtAtM`). -/
theorem callee_rtPreM (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {σ : RtState} {d : MachineData}
    (hd : rspOf d = l - 8#64) (hk : Kept m0.dmem d.dmem) (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d) :
    RtPre rt Sr σ d :=
  ⟨callee_stackOk hpre hSr hl hd hk, hrt.1, hrt.2.1.1,
    fun x hx ho => rtMemT_not_stack hpre (hrt.2.2 x ho) (callee_stack hpre hSr hl hd hx).1,
    hrt.2.1.2, fun l' hl' i hi h => (pre_rt hpre).2.2.2.2.2 l' hl' i hi (callee_stack hpre hSr hl hd h).1⟩

/-- **An argument's byte** is none of the runtime's at the entry. -/
theorem regions_not_own (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : InRegions (a.regions m0) x) : ¬σ0.own x := by
  obtain ⟨r, hr, hxr⟩ := hx
  obtain ⟨-, hown, -⟩ :=
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have e : off r.1 (x - r.1).toNat = x := by
    rw [off, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact e ▸ hown _ hxr

/-- **A `Leaves`' bytes** are the arguments' regions': its 96 among the three `Leaves`, its
buffers' elements in its blocks (`a.taken`). -/
theorem leaves_foot (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (t : Fin 3)
    {x : BitVec 64} (hx : InRegions (leavesFoot (off (reg m0 .rsi) (leavesBytes * t.val)) (a.bufs t) (a.leaves t)) x) :
    InRegions (a.regions m0) x := by
  obtain ⟨r, hr, hxr⟩ := hx
  obtain ⟨⟨⟨hv, hvc⟩, ⟨hf, hfc⟩, ⟨h16, hsc⟩, hov, hoc, -⟩, -⟩ := hpre.2.2.2.2.2.1 t
  have vlen : ∀ {d : DataMem} {q ptr : BitVec 64} {n c : Nat}, VecAt d q ptr n → UsizeAt d q c → n ≤ c :=
    fun ⟨_, h0, _, _, hle, _⟩ hc => (UsizeAt.unique h0 hc) ▸ hle
  have toBlk : ∀ (ptr : BitVec 64) (sz len c : Nat), (ptr, sz * c) ∈
      [((a.bufs t).values.1, 24 * (a.bufs t).values.2), ((a.bufs t).fours.1, 24 * (a.bufs t).fours.2),
        ((a.bufs t).sixteens.1, 24 * (a.bufs t).sixteens.2), ((a.bufs t).ones.1, 16 * (a.bufs t).ones.2)] →
      len ≤ c → InRange ptr (sz * len) x → InRegions (a.regions m0) x := by
    intro ptr sz len c hm hle hx
    unfold InRange at hx
    have hsz := Nat.mul_le_mul_left sz hle
    refine ⟨(ptr, sz * c), ?_, show (x - ptr).toNat < sz * c by omega⟩
    simp only [ProductsArgs.regions, ProductsArgs.taken, List.mem_append]
    refine .inr (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, ?_⟩)
    unfold LeavesBufs.blocks
    exact List.mem_filter.mpr ⟨hm, by simpa using (show 0 < sz * c by omega)⟩
  simp only [leavesFoot, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> dsimp only at hxr
  · obtain ⟨⟨hnw, -⟩, -, -⟩ := leaves_region hpre
    have ht := t.isLt
    unfold NoWrap at hnw
    refine ⟨(reg m0 .rsi, 3 * leavesBytes), by simp [ProductsArgs.regions], ?_⟩
    show InRange (reg m0 .rsi) (3 * leavesBytes) x
    unfold leavesBytes at hxr ⊢
    rw [off, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hxr
    rw [inRange_iff (by omega)]
    omega
  · exact toBlk _ 24 _ _ (by simp) (vlen hv.1 hvc) hxr
  · exact toBlk _ 24 _ _ (by simp) (vlen hf.1 hfc) hxr
  · exact toBlk _ 24 _ _ (by simp) (vlen h16.1 hsc) hxr
  · exact toBlk _ 16 _ _ (by simp) (vlen hov hoc) hxr

/-- **The `Leaves` across writes** apart from the arguments' regions. -/
theorem LeavesIn.keep (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {d d' : DataMem}
    (h : LeavesIn a m0 d) {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ x, InRegions (a.regions m0) x → (d.get? x).isSome → ¬R x) : LeavesIn a m0 d' :=
  fun t => LeavesAt.keep (h t) hs fun x hx => hR x (leaves_foot hpre t hx)

/-- **The `Leaves` across writes to the stack.** -/
theorem LeavesIn.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {d d' : DataMem}
    (h : LeavesIn a m0 d) {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ x, R x → scratchRet m0 S x) : LeavesIn a m0 d' :=
  h.keep hpre hs fun x hx _ hr => regions_not_stack hpre hx (hR x hr)

/-! ## The transcript -/

/-- **The transcript across writes** that keep the live blocks and memory and miss the arguments'
regions and the round constants where they are data memory. -/
theorem psPre_keep {σ σ' : RtState} {d d' : DataMem} (h : PsPre σ (reg m0 .rdx) a.ps d) (hl : KeepsLive σ σ')
    (hk : Kept d d') {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ x, InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x →
      (d.get? x).isSome → ¬R x) :
    PsPre σ' (reg m0 .rdx) a.ps d' := by
  obtain ⟨hP, hg, hrc⟩ := h
  have hlen : ProverAsm.Statement.Keccak.rcBytes.length = TranscriptTier.rcSize := ProverAsm.Keccak.X64.Scalar.rcBytes_length
  refine ⟨ProverAsm.Transcript.X64Tier.ProverStateAt.keep hP hl hk hs fun p ⟨r, hr, hp⟩ => ?_, hg,
    fun i hi => (hs _ (hR _ ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
      ProverAsm.Transcript.X64Tier.inRange_add _ (hlen ▸ hi)⟩ (by rw [hrc i hi]; rfl))).trans (hrc i hi)⟩
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hp
  exact hR _ ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)),
    ProverAsm.Transcript.X64Tier.inRange_add _ hj⟩ (ProverAsm.Transcript.X64Tier.ProverStateAt.mapped hP r hr j hj)

/-- An argument's byte or the round constants' is none of the runtime's at the entry. -/
theorem regionsRc_not_own (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x) : ¬σ0.own x := by
  obtain ⟨r, hr, hxr⟩ := hx
  rcases List.mem_append.mp hr with hr | hr
  · exact regions_not_own hpre ⟨r, hr, hxr⟩
  obtain ⟨-, hown, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 r (List.mem_append_right _ hr)
  have e : off r.1 (x - r.1).toNat = x := by
    rw [off, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact e ▸ hown _ hxr

/-- **An argument's byte or the round constants'** was data memory at the entry. -/
theorem regionsRc_mapped (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x) :
    (m0.dmem.get? x).isSome := by
  obtain ⟨r, hr, hxr⟩ := hx
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hxr
  obtain ⟨hP, -, hrc⟩ := hpre.2.2.2.2.2.2.2.2.1
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hpre.2.2.2.2.1 i hi
        · exact leaves_mapped hpre i hi
      · exact ProverAsm.Transcript.X64Tier.ProverStateAt.mapped hP r hr i hi
    · exact ((pre_rt hpre).2.2.1.2.2 r (hpre.2.2.2.2.2.2.1 r hr)).1 i hi
  · simp only [List.mem_singleton] at hr
    subst hr
    have hlen : ProverAsm.Statement.Keccak.rcBytes.length = TranscriptTier.rcSize :=
      ProverAsm.Keccak.X64.Scalar.rcBytes_length
    rw [hrc i (hlen ▸ hi)]
    rfl

/-- An argument's byte or the round constants' is off the stack. -/
theorem regionsRc_not_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x) : ¬scratchRet m0 S x := by
  obtain ⟨r, hr, hxr⟩ := hx
  rcases List.mem_append.mp hr with hr | hr
  · exact regions_not_stack hpre ⟨r, hr, hxr⟩
  obtain ⟨⟨hnw, hap⟩, -, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 r (List.mem_append_right _ hr)
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  intro h
  rw [scratchRet_iff hs] at h
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [rsp_sub_toNat hs le_rfl] at hap
  rw [inRange_iff hnw] at hxr
  omega

/-- **No constant's byte is memory a call may change at the entry** (`RtMem`): not the runtime's nor
unmapped (`RodataSafe`), nor an entry line's (`ScratchPre`); so none is in a block the runtime hands
out during the call (`NewBlkM`), the inputs of `next_level`'s job among them, but a freed block's
(an argument's, apart from the constants by `RodataPre`). -/
theorem not_rodata (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : RtMem σ0 T sc.lines m0.dmem x) : ¬RodataBytes x := by
  rintro ⟨r, hr, hxr⟩
  obtain ⟨hm, hno⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1 r (List.mem_append_left _ (List.mem_append_left _ hr))
  rcases hx with h | h | h
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hxr
    exact (hno i hi).1 h
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hxr
    have := hm i hi
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (blocks_regions (line_blocks h))
      ⟨r, List.mem_append_right _ hr, hxr⟩

/-- **`next_level`'s inputs are none of the constants' bytes** when they lie in blocks the runtime handed out
during the call: the dispatch site's obligation of `NextLevelJobSpec`. -/
theorem inputs_not_rodata (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d : MachineData} {bs : List (BitVec 64 × Nat)} (hb : ∀ b ∈ bs, NewBlkM σ0 m0 T sc.lines (freedB a) σ d b.1 b.2)
    {inputs : BitVec 64 → Prop} (hin : ∀ p, inputs p → InRegions bs p) : ∀ p, inputs p → ¬RodataBytes p := by
  intro p hp
  obtain ⟨b, hb', hpb⟩ := hin p hp
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hpb
  rcases ((hb b hb').2.2 i hi).1 with h | h
  · exact not_rodata hpre h
  · exact fun hr => hpre.2.2.2.2.2.2.2.2.2.1.2 _ hr (freed_regions h)

/-- **The transcript across writes to the stack.** -/
theorem psPre_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d d' : DataMem} (h : PsPre σ (reg m0 .rdx) a.ps d) (hk : Kept d d') {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hR : ∀ x, R x → scratchRet m0 S x) : PsPre σ (reg m0 .rdx) a.ps d' :=
  psPre_keep h (fun _ h => h) hk hs fun x hx _ hr => regionsRc_not_stack hpre hx (hR x hr)

end

/-! ## The cuts' common facts -/

/-- What every cut from `f` on carries: the direction flag clear, the local area at ghost 24 and the
return slot 8 below it. -/
structure Base (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  loc : LocOk m0 (g 24)
  ret : g 25 = g 24 - BitVec.ofNat 64 8

/-- The ghosts the edge to `f` loads from the `Leaves` (420 to 426): each tree's `ones`' length and
buffer, the first tree's values' length. -/
def OnesG (a : ProductsArgs) (g : Nat → BitVec 64) : Prop :=
  (∀ t : Fin 3, (g (420 + t.val)).toNat = (a.leaves t).ones.length ∧ g (424 + t.val) = (a.bufs t).ones.1) ∧
    (g 423).toNat = (a.leaves 0).values.length

/-- **`f`'s fact**: `Base`, the runtime as at the entry, the `Leaves`' ghosts (`OnesG`), the `Leaves`
as at the entry. -/
structure PF [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : ProductsArgs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  rt : RtAt rt σ0 m0 σ0 d
  ones : OnesG a g
  leaves : LeavesIn a m0 d.dmem
  ps : PsPre σ0 (reg m0 .rdx) a.ps d.dmem

/-! ## The layers -/

/-- **A layer's `Vec<F192>`** at `x` (cap, pointer, length) holding `l`: empty (cap `0`), or its
buffer a live block the runtime handed out during the call (`NewBlkM`: an entry scratch line's bytes
among them) or one of the `Leaves`' (`a.taken`, the leaves' values, `fours` and `sixteens` moved in
as layers 0, 2 and 4). -/
def LayerAt (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat) (a : ProductsArgs)
    (σ : RtState) (d : MachineData) (x : BitVec 64) (l : List LeanVM.Parameters.E) : Prop :=
  ∃ cap q, UsizeAt d.dmem x cap ∧ UsizeAt d.dmem (off x 8) q.toNat ∧ UsizeAt d.dmem (off x 16) l.length ∧
    l.length ≤ cap ∧ EsAt d.dmem q l ∧
    (cap = 0 ∨ (q, 24 * cap) ∈ σ.live ∧ (NewBlkM σ0 m0 T lines (freedB a) σ d q (24 * cap) ∨ (q, 24 * cap) ∈ a.taken))

/-- **A tree's layers' `Vec<Vec<F192>>`** with cap, pointer and length `cap`, `p`, `len` (the words
at `672 + 24 t`, ghosts `120 + 3 t` on in `R`): `ls`, layer `j` at `p + 24 j`, the buffer a live
block the runtime handed out during the call. -/
def LayersAt (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat) (a : ProductsArgs)
    (σ : RtState) (d : MachineData) (cap p len : BitVec 64) (ls : List (Array LeanVM.Parameters.E)) : Prop :=
  len.toNat = ls.length ∧ ls.length ≤ cap.toNat ∧ (p, 24 * cap.toNat) ∈ σ.live ∧
    NewBlkM σ0 m0 T lines (freedB a) σ d p (24 * cap.toNat) ∧
    ∀ j (h : j < ls.length), LayerAt σ0 m0 T lines a σ d (off p (24 * j)) ls[j].toList

/-- **A tree's stored layers** `ls`: `D + 1` of them, each even level and the root a stored prefix of
the product tree's level, the identity past it (`StoresLevel`); the odd ones below the root any
(`build_layers` leaves them empty). -/
def LayersOf (D : Nat) (P : Array LeanVM.Parameters.E) (ls : List (Array LeanVM.Parameters.E)) : Prop :=
  ls.length = D + 1 ∧ ∀ j ≤ D, (j % 2 = 0 ∨ j = D) →
    StoresLevel (ls.getD j #[]).toList ((LeanVM.Prover.treeLayers D P).getD j #[])

end

end ProverAsm.Bus.X64.Products
