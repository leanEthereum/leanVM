module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Cuts
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Live
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `dying_next`: the memory its cuts share

The frame is 64 bytes below the return address (seven pushes and a callee's return slot). The
function's outer memory `Out` is the runtime's memory at the entry, the stack below the frame and
the tree's live blocks at the entry (`bs`): `free` takes a block back, so a node is a born region.
Along the function the runtime is at some `σ` after the blocks `F` were freed (`RtI`), and the
blocks not freed are as at the entry (`Keep`): the tree's links are read off the entry's memory.

- `pre_parts`, `blk_facts`, `blk_apart`: the precondition, a block's facts, two blocks apart.
- `std_write`: a leaf's writes in the frame, the result and the iterator keep `Mem`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## Memory -/

/-- The address `a` is in one of the blocks `bs`. -/
def InBlocks (bs : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop := ∃ b ∈ bs, InRange b.1 b.2 a

/-- The function's outer memory: the runtime's at the entry, the stack below the frame, the tree's
live blocks at the entry. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (bs : List (BitVec 64 × Nat))
    (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 64) a ∨ InBlocks bs a

/-- The heap part of the frame: none (the outer memory has the blocks). -/
def Hn : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- **What the function may release**: the runtime's memory at the entry, and the tree blocks it
frees (`fr.step.2.2`, the blocks it gives back to the runtime with `free`). -/
abbrev RelB (σ0 : RtState) (fr : Front) (a : BitVec 64) : Prop :=
  σ0.own a ∨ ∃ b ∈ fr.step.2.2, b ∈ fr.blocks ∧ InRange b.1 b.2 a

/-- The last argument of `At2` for the function: its calls into the runtime may release `RelB`. -/
abbrev Rl (σ0 : RtState) (fr : Front) : Option (BitVec 64 → Prop) := rtRel (RelB σ0 fr)

/-- **The runtime at `σ` in `d`** after the blocks `F` were freed: its invariant, its live blocks
apart and mapped, its GOT slots; it owns what it owned at the entry, what was not data memory then
and the blocks freed; its live blocks the entry's without `F`; its threads the entry's. -/
def RtI [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (F : List (BitVec 64 × Nat))
    (σ : RtState) (d : MachineData) : Prop :=
  RtAt rt σ d.dmem ∧ (∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ InBlocks F a) ∧
    σ.live = F.foldl List.erase σ0.live ∧ HoleKept m0 d ∧ SameThreads σ0 σ

/-- **The memory at a cut**, the blocks `F` freed: the direction flag clear, the runtime, the
blocks not freed. -/
def Mem [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (bs F : List (BitVec 64 × Nat))
    (d : MachineData) : Prop :=
  d.df = false ∧ (∃ σ, RtI rt σ0 m0 F σ d) ∧ Keep m0 bs F d

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}

/-- The precondition, unpacked. -/
theorem pre_parts (hpre : DyingNextPre rt S σ0 fr m0) :
    RtPre rt S σ0 m0 ∧ Mapped m0.dmem (reg m0 .rsi) 72 ∧ Mapped m0.dmem (reg m0 .rdi) 24 ∧
      IterAt m0.dmem (reg m0 .rsi) fr ∧ (∀ b ∈ fr.blocks, b ∈ σ0.live) ∧
      Regions σ0 m0 S ((reg m0 .rsi, 72) :: (reg m0 .rdi, 24) :: fr.blocks) ∧
      SlotsOwn σ0 S [(reg m0 .rsi, 72), (reg m0 .rdi, 24)] ["free"] m0 ∧ m0.df = false := by
  unfold DyingNextPre at hpre; exact hpre

/-- The stack's bounds. -/
theorem stack_bounds (hpre : DyingNextPre rt S σ0 fr m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨(pre_parts hpre).1.1.1, (pre_parts hpre).1.1.2.1⟩

/-- **A tree block**: off the stack, none of it the runtime's, apart from the GOT slots, live at
the entry (data memory, not wrapping, not at `0`), apart from the iterator and the result. -/
theorem blk_facts (hpre : DyingNextPre rt S σ0 fr m0) {b : BitVec 64 × Nat} (hb : b ∈ fr.blocks) :
    OffStack m0 S b.1 b.2 ∧ (∀ i < b.2, ¬σ0.own (off b.1 i)) ∧ GotApart b.1 b.2 ∧
      Mapped m0.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧
      Apart (reg m0 .rsi) 72 b.1 b.2 ∧ Apart (reg m0 .rdi) 24 b.1 b.2 := by
  obtain ⟨hrt, -, -, -, hlive, ⟨hall, hpw⟩, -, -⟩ := pre_parts hpre
  obtain ⟨h1, h2, h3⟩ := hall b (by simp [hb])
  obtain ⟨h4, h5, h6, -⟩ := hrt.2.2.1.2.2 b (hlive b hb)
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw
  exact ⟨h1, h2, h3, h4, h5, h6, hpw.1.2 b hb, hpw.2.1 b hb⟩

/-- **A tree block not yet freed** is data memory in a state `d` of the function. -/
theorem blk_mapped (hpre : DyingNextPre rt S σ0 fr m0) {F : List (BitVec 64 × Nat)} {d : MachineData}
    (hM : Mem rt σ0 m0 fr.blocks F d) {b : BitVec 64 × Nat} (hb : b ∈ fr.blocks) (hbF : b ∉ F) :
    ∀ i < b.2, (d.dmem.get? (b.1 + BitVec.ofNat 64 i)).isSome := fun i hi => by
  rw [hM.2.2 b hb hbF i hi]
  exact (blk_facts hpre hb).2.2.2.1 i hi

/-- **A byte that is not data memory** in a state `d` of the function, the blocks `F` freed: it was the
runtime's or not data memory at the entry, or lies in a block freed. -/
theorem none_own (hpre : DyingNextPre rt S σ0 fr m0) {F : List (BitVec 64 × Nat)} {d : MachineData}
    (hk : KeptRel (Rl σ0 fr) m0.dmem d.dmem) (hkeep : Keep m0 fr.blocks F d) {a : BitVec 64}
    (h : (d.dmem.get? a).isNone) : σ0.own a ∨ Unm m0 a ∨ InBlocks F a := by
  rcases hk.isNoneRt h with hR | hu
  · rcases hR with ho | ⟨b, -, hb, hin⟩
    · exact .inl ho
    · by_cases hbF : b ∈ F
      · exact .inr (.inr ⟨b, hbF, hin⟩)
      · obtain ⟨-, -, -, hmap, hnw, -⟩ := blk_facts hpre hb
        obtain ⟨i, hi, rfl⟩ := addr_of_range (inRange_nat hnw hin).1 (inRange_nat hnw hin).2
        have h2 := hmap i hi
        rw [← hkeep b hb hbF i hi, Option.isNone_iff_eq_none.mp h] at h2
        cases h2
  · exact .inr (.inl hu)

/-- **Two tree blocks** at different places in the list are apart. -/
theorem blk_apart (hpre : DyingNextPre rt S σ0 fr m0) :
    fr.blocks.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
  obtain ⟨-, -, -, -, -, ⟨-, hpw⟩, -, -⟩ := pre_parts hpre
  simp only [List.pairwise_cons] at hpw
  exact hpw.2.2


/-- A byte of the frame's 72 bytes from 64 below the entry's RSP, the result's 24 or the
iterator's 72. -/
def Wide (m0 : MachineData) (a : BitVec 64) : Prop :=
  ((rspOf m0).toNat - 64 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8) ∨
    ((reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 24) ∨
    ((reg m0 .rsi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rsi).toNat + 72)

/-- A byte a leaf may write: the frame's 64 bytes below the entry's RSP, the result's 24, the
iterator's front handle (its first 32) and its length (64 to 72). -/
def StdW (m0 : MachineData) (a : BitVec 64) : Prop :=
  ((rspOf m0).toNat - 64 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) ∨
    ((reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 24) ∨
    ((reg m0 .rsi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rsi).toNat + 32) ∨
    ((reg m0 .rsi).toNat + 64 ≤ a.toNat ∧ a.toNat < (reg m0 .rsi).toNat + 72)

omit [Host] in
theorem StdW.wide {a : BitVec 64} (h : StdW m0 a) : Wide m0 a := by
  unfold StdW at h; unfold Wide; omega

/-- **A byte a leaf may write**: data memory at the entry, not the runtime's, in no tree block and
no GOT slot, not outer memory. -/
theorem stdW_facts (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S) {a : BitVec 64}
    (h : Wide m0 a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬InBlocks fr.blocks a ∧
      (∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i) ∧ ¬Out σ0 S m0 fr.blocks a := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨hrt, hit, hout, -, -, ⟨hall, hpw⟩, -, -⟩ := pre_parts hpre
  have hsub := LayoutTables.rsp_sub (x := rspOf m0) hS0
  -- the iterator and the result
  obtain ⟨⟨hnwI, hapI⟩, hownI, hgI⟩ := hall (reg m0 .rsi, 72) (by simp)
  obtain ⟨⟨hnwO, hapO⟩, hownO, hgO⟩ := hall (reg m0 .rdi, 24) (by simp)
  unfold NoWrap at hnwI hnwO
  unfold Apart at hapI hapO
  rw [hsub] at hapI hapO
  simp only at hnwI hnwO hapI hapO
  -- a block is apart from the three
  have hblk : ∀ b ∈ fr.blocks, ¬InRange b.1 b.2 a := fun b hb hin => by
    obtain ⟨⟨hnw, hap⟩, -, -, -, hnw', -, hai, hao⟩ := blk_facts hpre hb
    have := inRange_nat hnw' hin
    unfold Apart at hap hai hao
    rw [hsub] at hap
    rcases h with h | h | h <;> omega
  have hS' : (rspOf m0 - BitVec.ofNat 64 S).toNat + (S + 8) ≤ 2 ^ 64 := by rw [hsub]; omega
  rcases h with h | h | h
  · -- the frame
    have hsr : scratchRet m0 S a := by
      unfold scratchRet; rw [inRange_iff hS', hsub]; omega
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
      (by rw [hsub]; omega) (by rw [hsub]; omega)
    refine ⟨hrt.1.2.2 i hi, hrt.2.2.2.1 _ hsr, fun ⟨b, hb, hin⟩ => hblk b hb hin,
      fun l hl j hj he => hrt.2.2.2.2.2 l hl j hj (he ▸ hsr), fun ho => ?_⟩
    rcases ho with ho | ho | ⟨b, hb, hin⟩
    · exact hrt.2.2.2.1 _ hsr ho
    · rw [inRange_iff (by rw [hsub]; omega), hsub] at ho
      omega
    · exact hblk b hb hin
  all_goals
    obtain ⟨x, n, hmap, hnw, hap, hown, hg, hx⟩ : ∃ x n, Mapped m0.dmem x n ∧ x.toNat + n ≤ 2 ^ 64 ∧
        (x.toNat + n ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat - S + (S + 8) ≤ x.toNat) ∧
        (∀ i < n, ¬σ0.own (off x i)) ∧ GotApart x n ∧ x.toNat ≤ a.toNat ∧ a.toNat < x.toNat + n :=
      ⟨_, _, by assumption, by assumption, by assumption, by assumption, by assumption, h.1, h.2⟩
    have hin : InRange x n a := (inRange_iff hnw).mpr hx
    obtain ⟨i, hi, rfl⟩ := addr_of_range hx.1 hx.2
    refine ⟨hmap i hi, hown i hi, fun ⟨b, hb, hin⟩ => hblk b hb hin,
      fun l hl j hj he => hg l hl j hj (he ▸ hin), fun ho => ?_⟩
    rcases ho with ho | ho | ⟨b, hb, hin⟩
    · exact hown i hi ho
    · rw [inRange_iff (by rw [hsub]; omega), hsub] at ho
      omega
    · exact hblk b hb hin


/-! ## A cut's standard regions -/

/-- The cut has the standard regions (`rs0`) and the GOT slot's label. -/
def Std (c : Cut2) : Bool := c.rs.take 4 == rs0 && c.labels == [(gotLabel "free", 3)]

/-- A leaf's writes are in the frame below the return address, the result, or the iterator's front
handle or length. -/
def StdLim (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 64)) || (q.1 == 1 && decide (q.2.2 ≤ 24)) ||
    (q.1 == 2 && (decide (q.2.2 ≤ 32) || (decide (64 ≤ q.2.1) && decide (q.2.2 ≤ 72))))

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- The frame's base. -/
theorem base17 (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn c P g st (Rl σ0 fr)) :
    g 17 = rspOf m0 - BitVec.ofNat 64 64 := by
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

/-- **The standard regions** at a cut: the frame, the result, the iterator, the GOT slot. -/
theorem std_regions (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn c P g st (Rl σ0 fr)) (hc : Std c = true) :
    (c.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 64, 72) ∧
      (c.regions g)[1]? = some (reg m0 .rdi, 24) ∧ (c.regions g)[2]? = some (reg m0 .rsi, 72) ∧
      (c.regions g)[3]? = some (g 18, 8) := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  have h : ∀ i < 4, c.rs[i]? = rs0[i]? := fun i hi => by
    rw [← hc.1, List.getElem?_take_of_lt hi]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Cut.regions_get]
  · rw [h 0 (by decide)]; simp [rs0, base17 hA]
  · rw [h 1 (by decide)]; simp only [rs0]; simp; exact hA.fixed.regs .rdi
  · rw [h 2 (by decide)]; simp only [rs0]; simp; exact hA.fixed.regs .rsi
  · rw [h 3 (by decide)]; simp [rs0]

/-- **A byte of a leaf's writes** is one a leaf may write. -/
theorem std_lim (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn c P g st (Rl σ0 fr)) (hc : Std c = true)
    {lim : List (Nat × Nat × Nat)} (hl : StdLim lim = true) {a : BitVec 64}
    (h : ∃ p ∈ lim, ∃ b sz, (c.envAt k g st.data).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) : StdW m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  obtain ⟨r0, r1, r2, -⟩ := std_regions hA hc
  simp only [StdLim, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hl
  have h64 : 64 ≤ (rspOf m0).toNat := by omega
  rcases hl q hq with (⟨hq0, hq1⟩ | ⟨hq0, hq1⟩) | ⟨hq0, hq1 | ⟨hq1, hq2⟩⟩ <;> rw [hq0] at hb'
  · rw [r0] at hb'; cases hb'
    rw [LayoutTables.rsp_sub h64] at h1 h2
    exact .inl ⟨by omega, by omega⟩
  · rw [r1] at hb'; cases hb'
    exact .inr (.inl ⟨by omega, by omega⟩)
  · rw [r2] at hb'; cases hb'
    exact .inr (.inr (.inl ⟨by omega, by omega⟩))
  · rw [r2] at hb'; cases hb'
    exact .inr (.inr (.inr ⟨by omega, by omega⟩))


/-- A tree block's size is below `2^64`. -/
theorem blk_lt (hpre : DyingNextPre rt S σ0 fr m0) {b : BitVec 64 × Nat} (hb : b ∈ fr.blocks) :
    b.2 < 2 ^ 64 := by
  obtain ⟨-, -, -, -, hnw, h0, -⟩ := blk_facts hpre hb
  unfold NoWrap at hnw
  have : b.1.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
  omega

/-- **The memory across a leaf** whose writes are standard. -/
theorem mem_leaf (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn c P g st (Rl σ0 fr)) (hc : Std c = true)
    {st' : MachineState} {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : StdLim lim = true)
    {F : List (BitVec 64 × Nat)} (hF : ∀ f ∈ F, f ∈ fr.blocks)
    (hM : Mem rt σ0 m0 fr.blocks F st.data) : Mem rt σ0 m0 fr.blocks F st'.data := by
  have hso := hm.sameOutside_within hA.wf hw
  have hk := hm.kept_ro hA.wf
  obtain ⟨hdf, ⟨σ, ⟨hinv, hla, hgot⟩, hown, hlive, hhole, hth⟩, hkeep⟩ := hM
  have hW : ∀ a, (∃ p ∈ lim, ∃ b sz, (c.envAt k g st.data).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) → StdW m0 a :=
    fun a h => std_lim hpre hS hA hc hl h
  refine ⟨hm.df.trans hdf, ⟨σ, ⟨rt.inv_frame σ _ _ hinv fun a ho => hso a fun h => ?_,
    LibcWitness.LiveApart.kept hla hk,
    LibcWitness.GotSlots.frame hgot fun l hl i hi => hso _ fun h =>
      (stdW_facts hpre hS (hW _ h).wide).2.2.2.1 l hl i hi rfl⟩, hown, hlive,
    hhole.trans (holeKept_of_match hm hA.wf rfl), hth⟩, fun b hb hbF i hi => ?_⟩
  · obtain ⟨hmap, hn0, hnb, -, -⟩ := stdW_facts hpre hS (hW a h).wide
    rcases hown a ho with h' | h' | ⟨f, hf, hin⟩
    · exact hn0 h'
    · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hmap; cases hmap
    · exact hnb ⟨f, hF f hf, hin⟩
  · rw [← hkeep b hb hbF i hi]
    exact hso _ fun h => (stdW_facts hpre hS (hW _ h).wide).2.2.1 ⟨b, hb, inRange_off hi (blk_lt hpre hb)⟩


/-- A range apart from the runtime's GOT slots is apart from `free`'s. -/
theorem apart_got (hpre : DyingNextPre rt S σ0 fr m0) {x : BitVec 64} {n : Nat} (hg : GotApart x n)
    (hnw : NoWrap x n) (hn : 0 < n) : Apart x n (gotAddr "free") 8 := by
  have hgs := (pre_parts hpre).1.2.2.2.2.1.1 "free" (by simp [runtimeSyms])
  have hnwg := hgs.2.1
  unfold NoWrap at hnw hnwg
  unfold Apart
  by_contra hc
  simp only [not_or, not_le] at hc
  by_cases hle : x.toNat ≤ (gotAddr "free").toNat
  · exact hg "free" (by simp [runtimeSyms]) 0 (by decide)
      ((inRange_iff hnw).mpr (by rw [BitVec.add_zero]; omega))
  · obtain ⟨i, hi, he⟩ := addr_of_range (b := gotAddr "free") (a := x) (n := 8) (by omega) (by omega)
    exact hg "free" (by simp [runtimeSyms]) i hi ((inRange_iff hnw).mpr (by rw [← he]; omega))

/-- **A node region is new at an edge**: bytes `o` to `o + n` of a tree block, data memory, apart
from the standard regions, outer memory (a born region). -/
theorem fresh_node (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S) {B : Cut2}
    {g' : Nat → BitVec 64} {d : MachineData}
    (h0 : (B.regions g')[0]? = some (rspOf m0 - BitVec.ofNat 64 64, 72))
    (h1 : (B.regions g')[1]? = some (reg m0 .rdi, 24))
    (h2 : (B.regions g')[2]? = some (reg m0 .rsi, 72))
    (h3 : (B.regions g')[3]? = some (gotAddr "free", 8)) (hlen : B.rs.length = 5)
    (hborn : B.born = [4]) {b : BitVec 64 × Nat} (hb : b ∈ fr.blocks)
    (hmapd : ∀ i < b.2, (d.dmem.get? (b.1 + BitVec.ofNat 64 i)).isSome) {o n : Nat}
    (hn : 0 < n) (hon : o + n ≤ b.2) (h4 : (B.regions g')[4]? = some (b.1 + BitVec.ofNat 64 o, n)) :
    Fresh2 m0 d (Out σ0 S m0 fr.blocks) B g' 4 := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨⟨-, hap⟩, -, hga, -, hnw, -, hai, hao⟩ := blk_facts hpre hb
  have hlt := blk_lt hpre hb
  have hgf := apart_got hpre hga hnw (by omega)
  have hsub := LayoutTables.rsp_sub (x := rspOf m0) hS0
  unfold NoWrap at hnw
  unfold Apart at hap hai hao hgf
  rw [hsub] at hap
  have hbo : (b.1 + BitVec.ofNat 64 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  intro r hr b' n' hb'
  have hr4 : r = 4 := by
    have := (Cut.regions_get B.toCut g' r).symm.trans hb'
    rcases Nat.lt_or_ge r 5 with h | h
    · omega
    · rw [List.getElem?_eq_none (by omega)] at this; cases this
  subst hr4
  rw [h4, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  refine ⟨fun i hi => by rw [addr_add]; exact hmapd _ (by omega), by unfold NoWrap; omega,
    fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by simp [hborn]) h, fun _ i hi => .inl ?_⟩
  · have hr2 : r2 < 4 := by
      have := (Cut.regions_get B.toCut g' r2).symm.trans hb2
      rcases Nat.lt_or_ge r2 5 with h | h
      · omega
      · rw [List.getElem?_eq_none (by omega)] at this; cases this
    unfold Apart
    rw [hbo]
    match r2, hr2 with
    | 0, _ =>
      rw [h0, Option.some.injEq, Prod.mk.injEq] at hb2; obtain ⟨rfl, rfl⟩ := hb2
      rw [LayoutTables.rsp_sub (by omega)]; omega
    | 1, _ =>
      rw [h1, Option.some.injEq, Prod.mk.injEq] at hb2; obtain ⟨rfl, rfl⟩ := hb2; omega
    | 2, _ =>
      rw [h2, Option.some.injEq, Prod.mk.injEq] at hb2; obtain ⟨rfl, rfl⟩ := hb2; omega
    | 3, _ =>
      rw [h3, Option.some.injEq, Prod.mk.injEq] at hb2; obtain ⟨rfl, rfl⟩ := hb2; omega
  · refine .inr (.inr ⟨b, hb, ?_⟩)
    rw [addr_add]
    exact inRange_off (by omega) hlt

end

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext
