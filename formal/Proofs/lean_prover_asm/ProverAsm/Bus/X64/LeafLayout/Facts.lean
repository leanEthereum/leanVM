module

public import ProverAsm.Bus.X64.LeafLayout.Cuts
public import ProverAsm.Contract.Bus.LeafLayout
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Facts

/-!
# `leaf::layout`: the memory its cuts share

The frame is 80 bytes below the return address, as `stack_offsets`', so the function's outer memory, its heap part
and the bytes it only reads are `stack_offsets`' (`StackOffsets.Out`, `Hp`, `Mine`). The lemmas here take the
runtime's precondition at the entry (`RtPre`) where `stack_offsets`' take its whole contract: the stack's bytes, the
frame's, a callee's stack, a leaf that writes the frame only (`rtAt_leaf`), a cut's dirty bytes (`mine_kept`). The
entry state `LeafLayoutPre` gives the bytes `layout` only reads: the blocks, the result, the GOT slots.
-/

namespace ProverAsm.Bus.X64.LeafLayout

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.LeafLayout ProverAsm.Model.Bus.Balance
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (Out Hp Mine DirtyOk FrOnly PoolsAt base17 usizes_mapped)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {bs : List Block} {m0 : MachineData}

/-! ## The entry state -/

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : LeafLayoutPre rt S σ0 bs m0) :
    RtPre rt S σ0 m0 ∧ Mapped m0.dmem (reg m0 .rdi) 32 ∧ KappasAt m0.dmem (reg m0 .rsi) bs ∧
      (reg m0 .rdx).toNat = bs.length ∧ (∀ b ∈ bs, b.kappa < 64) ∧
      (bs.map fun b ↦ 2 ^ b.kappa).sum < 2 ^ 64 ∧
      Regions σ0 m0 S (leafAreas (reg m0 .rdi) (reg m0 .rsi) bs.length) ∧
      PoolsAt σ0 S (leafAreas (reg m0 .rdi) (reg m0 .rsi) bs.length) m0 ∧ m0.df = false := by
  unfold LeafLayoutPre at hpre; exact hpre

/-- The entry state's runtime precondition. -/
theorem pre_rt (hpre : LeafLayoutPre rt S σ0 bs m0) : RtPre rt S σ0 m0 := (pre_parts hpre).1

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The stack's bounds at the entry. -/
theorem stack_facts (hrt : RtPre rt S σ0 m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hrt.1.1, hrt.1.2.1⟩

/-- The stack's bytes are data memory at the entry and not the runtime's. -/
theorem stack_ok (hrt : RtPre rt S σ0 m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  refine ⟨?_, hrt.2.2.2.1 a h⟩
  unfold scratchRet at h
  rw [inRange_iff (by omega), hlo] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  exact hrt.1.2.2 i hi

/-- The frame's 88 bytes, from 80 below the entry's RSP. -/
theorem frame_stack (hrt : RtPre rt S σ0 m0) (hS : 80 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 80 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A frame byte: data memory at the entry, not the runtime's, not outer memory. -/
theorem frame_ok (hrt : RtPre rt S σ0 m0) (hS : 80 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 80 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hm, ho⟩ := stack_ok hrt (frame_stack hrt hS h1 h2)
  refine ⟨hm, ho, fun h => h.elim ho fun h => ?_⟩
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h
  omega

/-- The outer memory is the runtime's at the entry or on the stack. -/
theorem out_cases (hrt : RtPre rt S σ0 m0) {a : BitVec 64} (h : Out σ0 S m0 a) : σ0.own a ∨ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  refine h.imp id fun h => ?_
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega)] at h ⊢
  omega

/-- The outer memory is the runtime's or the scratch stack. -/
theorem out_scratch (hrt : RtPre rt S σ0 m0) {a : BitVec 64} (h : Out σ0 S m0 a) : σ0.own a ∨ scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  refine h.imp id fun h => ?_
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega)] at h ⊢
  omega

/-- The frame's 80 bytes below RSP are scratch. -/
theorem frame_scratch (hrt : RtPre rt S σ0 m0) (hS : 80 ≤ S) {a : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 80) 80 a) : scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at h
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A byte the function only reads is not outer memory. -/
theorem mine_not_out (hrt : RtPre rt S σ0 m0) {a : BitVec 64} (h : Mine σ0 S m0 a) : ¬Out σ0 S m0 a :=
  fun ho => (out_cases hrt ho).elim h.2.1 h.2.2

/-- A range of bytes at the entry that is data memory, none the runtime's, off the stack. -/
theorem mine_of_region (hrt : RtPre rt S σ0 m0) {b : BitVec 64} {n : Nat} (hmap : Mapped m0.dmem b n)
    (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ0.own (off b i)) {i : Nat} (hi : i < n) :
    Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hnw, hap⟩ := hoff
  refine ⟨hmap i hi, hown i hi, fun hs => ?_⟩
  unfold scratchRet at hs
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0, toNat_add_ofNat _ _ (by omega)] at hs
  rw [toNat_sub_ofNat hS0] at hap
  omega

/-- A byte the runtime owned or that was no data memory at the entry is no stack byte. -/
theorem heap_not_stack (hrt : RtPre rt S σ0 m0) {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a) : ¬scratchRet m0 S a :=
  fun hs => by
    obtain ⟨hm, ho⟩ := stack_ok hrt hs
    rcases h with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

omit [Kraken.Labels] in
/-- A byte the runtime owned or that was no data memory at the entry is no byte the function only reads. -/
theorem heap_not_mine {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a) : ¬Mine σ0 S m0 a := fun hm =>
  h.elim hm.2.1 hm.not_unm

end

/-! ## The bytes `layout` only reads -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {bs : List Block} {m0 : MachineData}

/-- The regions of the entry state. -/
theorem pre_regions (hpre : LeafLayoutPre rt S σ0 bs m0) :
    (∀ r ∈ leafAreas (reg m0 .rdi) (reg m0 .rsi) bs.length,
      OffStack m0 S r.1 r.2 ∧ (∀ i < r.2, ¬σ0.own (off r.1 i)) ∧ GotApart r.1 r.2) ∧
    (leafAreas (reg m0 .rdi) (reg m0 .rsi) bs.length).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
  (pre_parts hpre).2.2.2.2.2.2.1

/-- The GOT slots of `syms`, the runtime's (`RtPre`'s `GotSlots`), apart from the stack and the nonempty areas,
none of them the runtime's. -/
theorem pre_got (hpre : LeafLayoutPre rt S σ0 bs m0) :
    GotAt m0 S ((leafAreas (reg m0 .rdi) (reg m0 .rsi) bs.length).filter fun r => 0 < r.2) syms ∧
      ∀ l ∈ syms, ∀ i < 8, ¬σ0.own (off (gotAddr l) i) :=
  gotAt_of_regions (pre_rt hpre) (pre_parts hpre).2.2.2.2.2.2.1 (by decide)

/-- The `40 n` bytes of the blocks fit below `2^64`. -/
theorem len40 (hpre : LeafLayoutPre rt S σ0 bs m0) : 40 * bs.length ≤ 2 ^ 64 := by
  have := (pre_parts hpre).2.2.1.1
  unfold NoWrap at this
  omega

/-- **The blocks are the function's to read**: their bytes. -/
theorem blocks_mine (hpre : LeafLayoutPre rt S σ0 bs m0) {i : Nat} (hi : i < 40 * bs.length) :
    Mine σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 i) := by
  obtain ⟨hrt, -, ⟨-, hmap, -⟩, -⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := (pre_regions hpre).1 (reg m0 .rsi, 40 * bs.length) (by simp [leafAreas])
  exact mine_of_region hrt hmap hoff hown hi

/-- **The result is the function's** until the exit: its 32 bytes. -/
theorem res_mine (hpre : LeafLayoutPre rt S σ0 bs m0) {i : Nat} (hi : i < 32) :
    Mine σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨hrt, hmap, -⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := (pre_regions hpre).1 (reg m0 .rdi, 32) (by simp [leafAreas])
  exact mine_of_region hrt hmap hoff hown hi

/-- **A GOT slot is the function's to read.** -/
theorem got_mine (hpre : LeafLayoutPre rt S σ0 bs m0) {l : Label} (hl : l ∈ syms) {i : Nat} (hi : i < 8) :
    Mine σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hgot, hgown⟩ := pre_got hpre
  obtain ⟨-, hnw, hap, -⟩ := hgot.1 l hl
  exact mine_of_region (pre_rt hpre) (GotAt.mapped hgot hl) ⟨hnw, hap⟩ (hgown l hl) hi

end

end

end ProverAsm.Bus.X64.LeafLayout
