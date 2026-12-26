module

public import ProverAsm.Witness.Commit
public import ProverAsm.Bus.X64.LayoutTables.ContractFlushes
public import ProverAsm.Bus.X64.LayoutTables.Term.Leaf

/-!
# `drop_glue::<Form>`'s and `Flushes::counted`'s closure's preconditions hold

One entry state on which every hypothesis of `DropFormPre` holds at once (`dropForm_pre`), and one for
`CountedClosurePre` (`countedClosure_pre`), so neither is vacuous. The form is `constant(SEP_STATE)`: a one-key
leaf (544 bytes at `nd`, the empty key's dangling buffer `8`, the value `E::ONE`) and its 24 bytes at `fa`, the
leaf the runtime's one live block. For the closure, the counter is that form; the prefix two empty forms, the
suffix one, all zero bytes; the result's 24 bytes and the closure's (the two slices and the suffix's length)
apart. 64 bytes of stack below RSP `0x70008` (8 past a multiple of 16). The runtime is one whose invariant always
holds, owning nothing; the labels are `ProverAsm.Witness.Commit`'s (every runtime GOT slot at `0`, holding `0x401000`).
The memory is the bytes of a list of apart regions (`storeAll`), whose layout is checked once (`layOk`).
-/

@[expose] public section

namespace ProverAsm.Witness.LayoutForms

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Model.Layout.Verifier
open ProverAsm.Witness.Commit ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open XmssAsm.Witness LeanVM.Parameters
open ProverAsm.Statement.TranscriptTier (BlocksLive)

set_option maxRecDepth 100000

/-- RSP at the entry. -/
abbrev rsp : BitVec 64 := 0x70008

/-- The form, the leaf, the prefix, the suffix, the closure, the result. -/
abbrev fa : BitVec 64 := 0x10000
abbrev nd : BitVec 64 := 0x20000
abbrev pf : BitVec 64 := 0x12000
abbrev sf : BitVec 64 := 0x13000
abbrev cl : BitVec 64 := 0x14000
abbrev res : BitVec 64 := 0x15000

/-- The leaf's 544 bytes: parent `0`, the empty key (capacity `0`, buffer `8`, length `0`), the value `E::ONE`,
one key. -/
def leafBytes : List UInt8 :=
  w 0 ++ w 0 ++ w 8 ++ w 0 ++ z 240 ++ [sepStateRs].flatMap E.toBytes ++ z 242 ++ [1, 0] ++ z 4

/-- The regions: the GOT slot, the stack and the return address, the form, the leaf, the prefix, the suffix, the
closure, the result. -/
def ents : List Ent := [
  (0, 104, (List.replicate 13 (w 0x401000)).flatten), (rsp - BitVec.ofNat 64 64, 72, z 72), (fa, 24, w 0x20000 ++ w 0 ++ w 1), (nd, 544, leafBytes),
  (pf, 48, z 48), (sf, 24, z 24), (cl, 24, w 0x12000 ++ w 0x13000 ++ w 1), (res, 24, z 24)]

theorem layOk : LayOk (ents.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem ents_len : ∀ e ∈ ents, e.2.2.length = e.2.1 := by decide +kernel

/-- The memory. -/
def dm : DataMem := storeAll {} ents

/-- Region `i` of the memory holds its bytes. -/
theorem hold (i : Nat) (h : i < ents.length) : HoldsAt dm ents[i].1 ents[i].2.2 :=
  holdsAt_storeAll ents {} ents_len layOk _ (List.getElem_mem h)

/-- Part of a region holds its part of the bytes. -/
theorem hold_sub {a : BitVec 64} {bs : List UInt8} (h : HoldsAt dm a bs) (j n : Nat) (hn : j + n ≤ bs.length) :
    HoldsAt dm (a + BitVec.ofNat 64 j) ((bs.drop j).take n) := fun i hi => by
  simp only [List.length_take, List.length_drop] at hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (j + i) (by omega)]
  simp

/-- A word of a region. -/
theorem usize {a : BitVec 64} {bs : List UInt8} (h : HoldsAt dm a bs) (j : Nat) (hj : j + 8 ≤ bs.length) {n : Nat}
    (hb : (bs.drop j).take 8 = w n) (hn : n < 2 ^ 64) : UsizeAt dm (a + BitVec.ofNat 64 j) n :=
  ⟨hn, by have := hold_sub h j 8 hj; rw [hb] at this; exact this⟩

theorem hForm : HoldsAt dm fa (w 0x20000 ++ w 0 ++ w 1) := hold 2 (by decide)
theorem hLeaf : HoldsAt dm nd leafBytes := hold 3 (by decide)

/-- The leaf `constant(SEP_STATE)` builds. -/
def leaf : Node := .mk nd [(⟨0, 8⟩, [], sepStateRs)] []

theorem leaf_blocks' : leaf.blocks = [(nd, 544)] := by simp [leaf, Node.blocks, Node.size, Buf.block]

theorem leafAt' : NodeAt dm 0 none leaf := by
  have hl : leafBytes.length = 544 := by decide
  refine leafAt (usize hLeaf 0 (by omega) (by decide) (by decide))
    ⟨vecHdrAt_words (usize hLeaf 8 (by omega) (by decide) (by decide))
      (usize hLeaf 16 (by omega) (n := 8) (by decide) (by decide))
      (usize hLeaf 24 (by omega) (by decide) (by decide)) le_rfl (by decide) (by decide) (by decide),
      fun i hi => absurd hi (by simp)⟩
    ⟨show nd.toNat + 272 + 24 * 1 ≤ 2 ^ 64 by decide, by have := hold_sub hLeaf 272 24 (by omega); rwa [show (leafBytes.drop 272).take 24 =
      [sepStateRs].flatMap E.toBytes by decide] at this⟩ fun t ht => ?_
  have := hold_sub hLeaf 538 2 (by omega) t (by simp only [List.length_take, List.length_drop, hl]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  rw [this]
  have e : (leafBytes.drop 538).take 2 = [1, 0] := by decide
  simp only [e]
  interval_cases t <;> rfl

/-- The form `constant(SEP_STATE)` at `fa`. -/
theorem formAt' : FormAt dm fa (constant sepStateRs) (some leaf) := by
  have := formAt_words (a := fa) (o := 0) (f := constant sepStateRs) (n := leaf)
    (usize hForm 0 (by decide) (by decide) (by decide)) (usize hForm 8 (by decide) (by decide) (by decide))
    (usize hForm 16 (by decide) (by decide) (by decide)) leafAt' rfl (by rw [leaf, leaf_entries]; rfl)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using this

/-- An empty form of zero bytes at `a`. -/
theorem emptyAt {a : BitVec 64} {bs : List UInt8} (h : HoldsAt dm a bs) (j : Nat) (hj : j + 24 ≤ bs.length)
    (h0 : (bs.drop j).take 8 = w 0) (h16 : (bs.drop (j + 16)).take 8 = w 0) :
    FormAt dm (a + BitVec.ofNat 64 j) ⟨[]⟩ none :=
  ⟨usize h j (by omega) h0 (by decide), by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact usize h (j + 16) (by omega) h16 (by decide), rfl⟩

/-- The runtime owns nothing; the leaf is live. -/
def σ : RtState := ⟨fun _ ↦ False, [(nd, 544)], ProverAsm.Runtime.Witness.oneTls 0x37000, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The stack and the GOT. -/
theorem rtPre (m : MachineData) (hd : m.dmem = dm) (hr : rspOf m = rsp) : RtPre rt 64 σ m := by
  have hst : StackOk m 64 := by
    refine ⟨by rw [hr]; decide, by rw [hr]; decide, ?_⟩
    rw [hd, hr]
    exact mapped_of (hold 1 (by decide)) 72 (by decide)
  refine ⟨hst, ProverAsm.Runtime.Witness.one_inv, ⟨fun _ _ _ _ h ↦ h, List.pairwise_singleton _ _, fun b hb ↦ ?_⟩, fun _ _ h ↦ h, ?_,
    fun l hl i hi h ↦ ?_⟩
  · simp only [σ, List.mem_singleton] at hb
    subst hb
    rw [hd]
    exact ⟨mapped_of hLeaf 544 (by decide), noWrap_of (by decide), by decide⟩
  · rw [hd]
    exact gotSlots_at (g := 0) (v := 0x401000) gotAddr_dm (by decide)
      (gotWords_of (hold 0 (by decide) : HoldsAt dm (BitVec.ofNat 64 0) (List.replicate 13 (w 0x401000)).flatten) (by decide) (by decide +kernel))
      (by decide) (fun _ h ↦ h) (by decide)
  · rw [gotAddr_dm l hl] at h
    have hj := runtimeSyms_idxOf_lt l hl
    revert h
    generalize runtimeSyms.idxOf l = j at hj ⊢
    have : i < 8 := hi
    simp only [scratchRet, InRange, hr]
    interval_cases j <;> interval_cases i <;> decide

/-! ## `drop_glue::<Form>` -/

/-- `drop_glue::<Form>`'s entry: RDI the form. -/
def mD : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rsp, rdi := UInt64.ofBitVec fa }, dmem := dm }

/-- **`drop_glue::<Form>`'s precondition holds**, with 64 bytes of stack. -/
theorem dropForm_pre : DropFormPre rt 64 σ (constant sepStateRs) (some leaf) mD := by
  refine ⟨rtPre mD rfl rfl, rfl, formAt', ?_, ?_, fun _ _ h ↦ h⟩
  · show BlocksLive σ dm leaf.blocks
    rw [leaf_blocks']
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact ⟨List.mem_singleton_self _, mapped_of hLeaf 544 (by decide), noWrap_of (by decide)⟩
  · show ProverAsm.Statement.TranscriptTier.Disjoint ((fa, 24) :: (rsp - BitVec.ofNat 64 64, 72) :: leaf.blocks)
    rw [leaf_blocks']
    exact ⟨show ∀ r ∈ [(fa, 24), (rsp - BitVec.ofNat 64 64, 72), (nd, 544)], r.1.toNat + r.2 ≤ 2 ^ 64 by decide,
      show List.Pairwise (fun a b : BitVec 64 × Nat ↦ a.1.toNat + a.2 ≤ b.1.toNat ∨ b.1.toNat + b.2 ≤ a.1.toNat)
        [(fa, 24), (rsp - BitVec.ofNat 64 64, 72), (nd, 544)] by decide⟩

/-! ## `counted`'s closure -/

/-- The closure's entry: RDI the result, RSI the closure, RDX the counter. -/
def mC : MachineData :=
  { regs := { rsp := 0x70008, rdi := 0x15000, rsi := 0x14000, rdx := 0x10000 }, dmem := dm }

/-- **`counted`'s closure's precondition holds**, with 64 bytes of stack and every tree at height `0`: two empty
prefix forms, one empty suffix form, the counter `constant(SEP_STATE)`. -/
theorem countedClosure_pre :
    CountedClosurePre rt 64 0 σ pf sf [⟨[]⟩, ⟨[]⟩] [⟨[]⟩] [none, none] [none] (constant sepStateRs) (some leaf) mC := by
  have hcl : HoldsAt dm cl (w 0x12000 ++ w 0x13000 ++ w 1) := hold 6 (by decide)
  have hpf : HoldsAt dm pf (z 48) := hold 4 (by decide)
  have hsf : HoldsAt dm sf (z 24) := hold 5 (by decide)
  have hblk : [none, none].flatMap formBlocks ++ [none].flatMap formBlocks ++ formBlocks (some leaf) =
      [(nd, 544)] := by rw [formBlocks, leaf_blocks']; rfl
  refine ⟨rtPre mC rfl rfl, rfl, by decide, fun _ _ h ↦ h,
    show Mapped dm res 24 from mapped_of (hold 7 (by decide)) 24 (by decide),
    show UsizeAt dm cl (0x12000 : BitVec 64).toNat by
      simpa using usize hcl 0 (n := 0x12000) (by decide) (by decide) (by decide),
    show UsizeAt dm (off cl 8) (0x13000 : BitVec 64).toNat from
      usize hcl 8 (n := 0x13000) (by decide) (by decide) (by decide),
    show UsizeAt dm (off cl 16) 1 from usize hcl 16 (n := 1) (by decide) (by decide) (by decide), rfl,
    ⟨rfl, fun i h _ ↦ ?_⟩, ⟨rfl, fun i h _ ↦ ?_⟩, formAt', fun i hi ↦ ⟨0, ?_, le_rfl⟩,
    fun i hi ↦ ⟨0, ?_, le_rfl⟩, fun i hi ↦ ⟨0, ?_, le_rfl⟩, ?_, ?_, fun _ _ h ↦ h,
    gotApart_at gotAddr_dm (by decide) (by decide) (by decide)⟩
  · match i, h with
    | 0, _ => show FormAt dm _ _ _; simpa using emptyAt hpf 0 (by decide) (by decide) (by decide)
    | 1, _ => show FormAt dm _ _ _; exact emptyAt hpf 24 (by decide) (by decide) (by decide)
  · match i, h with
    | 0, _ => show FormAt dm _ _ _; simpa using emptyAt hsf 0 (by decide) (by decide) (by decide)
  · show UsizeAt dm (off pf (24 * i + 8)) 0
    have hi : i < 2 := hi
    interval_cases i
    · exact usize hpf 8 (by decide) (by decide) (by decide)
    · exact usize hpf 32 (by decide) (by decide) (by decide)
  · show UsizeAt dm (off sf (24 * i + 8)) 0
    have hi : i < 1 := hi
    interval_cases i
    exact usize hsf 8 (by decide) (by decide) (by decide)
  · show UsizeAt dm (off fa (24 * i + 8)) 0
    have hi : i < 1 := hi
    interval_cases i
    exact usize hForm 8 (by decide) (by decide) (by decide)
  · show BlocksLive σ dm ([none, none].flatMap formBlocks ++ [none].flatMap formBlocks ++ formBlocks (some leaf))
    rw [hblk]
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact ⟨List.mem_singleton_self _, mapped_of hLeaf 544 (by decide), noWrap_of (by decide)⟩
  · show ProverAsm.Statement.TranscriptTier.Disjoint ([(res, 24), (cl, 24), (fa, 24), (pf, 48), (sf, 24 * 1)] ++
      (rsp - BitVec.ofNat 64 64, 72) :: ([none, none].flatMap formBlocks ++ [none].flatMap formBlocks ++
        formBlocks (some leaf)))
    rw [hblk]
    let L : List (BitVec 64 × Nat) :=
      [(res, 24), (cl, 24), (fa, 24), (pf, 48), (sf, 24), (rsp - BitVec.ofNat 64 64, 72), (nd, 544)]
    exact ⟨show ∀ r ∈ L, r.1.toNat + r.2 ≤ 2 ^ 64 by decide,
      show List.Pairwise (fun a b : BitVec 64 × Nat ↦ a.1.toNat + a.2 ≤ b.1.toNat ∨ b.1.toNat + b.2 ≤ a.1.toNat) L
        by decide⟩

end ProverAsm.Witness.LayoutForms

end
