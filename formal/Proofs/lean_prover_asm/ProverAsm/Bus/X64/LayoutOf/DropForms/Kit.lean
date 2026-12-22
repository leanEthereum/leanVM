module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Table
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit

/-!
# `drop_glue::<[Form]>`: a leaf, a load, the return

A leaf writes only the frame (`LimF`): its bytes are data memory at the entry, none of the
runtime's, of no tree block and of no GOT slot (`lim_frame`), so the memory with the live blocks
`L` holds across it (`memL_leaf`). A load from a region on a live tree block reads the entry's
memory (`load_tree`). At the return, with every tree block freed, the runtime took them back
(`ret_done`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (inRange_off inRange_nat load_usize base_of)
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

/-- A leaf's ranges are on the frame (region 0), below the return address. -/
def LimF (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ 80)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A byte of a frame range**: data memory at the entry, not the runtime's, in no tree block, in no
GOT slot. -/
theorem lim_frame (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true)
    {lim : List (Nat × Nat × Nat)} (hl : LimF lim = true) {d : MachineData} {a : BitVec 64}
    (ha : InLim (c.envAt k g d) lim a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬InRegions (treeBlocks ns) a ∧
      (∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t) ∧ scratch m0 S a := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have h17 := (base0 hA hc).1
  have hlo := rsp_sub (x := rspOf m0) (n := 80) (by omega)
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hlq := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlq
  rw [hlq.1, region_get hc (by decide)] at hb
  simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [h17, hlo] at h1 h2
  obtain ⟨j, hj, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 80) (a := a) (n := 80)
    (by rw [hlo]; omega) (by rw [hlo]; omega)
  obtain ⟨hm, ho, hout⟩ := frame_ok hC (frame_in hC (j := j) (by omega)).1 (frame_in hC (j := j) (by omega)).2
  have hj' := frame_toNat hC (j := j) (by omega)
  refine ⟨hm, ho, fun h => hout (.inr (.inr h)), fun l hl t ht => frame_not_got hC (by omega) hl ht, ?_⟩
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, hj']
  omega

omit [Host] in
/-- A live tree block is one of the trees'. -/
theorem live_tree {L F : List (BitVec 64 × Nat)} (hp : (L ++ F).Perm (treeBlocks ns))
    {b : BitVec 64 × Nat} (hb : b ∈ L ∨ b ∈ F) : b ∈ treeBlocks ns :=
  hp.mem_iff.mp (List.mem_append.mpr hb)

/-- **A tree block's byte** is in the trees' regions. -/
theorem tree_byte (hpre : DropFormsPre rt S σ0 fs ns m0) {b : BitVec 64 × Nat} (hb : b ∈ treeBlocks ns)
    {i : Nat} (hi : i < b.2) : InRegions (treeBlocks ns) (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hrt, -, -, -, -, hbl, -⟩ := pre_parts hpre
  obtain ⟨hlive, -, hnw⟩ := hbl b hb
  have h0 := (hrt.2.2.1.2.2 b hlive).2.2
  have : b.1.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
  unfold NoWrap at hnw
  exact ⟨b, hb, inRange_off hi (by omega)⟩

/-- **The memory across a leaf** that writes only the frame. -/
theorem memL_leaf (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true)
    {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : LimF lim = true)
    {L : List (BitVec 64 × Nat)} (hM : MemL rt σ0 m0 ns L st.data) : MemL rt σ0 m0 ns L st'.data := by
  obtain ⟨F, hdf, hp, ⟨σ, σr, ⟨⟨hinv, hla, hgot⟩, hown⟩, h0, h1⟩, hkeep⟩ := hM
  have hso := hm.sameOutside_within hA.wf hw
  have hk := hm.kept_ro hA.wf
  have hfr := fun a (h : InLim (c.envAt k g st.data) lim a) => lim_frame hpre hS hA hc hl h
  refine ⟨F, hm.df.trans hdf, hp, ⟨σ, σr, ⟨⟨rt.inv_frame σ _ _ hinv fun a ho => hso a fun h => ?_,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgot hso fun l hl i hi h =>
      (hfr _ h).2.2.2.1 l hl i hi rfl⟩, hown⟩, h0, h1⟩, fun b hb _ i hi => ?_⟩
  · obtain ⟨hmap, hn0, hnt, -⟩ := hfr a h
    rcases hown a ho with h' | h' | ⟨f, hf, hin⟩
    · exact hn0 h'
    · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hmap; cases hmap
    · exact hnt ⟨f, live_tree hp (.inr hf), hin⟩
  · rw [← hkeep b hb (List.not_mem_nil) i hi]
    exact hso _ fun h => (hfr _ h).2.2.1 (tree_byte hpre (live_tree hp (.inl hb)) hi)

/-- **A word of a live tree block**, loaded at a cut whose region `r` is the block from `o`. -/
theorem load_tree {L : List (BitVec 64 × Nat)} (hM : MemL rt σ0 m0 ns L st.data)
    {b : BitVec 64 × Nat} (hb : b ∈ L) {r n o v : Nat} (hr : (c.regions g)[r]? = some (b.1, n))
    (ho : o + 8 ≤ b.2) (h : UsizeAt m0.dmem (off b.1 o) v) :
    (c.envAt k g st.data).load r o 8 = BitVec.ofNat 64 v := by
  obtain ⟨F, -, -, -, hkeep⟩ := hM
  refine load_usize ?_
  rw [base_of (env := c.envAt k g st.data) hr]
  refine UsizeAt.of_eq h fun t ht => ?_
  have := hkeep b hb List.not_mem_nil (o + t) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact this

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
