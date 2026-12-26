module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Table
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
public import ProverX64V3Clmul.Runtime.Common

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
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) c P g st (dRel σ0 ns)) (hc : Std0 c = true)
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
  have h0 := (hrt.2.2.1.2.2 b hlive).2.2.1
  have : b.1.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
  unfold NoWrap at hnw
  exact ⟨b, hb, inRange_off hi (by omega)⟩

/-- A live block is a tree block. -/
theorem memL_tree {L : List (BitVec 64 × Nat)} {d : MachineData} (h : MemL rt σ0 m0 ns L d)
    {b : BitVec 64 × Nat} (hb : b ∈ L) : b ∈ treeBlocks ns := by
  obtain ⟨F, -, hp, -⟩ := h
  exact hp.mem_iff.mp (List.mem_append_left _ hb)

/-- **A live block's bytes** are data memory. -/
theorem memL_mapped {L : List (BitVec 64 × Nat)} {d : MachineData} (h : MemL rt σ0 m0 ns L d)
    {b : BitVec 64 × Nat} (hb : b ∈ L) : ∀ i < b.2, (d.dmem.get? (b.1 + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨F, -, -, ⟨σ, σr, ⟨⟨-, hla, -⟩, -⟩, -, h1⟩, -⟩ := h
  exact fun i hi => (hla.2.2 b (h1.mem_iff.mpr (List.mem_append_left _ hb))).1 i hi

/-- **The memory across a leaf** that writes only the frame. -/
theorem memL_leaf (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) c P g st (dRel σ0 ns)) (hc : Std0 c = true)
    {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : LimF lim = true)
    {L : List (BitVec 64 × Nat)} (hM : MemL rt σ0 m0 ns L st.data) : MemL rt σ0 m0 ns L st'.data := by
  obtain ⟨F, hdf, hp, ⟨σ, σr, ⟨⟨hinv, hla, hgot⟩, hown, hth⟩, h0, h1⟩, hkeep, hhole⟩ := hM
  have hso := hm.sameOutside_within hA.wf hw
  have hk := hm.kept_ro hA.wf
  have hfr := fun a (h : InLim (c.envAt k g st.data) lim a) => lim_frame hpre hS hA hc hl h
  refine ⟨F, hm.df.trans hdf, hp, ⟨σ, σr, ⟨⟨rt.inv_frame σ _ _ hinv fun a ho => hso a fun h => ?_,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgot hso fun l hl i hi h =>
      (hfr _ h).2.2.2.1 l hl i hi rfl⟩, hown, hth⟩, h0, h1⟩, fun b hb _ i hi => ?_,
    hhole.trans (HoleKept.of_sameOutside hso fun a h =>
      hA.kept.getRt (fun h' => h'.elim (hfr a h).2.1 (hfr a h).2.2.1) (hfr a h).1)⟩
  · obtain ⟨hmap, hn0, hnt, -⟩ := hfr a h
    rcases hown a ho with h' | h' | ⟨f, hf, hin⟩
    · exact hn0 h'
    · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hmap; cases hmap
    · exact hnt ⟨f, live_tree hp (.inr hf), hin⟩
  · rw [← hkeep b hb (List.not_mem_nil) i hi]
    exact hso _ fun h => (hfr _ h).2.2.1 (tree_byte hpre (live_tree hp (.inl hb)) hi)

/-- **A live tree block's bytes** at `o` read as at the entry. -/
theorem keep_tree {L : List (BitVec 64 × Nat)} {d : MachineData} (hM : MemL rt σ0 m0 ns L d)
    {b : BitVec 64 × Nat} (hb : b ∈ L) {o w : Nat} (ho : o + w ≤ b.2) :
    ∀ t < w, d.dmem.get? (off b.1 o + BitVec.ofNat 64 t) = m0.dmem.get? (off b.1 o + BitVec.ofNat 64 t) :=
  fun t ht => by
    obtain ⟨F, -, -, -, hkeep, -⟩ := hM
    have := hkeep b hb List.not_mem_nil (o + t) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    exact this

/-- **A word of a live tree block**, loaded at a cut whose region `r` starts `o'` into the block. -/
theorem load_in {L : List (BitVec 64 × Nat)} (hM : MemL rt σ0 m0 ns L st.data)
    {b : BitVec 64 × Nat} (hb : b ∈ L) {r n o o' v : Nat} (hr : (c.regions g)[r]? = some (off b.1 o', n))
    (ho : o' + o + 8 ≤ b.2) (h : UsizeAt m0.dmem (off b.1 (o' + o)) v) :
    (c.envAt k g st.data).load r o 8 = BitVec.ofNat 64 v := by
  refine load_usize ?_
  rw [base_of (env := c.envAt k g st.data) hr, show off b.1 o' + BitVec.ofNat 64 o = off b.1 (o' + o) by
    rw [off, off, BitVec.ofNat_add, BitVec.add_assoc]]
  exact UsizeAt.of_eq h (keep_tree hM hb ho)

/-- **A word of a live tree block**, loaded at a cut whose region `r` is the block from `o`. -/
theorem load_tree {L : List (BitVec 64 × Nat)} (hM : MemL rt σ0 m0 ns L st.data)
    {b : BitVec 64 × Nat} (hb : b ∈ L) {r n o v : Nat} (hr : (c.regions g)[r]? = some (b.1, n))
    (ho : o + 8 ≤ b.2) (h : UsizeAt m0.dmem (off b.1 o) v) :
    (c.envAt k g st.data).load r o 8 = BitVec.ofNat 64 v :=
  load_in (o' := 0) hM hb (by rw [off, BitVec.add_zero]; exact hr) (by omega) (by rw [Nat.zero_add]; exact h)

/-- **A node's key count**, a 2-byte word at 538 of a live tree block, region `r` at the cut. -/
theorem load_len {L : List (BitVec 64 × Nat)} (hM : MemL rt σ0 m0 ns L st.data)
    {b : BitVec 64 × Nat} (hb : b ∈ L) {r n : Nat} (hr : (c.regions g)[r]? = some (b.1, n))
    (ho : 540 ≤ b.2) {len : Nat} (hlen : len ≤ 11) (h : WordAt m0.dmem (off b.1 538) 2 len) :
    (c.envAt k g st.data).load r 538 2 = BitVec.ofNat 64 len := by
  refine DyingNext.load_word (by decide) ?_ (by omega)
  rw [base_of (env := c.envAt k g st.data) hr]
  exact WordAt.of_agree h (keep_tree hM hb (o := 538) (w := 2) (by omega))

end

/-! ## Values of a leaf -/

/-- `x + 2 · x` (`leaq (%r,%r,2)`) is `3 · x`. -/
theorem three_of (x : BitVec 64) : x + x * 2#64 = BitVec.ofNat 64 (3 * x.toNat) := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm (BitVec.ofNat 64 3)]
  have h3 : x * 3#64 = x * 1#64 + x * 2#64 := by rw [← BitVec.mul_add]; rfl
  rw [h3, BitVec.mul_one]

/-- **The key at index `X`** of a node at `b`: `8 + (b + 3 · X · 8)`. -/
theorem key_off (b : BitVec 64) (X : Nat) :
    8#64 + (b + BitVec.ofNat 64 (3 * X) * 8#64) = off b (8 + 24 * X) := by
  rw [← BitVec.ofNat_mul, show 3 * X * 8 = 24 * X by omega, off, BitVec.ofNat_add]
  ac_rfl

section
variable [Kraken.Labels] {env : Env}

/-- `cmpq $0` with `je`. -/
theorem c_eq0 {x : Sym} : (SBool.cmp .eq .W64 x (.lit 0)).eval env = decide ((x.eval env).toNat = 0) := by
  simp only [SBool.eval, Sym.eval, DyingNext.cmp_eq]
  by_cases h : (x.eval env).toNat = 0
  · rw [decide_eq_true h, beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa using h)
  · rw [decide_eq_false h, beq_eq_false_iff_ne]; exact fun he => h (by rw [he]; rfl)

/-- A region's base, through a pointer. -/
theorem ptr_eval {r : Nat} {b : BitVec 64} {n : Nat} (h : env.regions[r]? = some (b, n)) :
    (Sym.ptr r 0).eval env = b := by
  show env.base r + BitVec.ofInt 64 0 = b
  rw [Env.base_eq h]
  exact BitVec.add_zero _

/-- **The key region's aliases**, its base 8 past the key's address. -/
theorem key_alias {node : Sym} (h3 : env.base 3 = 8#64 + (keyAt node).eval env) :
    ∀ q ∈ keyAl node, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [keyAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · dsimp only
    rw [h3, BitVec.add_comm 8#64, BitVec.add_assoc,
      show 8#64 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
  · dsimp only
    rw [h3]
    simp only [Sym.eval, DyingNext.add_eq]
    exact (BitVec.add_zero _).symm

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
