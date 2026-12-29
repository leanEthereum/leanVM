module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Inv
public import ProverAsm.Bus.X64.LayoutTables.Clone.Tree

/-!
# `Form::add_scaled`: memory and the entry state

The function's frame is 368 bytes (`Frame` with `F = 368`). Its outer memory is
`Out 368 (xs0 m0 tf)`: the runtime's memory at the entry, the stack below the frame, and `self`'s 24
bytes and its tree's blocks (`xs0`), which the function rewrites (as `drop_glue::<[Form]>` has its
trees). Its heap part `Hp` is the runtime's memory at the entry and what was not data memory then, where
the blocks it allocates lie. `other`'s 24 bytes, its tree's blocks and the GOT slots are the function's
to read (`Mine`): no cut's dirty range reaches them, so `other` stays at every cut (`other_kept`).

Every cut's first six regions are `rs0` (the frame, the GOT slots 1 to 4, `self` at 5, born), its label
regions the slots and its dirty ranges on the frame or born regions (`Std0`): their bases (`base0`), a
standard cut (`std_cut`: `N = 5`, no region written that is not born), and `self`'s region is outer memory
(`self_out`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- `self`'s 24 bytes and its tree's blocks at the entry: outer memory. -/
def xs0 (m0 : MachineData) (tf : Option Node) : List (BitVec 64 × Nat) := (reg m0 .rdi, 24) :: formBlocks tf

/-- A cut's first six regions are `rs0`, `self`'s born, its label regions the GOT slots, and its dirty
ranges are on the frame or born regions. -/
def Std0 (c : Cut2) : Bool :=
  c.rs.take 6 == rs0 && c.labels == labs0 && c.born.contains 5 && DirtyOk 368 c

/-! ## Ranges -/

theorem not_inRange_of_apart {b c : BitVec 64} {n l i : Nat} (hb : NoWrap b n) (hc : NoWrap c l)
    (hap : Apart b n c l) (hi : i < n) : ¬InRange c l (b + BitVec.ofNat 64 i) := by
  unfold NoWrap at hb hc
  unfold Apart at hap
  rw [inRange_iff hc, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A region apart from each of `rs`, which do not wrap, holds no byte of them. -/
theorem not_inRegions_of_apart {b : BitVec 64} {n : Nat} {rs : List (BitVec 64 × Nat)} (hb : NoWrap b n)
    (hrs : ∀ r ∈ rs, NoWrap r.1 r.2 ∧ Apart b n r.1 r.2) {i : Nat} (hi : i < n) :
    ¬InRegions rs (b + BitVec.ofNat 64 i) := fun ⟨r, hr, hin⟩ =>
  not_inRange_of_apart hb (hrs r hr).1 (hrs r hr).2 hi hin

/-- A word at `a + o`, `o + 8 ≤ n`: its bytes are in the `n` bytes from `a`. -/
theorem word_in {a : BitVec 64} {o n i : Nat} (h : o + 8 ≤ n) (hi : i < 8) :
    InRange a n (off a o + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Clone.inRange_add (by omega)

/-- A `usize` at an address is one value. -/
theorem usizeAt_same {d : DataMem} {a : BitVec 64} {x y : Nat} (hx : UsizeAt d a x) (hy : UsizeAt d a y) :
    x = y := by
  have e := congrArg BitVec.toNat ((word_of_usizeAt hx).symm.trans (word_of_usizeAt hy))
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at e

/-- **A form is kept** by memory that agrees on its 24 bytes and its tree's blocks. -/
theorem formAt_congr {d d' : DataMem} {a : BitVec 64} {fm : FormRs} {t : Option Node} (hf : FormAt d a fm t)
    (hs : SameOutside d d' fun p => ¬(InRange a 24 p ∨ InRegions (formBlocks t) p)) : FormAt d' a fm t := by
  have hw : ∀ o, o + 8 ≤ 24 → ∀ i < 8, ¬¬(InRange a 24 (off a o + BitVec.ofNat 64 i) ∨
      InRegions (formBlocks t) (off a o + BitVec.ofNat 64 i)) := fun o ho i hi hc =>
    hc (.inl (word_in ho hi))
  have hw0 : ∀ i < 8, ¬¬(InRange a 24 (a + BitVec.ofNat 64 i) ∨
      InRegions (formBlocks t) (a + BitVec.ofNat 64 i)) := fun i hi => by
    simpa [off] using hw 0 (by omega) i hi
  cases t with
  | none =>
    obtain ⟨h0, h16, he⟩ := hf
    exact ⟨Clone.usizeAt_congr hs h0 hw0, Clone.usizeAt_congr hs h16 (hw 16 (by omega)), he⟩
  | some n =>
    obtain ⟨hh, h0, h8, h16, hn, he⟩ := hf
    exact ⟨hh, Clone.usizeAt_congr hs h0 hw0, Clone.usizeAt_congr hs h8 (hw 8 (by omega)),
      Clone.usizeAt_congr hs h16 (hw 16 (by omega)),
      Clone.nodeAt_congr hh hn fun p hp => hs p fun hc => hc (.inr (Classical.not_not.mp hp)), he⟩

theorem apart_symm {b c : BitVec 64} {n l : Nat} (h : Apart b n c l) : Apart c l b n := by
  unfold Apart at h ⊢; omega

/-! ## The entry state -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : AddScaledPre rt S σ0 f g tf tg m0) :
    RtPre rt S σ0 m0 ∧ m0.df = false ∧ (rspOf m0).toNat % 16 = 8 ∧ FormAt m0.dmem (reg m0 .rdi) f tf ∧
      f.Sorted ∧ FormAt m0.dmem (reg m0 .rsi) g tg ∧
      ProverAsm.Statement.TranscriptTier.BlocksLive σ0 m0.dmem (formBlocks tf ++ formBlocks tg) ∧
      Mapped m0.dmem (reg m0 .rdi) 24 ∧ Mapped m0.dmem (reg m0 .rsi) 24 ∧ GotApart (reg m0 .rdi) 24 ∧
      ProverAsm.Statement.TranscriptTier.NotOwned σ0 [(reg m0 .rdi, 24), (reg m0 .rsi, 24)] ∧
      Statement.TranscriptTier.Disjoint ([(reg m0 .rdi, 24), (reg m0 .rsi, 24)] ++
        ProverAsm.Statement.TranscriptTier.stackRegion m0 S :: (formBlocks tf ++ formBlocks tg)) ∧
      ConstsAt σ0 S ((reg m0 .rdi, 24) :: formBlocks tf) [(oneLabel, eNew 1 0 0)] m0 ∧
      ∀ ts ∈ [clmulRodata, squareRodata], Statement.TablesAt m0 S ts ∧
        (∀ b ∈ (reg m0 .rdi, 24) :: formBlocks tf, Statement.ApartTables b.1 b.2 ts) ∧
        ∀ t ∈ ts, ∀ i < t.2.length, ¬ σ0.own (off (Kraken.label! t.1).toBitVec i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hpre
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8 _ List.mem_cons_self, h8 _ (List.mem_cons_of_mem _ List.mem_cons_self),
    h9, h10, h11, h12, h13⟩

theorem pre_rt (hpre : AddScaledPre rt S σ0 f g tf tg m0) : RtPre rt S σ0 m0 := hpre.1

/-- **The regions of the entry, apart**: `self`, `other`, the stack, `self`'s tree's blocks and
`other`'s, none wrapping, pairwise apart. -/
theorem pre_apart (hpre : AddScaledPre rt S σ0 f g tf tg m0) :
    let st := ProverAsm.Statement.TranscriptTier.stackRegion m0 S
    (∀ r ∈ (reg m0 .rdi, 24) :: (reg m0 .rsi, 24) :: st :: (formBlocks tf ++ formBlocks tg), NoWrap r.1 r.2) ∧
    (∀ r ∈ (reg m0 .rsi, 24) :: st :: (formBlocks tf ++ formBlocks tg), Apart (reg m0 .rdi) 24 r.1 r.2) ∧
    (∀ r ∈ st :: (formBlocks tf ++ formBlocks tg), Apart (reg m0 .rsi) 24 r.1 r.2) ∧
    (∀ r ∈ formBlocks tf ++ formBlocks tg, Apart st.1 st.2 r.1 r.2) ∧
    (∀ b ∈ formBlocks tf, ∀ b' ∈ formBlocks tg, Apart b.1 b.2 b'.1 b'.2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨hnw, hpw⟩, -⟩ := pre_parts hpre
  simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.pairwise_append] at hpw
  exact ⟨fun r hr => hnw r (by simpa using hr), hpw.1, hpw.2.1, hpw.2.2.1, hpw.2.2.2.2.2⟩

/-- A block of `self`'s or `other`'s tree: live, data memory, not wrapping, none of the runtime's, apart
from the GOT slots. -/
theorem blk_ok (hpre : AddScaledPre rt S σ0 f g tf tg m0) {b : BitVec 64 × Nat}
    (hb : b ∈ formBlocks tf ++ formBlocks tg) :
    b ∈ σ0.live ∧ Mapped m0.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ (∀ i < b.2, ¬σ0.own (b.1 + BitVec.ofNat 64 i)) ∧
      GotApart b.1 b.2 ∧ b.1 ≠ 0 := by
  obtain ⟨hrt, -, -, -, -, -, hlive, -⟩ := pre_parts hpre
  obtain ⟨hl, hm, hnw⟩ := hlive b hb
  exact ⟨hl, hm, hnw, hrt.2.2.1.1 b hl, hrt.2.2.2.2.1.2.1 b hl, (hrt.2.2.1.2.2 b hl).2.2.1⟩

/-- **The frame's context**: `self` and its tree's blocks are data memory, none of the runtime's, off
the stack. -/
theorem ctx (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) : Ctx rt 368 S (xs0 m0 tf) σ0 m0 := by
  obtain ⟨hrt, -, -, -, -, -, -, hmd, -, -, hno, -⟩ := pre_parts hpre
  obtain ⟨hnw, hd, -, hst, -⟩ := pre_apart hpre
  obtain ⟨hS0, hS1⟩ := hrt.1.1, hrt.1.2.1
  have hnwD : NoWrap (reg m0 .rdi) 24 := hnw _ List.mem_cons_self
  have hdS : Apart (reg m0 .rdi) 24 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
    hd (ProverAsm.Statement.TranscriptTier.stackRegion m0 S) (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨hrt, hS, fun a ha => ?_⟩
  obtain ⟨r, hr, i, hi, rfl⟩ := InRegions.cases ha
  rcases List.mem_cons.mp hr with rfl | hr
  · refine ⟨hmd i hi, hno _ ⟨_, List.mem_cons_self, ?_⟩, not_scratchRet_of_apart hnwD hdS hS0 hS1 hi⟩
    exact Clone.inRange_add hi
  · have hb : r ∈ formBlocks tf ++ formBlocks tg := List.mem_append_left _ hr
    obtain ⟨-, hm, hnwb, hown, -⟩ := blk_ok hpre hb
    exact ⟨hm i hi, hown i hi, not_scratchRet_of_apart hnwb (apart_symm (hst r hb)) hS0 hS1 hi⟩

/-- A byte of `other`'s 24 bytes or its tree's blocks: data memory at the entry, not the runtime's, off
the stack, not `self`'s. -/
theorem other_mine (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {b : BitVec 64 × Nat}
    (hb : b = (reg m0 .rsi, 24) ∨ b ∈ formBlocks tg) {i : Nat} (hi : i < b.2) :
    Mine (xs0 m0 tf) σ0 S m0 (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, -, hms, -, hno, -⟩ := pre_parts hpre
  obtain ⟨hnw, hd, hdo, hst, hft⟩ := pre_apart hpre
  have hC := ctx hpre hS
  have hnwD : NoWrap (reg m0 .rdi) 24 := hnw _ List.mem_cons_self
  have hnwO : NoWrap (reg m0 .rsi) 24 := hnw _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hdO : Apart (reg m0 .rdi) 24 (reg m0 .rsi) 24 := hd _ List.mem_cons_self
  rcases hb with rfl | hb
  · have hoS : Apart (reg m0 .rsi) 24 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
      hdo (ProverAsm.Statement.TranscriptTier.stackRegion m0 S) List.mem_cons_self
    refine mine_of_region hC hms ⟨hnwO, hoS⟩
      (fun j hj => hno _ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Clone.inRange_add hj⟩)
      (fun j hj => not_inRegions_of_apart hnwO (fun r hr => ?_) hj) hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hnwD, apart_symm hdO⟩
    · exact ⟨(blk_ok hpre (List.mem_append_left _ hr)).2.2.1,
        hdo r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))⟩
  · have hb' : b ∈ formBlocks tf ++ formBlocks tg := List.mem_append_right _ hb
    obtain ⟨-, hm, hnwb, hown, -⟩ := blk_ok hpre hb'
    refine mine_of_region hC hm ⟨hnwb, apart_symm (hst b hb')⟩ (fun j hj => hown j hj)
      (fun j hj => not_inRegions_of_apart hnwb (fun r hr => ?_) hj) hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hnwD, apart_symm (hd b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb')))⟩
    · exact ⟨(blk_ok hpre (List.mem_append_left _ hr)).2.2.1, apart_symm (hft r hr b hb)⟩

omit [Host] in
/-- `self`'s bytes and its tree's blocks are outer memory. -/
theorem self_out {i : Nat} {b : BitVec 64 × Nat} (hb : b ∈ xs0 m0 tf) (hi : i < b.2) :
    Out 368 (xs0 m0 tf) σ0 S m0 (b.1 + BitVec.ofNat 64 i) :=
  .inr (.inr ⟨b, hb, by
    unfold InRange; rw [add_ofNat_sub]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi⟩)

omit [Host] in
/-- A GOT slot of `syms` is a runtime slot. -/
theorem syms_runtime {l : Label} (hl : l ∈ syms) : l ∈ runtimeSyms := by
  simp only [syms, List.mem_cons, List.not_mem_nil] at hl
  rcases hl with rfl | rfl | rfl | rfl | hl <;> simp_all [runtimeSyms]

/-- **The GOT slots are the function's to read.** -/
theorem got_mine (hpre : AddScaledPre rt S σ0 f g tf tg m0) {l : Label} (hl : l ∈ syms)
    {i : Nat} (hi : i < 8) : Mine (xs0 m0 tf) σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, hga, -⟩ := pre_parts hpre
  have hm := syms_runtime hl
  refine ⟨by rw [GotSlots.byte hrt.2.2.2.2.1 hm hi]; rfl, (hrt.2.2.2.2.1.1 _ hm).2.2 i hi,
    hrt.2.2.2.2.2 _ hm i hi, fun ha => ?_⟩
  obtain ⟨r, hr, j, hj, he⟩ := InRegions.cases ha
  rcases List.mem_cons.mp hr with rfl | hr
  · exact blk_not_got hga (by norm_num) hj hm hi he.symm
  · obtain ⟨-, -, hnw, -, hga', -⟩ := blk_ok hpre (List.mem_append_left _ hr)
    exact blk_not_got hga' (by unfold NoWrap at hnw; omega) hj hm hi he.symm

end

/-! ## The regions every cut has -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64}
  {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem rs_get (hc : Std0 c = true) {i : Nat} (hi : i < 6) : c.rs[i]? = rs0[i]? := by
  simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1.1.1, List.getElem?_take, if_pos hi]

theorem region_get (hc : Std0 c = true) {d : MachineData} {i : Nat} (hi : i < 6) :
    (c.envAt k g' d).regions[i]? = (rs0[i]?).map fun p => (g' p.1, p.2) := by
  show (c.regions g')[i]? = _
  rw [Cut.regions_get, rs_get hc hi]

omit [Host] in
theorem std0_dirty (hc : Std0 c = true) : DirtyOk 368 c = true := by
  simp only [Std0, Bool.and_eq_true] at hc
  exact hc.2

omit [Host] in
theorem std0_born (hc : Std0 c = true) : 5 ∈ c.born := by
  simp only [Std0, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hc
  exact hc.1.2

/-- **The bases of the regions every cut has.** -/
theorem base0 (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P g' st (rtRel σ0.own))
    (hc : Std0 c = true) :
    g' 17 = rspOf m0 - BitVec.ofNat 64 368 ∧ g' 5 = reg m0 .rdi ∧ g' 18 = gotAddr "malloc" ∧
      g' 19 = gotAddr "memcpy" ∧ g' 20 = gotAddr "free" ∧ g' 21 = gotAddr "memmove" := by
  have hl : c.labels = labs0 := by
    simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1.2
  have hlab : ∀ l j, labs0.lookup l = some j →
      (c.envAt k g' st.data).base j = (Kraken.Labels.label! l).toBitVec :=
    fun l j hj => hA.m.labels l j (by
      show c.S.labels.lookup l = _; simp only [Cut2.S, init]; rw [hl]; exact hj)
  have h1 := hlab (gotLabel "malloc") 1 rfl
  have h2 := hlab (gotLabel "memcpy") 2 rfl
  have h3 := hlab (gotLabel "free") 3 rfl
  have h4 := hlab (gotLabel "memmove") 4 rfl
  rw [Env.base_eq (region_get (k := k) (g' := g') (d := st.data) hc (i := 1) (by decide))] at h1
  rw [Env.base_eq (region_get (k := k) (g' := g') (d := st.data) hc (i := 2) (by decide))] at h2
  rw [Env.base_eq (region_get (k := k) (g' := g') (d := st.data) hc (i := 3) (by decide))] at h3
  rw [Env.base_eq (region_get (k := k) (g' := g') (d := st.data) hc (i := 4) (by decide))] at h4
  exact ⟨base17 hA, hA.fixed.regs .rdi, h1, h2, h3, h4⟩

/-- Two `Std0` cuts with the same ghosts have the same first six regions. -/
theorem region_same {c' : Cut2} (hc : Std0 c = true) (hc' : Std0 c' = true) {d d' : MachineData}
    {i : Nat} (hi : i < 6) : (c'.envAt k g' d').regions[i]? = (c.envAt k g' d).regions[i]? := by
  rw [region_get hc' hi, region_get hc hi]

/-- **A `Std0` cut is standard**: the frame, then the GOT slots, the function's to read. -/
theorem std_cut (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P g' st (rtRel σ0.own)) (hc : Std0 c = true) :
    StdCut 368 5 [] (xs0 m0 tf) σ0 S m0 c g' := by
  obtain ⟨h17, -, h18, h19, h20, h21⟩ := base0 hA hc
  obtain ⟨hrt, -⟩ := pre_parts hpre
  have hreg : ∀ i, i < 6 → (c.regions g')[i]? = (rs0[i]?).map fun p => (g' p.1, p.2) :=
    fun i hi => region_get (k := k) (d := st.data) hc hi
  have hslot : ∀ l ∈ syms, ∀ b n, b = gotAddr l → n = 8 →
      0 < n ∧ NoWrap b n ∧ ∀ j < n, Mine (xs0 m0 tf) σ0 S m0 (b + BitVec.ofNat 64 j) := by
    rintro l hl b n rfl rfl
    exact ⟨by decide, (hrt.2.2.2.2.1.1 _ (syms_runtime hl)).2.1, fun j hj => got_mine hpre hl hj⟩
  refine ⟨by rw [hreg 0 (by decide), ← h17]; rfl, fun i b sz hi0 hi hb => ?_, (fun i hi => by cases hi),
    (fun i hi => by cases hi)⟩
  rw [hreg i (by omega)] at hb
  match i, hi0, hi with
  | 1, _, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    exact hslot "malloc" (by simp [syms]) b sz (hb.1.symm.trans h18) hb.2.symm
  | 2, _, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    exact hslot "memcpy" (by simp [syms]) b sz (hb.1.symm.trans h19) hb.2.symm
  | 3, _, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    exact hslot "free" (by simp [syms]) b sz (hb.1.symm.trans h20) hb.2.symm
  | 4, _, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    exact hslot "memmove" (by simp [syms]) b sz (hb.1.symm.trans h21) hb.2.symm

/-- `self`'s region at a `Std0` cut: 24 bytes at `self`. -/
theorem self_region (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P g' st (rtRel σ0.own))
    (hc : Std0 c = true) {d : MachineData} :
    (c.envAt k g' d).regions[5]? = some (reg m0 .rdi, 24) := by
  rw [region_get hc (by decide), ← (base0 hA hc).2.1]
  rfl

/-- **`other` at every cut**: its bytes and its tree's are as at the entry. -/
theorem other_kept (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P g' st (rtRel σ0.own)) (hc : Std0 c = true)
    {b : BitVec 64 × Nat} (hb : b = (reg m0 .rsi, 24) ∨ b ∈ formBlocks tg) {i : Nat} (hi : i < b.2) :
    st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
  mine_kept (ctx hpre hS) hA (std0_dirty hc) (other_mine hpre hS hb hi)

/-- **`other`'s form at every cut.** -/
theorem other_at (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P g' st (rtRel σ0.own)) (hc : Std0 c = true) :
    FormAt st.data.dmem (reg m0 .rsi) g tg := by
  obtain ⟨-, -, -, -, -, hg, -⟩ := pre_parts hpre
  have hk : SameOutside m0.dmem st.data.dmem
      (fun p => ¬(InRange (reg m0 .rsi) 24 p ∨ InRegions (formBlocks tg) p)) := fun p hp => by
    obtain ⟨b, hb, i, hi, rfl⟩ : ∃ b, (b = (reg m0 .rsi, 24) ∨ b ∈ formBlocks tg) ∧ ∃ i < b.2,
        p = b.1 + BitVec.ofNat 64 i := by
      rcases Classical.not_not.mp hp with h | ⟨b, hb, h⟩
      · exact ⟨_, .inl rfl, (p - reg m0 .rsi).toNat, h, by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
      · exact ⟨b, .inr hb, (p - b.1).toNat, h, by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
    exact other_kept hpre hS hA hc hb hi
  exact formAt_congr hg hk

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
