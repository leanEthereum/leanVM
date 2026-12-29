module

public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Concat.Facts
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Keys

/-!
# `add`'s entry state and its frame

The function's frame is 128 bytes (`Term`'s `Ctx` with `F = 128`). Its callees take back the two trees' blocks
(`gone`): `add_scaled` `self`'s, `dying_next` and `free` `other`'s. So the frame's runtime at the entry is
`σX`, the entry's with those blocks added to what it owns, and the regions only callees and the result's copy
write (`xs`) are the result and `self`. `other` and `free`'s GOT slot are the function's to read (`Mine`).

`FormAddPre` unpacked: the objects (`objs`, the three forms and the trees' blocks) pairwise apart and off the
stack (`objs_pairwise`, `objs_offStack`), the frame's context (`ctx`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.FormAdd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (inRange_nat inRange_off apart_of_mem nodup_of_apart apart_symm)
open ProverAsm.Bus.X64.LayoutOf.DropForms (formBlocks_pos)

set_option Elab.async false

@[expose] public section

/-- The two trees' blocks, which the callees take back. -/
abbrev gone (tf tg : Option Node) : List (BitVec 64 × Nat) := formBlocks tf ++ formBlocks tg

/-- The runtime's memory at the entry, with the blocks `bs` a callee may take back. -/
def σX (σ0 : RtState) (bs : List (BitVec 64 × Nat)) : RtState := { σ0 with own := fun a => σ0.own a ∨ InRegions bs a }

/-- The result and `self`: only `add_scaled` and the copy write them. -/
abbrev xs (m0 : MachineData) : List (BitVec 64 × Nat) := [(reg m0 .rdi, 24), (reg m0 .rsi, 24)]

/-- The precondition's objects: the three forms and the trees' blocks. -/
abbrev objs (tf tg : Option Node) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)] ++ gone tf tg

section
variable [Kraken.Labels]

/-- The frame's outer memory. -/
abbrev OutA (σ0 : RtState) (S : Nat) (tf tg : Option Node) (m0 : MachineData) : BitVec 64 → Prop :=
  Out 128 (xs m0) (σX σ0 (gone tf tg)) S m0

/-- Its heap part, and the result and `self`, which the loop's cuts no longer have as regions. -/
abbrev HpA (σ0 : RtState) (tf tg : Option Node) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun g a => Hp (σX σ0 (gone tf tg)) m0 g a ∨ InRegions (xs m0) a

end

/-- Two apart ranges share no byte. -/
theorem not_in_apart {b c : BitVec 64} {n m : Nat} (hap : Apart b n c m) (hb : NoWrap b n) (hc : NoWrap c m)
    {i : Nat} (hi : i < n) : ¬InRange c m (b + BitVec.ofNat 64 i) := fun h => by
  have := inRange_nat hc h
  unfold Apart at hap
  unfold NoWrap at hb
  rw [toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- A byte of a non-wrapping range, by its address. -/
theorem byte_toNat {b : BitVec 64} {n i : Nat} (hb : NoWrap b n) (hi : i < n) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
  unfold NoWrap at hb
  exact toNat_add_ofNat _ _ (by omega)

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- The precondition, unpacked. -/
theorem pre_parts (hpre : FormAddPre rt S σ0 f g tf tg m0) :
    RtPre rt S σ0 m0 ∧ m0.df = false ∧ FormAt m0.dmem (reg m0 .rsi) f tf ∧ f.Sorted ∧
      FormAt m0.dmem (reg m0 .rdx) g tg ∧ BlocksLive σ0 m0.dmem (gone tf tg) ∧
      (∀ r ∈ [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)], Mapped m0.dmem r.1 r.2 ∧ GotApart r.1 r.2) ∧
      NotOwned σ0 [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)] := by
  obtain ⟨h1, h2, -, h3, h4, h5, h6, h7, h8, -⟩ := hpre
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **The objects are pairwise apart.** -/
theorem objs_pairwise (hpre : FormAddPre rt S σ0 f g tf tg m0) :
    (objs tf tg m0).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) := by
  have hpw := hpre.2.2.2.2.2.2.2.2.2.1.2
  rw [List.pairwise_append] at hpw
  exact List.pairwise_append.mpr ⟨hpw.1, (List.pairwise_cons.mp hpw.2.1).2,
    fun x hx y hy => hpw.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩

/-- **Each object is off the stack.** -/
theorem objs_offStack (hpre : FormAddPre rt S σ0 f g tf tg m0) {x : BitVec 64 × Nat} (hx : x ∈ objs tf tg m0) :
    OffStack m0 S x.1 x.2 := by
  obtain ⟨hnw, hpw⟩ := hpre.2.2.2.2.2.2.2.2.2.1
  exact ⟨hnw x (by simp only [objs, gone, List.mem_append, List.mem_cons] at hx ⊢; tauto),
    Concat.apart_mid hpw hx⟩

/-- Two different objects' bytes. -/
theorem objs_apart (hpre : FormAddPre rt S σ0 f g tf tg m0) {x y : BitVec 64 × Nat} (hx : x ∈ objs tf tg m0)
    (hy : y ∈ objs tf tg m0) (hne : x ≠ y) : Apart x.1 x.2 y.1 y.2 :=
  apart_of_mem (objs_pairwise hpre) hx hy hne

/-- The trees' blocks: live, data memory, not wrapping, none empty. -/
theorem gone_facts (hpre : FormAddPre rt S σ0 f g tf tg m0) {b : BitVec 64 × Nat} (hb : b ∈ gone tf tg) :
    b ∈ σ0.live ∧ Mapped m0.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ 0 < b.2 := by
  obtain ⟨h1, h2, h3⟩ := (pre_parts hpre).2.2.2.2.2.1 b hb
  refine ⟨h1, h2, h3, ?_⟩
  rcases List.mem_append.mp hb with h | h
  · exact formBlocks_pos tf b h
  · exact formBlocks_pos tg b h

omit [Host] in
theorem gone_objs {b : BitVec 64 × Nat} (hb : b ∈ gone tf tg) : b ∈ objs tf tg m0 := List.mem_append_right _ hb

omit [Host] in
/-- The three forms are objects. -/
theorem rdi_objs : (reg m0 .rdi, 24) ∈ objs tf tg m0 := by simp [objs]
omit [Host] in
theorem rsi_objs : (reg m0 .rsi, 24) ∈ objs tf tg m0 := by simp [objs]
omit [Host] in
theorem rdx_objs : (reg m0 .rdx, 24) ∈ objs tf tg m0 := by simp [objs]

/-- The trees' blocks are pairwise apart, so different. -/
theorem gone_pairwise (hpre : FormAddPre rt S σ0 f g tf tg m0) :
    (gone tf tg).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) :=
  (List.pairwise_append.mp (objs_pairwise hpre)).2.1

theorem gone_nodup (hpre : FormAddPre rt S σ0 f g tf tg m0) : (gone tf tg).Nodup :=
  nodup_of_apart (gone_pairwise hpre) fun _ hb => (gone_facts hpre hb).2.2.2

/-- A form's bytes are in no tree block. -/
theorem form_not_gone (hpre : FormAddPre rt S σ0 f g tf tg m0) {x : BitVec 64 × Nat}
    (hx : x ∈ [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)]) {i : Nat} (hi : i < x.2) :
    ¬InRegions (gone tf tg) (x.1 + BitVec.ofNat 64 i) := fun ⟨b, hb, hin⟩ => by
  have hxo : x ∈ objs tf tg m0 := List.mem_append_left _ hx
  have hne : x ≠ b := fun h => by
    subst h
    have hpw := objs_pairwise hpre
    rw [List.pairwise_append] at hpw
    exact absurd (hpw.2.2 x hx x hb) (by
      have := (gone_facts hpre hb).2.2.2
      unfold Apart; omega)
  exact not_in_apart (objs_apart hpre hxo (gone_objs hb) hne) (objs_offStack hpre hxo).1
    (gone_facts hpre hb).2.2.1 hi hin

/-- A tree block's byte is not the stack's. -/
theorem gone_not_stack (hpre : FormAddPre rt S σ0 f g tf tg m0) {b : BitVec 64 × Nat} (hb : b ∈ gone tf tg)
    {i : Nat} (hi : i < b.2) : ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 i) :=
  not_scratchRet_of_apart (objs_offStack hpre (gone_objs hb)).1 (objs_offStack hpre (gone_objs hb)).2
    hpre.1.1.1 hpre.1.1.2.1 hi

/-- A byte in the trees' blocks is not the stack's. -/
theorem inGone_not_stack (hpre : FormAddPre rt S σ0 f g tf tg m0) {a : BitVec 64} (h : InRegions (gone tf tg) a) :
    ¬scratchRet m0 S a := by
  obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases h
  exact gone_not_stack hpre hb hi

/-- **The frame's context**: the entry's runtime with the trees' blocks added. -/
theorem ctx (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) :
    Ctx 128 S (xs m0) (σX σ0 (gone tf tg)) m0 := by
  have hrt := hpre.1
  refine ⟨hrt.1, fun p hp h => h.elim (hrt.2.2.2.1 p hp) fun h => inGone_not_stack hpre h hp, hrt.2.2.2.2.2, hS,
    fun a ha => ?_⟩
  obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases ha
  have hx3 : x ∈ [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)] := by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
  have hxo : x ∈ objs tf tg m0 := List.mem_append_left _ hx3
  obtain ⟨hnw, hap⟩ := objs_offStack hpre hxo
  refine ⟨((pre_parts hpre).2.2.2.2.2.2.1 x hx3).1 i hi, fun h => h.elim (fun h => ?_) (form_not_gone hpre hx3 hi),
    not_scratchRet_of_apart hnw hap hrt.1.1 hrt.1.2.1 hi⟩
  exact (pre_parts hpre).2.2.2.2.2.2.2 _ ⟨x, hx3, inRange_off (n := x.2) hi (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx3; rcases hx3 with rfl | rfl | rfl <;> simp)⟩ h

/-- The three forms are pairwise apart. -/
theorem forms_apart (hpre : FormAddPre rt S σ0 f g tf tg m0) :
    Apart (reg m0 .rdi) 24 (reg m0 .rsi) 24 ∧ Apart (reg m0 .rdi) 24 (reg m0 .rdx) 24 ∧
      Apart (reg m0 .rsi) 24 (reg m0 .rdx) 24 := by
  have hpw := List.pairwise_iff_getElem.mp (List.pairwise_append.mp (objs_pairwise hpre)).1
  exact ⟨hpw 0 1 (by simp) (by simp) (by decide), hpw 0 2 (by simp) (by simp) (by decide),
    hpw 1 2 (by simp) (by simp) (by decide)⟩

/-- **`other`'s bytes are the function's to read.** -/
theorem other_mine (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {i : Nat} (hi : i < 24) :
    Mine (xs m0) (σX σ0 (gone tf tg)) S m0 (reg m0 .rdx + BitVec.ofNat 64 i) := by
  have h3 : (reg m0 .rdx, 24) ∈ [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)] := by simp
  refine mine_of_region (ctx hpre hS) ((pre_parts hpre).2.2.2.2.2.2.1 _ h3).1 (objs_offStack hpre rdx_objs)
    (fun j hj h => h.elim (fun h => (pre_parts hpre).2.2.2.2.2.2.2 _ ⟨_, h3, inRange_off (n := 24) hj (by decide)⟩ h)
      (form_not_gone hpre h3 hj))
    (fun j hj ⟨x, hx, hin⟩ => ?_) hi
  · have ha := forms_apart hpre
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact not_in_apart (apart_symm ha.2.1) (objs_offStack hpre rdx_objs).1 (objs_offStack hpre rdi_objs).1 hj hin
    · exact not_in_apart (apart_symm ha.2.2) (objs_offStack hpre rdx_objs).1 (objs_offStack hpre rsi_objs).1 hj hin

/-- **`free`'s GOT slot is the function's to read.** -/
theorem got_mine (hpre : FormAddPre rt S σ0 f g tf tg m0) {i : Nat} (hi : i < 8) :
    Mine (xs m0) (σX σ0 (gone tf tg)) S m0 (gotAddr "free" + BitVec.ofNat 64 i) := by
  have hgs := hpre.1.2.2.2.2.1
  have hm : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  refine ⟨by rw [GotSlots.byte hgs hm hi]; rfl, fun h => h.elim ((hgs.1 _ hm).2.2 i hi) fun ⟨b, hb, hin⟩ =>
    hgs.2.1 b (gone_facts hpre hb).1 _ hm i hi hin, hpre.1.2.2.2.2.2 _ hm i hi, fun ⟨x, hx, hin⟩ => ?_⟩
  have hx3 : x ∈ [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)] := by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
  exact ((pre_parts hpre).2.2.2.2.2.2.1 x hx3).2 _ hm i hi hin

end

/-! ## The regions of the cuts -/

/-- The first regions of the entry and of `post`: the frame, `other`, `free`'s GOT slot. -/
def rs3 : List (Nat × Nat) := [(17, 136), (3, 24), (18, 8)]

/-- A cut whose first regions are `rs3` and whose label region is `free`'s GOT slot. -/
def Std3 (c : Cut2) : Bool := c.rs.take 3 == rs3 && c.labels == [(gotLabel "free", 2)] && DirtyOk 128 c

/-- A cut whose first region is the frame. -/
def Std1 (c : Cut2) : Bool := c.rs.take 1 == [(17, 136)] && DirtyOk 128 c

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {gh : Nat → BitVec 64}
  {st : MachineState}

set_option linter.deprecated false in
theorem region3 (hc : Std3 c = true) {d : MachineData} {i : Nat} (hi : i < 3) :
    (c.envAt k gh d).regions[i]? = (rs3[i]?).map fun p => (gh p.1, p.2) := by
  show (c.regions gh)[i]? = _
  simp only [Std3, Bool.and_eq_true, beq_iff_eq] at hc
  rw [Cut.regions_get, ← hc.1.1, List.getElem?_take, if_pos hi]

set_option linter.deprecated false in
theorem region1 (hc : Std1 c = true) {d : MachineData} :
    (c.envAt k gh d).regions[0]? = some (gh 17, 136) := by
  show (c.regions gh)[0]? = _
  simp only [Std1, Bool.and_eq_true, beq_iff_eq] at hc
  rw [Cut.regions_get]
  have := congrArg (·[0]?) hc.1
  simp only [List.getElem?_take, if_pos (show 0 < 1 by decide)] at this
  rw [this]
  rfl

omit [Host] in
theorem std3_dirty (hc : Std3 c = true) : DirtyOk 128 c = true := by
  simp only [Std3, Bool.and_eq_true] at hc
  exact hc.2

omit [Host] in
theorem std1_dirty (hc : Std1 c = true) : DirtyOk 128 c = true := by
  simp only [Std1, Bool.and_eq_true] at hc
  exact hc.2

/-- **The bases of the first regions**: the frame, `other`, `free`'s GOT slot. -/
theorem base3 (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) c P gh st (rtRel (σX σ0 (gone tf tg)).own))
    (hc : Std3 c = true) :
    gh 17 = rspOf m0 - BitVec.ofNat 64 128 ∧ gh 3 = reg m0 .rdx ∧ gh 18 = gotAddr "free" := by
  have hl : c.labels = [(gotLabel "free", 2)] := by
    simp only [Std3, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2
  have h2 := hA.m.labels (gotLabel "free") 2 (by
    show c.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; rfl)
  rw [Env.base_eq (env := c.envAt k gh st.data) (by rw [region3 hc (by decide)]; rfl)] at h2
  exact ⟨hA.fixed.base_eq, hA.fixed.regs .rdx, h2⟩

/-- **A `Std3` cut is standard**: the frame, then `other` and `free`'s GOT slot, the function's to read. -/
theorem std_cut3 (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S)
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) c P gh st (rtRel (σX σ0 (gone tf tg)).own))
        (hc : Std3 c = true) :
    StdCut 128 3 [] (xs m0) (σX σ0 (gone tf tg)) S m0 c gh := by
  obtain ⟨h17, h3, h18⟩ := base3 hA hc
  have hreg : ∀ i, i < 3 → (c.regions gh)[i]? = (rs3[i]?).map fun p => (gh p.1, p.2) :=
    fun i hi => region3 (k := k) (d := st.data) hc hi
  refine ⟨by rw [hreg 0 (by decide), ← h17]; rfl, fun i b n hi0 hi hb => ?_, nofun, nofun⟩
  rw [hreg i hi] at hb
  match i, hi0, hi with
  | 1, _, _ =>
    simp only [rs3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h3]
    exact ⟨by decide, (objs_offStack hpre rdx_objs).1, fun j hj => other_mine hpre hS hj⟩
  | 2, _, _ =>
    simp only [rs3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h18]
    exact ⟨by decide, (hpre.1.2.2.2.2.1.1 "free" (by simp [runtimeSyms])).2.1, fun j hj => got_mine hpre hj⟩

/-- **A `Std1` cut is standard**: the frame. -/
theorem std_cut1 (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) c P gh st (rtRel (σX σ0 (gone tf tg)).own))
    (hc : Std1 c = true) :
    StdCut 128 1 [] (xs m0) (σX σ0 (gone tf tg)) S m0 c gh :=
  ⟨by rw [← hA.fixed.base_eq]; exact region1 (k := k) (d := st.data) hc, fun i _ _ hi0 hi => absurd hi (by omega),
    nofun, nofun⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.FormAdd
