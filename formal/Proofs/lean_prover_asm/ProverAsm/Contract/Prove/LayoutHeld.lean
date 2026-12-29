module

public import ProverAsm.Contract.Prove.Hold
public import ProverAsm.Contract.Prove.LayoutImage
public import ProverAsm.Contract.Bus.Callees
import ProverAsm.Heavy

/-!
# `layout_of`'s contract at a runtime that holds the image

`LayoutOfSpec` does not say that the code reads the loaded image. `LayoutOfImageSpec` does: its precondition has
`ImageRead layoutImage` besides `LayoutOfPre`. This is the contract to prove from the code of `layout_of`.

`layoutOfSpec_hold`: at a runtime that holds the image's bytes (`Runtime.hold`), `LayoutOfSpec` follows from
`LayoutOfImageSpec`. A runtime with these bytes among its own gives them back at each call, as they were, off the stack
and off the call's regions. So the callers of `layout_of`, whose premise is `LayoutOfSpec (rt.hold H) S`, need no clause
on the image.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- `layout_of`'s precondition with what the code reads of the image. -/
def LayoutOfImagePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (logBc logMem : Nat) (rows : Vector Nat 6)
    (m : MachineData) : Prop :=
  LayoutOfPre rt S σ logBc logMem rows m ∧ ImageRead layoutImage σ S [(reg m .rdi, 208), (reg m .rcx, 48)] m

/-- **`layout_of`'s contract, to prove from its code.** -/
def LayoutOfImageSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ logBc logMem rows, SpecOrStop (Kraken.label! layoutOfLabel) (LayoutOfImagePre rt S σ logBc logMem rows)
    (LayoutOfPost rt S σ logBc logMem rows)

/-- **`H` holds the objects of `I`**: the linked addresses, the bytes in the memory that `H` keeps, and that each byte
is one of `H.F` and not of the hole. -/
structure HoldsImage [Kraken.Labels] (I : Image) (H : HoldSet) : Prop where
  link : LinkOk I
  file : FileAt I H.d₀
  held : ∀ r ∈ I.fixed, ∀ q, InRange r.1 r.2 q → H.F q ∧ ¬ InHole q

end

public section
variable [Kraken.Labels] {rt : Runtime} {H : HoldSet} {I : Image} {S : Nat} {σ σ' : RtState} {m m' : MachineData}

/-- The held image at a call, for regions with no held byte. -/
theorem HoldsImage.read (h : HoldsImage I H) (hF : HeldAt H S σ m) {areas : List (BitVec 64 × Nat)}
    (ha : ∀ a ∈ areas, ∀ q, InRange a.1 a.2 q → ¬ H.F q) : ImageRead I σ S areas m := by
  have hs : ∀ {r : BitVec 64 × Nat}, r ∈ I.fixed → ∀ {i}, i < r.2 → m.dmem.get? (r.1 + BitVec.ofNat 64 i) =
      H.d₀.get? (r.1 + BitVec.ofNat 64 i) := fun hr _ hi ↦ hF.same _ (h.held _ hr _ (inRange_base hi)).1
  refine ⟨h.link, ⟨fun t ht ↦ ⟨fun i hi ↦ (hs (mem_fixed_table ht) hi).trans ((h.file.table t ht).1 i hi),
      (h.file.table t ht).2⟩, fun p hp i hi ↦ (hs (mem_fixed_part hp) hi).trans (h.file.part p hp i hi),
      fun s hs' ↦ (h.file.slot s hs').of_agree fun _ hi ↦ hs (mem_fixed_slot hs') hi, fun j hj i hi ↦ ?_⟩,
    fun r hr i hi ↦ ?_, fun r hr q hq ↦ ?_⟩
  · obtain ⟨v, hv, e⟩ := h.file.jump j hj i hi
    refine ⟨v, hv.of_agree fun k hk ↦ ?_, e⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs (mem_fixed_jump hj) (show 4 * i + k < 4 * j.2.length by omega)
  · obtain ⟨h1, h2⟩ := h.held r hr _ (inRange_base hi)
    exact hF.isSome h1 h2
  · obtain ⟨h1, h2⟩ := h.held r hr q hq
    exact ⟨hF.own q h1 h2, hF.stack q h1, fun ⟨a, hx, hq'⟩ ↦ ha a hx q hq' h1⟩

/-- **`layout_of`'s return with `H` held**, from its return at `rt`. -/
theorem layoutOfPost_hold {logBc logMem : Nat} {rows : Vector Nat 6} (h : LayoutOfPost rt S σ logBc logMem rows m m')
    (hF : HeldAt H S σ m) (hr : ∀ q, InRange (reg m .rdi) 208 q → ¬ H.F q) :
    LayoutOfPost (rt.hold H) S (σ.hold H) logBc logMem rows m m' := by
  obtain ⟨σ', bs, hp, hng, hkl, hfr, hl⟩ := h
  -- a new block has no held byte
  have hnew : ∀ b ∈ bs, ∀ i < b.2, ¬ H.F (b.1 + BitVec.ofNat 64 i) := fun b hb i hi hf ↦ by
    obtain ⟨⟨hm, -, hby⟩, -, -⟩ := hfr b hb
    have hh := hF.new_hole hf ((hby i hi).1.imp_right fun hx ↦ hx.resolve_right id)
    exact isNone_not_some (hl.hole _ hh (hF.isNone hf hh)) (hm i hi)
  have he : HoldEnd H σ' m'.dmem := ⟨fun q hf hh ↦ hl.hole q hh (hF.isNone hf hh), fun b hb ↦ hkl b (hF.hid b hb).1,
    fun b hb hn ↦ (hl.live b hb).elim (fun hx ↦ hF.vis b hx hn) (hnew b)⟩
  refine ⟨σ'.hold H, bs, RtPostRel.hold hp hF (fun q hf hq ↦ hr q hq hf) he, fun q hq ↦ ?_, fun b hb ↦ ?_,
    fun b hb ↦ ?_, ⟨hl.layout, hl.nodup, fun b hb ↦ ?_, hl.hole, hl.df⟩⟩
  · exact hq.elim (fun hx ↦ (hng q hx).imp_left .inl) fun hx ↦ .inl (.inr hx)
  · obtain ⟨h1, h2⟩ := mem_hold.mp hb
    exact mem_hold.mpr ⟨hkl b h1, h2⟩
  · obtain ⟨⟨hm, hw, hby⟩, h1, h2⟩ := hfr b hb
    exact ⟨⟨hm, hw, fun i hi ↦ ⟨(hby i hi).1.imp_left .inl, fun hx ↦ hx.elim (hby i hi).2.1 (hnew b hb i hi),
      (hby i hi).2.2⟩⟩, mem_hold.mpr ⟨h1, fun hx ↦ h2 (hF.hid b hx).1⟩, fun hx ↦ h2 (mem_hold.mp hx).1⟩
  · obtain ⟨h1, h2⟩ := mem_hold.mp hb
    exact (hl.live b h1).imp_left fun hx ↦ mem_hold.mpr ⟨hx, h2⟩

end

public section
variable [Host] {rt : Runtime} {H : HoldSet} {S : Nat}

/-- **`LayoutOfSpec` at a runtime that holds the image**, from the contract that reads it. -/
theorem layoutOfSpec_hold (h : LayoutOfImageSpec rt S) (hI : HoldsImage layoutImage H) :
    LayoutOfSpec (rt.hold H) S := by
  intro σ logBc logMem rows m hpre
  obtain ⟨hrt, h1, h2, h3, h4, ⟨h5, h5'⟩, h6⟩ := hpre
  obtain ⟨r, rfl, hrt, hF⟩ := hrt.unhold
  have hoff : ∀ a ∈ [(reg m .rdi, 208), (reg m .rcx, 48)], ∀ q, InRange a.1 a.2 q → ¬ H.F q := fun a ha q hq hf ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact (h5 a ha).2.1 i hi (.inr hf)
  refine (h r logBc logMem rows m ⟨⟨hrt, h1, h2, h3, h4, ⟨fun a ha ↦ ⟨(h5 a ha).1, fun i hi hx ↦
    (h5 a ha).2.1 i hi (.inl hx), (h5 a ha).2.2⟩, h5'⟩, h6⟩, hI.read hF hoff⟩).mono fun _ hs ↦
      hs.imp_left fun ⟨a, b, hp⟩ ↦ ⟨a, b, layoutOfPost_hold hp hF (hoff _ List.mem_cons_self)⟩

end

#guard_axioms HoldsImage.read
#guard_axioms layoutOfPost_hold
#guard_axioms layoutOfSpec_hold

end ProverAsm.Contract.Prove.EntryImage
