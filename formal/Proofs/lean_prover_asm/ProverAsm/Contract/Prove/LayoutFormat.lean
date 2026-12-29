module

public import ProverAsm.Bus.X64.LayoutTables.Linked
public import ProverAsm.Contract.Prove.LayoutHeld
public import ProverX64V3Clmul.Execute.FormatContract
import ProverAsm.Heavy

/-!
# `layout_of`'s contract with the constants of `format_inner`

`layout_of` calls `verifier::layout::tables`, which calls `format_inner`. That function reads two constants of the
program that `layoutImage` does not list: the decimal digits, and the word of `write_str` in `String`'s table of
`fmt::Write` functions. `formatImage` lists them, and the templates of the `format!` calls of `tables`
(`fmtTemplates`), which `layoutImage` does not list either.

- `LayoutOfFormatSpec`: the text of `LayoutOfImageSpec` with `ImageRead formatImage` besides. This is the contract that
  the proof from the code of `layout_of` gives. It is internal to that proof.
- `layoutOfSpec_format`: the unchanged `LayoutOfSpec` from it, at a runtime that holds both images.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (fmtTemplates)

@[expose] public section

/-- **What `format_inner` reads of the program**: the digits, the first 32 bytes of `String`'s `fmt::Write` table, and
the templates of `tables`' calls. -/
def formatImage : Image where
  tables := (fmtDigitsLabel, fmtDigits) :: fmtTemplates
  parts := [(strWriteVtLabel, 8, [24, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0])]
  slots := [(strWriteVtLabel, 0, stringDropLabel), (strWriteVtLabel, 24, writeStrLabel)]

/-- `LayoutOfImagePre` with the constants of `format_inner`. -/
def LayoutOfFormatPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (logBc logMem : Nat) (rows : Vector Nat 6)
    (m : MachineData) : Prop :=
  LayoutOfImagePre rt S σ logBc logMem rows m ∧ ImageRead formatImage σ S [(reg m .rdi, 208), (reg m .rcx, 48)] m

/-- **The contract that the proof from the code gives**: `LayoutOfImageSpec` with the constants of `format_inner`. -/
def LayoutOfFormatSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ logBc logMem rows, SpecOrStop (Kraken.label! layoutOfLabel) (LayoutOfFormatPre rt S σ logBc logMem rows)
    (LayoutOfPost rt S σ logBc logMem rows)

end

public section

section
variable [Kraken.Labels] {σ : RtState} {S : Nat} {areas : List (BitVec 64 × Nat)} {m : MachineData}

/-- `format_inner`'s constants, from the image. -/
theorem ImageRead.fmtConsts (h : ImageRead formatImage σ S areas m) : FmtConstsAt m.dmem :=
  ⟨(h.file.table _ List.mem_cons_self).1, h.file.slot (strWriteVtLabel, 24, writeStrLabel)
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩

end

section
variable [Host] {rt : Runtime} {H : HoldSet} {S : Nat}

/-- **`LayoutOfSpec` at a runtime that holds both images**, from the contract that reads them. -/
theorem layoutOfSpec_format (h : LayoutOfFormatSpec rt S) (hI : HoldsImage layoutImage H)
    (hE : HoldsImage formatImage H) : LayoutOfSpec (rt.hold H) S := by
  intro σ logBc logMem rows m hpre
  obtain ⟨hrt, h1, h2, h3, h4, ⟨h5, h5'⟩, h6⟩ := hpre
  obtain ⟨r, rfl, hrt, hF⟩ := hrt.unhold
  have hoff : ∀ a ∈ [(reg m .rdi, 208), (reg m .rcx, 48)], ∀ q, InRange a.1 a.2 q → ¬ H.F q := fun a ha q hq hf ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact (h5 a ha).2.1 i hi (.inr hf)
  refine (h r logBc logMem rows m ⟨⟨⟨hrt, h1, h2, h3, h4, ⟨fun a ha ↦ ⟨(h5 a ha).1, fun i hi hx ↦
    (h5 a ha).2.1 i hi (.inl hx), (h5 a ha).2.2⟩, h5'⟩, h6⟩, hI.read hF hoff⟩, hE.read hF hoff⟩).mono fun _ hs ↦
      hs.imp_left fun ⟨a, b, hp⟩ ↦ ⟨a, b, layoutOfPost_hold hp hF (hoff _ List.mem_cons_self)⟩

end

end

#guard_axioms ImageRead.fmtConsts
#guard_axioms layoutOfSpec_format

end ProverAsm.Contract.Prove.EntryImage
