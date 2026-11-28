/-
  LeanVM.Guest.Image.Read

  The guest's images as readers: the record at a global position, and its fields.
-/

module

public import LeanVM.Guest.Image.Rec
public import LeanVM.Guest.Image.Gen.Core

/-!
# Reading the images

`record g` is the core IR's record at global position `g`, read from the range tree `Gen.core`
(`Packed.RTree.chunk`, a comparison per level); `kind g`, `ctx g`, `val g m`, … its fields
(`Rec`). What they hold is `LeanVM.Guest.Image`'s.
-/

namespace LeanVM.Guest.Image

open LeanVM.Guest.Core LeanVM.Guest.Local LeanVM.Guest.Packed

@[expose] public section

/-- The core IR's record at global position `g`. -/
noncomputable def record (g : ℕ) : ℕ := RTree.chunk Gen.core Gen.coreHalf g

/-- The kind at position `g`. -/
noncomputable def kind (g : ℕ) : ℕ := Rec.kind (record g)

/-- The context at position `g`. -/
noncomputable def ctx (g : ℕ) : Ctx := Rec.ctx (record g)

/-- The number of own values at position `g`. -/
noncomputable def nv (g : ℕ) : ℕ := Rec.nv (record g)

/-- Own value `m`'s number at position `g`. -/
noncomputable def val (g m : ℕ) : ℕ := Rec.val (record g) m

/-- The own values at position `g`. -/
noncomputable def vals (g : ℕ) : List V := Rec.vals (record g)

end
end LeanVM.Guest.Image
