module

public import X86.Pilot.LayoutOfDefs
public import X86.Pilot.NewCall0XChHmLab

/-!
# `New_call`: `layout_of`'s read-only objects pairwise apart, from the binary

`oL`: each object's label (`LayoutOf.oAt o` is at it). `loAp_of`: where every data item is at its address in the
binary (`image.AtBinary`), the objects are pairwise apart (`LayoutOf.Pre.obAp`): their addresses decided from the
image (`oAs`), then compared as numbers.
-/

namespace X86.Pilot.NewCall0CLoAp

open X86 X86.Code X86.Pilot.LayoutOf

@[expose] public section

/-- An object's label. -/
def oL : Ob → Label
  | .floors => ".Lanon.3825c34f5a8ce124acc549245dc313b3.127"
  | .bases => ColKappa.t8L
  | .widths => ColKappa.t9L
  | .swEnd => swEndL
  | .swStart => swStartL
  | .fl t => flL t
  | .bA => X86.Cfg.Boundary.lAnon
  | .bC => X86.Cfg.Boundary.lCpi
  | .ck2 => ".LCPI186_2"
  | .ck3 => ".LCPI186_3"
  | .rc => KeccakF.rcL
  | .gLo => GPow.loL
  | .gHi => GPow.hiL
  | .gM => GPow.mL
  | .cJt => ".LJTI155_0"
  | .lJt => ".LJTI156_0"

/-- An object's size. -/
def oS : Ob → Nat
  | .floors | .bases | .widths => 48
  | .swEnd | .swStart => 6
  | .fl t => 456 * flN.getD t 0
  | .bA => 32
  | .bC | .ck2 | .ck3 => 4
  | .rc => 192
  | .gLo | .gHi => 524288
  | .gM => 8
  | .cJt => 40
  | .lJt => 56

/-- The objects `Ob.ok` admits. -/
def obs : List Ob := [.floors, .bases, .widths, .swEnd, .swStart, .fl 0, .fl 1, .fl 2, .fl 3, .fl 4, .fl 5, .bA, .bC,
  .ck2, .ck3, .rc, .gLo, .gHi, .gM, .cJt, .lJt]

/-- An object's address in the binary. -/
def aOf : Ob → Nat
  | .floors => 3197400
  | .bases => 3165792
  | .widths => 3195048
  | .swEnd => 3197544
  | .swStart => 3197552
  | .fl 0 => 3166112
  | .fl 1 => 3168512
  | .fl 2 => 3170792
  | .fl 3 => 3172352
  | .fl 4 => 3174776
  | .fl _ => 3177056
  | .bA => 2103072
  | .bC => 2103600
  | .ck2 => 2103604
  | .ck3 => 2103608
  | .rc => 3195168
  | .gLo => 2107840
  | .gHi => 2632128
  | .gM => 2101792
  | .cJt => 2103616
  | .lJt => 2103656

theorem aOf_img : ∀ o ∈ obs, (image.find (oL o)).map (·.2) = some (aOf o) := by decide +kernel

/-- The objects pairwise apart, below `2 ^ 32`, as numbers. -/
theorem aOf_apart : ∀ o ∈ obs, ∀ o' ∈ obs, o ≠ o' → aOf o + oS o ≤ aOf o' ∨ aOf o' + oS o' ≤ aOf o := by
  decide +kernel

theorem aOf_lt : ∀ o ∈ obs, aOf o + oS o < 2 ^ 32 := by decide +kernel

theorem ok_mem : ∀ o : Ob, o.ok → o ∈ obs := by
  intro o h
  cases o with
  | fl t =>
    have : t < 6 := h
    rcases t with _ | _ | _ | _ | _ | _ | t
    all_goals first | decide | omega
  | _ => decide

variable [XHost]

theorem oAt_eq (o : Ob) : oAt o = (lab (oL o), oS o) := by cases o <;> rfl

/-- An object's address where every data item is at its address in the binary. -/
theorem lab_eq (hb : image.AtBinary) {o : Ob} (ho : o ∈ obs) : (lab (oL o)).toNat = aOf o := by
  obtain ⟨⟨ds, a⟩, hf, he⟩ := Option.map_eq_some_iff.mp (aOf_img o ho)
  dsimp only at he
  have hlt : a < 2 ^ 64 := by have := aOf_lt o ho; omega
  unfold lab
  rw [DataTree.All.find hb hf, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, he]

/-- **`layout_of`'s read-only objects pairwise apart**, where every data item is at its address in the binary. -/
theorem loAp_of (hb : image.AtBinary) : ∀ o o', o.ok → o'.ok → o ≠ o' →
    Apart (oAt o).1 (oAt o).2 (oAt o').1 (oAt o').2 := by
  intro o o' h h' hne
  have m := ok_mem o h
  have m' := ok_mem o' h'
  rw [oAt_eq, oAt_eq]
  unfold Apart
  dsimp only
  rw [lab_eq hb m, lab_eq hb m']
  exact aOf_apart o m o' m' hne

omit [XHost] in
theorem oS_pos : ∀ o ∈ obs, 0 < oS o := by decide +kernel

/-- Each object `Ob.ok` admits is nonempty. -/
theorem lo_pos : ∀ o, o.ok → 0 < (oAt o).2 := fun o h => by
  rw [oAt_eq]
  exact oS_pos o (ok_mem o h)

/-- Each object below `2 ^ 32`, so not wrapping. -/
theorem lo_nw (hb : image.AtBinary) : ∀ o, o.ok → NoWrap (oAt o).1 (oAt o).2 := by
  intro o h
  have m := ok_mem o h
  rw [oAt_eq]
  unfold NoWrap
  dsimp only
  rw [lab_eq hb m]
  have := aOf_lt o m
  omega

end

end X86.Pilot.NewCall0CLoAp
