module

public import X86.Pilot.NewCall0CModel
public import X86.Pilot.LayoutOfTPre

/-!
# `New_call`: the static flushes `layout_of` reads, as the image holds them

`LoFl`: `KECCAK`'s flush array below `2 ^ 32`, and one decoding `F` of the static flushes valid in every memory
holding the loaded image: each `FlushAt` with its `C`s' bytes image bytes off the jump tables (`YI`), its trees of
depth at most 8, its coordinates valid on its table's row (`TOk`). `flushAt_unique`, `flOf_eq`: the decoding is
`layout_of`'s `flOf` in any such memory.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.LayoutOf

@[expose] public section

section
variable [XHostV]

/-- Where the static flushes' `C`s lie: image bytes off `Coord`'s and `leaf::coord_at`'s jump tables. -/
def YI (a : BitVec 64) : Prop :=
  ADCallees.ImgByte a ∧ ¬InRange Coord.jtT 40 a ∧ ¬InRange LeafCoord.jtT 56 a

end

/-- A static flush's push and pulled coordinates valid for `coord_at` on table `t`'s row. -/
def TOk (t : Nat) (f : FlushM) : Prop :=
  (∀ c ∈ C.coordL (baseT t) (f.push.take f.len), TableOk (widths.getD t 0) (baseT t) c) ∧
    ∀ c ∈ C.coordL (baseT t) (f.pulled.take f.len), TableOk (widths.getD t 0) (baseT t) c

section
variable [XHostV]

/-- **The static flushes as the image holds them**: `KECCAK`'s array below `2 ^ 32`; a decoding `F` that every
memory holding the image holds (`C`s in `YI`), its trees of depth at most 8, its coordinates valid (`TOk`). -/
def LoFl : Prop :=
  (lab (flL 5)).toNat < 2 ^ 32 ∧ ∃ F : Nat → Nat → FlushM, ∀ d, Loaded X86.Code.image d →
    ∀ t < 6, ∀ i < flN.getD t 0, FlushAt d YI (flA t i) (F t i) ∧ C.depthL (F t i).push ≤ 8 ∧
      C.depthL ((F t i).pull.map Prod.snd) ≤ 8 ∧ TOk t (F t i)

end

theorem flushAt_mono {d : DataMem} {Z Z' : BitVec 64 → Prop} (hZ : ∀ a, Z a → Z' a) {p : BitVec 64} {f : FlushM}
    (h : FlushAt d Z p f) : FlushAt d Z' p f := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, fun j hj => (h2 j hj).mono hZ, h3, h4, h5, fun e he => ⟨(h6 e he).1, (h6 e he).2.1,
    (h6 e he).2.2.mono hZ⟩⟩

/-- **A static flush's decoding is unique.** -/
theorem flushAt_unique {d : DataMem} {Z Z' : BitVec 64 → Prop} {p : BitVec 64} {f f' : FlushM}
    (h : FlushAt d Z p f) (h' : FlushAt d Z' p f') : f = f' := by
  obtain ⟨hl, hc, hw, hle, hpl, hp⟩ := h
  obtain ⟨hl', hc', hw', hle', hpl', hp'⟩ := h'
  have e1 : f.push = f'.push :=
    List.ext_getElem (hl.trans hl'.symm) fun j h1 h2 => (hc j h1).unique (hc' j h2)
  have e2 : f.len = f'.len := by
    have e := congrArg BitVec.toNat (hw.symm.trans hw')
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    exact e
  have e3 : f.pull = f'.pull := List.ext_getElem (hpl.trans hpl'.symm) fun e h1 h2 => by
    obtain ⟨a1, a2, a3⟩ := hp e h1
    obtain ⟨b1, b2, b3⟩ := hp' e h2
    have e := congrArg BitVec.toNat (a1.symm.trans b1)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    exact Prod.ext e (a3.unique b3)
  cases f
  cases f'
  simp only at e1 e2 e3
  subst e1 e2 e3
  rfl

section
variable [XHostV]

/-- **`flOf` is the flush memory holds.** -/
theorem flOf_eq {m : MachineData} {Z : BitVec 64 → Prop} {t i : Nat} {f : FlushM}
    (h : FlushAt m.dmem Z (flA t i) f) : flOf m t i = f := by
  have hx : ∃ f, FlushAt m.dmem (fun _ => True) (flA t i) f := ⟨f, flushAt_mono (fun _ _ => trivial) h⟩
  unfold flOf
  split
  · next hx' => exact flushAt_unique (Classical.choose_spec hx') h
  · next hn => exact absurd hx hn

end

end

end X86.Pilot.NewCall0CCuts
