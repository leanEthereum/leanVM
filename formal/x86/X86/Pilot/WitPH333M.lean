module

public import X86.Pilot.WitPH317R
public import X86.Pilot.WitPWalksKit
public import X86.Code.F.Prove_a5ef7a26
public import X86.Sym

/-!
# `Witness::prove`'s head: `dot`'s value is `dotM`'s

`dotF_congr`: `dotF` reads its elements' words below `n` only. `dotV`: at a call whose slices hold the elements of
`a` and `b` (equal lengths) and whose table is `G_SPILL`, `dot`'s two words (`FieldDot.rv`) are `dotM a b`'s.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Pilot.WitPModel
open X86.Pilot.StackOpenDefs (esAt eAt)

@[expose] public section

theorem fxs_congr : ∀ {n : Nat} {f g : Nat → BitVec 64}, (∀ k < n, f k = g k) → FieldDot.xs n f = FieldDot.xs n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show FieldDot.xs n f ^^^ f n = FieldDot.xs n g ^^^ g n
    rw [fxs_congr fun k hk => h k (by omega), h n (by omega)]

/-- **`dotF` reads the elements below `n` only.** -/
theorem dotF_congr {g : V} {n ml : Nat} {ea eb ea' eb' : Nat → Nat → BitVec 64}
    (ha : ∀ i < n, ∀ h < 2, ea i h = ea' i h) (hb : ∀ i < n, ∀ h < 2, eb i h = eb' i h) (c : Nat) :
    dotF g n ml ea eb c = dotF g n ml ea' eb' c := by
  unfold dotF
  split
  · rfl
  · have hp : ∀ i < n, ∀ c q, pwF ea eb i c q = pwF ea' eb' i c q := fun i hi c q => by
      unfold pwF; rw [ha i hi 0 (by decide), ha i hi 1 (by decide), hb i hi 0 (by decide), hb i hi 1 (by decide)]
    have hv : ∀ q, vsumF ea eb (n / 8) c q = vsumF ea' eb' (n / 8) c q := fun q => by
      unfold vsumF
      refine fxs_congr fun t ht => fxs_congr fun e he => hp _ ?_ c q
      have := Nat.div_mul_le_self n 8
      omega
    have ht : FieldDot.xs (n % 8) (fun i => (tprodF g ea eb (8 * (n / 8) + i)).extractLsb' (64 * c) 64) =
        FieldDot.xs (n % 8) (fun i => (tprodF g ea' eb' (8 * (n / 8) + i)).extractLsb' (64 * c) 64) := by
      refine fxs_congr fun i hi => ?_
      have hi' : 8 * (n / 8) + i < n := by
        have := Nat.div_add_mod n 8; have := Nat.mod_lt n (show 8 > 0 by decide); omega
      unfold tprodF
      rw [ha _ hi' 0 (by decide), ha _ hi' 1 (by decide), hb _ hi' 0 (by decide), hb _ hi' 1 (by decide)]
    rw [hv 0, hv 1, ht]

/-- A slice's words are its elements' words. -/
theorem eW_esAt {d : DataMem} {p : BitVec 64} {n i h : Nat} (hi : i < n) (hh : h < 2) :
    FieldDot.eW d p i h = eWF (esAt d p n) i h := by
  unfold FieldDot.eW eWF
  have e : (esAt d p n).getD i 0 = eAt d p i := by
    unfold esAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  rw [e]
  unfold eAt pair
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
  · rw [BitVec.extractLsb'_append64_lo]; rfl
  · rw [BitVec.extractLsb'_append64_hi]

/-- **`dot`'s two words** at a call over two slices. -/
theorem dotV [XHostV] {m1 : MachineData} {a b : List V} {n : Nat} (hn : FieldDot.nOf m1 = n) (hm : FieldDot.mOf m1 = n)
    (ha : esAt m1.dmem (FieldDot.aP m1) n = a) (hb : esAt m1.dmem (FieldDot.bP m1) n = b)
    (hg : FieldDot.gOf m1 = gT) :
    FieldDot.rv m1 0 = (dotM a b).extractLsb' 0 64 ∧ FieldDot.rv m1 1 = (dotM a b).extractLsb' 64 64 := by
  have la : a.length = n := by rw [← ha]; simp [esAt]
  have lb : b.length = n := by rw [← hb]; simp [esAt]
  have e : ∀ c, FieldDot.rv m1 c = dotF gT a.length b.length (eWF a) (eWF b) c := fun c => by
    rw [rv_eq, hg, hn, hm, la, lb]
    refine dotF_congr (fun i hi h hh => ?_) (fun i hi h hh => ?_) c
    · rw [eW_esAt hi hh, ha]
    · rw [eW_esAt hi hh, hb]
  unfold dotM pair
  rw [e 0, e 1, BitVec.extractLsb'_append64_lo, BitVec.extractLsb'_append64_hi]
  exact ⟨rfl, rfl⟩

end

end X86.Pilot.WitPHead
