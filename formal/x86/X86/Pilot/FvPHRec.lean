module

public import X86.Pilot.RHintDecode
public import X86.Pilot.FvPHS250a
public import X86.Cfg.TsoKrakenSim

/-!
# `leanvm_fv_prove`'s guest: a stored record decodes

`get_of_load4`: a loaded `u32`'s bytes. **`rdec_of`**: ten `u32`s stored at `r` from a record (`RecOk`), the
vector's block kept, mean the hint (`RDec`).
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (szOf capOf ptrOf lenOf SameB)
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.FvPModel
open X86.Pilot.ADCallees (bytesAt)

@[expose] public section

/-- A `u32` loaded: its bytes. -/
theorem get_of_load4 {d : DataMem} {a : BitVec 64} {x : Nat} (h : Mem.loadInt d a 4 = some (x : Int))
    (hx : x < 2 ^ 32) {t : Nat} (ht : t < 4) :
    d.get? (a + BitVec.ofNat 64 t) = some (byteOf (BitVec.ofNat 64 x) t) := by
  have hs := X86.Conc.isSome_of_loadInt h
  have hl := loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hs i hi)
    rw [hb]
    rfl
  rw [h, ofBytes_natCast, Option.some.injEq] at hl
  have hx' : x = Nat.ofBytes ((List.range 4).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
    exact_mod_cast hl
  have e : d.get? (a + BitVec.ofNat 64 t) = some ((d.get? (a + BitVec.ofNat 64 t)).getD 0) := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hs t ht)
    rw [hb]
    rfl
  rw [e, byteOf_mod]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [show List.range 4 = [0, 1, 2, 3] from rfl] at hx'
  simp only [List.map_cons, List.map_nil, Nat.ofBytes, List.foldr_cons, List.foldr_nil] at hx'
  have b0 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 0)).getD 0)
  have b1 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 1)).getD 0)
  have b2 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 2)).getD 0)
  have b3 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 3)).getD 0)
  simp only [UInt8.toNat_ofNat', BitVec.toNat_ofNat, Nat.reducePow] at b0 b1 b2 b3 ⊢
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl <;> omega

/-- Every field offset a multiple of four. -/
theorem lay_al : ∀ t < 16, ∀ f : Bool, ∀ p ∈ RHint.lay t f, p.2 % 4 = 0 := by decide

section
variable [AllocModel]

/-- **A stored record decodes**: its ten `u32`s at `r` in `d'` (`RecOk` in `d`), the vector's block kept. -/
theorem rdec_of {d d' : DataMem} {r : BitVec 64} {rv : List Nat} {hv : HintV} (hrec : RecOk d rv hv)
    (hlt : ∀ i < 10, rv.getD i 0 < 2 ^ 32)
    (hst : ∀ i < 10, Mem.loadInt d' (r + BitVec.ofNat 64 (4 * i)) 4 = some ((rv.getD i 0 : Nat) : Int))
    (hb : ∀ o e, rhVec (rv.getD 0 0) = some (o, e) → rw64 rv (o / 4) ≠ 0 →
      SameB d d' (BitVec.ofNat 64 (rw64 rv (o / 4 + 2))) (szOf d (BitVec.ofNat 64 (rw64 rv (o / 4 + 2)))) ∧
        live d' (BitVec.ofNat 64 (rw64 rv (o / 4 + 2))) = live d (BitVec.ofNat 64 (rw64 rv (o / 4 + 2)))) :
    RDec d' r hv := by
  obtain ⟨w, hl, hwl, ⟨g, g', hr⟩, hsrc, hvec⟩ := hrec
  have ht := (RHint.hintR_eq hr).1
  have h0 : rv.getD 0 0 = w.getD 0 0 := hsrc (0, 0) List.mem_cons_self
  have hby : ∀ i < 10, ∀ t < 4, d'.get? (r + BitVec.ofNat 64 (4 * i + t)) =
      some (byteOf (BitVec.ofNat 64 (rv.getD i 0)) t) := fun i hi t htt => by
    rw [add_ofNat_add]
    exact get_of_load4 (hst i hi) (hlt i hi) htt
  have hwd : ∀ i, i + 1 < 10 → word d' (r + BitVec.ofNat 64 (4 * i)) = BitVec.ofNat 64 (rw64 rv i) := fun i hi => by
    apply BitVec.eq_of_toNat_eq
    have h1 := hlt i (by omega)
    have h2 := hlt (i + 1) hi
    have h3 : Mem.loadInt d' (r + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 4) 4 =
        some ((rv.getD (i + 1) 0 : Nat) : Int) := by
      rw [← add_ofNat_add, show 4 * i + 4 = 4 * (i + 1) by omega]
      exact hst (i + 1) hi
    rw [word_halves (hst i (by omega)) h3 h1 h2, BitVec.toNat_ofNat]
    unfold rw64
    omega
  have hrw : ∀ i, i + 1 < 10 → rw64 rv i < 2 ^ 64 := fun i hi => by
    have h1 := hlt i (by omega)
    have h2 := hlt (i + 1) hi
    unfold rw64
    omega
  have htg : Drop4.tg d' r = rv.getD 0 0 := by
    have h1 := hst 0 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at h1
    unfold Drop4.tg wordN
    rw [h1, Option.getD_some, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (hlt 0 (by decide)) (by decide))
  have hS : RHint.Stored d' r w := fun p hp i hi => by
    have hal : p.2 % 4 = 0 ∧ p.2 + 4 ≤ 40 := by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨rfl, by decide⟩
      · exact ⟨lay_al _ ht _ p hp', (RHint.lay_ok _ ht _ p hp').1⟩
    have := hby (p.2 / 4) (by omega) i hi
    rw [show 4 * (p.2 / 4) + i = p.2 + i by omega, hsrc p hp] at this
    exact this
  have hoe : ∀ o e, rhVec (w.getD 0 0) = some (o, e) → o = 8 ∨ o = 16 := fun o e hve => by
    unfold rhVec at hve
    cases hc : Drop4.cls (w.getD 0 0) with
    | none => rw [hc] at hve; cases hve
    | some c =>
      rw [hc] at hve
      cases hve
      exact RHint.cls_val hc
  -- the vector's words at `o`, `o + 8`, `o + 16`
  have hW : ∀ o e, rhVec (w.getD 0 0) = some (o, e) →
      word d' (r + BitVec.ofNat 64 o) = BitVec.ofNat 64 (rw64 rv (o / 4)) ∧
      word d' (r + BitVec.ofNat 64 (o + 8)) = BitVec.ofNat 64 (rw64 rv (o / 4 + 2)) ∧
      word d' (r + BitVec.ofNat 64 (o + 16)) = BitVec.ofNat 64 (rw64 rv (o / 4 + 4)) := fun o e hve => by
    have ho := hoe o e hve
    refine ⟨?_, ?_, ?_⟩
    · rw [show o = 4 * (o / 4) by omega]
      rw [show 4 * (o / 4) / 4 = o / 4 by omega]
      exact hwd _ (by omega)
    · rw [show o + 8 = 4 * (o / 4 + 2) by omega]
      exact hwd _ (by omega)
    · rw [show o + 16 = 4 * (o / 4 + 4) by omega]
      exact hwd _ (by omega)
  have hsame : ∀ o e, rhVec (w.getD 0 0) = some (o, e) → ∀ i < e * rw64 rv (o / 4 + 4),
      d'.get? (BitVec.ofNat 64 (rw64 rv (o / 4 + 2)) + BitVec.ofNat 64 i) =
        d.get? (BitVec.ofNat 64 (rw64 rv (o / 4 + 2)) + BitVec.ofNat 64 i) := fun o e hve i hi => by
    rcases (hvec o e hve).2 with hz | ⟨hc, hle⟩
    · omega
    · exact (hb o e (by rw [h0]; exact hve) hc).1 i (by omega)
  have hVH : RHint.VecHolds d' r (w.getD 0 0) (RHint.vecBytes (w.getD 0 0) hv) := fun o e hve => by
    obtain ⟨-, hp, hlw⟩ := hW o e hve
    have ho := hoe o e hve
    rw [hp, hlw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hrw _ (by omega)), bytesAt_shift (hsame o e hve)]
    exact (hvec o e hve).1
  refine ⟨RHint.decode hr hl hwl hS hVH, fun o e hve => ?_⟩
  rw [htg, h0] at hve
  have ho := hoe o e hve
  obtain ⟨hc, hp, hlw⟩ := hW o e hve
  have hl' : lenOf d' (r + BitVec.ofNat 64 o) = rw64 rv (o / 4 + 4) := by
    unfold lenOf
    rw [← add_ofNat_add, hlw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hrw _ (by omega))]
  have hp' : ptrOf d' (r + BitVec.ofNat 64 o) = BitVec.ofNat 64 (rw64 rv (o / 4 + 2)) := by
    unfold ptrOf
    rw [← add_ofNat_add, hp]
  have hc' : capOf d' (r + BitVec.ofNat 64 o) ≠ 0 ↔ rw64 rv (o / 4) ≠ 0 := by
    unfold capOf
    rw [hc]
    constructor
    · intro h1 h2
      exact h1 (by rw [h2]; rfl)
    · intro h1 h2
      have := congrArg BitVec.toNat h2
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hrw _ (by omega))] at this
      exact h1 this
  rw [hl', hp']
  rcases (hvec o e hve).2 with hz | ⟨hcz, hle⟩
  · exact .inl hz
  · refine .inr ⟨hc'.mpr hcz, ?_⟩
    unfold szOf
    rw [(hb o e (by rw [h0]; exact hve) hcz).2]
    exact hle

end

end

end X86.Pilot.FvPH
