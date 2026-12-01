module

public import X86.Pilot.CovDedupKit
public import X86.Pilot.CovSlotKit
public import X86.Pilot.CovStep101

/-!
# `coverage::sorted_firsts`: the dedup's first steps

`db_keep`: a walk's writes missing the claims keep `DB`. `step171`: back from `free` (`n >= 2`) phase one starts at
`r = 1` (`dedup_start`). `step180`: `order[r]` and `order[r - 1]` read, each below `n`; the claims' comparison starts
(197).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.CovDedup


@[expose] public section

/-- The word before. -/
theorem prev_eq {b : BitVec 64} {r : Nat} (hr : 1 ≤ r) (hb : b.toNat + 8 * r < 2 ^ 64) :
    BinOp.apply .add .W64 (b + BitVec.ofNat 64 (8 * r)) (BitVec.ofNat 64 18446744073709551608) =
      b + BitVec.ofNat 64 (8 * (r - 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_add, toNat_add_ofNat _ _ hb, toNat_add_ofNat _ _ (by omega), lit_toNat (by decide)]
  rw [show b.toNat + 8 * r + 18446744073709551608 = (b.toNat + 8 * (r - 1)) + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A walk keeps `DB`**: its writes miss the claims. -/
theorem db_keep {A : Cut2H} (hA : At2H k m0 176 (allocO m0 176 120) A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true)
    (hfit : fits A.toCut lim = true) (hnc : (clOf m0).toNat + 64 * nOf m0 ≤ 2 ^ 64)
    (hap : ∀ q ∈ lim, ∀ (b : BitVec 64) (nr : Nat), (A.regions g)[q.1]? = some (b, nr) →
      Apart b nr (clOf m0) (64 * nOf m0)) (hdb : DB m0 g st.data) {g' : Nat → BitVec 64} (e18 : g' 18 = g 18)
    (e19 : g' 19 = g 19) (e20 : g' 20 = g 20) : DB m0 g' st'.data := by
  obtain ⟨hk, hb, hc⟩ := pb_keep hA hm hlim hfit hnc hap hdb.b hdb.keep hdb.cl
  exact ⟨hk, by rw [e18]; exact hb, hc, hdb.n2, hdb.nlt, by rw [e19]; exact hdb.e19, by rw [e20]; exact hdb.e20⟩

end

end

end X86.Pilot.CovPass
