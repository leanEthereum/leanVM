module

public import X86.Pilot.CovKit

/-!
# `coverage::sorted_firsts` at `n >= 2`: from `c40` to the first pass

At 40 the claims and `out` join the heap (`c40n`, the claims as at the entry: `unchanged`); the walk to 46 (`w40`, leaf
3) starts the passes at width 1 from the order `0, 1, ..., n - 1` (`toC46`).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill


@[expose] public section

theorem addm1_toNat {x : BitVec 64} (h : 1 ≤ x.toNat) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551615)).toNat = x.toNat - 1 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofNat 64 18446744073709551615 = -1 by decide, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub,
    show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
  omega

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

omit [AllocModel] in
/-- **A range unchanged since the entry**: apart from the cut's dirty ranges, the outer ranges and the heap. -/
theorem unchanged {A : Cut2H} (hA : At2H k m0 fsz O A P g st) {x : BitVec 64} {n : Nat} (hnw : NoWrap x n)
    (hd : ∀ q ∈ A.dirty, ∀ (b : BitVec 64) (sz : Nat), (A.regions g)[q.1]? = some (b, sz) →
      b.toNat + q.2.2 ≤ x.toNat ∨ x.toNat + n ≤ b.toNat + q.2.1)
    (hO : ∀ o ∈ O, Apart x n o.1 o.2) (hH : ∀ y ∈ A.H k g st.data, SepH x n y.1 y.2) :
    ∀ i < n, st.data.dmem.get? (x + BitVec.ofNat 64 i) = m0.dmem.get? (x + BitVec.ofNat 64 i) := by
  intro i hi
  unfold NoWrap at hnw
  have hy : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := toNat_add_ofNat _ _ (by omega)
  refine hA.frame _ fun h => ?_
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | ⟨o, ho, hin⟩ | ⟨y, hy', hin⟩
  · have := hd q hq b sz hb
    omega
  · have honw := hA.onw o ho
    unfold NoWrap at honw
    rw [inRange_iff honw] at hin
    have := hO o ho
    unfold Apart at this
    omega
  · exact sep_notIn (hH y hy') hnw (hA.hnw y hy') hi hin

/-- `c40`'s facts with the claims as at the entry. -/
def P40n (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := CovFill.P40 m0 g d ∧ ClKept m0 d

end

end

end X86.Pilot.CovPass
