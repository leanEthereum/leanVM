module

public import X86.Pilot.ConstraintsProvePoly2
import all X86.Pilot.ConstraintsProveWalksP
import all X86.Pilot.ConstraintsProveWalksE
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: the round polynomial, `zeta_m ≠ 0` (537 to 591)

Walk `w537`: `field::mul` of the endpoint `p(0)` by `1 + zeta_m` (`h`'s constant); `w545`: stored at 88 and 120,
`claim + u + h_0` formed, `F128::inv` of `zeta_m`; `w558`: `field::mul` by the inverse (`p(1)`); `w564`: `p(1)` at 16
and 736, `1 + zeta_m`'s low limb at 64, `field::mul` of the quadratic coefficient by `1 + zeta_m`.
-/

namespace X86.Pilot.ConstraintsProvePoly3

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen X86.Pilot.ConstraintsProvePolyDefs
open X86.Pilot.ConstraintsProveWalksP
open X86.Pilot.ConstraintsProvePoly2 (eq0_pair eq0_lo)
open X86.Pilot.ConstraintsProveAccumDefs (after_mul)
open X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProveAccum2 (xorB pair_lohi pair_x)
open X86.Pilot.ConstraintsProveAccum3 (xof_sub env0)

open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

def limA : List (Nat × Nat × Nat) :=
  [(0, 24, 32), (0, 48, 56), (0, 120, 128), (0, 152, 160), (0, 96, 104), (0, 768, 776)]

/-- A run's writes: a walk's (`lim`) and a callee's below the frame. -/
def XL (K : Nat) (m : MachineData) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop := Xof m lim q ∨ Bel K m q

omit [XHostV] in
theorem xl_mono {l l' : List (Nat × Nat × Nat)} (h : ∀ p ∈ l, p ∈ l') {q : BitVec 64}
    (hq : XL K m l q) : XL K m l' q :=
  hq.elim (fun hx => .inl (xof_sub h hx)) .inr

theorem xl_lo (hpre : Pre K Kc D m) {lim : List (Nat × Nat × Nat)} (hav : avoidP lim = true) {q : BitVec 64}
    (h : XL K m lim q) : Lo K m q ∧ ¬InP m q := by
  rcases h with h | ⟨a, b⟩
  · exact lo_avoid hpre hav h
  · obtain ⟨g1, g2, g3, gw, gs, gg, -⟩ := geo hpre
    refine ⟨⟨a, by omega⟩, fun ⟨r, _, c, _⟩ => by omega⟩

/-- A frame word missed by a walk's writes, kept through them and a callee's below the frame. -/
theorem kwL (hpre : Pre K Kc D m) {lim : List (Nat × Nat × Nat)} {d d' : DataMem} (hf : SameOutside d d' (XL K m lim))
    {o : Nat} (ho : o + 8 ≤ 800) (hm : missW lim o = true) : word d' (fa m o) = word d (fa m o) := by
  obtain ⟨g1, g2, g3, gw, gs, gg, -⟩ := geo hpre
  refine word_congr fun i hi => hf _ fun hx => ?_
  rcases hx with hx | ⟨-, b⟩
  · exact miss_word hpre ho hm hi hx
  · rw [toNat_add_ofNat _ _ (by rw [fa_nat hpre (by omega)]; omega), fa_nat hpre (by omega)] at b
    omega

def limB : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 48, 56), (0, 96, 104), (0, 768, 776)]

end

end

end X86.Pilot.ConstraintsProvePoly3
