/-
  LeanVM.Guest.B1.Sig.SpWotsSound

  `sp_wots` is sound: a frame of its body establishes its meaning, `SpWotsOk`, at the arms and
  chain starts its names hold.
-/

module

public import LeanVM.Guest.B1.Sig.SpWotsSem
public import LeanVM.Guest.B1.Sig.SpWotsLinksAll

/-!
# `sp_wots`, sound

`SpWotsOk rd a starts args rets` is what `sp_wots(seed_lo, c1, c2, enc_lo, enc_hi, side)` checks,
given the arm `a p < 64` of each of its 24 digit groups and the chain starts `starts i` (18-byte
values): each group's word `g^(a p)` range checked; chain `i`'s digit `spDigit i (a (i / 3))`, the
digits' sum `142`; the encoding's two cells the groups' digits where the digest's window at byte `4`
holds them (`spDigitsC`); the side `g^b`, `b < 2`, range checked; and the returns: the window at
byte `2 + 2b` of the leaf `T_v` of the chains walked from their starts (`spLeafV`, `spChainN`),
then `b`.

`sp_wots_sound`: a frame `σ` of the body is that, at the arms and the starts of its names'
valuation `spMap.rho σ` (`spArm`, `spStartV`), which the signature's decoder reads.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

/-- Chain `i`'s digit at the arms `a`. -/
def spDigitOf (a : ℕ → ℕ) (i : ℕ) : ℕ := spDigit i (a (i / 3))

/-- The tips of the chains at the arms `a` from the starts `starts`. -/
def spTipsOf (seedLo c1 c2 : E) (a starts : ℕ → ℕ) (i : ℕ) : ℕ :=
  spChainN seedLo c1 c2 i (3 - spDigitOf a i) (spDigitOf a i) (starts i)

/-- **What `sp_wots` checks**, at the arms `a` and the chain starts `starts`: the groups' words
range checked, the digits' sum `142`, the encoding's cells, the side's bit range checked, and the
leaf of the chains, its window at byte `2 + 2b`, then the bit. -/
def SpWotsOk (rd : Reader) (a starts : ℕ → ℕ) (args rets : List E) : Prop :=
  ∃ (seedLo c1 c2 : E) (b : ℕ), b < 2 ∧
    args = [seedLo, c1, c2, ∑ p ∈ Finset.range 16, lit (spDigitsC p (a p)),
      ∑ q ∈ Finset.range 8, lit (spDigitsC (16 + q) (a (16 + q))), ofK (addressOfIndex b)] ∧
    rets = [wcell (1 + b) (spLeafV seedLo c1 c2 (spTipsOf seedLo c1 c2 a starts)) 0,
      wcell (1 + b) (spLeafV seedLo c1 c2 (spTipsOf seedLo c1 c2 a starts)) 1, lit b] ∧
    (∀ p < 24, a p < 64 ∧ RangeChecked rd (ofK (addressOfIndex (a p))) (word (2 ^ 63) 0)) ∧
    ∑ i ∈ Finset.range 72, spDigitOf a i = 142 ∧
    RangeChecked rd (ofK (addressOfIndex b)) (word 2 0)

/-- **`sp_wots` is sound**: a frame of its body establishes `SpWotsOk` at the arms and the chain
starts of its names' valuation. -/
theorem sp_wots_sound {C : CallRel} {rd : Reader} {σ : Val} {rets : List E}
    (hb : Stmt.HoldsList C rd σ Fn.«sp_wots».core.body False (· = rets)) :
    SpWotsOk rd (spArm (spMap.rho σ)) (spStartV (spMap.rho σ))
      (Fn.«sp_wots».core.params.map σ) rets := by
  obtain ⟨hp, -, hs, hr⟩ := sp_wots_fwd hb
  set ρ := spMap.rho σ
  obtain ⟨hg, hsum, hlo, hhi, b, hb2, hx, r1, r2, r3, hbit, l0, l1⟩ := spWotsRef_sat hs
  refine ⟨ρ .seedLo, ρ .c1, ρ .c2, b, hb2, ?_, ?_, fun p hp => ⟨(hg p hp).1, ?_⟩, hsum, ?_⟩
  · rw [hp]
    simp [spWotsRef, hlo, hhi, hx]
  · rw [← hr]
    simp only [spWotsRef, List.map_cons, List.map_nil, Tm.eval, l0, l1, hbit]
    rfl
  · obtain ⟨-, hx, h1, hk, h2⟩ := hg p hp
    exact ⟨_, _, _, hx ▸ h1, hx ▸ hk, h2⟩
  · exact ⟨_, _, _, hx ▸ r1, hx ▸ r2, r3⟩

end
end LeanVM.Guest.B1.Sig
