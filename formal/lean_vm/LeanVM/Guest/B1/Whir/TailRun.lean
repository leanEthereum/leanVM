/-
  LeanVM.Guest.B1.Whir.TailRun

  The closing sumcheck over the final lane's low part, as `opening_tail_round` runs it round by
  round.
-/

module

public import LeanVM.Guest.B1.Fs.TailRoundP
public import LeanVM.Guest.B1.Sumcheck.Run
public import LeanVM.Guest.B1.Link.RoundRun

/-!
# The closing rounds

`tailRun rounds cap claim`: round by round, the two words `c0, c2` absorbed on the capacity, the
nonce `n` ground (`tailGrind`, one bit) and the challenge `r` drawn (`tailG`), the claim
`c0 + r (claim + (1 + r) c2)` (`opening_tail_round`'s); the challenges, the final claim and the
capacity left. `TailGrinds rounds cap`: every round's grind passes. `sumcheck_tail_run`:
`sumcheck claim 3` over `n` plain rounds runs it. `tailRun_add`: the claim enters linearly, with the
factor the product of the challenges.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- A closing round's grind and challenge: `c0, c2` absorbed on the capacity `cap`, the nonce `n`
ground; the challenge and the sponge after it. -/
def tailG (cap : List E) (c0 c2 n : E) : E × Fs :=
  ((⟨cap, []⟩ : Fs).absorbAll [c0, c2] dsObserve).grindSqueeze tailGrind n

/-- The closing rounds on the words `rounds` (`c0`, `c2`, the nonce), from the capacity `cap` and
the claim: the challenges, the final claim, the capacity left. -/
def tailRun : List (E × E × E) → List E → E → List E × E × List E
  | [], cap, claim => ([], claim, cap)
  | (c0, c2, n) :: rest, cap, claim =>
    let g := tailG cap c0 c2 n
    let t := tailRun rest g.2.cap (c0 + g.1 * (claim + (1 + g.1) * c2))
    (g.1 :: t.1, t.2.1, t.2.2)

/-- **Every closing round's grind passes**, from the capacity `cap`. -/
def TailGrinds : List (E × E × E) → List E → Prop
  | [], _ => True
  | (c0, c2, n) :: rest, cap =>
    ((⟨cap, []⟩ : Fs).absorbAll [c0, c2] dsObserve).GrindOk tailGrind n ∧
      TailGrinds rest (tailG cap c0 c2 n).2.cap

/-- The words of the closing rounds. -/
def tailWords (rounds : List (E × E × E)) : List E := rounds.flatMap fun p ↦ [p.1, p.2.1, p.2.2]

theorem tailWords_length : ∀ rounds : List (E × E × E), (tailWords rounds).length = 3 * rounds.length
  | [] => rfl
  | p :: ps => by
    rw [show tailWords (p :: ps) = [p.1, p.2.1, p.2.2] ++ tailWords ps from rfl, List.length_append,
      tailWords_length ps]
    simp; ring

/-- A closing round's grind and challenge, by the nonce's permutation. -/
theorem tailG_eq (cap : List E) (c0 c2 n : E) : tailG cap c0 c2 n =
    (challengeOf (((⟨cap, []⟩ : Fs).absorbAll [c0, c2] dsObserve).nonceState n),
      ⟨capOf (((⟨cap, []⟩ : Fs).absorbAll [c0, c2] dsObserve).nonceState n), []⟩) :=
  Fs.grindSqueeze_pos _ (by decide) n

/-- The sponge after a closing round has nothing waiting. -/
theorem tailG_snd (cap : List E) (c0 c2 n : E) : (tailG cap c0 c2 n).2 = ⟨(tailG cap c0 c2 n).2.cap, []⟩ := by
  rw [tailG_eq]

/-- **`sumcheck claim 3` over plain rounds runs the closing rounds**, their grinds passing. -/
theorem sumcheck_tail_run : ∀ (rounds : List (E × E × E)) (cap : List E) (claim : E),
    TailGrinds rounds cap →
    RunsTo (sumcheck claim 3 (List.replicate rounds.length none)) ⟨cap, []⟩ (tailWords rounds)
      ((tailRun rounds cap claim).1, (tailRun rounds cap claim).2.1)
      ⟨(tailRun rounds cap claim).2.2, []⟩
  | [], cap, claim, _ => runsTo_sumcheck_nil _ _ _
  | (c0, c2, n) :: rest, cap, claim, ⟨hok, hrest⟩ => by
    have ih := sumcheck_tail_run rest (tailG cap c0 c2 n).2.cap
      (c0 + (tailG cap c0 c2 n).1 * (claim + (1 + (tailG cap c0 c2 n).1) * c2)) hrest
    rw [← tailG_snd] at ih
    have h := Link.runsTo_sumcheck_round ⟨cap, []⟩ claim c0 [c2] 3 rfl n hok
      (rest := List.replicate rest.length none) (by rw [← tail_eval]; exact ih)
    have hw : c0 :: [c2] ++ grindWords (grindingBits (3 - 1)) n ++ tailWords rest =
        tailWords ((c0, c2, n) :: rest) := by
      simp [grindWords, tailWords, show grindingBits (3 - 1) ≠ 0 by decide]
    rw [hw] at h
    exact h

/-- **The claim enters the closing rounds linearly**, with the factor the product of their
challenges. -/
theorem tailRun_add : ∀ (rounds : List (E × E × E)) (cap : List E) (claim D : E),
    (tailRun rounds cap (claim + D)).2.1 = (tailRun rounds cap claim).2.1 +
      (tailRun rounds cap claim).1.prod * D ∧
      (tailRun rounds cap (claim + D)).1 = (tailRun rounds cap claim).1 ∧
      (tailRun rounds cap (claim + D)).2.2 = (tailRun rounds cap claim).2.2
  | [], _, _, _ => by simp [tailRun]
  | (c0, c2, n) :: rest, cap, claim, D => by
    set r := (tailG cap c0 c2 n).1
    have e : c0 + r * (claim + D + (1 + r) * c2) = c0 + r * (claim + (1 + r) * c2) + r * D := by ring
    obtain ⟨h1, h2, h3⟩ := tailRun_add rest (tailG cap c0 c2 n).2.cap
      (c0 + r * (claim + (1 + r) * c2)) (r * D)
    simp only [tailRun, List.prod_cons]
    rw [e, h1, h2, h3]
    refine ⟨by ring, rfl, rfl⟩

end
end LeanVM.Guest.B1.Whir
