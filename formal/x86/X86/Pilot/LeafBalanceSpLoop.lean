module

public import X86.Pilot.LeafBalanceSpTurn2

/-!
# `prove_balance`: the spare buffers' loop (911 to 952), and the round's rest after it

`spareLoop`: the three turns, from tree 0's head to the loop's exit. `R952`: the round's rest from the exit (the pass,
the coefficients and the transcript, or the layer's end); `rrest`: `RRest` from it.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs
open X86.Pilot.LeafBalanceCuts
open X86.Code.F.Leaf_prove_balance (code)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The spare buffers' loop.** -/
theorem spareLoop {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}
    (hKe : D + 640 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m) {al : List V} {be : V}
    {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt}
    {chi : List V} {st : MachineState} (h : P911 C I k K m al be point ls lam j r L chi 0 st) :
    Eventually stepX (P952 C I k K m al be point ls lam j r L chi) st :=
  (turn0 hKe hp hc hpre h).bind fun _ h1 => (turn1 hKe hp hc hpre h1).bind fun _ h2 => turn2 hKe hp hc hpre h2

variable (C : LeafBalanceModel.Callees) (I : In) (k K Kc Kg D : Nat)

/-- **The rest of a round after the spare buffers' loop** (952 to 872, 779 or 1441). -/
def R952 : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls lam j r L chi st,
  P952 C I k K m al be point ls lam j r L chi st →
  Eventually stepX (fun st' => (∃ x L', j < point.length ∧
      CS C I k K m al be point ls lam (j + 1) (some x) L' (chi ++ [x]) st') ∨
    (∃ p, CG C I k K m al be p (ls.map List.dropLast) st') ∨ (∃ p, CB C I k K m al be p 0 [] st')) st

variable {C I k K Kc Kg D}

/-- **`RRest` from the loop and the rest after it.** -/
theorem rrest (hKe : D + 640 ≤ K) (h952 : R952 C I k K Kc Kg D) : RRest C I k K Kc Kg D :=
  fun hp hc m hpre al be point ls lam j r L chi _ h =>
    (spareLoop hKe hp hc hpre h).bind fun st1 h1 => h952 hp hc m hpre al be point ls lam j r L chi st1 h1

end

end

end X86.Pilot.LeafBalanceRound
