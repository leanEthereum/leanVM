module

public import X86.Pilot.LeafBalanceRedLoop3

/-!
# `prove_balance`: the partials' reduce (1096 to 1146)

`redLoop`: from the loop's head at any block to the partials freed (`M1140`), one block per turn (`cp1108`, `cp1114`,
`cp1118`, `exit1132`). `r1096q`: the round's rest past the pass's `dispatch` from the pass's values (`PassVals`) and
the rest past the messages' copy (`R1146`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Code.F.Leaf_prove_balance

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}
  {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V}
  {L : LSt} {chi : List V} {p : BitVec 64} {st0 : MachineState} {d1 : MachineData}

/-- **The reduce loop**, from block `b` to the partials freed. -/
theorem redLoop (hK : 64 ≤ K) (hv : PassVals C I k K D) (hp : Placed code k) (hc : Calls C Kc Kg D)
    (hpre : Pre C I K m) {sq : MachineState} (hQ : Q1096 C I k K D m al be point ls lam j r L chi p st0 d1 sq)
    {b : Nat} {st : MachineState} (h0 : LB k K m sq p (nbOf L) b st) :
    Eventually stepX (M1140 C I k K m al be point ls lam j r L chi) st := by
  have hsh0 := sh_of_q hv hpre hQ
  have hbd0 := hsh0.rn.bd
  have hm : mxN L ≠ 0 := fun h0' => by have := h0.lt; simp [nbOf, h0'] at this
  have hnb : nbOf L = blkN L := by simp [nbOf, hm]
  obtain ⟨pM, pN, pA, -⟩ := parBlk hsh0 hm
  rw [← hnb] at pM pN pA
  refine Sym.loop (Q := M1140 C I k K m al be point ls lam j r L chi)
    (fun n st => ∃ b, n = nbOf L - b ∧ LB k K m sq p (nbOf L) b st) (fun _ st ⟨b, hn, hb⟩ => ?_) ⟨b, rfl, h0⟩
  have hlt := hb.lt
  refine Eventually.bind (cp1108 hK hp hc hpre hbd0 hb) fun st1 h1 => ?_
  refine Eventually.bind (cp1114 hK hp hc hpre hbd0 pM pN pA h1) fun st2 h2 => ?_
  refine Eventually.bind (cp1118 hK hp hc hpre hbd0 h2) fun st3 h3 => ?_
  exact Eventually.mono (exit1132 hK hv hp hc hpre hQ h3) fun st' h' =>
    h'.elim (fun h' => .inr ⟨_, by have := h'.lt; omega, b + 1, rfl, h'⟩) .inl

/-- **The round's rest past the pass's `dispatch`**, given the pass's values and the rest past the messages' copy. -/
theorem r1096q (hK : 64 ≤ K) (hv : PassVals C I k K D) (h1146 : R1146 C I k K Kc Kg D) :
    R1096Q C I k K Kc Kg D := fun hp hc m hpre al be point ls lam j r L chi p st0 d1 st hQ => by
  refine Eventually.bind (step1096 hK hv hp hpre hQ) fun st1 h1 => ?_
  have hM : Eventually stepX (M1140 C I k K m al be point ls lam j r L chi) st1 :=
    h1.elim (.done _) (redLoop hK hv hp hc hpre hQ)
  refine Eventually.bind hM fun st2 h2 => ?_
  exact Eventually.bind (step1140 hK hp hc hpre h2) fun st3 h3 =>
    h1146 hp hc m hpre al be point ls lam j r L chi st3 h3

end

end

end X86.Pilot.LeafBalanceRound
