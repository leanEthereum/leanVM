module

public import X86.Auto.ADSOc458
public import X86.Auto.ADS458Back
public import X86.Auto.ADS458Call

/-!
# `aggregate_deferred_claims`: step `c458` (directives 458 to 467)

A high round: `round`'s call (`rdStep`: `callOJ`, precondition `rd_pre458`, `Hi` after it `rd_post458`), then the
counter's decrement and the loop's edge (`back`), composed by `StepOk.of_table` over one phase cut after the call.

Over the frozen interface it needs three revisions (`split-AD-revisions.md`, Sc458): `784 <= Kc` in the
precondition, `round`'s contract with the held-challenge word zero and the registry kept (`HrdZ`, the classic
`ADHigh.PostZ`) in place of `Hrd`, and `sums`' header ghost (20) pinned by every cut (`hpin`).
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Cfg X86.Auto X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The step from `c458`**, over the revised interface. -/
theorem sc458 {k : Nat} (K Kc : Nat) (hp : Placed code k) (hrd : HrdZ Kc) (hKc : 784 ≤ Kc) {m : MachineData}
    (hpre : X86.Pilot.ADDefs.Pre K Kc m)
    (hpin : ∀ (n j : Nat) (J : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (st : MachineState),
      At2H k (E0 m) 800 (OA Kc m ++ J) t458 (I458 K m n j) g st → g 20 = X86.Pilot.ADDefs.sv m) :
    StepOk stepX (RetQ (Post K) m) (cutc458 k K Kc m) [cutc458 k K Kc m, cutc468 k K Kc m] := by
  refine StepOk.of_table (ι := Unit) (fun p _ => cutA k K Kc m p ()) (fun _ => []) [()] ?_ ?_
  · intro p s hs
    obtain ⟨J, hJ, g, hA⟩ := hs
    exact eventually_weaken _ _ _ _ (fun s' h' => .inr (AnyHit.at0 () h'))
      (rdStep hp hrd hKc hpre hJ (hpin p.1 p.2 J g s hA) hA)
  · intro p i
    exact back K Kc hp m hpre p

end

end

end X86.Auto.ADS
