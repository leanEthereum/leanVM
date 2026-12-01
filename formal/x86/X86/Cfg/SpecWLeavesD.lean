module

public import X86.Cfg.SpecWLeavesTail

/-!
# `leaf::leaves`, every step's writes confined: the term loop and the contract

The pilot's `termStep`, `termLoop`, `spec` over `wstep (Wt m)`: `SpecW` with `Wt` the `Post`'s frame.
-/

namespace X86.Pilot.LeavesSpec

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv

@[expose] public section

section
variable [XHostV]

/-- **A term**: from its head, back from `mul_base_unreduced`. -/
theorem termStepW {k : Nat} (hp : Placed code k)
  (hpart : SpecW (Labels.label partL) Partial.Pre Partial.Wt Partial.Post)
    (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    (hgp : SpecW (Labels.label gpowL) GPow.Pre (fun m => InRange (GPow.F m) 104) GPow.Post)
    (htm : SpecW (Labels.label tmapL) ReduceMap.Pre ReduceMap.Wt ReduceMap.Post) {m : MachineData} (hpre : Pre m)
      {t : Nat}
    {st : MachineState} (hH : LH k m t st) : Eventually (wstep (Wt m)) (AM k m t) st := by
  have hT := hpre.terms hH.zr t hH.tl
  have hk := hT.kind
  by_cases h2 : tag m t = 2
  · exact Eventually.bindW (LeavesHeadI.hStepIW hp hgp hpre st hH h2) fun s1 h1 =>
      Eventually.bindW (LeavesMid.i2StepW hp htm hpre s1 h1) fun s2 h2 => LeavesMid.i3StepW hp hmbu hpre s2 h2
  by_cases hbig : 8 ≤ nN m
  · exact Eventually.bindW (LeavesHeadF.hStepFW hp hmbu hpre st hH h2 hbig) fun s1 h1 => h1.elim (.done _)
      fun h78 => Eventually.bindW (LeavesProd.a2StepW hp hpre s1 h78) fun s2 h85 => LeavesProd.bStepW hp hmbu hpre s2
        h85
  by_cases h0 : tag m t = 0
  · exact Eventually.bindW (LeavesHeadQ.hStepQcW hp hpart hpre st hH h0 (by omega)) fun s1 h1 =>
      LeavesMid.cqStepW hp hmbu hpre s1 h1
  · exact Eventually.bindW (LeavesHeadQ.hStepQpW hp hpart hpre st hH (by omega) (by omega)) fun s1 h1 =>
      Eventually.bindW (LeavesProd.p1StepW hp hpart hpre s1 h1) fun s2 h2 => LeavesProd.p2StepW hp hmbu hpre s2 h2

/-- **The term loop**: from any term's head, `reduce`'s return. -/
theorem termLoopW {k : Nat} (hp : Placed code k)
  (hpart : SpecW (Labels.label partL) Partial.Pre Partial.Wt Partial.Post)
    (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    (hgp : SpecW (Labels.label gpowL) GPow.Pre (fun m => InRange (GPow.F m) 104) GPow.Post)
    (htm : SpecW (Labels.label tmapL) ReduceMap.Pre ReduceMap.Wt ReduceMap.Post) {m : MachineData} (hpre : Pre m)
      {t : Nat}
    {st : MachineState} (hH : LH k m t st) : Eventually (wstep (Wt m)) (AR k m) st := by
  refine Sym.loop (tr := wstep (Wt m)) (Q := AR k m) (fun n st => ∃ t, LH k m t st ∧ n = termsN m - t)
    (fun n st hI => ?_) ⟨t, hH, rfl⟩
  obtain ⟨t, hH, hn⟩ := hI
  have htl := hH.tl
  exact Eventually.bindW (termStepW hp hpart hmbu hgp htm hpre hH) fun s hM =>
    Eventually.monoW (LeavesLoop.mStepW hp hred hpre s hM) fun s' h => h.elim
      (fun hT => .inr ⟨termsN m - (t + 1), by omega, t + 1, hT, rfl⟩) .inl

/-- **The contract**: placed anywhere, `leaves` writes the eight leaves at the result, `partial::<F64>`'s,
`mul_base_unreduced`'s (with its frame), `Acc8::reduce`'s, `g_pow`'s, `[u128; 2]::try_map`'s and `memcpy`'s contracts
assumed. -/
theorem specW {k : Nat} (hp : Placed code k) (hpart : SpecW (Labels.label partL) Partial.Pre Partial.Wt Partial.Post)
    (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    (hgp : SpecW (Labels.label gpowL) GPow.Pre (fun m => InRange (GPow.F m) 104) GPow.Post)
    (htm : SpecW (Labels.label tmapL) ReduceMap.Pre ReduceMap.Wt ReduceMap.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  have tail : ∀ s, AR k m s → Eventually (wstep (Wt m)) (Ret m) s := fun s hR =>
    Eventually.bindW (LeavesTail.rStepW hp hmc hpre s hR) fun s1 h1 =>
      Eventually.bindW (LeavesTail.cStepW hp hpre s1 h1) fun s2 h2 => LeavesExit.exitStepW hp hpre s2 h2
  exact Eventually.bindW (LeavesEntry.entryW hp hred hpre) fun st h => h.elim
    (fun hH => Eventually.bindW (termLoopW hp hpart hmbu hred hgp htm hpre hH) tail)
    (fun h => h.elim (tail st) (LeavesExit.exitStepW hp hpre st))

end

end

end X86.Pilot.LeavesSpec
