module

public import X86.Pilot.LeavesProd

/-!
# `leaf::Formula::leaves`: the contract

The steps joined: a term by its kind and `n` (`termStep`), the term loop (`Sym.loop` on the terms left, `termLoop`),
then `reduce`, the constant and the identities, the result and the exit, with `partial::<F64>`'s,
`mul_base_unreduced`'s (with its frame), `reduce`'s, `g_pow`'s, `try_map`'s and `memcpy`'s contracts as hypotheses.
-/

namespace X86.Pilot.LeavesSpec

open X86.Sym X86.Code.F.Leaves X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv

@[expose] public section

variable [Host]

/-- **A term**: from its head, back from `mul_base_unreduced`. -/
theorem termStep {k : Nat} (hp : Placed code k) (hpart : Spec (Labels.label partL) Partial.Pre Partial.Post)
    (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS)
    (hgp : Spec (Labels.label gpowL) GPow.Pre GPow.Post)
    (htm : Spec (Labels.label tmapL) ReduceMap.Pre ReduceMap.Post) {m : MachineData} (hpre : Pre m) {t : Nat}
    {st : MachineState} (hH : LH k m t st) : Eventually (step1 Host.exe) (AM k m t) st := by
  have hT := hpre.terms hH.zr t hH.tl
  have hk := hT.kind
  by_cases h2 : tag m t = 2
  · exact Eventually.bind (LeavesHeadI.hStepI hp hgp hpre st hH h2) fun s1 h1 =>
      Eventually.bind (LeavesMid.i2Step hp htm hpre s1 h1) fun s2 h2 => LeavesMid.i3Step hp hmbu hpre s2 h2
  by_cases hbig : 8 ≤ nN m
  · exact Eventually.bind (LeavesHeadF.hStepF hp hmbu hpre st hH h2 hbig) fun s1 h1 => h1.elim (.done _)
      fun h78 => Eventually.bind (LeavesProd.a2Step hp hpre s1 h78) fun s2 h85 => LeavesProd.bStep hp hmbu hpre s2 h85
  by_cases h0 : tag m t = 0
  · exact Eventually.bind (LeavesHeadQ.hStepQc hp hpart hpre st hH h0 (by omega)) fun s1 h1 =>
      LeavesMid.cqStep hp hmbu hpre s1 h1
  · exact Eventually.bind (LeavesHeadQ.hStepQp hp hpart hpre st hH (by omega) (by omega)) fun s1 h1 =>
      Eventually.bind (LeavesProd.p1Step hp hpart hpre s1 h1) fun s2 h2 => LeavesProd.p2Step hp hmbu hpre s2 h2

/-- **The term loop**: from any term's head, `reduce`'s return. -/
theorem termLoop {k : Nat} (hp : Placed code k) (hpart : Spec (Labels.label partL) Partial.Pre Partial.Post)
    (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    (hgp : Spec (Labels.label gpowL) GPow.Pre GPow.Post)
    (htm : Spec (Labels.label tmapL) ReduceMap.Pre ReduceMap.Post) {m : MachineData} (hpre : Pre m) {t : Nat}
    {st : MachineState} (hH : LH k m t st) : Eventually (step1 Host.exe) (AR k m) st := by
  refine Sym.loop (Q := AR k m) (fun n st => ∃ t, LH k m t st ∧ n = termsN m - t) (fun n st hI => ?_) ⟨t, hH, rfl⟩
  obtain ⟨t, hH, hn⟩ := hI
  have htl := hH.tl
  exact Eventually.bind (termStep hp hpart hmbu hgp htm hpre hH) fun s hM =>
    Eventually.mono (LeavesLoop.mStep hp hred hpre s hM) fun s' h => h.elim
      (fun hT => .inr ⟨termsN m - (t + 1), by omega, t + 1, hT, rfl⟩) .inl

/-- **The contract**: placed anywhere, `leaves` writes the eight leaves at the result, `partial::<F64>`'s,
`mul_base_unreduced`'s (with its frame), `Acc8::reduce`'s, `g_pow`'s, `[u128; 2]::try_map`'s and `memcpy`'s contracts
assumed. -/
theorem spec {k : Nat} (hp : Placed code k) (hpart : Spec (Labels.label partL) Partial.Pre Partial.Post)
    (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    (hgp : Spec (Labels.label gpowL) GPow.Pre GPow.Post)
    (htm : Spec (Labels.label tmapL) ReduceMap.Pre ReduceMap.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have tail : ∀ s, AR k m s → Eventually (step1 Host.exe) (Ret m) s := fun s hR =>
    Eventually.bind (LeavesTail.rStep hp hmc hpre s hR) fun s1 h1 =>
      Eventually.bind (LeavesTail.cStep hp hpre s1 h1) fun s2 h2 => LeavesExit.exitStep hp hpre s2 h2
  exact Eventually.bind (LeavesEntry.entry hp hred hpre) fun st h => h.elim
    (fun hH => Eventually.bind (termLoop hp hpart hmbu hred hgp htm hpre hH) tail)
    (fun h => h.elim (tail st) (LeavesExit.exitStep hp hpre st))

end

end X86.Pilot.LeavesSpec
