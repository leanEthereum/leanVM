module

public import X86.Cfg.SpecWLiftA
public import X86.Cfg.SpecWLiftB
public import X86.Cfg.SpecWLiftC

/-!
# `Terms::lift`'s pool task, every step's writes confined: the loops and the contract

The pilot's loops and `spec` over `wstep (Wt m)`: `SpecW` with `Wt` the `Post`'s frame.
-/

namespace X86.Pilot.LiftSpec

open X86.Sym X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo X86.Pilot.LiftSteps1
  X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1d X86.Pilot.LiftSteps1e X86.Pilot.LiftSteps2
  X86.Pilot.LiftSteps2b X86.Pilot.LiftSteps2c X86.Pilot.LiftSteps2d X86.Pilot.LiftSteps2e X86.Pilot.LiftSteps2f

@[expose] public section

section
variable [XHost]

/-- `fold_row`'s bytes: from byte `b` to the `out` update. -/
theorem bytesW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h i done j b : Nat}
    (st : MachineState) (hA : AtB k m h i done j b st) : Eventually (wstep (Wt m)) (AtO k m h i done j) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := AtO k m h i done j) (fun n st => ∃ b, n = rowsN m i - b ∧ AtB k m h i done j b st)
    (fun _ st ⟨b, hn, hA⟩ => Eventually.monoW (bStepW hp hpre st hA) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hA.bl; have := h'.bl; omega, b + 1, rfl, h'⟩) .inl)
    ⟨b, rfl, hA⟩

/-- A run's elements: from element `j` to the next run, the next ring or the copy-out. -/
theorem elemsW {k : Nat} (hp : Placed code k) (hfm : SpecW (Labels.label mulL) FieldMul.Pre FieldMul.Wt FieldMul.Post)
    {m : MachineData} (hpre : Pre m) {h i done j : Nat} (st : MachineState) (hJ : AtJ k m h i done j st) :
    Eventually (wstep (Wt m)) (fun st' => AtD k m h i (done + runN m h i done) st' ∨ AtR k m h (i + 1) st' ∨
      AtE k m h st') st :=
  Sym.loop (fun n st => ∃ j, n = runN m h i done - j ∧ AtJ k m h i done j st)
    (fun _ st ⟨j, hn, hJ⟩ => Eventually.bindW (iStepW hp hfm hpre st hJ) fun st1 h1 =>
      Eventually.bindW (i2StepW hp hpre st1 h1) fun st2 h2 =>
        Eventually.bindW (h2.elim (fun h2 => bytesW hp hpre st2 h2) fun h2 => .done _ h2) fun st3 h3 =>
          Eventually.monoW (oStepW hp hpre st3 h3) fun st4 h4 => by
            rcases h4 with h4 | h4
            · exact .inr ⟨_, by have := hJ.jw.jl; have := h4.jw.jl; omega, j + 1, rfl, h4⟩
            · exact .inl h4)
    ⟨j, rfl, hJ⟩

/-- A part's runs: from the run at `done` to the next ring or the copy-out. -/
theorem runsW {k : Nat} (hp : Placed code k) (hfm : SpecW (Labels.label mulL) FieldMul.Pre FieldMul.Wt FieldMul.Post)
    {m : MachineData} (hpre : Pre m) {h i done : Nat} (st : MachineState) (hD : AtD k m h i done st) :
    Eventually (wstep (Wt m)) (fun st' => AtR k m h (i + 1) st' ∨ AtE k m h st') st :=
  Sym.loop (fun n st => ∃ done, n = lenN m h i - done ∧ AtD k m h i done st)
    (fun _ st ⟨done, hn, hD⟩ => Eventually.bindW (dStepW hp hpre st hD) fun st1 h1 =>
      Eventually.monoW (elemsW hp hfm hpre st1 h1) fun st2 h2 => by
        rcases h2 with h2 | h2
        · have := run_pos (hpre.loNZ i hD.rf.lt) hD.dl
          exact .inr ⟨_, by have := hD.dl; have := h2.dl; omega, _, rfl, h2⟩
        · exact .inl h2)
    ⟨done, rfl, hD⟩

/-- The rings: from ring `i`'s head to the copy-out. -/
theorem ringsW {k : Nat} (hp : Placed code k) (hfm : SpecW (Labels.label mulL) FieldMul.Pre FieldMul.Wt FieldMul.Post)
    {m : MachineData} (hpre : Pre m) {h i : Nat} (st : MachineState) (hR : AtR k m h i st) :
    Eventually (wstep (Wt m)) (AtE k m h) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := AtE k m h) (fun n st => ∃ i, n = ringsN m - i ∧ AtR k m h i st)
    (fun _ st ⟨i, hn, hR⟩ => Eventually.bindW (rStepW hp hpre st hR) fun st1 h1 => by
      have hl := hR.lt
      rcases h1 with h1 | h1 | h1
      · exact .done _ (.inr ⟨_, by have := h1.lt; omega, i + 1, rfl, h1⟩)
      · exact .done _ (.inl h1)
      · exact Eventually.monoW (runsW hp hfm hpre st1 h1) fun st2 h2 =>
          h2.elim (fun h2 => .inr ⟨_, by have := h2.lt; omega, i + 1, rfl, h2⟩) .inl)
    ⟨i, rfl, hR⟩

/-- A pattern's vector turns: from turn `t` to the next pattern or the rings. -/
theorem turnsW {k : Nat} (hp : Placed code k)
  (hmu : SpecW (Labels.label mulUL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) {m : MachineData} (hpre : Pre m)
      {h p t : Nat}
    (st : MachineState) (hV : AtV k m h p t st) :
    Eventually (wstep (Wt m)) (fun st' => AtP k m h (p + 1) st' ∨ AtR0 k m h st') st :=
  Sym.loop (fun n st => ∃ t, n = 8 - t ∧ AtV k m h p t st)
    (fun _ st ⟨t, hn, hV⟩ => Eventually.bindW (vStepW hp hmu hpre st hV) fun st1 h1 =>
      Eventually.bindW (v2StepW hp hred hpre st1 h1) fun st2 h2 =>
        Eventually.monoW (v3StepW hp hpre st2 h2) fun st3 h3 => by
          rcases h3 with h3 | h3
          · exact .inr ⟨_, by have := hV.kl; have := h3.kl; omega, t + 1, rfl, h3⟩
          · exact .inl h3)
    ⟨t, rfl, hV⟩

/-- A pattern's claims: from claim `r` to the `g` test. -/
theorem claimsW {k : Nat} (hp : Placed code k) (hfm : SpecW (Labels.label mulL) FieldMul.Pre FieldMul.Wt FieldMul.Post)
    {m : MachineData} (hpre : Pre m) {h p r : Nat} (st : MachineState) (hC : AtC k m h p r st) :
    Eventually (wstep (Wt m)) (AtG k m h p) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := AtG k m h p) (fun n st => ∃ r, n = pcN m p - r ∧ AtC k m h p r st)
    (fun _ st ⟨r, hn, hC⟩ => Eventually.bindW (cStepW hp hfm hpre st hC) fun st1 h1 => by
      have hl := hC.rl
      rcases h1 with h1 | h1 | h1
      · exact .done _ (.inr ⟨_, by have := h1.rl; omega, r + 1, rfl, h1⟩)
      · exact .done _ (.inl h1)
      · exact Eventually.monoW (fStepW hp hpre st1 h1) fun st2 h2 =>
          h2.elim (fun h2 => .inr ⟨_, by have := h2.rl; omega, r + 1, rfl, h2⟩) .inl)
    ⟨r, rfl, hC⟩

/-- The patterns: from pattern `p`'s head to the rings. -/
theorem patternsW {k : Nat} (hp : Placed code k)
  (hfm : SpecW (Labels.label mulL) FieldMul.Pre FieldMul.Wt FieldMul.Post)
    (hmu : SpecW (Labels.label mulUL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) {m : MachineData} (hpre : Pre m)
      {h p : Nat}
    (st : MachineState) (hP : AtP k m h p st) : Eventually (wstep (Wt m)) (AtR0 k m h) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := AtR0 k m h) (fun n st => ∃ p, n = patsN m - p ∧ AtP k m h p st)
    (fun n st ⟨p, hn, hP⟩ => by
      have hl := hP.lt
      refine Eventually.bindW (pStepW hp hpre st hP) fun st1 h1 => ?_
      refine Eventually.bindW (h1.elim (fun h1 => claimsW hp hfm hpre st1 h1) fun h1 => .done _ h1) fun st2 h2 => ?_
      refine Eventually.bindW (gtStepW hp hpre st2 h2) fun st3 h3 => ?_
      have next : ∀ st4, (AtP k m h (p + 1) st4 ∨ AtR0 k m h st4) →
          Eventually (wstep (Wt m)) (fun s' => AtR0 k m h s' ∨ ∃ n' < n, ∃ p, n' = patsN m - p ∧
            AtP k m h p s') st4 := fun st4 h4 =>
        .done _ (h4.elim (fun h4 => .inr ⟨_, by have := h4.lt; omega, p + 1, rfl, h4⟩) .inl)
      rcases h3 with h3 | h3
      · exact Eventually.bindW (turnsW hp hmu hred hpre st3 h3) next
      · exact next st3 h3)
    ⟨p, rfl, hP⟩

/-- **One block**: from its head to the next block's or the exit. -/
theorem blockW {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    (hfm : SpecW (Labels.label mulL) FieldMul.Pre FieldMul.Wt FieldMul.Post)
    (hmu : SpecW (Labels.label mulUL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) {m : MachineData} (hpre : Pre m)
      {h : Nat}
    (st : MachineState) (hH : AtH k m h st) :
    Eventually (wstep (Wt m)) (fun st' => AtH k m (h + 1) st' ∨ EX k m st') st := by
  refine Eventually.bindW (memsetStepW hp hms hpre st hH) fun st1 h1 => ?_
  refine Eventually.bindW (zStepW hp hpre st1 h1) fun st2 h2 => ?_
  refine Eventually.bindW (h2.elim (fun h2 => patternsW hp hfm hmu hred hpre st2 h2) fun h2 => .done _ h2)
    fun st3 h3 => ?_
  refine Eventually.bindW (r0StepW hp hpre st3 h3) fun st4 h4 => ?_
  refine Eventually.bindW (h4.elim (fun h4 => ringsW hp hfm hpre st4 h4) fun h4 => .done _ h4) fun st5 h5 => ?_
  refine Eventually.bindW (f1StepW hp hmc hpre st5 h5) fun st6 h6 => ?_
  refine Eventually.bindW (f2StepW hp hmc hpre st6 h6) fun st7 h7 => ?_
  exact f3StepW hp hpre st7 h7

/-- **The contract**: placed anywhere, the task stores each block's 64 elements of `lift`, given `memset`,
`memcpy`, `field::mul`, `mul_unreduced` and `Acc8::reduce`. -/
theorem specW {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    (hfm : SpecW (Labels.label mulL) FieldMul.Pre FieldMul.Wt FieldMul.Post)
    (hmu : SpecW (Labels.label mulUL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  have hblocks : ∀ {n : Nat} {st : MachineState}, (∃ h, n = eOf m - h ∧ AtH k m h st) →
      Eventually (wstep (Wt m)) (EX k m) st :=
    Sym.loop (tr := wstep (Wt m)) (Q := EX k m) (fun n st => ∃ h, n = eOf m - h ∧ AtH k m h st)
      (fun _ st ⟨h, hn, hH⟩ => Eventually.monoW (blockW hp hms hmc hfm hmu hred hpre st hH) fun st' h' =>
        h'.elim (fun h' => .inr ⟨_, by have := hH.blk.lt; have := h'.blk.lt; omega, h + 1, rfl, h'⟩) .inl)
  refine Eventually.bindW (entryW hp hpre) fun st h => ?_
  refine Eventually.bindW (h.elim (fun h => hblocks ⟨_, rfl, h⟩) fun h => .done _ h) fun st' h' => ?_
  exact exitStepW hp hpre st' h'

end

end

end X86.Pilot.LiftSpec
