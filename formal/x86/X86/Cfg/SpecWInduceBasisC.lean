module

public import X86.Cfg.SpecWInduceBasisA
public import X86.Cfg.SpecWInduceBasisB

/-!
# `induce_basis`' pool task, every step's writes confined: the loops and the contract

The pilot's `tables`, `chunks`, `spec` over `wstep (Wt m)`: `SpecW` with `Wt m = Wr m (eOf m)`, `Post`'s frame.
-/

namespace X86.Pilot.InduceBasisSpec

open X86.Sym X86.Pilot.InduceBasisTask

@[expose] public section

section
variable [XHostV]

/-- **The tables loop**: from table `t`'s head, every table's product summed, to `reduce`. -/
theorem tablesW {k : Nat} (hp : Placed X86.Code.F.New_call_def13893.code k)
    (hmul : SpecW (Labels.label mulL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS) {m : MachineData} (hpre : Pre m)
    {i kk t : Nat} (st : MachineState) (hH : H85 k m i kk t st) : Eventually (wstep (Wt m)) (E144 k m i kk) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := E144 k m i kk) (fun n st => ∃ t, H85 k m i kk t st ∧ n = tN m - t)
    (fun _ st ⟨t, hH, hn⟩ => Eventually.bindW (mstepW hp hmul hpre st hH) fun st1 hR =>
      Eventually.monoW (tturnW hp hpre st1 hR) fun _ h => h.elim .inl fun h' =>
        .inr ⟨tN m - (t + 1), by have := hH.tlt; omega, t + 1, h', rfl⟩) ⟨t, hH, rfl⟩

/-- **The chunks loop**: from chunk `kk`'s head, every chunk updated, to the next task or past the range. -/
theorem chunksW {k : Nat} (hp : Placed X86.Code.F.New_call_def13893.code k)
    (hmul : SpecW (Labels.label mulL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) {m : MachineData} (hpre : Pre m)
      {i kk : Nat}
    (st : MachineState) (hC : C61 k m i kk st) :
    Eventually (wstep (Wt m)) (fun st => H30 k m (i + 1) st ∨ EX k m st) st := by
  refine Sym.loop (tr := wstep (Wt m)) (Q := fun st => H30 k m (i + 1) st ∨ EX k m st)
    (fun n st => ∃ kk, C61 k m i kk st ∧ n = oL m i - 8 * kk) (fun n st hI => ?_) ⟨kk, hC, rfl⟩
  obtain ⟨kk, hC, hn⟩ := hI
  have after : ∀ st1, E144 k m i kk st1 → Eventually (wstep (Wt m)) (fun s => (H30 k m (i + 1) s ∨ EX k m s) ∨
      ∃ n' < n, ∃ kk', C61 k m i kk' s ∧ n' = oL m i - 8 * kk') st1 := fun st1 hE =>
    Eventually.bindW (zstepW hp hred hpre st1 hE) fun st2 ⟨hZ, h13⟩ =>
      Eventually.monoW (rstepW hp hpre st2 hZ h13) fun _ h => h.elim
        (fun hC' => .inr ⟨oL m i - 8 * (kk + 1), by have := hC.lt; have := hC'.lt; omega, kk + 1, hC', rfl⟩) .inl
  exact Eventually.bindW (cheadW hp hpre st hC) fun st1 h => h.elim (after st1) fun hH =>
    Eventually.bindW (tablesW hp hmul hpre st1 hH) after

/-- **The contract**: placed anywhere, the task leaves each element of its chunks `axpy`'s value plus the reduced sum
of the tables' products. -/
theorem specW {k : Nat} (hp : Placed X86.Code.F.New_call_def13893.code k)
    (hax : SpecW (Labels.label axpyL) FieldAxpy.Pre FieldAxpy.Wt FieldAxpy.Post)
    (hmul : SpecW (Labels.label mulL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hpre) fun st h => h.elim (fun hH => ?_) fun hX => exitW hp hpre st hX
  refine Sym.loop (tr := wstep (Wt m)) (Q := Ret m) (fun n st => ∃ i, H30 k m i st ∧ n = eOf m - i) (fun n st hI => ?_)
    ⟨_, hH, rfl⟩
  obtain ⟨i, hH, hn⟩ := hI
  have hlt := hH.tk.lt
  exact Eventually.bindW (theadW hp hax hpre st hH) fun st1 hA => Eventually.bindW (a58W hp hpre st1 hA) fun st2 hC =>
    Eventually.bindW (chunksW hp hmul hred hpre st2 hC) fun st3 h => h.elim
      (fun hH' => .done _ (.inr ⟨eOf m - (i + 1), by omega, i + 1, hH', rfl⟩))
      fun hX => Eventually.monoW (exitW hp hpre st3 hX) fun _ h => .inl h

end

end

end X86.Pilot.InduceBasisSpec
