module

public import X86.Pilot.InduceBasisSteps

/-!
# Pilot: `induce_basis`' pool task, its contract

The tasks loop (`H30`, over `e - i`), each task's chunks loop (`C61`, over `oL - 8 kk`) and each chunk's tables loop
(`H85`, over `tN - t`), joined by the steps of `InduceBasisTask` and `InduceBasisSteps` and the callees' contracts:
`field::axpy`, `F128x8::mul_base_unreduced` with its frame, `Acc8::reduce`.
-/

namespace X86.Pilot.InduceBasisSpec

open X86.Sym X86.Pilot.InduceBasisTask

@[expose] public section

section
variable [Host]

/-- **The tables loop**: from table `t`'s head, every table's product summed, to `reduce`. -/
theorem tables {k : Nat} (hp : Placed X86.Code.F.New_call_25.code k)
    (hmul : Spec (Labels.label mulL) MulBaseUnreduced.Pre MbuFrame.PostS) {m : MachineData} (hpre : Pre m)
    {i kk t : Nat} (st : MachineState) (hH : H85 k m i kk t st) : Eventually (step1 Host.exe) (E144 k m i kk) st :=
  Sym.loop (Q := E144 k m i kk) (fun n st => ∃ t, H85 k m i kk t st ∧ n = tN m - t)
    (fun _ st ⟨t, hH, hn⟩ => Eventually.bind (mstep hp hmul hpre st hH) fun st1 hR =>
      Eventually.mono (tturn hp hpre st1 hR) fun _ h => h.elim .inl fun h' =>
        .inr ⟨tN m - (t + 1), by have := hH.tlt; omega, t + 1, h', rfl⟩) ⟨t, hH, rfl⟩

/-- **The chunks loop**: from chunk `kk`'s head, every chunk updated, to the next task or past the range. -/
theorem chunks {k : Nat} (hp : Placed X86.Code.F.New_call_25.code k)
    (hmul : Spec (Labels.label mulL) MulBaseUnreduced.Pre MbuFrame.PostS)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) {m : MachineData} (hpre : Pre m) {i kk : Nat}
    (st : MachineState) (hC : C61 k m i kk st) :
    Eventually (step1 Host.exe) (fun st => H30 k m (i + 1) st ∨ EX k m st) st := by
  refine Sym.loop (Q := fun st => H30 k m (i + 1) st ∨ EX k m st)
    (fun n st => ∃ kk, C61 k m i kk st ∧ n = oL m i - 8 * kk) (fun n st hI => ?_) ⟨kk, hC, rfl⟩
  obtain ⟨kk, hC, hn⟩ := hI
  have after : ∀ st1, E144 k m i kk st1 → Eventually (step1 Host.exe) (fun s => (H30 k m (i + 1) s ∨ EX k m s) ∨
      ∃ n' < n, ∃ kk', C61 k m i kk' s ∧ n' = oL m i - 8 * kk') st1 := fun st1 hE =>
    Eventually.bind (zstep hp hred hpre st1 hE) fun st2 ⟨hZ, h13⟩ =>
      Eventually.mono (rstep hp hpre st2 hZ h13) fun _ h => h.elim
        (fun hC' => .inr ⟨oL m i - 8 * (kk + 1), by have := hC.lt; have := hC'.lt; omega, kk + 1, hC', rfl⟩) .inl
  exact Eventually.bind (chead hp hpre st hC) fun st1 h => h.elim (after st1) fun hH =>
    Eventually.bind (tables hp hmul hpre st1 hH) after

/-- **The contract**: placed anywhere, the task leaves each element of its chunks `axpy`'s value plus the reduced sum
of the tables' products. -/
theorem spec {k : Nat} (hp : Placed X86.Code.F.New_call_25.code k)
    (hax : Spec (Labels.label axpyL) FieldAxpy.Pre FieldAxpy.Post)
    (hmul : Spec (Labels.label mulL) MulBaseUnreduced.Pre MbuFrame.PostS)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => h.elim (fun hH => ?_) fun hX => exit hp hpre st hX
  refine Sym.loop (Q := Ret m) (fun n st => ∃ i, H30 k m i st ∧ n = eOf m - i) (fun n st hI => ?_) ⟨_, hH, rfl⟩
  obtain ⟨i, hH, hn⟩ := hI
  have hlt := hH.tk.lt
  exact Eventually.bind (thead hp hax hpre st hH) fun st1 hA => Eventually.bind (a58 hp hpre st1 hA) fun st2 hC =>
    Eventually.bind (chunks hp hmul hred hpre st2 hC) fun st3 h => h.elim
      (fun hH' => .done _ (.inr ⟨eOf m - (i + 1), by omega, i + 1, hH', rfl⟩))
      fun hX => Eventually.mono (exit hp hpre st3 hX) fun _ h => .inl h

end

end

end X86.Pilot.InduceBasisSpec
