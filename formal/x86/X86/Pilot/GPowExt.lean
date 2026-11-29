module

public import X86.Pilot.GPowExtTurn

/-!
# Pilot: `cpu::hints::GPow::extend`

The entry walk (`entry`): the short returns, or `spec_extend_with`'s call and the loop's head at the old length
(`sewCall`); the loop by `turn` until `upto` (`loop`). The contract takes `spec_extend_with`'s
(`SpecExtendWith2`) and `get_or_insert`'s with a nonnull table (`GetOrInsert.PostNz`).
-/

namespace X86.Pilot.GPowX

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Cfg X86.Code.F.Extend_2
  X86.Pilot.GPowExtWalks

@[expose] public section

section
variable [AllocModel] [Host]

/-- **The loop**: from the head at any turn, the return. -/
theorem loop {k : Nat} (hp : Placed code k)
    (hgoi : Spec (Labels.label goiL) GetOrInsert.Pre GetOrInsert.PostNz) {m : MachineData} (hpre : Pre m) {K : Nat}
    {st : MachineState} (hA : At23 k m K st) : Eventually (step1 Host.exe) (Ret m) st :=
  Sym.loop (fun f st => ∃ K, f = upOf m + 1 - K ∧ At23 k m K st)
    (fun f st ⟨K, hf, hA⟩ => X86.Eventually.mono (turn hp hgoi hpre hA) fun st' h => by
      rcases h with h | h
      · exact .inr ⟨upOf m + 1 - (K + 1), by have := hA.hi; omega, K + 1, rfl, h⟩
      · exact .inl h) ⟨K, rfl, hA⟩

/-- **The contract**: placed anywhere, `extend` grows the powers to `upto` and the coarse map with them. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label sewL) SpecExtendWith2.Pre SpecExtendWith2.Post)
    (hgoi : Spec (Labels.label goiL) GetOrInsert.Pre GetOrInsert.PostNz) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  exact entry hp hpre (fun st h => ⟨h.1, h.2.1, h.2.2⟩) fun st1 hm1 hpc1 hle =>
    X86.Eventually.bind (sewCall hp hse hpre hm1 hpc1 hle) fun st2 hA =>
      X86.Eventually.mono (loop hp hgoi hpre hA) fun st3 h => ⟨h.1, h.2.1, h.2.2⟩

end

end

end X86.Pilot.GPowX
