module

public import X86.Pilot.HashManyEnd3
public import X86.Pilot.HashManyPart2
public import X86.Pilot.HashManyPad3

/-!
# Pilot: `keccak256::lanes::hash_many_from_state_uninit`

The contract (`HashManyModel`): digest `i` Keccak-256 from `state` over input `i`. The setup (`entryE`, `entryP`), the
groups of four (`group`: `memset`, the broadcast and `memcpy`, the whole blocks through `permute::<Avx2>`, the tail's
words and partial words, the padding and the last permutation, the scatter), the remaining inputs one at a time through
`hash_from_state` (`rest`), the epilogue.
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Code.F.Lanes_hash_many_from_state_uninit

@[expose] public section

section
variable [Host]

/-- **A group of four inputs**: from its head to the next group's head or past the groups. -/
theorem group {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post) {m : MachineData} (hpre : Pre m) {g : Nat}
    (st : MachineState) (hH : H72 k m g st) :
    Eventually (step1 Host.exe) (fun st' => H72 k m (g + 1) st' ∨ R304 k m st') st := by
  refine Eventually.bind (gHead hp hms hpre st hH) fun st1 h1 =>
    Eventually.bind (bcast hp hmc hpre st1 h1) fun st2 h2 => ?_
  have hC : Eventually (step1 Host.exe) (C107 k m g) st2 := Eventually.bind (start hp hpre st2 h2) fun st3 h3 =>
    h3.elim (fun hK => blocks hp hpm hpre st3 hK) fun hC => .done _ hC
  exact Eventually.bind hC fun st3 hC => Eventually.bind (tail hp hmc hpre st3 hC) fun st4 hV =>
    Eventually.bind (vstep hp hpm hpre st4 hV) fun st5 hA => fstep hp hpre st5 hA

/-- **The groups**: from the first group's head, past the groups. -/
theorem groups {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post) {m : MachineData} (hpre : Pre m)
    (st : MachineState) (hH : H72 k m 0 st) : Eventually (step1 Host.exe) (R304 k m) st :=
  Sym.loop (Q := R304 k m) (fun j st => ∃ g, j = ngOf m - g ∧ H72 k m g st)
    (fun _ st ⟨g, hj, hH⟩ => Eventually.mono (group hp hms hmc hpm hpre st hH) fun st' h =>
      h.elim (fun hH' => .inr ⟨ngOf m - (g + 1), by have := hH.gc.lt; unfold ngOf at hj ⊢; omega, g + 1, rfl, hH'⟩)
        .inl)
    ⟨0, rfl, hH⟩

/-- **The remaining inputs**: from input `i`, each through `hash_from_state`, to the epilogue. -/
theorem rest {k : Nat} (hp : Placed code k) (hhf : Spec (Labels.label hfsL) HashFromState.Pre HashFromState.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hQ : Q324 k m i st) :
    Eventually (step1 Host.exe) (X356 k m) st :=
  Sym.loop (Q := X356 k m) (fun j st => ∃ i, j = nOf m - i ∧ Q324 k m i st)
    (fun _ st ⟨i, hj, hQ⟩ => Eventually.bind (qstep hp hhf hpre st hQ) fun st1 h1 =>
      Eventually.mono (q2step hp hpre st1 h1) fun st' h =>
        h.elim (fun hQ' => .inr ⟨nOf m - (i + 1), by have := hQ.lt; omega, i + 1, rfl, hQ'⟩) .inl)
    ⟨i, rfl, hQ⟩

/-- **The contract**: placed anywhere, `hash_many_from_state_uninit` writes digest `i`, Keccak-256 from `state` over
input `i`, for every `i < out.len() / 32`. -/
theorem spec {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post)
    (hhf : Spec (Labels.label hfsL) HashFromState.Pre HashFromState.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entryE hp hpre) fun st1 h1 => Eventually.bind (entryP hp hpre st1 h1) fun st2 h2 => ?_
  have hR : Eventually (step1 Host.exe) (R304 k m) st2 :=
    h2.elim (fun hH => groups hp hms hmc hpm hpre st2 hH) fun hR => .done _ hR
  refine Eventually.bind hR fun st3 hR => Eventually.bind (rstep hp hpre st3 hR) fun st4 h4 => ?_
  have hX : Eventually (step1 Host.exe) (X356 k m) st4 :=
    h4.elim (fun hX => .done _ hX) fun hQ => rest hp hhf hpre st4 hQ
  exact Eventually.bind hX fun st5 hX => xstep hp hpre st5 hX

end

end

end X86.Pilot.HashMany
