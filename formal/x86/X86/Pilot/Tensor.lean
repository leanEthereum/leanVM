module

public import X86.Pilot.TensorTurn

/-!
# Pilot: `whir_induce::tensor`

`tensor(s)` (`crates/stable_prover/pcs/src/whir_induce.rs`): the outer loop over `s` (`outer`), each turn the head,
the growth when the capacity is short, the copy and the multiply loop; the contract `spec` (`TensorDefs.Pre`,
`Post`), from `malloc`'s, `grow_amortized`'s and `memcpy`'s.
-/

namespace X86.Pilot.Tensor

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel
open X86.Code.F.Whir_induce_tensor
open X86.Pilot.GrowAmortized (PreNN PostNN)

@[expose] public section

section
variable [AllocModel] [Host]

/-- **An outer turn**: from the head with `i` elements taken to the head with `i + 1`, or the return. -/
theorem outer {k : Nat} (hp : Placed code k) (hga : Spec (Labels.label gaL) PreNN PostNN)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (hpre : Pre m) {i : Nat}
    {p : BitVec 64} {c : Nat} {st : MachineState} (hH : Hd k m i p c st) :
    Eventually (step1 Host.exe) (fun s => Ret m s ∨ ∃ p' c', Hd k m (i + 1) p' c' s) st := by
  have hcpy : ∀ s2 p2 c2, AtCpy k m i p2 c2 s2 →
      Eventually (step1 Host.exe) (fun s => Ret m s ∨ ∃ p' c', Hd k m (i + 1) p' c' s) s2 := fun s2 p2 c2 hA =>
    Eventually.bind (cpyCall hp hmc hpre hA) fun s3 h3 => Eventually.bind (cpyBack hp hpre h3) fun s4 h4 =>
      Sym.loop (Q := fun s => Ret m s ∨ ∃ p' c', Hd k m (i + 1) p' c' s)
        (fun n s => ∃ j, n = 2 ^ i - j ∧ In k m i p2 c2 j s)
        (fun _ s ⟨j, hn, hI⟩ => Eventually.mono (turn hp hpre hI) fun s' h => by
          rcases h with h | h | h
          · exact .inr ⟨2 ^ i - (j + 1), by have := hI.lt; omega, j + 1, rfl, h⟩
          · exact .inl (.inr ⟨_, _, h⟩)
          · exact .inl (.inl h)) ⟨0, rfl, h4⟩
  refine Eventually.bind (head hp hpre hH) fun s1 h1 => ?_
  rcases h1 with hG | hA
  · exact Eventually.bind (growCall hga hpre hG) fun s2 ⟨p2, c2, h2⟩ =>
      Eventually.bind (growBack hp hpre h2) fun s3 h3 => hcpy s3 p2 c2 h3
  · exact hcpy s1 p c hA

/-- **The contract**: placed anywhere, `tensor(s)` writes `out` the vector `t` with `t[j]` the product of the `s[k]`
for the set bits `k` of `j`, as the Rust computes it (`tens`). -/
theorem spec {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    (hga : Spec (Labels.label gaL) PreNN PostNN) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hmal hpre) fun st h => ?_
  rcases h with hR | ⟨p, c, hH⟩
  · exact .done _ hR
  · exact Sym.loop (Q := Ret m) (fun n s => ∃ i p c, n = nOf m - i ∧ Hd k m i p c s)
      (fun _ s ⟨i, p, c, hn, hH⟩ => Eventually.mono (outer hp hga hmc hpre hH) fun s' h => by
        rcases h with h | ⟨p', c', h⟩
        · exact .inl h
        · exact .inr ⟨nOf m - (i + 1), by have := hH.core.lt; omega, i + 1, p', c', rfl, h⟩) ⟨0, p, c, rfl, hH⟩

end

end

end X86.Pilot.Tensor
