/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.MultilinearArgs

  **Bridges to the argument predicates of `Shared/Repr/Multilinear.lean`** (`WFcommon.md`: every `Vec`-derived
  representation ships its bridge from `VecAtH`, empty case included).

  ## Main results

  * `KeptH.zero`: an empty range is kept.
  * `KeptH.of_block`: bytes inside a heap block in use the call does not own are kept (`OffFree`'s heap case).
  * `KeptH.of_stack`: bytes at or above the callee's `sp` (the caller's frame) are kept.
  * `KeptH.mono`, `SlotH.mono`: both survive more blocks protected and a lower `sp`.
  * `UsizeSliceH.of_usizeVecAtH`: a `Vec<usize>` in the heap gives its slice, a capacity-0 one included.
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Multilinear

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff

variable {env : EnvH} {live own : List Hole} {sp a : Word} {n : Nat}

theorem KeptH.zero : KeptH env live own sp a 0 := fun _ h₁ h₂ => absurd h₂ (by omega)

/-- **Bytes inside a heap block in use, not owned by the call, are kept.** -/
theorem KeptH.of_block {b : Hole} (hb : b ∈ live) (hbo : b ∉ own) (hlo : b.addr ≤ a.toNat)
    (hhi : a.toNat + n ≤ b.stop) (hbot : env.alloc.bottom ≤ b.addr) (htop : b.stop ≤ env.alloc.top) :
    KeptH env live own sp a n := by
  intro x hx₁ hx₂ hw
  have hl := env.layout
  obtain ⟨-, -, ho, -⟩ := env.alloc_ok
  have hstop : b.stop = b.addr + b.size := rfl
  rcases hw with h | h | h | ⟨-, -, hp⟩
  · omega
  · exact h
  · omega
  · exact hp ⟨b, hb, hbo, by unfold Hole.Mem; omega⟩

/-- **Bytes at or above the callee's `sp` are kept**: the caller's frame, above the stack limit. -/
theorem KeptH.of_stack (hsl : env.stackLimit.toNat ≤ sp.toNat) (ha : sp.toNat ≤ a.toNat) :
    KeptH env live own sp a n := by
  intro x hx₁ _ hw
  have hl := env.layout
  obtain ⟨-, -, -, hs, -⟩ := env.alloc_ok
  rcases hw with h | h | h | ⟨-, h, -⟩
  · omega
  · exact h
  · omega
  · omega

/-- **`KeptH` survives more blocks protected and a lower `sp`**: every block protected at `(live, own)` is at
`(live', own')`, and the callee's stack `[stackLimit, sp')` lies inside `[stackLimit, sp)`. -/
theorem KeptH.mono {live' own' : List Hole} {sp' : Word} (h : KeptH env live own sp a n)
    (hl : ∀ b ∈ live, b ∉ own → b ∈ live' ∧ b ∉ own') (hsp : sp'.toNat ≤ sp.toNat) :
    KeptH env live' own' sp' a n := by
  intro x hx₁ hx₂ hw
  refine h x hx₁ hx₂ ?_
  rcases hw with h | h | h | ⟨h₁, h₂, hp⟩
  · exact .inl ⟨h.1, by omega⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h₁, h₂, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, (hl b hb hbo).1, (hl b hb hbo).2, hm⟩⟩))

/-- **`SlotH` survives more blocks protected and a lower `sp`**, as `KeptH.mono`. -/
theorem SlotH.mono {live' own' : List Hole} {sp' : Word} (h : SlotH live own sp a n)
    (hl : ∀ b ∈ live, b ∉ own → b ∈ live' ∧ b ∉ own') (hsp : sp'.toNat ≤ sp.toNat) : SlotH live' own' sp' a n := by
  obtain ⟨h₁, h₂, h₃ | ⟨b, hb, hbo, hlo, hhi⟩⟩ := h
  · exact ⟨h₁, h₂, .inl ⟨by omega, h₃.2⟩⟩
  · exact ⟨h₁, h₂, .inr ⟨b, (hl b hb hbo).1, (hl b hb hbo).2, hlo, hhi⟩⟩

/-- **A `Vec<usize>` in the heap gives its slice**: from the header at `a`, the pointer and length words; an empty
`Vec` (capacity 0, dangling pointer) gives the empty slice. -/
theorem UsizeSliceH.of_usizeVecAtH {M : MachineState} {top : Word} {ns : List Nat} {bs : List Hole}
    (hv : UsizeVecAtH M a ns bs)
    (hheap : ∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0)
    (hwin : 0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000) :
    UsizeSliceH env top (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len)) ns M := by
  obtain ⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, -, hend, hbuf, hebs, hel, hbs⟩ := hv
  have hlay := env.layout
  rw [hptr, hlen]
  have hu : usizeBytes = 8 := rfl
  simp only [hu] at hend hbuf hel ⊢
  refine ⟨rfl, by nlinarith, fun k hk => (hel k hk (by rw [hebs]; exact hk)).1, ?_⟩
  rcases Nat.eq_zero_or_pos ns.length with h0 | hpos
  · exact .inl (List.length_eq_zero_iff.1 h0)
  refine .inr ?_
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs'⟩
  · omega
  obtain ⟨hb1, hb2, hb3⟩ := hheap b (by rw [hbs]; simp)
  have hsz : 8 * cap ≤ b.size := by
    rw [hbs']; unfold alignSize
    exact (le_max_left _ _).trans (le_alignUp _ 8 (by norm_num))
  refine ⟨by rw [← hba]; exact hb3, inWindow_iff.2 (.inl ⟨by omega, by rw [hu]; omega⟩), .inl (by rw [hu]; omega)⟩

/-- info: 'Rv64mc.ProofF.Shared.KeptH.of_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KeptH.of_block

/--
info: 'Rv64mc.ProofF.Shared.UsizeSliceH.of_usizeVecAtH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UsizeSliceH.of_usizeVecAtH

/-- info: 'Rv64mc.ProofF.Shared.KeptH.of_stack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms KeptH.of_stack

/-- info: 'Rv64mc.ProofF.Shared.KeptH.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms KeptH.mono

/-- info: 'Rv64mc.ProofF.Shared.SlotH.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SlotH.mono

end Rv64mc.ProofF.Shared
