module

public import X86.Auto.DedupByP2c
public meta import X86.Auto.DedupByWalks

/-!
# `Vec<usize>::dedup_by_key` (`Dedup_by_afb84cc7`): the contract

The entry, then phase one's heads (`Q1`: the measure `2 len - w + 1`), then phase two's (`Q2`: `len - R`), each head's
byte loop by `At2H.upLoop` on its counter.
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Code.F.Dedup_by_afb84cc7

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

theorem phase1 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 24 [] c1 (Inv1 m) g st) : Eventually (stepX) (Q1 k m (iN g)) st := by
  obtain ⟨g2, hA2, e2⟩ := carveA hpre hA
  refine (stepB hp hpre hA2).bind fun _ ⟨g3, hA3, e3⟩ => ?_
  rw [← e2, ← e3]
  exact At2H.upLoop (κ := iN) (f := fun g => (g 40).toNat) (N := 64) (Q1 k m) (fun _ _ h => h.2.2.2.1)
    (fun _ _ => byte1 hp hpre) hA3

theorem phase2 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 24 [] c4 (Inv4 m) g st) : Eventually (stepX) (Q2 k m (iR g)) st := by
  obtain ⟨g5, hA5, e5⟩ := carve5 hpre hA
  refine (step5 hp hpre hA5).bind fun _ ⟨g6, hA6, e6⟩ => (At2H.upLoop (κ := iR) (f := fun g => (g 41).toNat)
    (N := 64) (fun R st => Q2 k m R st ∨ ∃ g', At2H k m 24 [] c7 (Inv7 m) g' st ∧ iR g' = R) (fun _ _ h => h.2.2.2.2.1)
    (fun _ _ => byte2 hp hpre) hA6).bind fun _ h => ?_
  rw [← e5, ← e6]
  rcases h with q | ⟨g7, hA7, e7⟩
  · exact .done _ q
  · obtain ⟨g8, hA8, e8⟩ := carve8 hpre hA7
    rw [← e7, ← e8]
    exact step8 hp hpre hA8

/-- **`dedup_by_key`'s contract.** -/
theorem spec (hp : Placed code k) : Spec (Host.addrOf k) PreV PostV := fun m hpre =>
  (entry hp hpre).bind fun _ h => h.elim (fun r => .done _ r) fun ⟨g, hA⟩ =>
    Sym.loop (Q := Ret m) (fun n st => (∃ g, n = 2 * vlen m + 1 - iN g ∧ At2H k m 24 [] c1 (Inv1 m) g st) ∨
      ∃ g, n = vlen m - iR g ∧ At2H k m 24 [] c4 (Inv4 m) g st)
      (fun _ _ h => h.elim
        (fun ⟨g, hn, hA⟩ => (phase1 hp hpre hA).mono fun _ q => q.elim .inl fun q => .inr (q.elim
          (fun ⟨g', hB, e⟩ => ⟨_, by have := hA.p.2.2.2; have := hB.p.2.2.2; omega, .inr ⟨g', rfl, hB⟩⟩)
          fun ⟨g', hB, e⟩ => ⟨_, by have := hA.p.2.2.2; have := hB.p.2.2.2; omega, .inl ⟨g', rfl, hB⟩⟩))
        fun ⟨g, hn, hA⟩ => (phase2 hp hpre hA).mono fun _ q => q.elim .inl fun ⟨g', hB, e⟩ =>
          .inr ⟨_, by have := hA.p.2.2.2; have := hB.p.2.2.2; omega, .inr ⟨g', rfl, hB⟩⟩)
      (.inl ⟨g, rfl, hA⟩)

end

end

end X86.Auto.DedupBy
