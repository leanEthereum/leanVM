module

public import X86.Auto.GrindFromHi
public import X86.Auto.GrindFromTail

/-!
# `grind_from` (`Grind_from_9406dc17`, `Sequential`, `from = 0`): the contract

The least passing nonce `n0` (`least`); the setup (`step0` to `step2`) and the choice of loop (`step3`); below ten
bits the batch loop (`step4`, `step5`; `Sym.loop` on `2 (n0 / 64 + 1 - b)`), else window 0 (`step6`, `step7`) and the
window loop (`step8` to `step10`; `Sym.loop` on `3 (n0 / 64 + 1 - w)`); then the tail (`step11` to `step13`).
-/

namespace X86.Auto.GrindFrom

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Grind_from_9406dc17
  X86.Pilot.ProverTr X86.Pilot.GrindN X86.Pilot.GFr

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The least passing nonce, below `2 ^ 64 - 1`. -/
theorem least (hpre : PreV m) : ∃ n0, N0 m n0 := by
  obtain ⟨n, h1, h2⟩ := hpre.ex
  obtain ⟨k0, hk1, hk2⟩ := exists_least (passes (tIn m) (bitsOf m)) n n (Nat.le_refl _) h2
  have hkn : k0 ≤ n := Nat.le_of_not_lt fun hc => hk2 n hc h2
  exact ⟨k0, ⟨Nat.zero_le _, by omega, hk1, fun j _ hj => hk2 j hj⟩, by omega⟩

/-- **`grind_from`'s contract.** -/
theorem spec (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hab : Spec (Labels.label X86.Code.F.Absorb_b294ecf2.sym) FsAbsorb.Pre FsAbsorb.Post)
    (hfn : Spec (Labels.label X86.Code.F.Lanes_first_nonce_b25aaf49.sym) FirstNonce.Pre FirstNonce.Post)
    (hff : Spec (Labels.label X86.Code.F.Find_first_c2cd4347.sym) FindFirst.PreV FindFirst.PostV)
    (hkf : Spec (Labels.label X86.Code.F.Keccak256_keccak_f_eceb2b89.sym) Permute.Pre Permute.Post) :
    Spec (Host.addrOf k) PreV PostV := fun m hpre => by
  obtain ⟨n0, hN⟩ := least hpre
  have tail : ∀ st, (∃ g, At2H k m 3488 [] c11 (I11 m n0) g st) → Eventually stepX (Ret m) st :=
    fun _ ⟨_, hA⟩ => (step11 hp hpre hab hA).bind fun _ ⟨_, hB⟩ => (step12 hp hpre hkf hB).bind fun _ ⟨_, hC⟩ =>
      step13 hp hpre hN hC
  have lo : ∀ st g, At2H k m 3488 [] c4 (I4 m n0) g st → Eventually stepX (Ret m) st := fun st g hA =>
    (Sym.loop (Q := fun st => ∃ g, At2H k m 3488 [] c11 (I11 m n0) g st)
      (fun n st => (∃ g, n = 2 * (n0 / 64 + 1 - bN g) + 1 ∧ At2H k m 3488 [] c4 (I4 m n0) g st) ∨
        ∃ g, n = 2 * (n0 / 64 + 1 - bN g) ∧ At2H k m 3488 [] c5 (I5 m n0) g st)
      (fun _ _ h => h.elim
        (fun ⟨g, hn, hA⟩ => (step4 hp hpre hN hfn hA).mono fun _ ⟨g', hB⟩ =>
          .inr ⟨_, by have := hB.p.2; have := hA.p.2.2; omega, .inr ⟨g', rfl, { hB with p := hB.p.1 }⟩⟩)
        fun ⟨g, hn, hA⟩ => (step5 hp hpre hN hA).mono fun _ q => q.elim
          (fun ⟨g', hB, e⟩ => .inr ⟨_, by have := hB.p.2.2; omega, .inl ⟨g', rfl, hB⟩⟩) .inl)
      (.inl ⟨g, rfl, hA⟩)).bind tail
  have hi : ∀ st g, At2H k m 3488 [] c8 (I8 m n0) g st → Eventually stepX (Ret m) st := fun st g hA =>
    (Sym.loop (Q := fun st => ∃ g, At2H k m 3488 [] c11 (I11 m n0) g st)
      (fun n st => (∃ g, n = 3 * (n0 / 64 + 1 - wN g) + 2 ∧ At2H k m 3488 [] c8 (I8 m n0) g st) ∨
        (∃ g, n = 3 * (n0 / 64 + 1 - wN g) + 1 ∧ At2H k m 3488 [] c9 (I9 m n0) g st) ∨
        ∃ g, n = 3 * (n0 / 64 + 1 - wN g) ∧ At2H k m 3488 [] c10 (I10 m n0) g st)
      (fun _ _ h => h.elim
        (fun ⟨g, hn, hA⟩ => (step8 hp hpre hN hff hA).mono fun _ ⟨g', hB⟩ =>
          .inr ⟨_, by have := hB.p.2; omega, .inr (.inl ⟨g', rfl, { hB with p := hB.p.1 }⟩)⟩)
        fun h => h.elim
          (fun ⟨g, hn, hA⟩ => (step9 hp hpre hN hfn hA).mono fun _ q => q.elim
            (fun ⟨g', hB, e⟩ => .inr ⟨_, by
              have := hB.p.2
              have h4 : 4 ≤ Wb m := (win_tab ⟨_, hpre.bits⟩ hA.p.1.1.2.2).2.2.2.1
              have := e
              omega, .inl ⟨g', rfl, hB⟩⟩)
            fun ⟨g', hB⟩ => .inr ⟨_, by have := hB.p.2; omega, .inr (.inr ⟨g', rfl, { hB with p := hB.p.1 }⟩)⟩)
          fun ⟨g, hn, hA⟩ => (step10 hp hpre hA).mono fun _ h => .inl h)
      (.inl ⟨g, rfl, hA⟩)).bind tail
  refine (step0 hp hpre hmc).bind fun _ ⟨_, h1⟩ => (step1 hp hpre hab h1).bind fun _ ⟨_, h2⟩ =>
    (step2 hp hpre hmc h2).bind fun _ ⟨_, h3⟩ => (step3 hp hpre hN hff h3).bind fun st h => ?_
  rcases h with ⟨g, h4⟩ | ⟨g, h6⟩
  · exact lo st g h4
  · refine (step6 hp hpre hN hfn h6).bind fun st' q => q.elim (fun ⟨g', h8, _⟩ => hi st' g' h8) fun ⟨_, h7⟩ => ?_
    exact (step7 hp hpre h7).bind tail

end

end

end X86.Auto.GrindFrom
