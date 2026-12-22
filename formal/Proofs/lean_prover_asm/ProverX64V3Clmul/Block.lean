module

public import Elf.X64.Frame
import all Elf.X64.Frame

/-!
# A block run by Kraken's semantics, as machine steps (x86-64)

`block_eventually`: a list of directives placed at `k`, none of them `cld` or `std`, run by
Kraken's `Directives.interp` with their layout's sizes from their address, the continuation the
state at the pc it ends at, inevitably reaches what that run reaches. Each directive is one step
(`Host.eventually_of_interp`); the run's continuation after it is replaced by the step's end, as
every instruction's semantics passes its state to its continuation unchanged (`instrKeeps_df`, the
lemma that lifts runs of the host without `cld` and `std`).

It lets a straight-line block be proved on Kraken's semantics directly, as the field products'
sites are (`ProverAsm.FieldLanes64.Tactic`), where the symbolic executor does not follow it
(`vpshufb` by a mask that is not a literal, `vpextrq`).
-/

namespace ProverX64V3Clmul

open NativeRustcX64

public section

variable [Host]

/-- **A block run by `Directives.interp` is a run of the machine.** `ns` are the directives'
sizes in the layout, from `k`. -/
theorem block_eventually :
    ∀ {ds : List Directive} {k : Nat} {ns : List Nat}, ds.IsInfixAt Host.prog k →
      ds.all noDf = true → ns.length = ds.length →
      (∀ i (h : i < ns.length), ns[i] = Host.layout.size (k + i)) →
      ∀ {s : MachineData} {P : MachineState → Prop},
      (Directives.interp (List.zipWith Kraken.Sized.mk ds ns) s (Host.addrOf k)
        (fun pc s' ↦ .done ⟨s', pc⟩)).All P →
      Eventually (step1 Host.exe) P ⟨s, Host.addrOf k⟩
  | [], k, ns, _, _, hl, _, s, P, h => by
    cases ns with
    | nil => exact .done _ h
    | cons _ _ => cases hl
  | d :: ds, k, ns, hk, hdf, hl, hns, s, P, h => by
    obtain ⟨n0, ns, rfl⟩ : ∃ n0 ns', ns = n0 :: ns' := by
      cases ns with
      | nil => cases hl
      | cons n0 ns' => exact ⟨n0, ns', rfl⟩
    simp only [List.all_cons, Bool.and_eq_true] at hdf
    have hn0 : n0 = Host.layout.size k := hns 0 (Nat.zero_lt_succ _)
    subst hn0
    have hsucc := Host.addrOf_succ hk.cons.1
    simp only [List.zipWith_cons_cons, Directives.interp] at h
    rw [← hsucc] at h
    refine eventually_trans _ _ _ _ (Host.eventually_of_interp hk
      (post := Eventually (step1 Host.exe) P) ?_) fun _ h ↦ h
    refine directive_strip_lift dfKeep keptDf instrKeeps_df ⟨d, Host.layout.size k⟩
      (next₁ := fun s ↦ Directives.interp (List.zipWith Kraken.Sized.mk ds ns) s
        (Host.addrOf (k + 1)) fun pc s' ↦ .done ⟨s', pc⟩)
      (jmp₁ := fun pc s' ↦ .done ⟨s', pc⟩) (P := P)
      (fun hno ↦ absurd hdf.1 (by simp only [dfKeep] at hno; simp [hno]))
      _ (fun m₁ _ h1 ↦ ?_) (fun a m₁ _ (h1 : P ⟨m₁, a⟩) ↦ .done _ h1) ?_
    · exact block_eventually hk.cons.2 hdf.2 (Nat.succ.inj hl)
        (fun i hi ↦ by
          have := hns (i + 1) (Nat.succ_lt_succ hi)
          rw [List.getElem_cons_succ] at this
          rw [this, Nat.add_assoc, Nat.add_comm 1 i])
        h1
    · simp only [stripSized, stripWith_of_ok (K := dfKeep) hdf.1]
      exact h

/-- The address after `m` directives placed at `K`, their sizes summed from `K`'s address. -/
theorem foldl_sizes :
    ∀ {ds : List Directive} {K m : Nat}, ds.IsInfixAt Host.prog K → ds.length = m →
      (List.ofFn fun j : Fin m ↦ Host.layout.size (K + j)).foldl (fun p q ↦ p + Int64.ofNat q)
        (Host.addrOf K) = Host.addrOf (K + m)
  | [], K, m, _, hl => by
    subst hl
    simp
  | d :: ds, K, m, hk, hl => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨ds.length, by simpa using hl.symm⟩
    rw [List.ofFn_succ, List.foldl_cons]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    rw [← Host.addrOf_succ hk.cons.1]
    have h := foldl_sizes (m := m) hk.cons.2 (by simpa using hl)
    simp only [Nat.add_assoc, Nat.add_comm 1] at h ⊢
    exact h

end

end ProverX64V3Clmul
