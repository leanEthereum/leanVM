module

public import ProverAsm.Keccak.X64.FirstNonce.Prologue

/-!
# `first_nonce` of the `x86v3clmul` tier meets its contract

`firstNonce_correct`: `keccak256_x86v3clmul::lanes::first_nonce`, placed anywhere in the program,
meets `FirstNonceSpec`: from its entry, with the stack, its tables, the template and `at < 25` as
`FirstNoncePre` asks, it returns the first nonce of the range whose state's lane 3 after
Keccak-f[1600] has no bit of the mask (`firstPassing`), or none, having written only its stack, the
callee-saved registers kept and the direction flag clear.

The run, by its cuts (`FirstNonce.node`, `FirstNonce/Inv.lean`): the prologue to the aligned frame
(`entry_step`), then the empty range's return or the first batch (`frame_step`); from each cut of a
batch the next (`node_step`): the rounds (`batch_step`, `head_step`, `mid_step`, `mid10_step`), the
test (`post_step`), and at each lane the return or the next lane or the next batch (`test_step`).
`Cfg.spec2R` chains them by `μ`, the nonces left then the steps left in the batch.

`firstNonce_run` is the run under any step relation that takes the steps within `Rd` and `Wr`: `firstNonce_correct` is its
case `step1`, and a claim of the pool, whose accesses the pool's contract confines, takes it with `step1In`.
-/

namespace ProverAsm.Keccak.X64.FirstNonce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesFirstNonce

public section

theorem node_head (p q : Nat) (hq : q < 11) : node p (2 * q + 1) = head q := by
  simp only [node, show ¬2 * q + 1 = 0 by omega, show 2 * q + 1 ≤ 22 by omega,
    show (2 * q + 1) % 2 = 1 by omega, ↓reduceIte]
  congr 1
  omega

theorem node_mid (p q : Nat) (hq : q < 11) : node p (2 * q + 2) = mid q := by
  simp only [node, show ¬2 * q + 2 = 0 by omega, show 2 * q + 2 ≤ 22 by omega,
    show ¬(2 * q + 2) % 2 = 1 by omega, ↓reduceIte]
  congr 1
  omega

theorem node_post (p : Nat) : node p 23 = post := rfl

theorem entry_label : ProverX64V3Clmul.Keccak.LanesFirstNonce.code[0]? = some (.label firstNonceSym) := rfl

section
variable [Host] {k : Nat} {m0 : MachineData}

/-- A step to a cut of the batch: a step `Cfg.spec2R` takes. -/
theorem to_node {tr : MachineState → (MachineState → Prop) → Prop} {j j' : Nat} {c : Cut2} (hc : node (posOf m0) j' = c) {g : Nat → BitVec 64}
    {st : MachineState}
    (h : Eventually tr (fun st' => ∃ g', At2 k m0 24 Out0 H0 c (fact m0 j') g' st' ∧
      μ m0 j' g' st'.data < μ m0 j g st.data) st) :
    Eventually tr (fun st' => Done m0 st' ∨ ∃ j' g',
      At2 k m0 24 Out0 H0 (node (posOf m0) j') (fact m0 j') g' st' ∧
        μ m0 j' g' st'.data < μ m0 j g st.data) st :=
  h.monoR fun _ ⟨g', hA, hlt⟩ => .inr ⟨j', g', hc ▸ hA, hlt⟩

/-- **From a cut of a batch**: the function returns, or the machine reaches the next cut, of
smaller measure. -/
theorem node_step {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    (hp : Placed code k) (hst : StackOk m0 firstNonceStack) (j : Nat)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 24 Out0 H0 (node (posOf m0) j) (fact m0 j) g st) :
    Eventually tr (fun st' => Done m0 st' ∨ ∃ j' g',
      At2 k m0 24 Out0 H0 (node (posOf m0) j') (fact m0 j') g' st' ∧
        μ m0 j' g' st'.data < μ m0 j g st.data) st := by
  rcases Nat.lt_or_ge j 24 with hj | hj
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact to_node (node_head _ 0 (by omega)) (batch_step hlift rfl hp hst hA)
    by_cases h23 : j = 23
    · subst h23
      rw [node_post] at hA
      exact to_node (j' := 24) (node_test _ 0) (post_step hlift hp hst hA)
    obtain ⟨q, rfl | rfl⟩ : ∃ q, j = 2 * q + 1 ∨ j = 2 * q + 2 := ⟨(j - 1) / 2, by omega⟩
    · rw [node_head _ q (by omega)] at hA
      exact to_node (node_mid _ q (by omega)) (head_step hlift (by omega) hp hst hA)
    · rw [node_mid _ q (by omega)] at hA
      by_cases hq : q < 10
      · exact to_node (by rw [show 2 * q + 3 = 2 * (q + 1) + 1 by omega]; exact node_head _ _ (by omega))
          (mid_step hlift hq hp hst hA)
      · obtain rfl : q = 10 := by omega
        exact to_node (node_post _) (mid10_step hlift hp hst hA)
  · obtain ⟨t, rfl⟩ : ∃ t, j = 24 + t := ⟨j - 24, by omega⟩
    rw [node_test] at hA
    have ht : t < 4 := by
      have h := (hA.p.2.2 (by omega)).1
      have := nT_le (m0 := m0) (g := g)
      simp only [Nat.add_sub_cancel_left] at h
      omega
    exact test_step hlift ht hp hst hA

/-- **`first_nonce`'s run**: from its entry, in a state `FirstNoncePre` describes, the machine
returns as `FirstNoncePost` says. -/
theorem firstNonce_run {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    (hp : Placed code k) (hpre : FirstNoncePre m0) :
    Eventually tr (Done m0) ⟨m0, Kraken.label! firstNonceSym⟩ := by
  rw [hp.label entry_label, Nat.add_zero]
  refine (entry_step hlift hp hpre).bindR fun st ⟨g, hA⟩ => (frame_step hlift hp hpre hA).bindR fun st' h => ?_
  rcases h with h | ⟨g', hA'⟩
  · exact .done _ h
  · exact Cfg.spec2R (node := node (posOf m0)) (heap := fun _ => H0) (fact := fact m0) (μ := μ m0)
      (node_step hlift hp hpre.2.1) (j := 0) hA'

end

/-- **`first_nonce` meets its contract**, placed anywhere in the program. -/
theorem firstNonce_correct [Host] {k : Nat} (hp : Placed code k) : FirstNonceSpec :=
  fun _ hpre => firstNonce_run (fun _ _ h => h.all) hp hpre

end

/-- info: 'ProverAsm.Keccak.X64.FirstNonce.firstNonce_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstNonce_correct

end ProverAsm.Keccak.X64.FirstNonce
