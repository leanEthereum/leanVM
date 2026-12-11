module

public import XmssSecurity.PrunedHashReplay
import all XmssSecurity.PrunedSetup
import all XmssSecurity.PrunedOracle
import XmssSecurity.Proof.Bridge.Seed

/-! # Cached subtrees in the range-key signing oracle -/

public section
namespace LeanXmss.Pruned
open HashSig HashSig.OverPermutation OracleComp OracleSpec Common VerifierWitness
open DeterministicSigning

private theorem parent_real (r : LeafRange) (l j : Nat) (hj : IsReal r.first r.last l j) :
    IsReal r.first r.last (l+1) (j/2) := by
  rcases hj with ⟨lo,hi⟩
  change r.first.val / 2^(l+1) ≤ j/2 ∧ j/2 ≤ r.last.val / 2^(l+1)
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  exact ⟨Nat.div_le_div_right lo, Nat.div_le_div_right hi⟩

/-- Key generation has already made every Keccak-256 query needed to recompute a subtree
at a valid position. This includes every sibling returned by an in-range signing request. -/
theorem setup_resolves_nodes (r : LeafRange) (p : PublicParameter)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable) (c : HashSpec.QueryCache) (root : Digest)
    (resolved : Resolves c (setupNode r p starts missing logLifetime 0) root)
    (l j : Nat) (height : l ≤ logLifetime) (index : j < 2^(logLifetime-l)) :
    Resolves c (setupNode r p starts missing l j)
      (simulateQ (r := Id) (fun x ↦ (c x).getD 0) (setupNode r p starts missing l j)) := by
  let N := setupNode r p starts missing
  have all (gap n k : Nat) (h : n + gap = logLifetime) (hk : k < 2^gap) :
      ∃ v, Resolves c (N n k) v := by
    induction gap generalizing n k with
    | zero =>
      have : k = 0 := by simpa using hk
      subst k
      exact ⟨root, by simpa only [N, show n = logLifetime by omega] using resolved⟩
    | succ gap ih =>
      by_cases real : IsReal r.first r.last n k
      · have hr := parent_real r n k real
        obtain ⟨v,par⟩ := ih (n+1) (k/2) (by omega) (by rw [pow_succ] at hk; omega)
        change Resolves c (setupNode r p starts missing (n+1) (k/2)) v at par
        rw [setupNode, ite_eq_left hr] at par
        obtain ⟨left,hl,rest⟩ := par.of_bind
        obtain ⟨right,hr,_⟩ := rest.of_bind
        rcases Nat.mod_two_eq_zero_or_one k with even | odd
        · exact ⟨left, (show 2*(k/2) = k by omega) ▸ hl⟩
        · exact ⟨right, (show 2*(k/2)+1 = k by omega) ▸ hr⟩
      · cases n <;> exact ⟨_, by
          change Resolves c (setupNode r p starts missing _ _) _
          rw [setupNode, ite_eq_right real]
          exact .pure _⟩
  obtain ⟨v,hv⟩ := all (logLifetime-l) l j (by omega) index
  have eq : simulateQ (r := Id) (fun x ↦ (c x).getD 0) (N l j) = v :=
    hv.eval (fun x ↦ (c x).getD 0) (fun x a h => by simp [h])
  exact eq.symm ▸ hv

/-- The authentication path requested by the signer can be replayed in full from
the cache produced by setup. Each sibling has the same value after further queries. -/
theorem setup_resolves_path (r : LeafRange) (p : PublicParameter)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable) (c : HashSpec.QueryCache)
    (root : Digest) (resolved : Resolves c (setupNode r p starts missing logLifetime 0) root)
    (k : LeafIndex) :
    let sibling := fun l : Fin logLifetime => k.val / 2 ^ l.val ^^^ 1
    let read := fun l : Fin logLifetime => setupNode r p starts missing l.val (sibling l)
    Resolves c (sequenceFin read)
      (fun l => simulateQ (r := Id) (fun x ↦ (c x).getD 0) (read l)) := by
  intro sibling read
  rw [XmssSecurity.Bridge.sequenceFin_eq]
  apply Resolves.sequenceFin
  intro l
  apply setup_resolves_nodes _ _ _ _ _ _ resolved _ _ l.isLt.le
  apply Nat.xor_lt_two_pow _ (Nat.one_lt_two_pow (by have := l.isLt; omega))
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel l.isLt.le]
  exact k.isLt

end LeanXmss.Pruned
end
