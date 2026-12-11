module

public import XmssSecurity.PrunedSigningOracle
import XmssSecurity.PrunedSetup
import XmssSecurity.PrunedOracle
import XmssSecurity.Proof.Bridge.Seed

/-! # Cached subtrees in the range-key signing oracle

After key generation the cache resolves each real subtree and every honest authentication sibling.
-/

public section
namespace LeanXmss.Pruned
open HashSig HashSig.OverPermutation OracleComp OracleSpec Common VerifierWitness
open DeterministicSigning

/-- Key generation has already made every Keccak-256 query needed to recompute a subtree
at a valid position. This includes every sibling returned by an in-range signing request. -/
theorem setup_resolves_nodes (r : LeafRange) (p : PublicParameter)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable) (c : HashSpec.QueryCache)
        (root : Digest)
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
      · have hr := isReal_parent n k real
        obtain ⟨v,par⟩ := ih (n+1) (k/2) (by omega) (by rw [pow_succ] at hk; omega)
        change Resolves c (setupNode r p starts missing (n+1) (k/2)) v at par
        rw [setupNode_succ, ite_eq_left hr] at par
        obtain ⟨left,hl,rest⟩ := par.of_bind
        obtain ⟨right,hr,_⟩ := rest.of_bind
        rcases Nat.mod_two_eq_zero_or_one k with even | odd
        · exact ⟨left, (show 2*(k/2) = k by omega) ▸ hl⟩
        · exact ⟨right, (show 2*(k/2)+1 = k by omega) ▸ hr⟩
      · exact ⟨_, by
          change Resolves c (setupNode r p starts missing n k) _
          rw [setupNode_of_not_real _ _ _ real]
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

private theorem resolves_prefix {c : HashSpec.QueryCache} (p : PublicParameter) (k : LeafIndex)
    (i : ChainIndex) (v : Digest) {z : Digest} (n t : Nat) (le : t ≤ n)
    (full : Resolves c (Verification.chainWalkWithHash p k i 0 n v) z) :
    ∃ y, Resolves c (Verification.chainWalkWithHash p k i 0 t v) y := by
  induction n generalizing z with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero le; exact ⟨_,full⟩
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · unfold Verification.chainWalkWithHash at full
      rw [walkChain] at full
      obtain ⟨y,hy,_⟩ := full.of_bind
      exact ih (Nat.le_of_lt_succ lt) hy
    · exact ⟨_,full⟩

/-- At any real leaf the setup cache resolves every requested WOTS prefix. An
honest signing request can return the selected openings without further oracle reads. -/
theorem setup_resolves_openings (r : LeafRange) (p : PublicParameter)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable) (c : HashSpec.QueryCache)
        (root : Digest)
    (resolved : Resolves c (setupNode r p starts missing logLifetime 0) root)
    (k : LeafIndex) (inside : r.Contains k)
    (steps : ChainIndex → Nat) (depth : ∀ i, steps i ≤ 3) :
    Resolves c (sequenceFin fun i => Verification.chainWalkWithHash p k i 0 (steps i) (starts k i))
      (fun i => (setupReference r p starts missing (fun x => (c x).getD 0)).chains k i
          (steps i)) := by
  have leaf := setup_resolves_nodes _ _ _ _ _ _ resolved 0 k.val (by decide) (by exact k.isLt)
  have real : IsReal r.first r.last 0 k.val := by simpa [IsReal, LeafRange.Contains] using inside
  simp only [setupNode_zero,ite_eq_left real,Nat.mod_eq_of_lt k.isLt] at leaf
  obtain ⟨ends,walks,_⟩ := leaf.of_bind
  change Resolves c (sequenceFin fun i => Verification.chainWalkWithHash p k i 0 (chainLength-1)
      (starts k i)) _ at walks
  rw [XmssSecurity.Bridge.sequenceFin_eq] at walks ⊢
  apply Resolves.sequenceFin
  intro i
  obtain ⟨y,hy⟩ := resolves_prefix p k i (starts k i) 3 (steps i) (depth i) (walks.of_sequenceFin i)
  have eq := hy.eval (fun x => (c x).getD 0) (fun x w hw => by simp [hw])
  change simulateQ (r := Id)
      (fun x => (c x).getD 0) (Verification.chainWalkWithHash p k i 0 (steps i)
      (starts k i)) = y at eq
  rw [eval_walk] at eq
  change Resolves c _ (walk (fun x => (c x).getD 0) p k i 0 (steps i) (starts k i))
  rw [eq]
  exact hy

end LeanXmss.Pruned
end
