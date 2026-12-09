module

public import XmssSecurity.Proof.StructuralCollision
import all XmssSecurity.Proof.ProgrammedChains
import all XmssSecurity.Proof.TableWitness
import all XmssSecurity.Proof.CleanReplay
import all XmssSecurity.Proof.OpeningRead
import all XmssSecurity.Proof.StructuralCollision
import all XmssSecurity.Proof.StructuralTarget
import all XmssSecurity.Proof.RomWitness

/-!
# Structural targets fixed during key generation

A run of the full endpoint tree fixes the values of its subtrees in the backing
cache. Extending that cache during signing and verification preserves the
reference values at every address reached by the full tree.
-/

public section
namespace LeanXmss.VerifierWitness
open HashSig HashSig.OverPermutation OracleComp OracleSpec Common Common.SufCma
open ProgrammedChains DerivationTable Verification

private def Along {α : Type} (h : Hash) (ok : HashInput → Prop) : OracleComp HashSpec α → Prop
  | .pure _ => True
  | .queryBind t k => ok t ∧ Along h ok (k (h t))

private theorem eval_agrees {α : Type} (h h' : Hash) (x : OracleComp HashSpec α)
    (hx : Along h (fun t ↦ h t = h' t) x) : simulateQ h x = simulateQ h' x := by
  induction x using OracleComp.inductionOn with
  | pure => simp
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, Common.bind_id]
    exact (ih (h t) hx.2).trans (congrArg (fun v ↦ simulateQ h' (k v)) hx.1)

private theorem along_bind {α β : Type} (h : Hash) (ok : HashInput → Prop) (x : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    Along h ok (x >>= f) ↔ Along h ok x ∧ Along h ok (f (simulateQ h x)) := by
  induction x using OracleComp.inductionOn with
  | pure a => change Along h ok (f a) ↔ True ∧ Along h ok (f a); simp only [true_and]
  | query_bind t k ih =>
    change (ok t ∧ Along h ok (k (h t) >>= f)) ↔
      (ok t ∧ Along h ok (k (h t))) ∧ _
    rw [ih, and_assoc]
    rfl

private theorem along_cached {α : Type} (x : OracleComp HashSpec α) (c : HashSpec.QueryCache)
    {z : α × HashSpec.QueryCache}
    (run : z ∈ support ((simulateQ HashSpec.romImpl (liftM x : OracleComp World α)).run c))
    (h : Hash) (ok : HashInput → Prop) (same : ∀ t w, z.2 t = some w → ok t ∧ h t = w) : Along h ok x := by
  induction x using OracleComp.inductionOn generalizing c z with
  | pure => trivial
  | query_bind t k ih =>
    rw [liftM_bind,simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at run
    obtain ⟨w,step,tail⟩ := run
    change w ∈ support ((simulateQ HashSpec.romImpl (hq (hs := HashSpec) t)).run c) at step
    rw [run_hq] at step
    obtain ⟨eq,val⟩ := same t _ ((le_of_mem_support_run _ _ tail) (le_of_mem_support_roStep t c step).2)
    exact ⟨eq,val ▸ ih w.1 w.2 tail same⟩

private theorem child_along (p : PublicParameter) (ends : Ends) (h : Hash) (ok : HashInput → Prop) (n j : Nat)
    (full : Along h ok (endpointTree p ends (n+1) j)) :
    Along h ok (endpointTree p ends n (2*j)) ∧ Along h ok (endpointTree p ends n (2*j+1)) := by
  unfold endpointTree at full
  rw [buildTreeWith,along_bind] at full
  exact ⟨full.1, ((along_bind ..).mp full.2).1⟩

private theorem descendant_along (p : PublicParameter) (ends : Ends) (h : Hash) (ok : HashInput → Prop) (n j d : Nat)
    (full : Along h ok (endpointTree p ends (n+d) (j / 2^d))) :
    Along h ok (endpointTree p ends n j) := by
  induction d with
  | zero => simpa using full
  | succ d ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul] at full
    obtain ⟨left,right⟩ := child_along _ _ _ _ _ _ full
    apply ih
    rcases Nat.mod_two_eq_zero_or_one (j / 2^d) with even | odd
    · rwa [show 2*(j / 2^d / 2) = j / 2^d by omega] at left
    · rwa [show 2*(j / 2^d / 2)+1 = j / 2^d by omega] at right

attribute [local irreducible] endpointTree

/-- Every reachable subtree evaluates to the same digest in the setup cache
and any later extension, including the leaf and root boundary cases. -/
theorem subtree_fixed (p : PublicParameter) (ends : Ends) (root : Digest) (setup final : HashSpec.QueryCache)
    (run : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅))
    (sub : setup ≤ final) (n j : Nat) (height : n ≤ logLifetime) (index : j < 2^(logLifetime-n)) :
    simulateQ (completed setup) (endpointTree p ends n j) =
      simulateQ (completed final) (endpointTree p ends n j) := by
  have full := along_cached (endpointTree p ends logLifetime 0) ∅ (z := (root,setup)) run (completed setup)
    (fun t ↦ completed setup t = completed final t)
    (fun t w eq ↦ by change setup t = some w at eq; simp [completed,eq,sub eq])
  apply eval_agrees
  apply descendant_along (d := logLifetime-n)
  rwa [Nat.add_sub_of_le height,Nat.div_eq_of_lt index]

private theorem run_cached {α : Type} (h : Hash) (x : OracleComp HashSpec α) (c : HashSpec.QueryCache)
    (cached : Along h (fun t ↦ c t = some (h t)) x) :
    (simulateQ HashSpec.romImpl (liftM x : OracleComp World α)).run c = pure (simulateQ h x,c) := by
  induction x using OracleComp.inductionOn with
  | pure => simp [Common.pure_id]
  | query_bind t k ih =>
    rw [liftM_bind,simulateQ_bind,StateT.run_bind]
    rw [show (simulateQ HashSpec.romImpl (liftM (liftM (HashSpec.query t) : OracleComp HashSpec _) : OracleComp World _)).run c = _ from run_hq t c]
    rw [roStep_of_some (hs := HashSpec) (t := t) (u := h t) cached.1,pure_bind,simulateQ_query_bind,Common.bind_id]
    exact ih (h t) cached.2

/-- Recomputing a reachable Merkle subtree from a cache extending setup
returns its original digest and makes no cache insertion. -/
theorem rerun_subtree (p : PublicParameter) (ends : Ends) (root : Digest) (setup c : HashSpec.QueryCache)
    (run : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅))
    (sub : setup ≤ c) (n j : Nat) (height : n ≤ logLifetime) (index : j < 2^(logLifetime-n)) :
    (simulateQ HashSpec.romImpl (liftM (endpointTree p ends n j) : OracleComp World Digest)).run c =
      pure (simulateQ (completed setup) (endpointTree p ends n j),c) := by
  have full := along_cached (endpointTree p ends logLifetime 0) ∅ (z := (root,setup)) run (completed setup)
    (fun t ↦ c t = some (completed setup t)) (fun t w eq ↦ by
      change setup t = some w at eq
      have val : completed setup t = w := by simp [completed,eq]
      exact ⟨val ▸ sub eq,val⟩)
  apply run_cached
  apply descendant_along (d := logLifetime-n)
  rwa [Nat.add_sub_of_le height,Nat.div_eq_of_lt index]

private theorem leaf_value (h : Hash) (v : Values) (k : LeafIndex) :
    output h (honestInput h v (.leaf k)) = simulateQ h (hashTree v 0 k.val) := by
  rw [tree_at,buildTreeWith]
  have eq : indexOf k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  simp only [treeLeaf,eq,honestInput]

private theorem node_value (h : Hash) (v : Values) (l : Fin logLifetime) (j : LeafIndex) :
    output h (honestInput h v (.node l j)) = simulateQ h (hashTree v (l.val+1) j.val) := by
  rw [tree_at,buildTreeWith]
  simp only [honestInput,tree_at,node,Common.bind_id]

/-- After setup, neither extending the backing cache nor filling the new
entries changes the reference input or its target at any reachable site. -/
theorem reference_fixed (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (root : Digest) (setup final : HashSpec.QueryCache)
    (run : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅))
    (sub : setup ≤ final) (s : StructuralSite) (reachable : ReachableSite s) :
    let h := (completed setup).compose (installed p u ends high)
    let h' := (completed final).compose (installed p u ends high)
    let v := derivations p u bases
    honestInput h v s = honestInput h' v s ∧
      output h (honestInput h v s) = output h' (honestInput h' v s) := by
  intro h h' v
  have tree (n j : Nat) (height : n ≤ logLifetime) (index : j < 2^(logLifetime-n)) :
      simulateQ h (hashTree v n j) = simulateQ h' (hashTree v n j) := by
    simp only [h,h',v,QueryImpl.simulateQ_compose,tree_eq]
    exact subtree_fixed p ends root setup final run sub n j height index
  cases s with
  | chain k i t =>
    let pos : Position := (k,i,t)
    have a := installed_key_reference (completed setup) p u ends high bases pos
    have b := installed_key_reference (completed final) p u ends high bases pos
    refine ⟨a.trans b.symm,?_⟩
    change output _ (honestInput _ _ (.chain pos.1 pos.2.1 pos.2.2)) = _
    rw [a,b]
    change (simulateQ (completed setup) (installed p u ends high _)).extractLsb' 0 144 =
      (simulateQ (completed final) (installed p u ends high _)).extractLsb' 0 144
    rw [installed_hit p u ends high pos,simulateQ_pure,simulateQ_pure]
  | leaf k =>
    constructor
    · have endsEq (back : Hash) (i : ChainIndex) :=
        walk_installed back p u ends high k i (3 : Fin 4)
      change leafInput p k (fun i ↦ walk _ p k i 0 3 _) = leafInput p k (fun i ↦ walk _ p k i 0 3 _)
      exact congrArg (leafInput p k) (funext fun i ↦ (endsEq (completed setup) i).trans (endsEq (completed final) i).symm)
    · rw [leaf_value,leaf_value]
      exact tree 0 k.val (Nat.zero_le _) k.isLt
  | node l j =>
    have height : l.val+1 ≤ logLifetime := l.isLt
    have factor : 2^(logLifetime-l.val) = 2^(logLifetime-(l.val+1))*2 := by
      rw [show logLifetime-l.val = (logLifetime-(l.val+1))+1 by omega,pow_succ]
    have lim : j.val < 2^(logLifetime-(l.val+1)) := reachable
    constructor
    · simp only [honestInput]
      rw [tree l.val (2*j.val) (Nat.le_of_lt l.isLt) (by rw [factor]; omega),
        tree l.val (2*j.val+1) (Nat.le_of_lt l.isLt) (by rw [factor]; omega)]
    · rw [node_value,node_value]
      exact tree _ _ height lim

/-- A structural witness on the actual contact-free execution hits a target
fixed by the cache returned by key generation, prior to all adversary queries. -/
theorem structuralHit_from_setup (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (a : HashAdversary) (f : Forgery) (ok : Bool) (st : DisclosureState) (final : HashSpec.QueryCache)
    (run : (some ((f,ok),st),final) ∈ support
      ((simulateQ HashSpec.romImpl (observeClean p u ends high bases a)).run ∅)) (d : Encoding) :
    let h := (completed final).compose (installed p u ends high)
    let v := derivations p u bases
    let sig := f.signature.fields
    Codeword.decode (output h (messageInput p sig.leafIndex f.message sig.randomizer)) = some d →
    StructuralHit h p sig d (v.chain sig.leafIndex) (authPath h v sig.leafIndex) →
    ∃ root setup, (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅) ∧ setup ≤ final ∧
      let ref := (completed setup).compose (installed p u ends high)
      CacheHit p (honestInput ref v) (fun s ↦ output ref (honestInput ref v s)) final := by
  intro h v sig dec hit
  obtain ⟨x,s,w,reach,atSite,ne,stored,matchVal⟩ :=
    structuralHit_cached_at_reachable_site p u ends high bases a f ok st final run d dec hit
  rw [observeClean,simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at run
  obtain ⟨⟨root,setup⟩,hk,tail⟩ := run
  have sub : setup ≤ final := le_of_mem_support_run _ _ tail
  have hk' : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅) := hk
  obtain ⟨input,value⟩ := reference_fixed p u ends high bases root setup final hk' sub s reach
  exact ⟨root,setup,hk',sub,x,s,w,atSite,fun eq ↦ ne (eq.trans input),stored,matchVal.trans value.symm⟩

end LeanXmss.VerifierWitness
end
