module

public import XmssSecurity.Proof.SetupTree
import all XmssSecurity.Proof.ProgrammedChains
import all XmssSecurity.Proof.RomWitness
import all XmssSecurity.Proof.OpeningRead
import all XmssSecurity.Proof.StructuralTarget
import all XmssSecurity.Proof.CleanWitness
import all XmssSecurity.Proof.StructuralCollision

/-!
# Contents of the Merkle setup cache

Every entry inserted during key generation originates in a leaf or internal
node of the full tree. At its address the cached input is the canonical one.
-/

public section
namespace LeanXmss.VerifierWitness
open HashSig HashSig.OverPermutation OracleComp OracleSpec Common Common.SufCma
open ProgrammedChains DerivationTable Verification

private theorem read_of_insert {α : Type} (h : Hash) (x : OracleComp HashSpec α)
    (c : HashSpec.QueryCache) {z : α × HashSpec.QueryCache}
    (run : z ∈ support ((simulateQ HashSpec.romImpl (liftM x : OracleComp World α)).run c))
    (ext : ∀ t w, z.2 t = some w → h t = w) (t : HashInput) (w : HashOutput)
    (cold : c t = none) (stored : z.2 t = some w) : Read h t x := by
  induction x using OracleComp.inductionOn generalizing c z with
  | pure a =>
    have eq : z = (a,c) := by simpa using run
    subst z
    cases cold.symm.trans stored
  | query_bind s k ih =>
    rw [liftM_bind,simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at run
    obtain ⟨mid,step,tail⟩ := run
    change mid ∈ support ((simulateQ HashSpec.romImpl (hq (hs := HashSpec) s)).run c) at step
    rw [run_hq] at step
    rw [Read,tableQueryLog_query_bind,List.mem_cons]
    by_cases same : t = s
    · subst t; exact Or.inl rfl
    · right
      have chosen := ext s mid.1 ((le_of_mem_support_run _ _ tail) (le_of_mem_support_roStep s c step).2)
      rw [chosen]
      apply ih mid.1 mid.2 tail ext _ stored
      have hstep : mid ∈ support ((HashSpec.romImpl (.inr s)).run c) := by rwa [romImpl_inr_run]
      rcases romImpl_step _ _ hstep with eq | ⟨t',v,addr,_,eq⟩
      · simpa only [eq] using cold
      · cases addr
        simpa [eq,same] using cold

private theorem only_hash (h : Hash) (p : PublicParameter) (d : HashDomain) (xs y : HashInput)
    (read : Read h y (tweakableHashWithHash p d xs)) :
    y = thInput p (hashDomainFields d) xs := by
  obtain read | read := (read_bind ..).mp read
  · change _ ∈ tableQueryLog (liftM (HashSpec.query _) : OracleComp HashSpec HashOutput) h at read
    rw [tableQueryLog_query,List.mem_singleton] at read
    exact congrArg Sigma.fst read
  · simp [Read] at read

attribute [local irreducible] installed hashTree

private theorem tree_reads (back : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (n j : Nat) (height : n ≤ logLifetime) (index : j < 2^(logLifetime-n)) (x : HashInput)
    (read : Read back x (endpointTree p ends n j)) :
    let h := back.compose (installed p u ends high)
    let v := derivations p u bases
    ∃ s, x = honestInput h v s := by
  intro h v
  induction n generalizing j with
  | zero =>
    let k : LeafIndex := ⟨j % lifetime,Nat.mod_lt _ (by decide)⟩
    have eq := only_hash back p (.leaf k) ((List.ofFn (ends k)).flatMap paddedDigest) x read
    refine ⟨.leaf k,eq.trans ?_⟩
    have endpoint (i : ChainIndex) : walk h p k i 0 3 (v.chain k i) = ends k i :=
      walk_installed back p u ends high k i (3 : Fin 4)
    change leafInput p k (ends k) = leafInput p k (fun i ↦ walk h p k i 0 3 (v.chain k i))
    exact congrArg (leafInput p k) (funext fun i ↦ (endpoint i).symm)
  | succ n ih =>
    have factor : 2^(logLifetime-n) = 2^(logLifetime-(n+1))*2 := by
      rw [show logLifetime-n = (logLifetime-(n+1))+1 by omega,pow_succ]
    unfold endpointTree at read
    rw [buildTreeWith,read_bind] at read
    obtain left | rest := read
    · exact ih (2*j) (by omega) (by rw [factor]; omega) left
    obtain right | atNode := (read_bind ..).mp rest
    · exact ih (2*j+1) (by omega) (by rw [factor]; omega) right
    · have jl : j < lifetime := by
        apply index.trans_le
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
      let l : Fin logLifetime := ⟨n,height⟩
      let parent : LeafIndex := ⟨j,jl⟩
      refine ⟨.node l parent,(only_hash back p (.node (n+1) j) _ x atNode).trans ?_⟩
      have subtree (i : Nat) : simulateQ h (hashTree v n i) = simulateQ back (endpointTree p ends n i) := by
        simp only [v,h,QueryImpl.simulateQ_compose,tree_eq]
      simp only [honestInput,l,parent,subtree]
      rfl

/-- A full setup run starts the adaptive phase with zero cached noncanonical
structural collisions, even though the reference values depend on that run. -/
theorem setup_cache_clean (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (root : Digest) (setup : HashSpec.QueryCache)
    (run : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅)) :
    let h := (completed setup).compose (installed p u ends high)
    let v := derivations p u bases
    ¬ CacheHit p (honestInput h v) (fun s ↦ output h (honestInput h v s)) setup := by
  intro h v
  rintro ⟨x,s,w,site,ne,stored,_⟩
  have read := read_of_insert (completed setup) (endpointTree p ends logLifetime 0) ∅
    (z := (root,setup)) run (fun t b eq ↦ by change setup t = some b at eq; simp [completed,eq]) x w rfl stored
  obtain ⟨s',eq⟩ := tree_reads (completed setup) p u ends high bases logLifetime 0 le_rfl (by decide) x read
  have loc := honestInput_atSite h v s'
  rw [← eq] at loc
  exact ne (eq.trans (congrArg (honestInput h v) (structuralSite_unique loc site)))

end LeanXmss.VerifierWitness
end
