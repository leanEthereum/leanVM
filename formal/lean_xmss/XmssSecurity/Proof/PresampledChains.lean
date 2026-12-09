module

public import XmssSecurity.Proof.ProgrammedChains
public import XmssSecurity.Proof.InstalledCache
import XmssSecurity.SigningFailure.Window

/-!
# Presampling the physical chain edges

For each depth, the inputs for all chains are fixed by the preceding depth's replies.
Preparing these three tables before a client and passing their cache to the client
preserves the distribution of its return value.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation OracleComp OracleSpec Common Common.SufCma VerifierWitness
open DerivationTable Verification

abbrev Chain := LeafIndex × ChainIndex
abbrev RawLayer := Chain → HashOutput
abbrev Starts := Chain → Digest

private abbrev s₀ : ChainStep := ⟨0,by decide⟩
private abbrev s₁ : ChainStep := ⟨1,by decide⟩
private abbrev s₂ : ChainStep := ⟨2,by decide⟩

private def inputs (p : PublicParameter) (s : ChainStep) (v : Starts) (j : Chain) :=
  chainInput p j.1 j.2 s (v j)

private def lows (x : RawLayer) : Starts := fun j ↦ (x j).extractLsb' 0 144

private theorem inputs_inj (p : PublicParameter) (s : ChainStep) (v : Starts) :
    Function.Injective (inputs p s v) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ eq
  obtain ⟨rfl,rfl,_⟩ := chainInput_inj p eq
  rfl

private theorem separate (p : PublicParameter) {s t : ChainStep} (diff : s ≠ t)
    (u v : Starts) (i j : Chain) : inputs p s u i ≠ inputs p t v j :=
  fun eq ↦ diff (chainInput_inj p eq).2.2.1

private theorem other_layer (c : HashSpec.QueryCache) (p : PublicParameter) {s t : ChainStep}
    (diff : t ≠ s) (u v : Starts) (x : RawLayer) (i : Chain) :
    (overlay (atInputs (inputs p s u) x) c).toFn (inputs p t v i) = c.toFn (inputs p t v i) := by
  simp [overlay, atInputs_miss _ _ _ (separate p diff v u i)]

/-- Physical cache of all three chain depths. Later queries can retrieve their full raw
answers. Distinctness of the step addresses permits arbitrary repeated digest values. -/
noncomputable def prepared (c : HashSpec.QueryCache) (p : PublicParameter) (v : Starts)
    (x y z : RawLayer) : HashSpec.QueryCache :=
  overlay (atInputs (inputs p s₂ (lows y)) z) (overlay (atInputs (inputs p s₁ (lows x)) y)
    (overlay (atInputs (inputs p s₀ v) x) c))

/-- A complete client, including its private coins, may start with the three layers
already sampled. Its final observations have exactly their original joint law. -/
theorem run_prepared {α : Type} (p : PublicParameter) (v : Starts) (client : OracleComp World α) :
    (simulateQ HashSpec.romImpl client).run' ∅ =ᵈ
      (do let x ← $ᵗ RawLayer
          let y ← $ᵗ RawLayer
          let z ← $ᵗ RawLayer
          (simulateQ HashSpec.romImpl client).run' (prepared ∅ p v x y z)) := by
  refine (prepare_inputs _ (inputs_inj p s₀ v) client ∅ (fun _ ↦ rfl)).trans
    (EvalDistEq.bind_right _ fun x ↦ ?_)
  have cold j := other_layer ∅ p (by decide : s₁ ≠ s₀) v (lows x) x j
  refine (prepare_inputs _ (inputs_inj p s₁ (lows x)) client _ cold).trans
    (EvalDistEq.bind_right _ fun y ↦ ?_)
  apply prepare_inputs _ (inputs_inj p s₂ (lows y))
  intro j
  rw [other_layer _ p (by decide : s₂ ≠ s₁), other_layer _ p (by decide : s₂ ≠ s₀)]
  rfl

/-- Read from the three uniformly sampled layers or forward the query to the backing
oracle. This handler also forwards every private coin query. -/
noncomputable def layersWorld (p : PublicParameter) (v : Starts) (x y z : RawLayer) :=
  withInstalled (prepared ∅ p v x y z).toFn

private theorem restore (c : HashSpec.QueryCache) (p : PublicParameter) (v : Starts)
    (x y z : RawLayer) : prepared c p v x y z = overlay (prepared ∅ p v x y z).toFn c := by
  ext t w
  simp only [prepared, overlay, QueryCache.ofFn_apply]
  cases atInputs (inputs p s₂ (lows y)) z t <;>
    cases atInputs (inputs p s₁ (lows x)) y t <;>
    cases atInputs (inputs p s₀ v) x t <;> rfl

/-- Whole-client comparison. The installed handler and the lazy oracle agree in law
on all returned observations; subsequent oracle calls can be included in the client. -/
theorem run_layersWorld {α : Type} (p : PublicParameter) (v : Starts) (client : OracleComp World α) :
    (simulateQ HashSpec.romImpl client).run' ∅ =ᵈ
      (do let x ← $ᵗ RawLayer
          let y ← $ᵗ RawLayer
          let z ← $ᵗ RawLayer
          (simulateQ HashSpec.romImpl (simulateQ (layersWorld p v x y z) client)).run' ∅) := by
  refine (run_prepared p v client).trans (EvalDistEq.bind_right _ fun x ↦
    EvalDistEq.bind_right _ fun y ↦ EvalDistEq.bind_right _ fun z ↦ ?_)
  rw [StateT.run'_eq, restore ∅, run_withInstalled]
  simp only [Functor.map_map, StateT.run'_eq, layersWorld]
  rfl

/-- The three precursors, endpoint, and high bits of the actual sampled raw layers. -/
def precursors (v : Starts) (x y : RawLayer) (a : Position) : Digest :=
  (![v (a.1,a.2.1), lows x (a.1,a.2.1), lows y (a.1,a.2.1)] : Fin 3 → Digest) a.2.2

def endpoints (z : RawLayer) : Ends := fun k i ↦ lows z (k,i)

def tails (x y z : RawLayer) (a : Position) : BitVec 112 :=
  let j := (a.1,a.2.1)
  (![((x j).extractLsb' 144 112), ((y j).extractLsb' 144 112), ((z j).extractLsb' 144 112)] :
    Fin 3 → BitVec 112) a.2.2

/-- Interpret private coins and raw hash queries with the same installed-chain handler
used by the signing and key-generation equalities. -/
noncomputable def installedWorld (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) : QueryImpl World (OracleComp World) := fun t ↦
  match t with
  | .inl n => liftM (World.query (.inl n))
  | .inr x => simulateQ (fun y ↦ hq y : QueryImpl HashSpec (OracleComp World)) (installed p u ends high x)

/-- Lifting a hash-only computation into the coin-and-hash game commutes with installing
the chain replies. Its remaining physical queries share the world's backing hash oracle. -/
theorem installedWorld_hash {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (x : OracleComp HashSpec α) :
    simulateQ (installedWorld p u ends high) (liftM x : OracleComp World α) =
      simulateQ (fun t ↦ hq t : QueryImpl HashSpec (OracleComp World))
        (simulateQ (installed p u ends high) x) := by
  rw [← QueryImpl.simulateQ_compose]
  exact QueryImpl.simulateQ_liftComp_right_eq_of_apply _ _ (fun _ ↦ rfl) x

private theorem prepared_hit (p : PublicParameter) (v : Starts) (x y z : RawLayer) (a : Position) :
    let u := precursors v x y
    (prepared ∅ p v x y z).toFn (chainInput p a.1 a.2.1 a.2.2 (u a)) =
      some (SigningFailure.splitOutput.symm (opening u (endpoints z) a.1 a.2.1 a.2.2.succ,tails x y z a)) := by
  rcases a with ⟨k,i,s⟩
  have join (w : HashOutput) :
      SigningFailure.splitOutput.symm (w.extractLsb' 0 144,w.extractLsb' 144 112) = w :=
    SigningFailure.splitOutput.symm_apply_apply w
  fin_cases s
  · change (prepared ∅ p v x y z).toFn (inputs p s₀ v (k,i)) = some _
    rw [prepared, other_layer _ p (by decide : s₀ ≠ s₂), other_layer _ p (by decide : s₀ ≠ s₁)]
    simp only [overlay, QueryCache.ofFn_apply, atInputs_hit _ (inputs_inj ..), Option.orElse_some]
    exact congrArg some (join _).symm
  · change (prepared ∅ p v x y z).toFn (inputs p s₁ (lows x) (k,i)) = some _
    rw [prepared, other_layer _ p (by decide : s₁ ≠ s₂)]
    simp only [overlay, QueryCache.ofFn_apply, atInputs_hit _ (inputs_inj ..), Option.orElse_some]
    exact congrArg some (join _).symm
  · change (prepared ∅ p v x y z).toFn (inputs p s₂ (lows y) (k,i)) = some _
    simp only [prepared, overlay, QueryCache.ofFn_apply, atInputs_hit _ (inputs_inj ..), Option.orElse_some]
    exact congrArg some (join _).symm

theorem layers_eq_installed (p : PublicParameter) (v : Starts) (x y z : RawLayer) :
    layersWorld p v x y z = installedWorld p (precursors v x y) (endpoints z) (tails x y z) := by
  funext t
  cases t with
  | inl n => rfl
  | inr t =>
    let u := precursors v x y
    let addr (a : Position) := chainInput p a.1 a.2.1 a.2.2 (u a)
    by_cases hit : ∃ a, addr a = t
    · obtain ⟨a,rfl⟩ := hit
      simp only [layersWorld, withInstalled, installedWorld]
      have hitEntry : (prepared ∅ p v x y z).toFn (addr a) = some _ := prepared_hit p v x y z a
      rw [hitEntry]
      have hitRaw := installed_hit p u (endpoints z) (tails x y z) a
      rw [hitRaw, simulateQ_pure]
      rfl
    · have avoid (a : Position) : addr a ≠ t := fun eq ↦ hit ⟨a,eq⟩
      have none : (prepared ∅ p v x y z).toFn t = Option.none := by
        simp only [prepared, overlay, QueryCache.ofFn_apply,
          atInputs_miss (inputs p s₂ (lows y)) z t (fun j ↦ (avoid (j.1,j.2,s₂)).symm),
          atInputs_miss (inputs p s₁ (lows x)) y t (fun j ↦ (avoid (j.1,j.2,s₁)).symm),
          atInputs_miss (inputs p s₀ v) x t (fun j ↦ (avoid (j.1,j.2,s₀)).symm), Option.orElse_none]
        rfl
      simp only [layersWorld, withInstalled, installedWorld, none]
      rw [installed_miss p u (endpoints z) (tails x y z) t avoid]
      unfold oracleHashWithHash
      rw [simulateQ_HasQuery_query]

/-- The installed chain oracle reproduces the real lazy hash oracle for an entire
client, with a shared backing cache across key generation, signing and verification. -/
theorem run_installed {α : Type} (p : PublicParameter) (v : Starts) (client : OracleComp World α) :
    (simulateQ HashSpec.romImpl client).run' ∅ =ᵈ
      (do let x ← $ᵗ RawLayer
          let y ← $ᵗ RawLayer
          let z ← $ᵗ RawLayer
          let handler := installedWorld p (precursors v x y) (endpoints z) (tails x y z)
          (simulateQ HashSpec.romImpl (simulateQ handler client)).run' ∅) := by
  simpa only [layers_eq_installed] using run_layersWorld p v client

/-- Success probability of the original table-based forgery game with the physical chain
edges sampled before running the same adversary, signer and verifier. -/
theorem romWin_eq_installed (v : Values) (a : HashAdversary) :
    let starts : Starts := fun j ↦ v.chain j.1 j.2
    romWin v a = Pr{let b ← (do
      let x ← $ᵗ RawLayer
      let y ← $ᵗ RawLayer
      let z ← $ᵗ RawLayer
      let handler := installedWorld v.parameter (precursors starts x y) (endpoints z) (tails x y z)
      (simulateQ HashSpec.romImpl (simulateQ handler (romGame (hashScheme v) a))).run' ∅)}[b = true] := by
  rw [romWin_eq_game]
  exact (run_installed v.parameter _ _).prEvent_eq _

private abbrev RawDraws := Starts × RawLayer × RawLayer × RawLayer
private abbrev Hidden := Position → Digest
private abbrev Remaining := Chain → ChainRest

private def byChain : RawDraws ≃ (Chain → RawChain) where
  toFun b j := (b.1 j,b.2.1 j,b.2.2.1 j,b.2.2.2 j)
  invFun h := (fun j ↦ (h j).1, fun j ↦ (h j).2.1, fun j ↦ (h j).2.2.1, fun j ↦ (h j).2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def byPosition : (Chain → (Fin 3 → Digest) × ChainRest) ≃ Hidden × Remaining where
  toFun h := (fun a ↦ (h (a.1,a.2.1)).1 a.2.2, fun j ↦ (h j).2)
  invFun b j := (fun s ↦ b.1 (j.1,j.2,s), b.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

private def splitDraws : RawDraws ≃ Hidden × Remaining :=
  (byChain.trans ((Equiv.refl Chain).arrowCongr splitChain)).trans byPosition

/-- Public chain endpoints from the coordinates independent of the hidden predecessors. -/
def chainEndpoints (r : Chain → ChainRest) : Ends := fun k i ↦ (r (k,i)).1

/-- The 112 unused bits at each of the three steps of a chain. -/
def chainHigh (r : Chain → ChainRest) (a : Position) : BitVec 112 :=
  let h := (r (a.1,a.2.1)).2
  (![h.1,h.2.1,h.2.2] : Fin 3 → BitVec 112) a.2.2

/-- Run a client against installed chains. The public endpoint and all unused high bits
come from the remaining coordinates. The client's original chain starts are at depth zero. -/
@[expose] noncomputable def runWithChainSecrets {α : Type} (p : PublicParameter)
    (client : Starts → OracleComp World α) (u : Position → Digest) (r : Chain → ChainRest) :
    ProbComp α :=
  (simulateQ HashSpec.romImpl (simulateQ (installedWorld p u (chainEndpoints r) (chainHigh r))
    (client (fun j ↦ u (j.1,j.2,⟨0,by decide⟩))))).run' ∅

/-- All honest precursors across all leaves and chains are a single uniform table,
independent of every endpoint and the high bits of every raw reply. The client can
depend on the original chain starts and can include the entire forgery experiment. -/
theorem run_independent_chains {α : Type} (p : PublicParameter)
    (client : Starts → OracleComp World α) :
    (do let v ← $ᵗ Starts
        (simulateQ HashSpec.romImpl (client v)).run' ∅) =ᵈ
      (do let u ← $ᵗ (Position → Digest)
          let r ← $ᵗ (Chain → ChainRest)
          runWithChainSecrets p client u r) := by
  let observe (b : Hidden × Remaining) := runWithChainSecrets p client b.1 b.2
  have changeVars := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    splitDraws.bijective).bind_left observe
  simp only [bind_map_left, SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]
    at changeVars
  refine (EvalDistEq.bind_right _ (fun v ↦ run_installed p v (client v))).trans ?_
  have unpack (v : Starts) (x y z : RawLayer) :
      observe (splitDraws (v,x,y,z)) =
        (simulateQ HashSpec.romImpl (simulateQ
          (installedWorld p (precursors v x y) (endpoints z) (tails x y z)) (client v))).run' ∅ := by
    dsimp only [observe, runWithChainSecrets, chainEndpoints, chainHigh]
    simp only [splitDraws, byChain, byPosition, Equiv.trans_apply, Equiv.coe_fn_mk,
      Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply,
      splitChain_apply]
    rfl
  simp only [unpack] at changeVars
  exact changeVars

end LeanXmss.ProgrammedChains
end
