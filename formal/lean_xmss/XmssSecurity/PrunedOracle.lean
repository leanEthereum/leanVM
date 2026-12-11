module

public import XmssSecurity.PrunedRange
public import XmssSecurity.Proof.PackedStructural
import XmssSecurity.Proof.PackedStructureReads
import XmssSecurity.Proof.PackedVerifierCost
import Mathlib.Data.Nat.Bitwise
import Common.WithHash
public import XmssSecurity.Proof.OpeningRead
public import XmssSecurity.Proof.ConsistentQueryBound
import XmssSecurity.Proof.Bridge.Seed
import XmssSecurity.Proof.VerifierWitness

/-! # Out-of-range verification against a fixed pruned tree in the random-oracle model

The reference digest at each position may be public. At an absent leaf or node,
verification must compute that position's digest. At a real parent, only a hash
of a different pair of children counts as a match.
-/

public section
namespace LeanXmss.Pruned
open HashSig HashSig.OverPermutation Verification VerifierWitness OracleComp OracleSpec Common
open scoped ENNReal

/-- Reference digests indexed by height and horizontal position. -/
abbrev NodeTable := Nat → Nat → Digest

/-- The reference digest at a leaf or parent on an authentication path. -/
@[expose] def target (nodes : NodeTable) : StructuralSite → Digest
  | .leaf k => nodes 0 k.val
  | .node l j => nodes (l.val+1) j.val
  | .chain .. => 0

/-- The addressed parent input formed from its two reference children. -/
@[expose] def canonical (p : PublicParameter) (nodes : NodeTable) (l j : Nat) : HashInput :=
  thInput p (hashDomainFields (.node (l+1) j)) (nodePayload (nodes l (2*j)) (nodes l (2*j+1)))

/-- The leaf and parent inputs at which a different path can meet the reference tree. -/
@[expose] def eligible (r : LeafRange) (p : PublicParameter) (nodes : NodeTable)
    (s : StructuralSite) (x : HashInput) : Prop :=
  match s with
  | .chain .. => False
  | .leaf k => ¬(r.Contains k)
  | .node l j => ¬ IsReal r.first r.last (l.val+1) j.val ∨ x ≠ canonical p nodes l.val j.val

/-- A hash reply matches the designated digest at an eligible addressed input. -/
@[expose] def PathHit (r : LeafRange) (p : PublicParameter) (nodes : NodeTable) (x : HashInput)
    (w : HashOutput) : Prop :=
  ∃ s, AtSite p s x ∧ eligible r p nodes s x ∧ w.extractLsb' 0 144 = target nodes s

-- Identify the concrete byte fields used by the verifier and the reference tree.
set_option backward.isDefEq.respectTransparency false in
/-- Acceptance without a path hit fixes the physical leaf digest as well as its
index and every authentication sibling. -/
theorem accepted_leaf_or_path_hit (r : LeafRange) (p : PublicParameter) (nodes : NodeTable)
    (h : Hash) (m : Message) (sig : SignatureFields)
    (ok : simulateQ h (verifyWithHash ⟨nodes logLifetime 0,p⟩ m sig) = true) :
    (∃ d, Codeword.decode (output h
        (messageInput p (nodes logLifetime 0) sig.leafIndex m sig.randomizer)) = some d ∧
      output h (leafInput p sig.leafIndex (recovered h p sig d)) = nodes 0 sig.leafIndex.val ∧
      (r.Contains sig.leafIndex) ∧
      (∀ l : Fin logLifetime,
          sig.authenticationPath l = nodes l.val (sig.leafIndex.val / 2^l.val ^^^ 1))) ∨
    ∃ x, Read h x (verifyWithHash ⟨nodes logLifetime 0,p⟩ m sig) ∧ PathHit r p nodes x (h x) := by
  let k := sig.leafIndex
  let path := sibling sig.authenticationPath
  obtain ⟨digits, dec, root⟩ := accepted_root h _ m sig ok
  obtain ⟨leafRead, _, pathRead⟩ := packed_verify_reads h _ m sig digits dec
  let leaf := leafInput p k (recovered h p sig digits)
  let value := fun n ↦ fold h p k path n (output h leaf)
  let idx := fun n ↦ k.val / 2^n
  by_cases hit : ∃ x, Read h x (verifyWithHash ⟨nodes logLifetime 0,p⟩ m sig) ∧
      PathHit r p nodes x (h x)
  · exact Or.inr hit
  left
  have miss (x) (read : Read h x (verifyWithHash ⟨nodes logLifetime 0,p⟩ m sig))
      (matchVal : PathHit r p nodes x (h x)) :
      False := hit ⟨x,read,matchVal⟩
  have descend (n : Nat) (bound : n ≤ logLifetime) (agree : value n = nodes n (idx n)) :
      (r.Contains k) ∧
      value 0 = nodes 0 k.val ∧ ∀ l < n, path l = nodes l (idx l ^^^ 1) := by
    induction n with
    | zero =>
      refine ⟨?_, by simpa [idx] using agree, by omega⟩
      by_contra outside
      apply miss leaf leafRead
      exact ⟨.leaf k,leaf_atSite ..,
          outside,by simpa only [value,fold,output,target,idx,Nat.pow_zero,Nat.div_one] using agree⟩
    | succ l ih =>
      have lt : l < logLifetime := bound
      let j : LeafIndex := ⟨idx (l+1), lt_of_le_of_lt (Nat.div_le_self ..) k.isLt⟩
      let x := pathInput p k l (value l) (path l)
      have loc : AtSite p (.node ⟨l,lt⟩ j) x := by
        dsimp only [x,pathInput]
        split <;> exact node_atSite ..
      have same : x = canonical p nodes l j.val := by
        by_contra ne
        exact miss x (pathRead l lt) ⟨.node ⟨l,lt⟩ j,loc,Or.inr ne,agree⟩
      have children := List.append_cancel_left (show
          (littleEndianBytes 18 p ++ addressBytes (hashDomainFields (.node (l+1) j.val))) ++
            (if k.val.testBit l then nodePayload (path l) (value l)
             else nodePayload (value l) (path l)) =
          _ ++ nodePayload (nodes l (2*j.val)) (nodes l (2*j.val+1)) from same)
      have parent : j.val = idx l / 2 := by simp [j, idx, Nat.pow_succ, Nat.div_div_eq_div_mul]
      rw [Nat.testBit_eq_decide_div_mod_eq] at children
      change (if decide (idx l % 2 = 1) then _ else _) = _ at children
      have both : value l = nodes l (idx l) ∧ path l = nodes l (idx l ^^^ 1) := by
        by_cases odd : idx l % 2 = 1
        · simp only [odd,decide_true,ite_true] at children
          obtain ⟨siblingEq,curEq⟩ := eq_children_of_nodePayload_eq children
          rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr odd)]
          exact ⟨curEq.trans (congrArg (nodes l) (by omega)),
            siblingEq.trans (congrArg (nodes l) (by omega))⟩
        · simp only [odd,Bool.false_eq_true,decide_false,ite_false] at children
          obtain ⟨curEq,siblingEq⟩ := eq_children_of_nodePayload_eq children
          rw [Nat.xor_one_of_even (Nat.even_iff.mpr (show idx l % 2 = 0 by omega))]
          exact ⟨curEq.trans (congrArg (nodes l) (by omega)),
            siblingEq.trans (congrArg (nodes l) (by omega))⟩
      have prev := ih (Nat.le_of_lt lt) both.1
      refine ⟨prev.1, prev.2.1, fun m hm => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with before | rfl
      · exact prev.2.2 m before
      · exact both.2
  have finish := descend logLifetime le_rfl (by
    simpa only [idx,Nat.div_eq_of_lt (show k.val < 2^logLifetime from k.isLt)] using root)
  exact ⟨digits,dec,finish.2.1,finish.1,
      fun l => by simpa [path,sibling,l.isLt,idx] using finish.2.2 l.val l.isLt⟩

/-- Every accepted path either hits an eligible cached target or uses a real leaf and all
its canonical siblings. This implication holds for any reference table. -/
theorem accepted_path_or_hit (r : LeafRange) (p : PublicParameter) (nodes : NodeTable) (h : Hash)
    (m : Message) (sig : SignatureFields)
    (ok : simulateQ h (verifyWithHash ⟨nodes logLifetime 0,p⟩ m sig) = true) :
    (r.Contains sig.leafIndex) ∧
      (∀ l : Fin logLifetime,
          sig.authenticationPath l = nodes l.val (sig.leafIndex.val / 2^l.val ^^^ 1)) ∨
    ∃ x, Read h x (verifyWithHash ⟨nodes logLifetime 0,p⟩ m sig) ∧ PathHit r p nodes x (h x) := by
  exact (accepted_leaf_or_path_hit r p nodes h m sig ok).imp_left
    (fun ⟨_,_,_,inside,path⟩ => ⟨inside,path⟩)

/-- The physical lookup on an accepted out-of-range path that matches its reference digest. -/
theorem outside_read (r : LeafRange) (p : PublicParameter) (nodes : NodeTable) (h : Hash)
    (m : Message) (sig : SignatureFields)
    (outside : ¬(r.Contains sig.leafIndex))
    (ok : simulateQ h (verifyWithHash ⟨nodes logLifetime 0,p⟩ m sig) = true) :
    ∃ x, Read h x (verifyWithHash ⟨nodes logLifetime 0,p⟩ m sig) ∧ PathHit r p nodes x (h x) := by
  exact (accepted_path_or_hit r p nodes h m sig ok).resolve_left (fun valid => outside valid.1)

/-- A cached answer witnesses a match at a pruned position or a noncanonical parent input. -/
@[expose] def CachedPathHit (r : LeafRange) (p : PublicParameter) (nodes : NodeTable)
    (cache : HashSpec.QueryCache) : Prop :=
  SiteMatch p (eligible r p nodes) (target nodes) cache

/-- Only eligible leaf and node queries can create a path match. -/
@[expose] noncomputable def pathFee (r : LeafRange) (p : PublicParameter) (nodes : NodeTable) :=
  siteFee p (eligible r p nodes)

private theorem verifier_cost (r : LeafRange) (p : PublicParameter) (nodes : NodeTable)
    (m : Message) (sig : SignatureFields) :
    QueryCostAtMost (spec := HashSpec) (verifyWithHash ⟨nodes logLifetime 0,p⟩ m sig)
      (fun x => pathFee r p nodes (.inr x)) 33 := by
  classical
  let weight := fun x => pathFee r p nodes (.inr x)
  have unit (x : HashInput) : weight x ≤ 1 := by
    dsimp only [weight,pathFee,siteFee]
    split <;> decide
  apply verify_by_role _ _ _ _ 0 0 1 1
  · have free :
        weight (digestInput sig.randomizer p (nodes logLifetime 0) m sig.leafIndex) = 0 := by
      apply ite_eq_right
      rintro ⟨s,loc,_⟩
      exact atSite_ne_digest loc _ _ _ _ _ rfl
    exact ((isWeightBound_query (spec := HashSpec) weight _).bind (b := 0)
      (fun _ => isWeightBound_pure _ _ 0)).mono free.le
  · intro i s v
    have free : weight (chainInput p sig.leafIndex i s v) = 0 := by
      apply ite_eq_right
      rintro ⟨site,loc,ok⟩
      cases structuralSite_unique loc (chain_atSite p sig.leafIndex i s v)
      exact ok
    exact ((isWeightBound_query (spec := HashSpec) weight _).bind (b := 0)
      (fun _ => isWeightBound_pure _ _ 0)).mono free.le
  · intro _
    exact ((isWeightBound_query (spec := HashSpec) weight _).bind (b := 0)
      (fun _ => isWeightBound_pure _ _ 0)).mono (unit _)
  · intro _ _ _ _
    exact ((isWeightBound_query (spec := HashSpec) weight _).bind (b := 0)
      (fun _ => isWeightBound_pure _ _ 0)).mono (unit _)

/-- The final Keccak-256 cache resolves every query of a supported hash computation. -/
theorem resolves_of_hash_run {α : Type} (x : OracleComp HashSpec α) (c : HashSpec.QueryCache)
    {z : α × HashSpec.QueryCache}
    (run : z ∈ support ((simulateQ HashSpec.romImpl
      (liftM x : OracleComp (unifSpec + HashSpec) α)).run c)) :
    DeterministicSigning.Resolves z.2 x z.1 := by
  apply DeterministicSigning.resolves_of_run x c z
  exact (congrArg (fun impl => z ∈ support (StateT.run impl c))
    (XmssSecurity.simulate_lift_hash x)) ▸ run

/-- Replaying a supported hash computation against consistent answers recovers the result.
Every input along that execution has its reply in the final cache. -/
theorem replay_reads {α : Type} (h : Hash) (x : OracleComp HashSpec α)
    (c : HashSpec.QueryCache) {z : α × HashSpec.QueryCache}
    (run : z ∈ support
        ((simulateQ HashSpec.romImpl (liftM x : OracleComp (unifSpec + HashSpec) α)).run c))
    (agrees : ∀ t w, z.2 t = some w → h t = w) :
    simulateQ h x = z.1 ∧ ∀ t, Read h t x → z.2 t = some (h t) := by
  obtain ⟨value, last⟩ := z
  have known : DeterministicSigning.Resolves last x value := resolves_of_hash_run x c run
  have reads {comp : OracleComp HashSpec α} {v : α}
      (proof : DeterministicSigning.Resolves last comp v) :
      ∀ t, Read h t comp → last t = some (h t) := by
    induction proof with
    | pure => simp [Read]
    | query s w stored k v tail ih =>
      intro t ht
      rw [Read, tableQueryLog_query_bind, List.mem_cons] at ht
      obtain first | later := ht
      · cases congrArg Sigma.fst first
        rwa [agrees s w stored]
      · rw [agrees s w stored] at later
        exact ih _ later
  exact ⟨known.eval h agrees, reads known⟩

/-- The verifier checks the submission unless `skip f` holds, in which case the game returns false.
-/
@[expose] def checkedPathGame (pk : PublicKeyFields)
    (caller : OracleComp (unifSpec + HashSpec) Forgery)
        (skip : Forgery → Prop) [DecidablePred skip] :
    OracleComp (unifSpec + HashSpec) Bool := do
  let f ← caller
  if skip f then return false
  liftM (verifyWithHash (m := OracleComp HashSpec) pk f.message f.signature.fields)

/-- Run an adaptive caller followed by the packed verifier, succeeding only for an
accepted signature whose leaf index lies outside the range. Both share the hash cache. -/
@[expose] def outsideGame (r : LeafRange) (pk : PublicKeyFields)
    (caller : OracleComp (unifSpec + HashSpec) Forgery) : OracleComp (unifSpec + HashSpec) Bool :=
  checkedPathGame pk caller fun f =>
    r.Contains f.signature.fields.leafIndex

/-- Every retained accepted submission must produce a path hit visible among the verifier reads. -/
theorem pr_checkedPathGame_le (r : LeafRange) (p : PublicParameter) (nodes : NodeTable)
    (caller : OracleComp (unifSpec + HashSpec) Forgery) (c : HashSpec.QueryCache) (q : Nat)
    (clean : ¬ CachedPathHit r p nodes c) (budget : QueryCostAtMost caller (pathFee r p nodes) q)
    (skip : Forgery → Prop) [DecidablePred skip]
    (witness : ∀ h f, ¬skip f →
      simulateQ h (verifyWithHash ⟨nodes logLifetime 0,p⟩ f.message f.signature.fields) = true →
      ∃ x, Read h x (verifyWithHash ⟨nodes logLifetime 0,p⟩ f.message f.signature.fields) ∧
        PathHit r p nodes x (h x)) :
    Pr{let z ← (simulateQ HashSpec.romImpl
        (checkedPathGame ⟨nodes logLifetime 0, p⟩ caller skip)).run c}[z.1 = true] ≤
      ((q+33 : Nat) : ℝ≥0∞)/2^144 := by
  have cost : QueryCostAtMost (checkedPathGame ⟨nodes logLifetime 0,p⟩ caller skip)
      (pathFee r p nodes) (q+33) := by
    apply budget.bind
    intro f
    split
    · exact isWeightBound_pure ..
    · exact isWeightBound_simulateQ _ _ _
        (fun x => isWeightBound_query (spec := unifSpec + HashSpec) _ (.inr x))
        (verifier_cost r p nodes _ _)
  refine (prEvent_mono_of_support _ _ _ ?_).trans
    (pr_site_match_le p _ (target nodes) _ c _ clean cost)
  intro z hz win
  rw [checkedPathGame,simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at hz
  obtain ⟨mid,_,verify⟩ := hz
  split at verify
  · have eq : z = (false, mid.2) := by simpa using verify
    simp [eq] at win
  · next out =>
    let h : Hash := fun x => (z.2 x).getD 0
    obtain ⟨result,reads⟩ := replay_reads h _ _ verify (fun t w hw => by simp [h,hw])
    obtain ⟨x,read,hit⟩ := witness h _ out (result.trans win)
    obtain ⟨s,site,active,matchVal⟩ := hit
    exact ⟨x,s,h x,site,active,reads x read,matchVal⟩

/-- A caller with a budget of `q` eligible queries followed by the verifier can
match an out-of-range path with probability at most `(q+33)/2^144`. The tree and
any clean starting cache may be public. -/
theorem pr_outside_verify_le (r : LeafRange) (p : PublicParameter) (nodes : NodeTable)
    (caller : OracleComp (unifSpec + HashSpec) Forgery) (c : HashSpec.QueryCache) (q : Nat)
    (clean : ¬ CachedPathHit r p nodes c) (budget : QueryCostAtMost caller (pathFee r p nodes) q) :
    Pr{let z ← (simulateQ HashSpec.romImpl
        (outsideGame r ⟨nodes logLifetime 0, p⟩ caller)).run c}[z.1 = true] ≤
      ((q+33 : Nat) : ℝ≥0∞)/2^144 := by
  apply pr_checkedPathGame_le r p nodes caller c q clean budget
    (fun f => r.Contains f.signature.fields.leafIndex)
  intro h f skip ok
  exact outside_read r p nodes h f.message f.signature.fields skip ok

end LeanXmss.Pruned
end
