module

public import XmssSecurity.Proof.PackedClient
public import XmssSecurity.Proof.PackedChosenMessage
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.ConsistentQueryBound
import all Common.WithHash

/-!
# First signing request at a packed leaf

Cutting the controller just before that request exposes its chosen message and the
backing cache. The stopped prefix has the same distribution for every assignment of
the randomizer bases at the selected leaf, including on runs with earlier contacts.
-/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec Seeded LeanXmss.ProgrammedChains
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false

local notation "Calls" => (OracleWorld + SigningSpec)

/-- A client can finish or pause at the first request to the chosen leaf. The saved
continuation resumes after that signing response. -/
inductive FirstRequest (α : Type) where
  | finished (a : α)
  | request (r : SignRequest) (next : Option Signature → OracleComp Calls α)

def cutRequest {α : Type} (key : LeafIndex) :
    OracleComp Calls α → OracleComp Calls (FirstRequest α)
  | .pure a => pure (.finished a)
  | .queryBind (.inl t) next => .queryBind (.inl t) fun v => cutRequest key (next v)
  | .queryBind (.inr r) next => if r.leafIndex = key then pure (.request r next)
      else .queryBind (.inr r) fun v => cutRequest key (next v)

/-- Splitting an installed execution at the first signing request preserves its program,
including the first-contact decision and the current disclosure state. -/
theorem run_cutRequest {α β : Type} (key : LeafIndex) (bad : β) (p : PublicParameter)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (a : OracleComp Calls α) (st : DisclosureState) (result : α → DisclosureState → OracleComp OracleWorld β) :
    let run := installedUntilWith bad p u ends high ctx true
    installedUntilWith bad p u ends high ctx true (cutRequest key a) st
      (fun z s => match z with
        | .finished v => result v s
        | .request r next => run (.queryBind (.inr r) next) s result) = run a st result := by
  dsimp only
  induction a using OracleComp.inductionOn generalizing st with
  | pure => rfl
  | query_bind t k ih =>
    rw [show (liftM ((OracleWorld + SigningSpec).query t) >>= k) = .queryBind t k from rfl]
    rcases t with (n|x)|r
    · exact congrArg (OracleComp.queryBind (.inl n)) (funext fun v => ih v st)
    · simp only [cutRequest,installedUntilWith]
      split
      · rfl
      · exact bind_congr fun v => ih v st
    · rw [cutRequest]
      split
      · rfl
      · exact bind_congr fun z => ih z.1 _

/-- The actual stopped prefix, ending just before the signer reads its first randomizer
row at the designated leaf. A return or earlier concealed-chain hit yields no request. -/
noncomputable def firstAt {α : Type} (key : LeafIndex) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (a : OracleComp Calls α) (st : DisclosureState) : OracleComp OracleWorld (Option Message) :=
  installedUntilWith none p u ends high ctx true (cutRequest key a) st
    (fun z _ => match z with | .finished _ => pure none | .request r _ => pure (some r.message))

theorem firstAt_congr {α : Type} (key : LeafIndex) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (root : Digest) (path : LeafIndex → Fin 32 → Digest)
    (b b' : LeafIndex → Message → Randomness) (same : ∀ k, k ≠ key → ∀ m, b k m = b' k m)
    (a : OracleComp Calls α) (st : DisclosureState) :
    firstAt key p u ends high ⟨root,b,path⟩ a st = firstAt key p u ends high ⟨root,b',path⟩ a st := by
  unfold firstAt
  induction a using OracleComp.inductionOn generalizing st with
  | pure => rfl
  | query_bind t k ih =>
    rw [show (liftM ((OracleWorld + SigningSpec).query t) >>= k) = .queryBind t k from rfl]
    rcases t with (n|x)|r
    · exact congrArg (OracleComp.queryBind (.inl n)) (funext fun v => ih v st)
    · simp only [cutRequest,installedUntilWith]
      split
      · rfl
      · exact bind_congr fun v => ih v st
    · rw [cutRequest]
      split
      · rfl
      · next h =>
        simp only [installedUntilWith,same r.leafIndex h r.message]
        exact bind_congr fun z => ih z.1 _

private theorem expect_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 z, f z) = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa only [Finset.univ_product_univ] using Finset.expect_product Finset.univ Finset.univ f

/-- For the joint event of reaching a specific message and cache at a leaf's first
request, the actual SHAKE derivation word at that request can be averaged independently
of the whole prefix. The score may inspect both the observed message and the cache. -/
theorem firstAt_fresh_word {α : Type} (key : LeafIndex) (m : Message) (p root : PublicParameter)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112) (start : QueryCache HashSpec)
    (a : OracleComp Calls α) (st : DisclosureState) (score : Option Message × QueryCache HashSpec → HashOutput → ℝ) :
    let run := fun (t : RandomizerOutputs) => (simulateQ romImpl (firstAt key p u ends high
      (signingContext p root ends t start) a st)).run start
    (𝔼 t : RandomizerOutputs, ∑' z, Pr{let out ← run t}[out = z].toReal * score z (t ⟨key,m⟩)) =
      𝔼 t : RandomizerOutputs, 𝔼 w : HashOutput, ∑' z, Pr{let out ← run t}[out = z].toReal * score z w := by
  intro run
  classical
  let req : SignRequest := ⟨key,m⟩
  let C := {i : SignRequest // i ≠ req}
  let e := Equiv.funSplitAt req HashOutput
  let fixed (rest : C → HashOutput) := run (e.symm (0,rest))
  have off (t : RandomizerOutputs) : run t = fixed (fun j => t j.val) := by
    unfold run fixed signingContext
    congr 2
    apply firstAt_congr
    intro j hj msg
    have ne : (⟨j,msg⟩ : SignRequest) ≠ req := fun eq => hj (congrArg SignRequest.leafIndex eq)
    simp [e,Equiv.funSplitAt,Equiv.piSplitAt,ne]
  let eval (rest : C → HashOutput) (w : HashOutput) :=
    ∑' z, Pr{let out ← fixed rest}[out = z].toReal * score z w
  calc
    _ = 𝔼 z : HashOutput × (C → HashOutput), eval z.2 z.1 := by
      apply Fintype.expect_equiv e
      intro t
      simp only [off,eval]
      rfl
    _ = 𝔼 z : HashOutput × (C → HashOutput), 𝔼 w : HashOutput, eval z.2 w := by
      rw [expect_prod,expect_prod,Finset.expect_comm]
      simp only [Fintype.expect_const]
    _ = _ := by
      symm
      apply Fintype.expect_equiv e
      intro t
      simp only [off,eval]
      rfl

end XmssSecurity.Bridge
end
