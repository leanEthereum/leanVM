module

public import LeanVM.Pcs.Complete.Deterministic
public import LeanVM.Pcs.Complete.Cost
public import Security.LeanPcsCompleteness
import Common.QueryCost

/-!
# The honest side of the cut experiment

The completeness experiment is cut in two for the transfer to the random-oracle model. The
adversary's side ends with a `Ticket`: the shape, the words, the point and what the honest opening
hashed (`Hints`). The honest side, `honestV`, is the prover's run with the roots given
(`grindRun`) on the ticket, over the permutation call alone: it says whether every proof-of-work
search found a nonce.

* `honestWith_proveLog`: for every permutation in `Id`, on the hints of `proveLog`, the honest
  side says whether `proveLog` made a proof.
* `honestV` makes few calls, all of the permutation, in the duplex discipline
  (`isTotalQueryBound_honestV`, `hashBlocks_honestV`, `duplexVm_honestV`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (Script)
open OracleComp OracleSpec

/-- **What the adversary's side hands the honest side**: the shape, the words, the point and
what the honest opening hashed. -/
structure Ticket where
  shape : Shape
  words : Vector K (2 ^ shape.n)
  point : Vector E shape.n
  hints : Hints

section Defs

variable {M : Type → Type} [Monad M] (F : KeccakState → M KeccakState)

/-- **The honest side** over the permutation `F`: on a shape with levels, the sponge's seed from
the hinted digest, then the prover's run with the hinted roots (`grindRun`) beside the verifier's
program at the hinted out-of-domain point. Whether every proof-of-work search found a nonce
below `fuel`; true on a shape with no levels. -/
def honestWith (fuel : ℕ) (t : Ticket) : M Bool :=
  match ladder t.shape.n t.shape.logInvRate with
  | some (first :: rest) => do
    let seed ← seedOf F t.hints.digest
    grindRun F fuel
      (verifyWhir (first :: rest) t.shape.n t.point.toList
        (multilinearEval (t.words.toList.map ofK) t.point.toList) t.hints.ood
        (multilinearEval (t.words.toList.map ofK) t.hints.ood))
      (some (Prover.proveWhir (first :: rest) t.shape.n t.words.toArray t.point.toList
        t.hints.ood))
      ⟨seed, [], none⟩ [(levelHeight t.shape.n first.whir, word0 t.shape t.words)] t.hints.roots
  | _ => pure true

end Defs

/-- **The honest side over the permutation call**, with the fuel of the statement's prover. -/
def honestV (t : Ticket) : OracleComp KeccakCalls Bool := honestWith callKeccakF1600 proverFuel t

/-- A monad morphism commutes with the honest side. -/
theorem honestWith_natural {m n : Type → Type} [Monad m] [Monad n]
    (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
    (F : KeccakState → m KeccakState) (fuel : ℕ) (t : Ticket) :
    φ (honestWith F fuel t) = honestWith (fun x ↦ φ (F x)) fuel t := by
  unfold honestWith
  split
  · simp only [hbind, seedOf, grindRun_natural φ hpure hbind]
  · exact hpure _

/-- **On the hints of `proveLog`, the honest side says whether `proveLog` made a proof**: for
every permutation in `Id`, on a valid shape, for the commitment `commit` makes. -/
theorem honestWith_proveLog (π : KeccakState → Id KeccakState) {shape : Shape} (hs : shape.Valid)
    (words : Vector K (2 ^ shape.n)) {c : Prover.Committed shape}
    (hc : Prover.commit (M := Id) π shape words = some c) (point : Vector E shape.n) (fuel : ℕ) :
    honestWith (M := Id) π fuel ⟨shape, words, point, (proveLog (M := Id) π c point fuel).2⟩ =
      (proveLog (M := Id) π c point fuel).1.isSome := by
  obtain ⟨first, rest, hl, -⟩ := exists_ladder hs
  rw [commit_eq π hl words] at hc
  obtain rfl := Option.some.inj hc
  unfold honestWith proveLog
  simp only [hl]
  have h := grindRun_runFromLog π fuel
    (verifyWhir (first :: rest) shape.n point.toList
      (multilinearEval (words.toList.map ofK) point.toList)
      (oodPointWith (M := Id) π shape (tree0 π shape first words).root)
      (multilinearEval (words.toList.map ofK)
        (oodPointWith (M := Id) π shape (tree0 π shape first words).root)))
    (some (Prover.proveWhir (first :: rest) shape.n words.toArray point.toList
      (oodPointWith (M := Id) π shape (tree0 π shape first words).root)))
    ⟨seedOf (M := Id) π (shake256_320With (M := Id) π (claimBytes shape
      ⟨(tree0 π shape first words).root, multilinearEval (words.toList.map ofK)
        (oodPointWith (M := Id) π shape (tree0 π shape first words).root)⟩
      ⟨point, multilinearEval (words.toList.map ofK) point.toList⟩)), [], none⟩
    [(tree0 π shape first words, shape.lanes)]
  rw [List.map_cons, List.map_nil, buildTreeM_height, buildTreeM_word] at h
  exact h

/-! ## The calls of the honest side -/

/-- A shape with levels is valid. -/
theorem valid_of_ladder {n logInvRate : ℕ} {levels : List Level}
    (h : ladder n logInvRate = some levels) : Shape.Valid ⟨n, logInvRate⟩ := by
  unfold ladder at h
  split at h
  · assumption
  · cases h

/-- **The honest side makes at most `2^47` calls.** -/
theorem isTotalQueryBound_honestV (t : Ticket) : IsTotalQueryBound (honestV t) (2 ^ 47) := by
  unfold honestV honestWith
  split
  · next first rest hl =>
    have hs : t.shape.Valid := valid_of_ladder hl
    refine IsTotalQueryBound.mono (isTotalQueryBound_queryF_bind _ fun seed ↦
      isTotalQueryBound_grindRun proverFuel (costLE_verifyWhir hs hl _ _ _ _) _ _ _ _) ?_
    norm_num [proverFuel]
  · exact isTotalQueryBound_pure' _ _

/-- **Every call of the honest side is short.** -/
theorem allQ_honestV (t : Ticket) : AllQueriesSatisfy (honestV t) Short := by
  unfold honestV honestWith
  split
  · exact allQueriesSatisfy_bind (allQ_queryF _) fun seed ↦ allQ_grindRun _ _ _ _ _ _
  · exact allQueriesSatisfy_pure _ _

/-- **The honest side makes at most `2^77` permutation calls**, counted by `hashBlocks`. -/
theorem hashBlocks_honestV (t : Ticket) :
    Common.QueryCostAtMost (honestV t) hashBlocks (2 ^ 77) := by
  have h : Common.QueryCostAtMost (honestV t) hashBlocks (2 ^ 47 * 2 ^ 30) :=
    isWeightBound_of_isTotalQueryBound hashBlocks (2 ^ 30) (isTotalQueryBound_honestV t)
      ((allQ_honestV t).mono fun _ h ↦ hashBlocks_le_of_short h)
  exact Common.QueryCostAtMost.mono h (by norm_num)

/-- **The honest side follows the duplex discipline.** -/
theorem duplexVm_honestV (t : Ticket) : DuplexVm (honestV t) [] := by
  rw [duplexVm_iff_duplexP]
  unfold honestV honestWith
  split
  · exact (duplexP_queryF_bind _ _ _ _).mpr ⟨admissibleVm_seedInput _ _ _, fun y ↦
      duplexP_grindRun _ _ _ _ _ _ List.mem_cons_self⟩
  · trivial

end LeanPcs.Complete

end
