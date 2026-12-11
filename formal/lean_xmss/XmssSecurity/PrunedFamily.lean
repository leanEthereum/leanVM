module

public import XmssSecurity.PrunedRange
import Statement.LeanXmss
import Common.SequenceFin

/-! # Strong forgery under several range keys derived from one seed -/

public section
namespace LeanXmss.Pruned
open HashSig HashSig.OverPermutation

/-- Fixed public ranges with distinct endpoints as pairs. Intervals may overlap. -/
abbrev RangeFamily (m : Nat) := Fin m ↪ LeafRange

/-- A valid history spends each (range handle, leaf) pair at most once, including
requests answered with failure. Freshness is tested against signatures returned for
the submitted handle and message. -/
def familyWin {m : Nat}
    (log : Rpm.SufCma.SigningLog (Fin m × SigningRequest) (Option Signature))
        (f : Fin m × Forgery) : Bool :=
  decide ((log.map fun e => (e.1.1,e.1.2.leafIndex)).Nodup ∧
    ¬ Rpm.SufCma.SignerReturnedForgery (fun req : Fin m × SigningRequest => (req.1,req.2.message))
      log (f.1,f.2.message) f.2.signature)

/-- The keys, signers and final verifier share one permutation. The adversary sees
every public key, selects a handle for each request, and names the target in its
submission. The handles index fixed ranges. The game draws a single master seed. -/
def familyScheme {m : Nat} (ranges : RangeFamily m) :
    Rpm.SufCma.Scheme SecretKey (Fin m → PublicKey) SecretKey (Fin m × SigningRequest)
      (Option Signature) (Fin m × Forgery) where
  sampleSeed := RandomPermutationModel.sufCmaScheme.sampleSeed
  generateKeys sk := (fun pks => (pks,sk)) <$> sequenceFin (fun i =>
    prunedKeygen Rpm.queryPermutation sk (ranges i).first (ranges i).last)
  sign sk req := (scheme (ranges req.1)).sign sk req.2
  verify pks f := (scheme (ranges f.1)).verify (pks f.1) f.2
  winningCondition := familyWin

/-- A winning transcript obeys one lifetime per range handle, counting failed requests. -/
theorem familyWin_length_le {m : Nat}
    (log : Rpm.SufCma.SigningLog (Fin m × SigningRequest) (Option Signature)) (f : Fin m × Forgery)
    (win : familyWin log f = true) : log.length ≤ m * lifetime := by
  have valid := (of_decide_eq_true win).1.length_le_card
  simpa using valid

/-- Lifting a single range's log and submission to a single handle preserves
the entire winning condition, including strong freshness for a previously signed message. -/
theorem familyWin_single (r : LeafRange)
    (log : Rpm.SufCma.SigningLog SigningRequest (Option Signature)) (f : Forgery) :
    familyWin (log.map fun e => (((0 : Fin 1),e.1),e.2))
        (0,f) = (scheme r).winningCondition log f := by
  simp only [familyWin,scheme,RandomPermutationModel.sufCmaScheme, List.map_map,
    SigningTranscript.NoLeafIndexReused, Rpm.SufCma.SignerReturnedForgery]
  congr 1
  apply propext
  have pairs : ((log.map fun e => ((0 : Fin 1), e.1.leafIndex))).Nodup ↔
      (log.map fun e => e.1.leafIndex).Nodup := by
    simpa only [List.map_map,Function.comp_def] using
      (List.nodup_map_iff (l := log.map (fun e => e.1.leafIndex))
        (f := Prod.mk (0 : Fin 1)) (fun _ _ eq => congrArg Prod.snd eq))
  simp [Function.comp_def,pairs]

private abbrev Caller (req out : Type) :=
  Rpm.Free (Rpm.SufCma.AdversaryQuery req) (Rpm.SufCma.AdversaryQuery.Answer (Option Signature)) out

private def tagSingle : Caller SigningRequest Forgery → Caller (Fin 1 × SigningRequest)
    (Fin 1 × Forgery)
  | .pure f => .pure (0,f)
  | .query (.inl q) k => .query (.inl q) fun x => tagSingle (k x)
  | .query (.inr req) k => .query (.inr (0,req)) fun x => tagSingle (k x)

private def taggedLog (log : Rpm.SufCma.SigningLog SigningRequest (Option Signature)) :=
  log.map fun e => (((0 : Fin 1),e.1),e.2)

private theorem tag_history (ranges : RangeFamily 1) (sk : SecretKey)
    (a : Caller SigningRequest Forgery)
    (log : Rpm.SufCma.SigningLog SigningRequest (Option Signature)) :
    ((tagSingle a).interp (Rpm.SufCma.answerAdversary (familyScheme ranges) sk)).run
        (taggedLog log) =
      (fun z => (((0 : Fin 1),z.1),taggedLog z.2)) <$>
        (a.interp (Rpm.SufCma.answerAdversary (scheme (ranges 0)) sk)).run log := by
  induction a generalizing log with
  | pure => rfl
  | query t k ih =>
    cases t with
    | inl q =>
      simp only [tagSingle,Rpm.Free.interp,StateT.run_bind,Rpm.SufCma.answerAdversary,
        StateT.run_lift,bind_assoc,pure_bind,map_bind]
      exact bind_congr fun v => ih v log
    | inr req =>
      simp only [tagSingle,Rpm.Free.interp,StateT.run_bind]
      simp only [Rpm.SufCma.answerAdversary,StateT.run,bind_map_left,map_bind]
      apply bind_congr
      intro v
      simpa only [StateT.run,taggedLog,List.map_append,List.map_cons,List.map_nil]
          using ih v (log ++ [(req,v)])

/-- Embed a single-range adversary in the one-handle game. Every private coin,
permutation call and signing request follows the same path in the two games. -/
def singleFamilyAdversary
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) :
    Rpm.SufCma.Adversary (Fin 1 → PublicKey) (Fin 1 × SigningRequest) (Option Signature)
        (Fin 1 × Forgery) :=
  fun keys => tagSingle (a (keys 0))

/-- The singleton embedding preserves the direct-query budget on every path. -/
theorem singleFamilyAdversary_cost
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery)
    (keys : Fin 1 → PublicKey) (q : Nat) :
    ((singleFamilyAdversary a) keys).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q ↔
      (a (keys 0)).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q := by
  unfold singleFamilyAdversary
  induction a (keys 0) generalizing q with
  | pure => rfl
  | query t k ih =>
    cases t <;> simp only [tagSingle,Rpm.Free.QueryCostAtMost,ih,
        Rpm.SufCma.adversaryPermutationCost]

/-- With one range the two forgery games agree as oracle programs, before sampling
the permutation or evaluating a probability. -/
theorem familyGame_single (ranges : RangeFamily 1)
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) :
    Rpm.SufCma.forgeryGame (familyScheme ranges) (singleFamilyAdversary a) =
      Rpm.SufCma.forgeryGame (scheme (ranges 0)) a := by
  unfold Rpm.SufCma.forgeryGame
  apply bind_congr
  intro sk
  simp only [familyScheme,scheme,sequenceFin, pure_bind,bind_map_left,bind_assoc]
  apply bind_congr
  intro pk
  change (((tagSingle (a pk)).interp (Rpm.SufCma.answerAdversary (familyScheme ranges) sk)).run
    (taggedLog []) >>= _) = _
  rw [tag_history,bind_map_left]
  apply bind_congr
  rintro ⟨f,log⟩
  simp only [taggedLog,familyWin_single (ranges 0)]
  rfl

private def untagSingle : Caller (Fin 1 × SigningRequest)
    (Fin 1 × Forgery) → Caller SigningRequest Forgery
  | .pure f => .pure f.2
  | .query (.inl q) k => .query (.inl q) fun x => untagSingle (k x)
  | .query (.inr req) k => .query (.inr req.2) fun x => untagSingle (k x)

private theorem tag_untag (a : Caller (Fin 1 × SigningRequest) (Fin 1 × Forgery)) :
    tagSingle (untagSingle a) = a := by
  induction a with
  | pure f =>
    rcases f with ⟨i,f⟩
    cases Subsingleton.elim i (0 : Fin 1)
    rfl
  | query t k ih =>
    cases t with
    | inl => simp only [untagSingle,tagSingle,ih]
    | inr req =>
      rcases req with ⟨i,req⟩
      cases Subsingleton.elim i (0 : Fin 1)
      simp only [untagSingle,tagSingle,ih]

/-- Every adversary against one range handle comes from an ordinary range
adversary, including its private coins and its inverse-permutation queries. -/
theorem singleFamilyAdversary_surjective : Function.Surjective singleFamilyAdversary := by
  intro a
  refine ⟨fun pk => untagSingle (a (fun _ => pk)),?_⟩
  funext keys
  have constant : (fun _ : Fin 1 => keys 0) =
      keys := funext fun i => congrArg keys (Subsingleton.elim 0 i)
  simp only [singleFamilyAdversary,constant,tag_untag]

/-- For a single handle covering the full tree, forgery has probability at most `q/2^138`
for every positive direct permutation-query budget `q` and unrestricted signing requests. -/
theorem family_full_direct_bits (ranges : RangeFamily 1)
    (full : ranges 0 = ⟨fullFirst,fullLast,Nat.zero_le _⟩)
    (a : Rpm.SufCma.Adversary (Fin 1 → PublicKey) (Fin 1 × SigningRequest) (Option Signature)
        (Fin 1 × Forgery))
    (q : Nat) (positive : 1 ≤ q)
        (direct : ∀ keys, (a keys).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame (familyScheme ranges) a))
        (· = true) ≤ (q : Rat)/2^138 := by
  obtain ⟨b,rfl⟩ := singleFamilyAdversary_surjective a
  rw [familyGame_single,full]
  apply fullRange_direct_bits q positive b
  intro pk
  exact (singleFamilyAdversary_cost b (fun _ => pk) q).mp (direct _)

end LeanXmss.Pruned
end
