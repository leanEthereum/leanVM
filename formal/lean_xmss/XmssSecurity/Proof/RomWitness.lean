module

public import XmssSecurity.Proof.WinWitness
public import XmssSecurity.Proof.VerifiedQueries
import Common.RomComm

/-!
# Forgery witnesses in the lazy hash-oracle experiment

The final cache fixes every reply used by key generation, the logged signer and verification.
Completing it to a hash function therefore gives a single reference for classifying every win.
-/

public section
namespace LeanXmss.DerivationTable
open OracleComp OracleSpec Common Common.SufCma VerifierWitness

private abbrev Log := QueryLog (SigningRequest →ₒ Option Signature)
abbrev Observation := (Forgery × QueryLog (SigningRequest →ₒ Option Signature)) × Bool

/-- Run the table game and retain the forgery, signing transcript and verifier bit. -/
noncomputable def observe (v : Values) (a : HashAdversary) : OracleComp World Observation := do
  let (pk, _) ← liftM ((hashScheme v).keygen ())
  let (f,log) ← (simulateQ (logging v) (a pk)).run
  let ok ← liftM ((hashScheme v).verify pk f)
  return ((f,log),ok)

private theorem observe_game (v : Values) (a : HashAdversary) :
    romGame (hashScheme v) a = (fun r : Observation ↦ (hashScheme v).win r.1.2 r.1.1 && r.2) <$> observe v a := by
  unfold romGame observe
  rw [hashScheme_sample]
  simp only [liftM_pure, pure_bind, map_bind, map_pure]

/-- Any completion of the last cache reproduces the return value of a supported hash-only run. -/
theorem replay {α : Type} (h : Hash) (x : OracleComp HashSpec α) (c : HashSpec.QueryCache)
    {z : α × HashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ HashSpec.romImpl (liftM x : OracleComp World α)).run c))
    (ext : ∀ t u, z.2 t = some u → h t = u) : simulateQ h x = z.1 := by
  induction x using OracleComp.inductionOn generalizing c z with
  | pure a =>
    change a = z.1
    exact congrArg Prod.fst ((show z = (a,c) by simpa using hz).symm)
  | query_bind t k ih =>
    rw [liftM_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w,hw,tail⟩ := hz
    change w ∈ support ((simulateQ HashSpec.romImpl (hq (hs := HashSpec) t)).run c) at hw
    rw [run_hq] at hw
    have val := (le_of_mem_support_roStep t c hw).2
    have inc := le_of_mem_support_run _ _ tail
    have qt : h t = w.1 := ext t _ (inc val)
    rw [simulateQ_bind, simulateQ_spec_query, Common.bind_id, qt]
    exact ih _ _ tail ext

/-- Hash function obtained by filling the unread cells of the final cache with zero. -/
def completed (c : HashSpec.QueryCache) : Hash := fun t ↦ (c t).getD 0

private theorem replay_at {α : Type} (x : OracleComp HashSpec α) (c final : HashSpec.QueryCache)
    {z : α × HashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ HashSpec.romImpl (liftM x : OracleComp World α)).run c))
    (sub : z.2 ≤ final) : simulateQ (completed final) x = z.1 :=
  replay _ x c hz fun t u eq ↦ by simp [completed, sub eq]

private theorem replies_at (v : Values) (a : HashAdversary) (pk : PublicKey) (c final : HashSpec.QueryCache)
    {z : (Forgery × Log) × HashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ HashSpec.romImpl ((simulateQ (logging v) (a pk)).run)).run c))
    (sub : z.2 ≤ final) :
    ∀ e ∈ z.1.2.map Rpm.SufCma.logEntry, simulateQ (completed final) ((hashScheme v).sign () e.1) = e.2 := by
  intro e mem
  obtain ⟨entry,he,rfl⟩ := List.mem_map.mp mem
  obtain ⟨s,t,_,ht,hs⟩ := QueryImpl.exists_le_mem_support_run_of_mem_log_add_withLogging
    HashSpec.romImpl (fun x s _ hh ↦ le_of_mem_support_run x s hh)
    (sigSpec := SigningRequest →ₒ Option Signature) (fun r ↦ liftM ((hashScheme v).sign () r)) (a pk) hz he
  exact replay_at _ s final hs (ht.trans sub)

/-- Every winning execution yields a witness relative to the answers in its own final cache. -/
theorem supported_witness (v : Values) (a : HashAdversary)
    {z : Observation × HashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ HashSpec.romImpl (observe v a)).run ∅))
    (won : ((hashScheme v).win z.1.1.2 z.1.1.1 && z.1.2) = true) :
    WinWitness (completed z.2) v (z.1.1.2.map Rpm.SufCma.logEntry) z.1.1.1 := by
  unfold observe at hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨pk,⟨⟩⟩,c₁⟩,hk,hz⟩ := hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨f,log⟩,c₂⟩,ha,hz⟩ := hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨ok,c₃⟩,hv,hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst z
  have ka : c₁ ≤ c₂ := le_of_mem_support_run _ _ ha
  have av : c₂ ≤ c₃ := le_of_mem_support_run _ _ hv
  have pkEq := replay_at _ _ c₃ hk (ka.trans av)
  have okEq := replay_at _ _ c₃ hv le_rfl
  obtain ⟨won, valid⟩ := Bool.and_eq_true_iff.mp won
  apply win_witness
  · exact replies_at v a pk c₁ c₃ ha av
  · exact (hashScheme_win v log f).symm.trans won
  · rw [pkEq]
    exact okEq.trans valid

/-- The table ROM's forgery probability is bounded by the probability of the three witness
events on its actual transcript, for every table and every probabilistic hash adversary. -/
theorem romWin_le_witness (v : Values) (a : HashAdversary) :
    romWin v a ≤ Pr{let z ← (simulateQ HashSpec.romImpl (observe v a)).run ∅}[
      WinWitness (completed z.2) v (z.1.1.2.map Rpm.SufCma.logEntry) z.1.1.1] := by
  rw [romWin_eq_game, observe_game, simulateQ_map, StateT.run'_eq, StateT.run_map,
    prEvent_map, prEvent_map]
  exact prEvent_mono_of_support _ _ _ fun _ hz win ↦ supported_witness v a hz win

/-- Probability of a witness on the same hidden table distribution as the ROM premise. -/
noncomputable def averageWitness (a : HashAdversary) : ℝ :=
  (∑ d : Row → Digest, (Pr{let z ← (simulateQ HashSpec.romImpl (observe (fromRows d) a)).run ∅}[
    WinWitness (completed z.2) (fromRows d) (z.1.1.2.map Rpm.SufCma.logEntry) z.1.1.1]).toReal) /
    Fintype.card (Row → Digest)

/-- The witness classification survives averaging without giving the caller access to the table. -/
theorem averageRomWin_le_witness (a : HashAdversary) : averageRomWin a ≤ averageWitness a := by
  unfold averageRomWin averageWitness
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro d _
  exact ENNReal.toReal_mono ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
    (romWin_le_witness (fromRows d) a)

end LeanXmss.DerivationTable
end
