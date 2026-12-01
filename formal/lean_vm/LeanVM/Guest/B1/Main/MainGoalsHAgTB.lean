/-
  LeanVM.Guest.B1.Main.MainGoalsHAgTB

  `main`'s honest `aggregate_claims` call, by a tree of honest shape (`aggHonest`) popping the
  batching's hints, every node exact (`mainGoalAgTBRE`, by `aggregate_claims_completeAtTBRE`), within
  its bound before the memory (`aggB`).
-/

module

public import LeanVM.Guest.B1.Main.MainGoalsHAg
public import LeanVM.Guest.B1.Main.AggAtTB
public import LeanVM.Guest.Batch.Node
public import LeanVM.Guest.AcceptableChild
public import LeanVM.Guest.Data.NameStrings

open EthLib.Cryptography.Hash.Keccak (Lanes4)

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.B1 (CompleteAtDT CompleteAtDTB CompleteAtDTBR CompleteAtD Returns bufL)

@[expose] public section

variable (fs : FnId → ℕ) (fp : ℕ) (seed : Lanes4) (s : NodeStatement) (w : NodeWitness)
variable {seed s w}

/-- **`main`'s honest `aggregate_claims` call within `aggB`, by a tree of honest shape popping the batching's
hints, every node exact.** -/
theorem mainGoalAgTBRE (cert : FnId → V → ℕ) (SB SK : FnId → ℕ)
    (h25 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop0» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop0» + fs
          fn_idx% «aggregate_claims_loop0»))
    (h26 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs
          fn_idx% «aggregate_claims_loop1»))
    (h27 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs
          fn_idx% «aggregate_claims_loop2»))
    (hbs : TotalLe coreProgram fs fn_idx% «batch_sumcheck__L23» (fun _ => SB fn_idx% «batch_sumcheck__L23»))
    {bytecode : List K} (hbl : bytecode.length = 2 ^ bytecodeVars) (hrel : NodeRelation bytecode seed s w)
    (hl : GuestLimits s w) : (hm fs fp seed s w).nc ≠ 0 →
      CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp seed s w)
        [gen ^ (hm fs fp seed s w).nc, (hm fs fp seed s w).a394, (hm fs fp seed s w).a400,
          (hm fs fp seed s w).a406, (hm fs fp seed s w).a417,
          (hm fs fp seed s w).et * word 133823759239872512 0] (Returns [])
        (fun rd t => (aggHonest (hm fs fp seed s w).nc t ∧
          t.pops coreProgram rd = Hints.batchPushes w.batchingHints) ∧ t.Every (ExactAt coreProgram rd))
        (aggB fs SB SK (hm fs fp seed s w).nc) := by
  intro hnc
  have hnc' : w.children.length ≠ 0 := hnc
  have hne : w.children ≠ [] := fun h => hnc' (by rw [h, List.length_nil])
  have hb := (nodeRel_iff.mp hrel).2.2.2.2
  simp only [hne, ↓reduceIte] at hb
  have hlog : Nat.log2 bytecode.length = bytecodeVars := by rw [hbl, Nat.log2_two_pow]
  have hrl : w.batchingHints.sumcheckMessages.length = 23 := by
    have hpt : s.deferredClaim.bytecodePoint.length = 23 := by rw [hrel.hasBytecodeShape, hlog]
    rw [(batch_out hb.2).1, aggOut, aggRun, bsRun_len] at hpt
    exact hpt
  have hdst := mem_hLmain fs fp seed s w (i := 9) (by omega)
  simp only [hOwn, List.getD_cons_succ, List.getD_cons_zero] at hdst
  have := aggregate_claims_completeAtTBRE fs cert SB SK h25 h26 h27 hbs
    (m := w.children.length) (by omega) hl.children_le_sixteen (cs := hKids seed w)
    (by rw [List.length_map]) hrl hb.2 (fun rd hM => hkids_words fs fp hbl hrel hM)
    (fun rd _ hM => hLmain_winTabs fs fp hM) (hLmain_tabsIn fs fp) hdst
  exact this.lowMono (by norm_num)

end
end LeanVM.Guest.B1.Main
