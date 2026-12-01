/-
  LeanVM.Guest.B1.Main.MainGoalsDaAgR

  `main`'s `da_verify` and `aggregate_claims` calls on an honest run, within their bounds, by trees popping their honest
  entries (route R): the DA check's (`daPopsH`) and the batching's hints (`Hints.batchPushes`).

  `da_verify` checks Benedikt Wagner's LeanDA witnesses (`Da.MatrixWitness.Opens`), as ported here.
-/

module

public import LeanVM.Guest.B1.Main.MainPopsSR
public import LeanVM.Guest.B1.Main.MainGoalsDvT
public import LeanVM.Guest.B1.Main.MainCoverLemmas
public import LeanVM.Guest.B1.Main.MainGoalsHAgTB
public import LeanVM.Guest.B1.Da.DvAtP
public import LeanVM.Guest.B1.Main.MainHonestBudgetBR
public import LeanVM.Guest.Data.NameStrings

open EthLib.Cryptography.Hash.Keccak (Lanes4)

/-!
# `da_verify` and `aggregate_claims`, route R

* `CompleteAtDTBR.with_total`: the tree's words within the bound, in the predicate;
* `mainGoalDvTBP`: `da_verify` on the honest run within `hDvB`, by trees of its honest shape whose valid instances pop
  `daPopsH w` (`Da.da_verify_completeAtTBP`);
* `mainGoalAgTBR`: `aggregate_claims` on the honest run within its bound, by trees popping the batching's hints
  (`mainGoalAgTBRE`);
* `mainGoalsRR_dv`, `mainGoalsRR_ag`: `MainGoalsRR`'s fields for them, `q` popping those entries;
* `mainGoalsRR_agE`: the same with every node exact (`mainGoalAgTBRE`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.B1 (LowDef CompleteAtDTB CompleteAtDTBR Returns)
open LeanVM.Guest.B1.Da (reads_of_memL wLog)

@[expose] public section

/-- **The tree within the bound**: a `CompleteAtDTBR` tree's words are its size, at most `B`. -/
theorem _root_.LeanVM.Guest.B1.CompleteAtDTBR.with_total {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ}
    {f : FnId} {Lin : Layout} {args : List E} {Out : List E → Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B) :
    CompleteAtDTBR fs cert k f Lin args Out (fun rd t => T rd t ∧ t.total fs ≤ B) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ⟨hn', hv, hb, hp, ht, hrest⟩, hT⟩ := hr rd hl hm
    ⟨t, ⟨hn', hv, hb, hp, ht, hrest⟩, hT, ht ▸ hn⟩⟩

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) {seed : Lanes4} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- **`da_verify` on an honest run, by a tree of its honest shape whose valid instances pop `daPopsH w`, within
`hDvB`.** -/
theorem mainGoalDvTBP (hn : NodeRelation bytecode seed s w) (hrf : Lift.RunsFit fs cert)
    {SB SK : FnId → ℕ} (hS : Da.DvStaticB fs SB SK) : (hm fs fp seed s w).nd = 1 →
    CompleteAtDTB fs cert 20 fn_idx% «da_verify» (hLmain fs fp seed s w) [(hm fs fp seed s w).a119]
      (Returns (hm fs fp seed s w).daR)
      (fun t => hDvNH w t ∧ ∀ (rd : Reader) (args rets : List E), t.Valid coreProgram rd args rets →
        t.pops coreProgram rd = daPopsH w) (hDvB fs SB SK w) := by
  intro h1
  obtain ⟨p, hp, hR, hw⟩ := checked_da fs fp hn h1
  rw [hR, hDvNH, hDvB, daPopsH, hp]
  simp only [Option.map_some, Option.getD_some]
  have hN : LeanDa.maxRows = 32 := rfl
  exact (Da.da_verify_completeAtTBP cert hrf hw hS (Lin := hLmain fs fp seed s w)
    (tb := hPos seed s w fs fp 3) (fun _ hM v hv => bytes_hold hM v (by omega))
    (fun v hv => bytes_region (by omega))).lowMono (by norm_num)

/-- **`MainGoalsRR.dv`**, `q` popping `da_verify`'s honest entries. -/
theorem mainGoalsRR_dv (hn : NodeRelation bytecode seed s w) (hrf : Lift.RunsFit fs cert) {SB SK : FnId → ℕ}
    {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.pd rd = daPopsH w) : (hm fs fp seed s w).nd = 1 →
    CompleteAtDTBR fs cert 20 fn_idx% «da_verify» (hLmain fs fp seed s w) [(hm fs fp seed s w).a119]
      (Returns (hm fs fp seed s w).daR) (mainPredsHP fs SB SK Bv Pvs s w q).Pd (mainBsH fs SB SK Bv s w).Bd :=
  fun h1 => ((mainGoalDvTBP fs cert fp hn hrf hS.dv h1).with_total.withPops (ps := fun _ => daPopsH w)
    fun rd _ _ _ _ hv hT => hT.1.2 rd _ _ hv).mono le_rfl fun rd _ h => ⟨⟨h.1.1.1, h.1.2⟩, h.2.trans (hq rd).symm⟩

/-- **`main`'s honest `aggregate_claims` call within `aggB`, by a tree of honest shape popping the batching's
hints.** -/
theorem mainGoalAgTBR (SB SK : FnId → ℕ)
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
    (hbl : bytecode.length = 2 ^ bytecodeVars) (hrel : NodeRelation bytecode seed s w)
    (hl : GuestLimits s w) : (hm fs fp seed s w).nc ≠ 0 →
      CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp seed s w)
        [gen ^ (hm fs fp seed s w).nc, (hm fs fp seed s w).a394, (hm fs fp seed s w).a400,
          (hm fs fp seed s w).a406, (hm fs fp seed s w).a417,
          (hm fs fp seed s w).et * word 133823759239872512 0] (Returns [])
        (fun rd t => aggHonest (hm fs fp seed s w).nc t ∧ t.pops coreProgram rd = Hints.batchPushes w.batchingHints)
        (aggB fs SB SK (hm fs fp seed s w).nc) := fun h0 =>
  (mainGoalAgTBRE fs fp cert SB SK h25 h26 h27 hbs hbl hrel hl h0).mono le_rfl fun _ _ h => h.1

/-- **`MainGoalsRR.ag`**, `q` popping the batching's hints. -/
theorem mainGoalsRR_ag (hbl : bytecode.length = 2 ^ 23) (hn : NodeRelation bytecode seed s w) (hl : GuestLimits s w)
    {SB SK : FnId → ℕ} {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.pa rd = Hints.batchPushes w.batchingHints) : (hm fs fp seed s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp seed s w)
      [gen ^ (hm fs fp seed s w).nc, (hm fs fp seed s w).a394, (hm fs fp seed s w).a400,
        (hm fs fp seed s w).a406, (hm fs fp seed s w).a417,
          (hm fs fp seed s w).et * word 133823759239872512 0] (Returns [])
      (mainPredsHP fs SB SK Bv Pvs s w q).Pa (mainBsH fs SB SK Bv s w).Ba := fun h0 =>
  (mainGoalAgTBR fs cert fp SB SK hS.l25 hS.l26 hS.l27 hS.bs hbl hn hl h0).with_total.mono le_rfl
    fun rd _ h => ⟨⟨h.1.1, h.2⟩, h.1.2.trans (hq rd).symm⟩

/-- **`MainGoalsRR.ag`, every node exact**, `q` popping the batching's hints. -/
theorem mainGoalsRR_agE (hbl : bytecode.length = 2 ^ 23) (hn : NodeRelation bytecode seed s w) (hl : GuestLimits s w)
    {SB SK : FnId → ℕ} {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.pa rd = Hints.batchPushes w.batchingHints) : (hm fs fp seed s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp seed s w)
      [gen ^ (hm fs fp seed s w).nc, (hm fs fp seed s w).a394, (hm fs fp seed s w).a400,
        (hm fs fp seed s w).a406, (hm fs fp seed s w).a417,
          (hm fs fp seed s w).et * word 133823759239872512 0] (Returns [])
      (fun rd t => (mainPredsHP fs SB SK Bv Pvs s w q).Pa rd t ∧ t.Every (ExactAt coreProgram rd))
      (mainBsH fs SB SK Bv s w).Ba := fun h0 =>
  (mainGoalAgTBRE fs fp cert SB SK hS.l25 hS.l26 hS.l27 hS.bs hbl hn hl h0).with_total.mono le_rfl
    fun rd _ h => ⟨⟨⟨h.1.1.1, h.2⟩, h.1.1.2.trans (hq rd).symm⟩, h.1.2⟩

end
end LeanVM.Guest.B1.Main
