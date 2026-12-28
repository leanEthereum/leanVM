/-
  LeanVM.Guest.B1.Main.KidLoopsRPops

  The entries every valid tree of `main`'s children's statements' loop (`main_loop7`) of the honest shape pops: per
  child, its counts (`child_meta`), its three claim lists' digests', its deferred claim (`child_defer`) and DA digest
  (`child_da`) as the memory holds them; and `MainSegs.kids`. The children's proofs' loop (`main_loop8`) pops no entry
  but its `verify_sub` calls' (`kidPfFrom_popsS`). `da_verify` and `aggregate_claims` on route R.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop7
import LeanVM.Guest.Data.ValNames.main_loop8
public import LeanVM.Guest.B1.Main.MainGoalsKidPf
public import LeanVM.Guest.B1.Main.MainPushes
public import LeanVM.Guest.B1.Main.MainPopsSR
public import LeanVM.Guest.B1.Main.MainGoalsDvT
import LeanVM.Guest.B1.Main.MainGoalsG
public import LeanVM.Guest.B1.Main.MainHonestBudgetB
public import LeanVM.Guest.B1.Main.MainHonestBudgetBR
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Da.DaPops
public import LeanVM.Guest.B1.Main.MainGoalsHKidStT
public import LeanVM.Guest.B1.Main.MainPops
import LeanVM.Guest.B1.Main.MainNoWit
import LeanVM.Guest.B1.Digest.ClaimPops
import LeanVM.Guest.Budget.BoundedR
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Bits
import Clean.Circuit.Explicit
import LeanVM.Guest.B1.Main.KidStatements

/-!
# The children loop's pops

* `kidStSeg`: child `c`'s entries, its callees' given;
* `kidSt_popS`, `kidSt_chk`: `main_loop7`'s body's skeleton of entries and the products its proof reads, by the kernel.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest (valid_holds words_heap monoIs monoIs_sound genMulOk genMul_sound isAddAt add_sound
  atomsIn atoms_of_flat holdsList_flat)

@[expose] public section

variable {rd : Reader}

/-- **Child `c`'s entries in `main_loop7`**: its counts, its claim lists' digests' `px`, `ps`, `pp`, its deferred claim
and DA digest. -/
def kidStSeg (ex es ep : ℕ) (px ps pp : List Pop) (defer : List E) (da : E × E) : List Pop :=
  ("child_meta", [gen ^ ex, gen ^ es, gen ^ ep]) ::
    (px ++ ps ++ pp ++ [("child_defer", defer), ("child_da", [da.1, da.2])])

theorem kidSt_popS : (kidStPre ++ [kidStTail]).filterMap Stmt.popS =
    [some ("child_meta", .stack [.n (val% «main_loop7» "child_meta[0]"), .n (val% «main_loop7» "child_meta[1]"), .n (val% «main_loop7» "child_meta[2]")]), none, none, none,
      some ("child_defer", .heap (.n (val% «main_loop7» "carried")) 0 24), some ("child_da", .heap (.n (val% «main_loop7» "child_da")) 0 2), none, none] := by
  decide +kernel

theorem kidSt_chk : kidStPre.all Digest.Stmt.flat = true ∧ monoIs (atomsIn kidStPre) (.n (val% «main_loop7» "carried")) (.n (val% «main_loop7» "child_carried")) (.n (val% «main_loop7» "xc")) 24 = true ∧
    monoIs (atomsIn kidStPre) (.n (val% «main_loop7» "child_da")) (.n (val% «main_loop7» "da_digests")) (.n (val% «main_loop7» "xc")) 2 = true ∧ genMulOk (atomsIn kidStPre) (.n (val% «main_loop7» "s23#4")) (.n (val% «main_loop7» "xc")) = true ∧
    genMulOk (atomsIn kidStPre) (.n (val% «main_loop7» "s23#1")) (.n (val% «main_loop7» "xc")) = true ∧ (atomsIn kidStPre).any (isAddAt (.n (val% «main_loop7» "s23#2")) (.n (val% «main_loop7» "s23#1")) (.n (val% «main_loop7» "bound"))) = true := by
  decide +kernel

/-- A heap destination through `g^a` of a run the memory holds reads the run. -/
theorem kidSt_words_of_reads (σ : Val) {p : V} {a : ℕ} (hp : σ p = gen ^ a) {L : List E} (h : ReadsAt rd (gen ^ a) L) :
    Dest.words rd σ (.heap p 0 L.length) = L := by
  rw [words_heap σ hp]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, Nat.zero_add]
  obtain ⟨-, hl⟩ := h k h2
  rw [gen_pow_eq_ofK, addr_ofK] at hl
  rw [hl]
  rfl

theorem kidSt_tail_args (σ : Val) :
    kidStTailArgs.map σ = σ (.n (val% «main_loop7» "s23#4")) :: ((List.range 14).map V.n).tail.map σ := rfl

end
end LeanVM.Guest.B1.Main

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

/-!
# `da_verify`, popping its hints

`daPopsW z w`: the check's entries on a witness; `da_verify_completeAtTBP`: `da_verify` complete within `dvB` by
trees of its honest shape whose valid instances pop them.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest
open LeanVM.Protocol.KeccakHash (digestCells)
open LeanVM.Guest.B1 (CompleteAtDTB Returns)

@[expose] public section

/-- The check's entries on a witness `w`, its challenge `z`: its blob count, its challenge, its blobs' cells. -/
def daPopsW (z : E) (w : LeanVM.Da.MatrixWitness) : List Pop :=
  ("da_n_blobs", [gen ^ w.rows.length]) :: ("da_challenge", [z]) :: daSymPops w

variable {fs SB SK : FnId → ℕ} (cert : FnId → V → ℕ)

/-- **`da_verify` is complete, placed, on a witness opening `(root, z)`, by a tree of its honest shape whose valid
instances pop its hints**, within `dvB`. -/
theorem da_verify_completeAtTBP (hrf : Lift.RunsFit fs cert) {w : LeanVM.Da.MatrixWitness}
    {root : LeanVM.Protocol.Digest256} {z : E} (hw : w.Opens root z) (hS : DvStaticB fs SB SK)
    {Lin : B1.Main.Layout} {tb : ℕ} (hbt : ∀ rd, B1.Main.MemL rd Lin → CountWords rd (gen ^ tb))
    (hbr : ∀ v ≤ LeanDa.maxRows, B1.Main.RegionL Lin (tb + v)) :
    CompleteAtDTB fs cert 16 fn_idx% «da_verify» Lin [gen ^ tb]
      (Returns (digestCells root ++ [z]))
      (fun t => dvNH w.rows.length (wLog w) t ∧ ∀ (rd : Reader) (args rets : List E),
        t.Valid coreProgram rd args rets → t.pops coreProgram rd = daPopsW z w)
      (dvB fs SB SK w.rows.length (wLog w)) := by
  have hr1 := hw.1
  have hr : w.rows.length ≤ 1024 := le_trans hw.2.1 (by decide)
  have hL : 2 ^ wLog w = LeanDa.maxRows := rfl
  have hsl := wSyms_len hw
  rw [opens_eq hw]
  refine (dv_completeAtB_z fs cert hrf hS hr1 hw.2.1 hL hsl (wSyms_top w) (wDot hw) hbt hbr).mono le_rfl
    fun t ht => ⟨dvNH_of_zC ht, fun rd args rets hv => ?_⟩
  obtain ⟨k3, args3, v3, t3, e⟩ := dv_pops hr1 hr ht hv
  rw [e, blobL_pops (fun j tc args' rets' _ htc hv' => blob_pops (hsl j) htc hv') _ 0 k3 args3 [] (by omega) t3 v3,
    daPopsW, daSymPops, List.range_eq_range']

end
end LeanVM.Guest.B1.Da

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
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

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- **`da_verify` on an honest run, by a tree of its honest shape whose valid instances pop `daPopsH w`, within
`hDvB`.** -/
theorem mainGoalDvTBP (hn : NodeRelation bytecode iv s w) (hrf : Lift.RunsFit fs cert)
    {SB SK : FnId → ℕ} (hS : Da.DvStaticB fs SB SK) : (hm fs fp iv s w).nd = 1 →
    CompleteAtDTB fs cert 20 fn_idx% «da_verify» (hLmain fs fp iv s w) [(hm fs fp iv s w).tabsW]
      (Returns (hm fs fp iv s w).daR)
      (fun t => hDvNH w t ∧ ∀ (rd : Reader) (args rets : List E), t.Valid coreProgram rd args rets →
        t.pops coreProgram rd = daPopsH w) (hDvB fs SB SK w) := by
  intro h1
  obtain ⟨p, hp, hR, hw⟩ := checked_da fs fp hn h1
  rw [hR, hDvNH, hDvB, daPopsH, hp]
  simp only [Option.map_some, Option.getD_some]
  have hN : LeanDa.maxRows = 32 := rfl
  rw [hm_tabsW]
  exact (Da.da_verify_completeAtTBP cert hrf hw hS (Lin := hLmain fs fp iv s w)
    (tb := hTab fs fp iv s w) (fun _ hM v hv => bytes_hold hM v (by omega))
    (fun v hv => bytes_region (by omega))).lowMono (by norm_num)

/-- **`MainGoalsRR.dv`**, `q` popping `da_verify`'s honest entries. -/
theorem mainGoalsRR_dv (hn : NodeRelation bytecode iv s w) (hrf : Lift.RunsFit fs cert) {SB SK : FnId → ℕ}
    {Bw Bv Bm : ℕ → ℕ} {Pws Pvs Pms : ℕ → Tree → Prop} {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.pd rd = daPopsH w) : (hm fs fp iv s w).nd = 1 →
    CompleteAtDTBR fs cert 20 fn_idx% «da_verify» (hLmain fs fp iv s w) [(hm fs fp iv s w).tabsW]
      (Returns (hm fs fp iv s w).daR) (mainPredsHP fs SB SK Bw Bv Bm Pws Pvs Pms iv s w q).Pd (mainBsH fs SB SK Bw Bv Bm s w).Bd :=
  fun h1 => ((mainGoalDvTBP fs cert fp hn hrf hS.dv h1).with_total.withPops (ps := fun _ => daPopsH w)
    fun rd _ _ _ _ hv hT => hT.1.2 rd _ _ hv).mono le_rfl fun rd _ h => ⟨⟨h.1.1.1, h.1.2⟩, h.2.trans (hq rd).symm⟩

/-- **`main`'s honest `aggregate_claims` call within `aggB`, by a tree of honest shape popping the batching's
hints.** -/
theorem mainGoalAgTBR (SB SK : FnId → ℕ) (hrf : Lift.RunsFit fs cert) (hri : RunsInj cert)
    (h26 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs
          fn_idx% «aggregate_claims_loop1»))
    (h27 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs
          fn_idx% «aggregate_claims_loop2»))
    (hbs : fs fn_idx% «batch_sumcheck__L23» ≤ SB fn_idx% «batch_sumcheck__L23»)
    (hbl : bytecode.length = 2 ^ bytecodeVars) (hrel : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) : (hm fs fp iv s w).nc ≠ 0 →
      CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp iv s w)
        [gen ^ (hm fs fp iv s w).nc, (hm fs fp iv s w).a394, (hm fs fp iv s w).a400,
          (hm fs fp iv s w).a406, (hm fs fp iv s w).a417] (Returns [])
        (fun rd t => aggHonest (hm fs fp iv s w).nc w.batchingHints t ∧
          t.pops coreProgram rd = Hints.batchPushes w.batchingHints)
        (aggB fs SB SK (hm fs fp iv s w).nc) := fun h0 =>
  (mainGoalAgTBRE fs fp cert SB SK hrf hri h26 h27 hbs hbl hrel hl h0).mono le_rfl fun _ _ h => h.1

/-- **`MainGoalsRR.ag`**, `q` popping the batching's hints. -/
theorem mainGoalsRR_ag (hbl : bytecode.length = 2 ^ 23) (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hrf : Lift.RunsFit fs cert) (hri : RunsInj cert) {SB SK : FnId → ℕ} {Bw Bv Bm : ℕ → ℕ} {Pws Pvs Pms : ℕ → Tree → Prop} {q : MainPops}
    (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.pa rd = Hints.batchPushes w.batchingHints) : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp iv s w)
      [gen ^ (hm fs fp iv s w).nc, (hm fs fp iv s w).a394, (hm fs fp iv s w).a400,
        (hm fs fp iv s w).a406, (hm fs fp iv s w).a417] (Returns [])
      (mainPredsHP fs SB SK Bw Bv Bm Pws Pvs Pms iv s w q).Pa (mainBsH fs SB SK Bw Bv Bm s w).Ba := fun h0 =>
  (mainGoalAgTBR fs cert fp SB SK hrf hri hS.l26 hS.l27 hS.bs hbl hn hl h0).with_total.mono le_rfl
    fun rd _ h => ⟨⟨h.1.1, h.2⟩, h.1.2.trans (hq rd).symm⟩

/-- **`MainGoalsRR.ag`, every node exact**, `q` popping the batching's hints. -/
theorem mainGoalsRR_agE (hbl : bytecode.length = 2 ^ 23) (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hrf : Lift.RunsFit fs cert) (hri : RunsInj cert) {SB SK : FnId → ℕ} {Bw Bv Bm : ℕ → ℕ} {Pws Pvs Pms : ℕ → Tree → Prop} {q : MainPops}
    (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.pa rd = Hints.batchPushes w.batchingHints) : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp iv s w)
      [gen ^ (hm fs fp iv s w).nc, (hm fs fp iv s w).a394, (hm fs fp iv s w).a400,
        (hm fs fp iv s w).a406, (hm fs fp iv s w).a417] (Returns [])
      (fun rd t => (mainPredsHP fs SB SK Bw Bv Bm Pws Pvs Pms iv s w q).Pa rd t ∧ t.Every (ExactAt coreProgram rd))
      (mainBsH fs SB SK Bw Bv Bm s w).Ba := fun h0 =>
  (mainGoalAgTBRE fs fp cert SB SK hrf hri hS.l26 hS.l27 hS.bs hbl hn hl h0).with_total.mono le_rfl
    fun rd _ h => ⟨⟨⟨h.1.1.1, h.2⟩, h.1.1.2.trans (hq rd).symm⟩, h.1.2⟩

end
end LeanVM.Guest.B1.Main

/-!
# The children loop against the honest pushes

* `flatMap_eq_range`: a list's `flatMap` is its entries' by index;
* `kidStSegs_honest`: the children's `kidStSeg`s, each child's counts, claim lists' entries, deferred claim, DA digest and `verify_sub`'s entries agreeing with its pushes, agree with `childSeg` stream by stream.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Protocol.KeccakHash (digestCells)

@[expose] public section

/-- **A list's `flatMap` is its entries' by index.** -/
theorem flatMap_eq_range {α β : Type} (F : α → List β) : ∀ L : List α,
    L.flatMap F = (List.range L.length).flatMap fun c => (L[c]?.map F).getD []
  | [] => rfl
  | a :: L => by
    rw [List.flatMap_cons, flatMap_eq_range F L, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    rfl

theorem SameStreams.flatMap {A B : ℕ → List Pop} :
    ∀ l : List ℕ, (∀ c ∈ l, SameStreams (A c) (B c)) → SameStreams (l.flatMap A) (l.flatMap B)
  | [], _ => SameStreams.refl _
  | c :: l, hl => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (hl c List.mem_cons_self).append (SameStreams.flatMap l fun c hc => hl c (List.mem_cons_of_mem _ hc))

/-- The disjoint names of a child's statement's pushes and its proof's. -/
theorem childStmt_proof_disj {x : String} (h1 : x ∈ childStmtNames) (h2 : x ∈ childProofNames) : False := by
  simp only [childStmtNames, List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [childProofNames] at h2

/-- **The children's entries against `childSeg`**: each child's counts, claim lists' entries, deferred claim and DA
digest (`main_loop7`), then each child's `verify_sub` entries (`main_loop8`), agreeing with its pushes, stream by
stream. -/
theorem kidStSegs_honest {bytecode : List K} {iv : Digest256} {s : NodeStatement} {w : NodeWitness} {ex es ep : ℕ → ℕ}
    {px ps pp pv : ℕ → List Pop} {defer : ℕ → List E} {da : ℕ → E × E}
    (h : ∀ c (hc : c < w.children.length),
      gen ^ ex c = Hints.count w.children[c].statement.claims.xmss.length ∧
      gen ^ es c = Hints.count w.children[c].statement.claims.sphincs.length ∧
      gen ^ ep c = Hints.count w.children[c].statement.claims.leanPcs.length ∧
      SameStreams (px c) (Hints.childSlotPushes ((xPlan s w).childSlots.getD c [])) ∧
      SameStreams (ps c) (Hints.childSlotPushes ((sPlan s w).childSlots.getD c [])) ∧
      SameStreams (pp c) (Hints.childSlotPushes ((pPlan s w).childSlots.getD c [])) ∧
      defer c = w.children[c].statement.deferredClaim.toWords ∧
      [(da c).1, (da c).2] = digestCells w.children[c].statement.claims.daDigest ∧
      SameStreams (pv c) (Hints.childHints bytecode iv w.children[c])) :
    SameStreams ((List.range' 0 w.children.length).flatMap (fun c =>
        kidStSeg (ex c) (es c) (ep c) (px c) (ps c) (pp c) (defer c) (da c)) ++
      (List.range' 0 w.children.length).flatMap pv) (childSeg bytecode iv s w) := by
  have hx : (xPlan s w).childSlots.length = w.children.length := by
    have := congrArg List.length (plan_children_lengths s.claims.xmss (w.xmssSignatures.map (·.1))
      (w.children.map (·.statement.claims.xmss)))
    simp only [List.length_map] at this
    exact this
  have hs : (sPlan s w).childSlots.length = w.children.length := by
    have := congrArg List.length (plan_children_lengths s.claims.sphincs (w.sphincsSignatures.map (·.1))
      (w.children.map (·.statement.claims.sphincs)))
    simp only [List.length_map] at this
    exact this
  have hp : (pPlan s w).childSlots.length = w.children.length := by
    have := congrArg List.length (plan_children_lengths s.claims.leanPcs (w.rawLeanPcs.map (·.1) ++ w.mergedLeanPcs.toList)
      (w.children.map (·.statement.claims.leanPcs)))
    simp only [List.length_map] at this
    exact this
  set Z := ((w.children.zip (xPlan s w).childSlots).zip (sPlan s w).childSlots).zip (pPlan s w).childSlots with hZ
  have hlen : Z.length = w.children.length := by simp [hZ, hx, hs, hp]
  -- a child's pushes: its statement's, then its proof's
  let FS : ((Child × List ℕ) × List ℕ) × List ℕ → List Pop := fun (((c, xs), ss), ps) ↦
    ("child_meta", [Hints.count c.statement.claims.xmss.length, Hints.count c.statement.claims.sphincs.length,
        Hints.count c.statement.claims.leanPcs.length]) ::
      (Hints.childSlotPushes xs ++ Hints.childSlotPushes ss ++ Hints.childSlotPushes ps ++
        [("child_defer", c.statement.deferredClaim.toWords), ("child_da", digestCells c.statement.claims.daDigest)])
  let FP : ((Child × List ℕ) × List ℕ) × List ℕ → List Pop := fun (((c, _), _), _) ↦ Hints.childHints bytecode iv c
  have hseg : childSeg bytecode iv s w = Z.flatMap fun x ↦ FS x ++ FP x := by
    rw [childSeg]
    refine List.flatMap_congr fun x _ ↦ ?_
    simp only [FS, FP, List.cons_append, List.append_assoc]
  have hFS : ∀ x, ∀ p ∈ FS x, p.1 ∈ childStmtNames := fun ⟨⟨⟨c, xs⟩, ss⟩, ps⟩ p hp ↦ by
    simp only [FS, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | ((hp | hp) | hp) | rfl | rfl
    · simp [childStmtNames]
    · exact childSlotPushes_names xs p hp
    · exact childSlotPushes_names ss p hp
    · exact childSlotPushes_names ps p hp
    · simp [childStmtNames]
    · simp [childStmtNames]
  have hFP : ∀ x, ∀ p ∈ FP x, p.1 ∈ childProofNames :=
    fun ⟨⟨⟨c, _⟩, _⟩, _⟩ p hp ↦ childHints_names bytecode iv c p hp
  have hsplit : SameStreams (Z.flatMap FS ++ Z.flatMap FP) (Z.flatMap fun x ↦ FS x ++ FP x) :=
    .of_filter fun st ↦ (flatMap_split_filter FS FP (fun x y p hp q hq e ↦
      childStmt_proof_disj (hFS x p hp) (e ▸ hFP y q hq)) st Z).symm
  have hget : ∀ c (hc : c < w.children.length),
      Z[c]? = some (((w.children[c], (xPlan s w).childSlots.getD c []), (sPlan s w).childSlots.getD c []),
        (pPlan s w).childSlots.getD c []) := by
    intro c hc
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hc), List.getElem_zip, List.getElem_zip, List.getElem_zip,
      List.getD_eq_getElem _ _ (by rw [hx]; exact hc), List.getD_eq_getElem _ _ (by rw [hs]; exact hc),
      List.getD_eq_getElem _ _ (by rw [hp]; exact hc)]
  rw [hseg]
  refine SameStreams.trans ?_ hsplit
  rw [flatMap_eq_range FS Z, flatMap_eq_range FP Z, hlen, ← List.range_eq_range']
  refine (SameStreams.flatMap _ fun c hc ↦ ?_).append (SameStreams.flatMap _ fun c hc ↦ ?_)
  · have hc' : c < w.children.length := List.mem_range.mp hc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h c hc'
    rw [hget c hc', Option.map_some, Option.getD_some]
    simp only [kidStSeg, FS, h1, h2, h3, h7, h8]
    exact SameStreams.cons _ (((h4.append h5).append h6).append (SameStreams.refl _))
  · have hc' : c < w.children.length := List.mem_range.mp hc
    rw [hget c hc', Option.map_some, Option.getD_some]
    exact (h c hc').2.2.2.2.2.2.2.2

end
end LeanVM.Guest.B1.Main

/-!
# The children loop with its pops

* `kidStFrom_popsS`: a valid tree of `KidStFrom` (`main_loop7` from child `c` to the count `nk`), its callees'
  predicates giving their entries, pops each child's `kidStSeg` in order;
* `KidStFrom.mono`, `KidPfFrom.mono`: the callees' predicates weakened;
* `kidStPopsH`: the children loop's honest entries, each child's `kidStSeg` at its claim lists' `px c`, `ps c`, `pp c`;
  `kidPfPopsH`: the children's proofs' loop's, each child's `verify_sub`'s `pv c`;
* `mainSegs_kids`: `MainSegs.kids` for `q` popping `kidStPopsH` and `kidPfPopsH`, the claim lists popping the child's
  slots' pushes and `verify_sub` its hints.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.B1 (LowDef CompleteAtDTB CompleteAtDTBR Returns)
open LeanVM.Guest.B1.Digest (valid_holds words_heap monoIs monoIs_sound genMulOk genMul_sound isAddAt add_sound
  atomsIn atoms_of_flat holdsList_flat)

@[expose] public section

section
variable {rd : Reader}

/-- **A valid tree of `KidStFrom` pops each child's `kidStSeg` in order.** -/
theorem kidStFrom_popsS {ex es ep : ℕ → ℕ} {Pxs Pss Pps : ℕ → Tree → Prop} {px ps pp : ℕ → List Pop}
    {defer : ℕ → List E} {da : ℕ → E × E}
    (hpx : ∀ c t, Pxs c t → t.pops coreProgram rd = px c) (hps : ∀ c t, Pss c t → t.pops coreProgram rd = ps c)
    (hpp : ∀ c t, Pps c t → t.pops coreProgram rd = pp c)
    {nk Cr D : ℕ} {rest : List E} (hnk34 : nk < 2 ^ 34) (hnk : rest.getD 0 0 = gen ^ nk)
    (hCr : rest.getD 8 0 = gen ^ Cr) (hD : rest.getD 9 0 = gen ^ D)
    (hmem : ∀ c < nk, (defer c).length = 24 ∧ ReadsAt rd (gen ^ (Cr + 24 * c)) (defer c) ∧
      LoadHolds rd (gen ^ D) (2 * c) (da c).1 ∧ LoadHolds rd (gen ^ D) (2 * c + 1) (da c).2) :
    ∀ m c (t : Tree) (rets : List E), c + m = nk → t.Valid coreProgram rd (gen ^ c :: rest) rets →
      KidStFrom ex es ep Pxs Pss Pps m c t →
      SameStreams (t.pops coreProgram rd) ((List.range' c m).flatMap fun c =>
        kidStSeg (ex c) (es c) (ep c) (px c) (ps c) (pp c) (defer c) (da c)) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; exact h.elim
  | succ m ih =>
  intro c t rets hcm hv hL
  obtain ⟨σ, bufs, ks, rfl, hex, hes, hep, hK⟩ := hL
  obtain ⟨fn0, hf0, hp0, hb⟩ := valid_holds hv
  rw [kidSt_idx] at hf0
  obtain rfl := Option.some.inj hf0
  obtain ⟨fn', hf', -, es', vs, hw, -, -, hkv⟩ := hv
  rw [kidSt_idx] at hf'
  obtain rfl := Option.some.inj hf'
  have hw' : walk σ (fn% «main_loop7»).body = .ret (kidStEvs σ) [] := by
    rw [kidSt_body, ← kidStBody, kidStBody_split]
    exact Main.walk_straight σ [] (kidStPre ++ [kidStTail]) kidStPre_straight
  rw [hw'] at hw
  cases hw
  rw [kidSt_calls σ] at hkv
  -- the valuation
  have hpar : ((List.range 14).map V.n).map σ = gen ^ c :: rest := by rw [← kidSt_params]; exact hp0
  have pr : ∀ i (hi : i < 14), σ (.n i) = (gen ^ c :: rest).getD i 0 := by
    intro i hi
    rw [← hpar, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  have hrest : ((List.range 14).map V.n).tail.map σ = rest := by
    have := congrArg List.tail hpar
    rwa [← List.map_tail] at this
  have h0 : σ (.n (val% «main_loop7» "xc")) = gen ^ c := pr 0 (by omega)
  have h1 : σ (.n (val% «main_loop7» "bound")) = gen ^ nk := (pr 1 (by omega)).trans hnk
  have h9 : σ (.n (val% «main_loop7» "child_carried")) = gen ^ Cr := (pr 9 (by omega)).trans hCr
  have h10 : σ (.n (val% «main_loop7» "da_digests")) = gen ^ D := (pr 10 (by omega)).trans hD
  rw [kidSt_body, holdsList_append] at hb
  obtain ⟨hflat, hmc, hmd, hgn, hg1, hag⟩ := kidSt_chk
  obtain ⟨hall, -⟩ := holdsList_flat _ hflat _ _ hb
  have hat := atoms_of_flat hall
  have hcar : σ (.n (val% «main_loop7» "carried")) = gen ^ (Cr + 24 * c) := by
    rw [monoIs_sound hmc hat, h9, h0, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  have hcda : σ (.n (val% «main_loop7» "child_da")) = gen ^ (D + 2 * c) := by
    rw [monoIs_sound hmd hat, h10, h0, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  have hnext : σ (.n (val% «main_loop7» "s23#4")) = gen ^ (c + 1) := by rw [genMul_sound hgn hat, h0, pow_succ]
  have hguard : σ (.n (val% «main_loop7» "s23#2")) = gen ^ (c + 1) + gen ^ nk := by
    rw [add_sound hag hat, genMul_sound hg1 hat, h0, h1, pow_succ]
  obtain ⟨hdl, hdef, hd0, hd1⟩ := hmem c (by omega)
  have hda : ReadsAt rd (gen ^ (D + 2 * c)) [(da c).1, (da c).2] := by
    intro k hk
    rw [pow_add, loadHolds_mul_gen_pow]
    match k, hk with
    | 0, _ => exact hd0
    | 1, _ => exact hd1
  -- the callees
  obtain ⟨kx, ks', kp, kst, kt, rfl⟩ : ∃ kx ks' kp kst kt, ks = [kx, ks', kp, kst, kt] := by
    have := kidsValid_len hkv
    rw [show (kidStCallList σ).length = 5 from rfl] at this
    match ks, this with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  obtain ⟨-, -, -, -, -, -, hn4, hv4, -, hvt, -⟩ := hkv
  obtain ⟨hTx, hTs, hTp, -, hTt, -⟩ := hK
  have px' := hpx c kx (hTx rfl)
  have ps' := hps c ks' (hTs rfl)
  have pp' := hpp c kp (hTp rfl)
  have pst : kst.pops coreProgram rd = [] := pops_nil_of_noWitness statement_digest_noWit
    (show kst.Valid coreProgram rd _ _ from hv4) hn4 rd
  have pt : SameStreams (kt.pops coreProgram rd) ((List.range' (c + 1) m).flatMap fun c =>
      kidStSeg (ex c) (es c) (ep c) (px c) (ps c) (pp c) (defer c) (da c)) := by
    by_cases h0' : σ (.n (val% «main_loop7» "s23#2")) = 0
    · have hcm' : c + 1 = nk := by
        rw [hguard] at h0'
        exact Digest.gen_pow_inj' (by omega) hnk34 (e_add_eq_zero_iff.mp h0')
      rw [show m = 0 by omega, List.range'_zero, List.flatMap_nil]
      have : (decide (σ (.n (val% «main_loop7» "s23#2")) ≠ 0)) = false := by simpa using h0'
      simp only [this, Bool.false_eq_true, ↓reduceIte] at hvt
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hvt
      exact SameStreams.refl _
    · have ht : (decide (σ (.n (val% «main_loop7» "s23#2")) ≠ 0)) = true := by simpa using h0'
      simp only [ht, ↓reduceIte] at hvt
      rw [kidSt_tail_args, hnext, hrest] at hvt
      exact ih (c + 1) kt [] (by omega) hvt (hTt ht)
  rw [Tree.pops_node kidSt_idx hw', kidStEvs, splice_straight _ kidStPre_straight, kidSt_popS]
  refine (spliceS_sameStreams _ (ks' := [px c, ps c, pp c, [], (List.range' (c + 1) m).flatMap fun c =>
    kidStSeg (ex c) (es c) (ep c) (px c) (ps c) (pp c) (defer c) (da c)]) ?_).trans (SameStreams.of_eq ?_)
  · simp only [Tree.popsKids]
    rw [px', ps', pp', pst]
    exact .cons (SameStreams.refl _) (.cons (SameStreams.refl _) (.cons (SameStreams.refl _)
      (.cons (SameStreams.refl _) (.cons pt .nil))))
  simp only [spliceS, List.headD_cons, List.tail_cons]
  rw [List.range'_succ, List.flatMap_cons, kidStSeg]
  have w1 : Dest.words rd σ (.stack [.n (val% «main_loop7» "child_meta[0]"), .n (val% «main_loop7» "child_meta[1]"), .n (val% «main_loop7» "child_meta[2]")]) =
      [gen ^ ex c, gen ^ es c, gen ^ ep c] := by
    show [σ (.n (val% «main_loop7» "child_meta[0]")), σ (.n (val% «main_loop7» "child_meta[1]")), σ (.n (val% «main_loop7» "child_meta[2]"))] = _
    rw [hex, hes, hep]
  have w2 : Dest.words rd σ (.heap (.n (val% «main_loop7» "carried")) 0 24) = defer c := by
    rw [← hdl]; exact kidSt_words_of_reads σ hcar hdef
  have w3 : Dest.words rd σ (.heap (.n (val% «main_loop7» "child_da")) 0 2) = [(da c).1, (da c).2] :=
    kidSt_words_of_reads σ hcda hda
  rw [w1, w2, w3]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

/-- **`KidStFrom`, the callees' predicates weakened.** -/
theorem KidStFrom.mono {ex es ep : ℕ → ℕ} {Pxs Pss Pps Qxs Qss Qps : ℕ → Tree → Prop}
    (hx : ∀ c t, Pxs c t → Qxs c t) (hs : ∀ c t, Pss c t → Qss c t) (hp : ∀ c t, Pps c t → Qps c t) :
    ∀ m c (t : Tree), KidStFrom ex es ep Pxs Pss Pps m c t → KidStFrom ex es ep Qxs Qss Qps m c t
  | 0, _, _, h => h.elim
  | m + 1, c, _, ⟨σ, bufs, ks, e, hex, hes, hep, hK⟩ =>
    ⟨σ, bufs, ks, e, hex, hes, hep, kidsT_imp hK (.cons (hx c) (.cons (hs c) (.cons (hp c) (.cons (fun _ h => h)
      (.cons (KidStFrom.mono hx hs hp m (c + 1)) .nil)))))⟩

/-- **`KidPfFrom`, the callees' predicates weakened.** -/
theorem KidPfFrom.mono {Pvs Qvs : ℕ → Tree → Prop} (hv : ∀ c t, Pvs c t → Qvs c t) :
    ∀ m c (t : Tree), KidPfFrom Pvs m c t → KidPfFrom Qvs m c t
  | 0, _, _, h => h.elim
  | m + 1, c, _, ⟨σ, bufs, ks, e, hK⟩ =>
    ⟨σ, bufs, ks, e, kidsT_imp hK (.cons (hv c) (.cons (KidPfFrom.mono hv m (c + 1)) .nil))⟩

end

/-- **A tree predicate implied on the memories the callee serves**, from validity. -/
theorem _root_.LeanVM.Guest.B1.CompleteAtDTBR.monoM {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId}
    {Lin : Layout} {args : List E} {Out : List E → Layout → Prop} {B B' : ℕ} {T T' : Reader → Tree → Prop}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hB : B ≤ B')
    (hT : ∀ rd, LowDef k rd → MemL rd Lin → ∀ t rets, t.Valid coreProgram rd args rets → T rd t → T' rd t) :
    CompleteAtDTBR fs cert k f Lin args Out T' B' := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn.trans hB, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hTt⟩ := hr rd hl hm
    ⟨t, ht, hT rd hl (memL_append.mp hm).2 t rets ht.2.1 hTt⟩⟩

/-- **The children's statements' loop's honest entries**: child `c`'s `kidStSeg`, its claim lists' `px c`, `ps c`,
`pp c`. -/
def kidStPopsH (px ps pp : ℕ → List Pop) (s : NodeStatement) (w : NodeWitness) : List Pop :=
  (List.range' 0 w.children.length).flatMap fun c =>
    kidStSeg (hEx w c) (hEs w c) (hEp w c) (px c) (ps c) (pp c) (hKid s w c).defer (hKid s w c).da

/-- **The children's proofs' loop's honest entries**: child `c`'s `verify_sub`'s `pv c`. -/
def kidPfPopsH (pv : ℕ → List Pop) (w : NodeWitness) : List Pop :=
  (List.range' 0 w.children.length).flatMap pv

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- **`MainSegs.kids`**, `q` popping `kidStPopsH` at the child's slots' pushes and `kidPfPopsH` at its hints. -/
theorem mainSegs_kids (hl : GuestLimits s w) {q : MainPops}
    (hq5 : ∀ rd, q.p5 rd = kidStPopsH (fun c => Hints.childSlotPushes ((xPlan s w).childSlots.getD c []))
      (fun c => Hints.childSlotPushes ((sPlan s w).childSlots.getD c []))
      (fun c => Hints.childSlotPushes ((pPlan s w).childSlots.getD c [])) s w)
    (hq6 : ∀ rd, q.p6 rd = kidPfPopsH (fun c => (w.children[c]?.map fun ch => Hints.childHints bytecode iv ch).getD []) w)
    (rd : Reader) :
    SameStreams ((if (hm fs 0 iv s w).nc = 0 then [] else q.p5 rd) ++ (if (hm fs 0 iv s w).nc = 0 then [] else q.p6 rd))
      (childSeg bytecode iv s w) := by
  have h := kidStSegs_honest (bytecode := bytecode) (iv := iv) (s := s) (w := w) (ex := hEx w) (es := hEs w)
    (ep := hEp w)
    (px := fun c => Hints.childSlotPushes ((xPlan s w).childSlots.getD c []))
    (ps := fun c => Hints.childSlotPushes ((sPlan s w).childSlots.getD c []))
    (pp := fun c => Hints.childSlotPushes ((pPlan s w).childSlots.getD c []))
    (pv := fun c => (w.children[c]?.map fun ch => Hints.childHints bytecode iv ch).getD [])
    (defer := fun c => (hKid s w c).defer) (da := fun c => (hKid s w c).da) fun c hc => by
      have hmem := List.getElem_mem hc
      obtain ⟨h1, h2, h3⟩ := hl.childClaimListsBelow2Pow23 _ hmem
      refine ⟨?_, ?_, ?_, SameStreams.refl _, SameStreams.refl _, SameStreams.refl _, hKid_defer hc,
        by rw [hKid_da hc]; rfl, ?_⟩
      · rw [show hEx w c = (hKid s w c).ex from rfl, hKid_ex hc]; exact gen_pow_count (by omega)
      · rw [show hEs w c = (hKid s w c).es from rfl, hKid_es hc]; exact gen_pow_count (by omega)
      · rw [show hEp w c = (hKid s w c).ep from rfl, hKid_ep hc]; exact gen_pow_count (by omega)
      · rw [List.getElem?_eq_getElem hc, Option.map_some, Option.getD_some]
        exact SameStreams.refl _
  split
  · next h0 =>
    have : w.children.length = 0 := h0
    rw [this] at h
    exact h
  · rw [hq5 rd, hq6 rd]
    exact h

end
end LeanVM.Guest.B1.Main

/-!
# The children's proofs' loop with its pops

`kidPf_popS`, `kidPfFrom_popsS`: a valid tree of `KidPfFrom` (`main_loop8` from child `c` to the count `nk`) pops each
child's `verify_sub` entries in order.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest (valid_holds genMulOk genMul_sound isAddAt add_sound atomsIn atoms_of_flat
  holdsList_flat)

@[expose] public section

/-- `main_loop8`'s counter, its successor and its guard, checked by evaluation. -/
theorem kidPf_chk : kidPfPre.all Digest.Stmt.flat = true ∧
    genMulOk (atomsIn kidPfPre) (.n (val% «main_loop8» "s3#4")) (.n (val% «main_loop8» "xc")) = true ∧
    genMulOk (atomsIn kidPfPre) (.n (val% «main_loop8» "s3#1")) (.n (val% «main_loop8» "xc")) = true ∧
    (atomsIn kidPfPre).any (isAddAt (.n (val% «main_loop8» "s3#2")) (.n (val% «main_loop8» "s3#1"))
      (.n (val% «main_loop8» "#0[1]"))) = true := by
  decide +kernel

/-- `main_loop8`'s body pops no entry. -/
theorem kidPf_popS : (kidPfPre ++ [kidPfTail]).filterMap Stmt.popS = [none, none] := by decide +kernel

/-- **A valid tree of `KidPfFrom` pops the children's `verify_sub` entries in order**, `verify_sub`'s trees popping
`pv` stream by stream. -/
theorem kidPfFrom_popsS {rd : Reader} {Pvs : ℕ → Tree → Prop} {pv : ℕ → List Pop}
    (hpv : ∀ c t, Pvs c t → SameStreams (t.pops coreProgram rd) (pv c))
    {nk : ℕ} {rest : List E} (hnk34 : nk < 2 ^ 34) (hnk : rest.getD 0 0 = gen ^ nk) :
    ∀ m c (t : Tree) (rets : List E), c + m = nk → t.Valid coreProgram rd (gen ^ c :: rest) rets →
      KidPfFrom Pvs m c t → SameStreams (t.pops coreProgram rd) ((List.range' c m).flatMap pv) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; exact h.elim
  | succ m ih =>
  intro c t rets hcm hv hL
  obtain ⟨σ, bufs, ks, rfl, hK⟩ := hL
  obtain ⟨fn0, hf0, hp0, hb⟩ := valid_holds hv
  rw [kidPf_idx] at hf0
  obtain rfl := Option.some.inj hf0
  obtain ⟨fn', hf', -, es', vs, hw, -, -, hkv⟩ := hv
  rw [kidPf_idx] at hf'
  obtain rfl := Option.some.inj hf'
  have hw' : walk σ (fn% «main_loop8»).body = .ret (kidPfEvs σ) [] := kidPf_walk σ
  rw [hw'] at hw
  cases hw
  rw [kidPf_calls σ] at hkv
  -- the valuation
  have hpar : ((List.range 7).map V.n).map σ = gen ^ c :: rest := by rw [← kidPf_params]; exact hp0
  have pr : ∀ i (hi : i < 7), σ (.n i) = (gen ^ c :: rest).getD i 0 := by
    intro i hi
    rw [← hpar, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  have hrest : ((List.range 7).map V.n).tail.map σ = rest := by
    have := congrArg List.tail hpar
    rwa [← List.map_tail] at this
  have h0 : σ (.n (val% «main_loop8» "xc")) = gen ^ c := pr 0 (by omega)
  have h1 : σ (.n (val% «main_loop8» "#0[1]")) = gen ^ nk := (pr 1 (by omega)).trans hnk
  rw [kidPf_body, holdsList_append] at hb
  obtain ⟨hflat, hg4, hg1, ha2⟩ := kidPf_chk
  obtain ⟨hall, -⟩ := holdsList_flat _ hflat _ _ hb
  have hat := atoms_of_flat hall
  have hnext : σ (.n (val% «main_loop8» "s3#4")) = gen ^ (c + 1) := by rw [genMul_sound hg4 hat, h0, pow_succ]
  have hguard : σ (.n (val% «main_loop8» "s3#2")) = gen ^ (c + 1) + gen ^ nk := by
    rw [add_sound ha2 hat, genMul_sound hg1 hat, h0, h1, pow_succ]
  -- the callees
  obtain ⟨kv, kt, rfl⟩ : ∃ kv kt, ks = [kv, kt] := by
    have := kidsValid_len hkv
    simp only [kidPfCallList, List.length_cons, List.length_nil] at this
    match ks, this with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  obtain ⟨-, -, -, hvt, -⟩ := hkv
  obtain ⟨hTv, hTt, -⟩ := hK
  have pv' := hpv c kv (hTv rfl)
  have pt : SameStreams (kt.pops coreProgram rd) ((List.range' (c + 1) m).flatMap pv) := by
    by_cases h0' : σ (.n (val% «main_loop8» "s3#2")) = 0
    · have hcm' : c + 1 = nk := by
        rw [hguard] at h0'
        exact Digest.gen_pow_inj' (by omega) hnk34 (e_add_eq_zero_iff.mp h0')
      rw [show m = 0 by omega, List.range'_zero, List.flatMap_nil]
      have : (decide (σ (.n (val% «main_loop8» "s3#2")) ≠ 0)) = false := by simpa using h0'
      simp only [this, Bool.false_eq_true, ↓reduceIte] at hvt
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hvt
      exact SameStreams.refl _
    · have ht : (decide (σ (.n (val% «main_loop8» "s3#2")) ≠ 0)) = true := by simpa using h0'
      simp only [ht, ↓reduceIte] at hvt
      rw [show kidPfTailArgs.map σ = σ (.n (val% «main_loop8» "s3#4")) :: ((List.range 7).map V.n).tail.map σ from rfl,
        hnext, hrest] at hvt
      exact ih (c + 1) kt [] (by omega) hvt (hTt ht)
  rw [Tree.pops_node kidPf_idx hw', kidPfEvs, splice_straight _ kidPfPre_straight, kidPf_popS]
  refine (spliceS_sameStreams _ (ks' := [pv c, (List.range' (c + 1) m).flatMap pv]) ?_).trans (SameStreams.of_eq ?_)
  · simp only [Tree.popsKids]
    exact .cons pv' (.cons pt .nil)
  simp only [spliceS, List.headD_cons, List.tail_cons]
  rw [List.range'_succ, List.flatMap_cons]
  simp only [List.append_nil]

end
end LeanVM.Guest.B1.Main
