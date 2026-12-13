/-
  Guest.Functions.Main.L5RPops

  The entries every valid tree of `main`'s children loop (`main_loop4`) of the honest shape pops:
  per child, its counts (`child_meta`), its two claim lists' digests', its deferred claim
  (`child_defer`) and DA digest (`child_da`) as the memory holds them, `verify_sub`'s. Then the loop
  on route R: `MainGoalsRR.l5` from its callees' trees on the memory (`mainGoalL5TBR`), each
  child's claim lists popping their entries and `verify_sub` the child's hints, stream by stream; and `MainSegs.kids`.
-/

module

import Guest.ValRef
import Guest.Data.ValNames.main_loop4
public import Guest.Functions.Main.MainPushes
public import Guest.Functions.Main.MainPopsSR
public import Guest.Functions.Main.MainGoalsDvT
import Guest.Functions.Main.MainGoalsG
public import Guest.Functions.Main.MainHonestBudgetB
public import Guest.Functions.Main.MainHonestBudgetBR
public import Guest.Data.NameStrings
public import Guest.Functions.Da.DaPops
public import Guest.Functions.Main.MainGoalsHL5T
public import Guest.Functions.Main.MainPops
import Guest.Functions.Main.MainNoWit
import Guest.Functions.Digest.ClaimPops
import Guest.CompletenessBounds.BoundedR
import Guest.Functions.Digest.Range
import Guest.Value.FieldBits
import Guest.Value.Bits
import Clean.Circuit.Explicit

/-!
# The children loop's pops

* `l5Seg`: child `c`'s entries, its callees' given;
* `l5_popS`, `l5_chk`: `main_loop4`'s body's skeleton of entries and the products its proof reads, by the kernel.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.Digest (valid_holds words_heap monoIs monoIs_sound genMulOk genMul_sound isAddAt add_sound
  atomsIn atoms_of_flat holdsList_flat)

@[expose] public section

variable {rd : Reader}

/-- **Child `c`'s entries in `main_loop4`**: its counts, its claim lists' digests' `px`, `ps`, its deferred claim and DA
digest, `verify_sub`'s `pv`. -/
def l5Seg (ex es : ℕ) (px ps : List Pop) (defer : List E) (da : E × E) (pv : List Pop) : List Pop :=
  ("child_meta", [gen ^ ex, gen ^ es]) :: (px ++ ps ++ [("child_defer", defer), ("child_da", [da.1, da.2])] ++ pv)

theorem l5_popS : (l5Pre ++ [l5Tail]).filterMap Stmt.popS = [some ("child_meta", .stack [.n (val% «main_loop4» "child_meta[0]"), .n (val% «main_loop4» "child_meta[1]")]), none, none,
    some ("child_defer", .heap (.n (val% «main_loop4» "carried")) 0 24), some ("child_da", .heap (.n (val% «main_loop4» "child_da")) 0 2), none, none, none] := by
  decide +kernel

theorem l5_chk : l5Pre.all Digest.Stmt.flat = true ∧ monoIs (atomsIn l5Pre) (.n (val% «main_loop4» "carried")) (.n (val% «main_loop4» "child_carried")) (.n (val% «main_loop4» "xc")) 24 = true ∧
    monoIs (atomsIn l5Pre) (.n (val% «main_loop4» "child_da")) (.n (val% «main_loop4» "da_digests")) (.n (val% «main_loop4» "xc")) 2 = true ∧ genMulOk (atomsIn l5Pre) (.n (val% «main_loop4» "s21#4")) (.n (val% «main_loop4» "xc")) = true ∧
    genMulOk (atomsIn l5Pre) (.n (val% «main_loop4» "s21#1")) (.n (val% «main_loop4» "xc")) = true ∧ (atomsIn l5Pre).any (isAddAt (.n (val% «main_loop4» "s21#2")) (.n (val% «main_loop4» "s21#1")) (.n (val% «main_loop4» "bound"))) = true := by
  decide +kernel

/-- A heap destination through `g^a` of a run the memory holds reads the run. -/
theorem l5_words_of_reads (σ : Val) {p : V} {a : ℕ} (hp : σ p = gen ^ a) {L : List E} (h : ReadsAt rd (gen ^ a) L) :
    Dest.words rd σ (.heap p 0 L.length) = L := by
  rw [words_heap σ hp]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, Nat.zero_add]
  obtain ⟨-, hl⟩ := h k h2
  rw [gen_pow_eq_ofK, addr_ofK] at hl
  rw [hl]
  rfl

theorem l5_tail_args (σ : Val) :
    ([V.n (val% «main_loop4» "s21#4"), .n (val% «main_loop4» "bound"), .n (val% «main_loop4» "written"),
      .n (val% «main_loop4» "lx_table"), .n (val% «main_loop4» "cover"), .n (val% «main_loop4» "lx_slots_g"),
      .n (val% «main_loop4» "lean_sphincs_table"), .n (val% «main_loop4» "sp_cover"),
      .n (val% «main_loop4» "lean_sphincs_slots_g"), .n (val% «main_loop4» "child_carried"),
      .n (val% «main_loop4» "da_digests"), .n (val% «main_loop4» "iv_0"), .n (val% «main_loop4» "iv_1"),
      .n (val% «main_loop4» "child_pi"), .n (val% «main_loop4» "g_squares"),
      .n (val% «main_loop4» "child_fresh")] : List V).map σ =
      σ (.n (val% «main_loop4» "s21#4")) :: ((List.range 16).map V.n).tail.map σ := rfl

end
end LeanVM.Guest.Functions.Main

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

namespace LeanVM.Guest.Functions.Da

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Digest
open LeanVM.Guest.Functions (CompleteAtDTB Returns)
open Common.KeccakHash

@[expose] public section

/-- The check's entries on a witness `w`, its challenge `z`: its blob count, its challenge, its blobs' cells. -/
def daPopsW (z : E) (w : LeanVM.Da.MatrixWitness) : List Pop :=
  ("da_n_blobs", [gen ^ w.rows.length]) :: ("da_challenge", [z]) :: daSymPops w

variable {fs SB SK : FnId → ℕ} (cert : FnId → V → ℕ)

/-- **`da_verify` is complete, placed, on a witness opening `(root, z)`, by a tree of its honest shape whose valid
instances pop its hints**, within `dvB`. -/
theorem da_verify_completeAtTBP (hrf : Lift.RunsFit fs cert) {w : LeanVM.Da.MatrixWitness}
    {root : Common.Digest256} {z : E} (hw : w.Opens root z) (hS : DvStaticB fs SB SK)
    {Lin : Functions.Main.Layout} {tb : ℕ} (hbt : ∀ rd, Functions.Main.MemL rd Lin → CountWords rd (gen ^ tb))
    (hbr : ∀ v ≤ LeanDa.maxRows, Functions.Main.RegionL Lin (tb + v)) :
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
  refine (dv_completeAtB_z fs cert hrf hS hr1 hw.2.1 hL hsl (wDot hw) hbt hbr).mono le_rfl
    fun t ht => ⟨dvNH_of_zC ht, fun rd args rets hv => ?_⟩
  obtain ⟨k3, args3, v3, t3, e⟩ := dv_pops hr1 hr ht hv
  rw [e, blobL_pops (fun j tc args' rets' _ htc hv' => blob_pops (hsl j) htc hv') _ 0 k3 args3 [] (by omega) t3 v3,
    daPopsW, daSymPops, List.range_eq_range']

end
end LeanVM.Guest.Functions.Da

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
  Common.Parameters
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.Functions (LowDef CompleteAtDTB CompleteAtDTBR Returns)
open LeanVM.Guest.Functions.Da (reads_of_memL wLog)

@[expose] public section

/-- **The tree within the bound**: a `CompleteAtDTBR` tree's words are its size, at most `B`. -/
theorem _root_.LeanVM.Guest.Functions.CompleteAtDTBR.with_total {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ}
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
    {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.pd rd = daPopsH w) : (hm fs fp iv s w).nd = 1 →
    CompleteAtDTBR fs cert 20 fn_idx% «da_verify» (hLmain fs fp iv s w) [(hm fs fp iv s w).tabsW]
      (Returns (hm fs fp iv s w).daR) (mainPredsHP fs SB SK Bv Pvs iv s w q).Pd (mainBsH fs SB SK Bv s w).Bd :=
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
          (hm fs fp iv s w).a406, (hm fs fp iv s w).a417,
          (hm fs fp iv s w).et * word 133823759239872512 0] (Returns [])
        (fun rd t => aggHonest (hm fs fp iv s w).nc w.batchingHints t ∧
          t.pops coreProgram rd = Hints.batchPushes w.batchingHints)
        (aggB fs SB SK (hm fs fp iv s w).nc) := fun h0 =>
  (mainGoalAgTBRE fs fp cert SB SK hrf hri h26 h27 hbs hbl hrel hl h0).mono le_rfl fun _ _ h => h.1

/-- **`MainGoalsRR.ag`**, `q` popping the batching's hints. -/
theorem mainGoalsRR_ag (hbl : bytecode.length = 2 ^ 23) (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hrf : Lift.RunsFit fs cert) (hri : RunsInj cert) {SB SK : FnId → ℕ} {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.pa rd = Hints.batchPushes w.batchingHints) : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp iv s w)
      [gen ^ (hm fs fp iv s w).nc, (hm fs fp iv s w).a394, (hm fs fp iv s w).a400,
        (hm fs fp iv s w).a406, (hm fs fp iv s w).a417,
          (hm fs fp iv s w).et * word 133823759239872512 0] (Returns [])
      (mainPredsHP fs SB SK Bv Pvs iv s w q).Pa (mainBsH fs SB SK Bv s w).Ba := fun h0 =>
  (mainGoalAgTBR fs cert fp SB SK hrf hri hS.l26 hS.l27 hS.bs hbl hn hl h0).with_total.mono le_rfl
    fun rd _ h => ⟨⟨h.1.1, h.2⟩, h.1.2.trans (hq rd).symm⟩

/-- **`MainGoalsRR.ag`, every node exact**, `q` popping the batching's hints. -/
theorem mainGoalsRR_agE (hbl : bytecode.length = 2 ^ 23) (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hrf : Lift.RunsFit fs cert) (hri : RunsInj cert) {SB SK : FnId → ℕ} {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.pa rd = Hints.batchPushes w.batchingHints) : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp iv s w)
      [gen ^ (hm fs fp iv s w).nc, (hm fs fp iv s w).a394, (hm fs fp iv s w).a400,
        (hm fs fp iv s w).a406, (hm fs fp iv s w).a417,
          (hm fs fp iv s w).et * word 133823759239872512 0] (Returns [])
      (fun rd t => (mainPredsHP fs SB SK Bv Pvs iv s w q).Pa rd t ∧ t.Every (ExactAt coreProgram rd))
      (mainBsH fs SB SK Bv s w).Ba := fun h0 =>
  (mainGoalAgTBRE fs fp cert SB SK hrf hri hS.l26 hS.l27 hS.bs hbl hn hl h0).with_total.mono le_rfl
    fun rd _ h => ⟨⟨⟨h.1.1.1, h.2⟩, h.1.1.2.trans (hq rd).symm⟩, h.1.2⟩

end
end LeanVM.Guest.Functions.Main
/-!
# The children loop against the honest pushes

* `flatMap_eq_range`: a list's `flatMap` is its entries' by index;
* `l5Segs_honest`: the children's `l5Seg`s, each child's counts, claim lists' entries, deferred claim, DA digest and `verify_sub`'s entries agreeing with its pushes, agree with `childSeg` stream by stream.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node Common Common.Parameters
open Common.KeccakHash
open Common.KeccakHash (digestCells)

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

/-- **The children's entries against `childSeg`**: each child's counts, claim lists' entries, deferred claim, DA
digest and `verify_sub`'s entries agreeing with its pushes, the loop's agree with the children's segment, stream by
stream. -/
theorem l5Segs_honest {bytecode : List K} {iv : Digest256} {s : NodeStatement} {w : NodeWitness} {ex es : ℕ → ℕ}
    {px ps pv : ℕ → List Pop} {defer : ℕ → List E} {da : ℕ → E × E}
    (h : ∀ c (hc : c < w.children.length),
      gen ^ ex c = Hints.count w.children[c].statement.claims.xmss.length ∧
      gen ^ es c = Hints.count w.children[c].statement.claims.sphincs.length ∧
      SameStreams (px c) (Hints.childSlotPushes ((xPlan s w).childSlots.getD c [])) ∧
      SameStreams (ps c) (Hints.childSlotPushes ((sPlan s w).childSlots.getD c [])) ∧
      defer c = w.children[c].statement.deferredClaim.toWords ∧
      [(da c).1, (da c).2] = digestCells w.children[c].statement.claims.daDigest ∧
      SameStreams (pv c) (Hints.childHints bytecode iv w.children[c])) :
    SameStreams ((List.range' 0 w.children.length).flatMap fun c =>
      l5Seg (ex c) (es c) (px c) (ps c) (defer c) (da c) (pv c)) (childSeg bytecode iv s w) := by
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
  have hlen : ((w.children.zip (xPlan s w).childSlots).zip (sPlan s w).childSlots).length = w.children.length := by
    simp [hx, hs]
  rw [childSeg, flatMap_eq_range _ ((w.children.zip (xPlan s w).childSlots).zip (sPlan s w).childSlots), hlen,
    ← List.range_eq_range']
  refine SameStreams.flatMap _ fun c hc => ?_
  have hc' : c < w.children.length := List.mem_range.mp hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h c hc'
  have e : ((w.children.zip (xPlan s w).childSlots).zip (sPlan s w).childSlots)[c]? =
      some ((w.children[c], (xPlan s w).childSlots.getD c []), (sPlan s w).childSlots.getD c []) := by
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hc'), List.getElem_zip, List.getElem_zip,
      List.getD_eq_getElem _ _ (by rw [hx]; exact hc'), List.getD_eq_getElem _ _ (by rw [hs]; exact hc')]
  rw [e, Option.map_some, Option.getD_some]
  simp only [l5Seg, h1, h2, h5, h6, List.cons_append]
  exact SameStreams.cons _ (((h3.append h4).append (SameStreams.refl _)).append h7)

end
end LeanVM.Guest.Functions.Main
/-!
# The children loop with its pops

* `l5From_popsS`: a valid tree of `L5From` (`main_loop4` from child `c` to the count `nk`), its callees' predicates giving their entries, pops each child's `l5Seg` in order, `verify_sub`'s trees popping their entries stream by stream;
* `L5From.mono`: the callees' predicates weakened;
* `l5PopsH`: the children loop's honest entries, each child's `l5Seg` at its claim lists' `px c`, `ps c` and
  `verify_sub`'s `pv c`;
* `mainSegs_kids`: `MainSegs.kids` for `q` popping `l5PopsH`, the claim lists popping the child's slots' pushes and
  `verify_sub` its hints.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
  Common.Parameters
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.Functions (LowDef CompleteAtDTB CompleteAtDTBR Returns)
open LeanVM.Guest.Functions.Digest (valid_holds words_heap monoIs monoIs_sound genMulOk genMul_sound isAddAt add_sound
  atomsIn atoms_of_flat holdsList_flat)

@[expose] public section

section
variable {rd : Reader}

/-- **A valid tree of `L5From` pops each child's `l5Seg` in order**, `verify_sub`'s trees popping
`pv` stream by stream. -/
theorem l5From_popsS {ex es : ℕ → ℕ} {Pxs Pss Pvs : ℕ → Tree → Prop} {px ps pv : ℕ → List Pop}
    {defer : ℕ → List E} {da : ℕ → E × E}
    (hpx : ∀ c t, Pxs c t → t.pops coreProgram rd = px c) (hps : ∀ c t, Pss c t → t.pops coreProgram rd = ps c)
    (hpv : ∀ c t, Pvs c t → SameStreams (t.pops coreProgram rd) (pv c))
    {nk Cr D : ℕ} {rest : List E} (hnk34 : nk < 2 ^ 34) (hnk : rest.getD 0 0 = gen ^ nk)
    (hCr : rest.getD 8 0 = gen ^ Cr) (hD : rest.getD 9 0 = gen ^ D)
    (hmem : ∀ c < nk, (defer c).length = 24 ∧ ReadsAt rd (gen ^ (Cr + 24 * c)) (defer c) ∧
      LoadHolds rd (gen ^ D) (2 * c) (da c).1 ∧ LoadHolds rd (gen ^ D) (2 * c + 1) (da c).2) :
    ∀ m c (t : Tree) (rets : List E), c + m = nk → t.Valid coreProgram rd (gen ^ c :: rest) rets →
      L5From ex es Pxs Pss Pvs m c t →
      SameStreams (t.pops coreProgram rd) ((List.range' c m).flatMap fun c =>
        l5Seg (ex c) (es c) (px c) (ps c) (defer c) (da c) (pv c)) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; exact h.elim
  | succ m ih =>
  intro c t rets hcm hv hL
  obtain ⟨σ, bufs, ks, rfl, h18, h19, hcl, hK⟩ := hL
  obtain ⟨fn0, hf0, hp0, hb⟩ := valid_holds hv
  rw [find_l5] at hf0
  obtain rfl := Option.some.inj hf0
  obtain ⟨fn', hf', -, es', vs, hw, -, -, hkv⟩ := hv
  rw [find_l5] at hf'
  obtain rfl := Option.some.inj hf'
  have hw' : walk σ (coreProgram.getD idx% «main_loop4» default).body = .ret (l5Evs σ) [] := by
    rw [l5_body, ← l5Body, l5Body_split]
    exact Main.walk_straight σ [] (l5Pre ++ [l5Tail]) l5Pre_straight
  rw [hw'] at hw
  cases hw
  rw [hcl] at hkv
  -- the valuation
  have hpar : ((List.range 16).map V.n).map σ = gen ^ c :: rest := by rw [← l5_params]; exact hp0
  have pr : ∀ i (hi : i < 16), σ (.n i) = (gen ^ c :: rest).getD i 0 := by
    intro i hi
    rw [← hpar, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  have hrest : ((List.range 16).map V.n).tail.map σ = rest := by
    have := congrArg List.tail hpar
    rwa [← List.map_tail] at this
  have h0 : σ (.n (val% «main_loop4» "xc")) = gen ^ c := pr 0 (by omega)
  have h1 : σ (.n (val% «main_loop4» "bound")) = gen ^ nk := (pr 1 (by omega)).trans hnk
  have h9 : σ (.n (val% «main_loop4» "child_carried")) = gen ^ Cr := (pr 9 (by omega)).trans hCr
  have h10 : σ (.n (val% «main_loop4» "da_digests")) = gen ^ D := (pr 10 (by omega)).trans hD
  rw [l5_body, holdsList_append] at hb
  obtain ⟨hflat, hm33, hm35, hg55, hg52, ha53⟩ := l5_chk
  obtain ⟨hall, -⟩ := holdsList_flat _ hflat _ _ hb
  have hat := atoms_of_flat hall
  have h33 : σ (.n (val% «main_loop4» "carried")) = gen ^ (Cr + 24 * c) := by
    rw [monoIs_sound hm33 hat, h9, h0, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  have h35 : σ (.n (val% «main_loop4» "child_da")) = gen ^ (D + 2 * c) := by
    rw [monoIs_sound hm35 hat, h10, h0, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  have h55 : σ (.n (val% «main_loop4» "s21#4")) = gen ^ (c + 1) := by rw [genMul_sound hg55 hat, h0, pow_succ]
  have h53 : σ (.n (val% «main_loop4» "s21#2")) = gen ^ (c + 1) + gen ^ nk := by
    rw [add_sound ha53 hat, genMul_sound hg52 hat, h0, h1, pow_succ]
  obtain ⟨hdl, hdef, hd0, hd1⟩ := hmem c (by omega)
  have hda : ReadsAt rd (gen ^ (D + 2 * c)) [(da c).1, (da c).2] := by
    intro k hk
    rw [pow_add, loadHolds_mul_gen_pow]
    match k, hk with
    | 0, _ => exact hd0
    | 1, _ => exact hd1
  -- the callees
  obtain ⟨kx, ks', kst, kv, kt, rfl⟩ : ∃ kx ks' kst kv kt, ks = [kx, ks', kst, kv, kt] := by
    have := kidsValid_len hkv
    simp only [l5CallList, List.length_cons, List.length_nil] at this
    match ks, this with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  obtain ⟨-, -, -, -, hn3, hv3, -, -, -, hvt, -⟩ := hkv
  obtain ⟨hTx, hTs, -, hTv, hTt, -⟩ := hK
  have px' := hpx c kx (hTx rfl)
  have ps' := hps c ks' (hTs rfl)
  have pv' := hpv c kv (hTv rfl)
  have pst : kst.pops coreProgram rd = [] := pops_nil_of_noWitness statement_digest_noWit
    (show kst.Valid coreProgram rd _ _ from hv3) hn3 rd
  have pt : SameStreams (kt.pops coreProgram rd) ((List.range' (c + 1) m).flatMap fun c =>
      l5Seg (ex c) (es c) (px c) (ps c) (defer c) (da c) (pv c)) := by
    by_cases h0' : σ (.n (val% «main_loop4» "s21#2")) = 0
    · have hcm' : c + 1 = nk := by
        rw [h53] at h0'
        exact Digest.gen_pow_inj' (by omega) hnk34 (e_add_eq_zero_iff.mp h0')
      rw [show m = 0 by omega, List.range'_zero, List.flatMap_nil]
      have : (decide (σ (.n (val% «main_loop4» "s21#2")) ≠ 0)) = false := by simpa using h0'
      simp only [this, Bool.false_eq_true, ↓reduceIte] at hvt
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hvt
      exact SameStreams.refl _
    · have ht : (decide (σ (.n (val% «main_loop4» "s21#2")) ≠ 0)) = true := by simpa using h0'
      simp only [ht, ↓reduceIte] at hvt
      rw [l5_tail_args, h55, hrest] at hvt
      exact ih (c + 1) kt [] (by omega) hvt (hTt ht)
  rw [Tree.pops_node (find_l5) hw', l5Evs, splice_straight _ l5Pre_straight, l5_popS]
  refine (spliceS_sameStreams _ (ks' := [px c, ps c, [], pv c, (List.range' (c + 1) m).flatMap fun c =>
    l5Seg (ex c) (es c) (px c) (ps c) (defer c) (da c) (pv c)]) ?_).trans (SameStreams.of_eq ?_)
  · simp only [Tree.popsKids]
    rw [px', ps', pst]
    exact .cons (SameStreams.refl _) (.cons (SameStreams.refl _) (.cons (SameStreams.refl _) (.cons pv'
      (.cons pt .nil))))
  simp only [spliceS, List.headD_cons, List.tail_cons]
  rw [List.range'_succ, List.flatMap_cons, l5Seg]
  have w1 : Dest.words rd σ (.stack [.n (val% «main_loop4» "child_meta[0]"), .n (val% «main_loop4» "child_meta[1]")]) = [gen ^ ex c, gen ^ es c] := by
    show [σ (.n (val% «main_loop4» "child_meta[0]")), σ (.n (val% «main_loop4» "child_meta[1]"))] = _
    rw [h18, h19]
  have w2 : Dest.words rd σ (.heap (.n (val% «main_loop4» "carried")) 0 24) = defer c := by
    rw [← hdl]; exact l5_words_of_reads σ h33 hdef
  have w3 : Dest.words rd σ (.heap (.n (val% «main_loop4» "child_da")) 0 2) = [(da c).1, (da c).2] :=
    l5_words_of_reads σ h35 hda
  rw [w1, w2, w3]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

/-- **`L5From`, the callees' predicates weakened.** -/
theorem L5From.mono {ex es : ℕ → ℕ} {Pxs Pss Pvs Qxs Qss Qvs : ℕ → Tree → Prop}
    (hx : ∀ c t, Pxs c t → Qxs c t) (hs : ∀ c t, Pss c t → Qss c t) (hv : ∀ c t, Pvs c t → Qvs c t) :
    ∀ m c (t : Tree), L5From ex es Pxs Pss Pvs m c t → L5From ex es Qxs Qss Qvs m c t
  | 0, _, _, h => h.elim
  | m + 1, c, _, ⟨σ, bufs, ks, e, h18, h19, hcl, hK⟩ =>
    ⟨σ, bufs, ks, e, h18, h19, hcl, kidsT_imp hK (.cons (hx c) (.cons (hs c) (.cons (fun _ h => h)
      (.cons (hv c) (.cons (L5From.mono hx hs hv m (c + 1)) .nil)))))⟩

end

/-- **A tree predicate implied on the memories the callee serves**, from validity. -/
theorem _root_.LeanVM.Guest.Functions.CompleteAtDTBR.monoM {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId}
    {Lin : Layout} {args : List E} {Out : List E → Layout → Prop} {B B' : ℕ} {T T' : Reader → Tree → Prop}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hB : B ≤ B')
    (hT : ∀ rd, LowDef k rd → MemL rd Lin → ∀ t rets, t.Valid coreProgram rd args rets → T rd t → T' rd t) :
    CompleteAtDTBR fs cert k f Lin args Out T' B' := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn.trans hB, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hTt⟩ := hr rd hl hm
    ⟨t, ht, hT rd hl (memL_append.mp hm).2 t rets ht.2.1 hTt⟩⟩

/-- **The children loop's honest entries**: child `c`'s `l5Seg`, its claim lists' `px c`, `ps c`, `verify_sub`'s
`pv c`. -/
def l5PopsH (px ps pv : ℕ → List Pop) (s : NodeStatement) (w : NodeWitness) : List Pop :=
  (List.range' 0 w.children.length).flatMap fun c =>
    l5Seg (hEx w c) (hEs w c) (px c) (ps c) (hKid s w c).defer (hKid s w c).da (pv c)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- **`MainSegs.kids`**, `q` popping `l5PopsH` at the child's slots' pushes and its hints. -/
theorem mainSegs_kids (hl : GuestLimits s w) {q : MainPops}
    (hq : ∀ rd, q.p5 rd = l5PopsH (fun c => Hints.childSlotPushes ((xPlan s w).childSlots.getD c []))
      (fun c => Hints.childSlotPushes ((sPlan s w).childSlots.getD c []))
      (fun c => (w.children[c]?.map fun ch => Hints.childHints bytecode iv ch).getD []) s w)
    (rd : Reader) :
    SameStreams (if (hm fs 0 iv s w).nc = 0 then [] else q.p5 rd)
      (childSeg bytecode iv s w) := by
  have h := l5Segs_honest (bytecode := bytecode) (iv := iv) (s := s) (w := w) (ex := hEx w) (es := hEs w)
    (px := fun c => Hints.childSlotPushes ((xPlan s w).childSlots.getD c []))
    (ps := fun c => Hints.childSlotPushes ((sPlan s w).childSlots.getD c []))
    (pv := fun c => (w.children[c]?.map fun ch => Hints.childHints bytecode iv ch).getD [])
    (defer := fun c => (hKid s w c).defer) (da := fun c => (hKid s w c).da) fun c hc => by
      have hmem := List.getElem_mem hc
      have h1 := (hl.childClaimListsBelow2Pow23 _ hmem).1
      have h2 := (hl.childClaimListsBelow2Pow23 _ hmem).2
      refine ⟨?_, ?_, SameStreams.refl _, SameStreams.refl _, hKid_defer hc, by rw [hKid_da hc]; rfl, ?_⟩
      · rw [show hEx w c = (hKid s w c).ex from rfl, hKid_ex hc]; exact gen_pow_count (by omega)
      · rw [show hEs w c = (hKid s w c).es from rfl, hKid_es hc]; exact gen_pow_count (by omega)
      · rw [List.getElem?_eq_getElem hc, Option.map_some, Option.getD_some]
        exact SameStreams.refl _
  split
  · next h0 =>
    have : w.children.length = 0 := h0
    rw [this] at h
    exact h
  · rw [hq rd]
    exact h

end
end LeanVM.Guest.Functions.Main
