/-
  LeanVM.Guest.B1.Main.MainGoalsK

  `main`'s claim lists' digests, `da_verify`, `aggregate_claims` and `statement_digest` on its honest run, their trees
  exact and `KO`: decorated on their token-access cells and covered by owners.
-/

module

public import LeanVM.Guest.B1.Main.MainKO
public import LeanVM.Guest.B1.Main.MainGoalsClR
public import LeanVM.Guest.B1.Main.L5RPops
import LeanVM.Guest.B1.Digest.ClaimOwnK
import LeanVM.Guest.B1.Da.DaCover
import LeanVM.Guest.B1.Main.AggKindsGuest
import LeanVM.Guest.B1.Digest.StatementKO
import LeanVM.Guest.B1.Main.KidCoverAt
import LeanVM.Guest.B1.Main.KidCoverAtB
import LeanVM.Guest.B1.Main.DigestCells
import LeanVM.Guest.B1.Main.MainGoalsF
import LeanVM.Guest.B1.Main.MainGoalsG
import LeanVM.Guest.B1.Main.MainGoalsHKid
import LeanVM.Guest.B1.Main.AggComplete
import LeanVM.Guest.B1.Da.DaPops
import LeanVM.Guest.Batch.Node
import LeanVM.Guest.Budget.BoundedE
import LeanVM.Guest.Budget.BoundedR
import LeanVM.Guest.Exact.FreeMain
import LeanVM.Guest.Value.Bits

/-!
# `main`'s callees on the honest run, `KO`

`MainKHyp`'s fields whose callees are not `main_loop2`, `main_loop3` or the children's loop, at
`(mainPredsHP …).withExact.withKO`:

* `mainGoalClXK`, `mainGoalClSK`: the claim lists' digests (`claim_list_digest_completeAtTBKO`, its tree owning its
  records);
* `mainGoalsRR_dvK`: `da_verify` (`dv_completeAtB_zGC`, decorated over every heap and covered);
* `mainGoalsRR_agK`: `aggregate_claims` (`aggregate_claims_completeAtTBRKG`, an owner);
* `mainGoalStK`: `statement_digest` (`statement_digest_kspec`), its returns the statement's digest.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **A callee's predicate with a fact of each of its valid trees**, on the memories it serves, at its returns. -/
theorem CompleteAtDTBR.andValidMem {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId}
    {Lin : Main.Layout} {args : List E} {Out : List E → Main.Layout → Prop} {T : Reader → Tree → Prop}
    {X : Tree → Prop} {B : ℕ} (h : CompleteAtDTBR fs cert k f Lin args Out T B)
    (hX : ∀ rd, LowDef k rd → Main.MemL rd Lin → ∀ t rets Lout, Out rets Lout → t.name = f →
      t.Valid coreProgram rd args rets → X t) :
    CompleteAtDTBR fs cert k f Lin args Out (fun rd t => T rd t ∧ X t) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hT⟩ := hr rd hl hm
    ⟨t, ht, hT, hX rd hl (Main.memL_append.mp hm).2 t rets Lout ho ht.1 ht.2.1⟩⟩

end
end LeanVM.Guest.B1

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest
open LeanVM.Protocol.KeccakHash (digestCells)
open LeanVM.Guest.B1 (CompleteAtDTB Returns)

@[expose] public section

variable {fs SB SK : FnId → ℕ} (cert : FnId → V → ℕ)

/-- **`da_verify_completeAtTBP`, its tree decorated over every heap and covered.** -/
theorem da_verify_completeAtTBPK (hrf : Lift.RunsFit fs cert) {w : LeanVM.Da.MatrixWitness}
    {root : LeanVM.Protocol.Digest256} {z : E} (hw : w.Opens root z) (hS : DvStaticB fs SB SK)
    {Lin : B1.Main.Layout} {tb : ℕ} (hbt : ∀ rd, B1.Main.MemL rd Lin → CountWords rd (gen ^ tb))
    (hbr : ∀ v ≤ LeanDa.maxRows, B1.Main.RegionL Lin (tb + v)) :
    CompleteAtDTB fs cert 16 fn_idx% «da_verify» Lin [gen ^ tb]
      (Returns (digestCells root ++ [z]))
      (fun t => (dvNH w.rows.length (wLog w) t ∧ ∀ (rd : Reader) (args rets : List E),
        t.Valid coreProgram rd args rets → t.pops coreProgram rd = daPopsW z w) ∧
        t.KSpecAll coreProgram guestTk ∧ t.TokCover coreProgram guestTk)
      (dvB fs SB SK w.rows.length (wLog w)) := by
  have hr1 := hw.1
  have hr : w.rows.length ≤ 1024 := le_trans hw.2.1 (by decide)
  have hL : 2 ^ wLog w = LeanDa.maxRows := rfl
  have hsl := wSyms_len hw
  rw [opens_eq hw]
  refine (dv_completeAtB_zGC hrf hS hr1 hw.2.1 hL hsl (wDot hw) hbt hbr).mono le_rfl
    fun t ht => ⟨⟨dvNH_of_zC ht.1.1, fun rd args rets hv => ?_⟩, ht.1.2, ht.2⟩
  obtain ⟨k3, args3, v3, t3, e⟩ := dv_pops hr1 hr ht.1.1 hv
  rw [e, blobL_pops (fun j tc args' rets' _ htc hv' => blob_pops (hsl j) htc hv') _ 0 k3 args3 [] (by omega) t3 v3,
    daPopsW, daSymPops, List.range_eq_range']

end
end LeanVM.Guest.B1.Da

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.B1 (CompleteAtDTB CompleteAtDTBR Returns everyAll_exact)
open LeanVM.Guest.B1.Da (wLog)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-! ## The claim lists -/

/-- **`claim_list_digest` on the declared claims of buffer `i` (`0` leanXMSS, `1` leanSPHINCS), by a tree of honest
shape and `KO`, within `clB`.** -/
theorem mainGoalClTBK {i : ℕ} (hi : i < 2) {L : List Claim} {dups : List Claim}
    (he : (hOwn iv s w).getD i [] = L.flatMap digestCells ++ dups.flatMap digestCells) (hn : L.length < 2 ^ 23)
    {SB SK : FnId → ℕ} (hS : ClStatics fs SB SK) :
    CompleteAtDTB fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
      [gen ^ mfB fs fp iv s w i, gen ^ L.length] (Returns (digestCells (claimListDigest L)))
      (fun t => clHonest L.length t ∧ KO t) (clB fs SB SK L.length) := by
  have hl : (L.flatMap digestCells).length = claimCells * L.length :=
    mf_length_flatMap digestCells (fun _ => rfl) L
  exact (claim_list_digest_completeAtTBKO fs cert (Lin := hLmain fs fp iv s w) (eP := mfB fs fp iv s w i) hn hl
    (fun rd h => by
      have h1 := mf_reads fs fp iv s w h (i := i) (by omega)
      rw [he] at h1
      exact (readsAt_append'.mp h1).1)
    (fun k hk => B1.Da.regionL_of_mem (List.mem_append_left _ (mf_mem fs fp iv s w (i := i) (by omega)))
      (by rw [he, List.length_append]; omega))
    hS.ls hS.l0 hS.l1 hS.l2 hS.t0 hS.t1 (by rw [claimList_cells]; rfl)).mono le_rfl
    fun _ h => ⟨h.1.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **`MainGoalsRR.clx` at `withExact.withKO`**: `claim_list_digest` on the leanXMSS list within its bound, by an
exact `KO` tree of honest shape popping `q.px`, the list's honest pushes. -/
theorem mainGoalClXK (hL : GuestLimits s w) {SB SK : FnId → ℕ} {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop}
    {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.px rd = Hints.listPushes "claims" (s.claims.xmss.map digestCells)) :
    CompleteAtDTBR fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a77, gen ^ (hm fs fp iv s w).nlx]
      (Returns (digestCells (hm fs fp iv s w).xd)) (mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKO.Px
      (mainBsH fs SB SK Bv s w).Bx := by
  have hn : s.claims.xmss.length < 2 ^ 23 := by
    have := hL.planSlotsBelow2Pow23
    simp only [Coverage.planSlots] at this
    omega
  have hK := mainGoalClTBK (fs := fs) (cert := cert) (fp := fp) (iv := iv) (s := s) (w := w) (i := 0) (by omega)
    (dups := (xPlan s w).duplicates) (by rw [← List.flatMap_append]; rfl) hn hS.cl
  refine ((CompleteAtDTB.withPops hK.with_total fun rd _ hM t rets hv hT => ?_).andEvery
    (everyAll_exact claim_list_digest_exactFree).everyOn).mono le_rfl
    fun _ _ h => ⟨⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩, h.1.1.1.2⟩
  have e : (hOwn iv s w).getD 0 [] =
      s.claims.xmss.flatMap digestCells ++ (xPlan s w).duplicates.flatMap digestCells := by
    rw [← List.flatMap_append]; rfl
  have hr := mf_reads fs fp iv s w hM (i := 0) (by omega)
  rw [e] at hr
  rw [hq]
  exact cl_pops_honest (fun c _ => claimCells_length c) hn (readsAt_append'.mp hr).1 hv hT.1.1

/-- **`MainGoalsRR.cls` at `withExact.withKO`**: `claim_list_digest` on the leanSPHINCS list within its bound, by an
exact `KO` tree of honest shape popping `q.ps`, the list's honest pushes. -/
theorem mainGoalClSK (hL : GuestLimits s w) {SB SK : FnId → ℕ} {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop}
    {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.ps rd = Hints.listPushes "claims" (s.claims.sphincs.map digestCells)) :
    CompleteAtDTBR fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a80, gen ^ (hm fs fp iv s w).nls]
      (Returns (digestCells (hm fs fp iv s w).sd)) (mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKO.Ps
      (mainBsH fs SB SK Bv s w).Bs := by
  have hn : s.claims.sphincs.length < 2 ^ 23 := by
    have := hL.planSlotsBelow2Pow23
    simp only [Coverage.planSlots] at this
    omega
  have hK := mainGoalClTBK (fs := fs) (cert := cert) (fp := fp) (iv := iv) (s := s) (w := w) (i := 1) (by omega)
    (dups := (sPlan s w).duplicates) (by rw [← List.flatMap_append]; rfl) hn hS.cl
  refine ((CompleteAtDTB.withPops hK.with_total fun rd _ hM t rets hv hT => ?_).andEvery
    (everyAll_exact claim_list_digest_exactFree).everyOn).mono le_rfl
    fun _ _ h => ⟨⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩, h.1.1.1.2⟩
  have e : (hOwn iv s w).getD 1 [] =
      s.claims.sphincs.flatMap digestCells ++ (sPlan s w).duplicates.flatMap digestCells := by
    rw [← List.flatMap_append]; rfl
  have hr := mf_reads fs fp iv s w hM (i := 1) (by omega)
  rw [e] at hr
  rw [hq]
  exact cl_pops_honest (fun c _ => claimCells_length c) hn (readsAt_append'.mp hr).1 hv hT.1.1

/-! ## `da_verify` -/

/-- **`da_verify` on an honest run, by a `KO` tree of its honest shape whose valid instances pop `daPopsH w`, within
`hDvB`.** -/
theorem mainGoalDvTBPK (hn : NodeRelation bytecode iv s w) (hrf : Lift.RunsFit fs cert)
    {SB SK : FnId → ℕ} (hS : Da.DvStaticB fs SB SK) : (hm fs fp iv s w).nd = 1 →
    CompleteAtDTB fs cert 20 fn_idx% «da_verify» (hLmain fs fp iv s w) [(hm fs fp iv s w).a119]
      (Returns (hm fs fp iv s w).daR)
      (fun t => (hDvNH w t ∧ ∀ (rd : Reader) (args rets : List E), t.Valid coreProgram rd args rets →
        t.pops coreProgram rd = daPopsH w) ∧ KO t) (hDvB fs SB SK w) := by
  intro h1
  obtain ⟨p, hp, hR, hw⟩ := checked_da fs fp hn h1
  rw [hR, hDvNH, hDvB, daPopsH, hp]
  simp only [Option.map_some, Option.getD_some]
  have hN : LeanDa.maxRows = 32 := rfl
  exact ((Da.da_verify_completeAtTBPK cert hrf hw hS (Lin := hLmain fs fp iv s w)
    (tb := hPos iv s w fs fp 3) (fun _ hM v hv => bytes_hold hM v (by omega))
    (fun v hv => bytes_region (by omega))).lowMono (by norm_num)).mono le_rfl
    fun _ h => ⟨h.1, h.2.1.toOn, h.2.2⟩

/-- **`MainGoalsRR.dv` at `withExact.withKO`**, `q` popping `da_verify`'s honest entries. -/
theorem mainGoalsRR_dvK (hn : NodeRelation bytecode iv s w) (hrf : Lift.RunsFit fs cert) {SB SK : FnId → ℕ}
    {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.pd rd = daPopsH w) : (hm fs fp iv s w).nd = 1 →
    CompleteAtDTBR fs cert 20 fn_idx% «da_verify» (hLmain fs fp iv s w) [(hm fs fp iv s w).a119]
      (Returns (hm fs fp iv s w).daR) (mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKO.Pd
      (mainBsH fs SB SK Bv s w).Bd :=
  fun h1 => (((mainGoalDvTBPK (fp := fp) hn hrf hS.dv h1).with_total.withPops (ps := fun _ => daPopsH w)
    fun rd _ _ _ _ hv hT => hT.1.1.2 rd _ _ hv).andEvery (everyAll_exact da_verify_exactFree).everyOn).mono le_rfl
    fun rd _ h => ⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.2⟩, h.1.2.trans (hq rd).symm⟩, h.2⟩, h.1.1.1.2⟩

/-! ## `aggregate_claims` -/

/-- **`main`'s honest `aggregate_claims` call within `aggB`, by an exact `KO` tree of honest shape popping the
batching's hints.** -/
theorem mainGoalAgTBRK (SB SK : FnId → ℕ)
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
    (hbl : bytecode.length = 2 ^ bytecodeVars) (hrel : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) : (hm fs fp iv s w).nc ≠ 0 →
      CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp iv s w)
        [gen ^ (hm fs fp iv s w).nc, (hm fs fp iv s w).a394, (hm fs fp iv s w).a400,
          (hm fs fp iv s w).a406, (hm fs fp iv s w).a417,
          (hm fs fp iv s w).et * word 133823759239872512 0] (Returns [])
        (fun rd t => ((aggHonest (hm fs fp iv s w).nc (hKids iv w) w.batchingHints t ∧
          t.pops coreProgram rd = Hints.batchPushes w.batchingHints) ∧ t.Every (ExactAt coreProgram rd)) ∧ KO t)
        (aggB fs SB SK (hm fs fp iv s w).nc) := by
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
  have hdst := mem_hLmain fs fp iv s w (i := 9) (by omega)
  simp only [hOwn, List.getD_cons_succ, List.getD_cons_zero] at hdst
  have := aggregate_claims_completeAtTBRKG fs cert SB SK h25 h26 h27 hbs
    (m := w.children.length) (by omega) hl.children_le_sixteen (cs := hKids iv w)
    (by rw [List.length_map]) hrl hb.2 (fun _ => 0) (fun rd hM => hkids_words fs fp hbl hrel hM)
    (fun rd _ hM => hLmain_winTabs fs fp hM) (hLmain_tabsIn fs fp) hdst
  exact (this.lowMono (by norm_num)).mono le_rfl fun _ _ h => ⟨h.1.1, h.2.1, h.2.2.2.2⟩

/-- **`MainGoalsRR.ag` at `withExact.withKO`**, `q` popping the batching's hints. -/
theorem mainGoalsRR_agK (hbl : bytecode.length = 2 ^ 23) (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    {SB SK : FnId → ℕ} {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStatics fs SB SK)
    (hq : ∀ rd, q.pa rd = Hints.batchPushes w.batchingHints) : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp iv s w)
      [gen ^ (hm fs fp iv s w).nc, (hm fs fp iv s w).a394, (hm fs fp iv s w).a400,
        (hm fs fp iv s w).a406, (hm fs fp iv s w).a417,
          (hm fs fp iv s w).et * word 133823759239872512 0] (Returns [])
      (mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKO.Pa (mainBsH fs SB SK Bv s w).Ba := fun h0 =>
  (mainGoalAgTBRK (fp := fp) (cert := cert) SB SK hS.l25 hS.l26 hS.l27 hS.bs hbl hn hl h0).with_total.mono le_rfl
    fun rd _ h => ⟨⟨⟨⟨h.1.1.1.1, h.2⟩, h.1.1.1.2.trans (hq rd).symm⟩, h.1.1.2⟩, h.1.2⟩

/-! ## `statement_digest` -/

/-- **`MainGoalsTBR.st` at `withExact.withKO`**: `statement_digest` on the claim lists' digests and the deferred claim,
by an exact `KO` tree, a bytecode of `2^23` words making the deferred claim `24` cells. -/
theorem mainGoalStK (hR : NodeRelation bytecode iv s w) (hbl : bytecode.length = 2 ^ 23) {SB SK : FnId → ℕ}
    {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStatics fs SB SK) :
    CompleteAtDTBR fs cert 20 fn_idx% «statement_digest» (hLmain fs fp iv s w)
      [(digestHalves (hm fs fp iv s w).iv).1, (digestHalves (hm fs fp iv s w).iv).2,
        (digestHalves (hm fs fp iv s w).xd).1, (digestHalves (hm fs fp iv s w).xd).2,
        (digestHalves (hm fs fp iv s w).sd).1, (digestHalves (hm fs fp iv s w).sd).2,
        (digestHalves (hm fs fp iv s w).dap).1, (digestHalves (hm fs fp iv s w).dap).2,
        (hm fs fp iv s w).a417] (Returns (digestCells (hm fs fp iv s w).sdg))
      (mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKO.Pst (SB fn_idx% «statement_digest») := by
  have hlen : s.deferredClaim.toWords.length = 24 := by
    have h1 : s.deferredClaim.bytecodePoint.length = Nat.log2 bytecode.length := hR.hasBytecodeShape
    rw [hbl, Nat.log2_two_pow] at h1
    simp [BytecodeClaim.toWords, h1]
  refine ((((mainGoalStB (cert := cert) (fp := fp) hR hbl hS.main.st).toR.andValidMem
    (X := fun t => t.KSpecAll coreProgram guestTk ∧ t.TokCover coreProgram guestTk)
    fun rd _ hM t rets Lout ho hn hv => ?_).andEvery (everyAll_exact statement_digest_exactFree).everyOn).mono le_rfl
    fun _ _ h => ⟨⟨trivial, h.2⟩, h.1.2.1.toOn, h.1.2.2⟩)
  obtain ⟨rfl, -⟩ := ho
  exact statement_digest_kspec hn hv ⟨s.deferredClaim.toWords, hlen, mf_reads fs fp iv s w hM (i := 9) (by omega),
    congrArg digestCells (statementDigest_of_parts (iv := iv) (s := s) (digestBytes_eq_cells _)
      (digestBytes_eq_cells _) (digestBytes_eq_cells _) (digestBytes_eq_cells _) rfl)⟩

end
end LeanVM.Guest.B1.Main
