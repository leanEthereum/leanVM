/-
  LeanVM.Guest.B1.Main.MainHonestBudgetB

  `main`'s words on a node's honest run (G7's budget), `Bmain`: an explicit function of the statement, the witness,
  the static bounds, `verify_lean_pcs_statement`'s bounds and `verify_sub`'s.
-/

module

public import LeanVM.Guest.B1.Main.MainHonestB
public import LeanVM.Guest.B1.Main.MainGoalsHKidStTB
public import LeanVM.Guest.B1.Da.DvBound
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.MainGoalsClT
public import LeanVM.Guest.B1.Digest.ClaimDigestPlaced
public import LeanVM.Guest.B1.Digest.ListWords
public import LeanVM.Guest.B1.Main.AggAtTB
import LeanVM.Guest.Batch.Node
public import LeanVM.Guest.B1.Main.MainGoalsHKid
public import LeanVM.Guest.B1.Main.MainGoalsHKidStT
public import LeanVM.Guest.B1.Main.MainGoalsKidPf
public import LeanVM.Guest.B1.Main.RawLeanPcsAt
public import LeanVM.Guest.B1.Da.AtTB
public import LeanVM.Guest.B1.Da.Witness
import LeanVM.Guest.B1.Main.AggComplete
import LeanVM.Guest.Budget.BoundedR
import LeanVM.Core.Value.Bits

/-!
# `main` on an honest run, for the budget

`mainPredsH iv s w Pd Pws Pvs Pms`: `main`'s callees' predicates, of honest shape on its three claim lists' digests,
each child's and `aggregate_claims`; `Pd` on `da_verify`'s, `Pws j` on raw leanPCS statement `j`'s
`verify_lean_pcs_statement`'s, `Pvs c` on child `c`'s `verify_sub`'s, `Pms j` on merge `j`'s
`merge_lean_pcs_statements`'.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (LowDef DisjL Within Returns)
open LeanVM.Protocol.Compile (Bytes Proof)

@[expose] public section

/-- The children's claims as `aggregate_claims` batches them. -/
abbrev hKids (iv : Digest256) (w : NodeWitness) : List ChildClaims :=
  w.children.map fun c ↦ ⟨statementDigest iv c.statement, c.freshClaim, c.statement.deferredClaim⟩

/-- Raw leanPCS statement `j`'s claims' bytes with their opening proofs, none past the last
statement. -/
def hWj (s : NodeStatement) (w : NodeWitness) (j : ℕ) : List OpenedLeanPcsClaim :=
  ((hRawP s w)[j]?.map (·.2)).getD []

theorem hWj_of_lt {s : NodeStatement} {w : NodeWitness} {j : ℕ} (hj : j < (hRawP s w).length) :
    hWj s w j = (hRawP s w)[j].2 := by
  rw [hWj, List.getElem?_eq_getElem hj]
  rfl

/-- **`main`'s callees' predicates for the budget.** -/
def mainPredsH (_iv : Digest256) (s : NodeStatement) (w : NodeWitness) (Pd : Tree → Prop)
    (Pws Pvs Pms : ℕ → Tree → Prop) : MainPreds where
  Px := clHonest s.claims.xmss.length
  Ps := clHonest s.claims.sphincs.length
  Pp := clHonest s.claims.leanPcs.length
  Pd := Pd
  Pa := aggHonest w.children.length w.batchingHints
  Tr := LpFrom (fun j => (slotsOf (pPlan s w)).getD j 0) Pws w.rawLeanPcs.length 0
  T5 := KidStHinted w (fun c => ccHonest (hKid s w c).ex (hMonoX s w c))
    (fun c => ccHonest (hKid s w c).es (hMonoS s w c))
    (fun c => ccHonest (hKid s w c).ep (hMonoP s w c))
  T6 := KidPfFrom Pvs w.children.length 0
  Tm := MgFrom (fun j => (slotsOf (pPlan s w)).getD ((hRawP s w).length + j) 0) Pms (hMergeP s w).length 0

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

end
end LeanVM.Guest.B1.Main

/-!
# `aggregate_claims` on an honest run

`hkids_words`: `main`'s words hold each child's words where `aggregate_claims` reads them.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.B1 (Returns bufL)

@[expose] public section

variable (fs : FnId → ℕ) (fp : ℕ) {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-- **`main`'s words hold every child's words** where `aggregate_claims` reads them. -/
theorem hkids_words {bytecode : List K} (hbl : bytecode.length = 2 ^ bytecodeVars)
    (hrel : NodeRelation bytecode iv s w) {rd : Reader}
    (hM : B1.Main.MemL rd (hLmain fs fp iv s w)) :
    ∀ c (hc : c < (hKids iv w).length), ChildWordsAt rd (hm fs fp iv s w).a394
      (hm fs fp iv s w).a400 (hm fs fp iv s w).a406 c (hKids iv w)[c] := by
  have hsh := kid_shapes hbl hrel
  have hb : bytecodeVars = 23 := rfl
  intro c hc
  rw [List.length_map] at hc
  have hmem := List.getElem_mem hc
  obtain ⟨hf, hd⟩ := hsh _ hmem
  have r6 := reads_hLmain fs fp iv s w hM (i := 4) (by omega)
  have r7 := reads_hLmain fs fp iv s w hM (i := 5) (by omega)
  have r8 := reads_hLmain fs fp iv s w hM (i := 6) (by omega)
  simp only [hOwn, List.getD_cons_succ, List.getD_cons_zero] at r6 r7 r8
  have p6 := readsAt_flatMap_of (w := 2) w.children (fun _ _ => rfl) r6 c hc
  have p7 := readsAt_flatMap_of (w := 24) w.children
    (fun a ha => by simp [BytecodeClaim.toWords, (hsh a ha).1, hb]) r7 c hc
  have p8 := readsAt_flatMap_of (w := 24) w.children
    (fun a ha => by simp [BytecodeClaim.toWords, (hsh a ha).2, hb]) r8 c hc
  simp only [hKids, List.getElem_map]
  refine ⟨hf, hd, ?_, ?_, p7, p8⟩
  · have := p6 0 (by simp [digestCells])
    rwa [loadHolds_mul_gen_pow, Nat.add_zero] at this
  · have := p6 1 (by simp [digestCells])
    rwa [loadHolds_mul_gen_pow] at this

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.B1 (CompleteAtDTB CompleteAtDTBR Returns bufL)

@[expose] public section

variable (fs : FnId → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement) (w : NodeWitness)
variable {iv s w}

/-- **`main`'s honest `aggregate_claims` call within `aggB`, by a tree of honest shape popping the batching's
hints, every node exact.** -/
theorem mainGoalAgTBRE (cert : FnId → V → ℕ) (SB SK : FnId → ℕ) (hrf : Lift.RunsFit fs cert)
    (hri : RunsInj cert)
    (h26 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs
          fn_idx% «aggregate_claims_loop1»))
    (h27 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs
          fn_idx% «aggregate_claims_loop2»))
    (hbs : fs fn_idx% «batch_sumcheck__L23» ≤ SB fn_idx% «batch_sumcheck__L23»)
    {bytecode : List K} (hbl : bytecode.length = 2 ^ bytecodeVars) (hrel : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) : (hm fs fp iv s w).nc ≠ 0 →
      CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp iv s w)
        [gen ^ (hm fs fp iv s w).nc, (hm fs fp iv s w).a394, (hm fs fp iv s w).a400,
          (hm fs fp iv s w).a406, (hm fs fp iv s w).a417] (Returns [])
        (fun rd t => (aggHonest (hm fs fp iv s w).nc w.batchingHints t ∧
          t.pops coreProgram rd = Hints.batchPushes w.batchingHints) ∧ t.Every (ExactAt coreProgram rd))
        (aggB fs SB SK (hm fs fp iv s w).nc) := by
  intro hnc
  have hnc' : w.children.length ≠ 0 := hnc
  have hne : w.children ≠ [] := fun h => hnc' (by rw [h, List.length_nil])
  have hb := (nodeRel_iff.mp hrel).2.2.2.2.2
  simp only [hne, ↓reduceIte] at hb
  have hlog : Nat.log2 bytecode.length = bytecodeVars := by rw [hbl, Nat.log2_two_pow]
  have hrl : w.batchingHints.sumcheckMessages.length = 23 := by
    have hpt : s.deferredClaim.bytecodePoint.length = 23 := by rw [hrel.hasBytecodeShape, hlog]
    rw [(batch_out hb.2).1, aggOut, aggRun, bsRun_len] at hpt
    exact hpt
  have hdst := mem_hLmain fs fp iv s w (i := 8) (by omega)
  simp only [hOwn, List.getD_cons_succ, List.getD_cons_zero] at hdst
  have := aggregate_claims_completeAtTBR fs cert SB SK hrf hri h26 h27 hbs
    (m := w.children.length) (by omega) hl.children_le (cs := hKids iv w)
    (by rw [List.length_map]) hrl hb.2 (fun rd hM => hkids_words fs fp hbl hrel hM)
    hdst
  exact this.lowMono (by norm_num)

end
end LeanVM.Guest.B1.Main

/-!
# `main`'s claim lists, within bounds

`MainGoalClXTB … SB SK`, `MainGoalClSTB`, `MainGoalClPTB`: the leanXMSS, leanSPHINCS and leanPCS lists' digests
complete by trees of shape `clHonest` (`CompleteAtDTB`), within `clB` of the declared lists' lengths.
`ClStatics`: the static bounds of the lists' callees; `mainGoalClTB`
(`claim_list_digest_completeAtTB` on a buffer of `main`), `mainGoalClXTB`, `mainGoalClSTB`, `mainGoalClPTB`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Value.Keccak LeanVM.Guest.Value.Keccak
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.B1 (CompleteAtDTB Returns)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement)
  (w : NodeWitness)

/-- **The leanXMSS list's digest**, within `clB` of its declared length. -/
def MainGoalClXTB (SB SK : FnId → ℕ) : Prop :=
  CompleteAtDTB fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
    [(hm fs fp iv s w).a77, gen ^ (hm fs fp iv s w).nlx]
    (Returns (digestCells (hm fs fp iv s w).xd)) (clHonest (hm fs fp iv s w).nlx)
    (clB fs SB SK (hm fs fp iv s w).nlx)

/-- **The leanSPHINCS list's digest**, within `clB` of its declared length. -/
def MainGoalClSTB (SB SK : FnId → ℕ) : Prop :=
  CompleteAtDTB fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
    [(hm fs fp iv s w).a80, gen ^ (hm fs fp iv s w).nls]
    (Returns (digestCells (hm fs fp iv s w).sd)) (clHonest (hm fs fp iv s w).nls)
    (clB fs SB SK (hm fs fp iv s w).nls)

/-- **The leanPCS list's digest**, within `clB` of its declared length. -/
def MainGoalClPTB (SB SK : FnId → ℕ) : Prop :=
  CompleteAtDTB fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
    [(hm fs fp iv s w).aPc, gen ^ (hm fs fp iv s w).npc]
    (Returns (digestCells (hm fs fp iv s w).pd)) (clHonest (hm fs fp iv s w).npc)
    (clB fs SB SK (hm fs fp iv s w).npc)

/-- The claim lists' static callees: `list_split`, `claim_list_chain`'s two loops and its tail. -/
structure ClStatics (fs : FnId → ℕ) (SB SK : FnId → ℕ) : Prop where
  ls : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)
  l0 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop0» LoopPre (fun a => logG (a.getD 1 0) *
    iterK fs SK fn_idx% «claim_list_chain_loop0» + fs fn_idx% «claim_list_chain_loop0»)
  l1 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop1» LoopPre (fun a => logG (a.getD 1 0) *
    iterK fs SK fn_idx% «claim_list_chain_loop1» + fs fn_idx% «claim_list_chain_loop1»)
  t : TotalLe coreProgram fs fn_idx% «claim_list_tail» (fun _ => SB fn_idx% «claim_list_tail»)

/-- **`claim_list_digest` on the declared entries of buffer `i` (`0` leanXMSS, `1` leanSPHINCS, `2` leanPCS), by a
tree of honest shape, within `clB`**: an entry's cells `cells c`, whose bytes are the entry's. -/
theorem mainGoalClTB {i : ℕ} (hi : i < 9) {α : Type}
    {bytes : α → List UInt8} {cells : α → List E} (hf : ∀ c, cellsBytes (cells c) = bytes c)
    (hc : ∀ c, (cells c).length = claimCells) {L dups : List α} (htop : ∀ x ∈ L.flatMap cells, x.limb 2 = 0)
    {mk : ℕ → E} (he : (hOwn iv s w).getD i [] = slotRows cells mk (L ++ dups))
    (hn : L.length < 2 ^ 23) {SB SK : FnId → ℕ} (hS : ClStatics fs SB SK) :
    CompleteAtDTB fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
      [gen ^ mfB fs fp iv s w i, gen ^ L.length] (Returns (digestCells (claimListDigest bytes L)))
      (clHonest L.length) (clB fs SB SK L.length) :=
  claim_list_digest_completeAtTB fs cert (Lin := hLmain fs fp iv s w) (eP := mfB fs fp iv s w i) hn
    (mf_length_flatMap cells hc L) htop
    (fun rd h => by
      have h1 := mf_reads fs fp iv s w h (i := i) hi
      rw [he] at h1
      exact slotRows_slotsAt hc h1)
    hS.ls hS.l0 hS.l1 hS.t (by rw [list_cells hf]; rfl)

/-- The declared lists are below `2^23` entries. -/
theorem declared_lt (hL : GuestLimits s w) :
    s.claims.xmss.length < 2 ^ 23 ∧ s.claims.sphincs.length < 2 ^ 23 ∧ s.claims.leanPcs.length < 2 ^ 23 := by
  have := hL.planSlotsBelow2Pow23
  simp only [Coverage.planSlots] at this
  omega

/-- **`claim_list_digest` on the leanXMSS table's declared claims.** -/
theorem mainGoalClXTB (hL : GuestLimits s w) {SB SK : FnId → ℕ} (hS : ClStatics fs SB SK) :
    MainGoalClXTB fs cert fp iv s w SB SK :=
  mainGoalClTB fs cert fp iv s w (i := 0) (by omega)
    (cells := fun c : LeanXmssClaim ↦ c.toClaim.toList) LeanXmssClaim.cellBytes_toClaim
    (fun c ↦ claimCells_length c.toClaim) (claimCells_top LeanXmssClaim.canonical_toClaim _)
    (dups := (xPlan s w).duplicates) rfl (declared_lt s w hL).1 hS

/-- **`claim_list_digest` on the leanSPHINCS table's declared claims.** -/
theorem mainGoalClSTB (hL : GuestLimits s w) {SB SK : FnId → ℕ} (hS : ClStatics fs SB SK) :
    MainGoalClSTB fs cert fp iv s w SB SK :=
  mainGoalClTB fs cert fp iv s w (i := 1) (by omega)
    (cells := fun c : LeanSphincsClaim ↦ c.toClaim.toList) LeanSphincsClaim.cellBytes_toClaim
    (fun c ↦ claimCells_length c.toClaim) (claimCells_top LeanSphincsClaim.canonical_toClaim _)
    (dups := (sPlan s w).duplicates) rfl (declared_lt s w hL).2.1 hS

/-- **`claim_list_digest` on the leanPCS table's declared statements.** -/
theorem mainGoalClPTB (hL : GuestLimits s w) {SB SK : FnId → ℕ} (hS : ClStatics fs SB SK) :
    MainGoalClPTB fs cert fp iv s w SB SK :=
  mainGoalClTB fs cert fp iv s w (i := 2) (by omega) (cells := pCells) pCells_bytes leanPcsStatementCells_length
    (pCells_top _) (dups := (pPlan s w).duplicates) rfl
    (declared_lt s w hL).2.2 hS

end
end LeanVM.Guest.B1.Main

/-!
# `main` on an honest run, within its words

`MainStatics fs SB SK`: the static bounds every statically bounded callee in `main`'s tree takes
(G7-cnt's certificates): `SB g` bounds every valid tree of a static callee `g`
(`TotalLe`), a static loop helper `g`'s run `iterK fs SK g` words per iteration and its phantom
frame `fs g` once (`TotalLeOn … LoopPre`).
`hDvB`: `da_verify`'s bound at the directly held DA claim's witness. `mainBsH`: the non-static callees' bounds
(`clB`, `hDvB`, `aggB`, `lpLoop.B`, `kidStB` with `ccBM`, `kidPfB`), `Bmain`: `main`'s, `mainBH` at those.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (LowDef DisjL Within CompleteAtDTB Returns)

@[expose] public section

/-- **The static bounds of `main`'s tree** (G7-cnt's certificates at `fs`). -/
structure MainStatics (fs : FnId → ℕ) (SB SK : FnId → ℕ) : Prop where
  main : MainStaticsMain fs SB SK
  dv : Da.DvStaticB fs SB SK
  cl : ClStatics fs SB SK
  l26 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop1» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs
        fn_idx% «aggregate_claims_loop1»)
  l27 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop2» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs
        fn_idx% «aggregate_claims_loop2»)
  bs : fs fn_idx% «batch_sumcheck__L23» ≤ SB fn_idx% «batch_sumcheck__L23»

/-- **`da_verify`'s words bound on the checked DA claim's witness.** -/
def hDvB (fs : FnId → ℕ) (SB SK : FnId → ℕ) (w : NodeWitness) : ℕ :=
  (w.daMatrix.map fun p => Da.dvB fs SB SK p.2.rows.length (Da.wLog p.2)).getD 0

/-- **The bounds of `main`'s non-static callees** on the honest run: its claim lists' digests
(`clB`), `da_verify` (`hDvB`), `aggregate_claims` (`aggB`), the raw leanPCS statement's
loop (`lpLoop.B`, statement `j`'s `verify_lean_pcs_statement` within `Bw j`), the children's loop (`kidStB`, each
child's claim lists' digests within `ccBM`), their proofs' loop (`kidPfB`, child `c`'s `verify_sub` within
`Bv c`) and the merge's loop (`mgLoop.B`, merge `j`'s `merge_lean_pcs_statements` within `Bm j`). -/
def mainBsH (fs : FnId → ℕ) (SB SK : FnId → ℕ) (Bw Bv Bm : ℕ → ℕ) (s : NodeStatement) (w : NodeWitness) :
    MainBs where
  Bx := B1.Digest.clB fs SB SK s.claims.xmss.length
  Bs := B1.Digest.clB fs SB SK s.claims.sphincs.length
  Bp := B1.Digest.clB fs SB SK s.claims.leanPcs.length
  Bd := hDvB fs SB SK w
  Ba := aggB fs SB SK w.children.length
  Br := lpLoop.B fs Bw w.rawLeanPcs.length
  B5 := kidStB fs SB (fun c => B1.Digest.ccBM fs SB (hMonoX s w c) (hKid s w c).ex)
    (fun c => B1.Digest.ccBM fs SB (hMonoS s w c) (hKid s w c).es)
    (fun c => B1.Digest.ccBM fs SB (hMonoP s w c) (hKid s w c).ep) w
  B6 := kidPfB fs Bv w
  Bm := mgLoop.B fs Bm (hMergeP s w).length

/-- **`main`'s words on the honest run** at `fp`: its frame and buffers, `exponent_tables`', every
other callee's bound (`mBs`, `kidsBoundL` over `mKids`). -/
noncomputable def Bmain (fs : FnId → ℕ) (SB SK : FnId → ℕ) (Bw Bv Bm : ℕ → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement)
    (w : NodeWitness) : ℕ :=
  mainBH fs SB SK (hData iv s w) (hm fs fp iv s w) (hLmain fs fp iv s w) (mainBsH fs SB SK Bw Bv Bm s w)

end
end LeanVM.Guest.B1.Main
