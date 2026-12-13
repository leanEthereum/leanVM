/-
  Guest.Functions.Main.MainHonestBudgetB

  `main`'s words on a node's honest run (G7's budget), `Bmain`: an explicit function of the statement, the witness,
  the static bounds and `verify_sub`'s bound.
-/

module

public import Guest.Functions.Main.MainHonestB
public import Guest.Functions.Main.MainGoalsHL5TB
public import Guest.Functions.Da.DvBound
public import Guest.Data.NameStrings
public import Guest.Functions.Main.MainGoalsClT
public import Guest.Functions.Digest.ClaimDigestPlaced
public import Guest.Functions.Digest.ListWords
public import Guest.Functions.Main.AggAtTB
import Guest.Batch.Node
public import Guest.Functions.Main.MainGoalsHKid
public import Guest.Functions.Main.MainGoalsHL5T
public import Guest.Functions.Da.AtTB
public import Guest.Functions.Da.Witness
import Guest.Functions.Main.AggComplete
import Guest.CompletenessBounds.BoundedR
import Guest.Value.Bits

/-!
# `main` on an honest run, for the budget

`mainPredsH iv s w Pd Pvs`: `main`'s callees' predicates, of honest shape on its claim lists' digests,
each child's and `aggregate_claims`; `Pd` on `da_verify`'s, `Pvs c` on child `c`'s
`verify_sub`'s.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
open LeanVM.Guest.Functions (LowDef DisjL Within CompleteAtDT Returns)

@[expose] public section

/-- The children's claims as `aggregate_claims` batches them. -/
abbrev hKids (iv : Digest256) (w : NodeWitness) : List ChildClaims :=
  w.children.map fun c ↦ ⟨statementDigest iv c.statement, c.freshClaim, c.statement.deferredClaim⟩

/-- **`main`'s callees' predicates for the budget.** -/
def mainPredsH (_iv : Digest256) (s : NodeStatement) (w : NodeWitness) (Pd : Tree → Prop) (Pvs : ℕ → Tree → Prop) :
    MainPreds :=
  ⟨clHonest s.claims.xmss.length, clHonest s.claims.sphincs.length, Pd,
    aggHonest w.children.length w.batchingHints,
    L5Hinted w (fun c => ccHonest (hKid s w c).ex (hMonoX s w c))
      (fun c => ccHonest (hKid s w c).es (hMonoS s w c)) Pvs⟩

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

end
end LeanVM.Guest.Functions.Main
/-!
# `aggregate_claims` on an honest run

`hkids_words`: `main`'s words hold each child's words where `aggregate_claims` reads them.
`hLmain_winTabs`: they hold the grind's window tables.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
  Common.KeccakHash Common.Parameters
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.Functions (CompleteAtD Returns bufL)

@[expose] public section

variable (fs : FnId → ℕ) (fp : ℕ) {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-- **`main`'s words hold every child's words** where `aggregate_claims` reads them. -/
theorem hkids_words {bytecode : List K} (hbl : bytecode.length = 2 ^ bytecodeVars)
    (hrel : NodeRelation bytecode iv s w) {rd : Reader}
    (hM : Functions.Main.MemL rd (hLmain fs fp iv s w)) :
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

/-- **`main`'s words hold the bit windows at `tabs`**, the exponent table's window section. -/
theorem hLmain_winTabs {rd : Reader} (hM : Functions.Main.MemL rd (hLmain fs fp iv s w)) :
    WinTabs rd (hm fs fp iv s w).tabsW := by
  rw [hm_tabsW, hTab, pow_add]
  exact winTabs_of_expWinTab (expTables_of_reads (Da.reads_of_memL hM et_mem)).2.1

/-- **`main`'s words hold the bit windows' words at `tabs`**, in the exponent table's entry. -/
theorem hLmain_tabsIn : ∀ e < 2 ^ 11, ∃ i,
    ((hm fs fp iv s w).tabsW * gen ^ e).limb 0 * addressOfIndex 0 =
      addressOfIndex i ∧ Functions.Main.RegionL (hLmain fs fp iv s w) i := by
  intro e he
  refine ⟨etB fs (mK0 (hData iv s w) fs fp) + (winTabAt + e + 0), ?_,
    Da.regionL_of_mem et_mem (by rw [length_expTabAllWords]; simp only [winTabAt]; omega)⟩
  rw [hm_tabsW, hTab, ← pow_add, Da.limb0_gen_pow_mul]
  exact congrArg _ (by omega)
end
end LeanVM.Guest.Functions.Main

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
  Common.Parameters
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.Functions (CompleteAtDT CompleteAtDTB CompleteAtDTBR CompleteAtD Returns bufL)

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
          (hm fs fp iv s w).a406, (hm fs fp iv s w).a417,
          (hm fs fp iv s w).tabsW] (Returns [])
        (fun rd t => (aggHonest (hm fs fp iv s w).nc w.batchingHints t ∧
          t.pops coreProgram rd = Hints.batchPushes w.batchingHints) ∧ t.Every (ExactAt coreProgram rd))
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
  have hdst := mem_hLmain fs fp iv s w (i := 8) (by omega)
  simp only [hOwn, List.getD_cons_succ, List.getD_cons_zero] at hdst
  have := aggregate_claims_completeAtTBR fs cert SB SK hrf hri h26 h27 hbs
    (m := w.children.length) (by omega) hl.children_le_sixteen (cs := hKids iv w)
    (by rw [List.length_map]) hrl hb.2 (fun rd hM => hkids_words fs fp hbl hrel hM)
    (fun rd _ hM => hLmain_winTabs fs fp hM) (hLmain_tabsIn fs fp) hdst
  exact this.lowMono (by norm_num)

end
end LeanVM.Guest.Functions.Main
/-!
# `main`'s claim lists, within bounds

`MainGoalClXTB … SB SK`, `MainGoalClSTB`: the leanXMSS and leanSPHINCS lists' digests complete by
trees of shape `clHonest` (`CompleteAtDTB`), within `clB fs SB SK` of the declared lists' lengths.
`ClStatics`: the static bounds of the lists' callees; `mainGoalClTB` (`claim_list_digest_completeAtTB` on
a buffer of `main`), `mainGoalClXTB`, `mainGoalClSTB`.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
  Common.KeccakHash Common.Parameters
open LeanVM.Guest.Functions.Digest
open LeanVM.Guest.Functions (CompleteAtDT CompleteAtDTB Returns)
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

/-- The claim lists' static callees: `list_split`, `claim_list_chain`'s two loops and its tail. -/
structure ClStatics (fs : FnId → ℕ) (SB SK : FnId → ℕ) : Prop where
  ls : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)
  l0 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop0» LoopPre (fun a => logG (a.getD 1 0) *
    iterK fs SK fn_idx% «claim_list_chain_loop0» + fs fn_idx% «claim_list_chain_loop0»)
  l1 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop1» LoopPre (fun a => logG (a.getD 1 0) *
    iterK fs SK fn_idx% «claim_list_chain_loop1» + fs fn_idx% «claim_list_chain_loop1»)
  t : TotalLe coreProgram fs fn_idx% «claim_list_tail» (fun _ => SB fn_idx% «claim_list_tail»)

/-- **`claim_list_digest` on the declared claims of buffer `i` (`0` leanXMSS, `1` leanSPHINCS), by a
tree of honest shape, within `clB`**: a claim's cells `f c`, whose bytes are the claim's. -/
theorem mainGoalClTB {i : ℕ} (hi : i < 2) {α : Type} {bytes : α → List UInt8} {f : α → Claim}
    (hf : ∀ c, Node.cellBytes (f c) = bytes c) {L dups : List α}
    (he : (hOwn iv s w).getD i [] = L.flatMap (fun c ↦ (f c).toList) ++ dups.flatMap (fun c ↦ (f c).toList))
    (hn : L.length < 2 ^ 23) {SB SK : FnId → ℕ} (hS : ClStatics fs SB SK) :
    CompleteAtDTB fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
      [gen ^ mfB fs fp iv s w i, gen ^ L.length] (Returns (digestCells (claimListDigest bytes L)))
      (clHonest L.length) (clB fs SB SK L.length) := by
  have hl : (L.flatMap fun c ↦ (f c).toList).length = claimCells * L.length :=
    mf_length_flatMap (fun c ↦ (f c).toList) (fun c ↦ claimCells_length (f c)) L
  exact claim_list_digest_completeAtTB fs cert (Lin := hLmain fs fp iv s w) (eP := mfB fs fp iv s w i) hn hl
    (fun rd h => by
      have h1 := mf_reads fs fp iv s w h (i := i) (by omega)
      rw [he] at h1
      exact (readsAt_append'.mp h1).1)
    hS.ls hS.l0 hS.l1 hS.t (by rw [claimList_cells hf]; rfl)

/-- **`claim_list_digest` on the leanXMSS table's declared claims.** -/
theorem mainGoalClXTB (hL : GuestLimits s w) {SB SK : FnId → ℕ} (hS : ClStatics fs SB SK) :
    MainGoalClXTB fs cert fp iv s w SB SK := by
  have hn : s.claims.xmss.length < 2 ^ 23 := by
    have := hL.planSlotsBelow2Pow23
    simp only [Coverage.planSlots] at this
    omega
  exact mainGoalClTB fs cert fp iv s w (i := 0) (by omega) LeanXmssClaim.cellBytes_toClaim
    (dups := (xPlan s w).duplicates) (by rw [← List.flatMap_append]; rfl) hn hS

/-- **`claim_list_digest` on the leanSPHINCS table's declared claims.** -/
theorem mainGoalClSTB (hL : GuestLimits s w) {SB SK : FnId → ℕ} (hS : ClStatics fs SB SK) :
    MainGoalClSTB fs cert fp iv s w SB SK := by
  have hn : s.claims.sphincs.length < 2 ^ 23 := by
    have := hL.planSlotsBelow2Pow23
    simp only [Coverage.planSlots] at this
    omega
  exact mainGoalClTB fs cert fp iv s w (i := 1) (by omega) LeanSphincsClaim.cellBytes_toClaim
    (dups := (sPlan s w).duplicates) (by rw [← List.flatMap_append]; rfl) hn hS

end
end LeanVM.Guest.Functions.Main
/-!
# `main` on an honest run, within its words

`MainStatics fs SB SK`: the static bounds every statically bounded callee in `main`'s tree takes
(G7-cnt's certificates): `SB g` bounds every valid tree of a static callee `g`
(`TotalLe`), a static loop helper `g`'s run `iterK fs SK g` words per iteration and its phantom
frame `fs g` once (`TotalLeOn … LoopPre`).
`hDvB`: `da_verify`'s bound at the directly held DA claim's witness. `mainBsH`: the non-static callees' bounds
(`clB`, `hDvB`, `aggB`, `l5B` with `ccBM`), `Bmain`: `main`'s, `mainBH` at those.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
open LeanVM.Guest.Functions (LowDef DisjL Within CompleteAtDTB Returns)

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
(`clB`), `da_verify` (`hDvB`), `aggregate_claims` (`aggB`), the children's loop (`l5B`, each
child's claim lists' digests within `ccBM`, child `c`'s `verify_sub` within `Bv c`). -/
def mainBsH (fs : FnId → ℕ) (SB SK : FnId → ℕ) (Bv : ℕ → ℕ) (s : NodeStatement) (w : NodeWitness) :
    MainBs :=
  ⟨Functions.Digest.clB fs SB SK s.claims.xmss.length, Functions.Digest.clB fs SB SK s.claims.sphincs.length,
    hDvB fs SB SK w, aggB fs SB SK w.children.length,
    l5B fs SB (fun c => Functions.Digest.ccBM fs SB (hMonoX s w c) (hKid s w c).ex)
      (fun c => Functions.Digest.ccBM fs SB (hMonoS s w c) (hKid s w c).es) Bv w⟩

/-- **`main`'s words on the honest run** at `fp`: its frame and buffers, `exponent_tables`', every
other callee's bound (`mBs`, `kidsBoundL` over `mKids`). -/
def Bmain (fs : FnId → ℕ) (SB SK : FnId → ℕ) (Bv : ℕ → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement)
    (w : NodeWitness) : ℕ :=
  mainBH fs SB SK (hData iv s w) (hm fs fp iv s w) (hLmain fs fp iv s w) (mainBsH fs SB SK Bv s w)

end
end LeanVM.Guest.Functions.Main
