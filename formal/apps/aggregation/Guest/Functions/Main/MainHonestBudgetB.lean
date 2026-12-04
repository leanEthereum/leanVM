/-
  Guest.Functions.Main.MainHonestBudgetB

  `main`'s words on a node's honest run (G7's budget), `Bmain`: an explicit function of the statement, the witness,
  the static bounds and `verify_sub`'s bound.
-/

module

public import Guest.Functions.Main.MainHonestB
public import Guest.Functions.Main.MainGoalsHClTBP
public import Guest.Functions.Main.MainGoalsDvT
public import Guest.Functions.Main.MainGoalsG
public import Guest.Functions.Da.DvBound
public import Guest.AcceptableChild
public import Guest.Data.NameStrings
public import Guest.Functions.Main.MainGoalsClT
public import Guest.Functions.Digest.ClaimListAtTB
public import Guest.Functions.Main.AggAtTB
public import Guest.Batch.Node
public import Guest.Functions.Main.MainGoalsHKid
public import Guest.Functions.Main.AggAt
public import Zkvm.Verifier.DeferredShape
public import Guest.Functions.Main.MainGoalsHL5T
public import Guest.Functions.Main.AggAtT

/-!
# `main` on an honest run, for the budget

`mainPredsH w Pd Pvs`: `main`'s callees' predicates, of honest shape on its claim lists' digests,
each child's and `aggregate_claims`; `Pd` on `da_verify`'s, `Pvs c` on child `c`'s
`verify_sub`'s.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
open LeanVM.Guest.Functions (LowDef DisjL Within CompleteAtDT Returns)

@[expose] public section

/-- **`main`'s callees' predicates for the budget.** -/
def mainPredsH (s : NodeStatement) (w : NodeWitness) (Pd : Tree → Prop) (Pvs : ℕ → Tree → Prop) :
    MainPreds :=
  ⟨clHonest s.claims.xmss.length, clHonest s.claims.sphincs.length, Pd, aggHonest w.children.length,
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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
  Common.KeccakHash Common.Parameters
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.Functions (CompleteAtD Returns bufL)

@[expose] public section

variable (fs : FnId → ℕ) (fp : ℕ) {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-- The children's claims as `aggregate_claims` batches them. -/
abbrev hKids (iv : Digest256) (w : NodeWitness) : List ChildClaims :=
  w.children.map fun c ↦ ⟨statementDigest iv c.statement, c.freshClaim, c.statement.deferredClaim⟩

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
  have r6 := reads_hLmain fs fp iv s w hM (i := 5) (by omega)
  have r7 := reads_hLmain fs fp iv s w hM (i := 6) (by omega)
  have r8 := reads_hLmain fs fp iv s w hM (i := 7) (by omega)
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

set_option maxRecDepth 100000 in
/-- `tabs = g_squares · g^236`'s word. -/
theorem word_winTab : word 133823759239872512 0 = gen ^ winTabAt := by
  show _ = gen ^ 236
  rw [word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by unfold u128Bound; omega)]
  congr 1

/-- **`main`'s words hold the bit windows at `tabs`**, the exponent table's window section. -/
theorem hLmain_winTabs {rd : Reader} (hM : Functions.Main.MemL rd (hLmain fs fp iv s w)) :
    WinTabs rd ((hm fs fp iv s w).et * word 133823759239872512 0) := by
  have hq : (etB fs (mK0 (hData iv s w) fs fp), expTabAllWords) ∈ hLmain fs fp iv s w :=
    List.mem_append_right _ (by simp [etL])
  rw [word_winTab]
  exact winTabs_of_expWinTab (expTables_of_reads (Da.reads_of_memL hM hq)).2

/-- **`main`'s words hold the bit windows' words at `tabs`**, in the exponent table's entry. -/
theorem hLmain_tabsIn : ∀ e < 2 ^ 11, ∃ i,
    ((hm fs fp iv s w).et * word 133823759239872512 0 * gen ^ e).limb 0 * addressOfIndex 0 =
      addressOfIndex i ∧ Functions.Main.RegionL (hLmain fs fp iv s w) i := by
  intro e he
  have hq : (etB fs (mK0 (hData iv s w) fs fp), expTabAllWords) ∈ hLmain fs fp iv s w :=
    List.mem_append_right _ (by simp [etL])
  refine ⟨etB fs (mK0 (hData iv s w) fs fp) + (winTabAt + e + 0), ?_,
    Da.regionL_of_mem hq (by rw [length_expTabAllWords]; simp only [winTabAt]; omega)⟩
  rw [word_winTab]
  show (gen ^ etB fs (mK0 (hData iv s w) fs fp) * gen ^ winTabAt * gen ^ e).limb 0 * addressOfIndex 0 = _
  rw [← pow_add, ← pow_add, Da.limb0_gen_pow_mul]
  exact congrArg _ (by omega)
end
end LeanVM.Guest.Functions.Main

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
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
    {bytecode : List K} (hbl : bytecode.length = 2 ^ bytecodeVars) (hrel : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) : (hm fs fp iv s w).nc ≠ 0 →
      CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp iv s w)
        [gen ^ (hm fs fp iv s w).nc, (hm fs fp iv s w).a394, (hm fs fp iv s w).a400,
          (hm fs fp iv s w).a406, (hm fs fp iv s w).a417,
          (hm fs fp iv s w).et * word 133823759239872512 0] (Returns [])
        (fun rd t => (aggHonest (hm fs fp iv s w).nc t ∧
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
  have hdst := mem_hLmain fs fp iv s w (i := 9) (by omega)
  simp only [hOwn, List.getD_cons_succ, List.getD_cons_zero] at hdst
  have := aggregate_claims_completeAtTBRE fs cert SB SK h25 h26 h27 hbs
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
`mainGoalClXTB`, `mainGoalClSTB`.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
  Common.KeccakHash Common.Parameters
open LeanVM.Guest.Functions.Digest
open LeanVM.Guest.Functions (CompleteAtDT CompleteAtDTB Returns)
open LeanVM.Guest.Hints (claimCells)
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

/-- **`claim_list_digest` on the leanXMSS table's declared claims, by a tree of honest shape, within
`clB`.** -/
theorem mainGoalClXTB (hL : GuestLimits s w) {SB SK : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»))
    (hL15 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop0» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop0» + fs
          fn_idx% «claim_list_chain_loop0»))
    (hL16 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop1» + fs
          fn_idx% «claim_list_chain_loop1»))
    (hCL : TotalLe coreProgram fs fn_idx% «claim_list_tail» (fun _ => SB fn_idx% «claim_list_tail»)) :
    MainGoalClXTB fs cert fp iv s w SB SK := by
  have hn : s.claims.xmss.length < 2 ^ 23 := by
    have := hL.planSlotsBelow2Pow23
    simp only [Coverage.planSlots] at this
    omega
  have e : (hOwn iv s w).getD 0 [] =
      s.claims.xmss.flatMap (fun c => claimCells c.1.root c.1.parameter c.2) ++
        (xPlan s w).duplicates.flatMap (fun c => claimCells c.1.root c.1.parameter c.2) := by
    rw [← List.flatMap_append]; rfl
  have hl := mf_length_flatMap (fun c : LeanXmssClaim => claimCells c.1.root c.1.parameter c.2)
    (fun c => mf_claimCells_length c.1.root c.1.parameter c.2) s.claims.xmss
  have key := claim_list_digest_completeAtTB fs cert (Lin := hLmain fs fp iv s w)
    (eP := mfB fs fp iv s w 0) hn hl
    (fun rd h => by
      have h1 := mf_reads fs fp iv s w h (i := 0) (by omega)
      rw [e] at h1
      exact (readsAt_append'.mp h1).1)
    hLS hL15 hL16 hCL
  have ha : (hm fs fp iv s w).a77 = gen ^ mfB fs fp iv s w 0 := rfl
  have hn' : (hm fs fp iv s w).nlx = s.claims.xmss.length := rfl
  have hd : (hm fs fp iv s w).xd = claimListDigest HashSig.PublicKey.toBytes s.claims.xmss := rfl
  unfold MainGoalClXTB clHonest
  rw [ha, hn', hd, mf_xmss_digest]
  exact key.lowMono (by norm_num)

/-- **`claim_list_digest` on the leanSPHINCS table's declared claims, by a tree of honest shape,
within `clB`.** -/
theorem mainGoalClSTB (hL : GuestLimits s w) {SB SK : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»))
    (hL15 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop0» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop0» + fs
          fn_idx% «claim_list_chain_loop0»))
    (hL16 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop1» + fs
          fn_idx% «claim_list_chain_loop1»))
    (hCL : TotalLe coreProgram fs fn_idx% «claim_list_tail» (fun _ => SB fn_idx% «claim_list_tail»)) :
    MainGoalClSTB fs cert fp iv s w SB SK := by
  have hn : s.claims.sphincs.length < 2 ^ 23 := by
    have := hL.planSlotsBelow2Pow23
    simp only [Coverage.planSlots] at this
    omega
  have e : (hOwn iv s w).getD 1 [] =
      s.claims.sphincs.flatMap (fun c => claimCells c.1.publicSeed c.1.root c.2) ++
        (sPlan s w).duplicates.flatMap (fun c => claimCells c.1.publicSeed c.1.root c.2) := by
    rw [← List.flatMap_append]; rfl
  have hl := mf_length_flatMap (fun c : LeanSphincsClaim => claimCells c.1.publicSeed c.1.root c.2)
    (fun c => mf_claimCells_length c.1.publicSeed c.1.root c.2) s.claims.sphincs
  have key := claim_list_digest_completeAtTB fs cert (Lin := hLmain fs fp iv s w)
    (eP := mfB fs fp iv s w 1) hn hl
    (fun rd h => by
      have h1 := mf_reads fs fp iv s w h (i := 1) (by omega)
      rw [e] at h1
      exact (readsAt_append'.mp h1).1)
    hLS hL15 hL16 hCL
  have ha : (hm fs fp iv s w).a80 = gen ^ mfB fs fp iv s w 1 := rfl
  have hn' : (hm fs fp iv s w).nls = s.claims.sphincs.length := rfl
  have hd : (hm fs fp iv s w).sd = claimListDigest Sphincs.PublicKey.toBytes s.claims.sphincs := rfl
  unfold MainGoalClSTB clHonest
  rw [ha, hn', hd, mf_sphincs_digest]
  exact key.lowMono (by norm_num)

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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
open LeanVM.Guest.Functions (LowDef DisjL Within CompleteAtDTB Returns)

@[expose] public section

/-- **The static bounds of `main`'s tree** (G7-cnt's certificates at `fs`). -/
structure MainStatics (fs : FnId → ℕ) (SB SK : FnId → ℕ) : Prop where
  main : MainStaticsMain fs SB SK
  dv : Da.DvStaticB fs SB SK
  ls : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)
  l15 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop0» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop0» + fs
        fn_idx% «claim_list_chain_loop0»)
  l16 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop1» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop1» + fs
        fn_idx% «claim_list_chain_loop1»)
  cl : TotalLe coreProgram fs fn_idx% «claim_list_tail» (fun _ => SB fn_idx% «claim_list_tail»)
  l25 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop0» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop0» + fs
        fn_idx% «aggregate_claims_loop0»)
  l26 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop1» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs
        fn_idx% «aggregate_claims_loop1»)
  l27 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop2» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs
        fn_idx% «aggregate_claims_loop2»)
  bs : TotalLe coreProgram fs fn_idx% «batch_sumcheck__L23» (fun _ => SB fn_idx% «batch_sumcheck__L23»)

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
