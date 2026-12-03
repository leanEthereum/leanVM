/-
  LeanVM.Guest.B1.Main.MainGoalsHAgTB

  `main`'s honest `aggregate_claims` call, by a tree of honest shape (`aggHonest`) popping the
  batching's hints, every node exact (`mainGoalAgTBRE`, by `aggregate_claims_completeAtTBRE`), within
  its bound before the memory (`aggB`).
-/

module

public import LeanVM.Guest.B1.Main.AggAtTB
public import LeanVM.Guest.Batch.Node
public import LeanVM.Guest.AcceptableChild
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.MainGoalsHBase
public import LeanVM.Guest.B1.Main.AggAt
public import LeanVM.Protocol.Verifier.DeferredShape

/-!
# `aggregate_claims` on an honest run

`hkids_words`: `main`'s words hold each child's words where `aggregate_claims` reads them.
`hLmain_winTabs`: they hold the grind's window tables.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.B1 (CompleteAtD Returns bufL)

@[expose] public section

variable (fs : FnId → ℕ) (fp : ℕ) {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-- The children's claims as `aggregate_claims` batches them. -/
abbrev hKids (iv : Digest256) (w : NodeWitness) : List ChildClaims :=
  w.children.map fun c ↦ ⟨statementDigest iv c.statement, c.freshClaim, c.statement.deferredClaim⟩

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
theorem hLmain_winTabs {rd : Reader} (hM : B1.Main.MemL rd (hLmain fs fp iv s w)) :
    WinTabs rd ((hm fs fp iv s w).et * word 133823759239872512 0) := by
  have hq : (etB fs (mK0 (hData iv s w) fs fp), expTabAllWords) ∈ hLmain fs fp iv s w :=
    List.mem_append_right _ (by simp [etL])
  rw [word_winTab]
  exact winTabs_of_expWinTab (expTables_of_reads (Da.reads_of_memL hM hq)).2

/-- **`main`'s words hold the bit windows' words at `tabs`**, in the exponent table's entry. -/
theorem hLmain_tabsIn : ∀ e < 2 ^ 11, ∃ i,
    ((hm fs fp iv s w).et * word 133823759239872512 0 * gen ^ e).limb 0 * addressOfIndex 0 =
      addressOfIndex i ∧ B1.Main.RegionL (hLmain fs fp iv s w) i := by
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
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.B1 (CompleteAtDT CompleteAtDTB CompleteAtDTBR CompleteAtD Returns bufL)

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
end LeanVM.Guest.B1.Main
