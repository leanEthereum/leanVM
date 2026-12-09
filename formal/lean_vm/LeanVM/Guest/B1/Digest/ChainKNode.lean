/-
  LeanVM.Guest.B1.Digest.ChainKNode

  A function whose `KECCAK`s are sponge chains (`pathsOk`) is `KNode` with a decoration naming its chains' states:
  its exactness at every re-choice of its token values and temporaries.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpecTok
public import LeanVM.Guest.Memory.Retok

/-!
# Chains at every re-choice of their tokens

`keccakExactAt_of_paths` gives a chain function's exactness from its chains' start states, tokens and last words.
At a valuation `σ'` equal to the node's `σ` off its token values and temporaries, the values those facts read
besides the tokens (`pathsKeep`: branch conditions, message cells, returned values) are `σ`'s, so the path, the
chains' states and the returned words are `σ`'s; the tokens (`pathsToks`: a chain's continued token, each block's
written token) name the decoration's states by hypothesis. `KNode.of_paths` packages this.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-- A chain's message values. -/
def ChainSpec.msgVars (s : ChainSpec) : List V := s.msg.filterMap id

/-- A chain's tokens: the continued one, each block's written one. -/
noncomputable def ChainSpec.toks (s : ChainSpec) : List V :=
  s.init.toList ++ (List.range s.nb).filterMap fun k =>
    if (chainFlags s.init.isSome s.final s.lastOuts.length s.nb k).more then some ((s.outsV k).getD 2 default)
    else none

/-- **The values a chain function's exactness reads besides its tokens**: its branch conditions, its chains'
message values, its returned values. -/
noncomputable def pathsKeep (body : List Stmt) (specs : List (Guards × ChainSpec)) : List V :=
  Stmt.condsList body ++ specs.flatMap (fun gs => gs.2.msgVars) ++ retOf body

/-- **A chain function's tokens**: its chains'. -/
noncomputable def pathsToks (specs : List (Guards × ChainSpec)) : List V := specs.flatMap fun gs => gs.2.toks

namespace ChainSpec

variable {s : ChainSpec} {σ σ' : Val}

theorem vals_congr (h : ∀ v ∈ s.msgVars, σ' v = σ v) : s.vals σ' = s.vals σ := by
  unfold vals
  refine List.map_congr_left fun o ho => ?_
  cases o with
  | none => rfl
  | some v => exact h v (List.mem_filterMap.mpr ⟨_, ho, rfl⟩)

theorem words_congr (h : ∀ v ∈ s.msgVars, σ' v = σ v) : s.words σ' = s.words σ := by
  simp only [words, vals_congr h]

theorem state_congr (h : ∀ v ∈ s.msgVars, σ' v = σ v) (S0 : KeccakState) (k : ℕ) :
    s.state σ' S0 k = s.state σ S0 k := by
  simp only [state, words_congr h]

/-- A decoration of the chain at `σ` is one at `σ'`, the message values kept. -/
theorem Sp.congr {sp : V → KeccakState} {S0 : KeccakState} (hsp : s.Sp sp σ S0)
    (h : ∀ v ∈ s.msgVars, σ' v = σ v) : s.Sp sp σ' S0 := by
  refine ⟨hsp.1, hsp.2.1, fun k hk hm => ?_⟩
  rw [state_congr h]
  exact hsp.2.2 k hk hm

theorem mem_toks_init {v : V} (h : s.init = some v) : v ∈ s.toks := by
  simp [toks, h]

theorem mem_toks_out {k : ℕ} (hk : k < s.nb) (hm : (chainFlags s.init.isSome s.final s.lastOuts.length s.nb k).more =
    true) : (s.outsV k).getD 2 default ∈ s.toks := by
  simp only [toks, List.mem_append, List.mem_filterMap, List.mem_range]
  exact Or.inr ⟨k, hk, by simp [hm]⟩

end ChainSpec

/-- **A chain function is `KNode`**: outside `freeFns`, on a node whose path holds on a reader `rdm0`, when the
values its exactness reads besides its tokens are neither tokens nor temporaries (`pathsKeep`, and its paths'
guards), its chains' tokens are tokens (`pathsToks`), and each chain of the path it takes has a decoration from a
start state `S0` with, padded, its returned words the last state's cells. -/
theorem KNode.of_paths {tk : FnId → V → Bool} {f : FnId} {fn : Fn} (hfind : coreProgram.find? f = some fn)
    (hfree : f ∉ freeFns) (hret : retFlat fn.body = true) {specs : List (Guards × ChainSpec)}
    (hok : pathsOk fn.body specs = true)
    (hkeep : ∀ v ∈ pathsKeep fn.body specs, tk f v = false ∧ v ∉ coreProgram.temps f)
    (hguard : ∀ p ∈ pathsL fn.body, ∀ c ∈ p.1, tk f c.1 = false ∧ c.1 ∉ coreProgram.temps f)
    (htoks : ∀ v ∈ pathsToks specs, tk f v = true)
    {σ : Val} {sp : V → KeccakState} {es0 : List Ev} {vs0 : List V}
    (hw0 : walk σ fn.body = .ret es0 vs0)
    (hx : ∀ gs ∈ specs, ∀ p ∈ pathsL fn.body, GuardOk σ p.1 → (gs.1.all fun c => decide (c ∈ p.1)) = true →
      (∀ a ∈ p.2, Ev.atom a ∈ es0) →
        ∃ S0, gs.2.Sp sp σ S0 ∧ (gs.2.final = true → gs.2.LastOut σ S0 (vs0.map σ))) :
    KNode coreProgram tk f σ sp [] := by
  intro σ' hσ rdm rd fn' es vs hf' hw hes hnamed
  rw [hfind] at hf'
  cases hf'
  have hk : ∀ v ∈ pathsKeep fn.body specs, σ' v = σ v := fun v hv => hσ v (hkeep v hv).1 (hkeep v hv).2
  have hwe : walk σ' fn.body = walk σ fn.body := walk_congr_conds fn.body fun v hv =>
    hk v (List.mem_append_left _ (List.mem_append_left _ hv))
  have hw' := hw
  rw [hwe, hw0] at hw'
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw'
  refine keccakExactAtF_of_not_free hfree (keccakExactAt_of_pathsE hfind hret hok hw hes ?_)
  intro gs hgs p hp hg hsub hchk hfl hin _
  have hgσ : GuardOk σ p.1 := fun c hc => by
    rw [← hσ c.1 (hguard p hp c hc).1 (hguard p hp c hc).2]
    exact hg c hc
  obtain ⟨S0, hsp, hlast⟩ := hx gs hgs p hp hgσ hsub hin
  have hmsg : ∀ v ∈ gs.2.msgVars, σ' v = σ v := fun v hv =>
    hk v (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨gs, hgs, hv⟩)))
  have hsp' := ChainSpec.Sp.congr hsp hmsg
  -- each block is an event of the node
  have hblk : ∀ k < gs.2.nb, Ev.atom (gs.2.blockAtom k) ∈ es0 := fun k hkn =>
    hin _ (List.mem_filter.mp (hfl ▸ List.mem_map.mpr ⟨k, List.mem_range.mpr hkn, rfl⟩ :
      gs.2.blockAtom k ∈ p.2.filter Atom.isKeccak)).1
  have htk : ∀ v ∈ gs.2.toks, tk f v = true := fun v hv => htoks v (List.mem_flatMap.mpr ⟨gs, hgs, hv⟩)
  obtain ⟨hshape, hparts⟩ := ChainSpec.check_parts hchk
  have hnb : 0 < gs.2.nb := by
    unfold ChainSpec.shapeOk at hshape
    split at hshape
    · simp only [Bool.and_eq_true, beq_iff_eq] at hshape
      rw [hshape.1.1.1]
      exact Nat.succ_pos _
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hshape
      exact hshape.2
  -- the continued token: block `0`'s
  have hi : ∀ v, gs.2.init = some v → rd.TokenOf (σ' v) (sp v) := fun v hv => by
    have ht0 := (hparts 0 hnb).2.1
    simp only [ChainSpec.tokOk, ↓reduceIte, hv, decide_eq_true_eq] at ht0
    refine hnamed v (htk v (ChainSpec.mem_toks_init hv)) (Or.inr ⟨_, hblk 0 hnb, ?_⟩)
    simp [Ev.uses, atomUses, ChainSpec.blockAtom, ht0]
  -- block `k`'s written token
  have ho : ∀ k < gs.2.nb, (chainFlags gs.2.init.isSome gs.2.final gs.2.lastOuts.length gs.2.nb k).more = true →
      rd.TokenOf (σ' ((gs.2.outsV k).getD 2 default)) (sp ((gs.2.outsV k).getD 2 default)) := fun k hkn hm => by
    have hl := (hsp.2.2 k hkn hm).1
    refine hnamed _ (htk _ (ChainSpec.mem_toks_out hkn hm)) (Or.inr ⟨_, hblk k hkn, ?_⟩)
    simp only [Ev.uses, atomUses, ChainSpec.blockAtom, List.mem_append, List.mem_cons]
    refine Or.inr (Or.inr ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    exact List.getElem_mem hl
  obtain ⟨h0, htok⟩ := ChainSpec.tokens_of_named hsp' hi ho
  refine ⟨S0, h0, htok, fun hf => ?_⟩
  have hv : vs0 = retOf fn.body := (walk_paths_ret σ _ hret hw0).1
  have hr : ∀ v ∈ vs0, σ' v = σ v := fun v hv' => hk v (List.mem_append_right _ (hv ▸ hv'))
  rw [List.map_congr_left hr, ChainSpec.LastOut, ChainSpec.state_congr hmsg]
  exact hlast hf

end

end LeanVM.Guest.B1.Digest
