/-
  LeanVM.Guest.B1.KeccakGkr.VkKNode

  A node of the Keccak reduction's functions is `KNode` with a decoration naming its chains' states.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpecTok
public import LeanVM.Guest.B1.KeccakGkr.VkKD
public import LeanVM.Guest.Memory.GuestFresh
public import LeanVM.Guest.Bridge.Pair

/-!
# The reduction's nodes at every re-choice of their tokens

`vkChainFns_keccakExact` gives a node of the reduction exact from its chains' words (`ChainsData`) and tokens
(`ChainsTok`). At a valuation equal to the node's off its token values and temporaries, the values the words read
(`chainKeep`: each permutation's scalars, challenge and second cells) are the node's, so its words are; the chains'
tokens (`chainsToks`) name the decoration's states by hypothesis. `KNode.of_chainFn` packages this.

`chainsSpL σ S cs`: the decoration of a node's chains as a list, chain `k`'s first token at `S k`, each
permutation's token at its output; `spOf L base` reads it, `base` past it. With distinct keys it is a decoration of
the chains (`chainsSp_spOf`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## The values a chain reads -/

/-- A permutation's data values: its challenge cell, its second cell, its scalars. -/
def _root_.LeanVM.Guest.B1.PermSpec.keep (p : PermSpec) : List V := p.c :: p.d :: p.cells.map (·.1)

/-- The data values a node's chains read. -/
def chainKeep (cs : List (List PermSpec)) : List V := cs.flatten.flatMap PermSpec.keep

/-- A node's chains' tokens. -/
def chainsToks (cs : List (List PermSpec)) : List V := cs.flatMap chainToks

theorem _root_.LeanVM.Guest.B1.PermSpec.keep_uses (p : PermSpec) : ∀ v ∈ p.keep, v ∈ atomUses p.atom := by
  intro v hv
  simp only [PermSpec.keep, List.mem_cons, List.mem_map] at hv
  simp only [atomUses, PermSpec.atom, PermSpec.msgs, List.mem_append, List.mem_cons, List.mem_flatMap,
    List.not_mem_nil, or_false]
  rcases hv with rfl | rfl | ⟨q, hq, rfl⟩
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inl (Or.inl ⟨q, hq, Or.inl rfl⟩)

variable {σ σ' : Val}

theorem _root_.LeanVM.Guest.B1.PermSpec.out_keep {p : PermSpec} (h : ∀ v ∈ p.keep, σ' v = σ v) (S : KeccakState) :
    p.out σ' S = p.out σ S := by
  have : p.pend σ' = p.pend σ := List.map_congr_left fun q hq => by
    rw [h q.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq)))]
  simp only [PermSpec.out, this]

theorem chainData_congr : ∀ {S : KeccakState} {ps : List PermSpec}, (∀ p ∈ ps, ∀ v ∈ p.keep, σ' v = σ v) →
    ChainData σ S ps → ChainData σ' S ps
  | _, [], _, _ => trivial
  | _, p :: ps, h, ⟨h0, h1, hd⟩ => by
    have hp := h p List.mem_cons_self
    rw [ChainData, PermSpec.out_keep hp, hp p.c List.mem_cons_self,
      hp p.d (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact ⟨h0, h1, chainData_congr (fun q hq => h q (List.mem_cons_of_mem _ hq)) hd⟩

theorem chainSp_congr {sp : V → KeccakState} : ∀ {S : KeccakState} {ps : List PermSpec},
    (∀ p ∈ ps, ∀ v ∈ p.keep, σ' v = σ v) → ChainSp sp σ S ps → ChainSp sp σ' S ps
  | _, [], _, _ => trivial
  | _, p :: ps, h, ⟨h0, hd⟩ => by
    have hp := h p List.mem_cons_self
    rw [ChainSp, PermSpec.out_keep hp]
    exact ⟨h0, chainSp_congr (fun q hq => h q (List.mem_cons_of_mem _ hq)) hd⟩

/-- **Chains read the same words at a valuation equal on their data values.** -/
theorem chainsData_congr {S : ℕ → KeccakState} {cs : List (List PermSpec)} (h : ∀ v ∈ chainKeep cs, σ' v = σ v)
    (hD : ChainsData σ S cs) : ChainsData σ' S cs := fun k hk =>
  chainData_congr (fun p hp v hv => h v (List.mem_flatMap.mpr ⟨p, List.mem_flatten.mpr ⟨_, List.getElem_mem hk, hp⟩,
    hv⟩)) (hD k hk)

theorem chainsSp_congr {sp : V → KeccakState} {S : ℕ → KeccakState} {cs : List (List PermSpec)}
    (h : ∀ v ∈ chainKeep cs, σ' v = σ v) (hsp : ChainsSp sp σ S cs) : ChainsSp sp σ' S cs := fun k hk =>
  ⟨(hsp k hk).1, chainSp_congr (fun p hp v hv => h v (List.mem_flatMap.mpr
    ⟨p, List.mem_flatten.mpr ⟨_, List.getElem_mem hk, hp⟩, hv⟩)) (hsp k hk).2⟩

/-! ## Path values are no temporaries -/

/-- A value a path's event names is none of the function's temporaries. -/
theorem not_temps_of_path {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {σ : Val} {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) {e : Ev} (he : e ∈ es) {v : V} (hv : v ∈ e.uses) :
    v ∉ coreProgram.temps f := by
  intro ht
  rw [Program.temps, hf] at ht
  have hW := walk_within (σ := σ) fn.body
  rw [hw] at hW
  exact ((coreProgram_fresh fn (List.mem_of_find?_eq_some hf)).2 v ht).1 (hW.1 e he v hv)

/-! ## `KNode` -/

variable {tk : FnId → V → Bool}

/-- **A node of the reduction's functions is `KNode`**: outside `freeFns`, its chains' permutations on its spine,
their data values no tokens, their tokens tokens, the constants of its caller's tags kept, its chains writing their
sponges' words from `S` and its decoration naming their states. -/
theorem KNode.of_chainFn {q : ChainFn} (hq : q ∈ vkChainFns) (hnf : q.f ∉ freeFns)
    (hspine : ∀ p ∈ q.cs.flatten, p.atom ∈ Bridge.spine q.fn.body)
    (hkeep : ∀ v ∈ chainKeep q.cs, tk q.f v = false) (htok : ∀ v ∈ chainsToks q.cs, tk q.f v = true)
    (hextk : ∀ a ∈ q.ext, ∀ v ∈ atomUses a ++ atomTmps a, tk q.f v = false ∧ v ∉ coreProgram.temps q.f)
    (hext : ∀ rd, ∀ a ∈ q.ext, a.Holds rd σ) {S : ℕ → KeccakState} (hD : ChainsData σ S q.cs)
    {sp : V → KeccakState} (hsp : ChainsSp sp σ S q.cs) : KNode coreProgram tk q.f σ sp [] := by
  intro σ' hσ rdm rd fn es vs hf hw hes hnamed
  have hq0 := (vkChainFns_spec q hq).1
  have hfn : fn = q.fn := Option.some.inj (hf.symm.trans hq0)
  subst hfn
  have hk : ∀ v ∈ chainKeep q.cs, σ' v = σ v := fun v hv => by
    obtain ⟨p, hp, hv⟩ := List.mem_flatMap.mp hv
    exact hσ v (hkeep v (List.mem_flatMap.mpr ⟨p, hp, hv⟩))
      (not_temps_of_path hf hw (Bridge.spine_on_path _ hw _ (hspine p hp)) (p.keep_uses v hv))
  refine keccakExactAtF_of_not_free hnf (vkChainFns_keccakExact hq hf hw hes
    (fun a ha => (atom_holds_congr a fun v hv => hσ v (hextk a ha v hv).1 (hextk a ha v hv).2).mpr (hext rdm a ha))
    (chainsData_congr hk hD) (chainsTok_of_named (chainsSp_congr hk hsp) fun ps hps v hv => ?_))
  have hvt : tk q.f v = true := htok v (List.mem_flatMap.mpr ⟨ps, hps, hv⟩)
  refine hnamed v hvt (Or.inr ?_)
  obtain ⟨p, hp, hpv⟩ : ∃ p ∈ ps, v = p.tok ∨ v = p.t' := by
    simp only [chainToks, List.mem_append] at hv
    rcases hv with hv | hv
    · cases hh : ps.head? with
      | none => simp [hh] at hv
      | some p =>
        simp only [hh, Option.map_some, Option.toList_some, List.mem_singleton] at hv
        exact ⟨p, List.mem_of_mem_head? hh, Or.inl hv⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact ⟨p, hp, Or.inr rfl⟩
  refine ⟨.atom p.atom, Bridge.spine_on_path _ hw _ (hspine p (List.mem_flatten.mpr ⟨ps, hps, hp⟩)), ?_⟩
  simp only [Ev.uses, atomUses, PermSpec.atom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases hpv with rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-! ## Decorations of chains -/

/-- A chain's permutations' tokens at their outputs, from the state `S`. -/
def chainSpL (σ : Val) : KeccakState → List PermSpec → List (V × KeccakState)
  | _, [] => []
  | S, p :: ps => (p.t', p.out σ S) :: chainSpL σ (p.out σ S) ps

/-- **A node's chains' tokens at their states**: chain `k`'s first token at `S k`, each permutation's at its
output, from chain `k0` on. -/
def chainsSpL (σ : Val) (S : ℕ → KeccakState) : ℕ → List (List PermSpec) → List (V × KeccakState)
  | _, [] => []
  | k, ps :: cs => (ps.head?.map fun p => (p.tok, S k)).toList ++ chainSpL σ (S k) ps ++ chainsSpL σ S (k + 1) cs

/-- A decoration read from a list of states, `base` past it. -/
def spOf (L : List (V × KeccakState)) (base : V → KeccakState) (v : V) : KeccakState := (L.lookup v).getD (base v)

theorem lookupV_of_mem {β : Type} : ∀ {L : List (V × β)} {a : V} {b : β}, (L.map Prod.fst).Nodup → (a, b) ∈ L →
    L.lookup a = some b
  | (x, y) :: L, a, b, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with h0 | h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
      simp [List.lookup]
    · have hne : a ≠ x := by
        rintro rfl
        exact hn.1 (List.mem_map.mpr ⟨(a, b), h1, rfl⟩)
      have : (a == x) = false := by simpa using hne
      simp only [List.lookup, this]
      exact lookupV_of_mem hn.2 h1

theorem chainSpL_keys (σ : Val) : ∀ (S : KeccakState) (ps : List PermSpec),
    (chainSpL σ S ps).map Prod.fst = ps.map PermSpec.t'
  | _, [] => rfl
  | _, _ :: ps => by simp [chainSpL, chainSpL_keys σ _ ps]

theorem chainsSpL_keys (σ : Val) (S : ℕ → KeccakState) : ∀ (k : ℕ) (cs : List (List PermSpec)),
    (chainsSpL σ S k cs).map Prod.fst = chainsToks cs
  | _, [] => rfl
  | k, ps :: cs => by
    rw [chainsSpL, List.map_append, List.map_append, chainSpL_keys, chainsSpL_keys σ S (k + 1) cs]
    cases ps <;> simp [chainsToks, chainToks]

theorem chainSp_of_sub {sp : V → KeccakState} : ∀ {S : KeccakState}
    {ps : List PermSpec}, (∀ q ∈ chainSpL σ S ps, sp q.1 = q.2) → ChainSp sp σ S ps
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨h _ List.mem_cons_self, chainSp_of_sub fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

theorem chainsSp_of_sub {sp : V → KeccakState} {S : ℕ → KeccakState} : ∀ (k0 : ℕ) (cs : List (List PermSpec)),
    (∀ q ∈ chainsSpL σ S k0 cs, sp q.1 = q.2) → ∀ k (h : k < cs.length),
      (∀ p ∈ cs[k].head?, sp p.tok = S (k0 + k)) ∧ ChainSp sp σ (S (k0 + k)) cs[k]
  | _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | k0, ps :: cs, hs, 0, _ => by
    simp only [Nat.add_zero, List.getElem_cons_zero]
    refine ⟨fun p hp => hs (p.tok, S k0) (List.mem_append_left _ (List.mem_append_left _ ?_)),
      chainSp_of_sub fun q hq => hs q (List.mem_append_left _ (List.mem_append_right _ hq))⟩
    simp [Option.mem_def.mp hp]
  | k0, ps :: cs, hs, k + 1, h => by
    have := chainsSp_of_sub (k0 + 1) cs (fun q hq => hs q (List.mem_append_right _ hq)) k (by simpa using h)
    rw [show k0 + (k + 1) = k0 + 1 + k by omega]
    exact this

/-- **The list's decoration names the chains' states**, its keys distinct. -/
theorem chainsSp_spOf {S : ℕ → KeccakState} {cs : List (List PermSpec)} (hn : (chainsToks cs).Nodup)
    (base : V → KeccakState) : ChainsSp (spOf (chainsSpL σ S 0 cs) base) σ S cs := by
  intro k hk
  have := chainsSp_of_sub (sp := spOf (chainsSpL σ S 0 cs) base) 0 cs (fun q hq => by
    rw [spOf, lookupV_of_mem (by rw [chainsSpL_keys]; exact hn) hq]; rfl) k hk
  simpa using this

/-- Past the chains' tokens the decoration is `base`. -/
theorem spOf_base {L : List (V × KeccakState)} {base : V → KeccakState} {v : V} (h : v ∉ L.map Prod.fst) :
    spOf L base v = base v := by
  have : L.lookup v = none := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [List.map_cons, List.mem_cons, not_or] at h
      have : (v == x.1) = false := by simpa using h.1
      simp only [List.lookup, this]
      exact ih h.2
  simp [spOf, this]

end
end LeanVM.Guest.B1.VerifySub
