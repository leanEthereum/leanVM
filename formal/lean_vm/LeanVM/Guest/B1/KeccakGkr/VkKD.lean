/-
  LeanVM.Guest.B1.KeccakGkr.VkKD

  The Keccak reduction's functions: the words their permutations write, on a tree.
-/

module

public import LeanVM.Guest.B1.Fs.ChainData
public import LeanVM.Guest.B1.KeccakGkr.VkKeccak
public import LeanVM.Guest.B1.KeccakGkr.LayerKeccak
public import LeanVM.Guest.B1.KeccakGkr.FlatGBE
import LeanVM.Guest.B1.Common.Find

/-!
# The Keccak reduction's permutations, on a tree

`vkChainFns`: `verify_keccak`, its loop, `keccak_plain_rounds`' and `keccak_layer`'s specializations and the
layers' loops, each with its chains (`VkKeccak.lean`, `LayerKeccak.lean`). `kChains g`: function `g`'s chains, none
for a function outside them.

* `KD g σ`: a node's chains write their sponges' words from some states (`ChainsData`); `exKT rd t`: `t` exact at
  every node on `rd` (`exT`) and `KD` at every node, the tree predicate of the reduction's completeness.
* `vkChainFns_keccakExact`: a node of one of them whose path holds, whose chains write their sponges' words and
  whose tokens name their states is exact (`KeccakExactAt`); `keccakChainExactFn_of`: a valid tree each of whose
  nodes has such states is exact at every node of each of them (`KeccakChainExactFn`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **The Keccak reduction's functions with their chains.** -/
noncomputable def vkChainFns : List ChainFn :=
  ⟨fn_idx% «verify_keccak», fn% «verify_keccak», [], vkChains, vkNeed⟩ ::
    ⟨fn_idx% «verify_keccak_loop0», fn% «verify_keccak_loop0», [], vkLoop0Chains, vkLoop0Need⟩ ::
      (plainFam ++ layerFam ++ layerLoop0Fam ++ layerLoop1Fam)

/-- Function `g`'s chains: its entry's in `vkChainFns`, none outside them. -/
noncomputable def kChains (g : FnId) : List (List PermSpec) :=
  ((vkChainFns.find? fun q => q.f == g).map ChainFn.cs).getD []

/-- Function `g`'s constants of its caller's waiting scalars' tags (`ChainFn.ext`). -/
noncomputable def kExt (g : FnId) : List Atom := ((vkChainFns.find? fun q => q.f == g).map ChainFn.ext).getD []

/-- **A node's chains write their sponges' words**, from some states, and its caller's waiting scalars' tags
hold. -/
def KD (g : FnId) (σ : Val) : Prop :=
  (∃ S : ℕ → KeccakState, ChainsData σ S (kChains g)) ∧ ∀ rd, ∀ a ∈ kExt g, a.Holds rd σ

/-- **The reduction's tree predicate**: exact at every node on `rd`, `KD` at every node. -/
abbrev exKT (rd : Reader) (t : Tree) : Prop := exT rd t ∧ t.Every KD

theorem exKT.exT {rd : Reader} {t : Tree} (h : exKT rd t) : exT rd t := h.1

/-- A function outside the reduction's has no chains. -/
theorem kd_of_kChains_nil {g : FnId} (h : kChains g = []) (he : kExt g = []) (σ : Val) : KD g σ :=
  ⟨⟨fun _ => zeroState, h ▸ chainsData_nil _⟩, fun _ a ha => by simp [he] at ha⟩

/-- Each member is found and passes `ChainsOk`. -/
theorem vkChainFns_spec : ∀ q ∈ vkChainFns,
    coreProgram.find? q.f = some q.fn ∧ ChainsOk q.fn.body q.ext [] q.cs q.need = true := by
  intro q hq
  simp only [vkChainFns, List.mem_cons, List.mem_append] at hq
  rcases hq with rfl | rfl | ((h | h) | h) | h
  · exact ⟨coreProgram_find?_at (j := idx% «verify_keccak») rfl, vkChains_ok⟩
  · exact ⟨coreProgram_find?_at (j := idx% «verify_keccak_loop0») rfl, vkLoop0Chains_ok⟩
  · exact ⟨plainFam_find q h, List.all_eq_true.mp plainFam_ok q h⟩
  · exact ⟨layerFam_find q h, List.all_eq_true.mp layerFam_ok q h⟩
  · exact ⟨layerLoop0Fam_find q h, List.all_eq_true.mp layerLoop0Fam_ok q h⟩
  · exact ⟨layerLoop1Fam_find q h, List.all_eq_true.mp layerLoop1Fam_ok q h⟩

/-- A member's chains are its entry's: no two members share a function. -/
theorem kChains_of_mem : ∀ q ∈ vkChainFns, kChains q.f = q.cs ∧ kExt q.f = q.ext := by
  intro q hq
  simp only [vkChainFns, List.mem_cons, List.mem_append] at hq
  rcases hq with rfl | rfl | ((h | h) | h) | h
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  all_goals
    simp only [plainFam, layerFam, layerLoop0Fam, layerLoop1Fam, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

variable {rdm rd : Reader} {σ : Val}

/-- **A node of the reduction's functions is exact**: its path holding on a reader `rdm` of the memory, its chains
writing their sponges' words from `S` and its tokens naming those states on the table of `rd`. -/
theorem vkChainFns_keccakExact {q : ChainFn} (hq : q ∈ vkChainFns) {fn : Fn} (hf : coreProgram.find? q.f = some fn)
    {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hext : ∀ a ∈ q.ext, a.Holds rdm σ) {S : ℕ → KeccakState} (hD : ChainsData σ S q.cs)
    (hT : ChainsTok rd σ S q.cs) : KeccakExactAt coreProgram rd q.f σ := by
  obtain ⟨hf', hok⟩ := vkChainFns_spec q hq
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  exact keccakExactAt_chains hf hw hes hok hext
    (fun _ h => absurd h List.not_mem_nil) (chainsOut_of hD hT)

/-- A valid tree's every node runs its path, holding on the reader. -/
theorem every_path_of_valid {t : Tree} {args rets : List E} (hv : t.Valid coreProgram rdm args rets) :
    t.Every fun g σ => ∃ fn es vs, coreProgram.find? g = some fn ∧ walk σ fn.body = .ret es vs ∧
      ∀ e ∈ es, e.Holds rdm σ :=
  every_of_everyIn (S := fun _ => True)
    (fun _ _ fn hf => ⟨fun _ _ => trivial, fun _ es vs hw hes => ⟨fn, es, vs, hf, hw, hes⟩⟩) t hv trivial

/-- **The reduction's functions are exact on a tree** valid on a reader `rdm` of the memory, each of whose nodes
has states from which its chains write their sponges' words and its tokens name them on the table of `rd`. -/
theorem keccakChainExactFn_of {t : Tree} {args rets : List E} (hv : t.Valid coreProgram rdm args rets)
    (hK : t.Every KD) (h : t.Every fun g σ => ∃ S, ChainsData σ S (kChains g) ∧ ChainsTok rd σ S (kChains g)) :
    ∀ q ∈ vkChainFns, KeccakChainExactFn rd t q.f := by
  intro q hq
  refine Tree.Every.mono (fun g σ hg hgf => ?_) (((every_path_of_valid hv).and hK).and h)
  subst hgf
  obtain ⟨⟨⟨fn, es, vs, hf, hw, hes⟩, -, hx⟩, S, hD, hT⟩ := hg
  obtain ⟨hc, he⟩ := kChains_of_mem q hq
  rw [hc] at hD hT
  exact vkChainFns_keccakExact hq hf hw hes (fun a ha => hx rdm a (he ▸ ha)) hD hT

end
end LeanVM.Guest.B1.VerifySub
