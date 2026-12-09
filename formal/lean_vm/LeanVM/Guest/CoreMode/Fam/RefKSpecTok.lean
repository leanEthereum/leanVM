/-
  LeanVM.Guest.CoreMode.Fam.RefKSpecTok

  `KNode` from a family's exactness given its tokens (`Tok`), stated at every re-choice of the token values; a
  node's chains' tokens named by a decoration (`ChainsSp`, `chainsTok_of_named`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpecFree
public import LeanVM.Guest.B1.Fs.ChainData
public import LeanVM.Guest.B1.Digest.ChainKeccak

/-!
# A family's tokens as a decoration

A family proves its nodes exact given a predicate `Tok rd σ` naming its token values' states (`ChainsTok`,
`LastTok`, …). `KeccakTokFnOff tk Tok t f` is `KeccakTokFn` at every valuation equal to the node's off its token
values and temporaries whose path holds; with `Tok` implied by the node's token values naming a decoration `sp`, it
gives `KNode` (`KNode.of_tokOff`). For a node's chains, `ChainsSp sp σ S cs`: `sp` gives each chain's first token
its start state `S k` and each permutation's token its output; then naming `sp` is `ChainsTok`
(`chainsTok_of_named`). For a sponge chain (`Digest.ChainSpec`), `ChainSpec.Sp`: its first token has its start
state, each block's token its state after it; then naming `sp` is `InitR` and `Tokens` (`ChainSpec.tokens_of_named`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1

@[expose] public section

/-- **`f`'s `KECCAK`s exact given the tokens, at every re-choice of its token values**: each node of `f`, at every
valuation equal to its own off the token values `tk f` and its temporaries whose path holds on a reader of the
memory, is exact on any reader on whose table `Tok` holds. -/
def KeccakTokFnOff (tk : FnId → V → Bool) (Tok : Reader → Val → Prop) (t : Memory.Tree) (f : FnId) : Prop :=
  t.Every fun g σ => g = f → ∀ σ' : Val, (∀ v, tk g v = false → v ∉ coreProgram.temps g → σ' v = σ v) →
    ∀ (rdm rd : Reader) (fn : Fn) (es : List Ev) (vs : List V), coreProgram.find? g = some fn →
      walk σ' fn.body = .ret es vs → (∀ e ∈ es, e.Holds rdm σ') → Tok rd σ' →
      KeccakExactAt coreProgram rd g σ'

variable {tk : FnId → V → Bool} {f : FnId} {σ : Val} {sp : V → KeccakState}

/-- **`KNode` of a node exact given its tokens**, outside `freeFns`: at every re-choice, `Tok` follows from its path's
token values naming the decoration `sp`. -/
theorem KNode.of_tokOff {Tok : Reader → Val → Prop} (hf : f ∉ freeFns)
    (h : ∀ σ' : Val, (∀ v, tk f v = false → v ∉ coreProgram.temps f → σ' v = σ v) →
      ∀ (rdm rd : Reader) (fn : Fn) (es : List Ev) (vs : List V), coreProgram.find? f = some fn →
        walk σ' fn.body = .ret es vs → (∀ e ∈ es, e.Holds rdm σ') → Tok rd σ' →
        KeccakExactAt coreProgram rd f σ')
    (hT : ∀ σ' : Val, (∀ v, tk f v = false → v ∉ coreProgram.temps f → σ' v = σ v) →
      ∀ (rd : Reader) (fn : Fn) (es : List Ev) (vs : List V),
      coreProgram.find? f = some fn → walk σ' fn.body = .ret es vs →
      (∀ p, tk f p = true → (p ∈ fn.params ∨ ∃ e ∈ es, p ∈ e.uses) → rd.TokenOf (σ' p) (sp p)) →
      Tok rd σ') :
    KNode coreProgram tk f σ sp [] :=
  fun σ' hσ rdm rd fn es vs hfn hw hes ht =>
    keccakExactAtF_of_not_free hf (h σ' hσ rdm rd fn es vs hfn hw hes (hT σ' hσ rd fn es vs hfn hw ht))

/-! ## Chains -/

/-- **A decoration of a chain's tokens**: from the state `S`, each permutation's token `t'` has its output. -/
def ChainSp (sp : V → KeccakState) (σ : Val) : KeccakState → List PermSpec → Prop
  | _, [] => True
  | S, p :: ps => sp p.t' = p.out σ S ∧ ChainSp sp σ (p.out σ S) ps

/-- **A decoration of a node's chains' tokens**: chain `k`'s first token has the state `S k`, each permutation's
token its output. -/
def ChainsSp (sp : V → KeccakState) (σ : Val) (S : ℕ → KeccakState) (cs : List (List PermSpec)) : Prop :=
  ∀ k (h : k < cs.length), (∀ p ∈ cs[k].head?, sp p.tok = S k) ∧ ChainSp sp σ (S k) cs[k]

/-- A chain's token values: its first permutation's token, each permutation's `t'`. -/
def chainToks (ps : List PermSpec) : List V := (ps.head?.map PermSpec.tok).toList ++ ps.map PermSpec.t'

variable {rd : Reader}

theorem chainTok_of_named : ∀ {S : KeccakState} {ps : List PermSpec}, ChainSp sp σ S ps →
    (∀ p ∈ ps, rd.TokenOf (σ p.t') (sp p.t')) → ChainTok rd σ S ps
  | _, [], _, _ => trivial
  | _, p :: ps, ⟨h1, h2⟩, hn => by
    refine ⟨h1 ▸ hn p List.mem_cons_self, chainTok_of_named h2 fun q hq => hn q (List.mem_cons_of_mem _ hq)⟩

/-- **A node's chains' tokens named by a decoration are `ChainsTok`.** -/
theorem chainsTok_of_named {S : ℕ → KeccakState} {cs : List (List PermSpec)} (hsp : ChainsSp sp σ S cs)
    (hn : ∀ ps ∈ cs, ∀ v ∈ chainToks ps, rd.TokenOf (σ v) (sp v)) : ChainsTok rd σ S cs := by
  intro k hk
  have hm : cs[k] ∈ cs := List.getElem_mem hk
  refine ⟨fun p hp => ?_, chainTok_of_named (hsp k hk).2 fun p hp => hn _ hm _ ?_⟩
  · rw [← (hsp k hk).1 p hp]
    exact hn _ hm _ (by
      simp only [chainToks, List.mem_append]
      exact Or.inl (by simp [Option.mem_def.mp hp]))
  · simp only [chainToks, List.mem_append, List.mem_map]
    exact Or.inr ⟨p, hp, rfl⟩

/-! ## Sponge chains -/

/-- **A decoration of a sponge chain's tokens** from `S0`: its first token has `S0` (`zeroState` for a fresh chain),
the token of each block writing one the state after it. -/
def _root_.LeanVM.Guest.B1.Digest.ChainSpec.Sp (s : Digest.ChainSpec) (sp : V → KeccakState) (σ : Val)
    (S0 : KeccakState) : Prop :=
  (∀ v, s.init = some v → sp v = S0) ∧ (s.init = none → S0 = zeroState) ∧
    ∀ k < s.nb, (Digest.chainFlags s.init.isSome s.final s.lastOuts.length s.nb k).more = true →
      2 < (s.outsV k).length ∧ sp ((s.outsV k).getD 2 default) = s.state σ S0 (k + 1)

/-- **A sponge chain's tokens named by a decoration** are its `InitR` and `Tokens`. -/
theorem _root_.LeanVM.Guest.B1.Digest.ChainSpec.tokens_of_named {s : Digest.ChainSpec} {S0 : KeccakState}
    (hsp : s.Sp sp σ S0) (hi : ∀ v, s.init = some v → rd.TokenOf (σ v) (sp v))
    (ho : ∀ k < s.nb, (Digest.chainFlags s.init.isSome s.final s.lastOuts.length s.nb k).more = true →
      rd.TokenOf (σ ((s.outsV k).getD 2 default)) (sp ((s.outsV k).getD 2 default))) :
    Digest.InitR rd (s.init.map σ) S0 ∧ s.Tokens rd σ S0 := by
  refine ⟨?_, fun k hk hm => ?_⟩
  · cases h : s.init with
    | none => exact hsp.2.1 h
    | some v =>
      have := hi v h
      rw [hsp.1 v h] at this
      exact this
  · obtain ⟨hl, he⟩ := hsp.2.2 k hk hm
    have e : ((s.outsV k).map σ).getD 2 0 = σ ((s.outsV k).getD 2 default) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    rw [e, ← he]
    exact ho k hk hm

end

end LeanVM.Guest.EndExec
