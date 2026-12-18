/-
  LeanVM.Protocol.Rpm.RomRelabel

  The random oracles of `common` (on bytes) against those of
  `LeanVM/Protocol/Rom/Statement.lean` (on lanes): a computation read through the bijections of
  `common`'s `Common/Lanes.lean` has the same distribution, the caches related by `cmap`; and the
  query count of the transfer's random-oracle adversary.
-/

module

public import LeanVM.Protocol.Rpm.Game
public import LeanVM.Protocol.Rpm.KitTransfer
import Common.RomComm
public import LeanVM.Protocol.WithHash

@[expose] public section

/-!
# Relabelling the random oracles

* `run'_toRHF`: the verifier's queries read on bytes, against `common`'s two random oracles,
  give the verifier's outputs against the two random oracles of `Rom/Statement.lean`, the starting
  caches related by `cmap`.
* `run_ofRHF`: a computation on `common`'s oracles, its queries read on lanes, against the
  random oracles of `Rom/Statement.lean` (with coins), is the computation against `common`'s, its
  final cache read through `cmap`.
* `isWeightBound_romAdv`: the random-oracle adversary of the transfer (`romAdv`) makes at most
  one oracle query per query of the adversary to `π` or `π⁻¹`.
-/

namespace LeanVM.RpmVcv

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec

/-! ## leanVM's Keccak-256 as a kit -/

/-- **leanVM's Keccak-256, as the transfer reads it**: Keccak-256's padding, on states with a
digest part of 32 bytes. -/
def keccakKit : SpongeKit Digest256 Common.DigestBytes Common.KRest where
  pad := Common.keccakPadding
  state := stateEquiv
  digest := digestEquiv
  iv := Common.KState.zero
  NF := Common.keccakNF

instance : keccakKit.pad.Lawful := inferInstanceAs Common.keccakPadding.Lawful

instance : DecidablePred keccakKit.NF := inferInstanceAs (DecidablePred Common.keccakNF)

theorem keccakKit_laws : keccakKit.Laws :=
  ⟨toRpm_zero, Common.not_keccakNF_of_pad, keccakNF_of_keep⟩

theorem permQueryToRpm_eq : permQueryToRpm = mapQ stateEquiv := by
  funext q
  cases q <;> rfl

theorem relP_eq : relP = keccakKit.relP := by
  funext q
  rw [relP, permQueryToRpm_eq]
  rfl

theorem logRel_eq : logRel = keccakKit.logRel := by
  funext q
  rw [logRel, relP_eq]
  rfl

theorem toRHF_eq : toRHF = keccakKit.toRHF := by
  funext t
  rcases t with m | s <;> rfl

theorem ofRHF_eq : ofRHF = keccakKit.ofRHF := by
  funext t
  rcases t with n | m | x <;> rfl

theorem cmap_eq : cmap = keccakKit.cmap := by
  funext c
  refine QueryCache.ext fun t ↦ ?_
  rcases t with m | s <;> rfl

/-! ## Caches -/

theorem cmap_empty : cmap ∅ = ∅ := by
  rw [cmap_eq]
  exact keccakKit.cmap_empty

@[simp] theorem cmap_inl (c : HFS.QueryCache) (m : Bytes) :
    cmap c (.inl m) = (c (.inl m)).map Digest256.ofRpm := rfl

@[simp] theorem cmap_inr (c : HFS.QueryCache) (s : KeccakState) :
    cmap c (.inr s) = (c (.inr (KState.toRpm s))).map KState.ofRpm := rfl

theorem cmap_cacheQuery_inl (c : HFS.QueryCache) (m : Bytes) (u : Common.DigestBytes) :
    cmap (c.cacheQuery (.inl m) u) = (cmap c).cacheQuery (.inl m) (Digest256.ofRpm u) := by
  rw [cmap_eq]
  exact keccakKit.cmap_cacheQuery_inl c m u

theorem cmap_cacheQuery_inr (c : HFS.QueryCache) (x u : Common.KState) :
    cmap (c.cacheQuery (.inr x) u) =
      (cmap c).cacheQuery (.inr (KState.ofRpm x)) (KState.ofRpm u) := by
  rw [cmap_eq]
  exact keccakKit.cmap_cacheQuery_inr c x u

theorem cmap_cacheQuery_inr' (c : HFS.QueryCache) (x : KeccakState) (u : Common.KState) :
    cmap (c.cacheQuery (.inr (KState.toRpm x)) u) =
      (cmap c).cacheQuery (.inr x) (KState.ofRpm u) := by
  rw [cmap_eq]
  exact keccakKit.cmap_cacheQuery_inr' c x u

/-! ## The verifier's queries read on bytes -/

/-- **(a) The verifier's queries read on bytes**: against `common`'s two random oracles, the
outputs are those against the two random oracles of `Rom/Statement.lean`, the caches related by
`cmap`. -/
theorem run'_toRHF {β : Type} (V : OracleComp KeccakCalls β) (c : HFS.QueryCache) :
    (simulateQ HFS.romImpl (simulateQ toRHF V)).run' c =ᵈ
      (simulateQ KeccakCalls.randomOracle V).run' (cmap c) := by
  rw [toRHF_eq, cmap_eq]
  exact keccakKit.run'_toRHF V c

/-! ## Byte-oracle computations read on lanes -/

/-- **(b) A computation on the byte oracles, read on lanes**: against the random oracles of
`Rom/Statement.lean` (with coins), it is the computation against `common`'s two random oracles, the
final cache read through `cmap`. -/
theorem run_ofRHF {α : Type} (X : OracleComp HFSpec α) (c : HFS.QueryCache) :
    (simulateQ KeccakCalls.romImpl (simulateQ ofRHF X)).run (cmap c) =ᵈ
      Prod.map id cmap <$> (simulateQ HFS.romImpl X).run c := by
  rw [ofRHF_eq, cmap_eq]
  exact keccakKit.run_ofRHF X c

/-! ## The query count of the random-oracle adversary -/

/-- Oracle calls of the adversary on bytes: a hash or permutation query one, a coin nothing. -/
def wR : RSpec.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Oracle calls on the byte random oracles: a hash or permutation call one, a coin nothing. -/
def wHF : HFSpec.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem isWeightBound_advR {A : DetAdversary} {Q : ℕ} (hA : A.IsTotalQueryBound Q) :
    Common.QueryCostAtMost (advR A) wR Q := by
  refine Common.isWeightBound_run_simulateQ logRel (fun _ ↦ 1) wR (fun q T ↦ ?_)
    (isWeightBound_one_of_total hA) []
  simp only [logRel, StateT.run_mk, relP]
  exact Common.isWeightBound_map _ (Common.isWeightBound_map _
    (Common.isWeightBound_query wR (.inr (.inr (permQueryToRpm q)))))

theorem wR_eq : wR = oracleCalls := by
  funext t
  rcases t with n | t <;> rfl

theorem wHF_eq : wHF = oracleCalls := by
  funext t
  rcases t with n | t <;> rfl

/-- Each step of the adversary with the simulator makes at most one call of the byte random
oracles, none for a coin. -/
theorem isWeightBound_advImpl2 (t : RSpec.Domain)
    (s : Common.SimState Common.DigestBytes Common.KRest Common.KCap) :
    Common.QueryCostAtMost ((Common.advImpl2 Common.keccakPadding t).run s) wHF (wR t) := by
  rw [wHF_eq, wR_eq]
  exact keccakKit.isWeightBound_advImpl2 t s

theorem isWeightBound_simulateQ_ofRHF {β : Type} {Y : OracleComp HFSpec β} {Q : ℕ}
    (h : Common.QueryCostAtMost Y wHF Q) :
    Common.QueryCostAtMost (simulateQ ofRHF Y) hashCalls Q := by
  rw [wHF_eq] at h
  rw [ofRHF_eq, hashCalls_eq]
  exact keccakKit.isWeightBound_simulateQ_ofRHF h

/-- **(c) The random-oracle adversary of the transfer makes at most one oracle query per query
of the adversary to `π` or `π⁻¹`.** -/
theorem isWeightBound_romAdv {A : DetAdversary} {Q : ℕ} (hA : A.IsTotalQueryBound Q) :
    Common.QueryCostAtMost (romAdv A) hashCalls Q := by
  refine Common.isWeightBound_map _ (isWeightBound_simulateQ_ofRHF ?_)
  rw [Common.advS2, StateT.run'_eq]
  exact Common.isWeightBound_map _ (Common.isWeightBound_run_simulateQ _ wR wHF
    isWeightBound_advImpl2 (isWeightBound_advR hA) _)

end LeanVM.RpmVcv

end
