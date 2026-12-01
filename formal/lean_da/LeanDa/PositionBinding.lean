module

public import LeanDa.SimWorld
public import LeanDa.MerkleM
public import LeanDa.WithHash
public import EthLib.Cryptography.Proofs.Sponge.Duplex.HashCollision
public import EthLib.Cryptography.Proofs.Sponge.Duplex.Cost
public import EthLib.Cryptography.Proofs.Hash.Keccak.Verifier

@[expose] public section

/-!
# LeanDA's position binding with an argument that queries the oracles

The argument (`NarkRpmH`) queries the random-permutation model's oracles. Its verification in the
game runs right after the adversary, so in EthLib's three-part form of the game
(`Sponge.duplexGame`) it belongs to the adversary's part (`advP`), and the verifier's part is the
openings' climbs, with the hash alone (`posPostV`). After EthLib's transfer
(`Hash.Keccak.keccak256_prEvent_duplexGame_le`), a win is a collision of the hash among the
climbs' cached inputs (`posPostV_win`), which EthLib's birthday bound
(`Sponge.prEvent_hashCollision_le`) bounds (`leanDa_positionBinding_rpmH`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec PqDas
open EthLib.Cryptography.Sponge EthLib.Cryptography.Indifferentiability
open EthLib.Cryptography.LazyPermutation
open EthLib.Cryptography.Hash.Keccak (State IsDuplexCall256 keccak256Cost keccakToPerm
  keccakDuplexToPerm duplexSimulator256 duplexSimInit256)
open scoped ENNReal

namespace LeanDa

/-! ## The virtual argument -/

section Virtual

variable (r : ℕ) {Crs Proof : Type} (ps : ArgumentRpmH r Crs Proof)

/-- **The position-binding adversary followed by the argument's verification.** -/
noncomputable def advP (A : PosBindingAdvRpmH r Crs Proof) (ck : Unit × Crs) :
    OracleComp (GameSpec State ByteArray (Vector UInt8 32))
      ((Vector UInt8 32 × (Proof × Bool)) × Fin (r * 128) × Cell × ByteOpening × Cell ×
        ByteOpening) := do
  let (com, p, x, τ, x', τ') ← A ck
  let ok ← ps.verify ck.2 com.1 com.2
  pure ((com.1, (com.2, ok)), p, x, τ, x', τ')

/-- The climbs of the position-binding game, with the argument's verdict. -/
def posPostV (_crs : Crs)
    (out : (Vector UInt8 32 × (Proof × Bool)) × Fin (r * 128) × Cell × ByteOpening × Cell ×
      ByteOpening) :
    OracleComp (DuplexRomSpec ByteArray (Vector UInt8 32) State) Bool := do
  let b ← verifyCellMWithHash hR r out.1.1 out.2.1 out.2.2.1 out.2.2.2.1
  let b' ← verifyCellMWithHash hR r out.1.1 out.2.1 out.2.2.2.2.1 out.2.2.2.2.2
  pure (decide (out.2.2.1 ≠ out.2.2.2.2.1) && out.1.2.2 && b && b')

/-- **The position-binding game is the three-part game with duplexing calls read as forward
queries**: the setup, the adversary with the argument's verification, then the climbs. -/
theorem posBindingGameH_eq (A : PosBindingAdvRpmH r Crs Proof) :
    posBindingGameH r ps A =
      simulateQ (Duplex.toOne (Msg := ByteArray) (Dg := Vector UInt8 32) (A := State))
        (duplexGame (S := State) (liftM ps.setup) (fun crs ↦ advP r ps A ((), crs))
          (posPostV r)) := by
  -- The setup's coins stay coins.
  have hpre : simulateQ (Duplex.toOne (Msg := ByteArray) (Dg := Vector UInt8 32) (A := State))
      (simulateQ (romToGame (S := State) (Msg := ByteArray) (Dg := Vector UInt8 32))
        (liftM ps.setup)) =
      (liftM ps.setup : OracleComp (GameSpec State ByteArray (Vector UInt8 32)) Crs) := by
    rw [← QueryImpl.simulateQ_compose]
    induction ps.setup using OracleComp.inductionOn with
    | pure a => simp
    | query_bind n k ih =>
      simp only [liftM_bind, simulateQ_bind, ih]
      rfl

  -- The adversary's queries stay its queries.
  have hadv : ∀ {γ : Type} (X : OracleComp (GameSpec State ByteArray (Vector UInt8 32)) γ),
      simulateQ (Duplex.toOne (Msg := ByteArray) (Dg := Vector UInt8 32) (A := State))
        (simulateQ advToGame X) = X := by
    intro γ X
    rw [← QueryImpl.simulateQ_compose]
    induction X using OracleComp.inductionOn with
    | pure a => simp
    | query_bind t k ih =>
      rw [simulateQ_query_bind]
      simp only [ih]
      rfl
  unfold duplexGame posBindingGameH
  rw [simulateQ_bind, hpre]
  refine bind_congr fun crs ↦ ?_
  rw [simulateQ_bind, hadv]
  simp only [advP, bind_assoc]
  refine bind_congr fun out ↦ ?_
  obtain ⟨com, p, x, τ, x', τ'⟩ := out
  simp only [pure_bind]
  refine bind_congr fun ok ↦ ?_
  simp only [posPostV, simulateQ_bind, simulateQ_pure, ← QueryImpl.simulateQ_compose]
  rw [show (Duplex.toOne ∘ₛ duplexRomToGame : QueryImpl (DuplexRomSpec ByteArray (Vector UInt8 32)
    State) _) = toK from rfl, toK_verifyCellM, toK_verifyCellM]

/-- **The position-binding game, unfolded, is the unfolded three-part game.** -/
theorem relabel_posBindingGame (A : PosBindingAdvRpmH r Crs Proof) :
    simulateQ keccakToPerm (posBindingGameH r ps A) =
      simulateQ keccakDuplexToPerm (duplexGame (liftM ps.setup)
        (fun crs ↦ advP r ps A ((), crs)) (posPostV r)) := by
  rw [posBindingGameH_eq]
  exact (simulateQ_duplexToPerm _ _).symm

end Virtual

/-! ## Position binding -/

section PositionBinding

variable (r : ℕ) {Crs Proof : Type} (ps : ArgumentRpmH r Crs Proof)

theorem duplex_posPostV (crs : Crs)
    (out : (Vector UInt8 32 × (Proof × Bool)) × Fin (r * 128) × Cell × ByteOpening × Cell ×
      ByteOpening) :
    DuplexCallsRom IsDuplexCall256 (posPostV r crs out) [] :=
  (duplexP_verifyCellM r _ _ _ _ []).bind fun _ hist _ ↦
    (duplexP_verifyCellM r _ _ _ _ hist).bind fun _ _ _ ↦ trivial

/-- **A win of the climbs is a collision of the hash in the final cache.** -/
theorem posPostV_win (crs : Crs)
    (out : (Vector UInt8 32 × (Proof × Bool)) × Fin (r * 128) × Cell × ByteOpening × Cell ×
        ByteOpening)
    (c : (DuplexOracleSpec ByteArray (Vector UInt8 32) State).QueryCache)
    {z : Bool × (DuplexOracleSpec ByteArray (Vector UInt8 32) State).QueryCache}
    (hz : z ∈ support ((simulateQ (DuplexOracleSpec ByteArray (Vector UInt8 32) State).romImpl
      (posPostV r crs out)).run c)) (hwin : z.1 = true) :
    EthLib.Cryptography.Merkle.RandomOracle.Collision z.2.fst := by
  obtain ⟨com, p, x, τ, x', τ'⟩ := out
  simp only [posPostV, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hz
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
  obtain ⟨⟨⟨hx, -⟩, hb⟩, hb'⟩ := hwin
  obtain ⟨hc2, hv2⟩ := run_verifyCellM r com.1 p x' τ' _ hw₂
  obtain ⟨-, hv1⟩ := run_verifyCellM r com.1 p x τ _ hw₁
  obtain ⟨hτ, hin⟩ := hv1 w₂.2 hc2
  obtain ⟨hτ', hin'⟩ := hv2 w₂.2 le_rfl
  rw [hτ] at hb
  rw [hτ'] at hb'
  obtain ⟨hne, heq⟩ := openingsCollision_spec (hOf w₂.2) hx hb hb'
  simp only [openingsCollision] at hne heq
  obtain ⟨ha, hb⟩ := findCollision_mem _ _ _ hne
  have hca := hin _ ha
  have hcb := hin' _ hb
  refine ⟨_, _, hOf w₂.2 (findCollision (hOf w₂.2)
    (hashInputs (hOf w₂.2) p (cellBytes x) (τ.path ++ [countBytes r]))
    (hashInputs (hOf w₂.2) p (cellBytes x') (τ'.path ++ [countBytes r]))).1, ?_,
    cache_eq_hOf hca, by rw [cache_eq_hOf hcb, heq]⟩
  intro h
  exact hne (by simpa using congrArg (fun m : ByteArray ↦ m.data.toList) h)

/-- **LeanDA is position binding in the random-permutation model.** For every argument `ps` and
every adversary whose game, the argument's verification included, costs at most `Q` calls of the
permutation on every path, the probability of opening a position to two different cells is at
most `Q² / 2^256 + Q² / 2^510`, so at most `(Q + 1)² · 2^-256` for `Q ≤ 2^128`
(`Common.sq_add_sq_le`), and for every `Q`, the bound being at least one past `2^128`: the
adversary followed by the argument's verification is an adversary of EthLib's transfer, and a win
of the climbs is a collision of the hash (`posPostV_win`, `Sponge.prEvent_hashCollision_le`). -/
theorem leanDa_positionBinding_rpmH : PositionBindingRpmH := by
  intro r Crs Proof ps A Q hQ
  rcases le_or_gt Q (2 ^ 128) with hcap | hcap
  swap
  · -- past `2^128` the bound is at least one
    refine (prEvent_le_one _).trans (Common.one_le_mul_inv_two_pow ?_)
    calc (2 : ℝ≥0∞) ^ 256 = ((2 : ℝ≥0∞) ^ 128) ^ 2 := by rw [← pow_mul]
      _ ≤ ((Q : ℝ≥0∞) + 1) ^ 2 := by
        gcongr
        calc (2 : ℝ≥0∞) ^ 128 ≤ (Q : ℝ≥0∞) := by exact_mod_cast hcap.le
          _ ≤ (Q : ℝ≥0∞) + 1 := le_self_add
  have e := relabel_posBindingGame r ps A
  obtain ⟨G, hG⟩ : ∃ G, G = duplexGame (liftM ps.setup) (fun crs ↦ advP r ps A ((), crs))
      (posPostV r) := ⟨_, rfl⟩
  replace e : simulateQ keccakToPerm (posBindingGameH r ps A) = simulateQ keccakDuplexToPerm G := by
    subst hG
    exact e
  -- The cost of the three-part game.
  have hN : WithinDuplexCost keccak256Cost G Q := by
    have h := (EthLib.Cryptography.Hash.Keccak.isQueryBoundP_keccakToPerm_iff _ _).mpr hQ
    rw [e] at h
    exact (EthLib.Cryptography.Hash.Keccak.isQueryBoundP_keccakDuplexToPerm_iff _ _).mp h
  -- The statement's run is the real world of the three-part game.
  have hrun :
      Pr{let b ← Common.runWithRandomPermutation (simulateQ keccakToPerm (posBindingGameH r ps A))}[
        b = true] =
      Pr{let b ← duplexRealRun EthLib.Cryptography.Hash.Keccak.keccak256Over G}[b = true] := by
    rw [Common.runWithRandomPermutation, e]
    exact ((EthLib.Cryptography.Hash.Keccak.duplexRealRun_keccak256Over_evalDistEq_lazy
      _).prEvent_eq _).symm
  rw [hrun]
  obtain ⟨h1, -⟩ := EthLib.Cryptography.Hash.Keccak.keccak256_prEvent_duplexGame_le
    (liftM ps.setup) (fun crs ↦ advP r ps A ((), crs)) (posPostV r)
    (fun x a ↦ duplex_posPostV r x a) (by subst hG; exact hN) (· = true)
  subst hG
  refine h1.trans ((add_le_add ?_ ?_).trans (Common.sq_add_sq_le hcap))
  swap
  · -- `Q² / 2^510 ≤ Q² / 2^508`
    exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) _
  -- The ideal side asks the hash at most `Q` times.
  have hX : IsQueryBoundP (do
      let x ← simulateQ romToDuplexRom (liftM ps.setup)
      let a ← duplexAdversary duplexSimulator256 duplexSimInit256 (advP r ps A ((), x))
      posPostV r x a) (isDuplexHashQuery (Dg := Vector UInt8 32) · = true) Q :=
    (isQueryBoundP_duplexGame_ideal EthLib.Cryptography.Hash.Keccak.asksOnce_duplexSimulator256
      EthLib.Cryptography.Hash.Keccak.one_le_keccak256Cost duplexSimInit256 hN).of_imp
      fun t ht ↦ by rcases t with _ | _ | _ <;> simp_all [isDuplexHashQuery]
  have hwin : ∀ (X : OracleComp (DuplexRomSpec ByteArray (Vector UInt8 32) State) Crs)
      (Y : Crs → OracleComp (DuplexRomSpec ByteArray (Vector UInt8 32) State)
        ((Vector UInt8 32 × (Proof × Bool)) × Fin (r * 128) × Cell × ByteOpening × Cell ×
          ByteOpening)),
      ∀ z ∈ support ((simulateQ (DuplexOracleSpec ByteArray (Vector UInt8 32) State).romImpl
        (X >>= fun x ↦ Y x >>= fun a ↦ posPostV r x a)).run ∅),
      z.1 = true → EthLib.Cryptography.Merkle.RandomOracle.Collision z.2.fst := by
    intro X Y z hz
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w₁, -, w₂, -, hz⟩ := hz
    exact posPostV_win r _ _ _ hz
  have key : ∀ Xc : OracleComp (DuplexRomSpec ByteArray (Vector UInt8 32) State) Bool,
      IsQueryBoundP Xc (isDuplexHashQuery (Dg := Vector UInt8 32) · = true) Q →
      (∀ z ∈ support ((simulateQ (DuplexOracleSpec ByteArray (Vector UInt8 32) State).romImpl
        Xc).run ∅), z.1 = true → EthLib.Cryptography.Merkle.RandomOracle.Collision z.2.fst) →
      Pr{let b ← duplexRomRun Xc}[b = true] ≤ (Q ^ 2 : ℝ≥0∞) / 2 ^ 256 := by
    intro Xc hXc hw
    have hc := prEvent_hashCollision_le Xc hXc
    rw [duplexRomRun, StateT.run'_eq, prEvent_map]
    refine (prEvent_mono_of_support _ _ _ hw).trans (hc.trans (le_of_eq ?_))
    rw [EthLib.Cryptography.Merkle.RandomOracle.card_bytes32, ← mul_div_assoc, ← pow_two]
    norm_num
  exact key _ hX (hwin _ _)

end PositionBinding

end LeanDa
