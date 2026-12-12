module

public import LeanDa.ReedSolomon
public import LeanDa.Subspace
public import PqDas.Defs
public import Common.SimDefs
public import Common.Duplex.Calls
public import Common.Lanes
public import LeanDa.WithHash
public import Statement.Field
public import Statement.LeanDa
public import Common.HashOracle
public import LeanDa.Scheme
public import LeanDa.Commitment
public import Common.Keccak
public import Common.Lemmas
public import Common.Rerun
import all Init.Data.Array.Basic
public import Common.Linear

/-!
# Sim world

In parts:

* The membership test
* LeanDA in Benedikt Wagner's framework: the definitions of the proofs
* LeanDA's position binding with a Keccak-256 oracle, a proof device
* The Merkle commitment to the cells
* LeanDA's code and its membership test
* LeanDA's hashing and challenges over a permutation oracle
* LeanDA's challenges as a duplex
* The verifier's oracle programs through simulations and relabelings
* Hashing in the two-oracle random-oracle model
* The simulated world: the root's challenges and the adversary's calls
-/

section

/-!
## The membership test

Proposition prop:rs-membership of `doc/leanvm/body/d-novel-basis.tex` for the crate's code, with
one challenge (`verifier/src/da.rs`). The dual codeword of challenges
`z_0 … z_12` is the encoding of the tensor `⊗_j (1, z_j)` (`dual_eq_sum`); the deployed one takes
`z_j = z^(2^j)` (`dualCodewordAt_eq`), whose tensor is `(z^u)_u` (`tensor_powers`). So the inner
product with a row `w` is the polynomial `Σ_u ⟨Xᵤ, w⟩ z^u` in `z` (`eval_membershipPoly`), of
degree below `2^13`, its exponents distinct. A codeword is orthogonal to every `Xᵤ`
(`rsCode_le_orthogonal`), so it passes for every `z` (`dot_dual_eq_zero`). A row that is not a
codeword is not orthogonal to some `Xᵤ` (`mem_rsCode_of_orthogonal`), so the polynomial is
nonzero and has at most `2^13 - 1` roots (`card_acceptSet_le`): at most `2^13 - 1` of the
`|E| = 2^192` challenges accept it. The rows are read on their symbols' words of `E` (`rowE`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

open Polynomial Module

namespace LeanDa

@[expose] public section

/-! ## Bits of a coefficient index -/

/-- The bits of `u`. -/
def bitsOf (u : Fin (2 ^ 13)) : Finset (Fin 13) := Finset.univ.filter fun j ↦ (u : ℕ).testBit j

theorem eq_of_testBit_eq {u v : Fin (2 ^ 13)} (h : ∀ j : Fin 13, (u : ℕ).testBit j = (v : ℕ).testBit j) :
    u = v := by
  refine Fin.ext (Nat.eq_of_testBit_eq fun i ↦ ?_)
  by_cases hi : i < 13
  · exact h ⟨i, hi⟩
  · have hle : 2 ^ 13 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

theorem bitsOf_injective : Function.Injective bitsOf := by
  intro u v h
  refine eq_of_testBit_eq fun j ↦ ?_
  have := congrArg (fun t ↦ j ∈ t) h
  simp only [bitsOf, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
  exact Bool.eq_iff_iff.mpr this

theorem bitsOf_bijective : Function.Bijective bitsOf :=
  (Fintype.bijective_iff_injective_and_card bitsOf).mpr
    ⟨bitsOf_injective, by simp [Fintype.card_finset]⟩

theorem tensor_eq (z : Fin 13 → E) (u : Fin (2 ^ 13)) : tensor z u = ∏ j ∈ bitsOf u, z j := by
  rw [tensor, bitsOf, Finset.prod_filter]

theorem novelX_eval (u : Fin (2 ^ 13)) (x : K) :
    (novelX u).eval x = ∏ j ∈ bitsOf u, normalizedSubspacePolynomial j x := by
  unfold novelX AdditiveNTT.Xⱼ
  rw [eval_prod, bitsOf, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [eval_pow, Nat.getBit_eq_testBit, normalizedSubspacePolynomial_eq_normalizedW]
  split_ifs <;> simp

/-- The dual codeword of challenges `z_0 … z_12`: `∏_j (1 + z_j Ŵ_j(x))` on the domain. -/
noncomputable def dualTensorAt (z : Fin 13 → E) (b : Fin (2 ^ 14)) : E :=
  ∏ j : Fin 13, (1 + z j * ι (normalizedSubspacePolynomial j (point b)))

/-- The challenges `z^(2^j)` of one challenge `z`. -/
def powersOf (z : E) (j : Fin 13) : E := z ^ 2 ^ (j : ℕ)

/-- The deployed dual codeword is that of the challenges `z^(2^j)`. -/
theorem dualCodewordAt_eq (z : E) : dualCodewordAt z = dualTensorAt (powersOf z) :=
  funext (dualCodewordAt_eq_prod z)

/-- **The dual codeword is the encoding of the tensor**: `L(x) = Σ_u (⊗_j (1, z_j))_u Xᵤ(x)`. -/
theorem dual_eq_sum (z : Fin 13 → E) (b : Fin (2 ^ 14)) :
    dualTensorAt z b = ∑ u, tensor z u * ι ((novelX u).eval (point b)) := by
  rw [dualTensorAt, Finset.prod_one_add, Finset.powerset_univ,
    ← bitsOf_bijective.sum_comp fun t ↦ ∏ j ∈ t, z j * ι (normalizedSubspacePolynomial j (point b))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [tensor_eq, novelX_eval, map_prod, ← Finset.prod_mul_distrib]

/-- The bits of `u`, weighted, add up to `u` modulo `2^n`. -/
theorem sum_testBit_pow (u : ℕ) :
    ∀ n, ∑ j ∈ Finset.range n, (if u.testBit j then 2 ^ j else 0) = u % 2 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_testBit_pow u n, Nat.testBit_eq_decide_div_mod_eq, pow_succ,
      Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ n) with h | h <;> simp [h]

/-- **The tensor of the powers `z^(2^j)` is `(z^u)_u`.** -/
theorem tensor_powers (z : E) (u : Fin (2 ^ 13)) : tensor (powersOf z) u = z ^ (u : ℕ) := by
  have h : ∀ j : Fin 13, (if (u : ℕ).testBit j then powersOf z j else 1) =
      z ^ (if (u : ℕ).testBit j then 2 ^ (j : ℕ) else 0) := fun j ↦ by
    split_ifs <;> simp [powersOf]
  rw [tensor, Finset.prod_congr rfl fun j _ ↦ h j, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun j ↦ if (u : ℕ).testBit j then 2 ^ j else 0) 13,
    sum_testBit_pow, Nat.mod_eq_of_lt u.isLt]

/-! ## The membership polynomial -/

/-- The coefficients `⟨Xᵤ, w⟩` of a row on the domain. -/
noncomputable def novelCoeff (w : ERow) (u : Fin (2 ^ 13)) : E :=
  ∑ b : Fin (2 ^ 14), ι ((novelX u).eval (point b)) * w b

/-- `⟨L, w⟩` as a polynomial in the challenge: `Σ_u ⟨Xᵤ, w⟩ z^u`. -/
noncomputable def membershipPoly (w : ERow) : E[X] :=
  ∑ u : Fin (2 ^ 13), C (novelCoeff w u) * X ^ (u : ℕ)

theorem dot_dual_eq_sum (w : Row) (z : Fin 13 → E) :
    innerProduct (dualTensorAt z) w = ∑ u, novelCoeff (rowE w) u * tensor z u := by
  simp only [innerProduct_eq_sum, dual_eq_sum, Finset.sum_mul, novelCoeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

theorem eval_membershipPoly (w : Row) (z : E) :
    (membershipPoly (rowE w)).eval z = innerProduct (dualCodewordAt z) w := by
  rw [membershipPoly, eval_finsetSum, dualCodewordAt_eq, dot_dual_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [tensor_powers, eval_mul, eval_C, eval_pow, eval_X]

/-- Generic in `n`: at `2 ^ 13` the kernel would unfold `Finset.univ`. -/
theorem coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] {n : ℕ} (f : Fin n → R) (u : Fin n) :
    (∑ v : Fin n, C (f v) * X ^ (v : ℕ)).coeff u = f u := by
  rw [finsetSum_coeff, Finset.sum_eq_single u]
  · simp
  · intro v _ hv
    rw [coeff_C_mul_X_pow]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h).symm hv
  · intro hu
    exact absurd (Finset.mem_univ u) hu

theorem coeff_membershipPoly (w : ERow) (u : Fin (2 ^ 13)) :
    (membershipPoly w).coeff u = novelCoeff w u := by
  unfold membershipPoly
  exact coeff_sum_C_mul_X_pow (novelCoeff w) u

theorem membershipPoly_ne_zero {w : ERow} {u₀ : Fin (2 ^ 13)} (h : novelCoeff w u₀ ≠ 0) :
    membershipPoly w ≠ 0 := by
  intro h0
  have := coeff_membershipPoly w u₀
  rw [h0, coeff_zero] at this
  exact h this.symm

theorem natDegree_membershipPoly_le (w : ERow) : (membershipPoly w).natDegree ≤ 2 ^ 13 - 1 := by
  rw [membershipPoly]
  refine natDegree_sum_le_of_forall_le _ _ fun u _ ↦ ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := u.isLt
  omega

/-! ## Completeness and soundness -/

/-- **A codeword passes for all challenges.** -/
theorem dot_dualTensor_eq_zero {w : Row} (hw : rowE w ∈ rsCode) (z : Fin 13 → E) :
    innerProduct (dualTensorAt z) w = 0 := by
  rw [dot_dual_eq_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have horth := rsCode_le_orthogonal hw
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at horth
  have hdeg : (novelX u).map ι ∈ degreeLT E (2 ^ 13) := by
    rw [mem_degreeLT, degree_map]
    exact mem_degreeLT.mp (AdditiveNTT.basisVectors (ZMod 2) basis 13 (by norm_num) u).2
  have hX : evalDomain ((novelX u).map ι) ∈ rsCode := mem_rsCode.mpr ⟨_, hdeg, rfl⟩
  have h0 : novelCoeff (rowE w) u = 0 := by
    have := horth _ hX
    change dotForm (evalDomain ((novelX u).map ι)) (rowE w) = 0 at this
    rw [dotForm_apply] at this
    simpa only [novelCoeff, evalDomain, LinearMap.coe_mk, AddHom.coe_mk, eval_map, eval₂_hom]
      using this
  rw [h0, zero_mul]

/-- **A codeword passes for every challenge.** -/
theorem dot_dual_eq_zero {w : Row} (hw : rowE w ∈ rsCode) (z : E) :
    innerProduct (dualCodewordAt z) w = 0 :=
  dot_dualTensor_eq_zero hw (powersOf z)

/-- The challenges for which a row is orthogonal to the dual codeword. -/
noncomputable def acceptSet (w : Row) : Finset E :=
  Finset.univ.filter fun z ↦ innerProduct (dualCodewordAt z) w = 0

theorem mem_acceptSet {w : Row} {z : E} : z ∈ acceptSet w ↔ innerProduct (dualCodewordAt z) w = 0 := by
  simp [acceptSet]

/-- A nonzero polynomial over a finite field vanishes on at most its degree's number of points.
Generic in the field: at `E`, a hypothesis `z ∈ Finset.univ.filter _` would unfold `Finset.univ`. -/
theorem card_filter_le_natDegree {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : F[X]}
    (hp : p ≠ 0) (f : F → Prop) [DecidablePred f] (hf : ∀ z, f z → p.eval z = 0) :
    (Finset.univ.filter f).card ≤ p.natDegree := by
  have hsub : Finset.univ.filter f ⊆ p.roots.toFinset := by
    refine Finset.subset_iff.mpr fun z hz ↦ ?_
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    exact hf z (Finset.mem_filter.mp hz).2
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))

/-- **A row that is not a codeword is orthogonal to the dual codeword for at most `2^13 - 1`
challenges**, the roots of its membership polynomial (Annex D, Proposition prop:rs-membership). -/
theorem card_acceptSet_le {w : Row} (hw : rowE w ∉ rsCode) : (acceptSet w).card ≤ 2 ^ 13 - 1 := by
  obtain ⟨u₀, hu₀⟩ : ∃ u, novelCoeff (rowE w) u ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (mem_rsCode_of_orthogonal h)
  exact (card_filter_le_natDegree (membershipPoly_ne_zero hu₀) _
    fun z hz ↦ (eval_membershipPoly w z).trans hz).trans (natDegree_membershipPoly_le (rowE w))

end

end LeanDa

end

@[expose] public section

/-!
## LeanDA in Benedikt Wagner's framework: the definitions of the proofs

LeanDA's erasure code (`leanDaErasureCode`), the draws of the membership challenge and the
deployed one among them (`chalOf`), the scheme's verification (`verifyRpm`), the
opening's check with a pure hash (`verifyCell`), the collision of two openings, the lanes and bytes
of the sponge's state, the challenge's duplex (`daDuplex`, a `Common.SeedDuplex.DuplexSpec`), the
two-oracle code-binding game the straight-line argument runs (`codeBindingGame2`) and its simulated
adversary (`advSim`). No end statement names them.

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

/-! ## The code, the challenge's draws and the verification -/

section

namespace LeanDa

open PqDas

/-- **LeanDA's erasure code**: `r` payloads, encoded row by row and cut into cells. -/
noncomputable def leanDaErasureCode (r : ℕ) : ErasureCode Payload Cell r (r * 128) := ⟨encodeMatrix⟩

/-- **A draw**: the challenge an answer carries, of its lanes `0 … 3` (`chalOfState`). -/
abbrev Draw : Type := E

/-- The labels of a root's derivation: the seeded sponge's answer, then the squeeze's. -/
abbrev nLabels : ℕ := 2

/-- **The challenges of the duplex**: the draws of the seeded sponge's answer (label `0`) and of the
squeeze's answer (label `1`), the deployed challenge of the membership test (`chalOf`). -/
abbrev MembershipChallenge : Type := Fin nLabels → Draw

/-- **The deployed challenge of a root's draws**: the squeeze's, label `1`. -/
def chalOf (v : MembershipChallenge) : E := v 1

/-- The draws of the branches `js`, each the squeeze of the seeded sponge's answer `y`. -/
def branchDrawsM {m : Type → Type} [Monad m]
    (P : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState)
    (y : LeanVM.Semantics.KeccakState) : List (Fin nLabels) → m (List Draw)
  | [] => pure []
  | _ :: js => do
    let o ← P (squeezeInput y)
    let zs ← branchDrawsM P y js
    pure (chalOfState o :: zs)

/-- The draws of a list, label by label. -/
def drawsVec (zs : List Draw) : MembershipChallenge := fun j ↦ zs.getD j default

/-- **The duplex's draws of a root**, in any monad: the transcript's sponge seeded with the
label's hash and the root (`Sponge::new`), its answer's draw, then the squeeze's. The deployed
challenge is the squeeze's (`chalOf`). -/
def membershipChallengeVecM {m : Type → Type} [Monad m] (H : List UInt8 → m Common.DigestBytes)
    (P : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) (root : Common.DigestBytes) :
    m MembershipChallenge := do
  let iv ← H membershipLabel
  let y ← P (freshSpongeInput iv root)
  let zs ← branchDrawsM P y (Common.SeedDuplex.branchIdx nLabels)
  pure (drawsVec (chalOfState y :: zs))

/-- **Verification of an opening** in Wagner's scheme, with a hash `H` and the sponge's
permutation `P` in any monad: the draws of the commitment's root from the deployed duplex over
`P`, the argument's verification, and the opening's. -/
def verifyRpm {m : Type → Type} [Monad m] (H : List UInt8 → m Common.DigestBytes)
    (P : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState)
    (r : ℕ) {Crs Proof : Type} {rel : Unit × Common.DigestBytes × MembershipChallenge → (Fin (r * 128) → Cell) → Bool}
    (ps : Nark (Unit × Common.DigestBytes × MembershipChallenge) (Fin (r * 128) → Cell) Crs Proof rel) (crs : Crs)
    (com : Common.DigestBytes × Proof) (p : Fin (r * 128)) (x : Cell) (τ : ByteOpening) : m
        Bool := do
  let z ← membershipChallengeVecM H P com.1
  let v ← verifyCellMWithHash H r com.1 p x τ
  pure (ps.verify crs ((), com.1, z) com.2 && v)

end LeanDa

end

/-! ## LeanDA's Merkle collisions -/

section

namespace LeanDa

/-- Uniform sampling of `K` through its bits. -/
instance : SampleableType K := SampleableType.ofEquiv LeanVM.Parameters.K.equivFin.symm

/-- Uniform sampling of `E` limb by limb. -/
instance : SampleableType E := SampleableType.ofEquiv LeanVM.Parameters.E.equivFn.symm

variable (H : List UInt8 → Common.DigestBytes)

/-- Climb from `node` at index `idx` along the siblings `path`. -/
def walk : ℕ → Common.DigestBytes → List Common.DigestBytes → Common.DigestBytes
  | _, node, [] => node
  | idx, node, s :: rest =>
    walk (idx / 2) (if idx % 2 = 0 then H (pairBytes node s) else H (pairBytes s node)) rest

/-- **Verification of a cell opening** with a pure hash (`verifyCellWith` over `Id`): a path of
`7 + logMaxRows` siblings, then the row count's word, that climbs from the cell's digest, at index
the position, to the commitment. -/
def verifyCell (r : ℕ) (com : Common.DigestBytes) (p : Fin (r * 128)) (x : Cell) (τ : ByteOpening) : Bool :=
  decide (τ.path.length = 7 + logMaxRows) &&
    decide (walk H p (cellDigestWithHash H x) (τ.path ++ [countBytes r]) = com)

/-- The hash inputs from a cell's bytes `a` at index `idx` up to the root, the last one the
root's. -/
def hashInputs : ℕ → List UInt8 → List Common.DigestBytes → List (List UInt8)
  | _, a, [] => [a]
  | idx, a, s :: rest =>
    a :: hashInputs (idx / 2) (if idx % 2 = 0 then pairBytes (H a) s else pairBytes s (H a)) rest

/-- The first pair of inputs, level by level, that differ and hash alike. -/
def findCollision : List (List UInt8) → List (List UInt8) → List UInt8 × List UInt8
  | a :: as, b :: bs => if a ≠ b ∧ H a = H b then (a, b) else findCollision as bs
  | _, _ => ([], [])

/-- The collision two openings of one position give. -/
def openingsCollision (r : ℕ) (p : Fin (r * 128)) (x : Cell) (τ : ByteOpening) (x' : Cell)
    (τ' : ByteOpening) : List UInt8 × List UInt8 :=
  findCollision H (hashInputs H p (cellBytes x) (τ.path ++ [countBytes r]))
    (hashInputs H p (cellBytes x') (τ'.path ++ [countBytes r]))

end LeanDa

end

section

open PqDas OracleComp OracleSpec ENNReal Common
open LeanVM.Parameters (K.toBytes)

namespace LeanDa

/-- A `K` word's eight little-endian bytes (`K.toBytes`; a symbol's limb, or a digest word), byte
`t` its bits `8 t … 8 t + 7`. -/
theorem toBytes_eq_shift (a : K) :
    K.toBytes a = (List.range 8).map fun t ↦ (a.toBitVec.toNat >>> (8 * t)).toUInt8 := by
  unfold LeanVM.Parameters.K.toBytes LeanVM.Protocol.KeccakHash.wordBytes
  refine List.map_congr_left fun t ht => ?_
  have ht8 : t < 8 := List.mem_range.mp ht
  refine UInt8.toNat_inj.mp ?_
  simp only [Nat.toUInt8, UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    Nat.toUInt64, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (show 8 * t < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * t < 64 by omega)]
  rfl

/-! ### Lanes and bytes

The sponge's state is the statement's `KState` of `25` lanes of `u64`
(`LeanVM.Semantics.KeccakState`); the proofs read it on the permutation's `200` bytes (`KState` of
`common`), lane `i` at bytes `8 i … 8 i + 7`, little endian (`LeanVM.KState.toRpm`,
`Common/Lanes.lean`). -/

/-- The sponge's lanes, the statement's Keccak state. -/
abbrev Lanes := LeanVM.Semantics.KeccakState

/-- **The permutation's state of 25 lanes**, on bytes: lane `i` at bytes `8 i … 8 i + 7`. -/
def lanesToState (L : Lanes) : KState := LeanVM.KState.toRpm L

/-- **The lanes of a permutation's state.** -/
def stateToLanes (s : KState) : Lanes := LeanVM.RpmVcv.KState.ofRpm s

/-- **The permutation on lanes** from a permutation of the bytes, in any monad. -/
def lanePerm {m : Type → Type} [Monad m] (π : KState → m KState) (L : Lanes) : m Lanes :=
  stateToLanes <$> π (lanesToState L)

/-- **A lane's bytes**, little endian. -/
def laneBytes : K ≃ Vector UInt8 8 :=
  LeanVM.Parameters.K.equivFin.trans <| (finCongr (show 2 ^ 64 = 256 ^ 8 by norm_num)).trans <|
    finFunctionFinEquiv.symm.trans <|
      (Equiv.arrowCongr (Equiv.refl _) Common.uInt8EquivFin.symm).trans
        (arrayVectorEquivFin UInt8 8).symm

/-- The statement's games on byte states: the oracles `KSpecB`, Keccak-256 `hKB` and the
permutation `pKB` read on lanes (`lanePerm`). -/
abbrev hKB (a : List UInt8) : OracleComp KSpecB Common.DigestBytes := liftM (KSpecB.query (.inr (.inl a)))

/-- A call `π x` among the oracles on byte states, on lanes. -/
abbrev pKB (L : Lanes) : OracleComp KSpecB Lanes :=
  lanePerm (fun x ↦ liftM (KSpecB.query (.inr (.inr (.forward x))))) L

/-- A code-binding adversary on byte states. -/
abbrev CodeBindingAdvB (r : ℕ) (Crs Proof : Type) :=
  Unit × Crs → OracleComp KSpecB ((Common.DigestBytes × Proof) × List (Fin (r * 128) × Cell × ByteOpening))

/-! ### The games in the two-oracle form

The games of `Statement/LeanDa.lean` query `π` for the verifier's sponge (`hK`, `pK`); the proofs
take them in the two-oracle form of `Common.rpmGame2`, the verifier's calls of the permutation
direct calls `F` (`hR`, `pR`), which `Common.toOne` turns into `π` queries
(`LeanDa.SimWorld`). -/

/-- The verifier's oracles: coins, Keccak-256 `H` and the direct calls `F` of the permutation. -/
abbrev Rom2 := unifSpec + hfSpec (List UInt8) DigestBytes KState

/-- Keccak-256 among the verifier's oracles. -/
abbrev hR (a : List UInt8) : OracleComp Rom2 Common.DigestBytes :=
  hQuery (Msg := List UInt8) (Dg := DigestBytes) (E := KRest) (C := KCap) a

/-- The direct calls `F` of the permutation, on lanes. -/
abbrev pR (L : Lanes) : OracleComp Rom2 Lanes :=
  lanePerm (fun x ↦ fQuery (Msg := List UInt8) (Dg := DigestBytes) x) L

/-- The adversary's oracles: coins, Keccak-256, `π` and `π⁻¹`. -/
abbrev AdvSpec := KSpecB

/-- **Calls of the permutation** in the two-oracle form: a hash of `n` bytes costs
`⌊n / 136⌋ + 1`, a query of `π` or `π⁻¹` and a direct call one. -/
def permCalls2 : (dSpec2 (List UInt8) DigestBytes KState).Domain → ℕ
  | .inl _ => 0
  | .inr (.inl m) => m.length / 136 + 1
  | .inr (.inr _) => 1

section Games

variable (r : ℕ) {Crs Proof : Type} {rel : Unit × Common.DigestBytes × MembershipChallenge → (Fin (r * 128) → Cell) → Bool}
  (ps : Nark (Unit × Common.DigestBytes × MembershipChallenge) (Fin (r * 128) → Cell) Crs
      Proof rel)

/-- The verifier's part of the code-binding game: every opening verifies, and no codeword agrees
with the opened cells. -/
noncomputable def codeBindingPost (crs : Crs)
    (out : (Common.DigestBytes × Proof) × List (Fin (r * 128) × Cell × ByteOpening)) : OracleComp Rom2 Bool := do
  let verdicts ← out.2.mapM fun o ↦ verifyRpm hR pR r ps crs out.1 o.1 o.2.1 o.2.2
  pure (verdicts.all id && !decide ((leanDaErasureCode r).Consistent (out.2.map fun o ↦ (o.1,
      o.2.1))))

/-- The code-binding game in the two-oracle form. -/
noncomputable def codeBindingGame2 (A : CodeBindingAdvB r Crs Proof) :
    OracleComp (dSpec2 (List UInt8) DigestBytes KState) Bool :=
  rpmGame2 (liftM ps.setup) (fun crs ↦ A ((), crs)) (codeBindingPost r ps)

end Games

end LeanDa

end

/-! ## LeanDA's challenge duplex -/

section

set_option linter.unusedSectionVars false

open OracleComp OracleSpec Common Common.SeedDuplex
open Common.Duplex (GSpec hP gaP)
open scoped ENNReal
open LeanVM.Parameters (K.toBytes)

namespace LeanDa

/-- Byte `p` of a state. -/
def byteAt (y : KState) (p : ℕ) : UInt8 := y.toBytes.getD p 0

theorem toBytes_length (y : KState) : y.toBytes.length = 200 := by
  simp only [KState.toBytes, List.length_append, Vector.length_toList]

theorem getD_toBytes_lt32 (y : KState) (p : ℕ) (hp : p < 32) :
    y.toBytes.getD p 0 = y.1.1[p] := by
  rw [List.getD_eq_getElem?_getD, KState.toBytes, List.append_assoc,
    List.getElem?_append_left (by rw [Vector.length_toList]; exact hp),
    Vector.getElem?_toList, Vector.getElem?_eq_getElem hp, Option.getD_some]

theorem getD_toBytes_lt136 (y : KState) (p : ℕ) (hp : 32 ≤ p) (hp' : p < 136) :
    y.toBytes.getD p 0 = y.1.2[p - 32]'(by omega) := by
  rw [List.getD_eq_getElem?_getD, KState.toBytes, List.append_assoc,
    List.getElem?_append_right (by rw [Vector.length_toList]; exact hp), Vector.length_toList,
    List.getElem?_append_left (by rw [Vector.length_toList]; omega),
    Vector.getElem?_toList, Vector.getElem?_eq_getElem (by omega), Option.getD_some]

theorem getD_toBytes_lt200 (y : KState) (p : ℕ) (hp : 136 ≤ p) (hp' : p < 200) :
    y.toBytes.getD p 0 = y.2[p - 136]'(by omega) := by
  have hlen : (y.1.1.toList ++ y.1.2.toList).length = 136 := by
    rw [List.length_append, Vector.length_toList, Vector.length_toList]
  rw [List.getD_eq_getElem?_getD, KState.toBytes, List.getElem?_append_right (by rw [hlen]; exact hp),
    hlen, Vector.getElem?_toList, Vector.getElem?_eq_getElem (by omega), Option.getD_some]

theorem ofBytes_toBytes (y : KState) : KState.ofBytes y.toBytes = y := by
  obtain ⟨⟨a, b⟩, c⟩ := y
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> apply Vector.ext <;> intro i hi <;>
    simp only [KState.ofBytes, Vector.getElem_ofFn]
  · exact getD_toBytes_lt32 ((a, b), c) i hi
  · rw [getD_toBytes_lt136 ((a, b), c) (32 + i) (by omega) (by omega)]
    simp only [Nat.add_sub_cancel_left]
  · rw [getD_toBytes_lt200 ((a, b), c) (136 + i) (by omega) (by omega)]
    simp only [Nat.add_sub_cancel_left]

theorem toBytes_ofBytes {l : List UInt8} (hl : l.length = 200) : (KState.ofBytes l).toBytes = l := by
  apply List.ext_getElem (by rw [toBytes_length, hl])
  intro p h1 h2
  rw [toBytes_length] at h1
  rw [← List.getD_eq_getElem _ 0]
  by_cases hp : p < 32
  · rw [getD_toBytes_lt32 _ p hp]
    simp only [KState.ofBytes, Vector.getElem_ofFn]
    rw [List.getD_eq_getElem _ 0 h2]
  · by_cases hp' : p < 136
    · rw [getD_toBytes_lt136 _ p (by omega) hp']
      simp only [KState.ofBytes, Vector.getElem_ofFn]
      rw [show 32 + (p - 32) = p by omega, List.getD_eq_getElem _ 0 h2]
    · rw [getD_toBytes_lt200 _ p (by omega) (by omega)]
      simp only [KState.ofBytes, Vector.getElem_ofFn]
      rw [show 136 + (p - 136) = p by omega, List.getD_eq_getElem _ 0 h2]

/-- **A state is its 200 bytes.** -/
def bytesEquiv : KState ≃ (Fin 200 → UInt8) where
  toFun y i := byteAt y i
  invFun f := KState.ofBytes (List.ofFn f)
  left_inv y := by
    have : List.ofFn (fun i : Fin 200 ↦ byteAt y i) = y.toBytes :=
      List.ext_getElem (by rw [List.length_ofFn, toBytes_length]) fun p h1 h2 ↦ by
        rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ 0 h2
    show KState.ofBytes (List.ofFn _) = y
    rw [this, ofBytes_toBytes]
  right_inv f := by
    funext i
    show byteAt (KState.ofBytes (List.ofFn f)) i = f i
    rw [byteAt, toBytes_ofBytes (List.length_ofFn), List.getD_eq_getElem _ 0
      (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]

theorem byteAt_lanesToState (L : Lanes) (p : ℕ) (hp : p < 200) :
    byteAt (lanesToState L) p = (LeanVM.Protocol.KeccakHash.wordBytes (L[p / 8]'(by omega))).getD
      (p % 8) 0 := by
  rw [byteAt, lanesToState, List.getD_eq_getElem _ _ (by simp; omega),
    LeanVM.RpmVcv.toBytes_toRpm_getElem _ _ hp]

theorem byteAt_stateToLanes (y : KState) (p : ℕ) (hp : p < 200) :
    (LeanVM.Protocol.KeccakHash.wordBytes ((stateToLanes y)[p / 8]'(by omega))).getD (p % 8) 0 =
      byteAt y p := by
  rw [← byteAt_lanesToState _ p hp, lanesToState, stateToLanes, LeanVM.RpmVcv.toRpm_ofRpm]

theorem stateToLanes_lanesToState (L : Lanes) : stateToLanes (lanesToState L) = L :=
  LeanVM.RpmVcv.ofRpm_toRpm L

theorem lanesToState_stateToLanes (y : KState) : lanesToState (stateToLanes y) = y :=
  LeanVM.RpmVcv.toRpm_ofRpm y

theorem lanesToState_injective : Function.Injective lanesToState := fun L L' h ↦ by
  rw [← stateToLanes_lanesToState L, h, stateToLanes_lanesToState]

/-- Bytes `0 … m-1` and `m … m+k-1`. -/
def splitEquiv (m k : ℕ) : (Fin (m + k) → UInt8) ≃ (Fin m → UInt8) × (Fin k → UInt8) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem splitEquiv_snd {m k : ℕ} (f : Fin (m + k) → UInt8) (j : Fin k) :
    (splitEquiv m k f).2 j = f (Fin.natAdd m j) := by
  simp [splitEquiv, Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr]

/-- **The word of 24 bytes**: three lanes, the limbs of a word of `E`. -/
def limbsEquiv : (Fin 24 → UInt8) ≃ E :=
  (Equiv.arrowCongr (finProdFinEquiv (m := 3) (n := 8)).symm (Equiv.refl UInt8)).trans <|
    (Equiv.curry _ _ _).trans <|
      (Equiv.arrowCongr (Equiv.refl _)
        ((arrayVectorEquivFin UInt8 8).symm.trans laneBytes.symm)).trans
        LeanVM.Parameters.E.equivFn.symm

/-- The rest of an answer after its lanes `0 … 2`: bytes `24 … 127`, and the capacity, bytes
`128 … 199`. -/
abbrev DaW := (Fin 104 → UInt8) × (Fin 72 → UInt8)

/-- The capacity: bytes `128 … 199`, lanes `16 … 24`. -/
abbrev DaCp := Fin 72 → UInt8

/-- An answer from the word of its lanes `0 … 2` and its rest: its bytes in order. -/
def daSplit : E × DaW ≃ KState :=
  (Equiv.prodCongr limbsEquiv.symm (splitEquiv 104 72).symm).trans
    ((splitEquiv 24 176).symm.trans bytesEquiv.symm)

/-- Lane `3` of an answer, the first eight bytes of its rest. -/
def restLane3 (w : DaW) : K := laneBytes.symm (Vector.ofFn fun b : Fin 8 ↦ w.1 ⟨b, by omega⟩)

/-- What lane `3` adds to the challenge of lanes `0 … 2`: `lane₃·(1 + y)`. -/
def lane3Word (w : DaW) : E := ⟨restLane3 w, restLane3 w, 0⟩

/-- Adding to the word what the rest gives: an involution. -/
def shearEquiv : E × DaW ≃ E × DaW where
  toFun p := (p.1 + lane3Word p.2, p.2)
  invFun p := (p.1 + lane3Word p.2, p.2)
  left_inv p := by simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  right_inv p := by simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **An answer from its draw and its rest**: the draw's challenge less what lane `3` adds is the
word of lanes `0 … 2`. -/
def daBuild : Draw × DaW ≃ KState := shearEquiv.trans daSplit

theorem daBuild_symm_apply (y : KState) :
    daBuild.symm y = ((daSplit.symm y).1 + lane3Word (daSplit.symm y).2, (daSplit.symm y).2) := by
  rw [daBuild, Equiv.symm_trans_apply]
  generalize daSplit.symm y = p
  rfl

theorem daBuild_symm_snd (y : KState) : (daBuild.symm y).2 = (daSplit.symm y).2 := by
  rw [daBuild_symm_apply]

theorem daBuild_symm_cap (y : KState) (j : Fin 72) :
    (daBuild.symm y).2.2 j = byteAt y (128 + j) := by
  simp only [daBuild_symm_snd, daSplit, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_snd]
  rw [splitEquiv_snd, splitEquiv_snd]
  show byteAt y (24 + (104 + (j : ℕ))) = _
  congr 1
  omega

/-- A state with the chains' first capacity, zero: the label's hash in lanes `0 … 3`, the rest
zero. -/
def daInit (iv : Common.DigestBytes) : KState := lanesToState (freshSpongeInput iv
    (Vector.replicate 32 0))

/-- **The first state of a root's chain** (`Sponge::new`): the label's hash in lanes `0 … 3`,
the root's words in lanes `4 … 7`, the rest zero. -/
def daFirst (root iv : Common.DigestBytes) : KState := lanesToState (freshSpongeInput iv root)

/-- **The state of the squeeze, label `1`, after the seeded sponge's answer `y`**: the rate zero,
the capacity kept. -/
def daNext (_ : Fin nLabels) (y : KState) : KState :=
  lanesToState (squeezeInput (stateToLanes y))

/-- A squeeze keeps the capacity bytes. -/
theorem byteAt_squeezeInput (y : KState) (p : ℕ) (hp : 128 ≤ p) (hp' : p < 200) :
    byteAt (lanesToState (squeezeInput (stateToLanes y))) p = byteAt y p := by
  rw [byteAt_lanesToState _ p hp', ← byteAt_stateToLanes y p hp']
  simp only [squeezeInput, Vector.getElem_ofFn, rateLanes, show ¬ p / 8 < 16 by omega, ↓reduceIte]
  rfl

/-- A fresh sponge's capacity bytes are zero, whatever its public input. -/
theorem byteAt_freshSpongeInput (iv d d' : Common.DigestBytes) (p : ℕ) (hp : 128 ≤ p)
    (hp' : p < 200) :
    byteAt (lanesToState (freshSpongeInput iv d)) p =
      byteAt (lanesToState (freshSpongeInput iv d')) p := by
  rw [byteAt_lanesToState _ p hp', byteAt_lanesToState _ p hp']
  simp only [freshSpongeInput, Vector.getElem_ofFn, show ¬ p / 8 < 4 by omega,
    show ¬ p / 8 < 8 by omega, ↓reduceIte]

theorem word_bytes (d : Common.DigestBytes) (p : ℕ) (hp : p < 32) :
    d.toList[p]'(by simpa using hp) =
      (K.toBytes (digestWord d (p / 8)))[p % 8]'(by simp [toBytes_eq_shift]; omega) := by
  have e : K.toBytes (digestWord d (p / 8)) =
      (List.range 8).map fun k ↦ d.toList.getD (8 * (p / 8) + k) 0 :=
    LeanVM.RpmVcv.wordBytes_leLane d.toList (p / 8)
  simp only [e, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  congr 1
  omega

/-- **A digest is its four words.** -/
theorem eq_of_words {d d' : Common.DigestBytes} (h : ∀ i < 4, digestWord d i = digestWord d' i) : d
    = d' := by
  apply Vector.toList_inj.mp
  apply List.ext_getElem (by simp)
  intro p h1 h2
  have hp : p < 32 := by simpa using h1
  rw [word_bytes d p hp, word_bytes d' p hp]
  congr 2
  exact h (p / 8) (by omega)

/-- **Different roots start different chains.** -/
theorem daFirst_injective (iv : Common.DigestBytes) : Function.Injective fun r ↦ daFirst r iv := by
  intro r r' h
  have h' := lanesToState_injective h
  refine eq_of_words fun i hi ↦ ?_
  have := congrArg (fun L : Lanes ↦ L[4 + i]'(by omega)) h'
  simp only [freshSpongeInput, Vector.getElem_ofFn, show ¬ 4 + i < 4 by omega,
    show 4 + i < 8 by omega, ↓reduceIte, show 4 + i - 4 = i by omega] at this
  exact congrArg K.ofLane this

/-- The root whose chain a state starts, if any. -/
noncomputable def daDec (iv : Common.DigestBytes) (x : KState) : Option Common.DigestBytes := by
  classical
  exact if h : ∃ r, daFirst r iv = x then some h.choose else none

theorem daDec_iff (iv : Common.DigestBytes) (x : KState) (r : Common.DigestBytes) :
    daDec iv x = some r ↔ daFirst r iv = x := by
  classical
  unfold daDec
  constructor
  · intro h
    split at h
    · next hx =>
      cases h
      exact hx.choose_spec
    · cases h
  · intro h
    have hx : ∃ r, daFirst r iv = x := ⟨r, h⟩
    simp only [hx, ↓reduceDIte]
    congr 1
    exact daFirst_injective iv (hx.choose_spec.trans h.symm)

/-- **One branch, one state.** -/
theorem daNext_inj (j j' : Fin nLabels) (y : KState) (hj : j.val ≠ 0) (hj' : j'.val ≠ 0)
    (_ : daNext j y = daNext j' y) : j = j' := by
  have := j.isLt
  have := j'.isLt
  exact Fin.ext (by simp only [nLabels] at *; omega)

/-- **LeanDA's challenge as a duplex** (`membership_challenge`): a root's derivation starts at
`daFirst r iv`, the label's hash and the root, and branches from its answer once, label `1` the
squeeze (`daNext`), whose draw is the deployed challenge (`chalOf`). Every state has the capacity
of `daInit iv`, zero, or keeps the seeded answer's. -/
noncomputable def daDuplex :
    DuplexSpec (List UInt8) DigestBytes KState Common.DigestBytes Draw DaW DaCp nLabels where
  label := membershipLabel
  init := daInit
  first := daFirst
  next := daNext
  build := daBuild
  capW := Prod.snd
  dec := daDec
  dec_iff := daDec_iff
  n_pos := by simp
  cap_first r d := by
    funext j
    rw [daBuild_symm_cap, daBuild_symm_cap]
    exact byteAt_freshSpongeInput d r _ _ (by omega) (by omega)
  cap_next _ y := by
    funext j
    rw [daBuild_symm_cap, daBuild_symm_cap]
    exact byteAt_squeezeInput y _ (by omega) (by omega)
  next_inj := daNext_inj

end LeanDa

end

/-! ## The simulated adversary -/

section

set_option linter.unusedSectionVars false

open OracleComp OracleSpec Common Common.SeedDuplex PqDas
open Common.Duplex (GSpec hP gaP)
open scoped ENNReal

namespace LeanDa

section Adversary

variable (r : ℕ) {Crs Proof : Type}

/-- The adversary in the simulated world: `H` queried at the label, then the RPM adversary with
its permutation queries simulated from `H` and `F`, `F` answered by the duplex lemma's simulator. -/
noncomputable def advSim (A : CodeBindingAdvB r Crs Proof) (crs : Crs) :
    OracleComp (unifSpec + GSpec (List UInt8) DigestBytes Common.DigestBytes Draw nLabels)
      ((Common.DigestBytes × Proof) × List (Fin (r * 128) × Cell × ByteOpening)) :=
  (simulateQ (simImpl daDuplex hP gaP) (hQ (St := KState) daDuplex.label >>= fun _ ↦
    advS2 keccakPadding KState.zero (A ((), crs)))).run' SimSt.init

end Adversary

end LeanDa

end
end

@[expose] public section

/-!
## LeanDA's position binding with a Keccak-256 oracle, a proof device

The statement's model has coins, `π` and `π⁻¹` and nothing else (`Common.RandomPermutationOracles`),
and LeanDA's verifier hashes with Keccak-256 over `π` (`Common.keccak256OverPermutation`). The
proofs reason with Keccak-256 as one more oracle (`Common.KSpecH`): here is the position-binding
game in that model, with an argument that queries the oracles and whose verification the game runs
(`NarkRpmH`, `posBindingGameH`, `PositionBindingRpmH`). The statement's game, which has no
argument, is this game for the argument that accepts everything, each hash call expanded into its
permutation calls (`positionBindingGame_eq_expand`, `LeanDa.End`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

open Polynomial OracleComp OracleSpec ENNReal Common MeasureTheory

namespace LeanDa

open PqDas
open LeanVM.Semantics (KeccakState)

/-- Keccak-256 among the oracles of the random-permutation model. -/
abbrev hK (a : List UInt8) : OracleComp KSpecH DigestBytes := liftM (KSpecH.query (.inr (.inl a)))

/-- A call `π x` of the permutation among the oracles. -/
abbrev pK (x : KeccakState) : OracleComp KSpecH KeccakState := liftM (KSpecH.query (.inr (.inr (.forward x))))

/-- **An argument in the random-permutation model** (Wagner's arguments of knowledge, Foundations
Definition 18, with oracle access): its prover and verifier query the model's oracles (`KSpecH`:
coins, Keccak-256, `π` and `π⁻¹`), the oracles the adversary and LeanDA's verifier query. -/
structure NarkRpmH (Stmt Wit Crs Proof : Type) where
  /-- Sample a common reference string. -/
  setup : ProbComp Crs
  /-- Produce a proof for `stmt` from witness `wit`, querying the oracles. -/
  prove : Crs → Stmt → Wit → OracleComp KSpecH Proof
  /-- Verify a proof, querying the oracles. -/
  verify : Crs → Stmt → Proof → OracleComp KSpecH Bool

/-- An argument for LeanDA's relation: the statement a root, the witness the cells. -/
abbrev ArgumentRpmH (r : ℕ) (Crs Proof : Type) := NarkRpmH DigestBytes (Fin (r * 128) → Cell) Crs Proof

/-! ## The position-binding game

Every party queries the same oracles (`KSpecH`): the adversary and the argument's verifier
Keccak-256, `π` and `π⁻¹`; LeanDA's verifier Keccak-256. The game is run against the lazily sampled
permutation (`runKH`), and its cost counts every party's calls (`permCallsH`). -/

variable (r : ℕ) {Crs Proof : Type} (ps : ArgumentRpmH r Crs Proof)

/-- A position-binding adversary: from the commitment key, a commitment, a position, and two cells
with their openings. -/
abbrev PosBindingAdvRpmH (Crs Proof : Type) :=
  Unit × Crs → OracleComp KSpecH ((DigestBytes × Proof) × Fin (r * 128) × Cell × ByteOpening × Cell × ByteOpening)

/-- **The position-binding game**: the argument's setup, the adversary, then the verifications:
the argument's of the root's proof and the two openings'; it wins when all verify, at two
different cells. -/
def posBindingGameH (A : PosBindingAdvRpmH r Crs Proof) : OracleComp KSpecH Bool := do
  let crs ← liftM ps.setup
  let (com, p, x, τ, x', τ') ← A ((), crs)
  let ok ← ps.verify crs com.1 com.2
  let b ← verifyCellMWithHash hK r com.1 p x τ
  let b' ← verifyCellMWithHash hK r com.1 p x' τ'
  pure (decide (x ≠ x') && ok && b && b')

/-! ### The propositions, in the model with the hash oracle -/

/-- **LeanDA is position binding in the random-permutation model.** For every argument `ps` (any
prover and verifier) and every adversary whose game, verifications included, makes at most `Q`
calls of the permutation on every path (`permCallsH`: a hash of `n` bytes costs `⌊n / 136⌋ + 1`, a
call of `π` or `π⁻¹` one, the argument's verifier's included), the probability of opening a
position to two different cells is at most `(Q + 1)² · 2^-256`, for every `Q` (past `2^128` the
bound exceeds one). Proved by
`LeanDa.leanDa_positionBinding_rpmH`. -/
abbrev PositionBindingRpmH : Prop :=
  ∀ (r : ℕ) {Crs Proof : Type} (ps : ArgumentRpmH r Crs Proof) (A : PosBindingAdvRpmH r Crs Proof)
    (Q : ℕ), QueryCostAtMost (posBindingGameH r ps A) permCallsH Q →
      Pr{let b ← runKH (posBindingGameH r ps A)}[b = true] ≤
        ((Q : ℝ≥0∞) + 1) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256

end LeanDa
end

@[expose] public section

/-!
## The Merkle commitment to the cells

For every hash function `H`. An honest opening verifies (`verifyCell_openCell`). Two openings of
one commitment at one position to two different cells give an `H` collision, which
`findCollision` computes: climb both openings' hash inputs from the cells' bytes up to the root's,
and return the first pair of inputs that differ while their hashes agree
(`findCollision_spec`). The cells' bytes differ because a cell's encoding is injective
(`cellBytes_injective`), and the roots' inputs hash alike, so such a level exists.

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

namespace LeanDa

variable (H : List UInt8 → Common.DigestBytes)

/-! ## Byte encodings are injective -/

theorem pairBytes_injective {a b c d : Common.DigestBytes} (h : pairBytes a b = pairBytes c d) :
    a = c ∧ b = d := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨Vector.toList_inj.mp h1, Vector.toList_inj.mp h2⟩

theorem length_kBytes (a : K) : (LeanVM.Parameters.K.toBytes a).length = 8 := by simp [toBytes_eq_shift]

theorem testBit_kBytes (a : K) {t j : ℕ} (ht : t < 8) (hj : j < 8) :
    ((((LeanVM.Parameters.K.toBytes a)[t]'(by simp [toBytes_eq_shift, ht])).toNat).testBit j) = a.toBitVec.toNat.testBit (8 * t + j) := by
  simp only [toBytes_eq_shift, List.getElem_map, List.getElem_range, Nat.toUInt8_eq, UInt8.toNat_ofNat']
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hj]

theorem kBytes_injective : Function.Injective LeanVM.Parameters.K.toBytes := by
  intro a b h
  apply LeanVM.Parameters.K.ext
  apply BitVec.eq_of_toNat_eq
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  by_cases hi : i < 64
  · have ht : i / 8 < 8 := by omega
    have hj : i % 8 < 8 := by omega
    have hab := congrArg (fun l ↦ ((l[i / 8]?).getD 0).toNat.testBit (i % 8)) h
    rw [List.getElem?_eq_getElem (by simp [toBytes_eq_shift, ht]), List.getElem?_eq_getElem (by simp [toBytes_eq_shift, ht]),
      Option.getD_some, Option.getD_some, testBit_kBytes a ht hj, testBit_kBytes b ht hj] at hab
    rwa [show 8 * (i / 8) + i % 8 = i by omega] at hab
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le a.toBitVec.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem length_symbolBytes (x : Symbol) : x.toBytes.length = 16 := by
  simp [Symbol.toBytes, length_kBytes]

theorem length_cellBytes (x : Cell) : (cellBytes x).length = 2048 := by
  rw [cellBytes, List.length_flatMap]
  simp only [length_symbolBytes, List.map_const', List.length_ofFn, List.sum_replicate, smul_eq_mul, cellSymbols]

theorem length_pairBytes (a b : Common.DigestBytes) : (pairBytes a b).length = 64 := by
  simp [pairBytes]

/-- A symbol's bytes, its two limbs' in turn, determine it. -/
theorem symbolBytes_injective : Function.Injective Symbol.toBytes := by
  rintro ⟨lo, hi⟩ ⟨lo', hi'⟩ h
  unfold Symbol.toBytes at h
  obtain ⟨h0, h1⟩ := List.append_inj h (by rw [length_kBytes, length_kBytes])
  exact congrArg₂ Symbol.mk (kBytes_injective h0) (kBytes_injective h1)

theorem flatMap_symbolBytes_injective {l₁ l₂ : List Symbol} (hl : l₁.length = l₂.length)
    (h : l₁.flatMap Symbol.toBytes = l₂.flatMap Symbol.toBytes) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.flatMap_cons] at h
      obtain ⟨hab, hrest⟩ := List.append_inj h (by rw [length_symbolBytes, length_symbolBytes])
      rw [symbolBytes_injective hab, ih (by simpa using hl) hrest]

theorem cellBytes_injective : Function.Injective cellBytes := by
  intro x y h
  exact List.ofFn_injective (flatMap_symbolBytes_injective (by rw [List.length_ofFn, List.length_ofFn]) h)

/-! ## Completeness -/

theorem walk_merklePath (d : ℕ) (f : ℕ → Common.DigestBytes) (idx : ℕ) (h : idx < 2 ^ d) :
    walk H idx (f idx) (merklePathWithHash H d f idx) = merkleRootWithHash H d f := by
  induction d generalizing f idx with
  | zero =>
    obtain rfl : idx = 0 := by simpa using h
    rfl
  | succ d ih =>
    rw [merklePathWithHash, walk, merkleRootWithHash, ← ih (upWithHash H f) (idx / 2) (by rw [pow_succ] at h; omega)]
    congr 1
    unfold upWithHash sibling
    rcases Nat.mod_two_eq_zero_or_one idx with h2 | h2
    · simp only [h2, ↓reduceIte]
      rw [show 2 * (idx / 2) = idx by omega]
    · have h2' : ¬idx % 2 = 0 := by omega
      simp only [h2', ↓reduceIte]
      rw [show 2 * (idx / 2) + 1 = idx by omega, show 2 * (idx / 2) = idx - 1 by omega]

theorem length_merklePath (d : ℕ) (f : ℕ → Common.DigestBytes) (idx : ℕ) :
    (merklePathWithHash H d f idx).length = d := by
  induction d generalizing f idx with
  | zero => rfl
  | succ d ih => simp [merklePathWithHash, ih]

/-- A climb reads the index's low bits only, one per sibling. -/
theorem walk_mod : ∀ (path : List Common.DigestBytes) (idx : ℕ) (node : Common.DigestBytes),
    walk H idx node path = walk H (idx % 2 ^ path.length) node path
  | [], _, _ => rfl
  | s :: rest, idx, node => by
    have h2 : idx % 2 ^ (rest.length + 1) % 2 = idx % 2 := by
      rw [pow_succ, Nat.mod_mul_left_mod]
    have hd : idx % 2 ^ (rest.length + 1) / 2 % 2 ^ rest.length = idx / 2 % 2 ^ rest.length := by
      rw [pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]
    rw [List.length_cons, walk, walk, h2, walk_mod rest (idx / 2), walk_mod rest (idx % _ / 2), hd]

/-- A climb along two paths in turn. -/
theorem walk_append : ∀ (l₁ l₂ : List Common.DigestBytes) (idx : ℕ) (node : Common.DigestBytes),
    walk H idx node (l₁ ++ l₂) = walk H (idx / 2 ^ l₁.length) (walk H idx node l₁) l₂
  | [], _, _, _ => by simp [walk]
  | s :: rest, l₂, idx, node => by
    rw [List.cons_append, walk, walk, walk_append rest l₂, List.length_cons, pow_succ',
      Nat.div_div_eq_div_mul]

theorem cellLeaves_position {r : ℕ} (c : Fin (r * 128) → Cell) (p : Fin (r * 128)) :
    cellLeavesWithHash H c (positionRow p) (positionCell p) = cellDigestWithHash H (c p) := by
  have h1 : (positionRow p : ℕ) < r := (positionRow p).isLt
  have h2 : (positionCell p : ℕ) < 128 := (positionCell p).isLt
  rw [cellLeavesWithHash]
  simp only [paddedCell, h1, h2, and_self, ↓reduceDIte]
  congr 2
  apply Fin.ext
  simp only [cellPosition, positionRow, positionCell, cellsPerRow]
  omega

/-- **An honest opening verifies.** -/
theorem verifyCell_openCell {r : ℕ} (hr : r ≤ maxRows) (c : Fin (r * 128) → Cell) (p : Fin (r * 128)) :
    verifyCell H r (commitCellsWithHash H c) p (c p) (openCellWithHash H c p) = true := by
  simp only [verifyCell, Bool.and_eq_true, decide_eq_true_eq]
  have hrow : (positionRow p : ℕ) < maxRows :=
    lt_of_lt_of_le (positionRow p).isLt hr
  have hp : (p : ℕ) / 2 ^ (7 + logMaxRows) = 0 := by
    have h1 := p.isLt
    have h2 : r ≤ 32 := hr
    exact Nat.div_eq_of_lt (by rw [show 2 ^ (7 + logMaxRows) = 4096 from rfl]; omega)
  refine ⟨by simp only [openCellWithHash, List.length_append, length_merklePath], ?_⟩
  simp only [openCellWithHash]
  rw [walk_append, List.length_append, length_merklePath, length_merklePath, hp, walk_append,
    length_merklePath, walk_mod H (merklePathWithHash H 7 _ _) (p : ℕ), length_merklePath,
    show (p : ℕ) % 2 ^ 7 = positionCell p from rfl, ← cellLeaves_position H c p,
    walk_merklePath H _ _ _ (positionCell p).isLt, show (p : ℕ) / 2 ^ 7 = positionRow p from rfl,
    show merkleRootWithHash H 7 (cellLeavesWithHash H c (positionRow p)) =
      blobRootWithHash H c (positionRow p) from rfl,
    walk_merklePath H _ (blobRootWithHash H c) _ hrow]
  rfl

/-! ## Collisions from two openings -/

theorem findCollision_spec (idx : ℕ) (a b : List UInt8) (p q : List Common.DigestBytes)
    (hlen : p.length = q.length) (hab : a ≠ b)
    (hroot : walk H idx (H a) p = walk H idx (H b) q) :
    (findCollision H (hashInputs H idx a p) (hashInputs H idx b q)).1 ≠
        (findCollision H (hashInputs H idx a p) (hashInputs H idx b q)).2 ∧
      H (findCollision H (hashInputs H idx a p) (hashInputs H idx b q)).1 =
        H (findCollision H (hashInputs H idx a p) (hashInputs H idx b q)).2 := by
  induction p generalizing idx a b q with
  | nil =>
    obtain rfl : q = [] := List.eq_nil_of_length_eq_zero hlen.symm
    simp only [walk] at hroot
    simp [hashInputs, findCollision, hab, hroot]
  | cons s rest ih =>
    obtain ⟨s', rest', rfl⟩ : ∃ s' rest', q = s' :: rest' := by
      cases q with
      | nil => simp at hlen
      | cons s' rest' => exact ⟨s', rest', rfl⟩
    simp only [hashInputs, findCollision]
    by_cases hH : H a = H b
    · simp [hab, hH]
    · simp only [hH, and_false, ↓reduceIte]
      refine ih (idx / 2) _ _ rest' (by simpa using hlen) ?_ ?_
      · intro h
        split_ifs at h
        · exact hH (pairBytes_injective h).1
        · exact hH (pairBytes_injective h).2
      · simp only [walk] at hroot
        rwa [← apply_ite H, ← apply_ite H] at hroot

/-- **Two verifying openings of one position to different cells give a collision.** -/
theorem openingsCollision_spec {r : ℕ} {com : Common.DigestBytes} {p : Fin (r * 128)} {x x' : Cell}
    {τ τ' : ByteOpening} (hx : x ≠ x') (hτ : verifyCell H r com p x τ = true)
    (hτ' : verifyCell H r com p x' τ' = true) :
    (openingsCollision H r p x τ x' τ').1 ≠ (openingsCollision H r p x τ x' τ').2 ∧
      H (openingsCollision H r p x τ x' τ').1 = H (openingsCollision H r p x τ x' τ').2 := by
  simp only [verifyCell, Bool.and_eq_true, decide_eq_true_eq] at hτ hτ'
  exact findCollision_spec H _ _ _ _ _ (by simp only [List.length_append, hτ.1, hτ'.1])
    (fun h ↦ hx (cellBytes_injective h)) (hτ.2.trans hτ'.2.symm)

end LeanDa
end

@[expose] public section

/-!
## LeanDA's code and its membership test

The erasure code (`leanDaErasureCode`): `r` payloads, each encoded by the systematic Reed-Solomon
encoder and cut into `128` cells; a matrix is in the code exactly when the words of every row are a
codeword (`mem_code_iff`). The membership test accepts a matrix of codewords on every challenge
(`membershipCheck_of_mem_code`), and the facts the straight-line argument reads of it and of the
draws (`not_mem_code_row`, `prob_accept_le`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

open PqDas OracleComp OracleSpec ENNReal

namespace LeanDa

/-! ## The code -/

/-- The first half of a codeword: its payload. -/
def firstHalf (w : Row) : Payload := fun a ↦ w (Fin.castLE (by norm_num) a)

theorem posRow_pos {r : ℕ} (i : Fin r) (j : Fin 128) : positionRow (cellPosition i j) = i :=
  Fin.ext (by simp only [positionRow, cellPosition]; dsimp only [cellSymbols, cellsPerRow] at *; omega)

theorem posCell_pos {r : ℕ} (i : Fin r) (j : Fin 128) : positionCell (cellPosition i j) = j :=
  Fin.ext (by simp only [positionCell, cellPosition]; dsimp only [cellSymbols, cellsPerRow] at *; omega)

theorem pos_posRow_posCell {r : ℕ} (p : Fin (r * 128)) : cellPosition (positionRow p) (positionCell p) = p :=
  Fin.ext (by simp only [positionRow, positionCell, cellPosition]; dsimp only [cellSymbols, cellsPerRow] at *; omega)

theorem rowOf_encodeMatrix {r : ℕ} (msg : Fin r → Payload) (i : Fin r) :
    matrixRow (encodeMatrix msg) i = encodeRow (msg i) := by
  funext b
  simp only [matrixRow, encodeMatrix, rowCell, posRow_pos, posCell_pos]
  congr 1
  exact Fin.ext (by simp only; dsimp only [cellSymbols, cellsPerRow] at *; omega)

theorem encodeMatrix_firstHalf {r : ℕ} (c : Fin (r * 128) → Cell)
    (h : ∀ i, rowE (matrixRow c i) ∈ rsCode) :
    encodeMatrix (fun i ↦ firstHalf (matrixRow c i)) = c := by
  funext p s
  simp only [encodeMatrix, rowCell]
  rw [show firstHalf (matrixRow c (positionRow p)) =
      fun a ↦ matrixRow c (positionRow p) (Fin.castLE (by norm_num) a) from rfl, encodeRow_firstHalf (h _)]
  simp only [matrixRow]
  have h1 : (⟨(128 * (positionCell p : ℕ) + s) / 128, by dsimp only [cellSymbols, cellsPerRow] at *; omega⟩ : Fin 128) = positionCell p :=
    Fin.ext (by simp only; dsimp only [cellSymbols, cellsPerRow] at *; omega)
  have h2 : (⟨(128 * (positionCell p : ℕ) + s) % 128, by omega⟩ : Fin 128) = s :=
    Fin.ext (by simp only; omega)
  rw [h1, h2, pos_posRow_posCell]

/-- LeanDA's erasure code encodes by `encodeMatrix`. -/
theorem leanDaErasureCode_encode {r : ℕ} (msg : Fin r → Payload) :
    (leanDaErasureCode r).encode msg = encodeMatrix msg := by
  -- By rewriting: a check by `rfl` would unfold the encoding's sums.
  rw [leanDaErasureCode]

/-- A matrix is a codeword when every row is. -/
theorem mem_code_iff {r : ℕ} (c : Fin (r * 128) → Cell) :
    c ∈ (leanDaErasureCode r).code ↔ ∀ i, rowE (matrixRow c i) ∈ rsCode := by
  constructor
  · rintro ⟨msg, rfl⟩ i
    rw [leanDaErasureCode_encode, rowOf_encodeMatrix]
    exact encodeRow_mem _
  · intro h
    exact ⟨fun i ↦ firstHalf (matrixRow c i), by
      rw [leanDaErasureCode_encode, encodeMatrix_firstHalf c h]⟩

/-! ## The membership test -/

theorem membershipCheck_iff {r : ℕ} (z : E) (c : Fin (r * 128) → Cell) :
    membershipCheck z c = true ↔ ∀ i, innerProduct (dualCodewordAt z) (matrixRow c i) = 0 :=
  decide_eq_true_iff

/-- **A codeword passes the check of every challenge.** -/
theorem membershipCheck_of_mem_code {r : ℕ} {c : Fin (r * 128) → Cell}
    (hc : c ∈ (leanDaErasureCode r).code) (z : E) : membershipCheck z c = true := by
  rw [mem_code_iff] at hc
  exact (membershipCheck_iff z c).mpr fun i ↦ dot_dual_eq_zero (hc i) z

/-! ### The draws -/

/-- A matrix that is not a codeword has a row that is not. -/
theorem not_mem_code_row {r : ℕ} {c : Fin (r * 128) → Cell} (h : c ∉ (leanDaErasureCode r).code) :
    ∃ i, rowE (matrixRow c i) ∉ rsCode := by
  rw [mem_code_iff] at h
  push Not at h
  exact h

/-- **A uniform draw lies in a set of at most `2^13 - 1` challenges** with probability at most
`(2^13 - 1) / 2^192`. -/
theorem prob_accept_le {A : Finset E} (hA : A.card ≤ 2 ^ 13 - 1) :
    Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[x ∈ A] ≤ (2 ^ 13 - 1) / 2 ^ 192 := by
  classical
  rw [SampleableType.prEvent_uniformSample, Finset.filter_mem_eq_inter, Finset.univ_inter,
    LeanVM.Parameters.E.card, Nat.cast_pow, Nat.cast_ofNat]
  refine ENNReal.div_le_div_right ?_ _
  calc (A.card : ℝ≥0∞) ≤ ((2 ^ 13 - 1 : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hA
    _ = 2 ^ 13 - 1 := by rw [ENNReal.natCast_sub]; norm_num

end LeanDa
end

@[expose] public section

/-!
## LeanDA's hashing and challenges over a permutation oracle

The random-permutation model (`Common`) instantiates LeanDA's hash `H` with Keccak-256, the
sponge over a permutation `π` of the 200-byte Keccak-f[1600] state, and the challenges' duplex
sponge `P` with `π` itself. The definitions of `LeanDa.Scheme` take `H` and `P` as functions; here
they are transcribed for oracles, in any monad (`membershipChallengeMWithHash`, `walkMWithHash`,
`verifyCellMWithHash`), and are the scheme's own for pure ones (`verifyCellM_id`).

**Lanes and bytes.** The sponge's state is the statement's `KState`, `25` lanes of `u64`, read
on the permutation's `200` bytes: lane `i` is bytes `8 i … 8 i + 7`, little endian
(`LeanVM.KState.toRpm`), as in Keccak-f[1600]; a lane read as
an element of `K` has the bytes `laneBytes` gives it (`laneBytes_toList`). `lanesToState` and
`stateToLanes` convert, and a duplexing writes the rate lanes `0 … 15` and keeps lanes `16 … 24`, that is bytes
`128 … 199`: the capacity and the last rate byte `135`, whose top bit no padded block has clear
(`Common.keccakNF`). So every permutation call of the challenges' sponge absorbs a non-final
block into the zero state or into an earlier answer (`duplexP_membershipChallengeR`): the duplex
discipline of the two-oracle transfer (`Common.keccak256_transfer2`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec Common

namespace LeanDa

/-! ## Lanes and bytes -/

/-- A lane's bytes are the crate's (`K.toBytes`, `as_bytes`). -/
theorem laneBytes_toList (a : K) : (laneBytes a).toList = LeanVM.Parameters.K.toBytes a := by
  apply List.ext_getElem
  · simp [toBytes_eq_shift]
  intro t h1 h2
  simp only [Vector.getElem_toList, toBytes_eq_shift, List.getElem_map, List.getElem_range]
  apply UInt8.toNat_inj.mp
  simp only [laneBytes, Equiv.trans_apply, arrayVectorEquivFin, Equiv.coe_fn_symm_mk,
    Vector.getElem_ofFn, Equiv.arrowCongr_apply, Function.comp_apply]
  change ((finFunctionFinEquiv (m := 256) (n := 8)).symm _ ⟨t, _⟩ : ℕ) = _
  rw [finFunctionFinEquiv_symm_apply_val]
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

/-- **The kept lanes keep the capacity and byte `135`**: a state whose lanes `16 … 24` are those of
`y` has `y`'s capacity and byte `135`. -/
theorem lanesToState_keep {L : Lanes} {y : KState}
    (h : ∀ i : Fin 25, 16 ≤ (i : ℕ) → L[i] = (stateToLanes y)[i]) :
    (lanesToState L).2 = y.2 ∧ (lanesToState L).1.2[103] = y.1.2[103] := by
  obtain ⟨h1, h2⟩ := LeanVM.RpmVcv.toRpm_keep L (stateToLanes y) h
  rw [← lanesToState_stateToLanes y]
  exact ⟨h1, h2⟩

/-! ## The challenges and the openings' verification, over oracles -/

section Pure

variable (H : List UInt8 → Common.DigestBytes) (P : Lanes → Lanes)

theorem walkM_id (idx : ℕ) (node : Common.DigestBytes) (path : List Common.DigestBytes) :
    walkMWithHash (m := Id) (fun a ↦ pure (H a)) idx node path = walk H idx node path := by
  induction path generalizing idx node with
  | nil => rfl
  | cons s rest ih =>
    simp only [walkMWithHash, walk, apply_ite H]
    exact ih _ _

/-- **Over a pure function, the verification is `verifyCell`.** -/
theorem verifyCellM_id (r : ℕ) (com : Common.DigestBytes) (p : Fin (r * 128)) (x : Cell) (τ : ByteOpening) :
    verifyCellMWithHash (m := Id) (fun a ↦ pure (H a)) r com p x τ = verifyCell H r com p x τ := by
  simp only [verifyCellMWithHash, verifyCell, walkM_id, cellDigestWithHash]
  rfl

end Pure

/-! ## The duplex discipline -/

/-- **The duplex discipline with a postcondition**: along every run, every direct call is
admissible after the earlier answers (`Duplex`), and every result satisfies `post` with the
answers so far. -/
def DuplexP {α : Type} (post : α → List KState → Prop) :
    OracleComp Rom2 α → List KState → Prop
  | .pure a, hist => post a hist
  | .liftBind (.inr (.inr x)) k, hist =>
      Admissible KState.zero keccakNF hist x ∧ ∀ y, DuplexP post (k y) (y :: hist)
  | .liftBind _ k, hist => ∀ u, DuplexP post (k u) hist

theorem duplexP_pure {α : Type} {post : α → List KState → Prop} {a : α} {hist : List KState}
    (h : post a hist) : DuplexP post (pure a : OracleComp Rom2 α) hist := h

theorem duplexP_query_bind_F {α : Type} {post : α → List KState → Prop} (x : KState)
    (k : KState → OracleComp Rom2 α) (hist : List KState) :
    DuplexP post (liftM (Rom2.query (.inr (.inr x))) >>= k) hist ↔
      Admissible KState.zero keccakNF hist x ∧ ∀ y, DuplexP post (k y) (y :: hist) := Iff.rfl

theorem duplexP_query_bind_other {α : Type} {post : α → List KState → Prop}
    (t : Rom2.Domain) (ht : ∀ x, t ≠ .inr (.inr x)) (k : Rom2.Range t → OracleComp Rom2 α)
    (hist : List KState) :
    DuplexP post (liftM (Rom2.query t) >>= k) hist ↔ ∀ u, DuplexP post (k u) hist := by
  rcases t with n | a | x
  · exact Iff.rfl
  · exact Iff.rfl
  · exact absurd rfl (ht x)

/-- **Sequencing**: a computation with postcondition `Q`, then one with postcondition `R` from
every result and history satisfying `Q`. -/
theorem duplexP_bind {α β : Type} {Q : α → List KState → Prop} {R : β → List KState → Prop}
    {X : OracleComp Rom2 α} {f : α → OracleComp Rom2 β} {hist : List KState}
    (hX : DuplexP Q X hist) (hf : ∀ a hist', Q a hist' → DuplexP R (f a) hist') :
    DuplexP R (X >>= f) hist := by
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => simpa using hf a hist hX
  | query_bind t k ih =>
    rw [bind_assoc]
    rcases t with n | a | x
    · exact (duplexP_query_bind_other (.inl n) (by simp) _ hist).mpr fun u ↦
        ih u ((duplexP_query_bind_other (.inl n) (by simp) _ hist).mp hX u)
    · exact (duplexP_query_bind_other (.inr (.inl a)) (by simp) _ hist).mpr fun u ↦
        ih u ((duplexP_query_bind_other (.inr (.inl a)) (by simp) _ hist).mp hX u)
    · obtain ⟨hadm, hk⟩ := (duplexP_query_bind_F x k hist).mp hX
      exact (duplexP_query_bind_F x _ hist).mpr ⟨hadm, fun y ↦ ih y (hk y)⟩

/-- The duplex discipline is the discipline with the trivial postcondition. -/
theorem duplex_of_duplexP {α : Type} {X : OracleComp Rom2 α} {hist : List KState}
    {Q : α → List KState → Prop} (hX : DuplexP Q X hist) :
    Duplex KState.zero keccakNF X hist := by
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => trivial
  | query_bind t k ih =>
    rcases t with n | a | x
    · exact fun u ↦ ih u ((duplexP_query_bind_other (.inl n) (by simp) _ hist).mp hX u)
    · exact fun u ↦ ih u ((duplexP_query_bind_other (.inr (.inl a)) (by simp) _ hist).mp hX u)
    · obtain ⟨hadm, hk⟩ := (duplexP_query_bind_F x k hist).mp hX
      exact ⟨hadm, fun y ↦ ih y (hk y)⟩

theorem duplexP_hR_bind {α : Type} {post : α → List KState → Prop} (a : List UInt8)
    (k : Common.DigestBytes → OracleComp Rom2 α) (hist : List KState) (hk : ∀ d, DuplexP post (k d) hist) :
    DuplexP post (hR a >>= k) hist :=
  (duplexP_query_bind_other (.inr (.inl a)) (by simp) k hist).mpr hk

theorem duplexP_fQuery_bind {α : Type} {post : α → List KState → Prop} (x : KState)
    (k : KState → OracleComp Rom2 α) (hist : List KState)
    (hadm : Admissible KState.zero keccakNF hist x) (hk : ∀ y, DuplexP post (k y) (y :: hist)) :
    DuplexP post (fQuery (Msg := List UInt8) (Dg := DigestBytes) x >>= k) hist :=
  (duplexP_query_bind_F x k hist).mpr ⟨hadm, hk⟩

theorem stateToLanes_zero : stateToLanes KState.zero = Vector.replicate 25 0 :=
  LeanVM.RpmVcv.ofRpm_zero

/-- A squeeze permutes an earlier answer with its rate zeroed: an admissible state. -/
theorem admissible_squeezeInput {hist : List KState} {y : KState} (hy : y ∈ hist) :
    Admissible KState.zero keccakNF hist (lanesToState (squeezeInput (stateToLanes y))) := by
  have hk := lanesToState_keep (L := squeezeInput (stateToLanes y)) (y := y) fun i hi ↦ by
    simp only [squeezeInput, Vector.getElem_ofFn, rateLanes, Fin.getElem_fin,
      show ¬ (i : ℕ) < 16 by omega, ↓reduceIte]
  exact Or.inr ⟨y, hy, hk.1, keccakNF_blockTo y _ hk.2⟩

/-- A fresh sponge permutes an admissible state. -/
theorem admissible_newInput (hist : List KState) (iv publicInput : Common.DigestBytes) :
    Admissible KState.zero keccakNF hist (lanesToState (freshSpongeInput iv publicInput)) := by
  have hk := lanesToState_keep (L := freshSpongeInput iv publicInput) (y := KState.zero) fun i
      hi ↦ by
    simp only [freshSpongeInput, Vector.getElem_ofFn, stateToLanes_zero, Vector.getElem_replicate,
      Fin.getElem_fin, show ¬ (i : ℕ) < 4 by omega, show ¬ (i : ℕ) < 8 by omega, ↓reduceIte]
  exact Or.inl ⟨hk.1, keccakNF_blockTo KState.zero _ hk.2⟩

theorem duplexP_pR {hist : List KState} {L : Lanes}
    (hadm : Admissible KState.zero keccakNF hist (lanesToState L)) :
    DuplexP (fun L' hist' ↦ (∃ y ∈ hist', L' = stateToLanes y) ∧ hist ⊆ hist') (pR L) hist := by
  rw [pR, lanePerm, map_eq_bind_pure_comp]
  exact duplexP_fQuery_bind _ _ hist hadm fun y ↦
    duplexP_pure ⟨⟨y, List.mem_cons_self, rfl⟩, List.subset_cons_self _ _⟩

/-- **The challenge's sponge follows the duplex discipline**: its first call permutes a fresh
sponge, a non-final block into the zero state, and the squeeze the seeded answer with its rate
zeroed. -/
theorem duplexP_membershipChallengeR (root : Common.DigestBytes) (hist : List KState) :
    DuplexP (fun _ hist' ↦ hist ⊆ hist') (membershipChallengeMWithHash hR pR root) hist := by
  unfold membershipChallengeMWithHash
  refine duplexP_hR_bind _ _ hist fun iv ↦ ?_
  refine duplexP_bind (duplexP_pR (admissible_newInput hist iv _)) fun _ hist₁ h₁ ↦ ?_
  obtain ⟨⟨y, hy, rfl⟩, hsub₁⟩ := h₁
  refine duplexP_bind (duplexP_pR (admissible_squeezeInput hy)) fun _ hist₂ h₂ ↦ ?_
  exact duplexP_pure fun _ ha ↦ h₂.2 (hsub₁ ha)

end LeanDa
end

@[expose] public section

/-!
## LeanDA's challenges as a duplex

The challenge's sponge (`membershipChallengeMWithHash`, and the draws of both its answers,
`membershipChallengeVecM`) over the direct calls `F` of the two-oracle model is a duplex challenge
derivation in the sense of `Common.SeedDuplex` (`daDuplex`, `2` labels): a root's derivation
starts at the fresh sponge of the label's hash and the root (`first`, `Sponge::new`: lanes `0 … 3`
the hash, `4 … 7` the root's words, the rest zero), label `1` zeroes the rate of the seeded answer
(`next`, the squeeze), and a draw is the challenge of the lanes `0 … 3` of an answer (`out`); the
squeeze's is the deployed challenge. The challenge and the rest of an answer, bytes `24 … 199`,
make the answer: lanes `0 … 2` are the challenge less what lane `3` adds (`daBuild`). The fresh
sponges have the zero capacity, and the squeeze keeps lanes `16 … 24`, the bytes `128 … 199` of
the seeded answer (`cap_first`, `cap_next`), which the duplex
lemma calls the capacity: `72` bytes, so a uniform state has a given capacity with probability
`2^-576` (`daDuplex_cap`). Over `F`, the draws are the duplex's challenges
(`membershipChallengeVecM_eq_chalP`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec Common Common.SeedDuplex
open Common.Duplex (GSpec hP gaP)
open scoped ENNReal

namespace LeanDa

/-! ## Splitting the bytes -/

theorem daSplit_symm_fst (y : KState) :
    (daSplit.symm y).1 = limbsEquiv fun j : Fin 24 ↦ byteAt y j := by
  simp only [daSplit, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_fst]
  congr 1

theorem splitEquiv_fst {m k : ℕ} (f : Fin (m + k) → UInt8) (j : Fin m) :
    (splitEquiv m k f).1 j = f (Fin.castAdd k j) := by
  simp [splitEquiv, Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr]

theorem daSplit_symm_rest (y : KState) (j : Fin 104) :
    (daSplit.symm y).2.1 j = byteAt y (24 + j) := by
  simp only [daSplit, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_snd]
  rw [splitEquiv_fst, splitEquiv_snd]
  rfl

/-! ## The challenge of an answer -/

theorem limbsEquiv_apply (f : Fin 24 → UInt8) :
    limbsEquiv f = LeanVM.Parameters.E.ofLimbs
      (laneBytes.symm (Vector.ofFn fun b : Fin 8 ↦ f (finProdFinEquiv ((0 : Fin 3), b))))
      (laneBytes.symm (Vector.ofFn fun b : Fin 8 ↦ f (finProdFinEquiv ((1 : Fin 3), b))))
      (laneBytes.symm (Vector.ofFn fun b : Fin 8 ↦ f (finProdFinEquiv ((2 : Fin 3), b)))) := rfl

theorem daBuild_symm_fst (y : KState) :
    (daBuild.symm y).1 = (daSplit.symm y).1 + lane3Word (daSplit.symm y).2 := by
  rw [daBuild_symm_apply]

theorem kBytes_ofLane (w : UInt64) : LeanVM.Parameters.K.toBytes (K.ofLane w) =
    LeanVM.Protocol.KeccakHash.wordBytes w :=
  rfl

/-- Lane `a` of a state, read as an element of `K`, from its eight bytes. -/
theorem laneBytes_symm_bytes (y : KState) (a : ℕ) (ha : a < 25) :
    laneBytes.symm (Vector.ofFn fun b : Fin 8 ↦ byteAt y (8 * a + b)) =
      K.ofLane ((stateToLanes y)[a]'ha) := by
  rw [Equiv.symm_apply_eq]
  apply Vector.toList_inj.mp
  rw [laneBytes_toList, kBytes_ofLane]
  refine List.ext_getElem (by simp [LeanVM.Protocol.KeccakHash.wordBytes]) fun b h1 h2 ↦ ?_
  have hb : b < 8 := by simpa using h1
  simp only [Vector.toList_ofFn, List.getElem_ofFn]
  have e := byteAt_stateToLanes y (8 * a + b) (by omega)
  simp only [show (8 * a + b) / 8 = a from by omega, show (8 * a + b) % 8 = b from by omega] at e
  rw [← e, List.getD_eq_getElem _ _ h2]

/-- **The draw an answer carries is the challenge of its lanes `0 … 3`** (`challengeOf`). -/
theorem daBuild_symm_fst_eq (y : KState) : (daBuild.symm y).1 = chalOfState (stateToLanes y) := by
  have key : ∀ a : Fin 3, laneBytes.symm (Vector.ofFn fun b : Fin 8 ↦
      byteAt y (finProdFinEquiv (a, b) : ℕ)) = K.ofLane (stateToLanes y)[(a : ℕ)] := by
    intro a
    rw [← laneBytes_symm_bytes y a (by omega)]
    refine congrArg laneBytes.symm ?_
    apply Vector.ext
    intro b hb
    simp only [Vector.getElem_ofFn, finProdFinEquiv_apply_val]
    congr 1
    ring
  have h3 : restLane3 (daSplit.symm y).2 = K.ofLane (stateToLanes y)[3] := by
    rw [restLane3, ← laneBytes_symm_bytes y 3 (by omega)]
    refine congrArg laneBytes.symm (Vector.ext fun b hb ↦ ?_)
    simp only [Vector.getElem_ofFn, daSplit_symm_rest]
  rw [daBuild_symm_fst, daSplit_symm_fst, limbsEquiv_apply, key 0, key 1, key 2, lane3Word, h3,
    LeanVM.Parameters.E.add_def]
  simp only [add_zero]
  rfl

/-! ## LeanDA's duplex -/

theorem card_bytes (k : ℕ) : Fintype.card (Fin k → UInt8) = 256 ^ k := by
  rw [Fintype.card_fun, card_uInt8, Fintype.card_fin]

/-- **A capacity is hit with probability `2^-576`.** -/
theorem daDuplex_cap (c : DaCp) :
    Pr{let w ← ($ᵗ DaW : ProbComp DaW)}[daDuplex.capW w = c] ≤ (2 ^ 576 : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have hf : (Finset.univ.filter fun w : DaW ↦ daDuplex.capW w = c) =
      (Finset.univ : Finset (Fin 104 → UInt8)) ×ˢ {c} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton]
    exact Iff.rfl
  simp only [hf, Finset.card_product, Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_prod, card_bytes, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h256 : (256 : ℝ≥0∞) ^ 72 = 2 ^ 576 := by
    rw [show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  have ha : (256 : ℝ≥0∞) ^ 104 ≠ 0 := pow_ne_zero _ (by norm_num)
  have ha' : (256 : ℝ≥0∞) ^ 104 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine le_of_eq ?_
  rw [h256, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl ha) (Or.inl ha'),
    mul_comm ((256 : ℝ≥0∞) ^ 104)⁻¹, mul_assoc, ENNReal.inv_mul_cancel ha ha', mul_one]

/-! ## The challenges over `F` are the duplex's -/

theorem daDuplex_out (y : KState) : daDuplex.out y = chalOfState (stateToLanes y) :=
  daBuild_symm_fst_eq y

/-- Over `F`, the squeeze's draws are the duplex's branches. -/
theorem branchDrawsM_eq_branchesP (y₀ : KState) : ∀ js : List (Fin nLabels),
    branchDrawsM pR (stateToLanes y₀) js = branchesP daDuplex y₀ js
  | [] => rfl
  | j :: js => by
    simp only [branchDrawsM, branchesP, pR, lanePerm, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_apply, branchDrawsM_eq_branchesP y₀ js, daDuplex_out]
    rfl

/-- **Over `F`, LeanDA's draws are the duplex's challenges** (`n = nLabels`): the fresh sponge's
answer at `daFirst root iv`, then the squeeze's at `daNext`. -/
theorem membershipChallengeVecM_eq_chalP (root : Common.DigestBytes) :
    membershipChallengeVecM hR pR root = toVec <$> chalP daDuplex root := by
  unfold membershipChallengeVecM chalP
  generalize Common.SeedDuplex.branchIdx nLabels = js
  simp only [pR, lanePerm, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  refine bind_congr fun iv ↦ bind_congr fun y₀ ↦ ?_
  rw [branchDrawsM_eq_branchesP]
  refine bind_congr fun zs ↦ ?_
  rw [daDuplex_out]
  rfl

end LeanDa
end

@[expose] public section

/-!
## The verifier's oracle programs through simulations and relabelings

The verifier's oracle programs are written for any monad, so they commute with a monad morphism
such as a simulation (`membershipChallengeM_natural`, `walkM_natural`,
`verifyCellM_natural`, `merkleRootM_natural`, `commitCellsM_natural`). Read on byte states
(`Common.relabel`), they are the same programs (`relabel_hK`, `relabel_pK`, `relabel_commitCellsM`,
`relabel_verifyCellM`, `relabel_membershipChallengeM`), and in the two-oracle form of
`Common.rpmGame2` the verifier's calls of the permutation are direct calls `F` (`toK`), which
`Common.toOne` turns back into `π` queries (`toOne_rpmGame2`, `isWeightBound_toOne_iff`): the form
of the two-oracle transfer (`Common.keccak256_transfer2`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec Common PqDas

namespace LeanDa

/-! ## Oracle programs through a monad morphism -/

section Natural

variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : List UInt8 → m Common.DigestBytes) (P : Lanes → m Lanes)

include hpure hbind

/-- **The challenge's sponge through a monad morphism.** -/
theorem membershipChallengeM_natural (root : Common.DigestBytes) :
    φ (membershipChallengeMWithHash H P root) =
      membershipChallengeMWithHash (fun a ↦ φ (H a)) (fun L ↦ φ (P L)) root := by
  simp only [membershipChallengeMWithHash, hbind, hpure]

theorem walkM_natural (idx : ℕ) (node : Common.DigestBytes) (path : List Common.DigestBytes) :
    φ (walkMWithHash H idx node path) = walkMWithHash (fun a ↦ φ (H a)) idx node path := by
  induction path generalizing idx node with
  | nil => exact hpure _
  | cons s rest ih =>
    simp only [walkMWithHash, hbind, ih]

theorem verifyCellM_natural (r : ℕ) (com : Common.DigestBytes) (p : Fin (r * 128)) (x : Cell)
    (τ : ByteOpening) :
    φ (verifyCellMWithHash H r com p x τ) = verifyCellMWithHash (fun a ↦ φ (H a)) r com p x τ := by
  simp only [verifyCellMWithHash, hbind, hpure, walkM_natural φ hpure hbind]

theorem merkleRootM_natural (d : ℕ) : ∀ f : ℕ → m Common.DigestBytes,
    φ (merkleRootMWithHash H d f) = merkleRootMWithHash (fun a ↦ φ (H a)) d fun i ↦ φ (f i) := by
  induction d with
  | zero => intro f; rfl
  | succ d ih =>
    intro f
    simp only [merkleRootMWithHash, ih]
    congr 1
    funext i
    simp only [upMWithHash, hbind]

/-- **The commitment through a monad morphism.** -/
theorem commitCellsM_natural {r : ℕ} (c : Fin (r * 128) → Cell) :
    φ (commitCellsMWithHash H c) = commitCellsMWithHash (fun a ↦ φ (H a)) c := by
  have hb : (fun i ↦ φ (blobRootMWithHash H c i)) = blobRootMWithHash (fun a ↦ φ (H a)) c := by
    funext i
    simp only [blobRootMWithHash, merkleRootM_natural φ hpure hbind, cellLeavesMWithHash]
    rfl
  simp only [commitCellsMWithHash, hbind, merkleRootM_natural φ hpure hbind, hb]

end Natural

/-! ## Direct calls as `π` queries -/

/-- The verifier's oracles as those of the games on byte states: `F` a `π` query. -/
abbrev toK : QueryImpl Rom2 (OracleComp KSpecB) :=
  toOne (E := KRest) (C := KCap) ∘ₛ hfEmbed (Msg := List UInt8)

theorem toK_hR (a : List UInt8) : simulateQ toK (hR a) = hKB a := by
  simp [toK, hR, hQuery, hq]
  rfl

theorem toK_pR (L : Lanes) : simulateQ toK (pR L) = pKB L := by
  simp [toK, pR, pKB, lanePerm, fQuery, hq]
  rfl

theorem toK_membershipChallengeM (root : Common.DigestBytes) :
    simulateQ toK (membershipChallengeMWithHash hR pR root) =
      membershipChallengeMWithHash hKB pKB root := by
  rw [membershipChallengeM_natural (fun x ↦ simulateQ toK x) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [toK_hR, toK_pR]

theorem toK_commitCellsM {r : ℕ} (c : Fin (r * 128) → Cell) :
    simulateQ toK (commitCellsMWithHash hR c) = commitCellsMWithHash hKB c := by
  rw [commitCellsM_natural (fun x ↦ simulateQ toK x) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [toK_hR]

theorem toOne_advEmbed {α : Type} (X : OracleComp KSpecB α) :
    simulateQ (toOne (E := KRest) (C := KCap) ∘ₛ advEmbed (Msg := List UInt8)) X = X := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_query_bind]
    simp only [ih]
    rcases t with n | a | q <;> rfl

/-- **A two-oracle game through `toOne`**: the honest part, the adversary as it is, and the
verifier's part through `toK`. -/
theorem toOne_rpmGame2 {β γ δ : Type} (p : ProbComp β) (A : β → OracleComp KSpecB γ)
    (post : β → γ → OracleComp Rom2 δ) :
    simulateQ (toOne (E := KRest) (C := KCap)) (rpmGame2 (liftM p) A post) =
      (liftM p : OracleComp KSpecB β) >>= fun x ↦ A x >>= fun a ↦ simulateQ toK (post x a) := by
  simp only [rpmGame2, simulateQ_bind, ← QueryImpl.simulateQ_compose, toOne_advEmbed]
  rw [simulateQ_liftM_of_coins _ (fun n ↦ rfl)]

/-! ## The games -/

/-- **The cost of a game through `toOne`** is its cost in the two-oracle form: each query is
renamed to one of the same cost. -/
theorem isWeightBound_toOne_iff {α : Type} (D : OracleComp (dSpec2 (List UInt8) DigestBytes KState) α)
    (q : ℕ) :
    QueryCostAtMost (simulateQ (toOne (E := KRest) (C := KCap)) D) permCallsB q ↔
      QueryCostAtMost D permCalls2 q := by
  induction D using OracleComp.inductionOn generalizing q with
  | pure a => exact Iff.rfl
  | query_bind t k ih =>
    rw [simulateQ_query_bind, isWeightBound_query_bind_iff]
    rcases t with n | a | x | x
    · change QueryCostAtMost (liftM (KSpecB.query (.inl n)) >>= fun u ↦ simulateQ toOne (k u))
        permCallsB q ↔ _
      simp only [isWeightBound_query_bind_iff, permCallsB, permCalls2, ih]
      exact Iff.rfl
    · change QueryCostAtMost (liftM (KSpecB.query (.inr (.inl a))) >>= fun u ↦ simulateQ toOne (k u))
        permCallsB q ↔ _
      simp only [isWeightBound_query_bind_iff, permCallsB, permCalls2, ih]
      exact Iff.rfl
    · change QueryCostAtMost (liftM (KSpecB.query (.inr (.inr x))) >>= fun u ↦ simulateQ toOne (k u))
        permCallsB q ↔ _
      simp only [isWeightBound_query_bind_iff, permCallsB, permCalls2, ih]
      exact Iff.rfl
    · change QueryCostAtMost
        (liftM (KSpecB.query (.inr (.inr (.forward x)))) >>= fun u ↦ simulateQ toOne (k u))
          permCallsB q ↔ _
      simp only [isWeightBound_query_bind_iff, permCallsB, permCalls2, ih]
      exact Iff.rfl

section Games

variable (r : ℕ) {Crs Proof : Type}

/-! ### The statement's oracles, read on byte states -/

theorem relabel_hK (a : List UInt8) : simulateQ relabel (hK a) = hKB a := by
  simp [hK, hKB, relabel]

theorem relabel_pK (x : Lanes) : simulateQ relabel (pK x) = pKB x := by
  simp [pK, pKB, relabel, lanePerm, lanesToState, LeanVM.RpmVcv.mapQ]
  rfl

theorem relabel_commitCellsM (c : Fin (r * 128) → Cell) :
    simulateQ relabel (commitCellsMWithHash hK c) = commitCellsMWithHash hKB c := by
  rw [commitCellsM_natural (fun x ↦ simulateQ relabel x) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [relabel_hK]

theorem relabel_verifyCellM (com : Common.DigestBytes) (p : Fin (r * 128)) (x : Cell) (τ : ByteOpening) :
    simulateQ relabel (verifyCellMWithHash hK r com p x τ) = verifyCellMWithHash hKB r com p x τ := by
  rw [verifyCellM_natural (fun x ↦ simulateQ relabel x) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [relabel_hK]

theorem relabel_membershipChallengeM (root : Common.DigestBytes) :
    simulateQ relabel (membershipChallengeMWithHash hK pK root) = membershipChallengeMWithHash hKB pKB root := by
  rw [membershipChallengeM_natural (fun x ↦ simulateQ relabel x) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [relabel_hK, relabel_pK]

end Games

end LeanDa
end

@[expose] public section

/-!
## Hashing in the two-oracle random-oracle model

With Keccak-f[1600] idealized as a uniformly random permutation `π` (`Common`), LeanDA's hash `H` is
Keccak-256, the sponge over `π`, and its membership challenges are the deployed duplex over `π`.
The verifier's permutation calls in the challenges' duplex follow the duplex discipline, so the
two-oracle transfer (`keccak256_transfer2`) moves a game to the two-oracle random-oracle model (`H`
a random oracle, `F` an independent random function) within `Q² / 2^508` for `Q` permutation
calls. Here is that model's hashing: the climbs' cached inputs (`walkInputs`, `hashInputs_eq`),
their collisions (`findCollision_mem`, `HCollision`), and the probability of a collision of `H`
among the cached answers, at most `Q² / 2^256` (`prob_hCollision_le`), position binding's bound
(`LeanDa.PositionBinding`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec Common PqDas MeasureTheory
open scoped ENNReal

namespace LeanDa

/-! ## Hashing in the two-oracle random-oracle model -/

/-- The cache of the two-oracle random oracle. -/
abbrev Cache2 := (hfSpec (List UInt8) DigestBytes KState).QueryCache

/-- The hash function a cache gives: its cached answers, `default` elsewhere. -/
def hOf (c : Cache2) (a : List UInt8) : Common.DigestBytes := (c (.inl a)).getD default

theorem hOf_of_le {c c' : Cache2} (h : c ≤ c') {a : List UInt8} {d : Common.DigestBytes}
    (ha : c (.inl a) = some d) : hOf c' a = d := by
  simp [hOf, h ha]

/-- An `H` query caches its answer. -/
theorem mem_support_run_hR (a : List UInt8) (c : Cache2) {z : Common.DigestBytes × Cache2}
    (hz : z ∈ support ((simulateQ (hfSpec (List UInt8) DigestBytes KState).romImpl (hR a)).run c)) :
    c ≤ z.2 ∧ z.2 (.inl a) = some z.1 := by
  rw [hR, hQuery, run_hq] at hz
  exact le_of_mem_support_roStep _ c hz

/-- The inputs a climb hashes. -/
def walkInputs (H : List UInt8 → Common.DigestBytes) : ℕ → Common.DigestBytes → List Common.DigestBytes → List (List UInt8)
  | _, _, [] => []
  | idx, node, s :: rest =>
    (if idx % 2 = 0 then pairBytes node s else pairBytes s node) ::
      walkInputs H (idx / 2) (H (if idx % 2 = 0 then pairBytes node s else pairBytes s node)) rest

theorem walk_cons (H : List UInt8 → Common.DigestBytes) (idx : ℕ) (node s : Common.DigestBytes) (rest : List Common.DigestBytes) :
    walk H idx node (s :: rest) =
      walk H (idx / 2) (H (if idx % 2 = 0 then pairBytes node s else pairBytes s node)) rest := by
  rw [walk, apply_ite H]

/-- The inputs of an opening's climb are the cell's bytes and the climb's. -/
theorem hashInputs_eq (H : List UInt8 → Common.DigestBytes) (idx : ℕ) (a : List UInt8)
    (path : List Common.DigestBytes) :
    hashInputs H idx a path = a :: walkInputs H idx (H a) path := by
  induction path generalizing idx a with
  | nil => rfl
  | cons s rest ih =>
    rw [hashInputs, ih, walkInputs]

/-- **A climb's run**: the cache grows, and in every later cache the climb's result and inputs
are those of the cache's hash function, its inputs cached. -/
theorem run_walkM (idx : ℕ) (node : Common.DigestBytes) (path : List Common.DigestBytes) (c : Cache2)
    {z : Common.DigestBytes × Cache2}
    (hz : z ∈ support ((simulateQ (hfSpec (List UInt8) DigestBytes KState).romImpl
      (walkMWithHash hR idx node path)).run c)) :
    c ≤ z.2 ∧ ∀ c', z.2 ≤ c' → z.1 = walk (hOf c') idx node path ∧
      ∀ a ∈ walkInputs (hOf c') idx node path, c' (.inl a) ≠ none := by
  induction path generalizing idx node c with
  | nil =>
    simp only [walkMWithHash, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨le_rfl, fun c' _ ↦ ⟨rfl, by simp [walkInputs]⟩⟩
  | cons s rest ih =>
    simp only [walkMWithHash, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨hcw, hwa⟩ := mem_support_run_hR _ c hw
    obtain ⟨hwz, hrest⟩ := ih (idx / 2) w.1 w.2 hz
    refine ⟨hcw.trans hwz, fun c' hc' ↦ ?_⟩
    have hval := hOf_of_le (hwz.trans hc') hwa
    obtain ⟨h1, h2⟩ := hrest c' hc'
    refine ⟨?_, ?_⟩
    · rw [walk_cons, hval]; exact h1
    · intro a ha
      rw [walkInputs, hval] at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [(hwz.trans hc') hwa]; simp
      · exact h2 a ha

/-- **An opening's verification run**: the cache grows, and in every later cache the result is
`verifyCell` of the cache's hash function, the opening's hash inputs cached. -/
theorem run_verifyCellM (r : ℕ) (com : Common.DigestBytes) (p : Fin (r * 128)) (x : Cell) (τ : ByteOpening)
    (c : Cache2) {z : Bool × Cache2}
    (hz : z ∈ support ((simulateQ (hfSpec (List UInt8) DigestBytes KState).romImpl
      (verifyCellMWithHash hR r com p x τ)).run c)) :
    c ≤ z.2 ∧ ∀ c', z.2 ≤ c' → z.1 = verifyCell (hOf c') r com p x τ ∧
      ∀ a ∈ hashInputs (hOf c') p (cellBytes x) (τ.path ++ [countBytes r]), c' (.inl a) ≠ none := by
  simp only [verifyCellMWithHash, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hz
  obtain ⟨hc1, hd⟩ := mem_support_run_hR _ c hw₁
  obtain ⟨hc2, hwalk⟩ := run_walkM _ _ _ _ hw₂
  refine ⟨hc1.trans hc2, fun c' hc' ↦ ?_⟩
  obtain ⟨hw, hin⟩ := hwalk c' hc'
  have hval1 := hOf_of_le (hc2.trans hc') hd
  refine ⟨?_, ?_⟩
  · simp only [verifyCell, cellDigestWithHash, hval1, ← hw]
  · intro a ha
    rw [hashInputs_eq, hval1] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [(hc2.trans hc') hd]; simp
    · exact hin a ha

/-- `findCollision` returns inputs of its two lists, unless it returns two equal ones. -/
theorem findCollision_mem (H : List UInt8 → Common.DigestBytes) (l₁ l₂ : List (List UInt8))
    (h : (findCollision H l₁ l₂).1 ≠ (findCollision H l₁ l₂).2) :
    (findCollision H l₁ l₂).1 ∈ l₁ ∧ (findCollision H l₁ l₂).2 ∈ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp [findCollision] at h
  | cons a as ih =>
    cases l₂ with
    | nil => simp [findCollision] at h
    | cons b bs =>
      simp only [findCollision] at h ⊢
      split_ifs at h ⊢ with hab
      · simp
      · obtain ⟨h1, h2⟩ := ih bs h
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- A collision of `H` in a cache: two different inputs with the same cached answer. -/
def HCollision (c : Cache2) : Prop :=
  ∃ a b, a ≠ b ∧ c (.inl a) ≠ none ∧ c (.inl a) = c (.inl b)

/-! ## The games -/

theorem permCalls2_eq :
    permCalls2 = queryCost2 (Dg := DigestBytes) (St := KState) keccakPadding := by
  funext t
  rcases t with n | m | q
  · rfl
  · exact (keccakPad_length m).symm
  · rfl

section Games

variable (r : ℕ) {Crs Proof : Type}

/-- A cached answer is the cache's hash. -/
theorem cache_eq_hOf {c : Cache2} {a : List UInt8} (h : c (.inl a) ≠ none) :
    c (.inl a) = some (hOf c a) := by
  rcases hc : c (.inl a) with _ | d
  · exact absurd hc h
  · simp [hOf, hc]

/-! ### The duplex discipline of the verifier -/

theorem duplexP_walkM (idx : ℕ) (node : Common.DigestBytes) (path : List Common.DigestBytes) (hist : List KState) :
    DuplexP (fun _ _ ↦ True) (walkMWithHash hR idx node path) hist := by
  induction path generalizing idx node with
  | nil => exact duplexP_pure trivial
  | cons s rest ih => exact duplexP_hR_bind _ _ hist fun d ↦ ih _ _

theorem duplexP_verifyCellM (com : Common.DigestBytes) (p : Fin (r * 128)) (x : Cell) (τ :
    ByteOpening)
    (hist : List KState) : DuplexP (fun _ _ ↦ True) (verifyCellMWithHash hR r com p x τ) hist :=
  duplexP_hR_bind _ _ hist fun _ ↦ duplexP_bind (duplexP_walkM _ _ _ hist) fun _ _ _ ↦
    duplexP_pure trivial

end Games

/-! ## Hash calls in the two-oracle model -/

/-- Calls of `H` in the two-oracle random-oracle model, one each. -/
def hCalls : Rom2.Domain → ℕ
  | .inr (.inl _) => 1
  | _ => 0

/-- **Each step of the shadow world weighs at most its query's cost**, in a weight that charges
nothing for coins and at most one for a call of `H` or of `F`. -/
theorem isWeightBound_shadowImpl_of (w : Rom2.Domain → ℕ) (hu : ∀ n, w (.inl n) = 0)
    (hH : ∀ a, w (.inr (.inl a)) ≤ 1) (hF : ∀ x, w (.inr (.inr x)) ≤ 1)
    (t : (dSpec2 (List UInt8) DigestBytes KState).Domain) (s : SimState DigestBytes KRest KCap) :
    QueryCostAtMost ((shadowImpl keccakPadding t).run s) w
      (queryCost2 (Dg := DigestBytes) keccakPadding t) := by
  have hu' : ∀ {β : Type} (p : ProbComp β), QueryCostAtMost (liftM p : OracleComp Rom2 β) w 0 :=
    fun p ↦ isWeightBound_liftM_probComp w hu p
  have hF' : ∀ x : KState, QueryCostAtMost (fQuery (Msg := List UInt8) (Dg := DigestBytes) x) w 1 :=
    fun x ↦ (isWeightBound_query w (.inr (.inr x))).mono (hF x)
  have hH' : ∀ a : List UInt8, QueryCostAtMost (hR a) w 1 :=
    fun a ↦ (isWeightBound_query w (.inr (.inl a))).mono (hH a)
  rcases t with n | m | q | x
  · simp only [shadowImpl, StateT.run_monadLift, monadLift_self]
    exact (hu' _).bind fun _ ↦ isWeightBound_pure _ _ 0
  · simp only [shadowImpl, StateT.run_monadLift, monadLift_self]
    refine ((hH' m).bind fun _ ↦ isWeightBound_pure _ _ 0).mono ?_
    simp only [queryCost2]
    exact List.length_pos_iff.mpr (keccakPadding.pad_ne_nil m)
  · cases q with
    | forward x =>
      simp only [shadowImpl, simulator2, StateT.run_mk]
      split
      · trivial
      · split
        · refine (QueryCostAtMost.bind (b := 0) ?_ fun _ ↦ isWeightBound_pure _ _ 0)
          unfold rootedAnswer2
          split
          · exact ((hH' _).bind fun _ ↦ (hu' _).bind fun _ ↦ isWeightBound_pure _ _ 0)
          · exact hF' _
        · exact (hF' _).bind fun _ ↦ isWeightBound_pure _ _ 0
    | inverse y =>
      simp only [shadowImpl, simulator2, StateT.run_mk]
      split
      · trivial
      · exact ((hu' _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (Nat.zero_le _)
  · simp only [shadowImpl, StateT.run_mk]
    exact (hF' _).bind fun _ ↦ isWeightBound_pure _ _ 0

/-- **Each step of the shadow world makes at most one `H` call**, none for a coin or a direct
call. -/
theorem isWeightBound_shadowImpl (t : (dSpec2 (List UInt8) DigestBytes KState).Domain)
    (s : SimState DigestBytes KRest KCap) :
    QueryCostAtMost ((shadowImpl keccakPadding t).run s) hCalls
      (queryCost2 (Dg := DigestBytes) keccakPadding t) :=
  isWeightBound_shadowImpl_of hCalls (fun _ ↦ rfl) (fun _ ↦ le_rfl) (fun _ ↦ Nat.zero_le _) t s

/-! ## Collisions of `H` in the two-oracle model -/

/-- The inputs of `H` a cache holds. -/
def hDom (c : Cache2) : Set (List UInt8) := {a | c (.inl a) ≠ none}

theorem card_digest : Fintype.card Common.DigestBytes = 2 ^ 256 := by
  rw [card_vector_uInt8]; norm_num

/-- The caches of one step of the two-oracle random oracle. -/
theorem romImpl2_step (t : Rom2.Domain) (c : Cache2) {z} (hz : z ∈ support
    (((hfSpec (List UInt8) DigestBytes KState).romImpl t).run c)) :
    z.2 = c ∨ (∃ x u, z.2 = c.cacheQuery (.inr x) u) ∨
      (∃ a u, t = .inr (.inl a) ∧ c (.inl a) = none ∧ z.2 = c.cacheQuery (.inl a) u) := by
  rcases romImpl_step t c hz with h | ⟨s, u, rfl, hs, h⟩
  · exact Or.inl h
  · rcases s with a | x
    · exact Or.inr (Or.inr ⟨a, u, rfl, hs, h⟩)
    · exact Or.inr (Or.inl ⟨x, u, h⟩)

theorem cacheQuery_inr_inl (c : Cache2) (x : KState) (u : KState) (a : List UInt8) :
    (c.cacheQuery (.inr x) u) (.inl a) = c (.inl a) :=
  QueryCache.cacheQuery_of_ne _ _ (by simp)

theorem cacheQuery_inl_inl (c : Cache2) (a b : List UInt8) (u : Common.DigestBytes) :
    (c.cacheQuery (.inl a) u) (.inl b) = if b = a then some u else c (.inl b) := by
  by_cases h : b = a
  · subst h; simp
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using h)]
    simp [h]

/-- **The birthday bound for `H`**: a computation making at most `Q` calls of `H` in the
two-oracle random-oracle model ends with a collision of `H` in its cache with probability at most
`Q · Q / 2^256`. -/
theorem prob_hCollision_le {α : Type} (X : OracleComp Rom2 α) (Q : ℕ)
    (hX : QueryCostAtMost X hCalls Q) :
    Pr{let z ← (simulateQ (hfSpec (List UInt8) DigestBytes KState).romImpl X).run ∅}[HCollision z.2] ≤
      Q * ((Q : ℝ≥0∞) / 2 ^ 256) := by
  classical
  have h := prEvent_run_bad_le (hfSpec (List UInt8) DigestBytes KState).romImpl HCollision
    (fun c ↦ (hDom c).Finite) hCalls (fun c ↦ (hDom c).ncard) Q ((Q : ℝ≥0∞) / 2 ^ 256)
    ?_ ?_ ?_ X Q hX ∅ (by simp [hDom]) (by simp [hDom])
  · refine h.trans (le_of_eq ?_)
    have : ¬ HCollision (∅ : Cache2) := fun ⟨a, _, _, ha, _⟩ ↦ ha rfl
    simp [this]
  · -- the cache's inputs of `H` stay finite
    intro t c hc z hz
    rcases romImpl2_step t c hz with h | ⟨x, u, h⟩ | ⟨a, u, -, -, h⟩
    · rw [h]; exact hc
    · rw [h]; simpa [hDom, cacheQuery_inr_inl] using hc
    · rw [h]
      refine (hc.insert a).subset fun b hb ↦ ?_
      simp only [hDom, Set.mem_ofPred_eq, cacheQuery_inl_inl] at hb
      by_cases hba : b = a
      · exact Or.inl hba
      · exact Or.inr (by simpa [hDom, hba] using hb)
  · -- one step adds at most one input of `H`, and only an `H` call adds one
    intro t c _ z hz
    rcases romImpl2_step t c hz with h | ⟨x, u, h⟩ | ⟨a, u, rfl, -, h⟩
    · rw [h]; omega
    · rw [h]; simp [hDom]
    · rw [h]
      have : hDom (c.cacheQuery (.inl a) u) = insert a (hDom c) := by
        ext b
        by_cases hba : b = a
        · subst hba; simp [hDom]
        · simp [hDom, cacheQuery_inl_inl, hba]
      rw [this]
      exact (Set.ncard_insert_le a _).trans (by simp [hCalls])
  · -- a fresh `H` answer collides with one of the cached ones with probability at most `Q / 2^256`
    intro t c hc hbad hN
    have hkeep : ∀ c' : Cache2, (∀ b, c' (.inl b) = c (.inl b)) → ¬ HCollision c' := by
      rintro c' hc' ⟨a, b, hab, ha, he⟩
      exact hbad ⟨a, b, hab, by rwa [← hc'], by rwa [← hc', ← hc']⟩
    rcases t with n | a | x
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ↦ ?_) zero_le
      rcases romImpl2_step _ c hz with h | ⟨x, u, h⟩ | ⟨a, u, h, -, -⟩
      · exact hkeep _ fun b ↦ by rw [h]
      · exact hkeep _ fun b ↦ by rw [h, cacheQuery_inr_inl]
      · cases h
    · rw [romImpl_inr_run]
      rcases h : c (.inl a) with _ | v
      · rw [roStep_of_none h, bind_pure_comp, prEvent_map]
        let V : Finset Common.DigestBytes := hc.toFinset.image (hOf c)
        have hmem : ∀ u : Common.DigestBytes, HCollision (c.cacheQuery (.inl a) u) → u ∈ V := by
          rintro u ⟨a₁, b₁, hne, h₁, he⟩
          simp only [cacheQuery_inl_inl] at h₁ he
          by_cases ha₁ : a₁ = a
          · subst ha₁
            have hb₁ : b₁ ≠ a₁ := Ne.symm hne
            simp only [hb₁, ↓reduceIte] at he
            refine Finset.mem_image.mpr ⟨b₁, hc.mem_toFinset.mpr (by simp [hDom, ← he]), ?_⟩
            simp [hOf, ← he]
          · by_cases hb₁ : b₁ = a
            · subst hb₁
              simp only [ha₁, ↓reduceIte] at he h₁
              refine Finset.mem_image.mpr ⟨a₁, hc.mem_toFinset.mpr (by simp [hDom, he]), ?_⟩
              simp [hOf, he]
            · simp only [ha₁, hb₁, ↓reduceIte] at h₁ he
              exact absurd ⟨a₁, b₁, hne, h₁, he⟩ hbad
        have hV : (V.card : ℝ≥0∞) ≤ Q := by
          have h1 : V.card ≤ hc.toFinset.card := Finset.card_image_le
          rw [← Set.ncard_eq_toFinset_card _ hc] at h1
          have h2 : (hDom c).ncard + 1 ≤ Q := by simpa [hCalls] using hN
          exact_mod_cast (h1.trans (by omega))
        calc Pr{let x ← ($ᵗ Common.DigestBytes : ProbComp Common.DigestBytes)}[HCollision (c.cacheQuery (.inl a) x)]
            ≤ Pr{let x ← ($ᵗ Common.DigestBytes : ProbComp Common.DigestBytes)}[x ∈ V] :=
              prEvent_mono _ _ _ fun u hu ↦ hmem u hu
          _ = V.card / 2 ^ 256 := by
              rw [SampleableType.prEvent_uniformSample, card_digest, Finset.filter_mem_eq_inter,
                Finset.univ_inter]
              norm_num
          _ ≤ hCalls (.inr (.inl a)) * ((Q : ℝ≥0∞) / 2 ^ 256) := by
              simp only [hCalls, Nat.cast_one, one_mul]
              gcongr
      · rw [roStep_of_some h]
        simp only [prEvent_pure]
        simp [hbad]
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ↦ ?_) zero_le
      rcases romImpl2_step _ c hz with h | ⟨x, u, h⟩ | ⟨a, u, h, -, -⟩
      · exact hkeep _ fun b ↦ by rw [h]
      · exact hkeep _ fun b ↦ by rw [h, cacheQuery_inr_inl]
      · cases h

end LeanDa
end

@[expose] public section

/-!
## The simulated world: the root's challenges and the adversary's calls

Helpers of the straight-line argument's simulated world (`LeanDa.StraightBound`): `H` among coins
(`hH`), the root's challenges computed once by the duplex (`chalR`), the calls of `F` and of `H`
the simulated adversary makes (`isWeightBound_shadowImpl_f`, `isWeightBound_advS2`,
`isWeightBound_advS2_h`, `isWeightBound_simImpl_h`), and the probability of `true` (`prT`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec Common Common.SeedDuplex PqDas
open Common.Duplex (GSpec hP gaP)
open scoped ENNReal

namespace LeanDa

/-! ## The verification with `H` alone -/

/-- `H` among coins and `H`. -/
abbrev hH (a : List UInt8) : OracleComp (unifSpec + roSpec (List UInt8) DigestBytes) Common.DigestBytes :=
  liftM ((unifSpec + roSpec (List UInt8) DigestBytes).query (.inr a))

section Post

variable (r : ℕ) {Crs Proof : Type}

theorem simulateQ_embH_hH (a : List UInt8) :
    simulateQ (embH (Msg := List UInt8) (Dg := DigestBytes) (St := KState)) (hH a) = hR a := by
  rw [hH, simulateQ_spec_query]
  rfl

/-- The challenges of the root, the duplex's. -/
noncomputable abbrev chalR (root : Common.DigestBytes) : OracleComp Rom2 (List Draw) := chalP daDuplex root

end Post

/-! ## Calls of `F` -/

/-- **Each step of the shadow world makes at most one call of `F`**, and only for a query of `π`
or a direct call. -/
theorem isWeightBound_shadowImpl_f (t : (dSpec2 (List UInt8) DigestBytes KState).Domain)
    (s : SimState DigestBytes KRest KCap) :
    QueryCostAtMost ((shadowImpl keccakPadding t).run s)
      (fCalls (Msg := List UInt8) (Dg := DigestBytes) (St := KState))
      (queryCost2 (Dg := DigestBytes) keccakPadding t) :=
  isWeightBound_shadowImpl_of _ (fun _ ↦ rfl) (fun _ ↦ Nat.zero_le _) (fun _ ↦ le_rfl) t s

section Calls

variable (r : ℕ) {Crs Proof : Type} {rel : Unit × Common.DigestBytes × MembershipChallenge → (Fin (r * 128) → Cell) → Bool}
  (ps : Nark (Unit × Common.DigestBytes × MembershipChallenge) (Fin (r * 128) → Cell) Crs
      Proof rel)

/-- **The simulated adversary weighs at most `Q`** in a weight `w` that each step of the shadow
world keeps within its query's cost, for every crs the setup can output, when the RPM game makes
at most `Q` permutation calls. -/
theorem isWeightBound_advS2_of (w : Rom2.Domain → ℕ)
    (hw : ∀ t s, QueryCostAtMost ((shadowImpl keccakPadding t).run s) w
      (queryCost2 (Dg := DigestBytes) keccakPadding t))
    (A : CodeBindingAdvB r Crs Proof) (Q : ℕ)
    (hQ : QueryCostAtMost (codeBindingGame2 r ps A) permCalls2 Q) (crs : Crs)
    (hcrs : crs ∈ support ps.setup) :
    QueryCostAtMost (advS2 keccakPadding KState.zero (A ((), crs))) w Q := by
  rw [permCalls2_eq] at hQ
  have hX : QueryCostAtMost (simulateQ (hInF (E := KRest) (C := KCap)) (liftM ps.setup) >>= fun x ↦
      advS2 keccakPadding KState.zero (A ((), x)) >>= fun a ↦ codeBindingPost r ps x a) w Q := by
    rw [← shadow_rpmGame2, StateT.run'_eq]
    exact isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _ hw hQ _)
  rw [simulateQ_liftM_of_coins _ (fun _ ↦ rfl)] at hX
  have hmem : crs ∈ support (liftM ps.setup : OracleComp Rom2 Crs) := by
    change crs ∈ support (OracleComp.liftComp ps.setup _)
    rwa [OracleComp.support_liftComp]
  exact (hX.of_bind_mem_support hmem).of_bind

/-- **The simulated adversary calls `F` at most `Q` times.** -/
theorem isWeightBound_advS2 (A : CodeBindingAdvB r Crs Proof) (Q : ℕ)
    (hQ : QueryCostAtMost (codeBindingGame2 r ps A) permCalls2 Q) (crs : Crs)
    (hcrs : crs ∈ support ps.setup) :
    QueryCostAtMost (advS2 keccakPadding KState.zero (A ((), crs)))
      (fCalls (Msg := List UInt8) (Dg := DigestBytes) (St := KState)) Q :=
  isWeightBound_advS2_of r ps _ isWeightBound_shadowImpl_f A Q hQ crs hcrs

/-! ## Calls of `H` -/

/-- Calls of `H` in the simulated world. -/
def hCallsG : (unifSpec + GSpec (List UInt8) DigestBytes Common.DigestBytes Draw nLabels).Domain → ℕ
  | .inr (.inl _) => 1
  | _ => 0

/-- **The simulated adversary calls `H` at most `Q` times.** -/
theorem isWeightBound_advS2_h (A : CodeBindingAdvB r Crs Proof) (Q : ℕ)
    (hQ : QueryCostAtMost (codeBindingGame2 r ps A) permCalls2 Q) (crs : Crs)
    (hcrs : crs ∈ support ps.setup) :
    QueryCostAtMost (advS2 keccakPadding KState.zero (A ((), crs))) hCalls Q :=
  isWeightBound_advS2_of r ps _ isWeightBound_shadowImpl A Q hQ crs hcrs

theorem isWeightBound_simImpl_h (t : Rom2.Domain) (s : SimSt Common.DigestBytes KState Common.DigestBytes nLabels) :
    QueryCostAtMost ((simImpl daDuplex hP gaP t).run s) hCallsG (hCalls t) := by
  have hu : ∀ {β : Type} (p : ProbComp β),
      QueryCostAtMost (liftM p : OracleComp (unifSpec + GSpec (List UInt8) DigestBytes Common.DigestBytes Draw nLabels) β)
        hCallsG 0 :=
    fun p ↦ isWeightBound_liftM_probComp hCallsG (fun _ ↦ rfl) p
  rcases t with k | m | x
  · simp only [simImpl, StateT.run_monadLift, monadLift_self]
    exact (hu _).bind fun _ ↦ isWeightBound_pure _ _ 0
  · simp only [simImpl, StateT.run_mk]
    exact ((isWeightBound_query hCallsG (.inr (.inl m))).bind fun _ ↦ isWeightBound_pure _ _ 0)
  · simp only [simImpl, StateT.run_mk]
    split
    · trivial
    · refine (QueryCostAtMost.bind (b := 0) ?_ fun _ ↦ isWeightBound_pure _ _ 0)
      unfold freshAns
      split
      · split
        · exact (isWeightBound_map _ (hu _)).mono (Nat.zero_le _)
        · exact ((isWeightBound_query hCallsG (.inr (.inr _))).bind fun _ ↦
            (hu _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (Nat.zero_le _)
      · exact (isWeightBound_map _ (hu _)).mono (Nat.zero_le _)

end Calls

/-- The probability that a computation returns `true`. -/
noncomputable abbrev prT (x : ProbComp Bool) : ℝ≥0∞ := Pr{let b ← x}[b = true]

end LeanDa
end
