module

public import LeanDa.ReedSolomon
public import PqDas.Defs
public import LeanDa.WithHash
public import Statement.Field
public import Statement.LeanDa
public import LeanDa.Scheme
public import LeanDa.Commitment
public import Common.Rerun
public import Common.Linear
public import EthLib.Cryptography.Proofs.Sponge.Duplex.Seeded.Bound
public import EthLib.Cryptography.Proofs.Sponge.Duplex.Rules
public import EthLib.Cryptography.Proofs.Hash.Keccak.Duplex
public import EthLib.Cryptography.Proofs.Hash.Keccak.Unfold
import all Init.Data.Array.Basic

open EthLib.Cryptography.Hash.Keccak (State keccakF)


-- LeanDa/Membership.lean
section

/-!
# The membership test

Proposition prop:rs-membership of `doc/leanvm/body/d-novel-basis.tex` for the crate's code, with
one challenge (`verifier/src/da.rs`). The dual codeword of challenges
`z_0 … z_12` is the encoding of the tensor `⊗_j (1, z_j)` (`dual_eq_sum`); the deployed one takes
`z_j = z^(2^j)` (`dualCodewordAt_eq`), whose tensor is `(z^u)_u` (`tensor_powers`). So the inner
product with a row `w` is the polynomial `Σ_u ⟨Xᵤ, w⟩ z^u` in `z` (`eval_membershipPoly`), of
degree below `2^13`, its exponents distinct. A codeword is orthogonal to every `Xᵤ`
(`rsCode_le_orthogonal`), so it passes for every `z` (`dot_dual_eq_zero`). A row that is not a
codeword is not orthogonal to some `Xᵤ` (`mem_rsCode_of_orthogonal`), so the polynomial is
nonzero and has at most `2^13 - 1` roots (`card_acceptSet_le`): at most `2^13 - 1` of the
`|E| = 2^128` challenges accept it.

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
    (novelX u).eval x = ∏ j ∈ bitsOf u, (normalizedSubspacePolynomial j).eval x := by
  unfold novelX AdditiveNTT.Xⱼ normalizedSubspacePolynomial
  rw [eval_prod, bitsOf, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [eval_pow, Nat.getBit_eq_testBit]
  split_ifs <;> simp

/-- The dual codeword of challenges `z_0 … z_12`: `∏_j (1 + z_j Ŵ_j(x))` on the domain. -/
noncomputable def dualTensorAt (z : Fin 13 → E) (b : Fin (2 ^ 14)) : E :=
  ∏ j : Fin 13, (1 + z j * ι ((normalizedSubspacePolynomial j).eval (point b)))

/-- The challenges `z^(2^j)` of one challenge `z`. -/
def powersOf (z : E) (j : Fin 13) : E := z ^ 2 ^ (j : ℕ)

/-- The deployed dual codeword is that of the challenges `z^(2^j)`. -/
theorem dualCodewordAt_eq (z : E) : dualCodewordAt z = dualTensorAt (powersOf z) := rfl

/-- **The dual codeword is the encoding of the tensor**: `L(x) = Σ_u (⊗_j (1, z_j))_u Xᵤ(x)`. -/
theorem dual_eq_sum (z : Fin 13 → E) (b : Fin (2 ^ 14)) :
    dualTensorAt z b = ∑ u, tensor z u * ι ((novelX u).eval (point b)) := by
  rw [dualTensorAt, Finset.prod_one_add, Finset.powerset_univ,
    ← bitsOf_bijective.sum_comp fun t ↦ ∏ j ∈ t, z j * ι ((normalizedSubspacePolynomial j).eval (point b))]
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
noncomputable def novelCoeff (w : Row) (u : Fin (2 ^ 13)) : E :=
  ∑ b : Fin (2 ^ 14), ι ((novelX u).eval (point b)) * w b

/-- `⟨L, w⟩` as a polynomial in the challenge: `Σ_u ⟨Xᵤ, w⟩ z^u`. -/
noncomputable def membershipPoly (w : Row) : E[X] :=
  ∑ u : Fin (2 ^ 13), C (novelCoeff w u) * X ^ (u : ℕ)

theorem dot_dual_eq_sum (w : Row) (z : Fin 13 → E) :
    innerProduct (dualTensorAt z) w = ∑ u, novelCoeff w u * tensor z u := by
  simp only [innerProduct, dual_eq_sum, Finset.sum_mul, novelCoeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

theorem eval_membershipPoly (w : Row) (z : E) :
    (membershipPoly w).eval z = innerProduct (dualCodewordAt z) w := by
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

theorem coeff_membershipPoly (w : Row) (u : Fin (2 ^ 13)) :
    (membershipPoly w).coeff u = novelCoeff w u := by
  unfold membershipPoly
  exact coeff_sum_C_mul_X_pow (novelCoeff w) u

theorem membershipPoly_ne_zero {w : Row} {u₀ : Fin (2 ^ 13)} (h : novelCoeff w u₀ ≠ 0) :
    membershipPoly w ≠ 0 := by
  intro h0
  have := coeff_membershipPoly w u₀
  rw [h0, coeff_zero] at this
  exact h this.symm

theorem natDegree_membershipPoly_le (w : Row) : (membershipPoly w).natDegree ≤ 2 ^ 13 - 1 := by
  rw [membershipPoly]
  refine natDegree_sum_le_of_forall_le _ _ fun u _ ↦ ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := u.isLt
  omega

/-! ## Completeness and soundness -/

/-- **A codeword passes for all challenges.** -/
theorem dot_dualTensor_eq_zero {w : Row} (hw : w ∈ rsCode) (z : Fin 13 → E) :
    innerProduct (dualTensorAt z) w = 0 := by
  rw [dot_dual_eq_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have horth := rsCode_le_orthogonal hw
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at horth
  have hdeg : (novelX u).map ι ∈ degreeLT E (2 ^ 13) := by
    rw [mem_degreeLT, degree_map]
    exact mem_degreeLT.mp (AdditiveNTT.basisVectors (ZMod 2) basis 13 (by norm_num) u).2
  have hX : evalDomain ((novelX u).map ι) ∈ rsCode := mem_rsCode.mpr ⟨_, hdeg, rfl⟩
  have h0 : novelCoeff w u = 0 := by
    have := horth _ hX
    change dotForm (evalDomain ((novelX u).map ι)) w = 0 at this
    rw [dotForm_apply] at this
    simpa only [novelCoeff, evalDomain, LinearMap.coe_mk, AddHom.coe_mk, eval_map, eval₂_hom]
      using this
  rw [h0, zero_mul]

/-- **A codeword passes for every challenge.** -/
theorem dot_dual_eq_zero {w : Row} (hw : w ∈ rsCode) (z : E) :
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
theorem card_acceptSet_le {w : Row} (hw : w ∉ rsCode) : (acceptSet w).card ≤ 2 ^ 13 - 1 := by
  obtain ⟨u₀, hu₀⟩ : ∃ u, novelCoeff w u ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (mem_rsCode_of_orthogonal h)
  exact (card_filter_le_natDegree (membershipPoly_ne_zero hu₀) _
    fun z hz ↦ (eval_membershipPoly w z).trans hz).trans (natDegree_membershipPoly_le w)

end

end LeanDa

end

-- LeanDa/Defs.lean
section

@[expose] public section

/-!
# LeanDA in Benedikt Wagner's framework: the definitions of the proofs

LeanDA's erasure code (`leanDaErasureCode`), the draws of the membership challenge and their
selection by the nonce search (`selectChal`), the scheme's verification (`verifyRpm`), the
opening's check with a pure hash (`verifyCell`), the collision of two openings, the challenge's
seeded duplex (`daDuplex`, an EthLib `Sponge.SeededDuplex`), the code-binding game in EthLib's
three-part form (`codeBindingGame2`) and its simulated adversary (`advSim`). No end statement
names them.

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

/-! ## The code, the challenge's draws and the verification -/

section

namespace LeanDa

open PqDas
open LeanVM.Protocol.Compile (challengeOf dsPowNonce)
open EthLib.Cryptography.Hash.Keccak (lanes4BytesEquiv)

/-- **LeanDA's erasure code**: `r` payloads, encoded row by row and cut into cells. -/
noncomputable def leanDaErasureCode (r : ℕ) : ErasureCode Payload Cell r (r * 128) := ⟨encodeMatrix⟩

/-- **A draw**: what an answer of the grind carries, the challenge of its lanes `0, 1` and its
lane `2`, the proof of work. -/
abbrev Draw : Type := E × K

/-- The labels of a root's derivation: the seeded sponge's answer, then one per nonce. -/
abbrev nLabels : ℕ := nonceCount + 1

/-- **The challenges of the duplex**: the draws of the seeded sponge's answer (label `0`) and of
every nonce's answer (label `nonce + 1`). The deployed challenge of the membership test
(`membership_challenge`) is read off them by the nonce search (`selectChal`); the relation reads it
alone. -/
abbrev MembershipChallenge : Type := Fin nLabels → Draw

/-- The draw of an answer: lanes `0, 1` as the challenge (`challengeOf`), lane `2` the proof of
work. -/
def drawOfState (y : State) : Draw := (challengeOf y, K.ofLane (y.get 2))

/-- The draw of label `j`, zero past the labels. -/
def drawAt (v : MembershipChallenge) (j : ℕ) : Draw := if h : j < nLabels then v ⟨j, h⟩ else (0, 0)

/-- **The nonce search over the draws** (`grindWith` read off the draws): from `nonce`, with
`fuel` nonces left, the first nonce whose draw has a valid proof of work gives its challenge; past
the last nonce, none. -/
def selectFrom (v : MembershipChallenge) : ℕ → ℕ → Option E
  | _, 0 => none
  | nonce, fuel + 1 =>
    if powValid (drawAt v (nonce + 1)).2.lane then some (drawAt v (nonce + 1)).1
    else selectFrom v (nonce + 1) fuel

/-- **The deployed challenge of a root's draws**: the nonce search from nonce `0`. -/
def selectChal (v : MembershipChallenge) : Option E := selectFrom v 0 nonceCount

/-- **The state permuted for label `j` from the seeded answer `y`**: the nonce `j - 1` and its
tag over the rate, the capacity kept (`absorbNonce` on a copy of the seeded sponge). -/
def daNext (j : Fin nLabels) (y : State) : State :=
  LeanVM.Protocol.Compile.duplexInput
    ⟨y, [(LeanVM.Protocol.Verifier.eOfNat (j.val - 1), dsPowNonce)], none⟩

/-- The draws of the nonces of the labels `js`, from the seeded sponge's answer `y`. -/
def branchDrawsM {m : Type → Type} [Monad m]
    (P : State → m State)
    (y : State) : List (Fin nLabels) → m (List Draw)
  | [] => pure []
  | j :: js => do
    let o ← P (daNext j y)
    let zs ← branchDrawsM P y js
    pure (drawOfState o :: zs)

/-- The draws of a list, label by label. -/
def drawsVec (zs : List Draw) : MembershipChallenge := fun j ↦ zs.getD j default

/-- **The duplex's draws of a root**, in any monad: the transcript's sponge seeded with the
label's hash and the root (`seedInput`), its answer's draw, then every nonce's (`absorbNonce` on a
copy of the seeded sponge). The nonce search reads the deployed challenge off them
(`selectChal`). -/
def membershipChallengeVecM {m : Type → Type} [Monad m] (H : List UInt8 → m (Vector UInt8 32))
    (P : State → m State) (root : Vector UInt8 32) :
    m MembershipChallenge := do
  let iv ← H membershipLabel
  let y ← P (LeanVM.Protocol.Compile.seedInput (lanes4BytesEquiv.symm iv)
    (lanes4BytesEquiv.symm root))
  let zs ← branchDrawsM P y (EthLib.Cryptography.Sponge.SeededDuplex.branchIdx nLabels)
  pure (drawsVec (drawOfState y :: zs))

/-- **Verification of an opening** in Wagner's scheme, with a hash `H` and the sponge's
permutation `P` in any monad: the draws of the commitment's root from the deployed duplex over
`P`, the argument's verification, and the opening's. -/
def verifyRpm {m : Type → Type} [Monad m] (H : List UInt8 → m (Vector UInt8 32))
    (P : State → m State)
    (r : ℕ) {Crs Proof : Type}
    {rel : Unit × Vector UInt8 32 × MembershipChallenge → (Fin (r * 128) → Cell) → Bool}
    (ps : Nark (Unit × Vector UInt8 32 × MembershipChallenge) (Fin (r * 128) → Cell) Crs Proof rel)
    (crs : Crs) (com : Vector UInt8 32 × Proof) (p : Fin (r * 128)) (x : Cell) (τ : ByteOpening) :
    m Bool := do
  let z ← membershipChallengeVecM H P com.1
  let v ← verifyCellMWithHash H r com.1 p x τ
  pure (ps.verify crs ((), com.1, z) com.2 && v)

end LeanDa

end

/-! ## LeanDA's Merkle collisions -/

section

namespace LeanDa

/-- Uniform sampling of `K` through its bits. -/
instance : SampleableType K := SampleableType.ofEquiv BF64.equivFin.symm

/-- Uniform sampling of `E` limb by limb. -/
instance : SampleableType E := SampleableType.ofEquiv (CompPoly.Extension.Ext.equivFn _).symm

variable (H : List UInt8 → Vector UInt8 32)

/-- Climb from `node` at index `idx` along the siblings `path`. -/
def walk : ℕ → Vector UInt8 32 → List (Vector UInt8 32) → Vector UInt8 32
  | _, node, [] => node
  | idx, node, s :: rest =>
    walk (idx / 2) (if idx % 2 = 0 then H (pairBytes node s) else H (pairBytes s node)) rest

/-- **Verification of a cell opening** with a pure hash (`verifyCellWith` over `Id`): a path of
`7 + logMaxRows` siblings, then the row count's word, that climbs from the cell's digest, at index
the position, to the commitment. -/
def verifyCell (r : ℕ) (com : Vector UInt8 32) (p : Fin (r * 128)) (x : Cell) (τ : ByteOpening) :
    Bool :=
  decide (τ.path.length = 7 + logMaxRows) &&
    decide (walk H p (cellDigestWithHash H x) (τ.path ++ [countBytes r]) = com)

/-- The hash inputs from a cell's bytes `a` at index `idx` up to the root, the last one the
root's. -/
def hashInputs : ℕ → List UInt8 → List (Vector UInt8 32) → List (List UInt8)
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

open PqDas OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Sponge EthLib.Cryptography.Indifferentiability
open LeanVM.Parameters (K.toBytes)

namespace LeanDa

/-- A `K` word's eight little-endian bytes (`K.toBytes`; a symbol's limb), byte `t` its bits
`8 t … 8 t + 7`. -/
theorem toBytes_eq_shift (a : K) :
    K.toBytes a = (List.range 8).map fun t ↦ (a.toBitVec.toNat >>> (8 * t)).toUInt8 := by
  refine List.ext_getElem (by simp [LeanVM.Parameters.K.toBytes]) fun t h1 h2 ↦ ?_
  have ht8 : t < 8 := by simpa using h2
  simp only [LeanVM.Parameters.K.toBytes, Vector.getElem_toList,
    EthLib.Cryptography.Hash.Keccak.getElem_toLEBytes _ _ ht8, List.getElem_map,
    List.getElem_range]
  refine UInt8.toNat_inj.mp ?_
  simp only [Nat.toUInt8, UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    Nat.toUInt64, UInt64.toNat_ofNat', LeanVM.Parameters.K.lane]
  rw [Nat.mod_eq_of_lt (show 8 * t < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * t < 64 by omega)]
  rfl

/-- A code-binding adversary: it queries coins, `π`, `π⁻¹` and Keccak-256 (EthLib's `GameSpec`). -/
abbrev CodeBindingAdvB (r : ℕ) (Crs Proof : Type) :=
  Unit × Crs → OracleComp (GameSpec State ByteArray (Vector UInt8 32))
    ((Vector UInt8 32 × Proof) × List (Fin (r * 128) × Cell × ByteOpening))

/-! ### The games in EthLib's three-part form

The games of `Statement/LeanDa.lean` query `π` for the verifier's sponge; the proofs take them in
the form of EthLib's `Sponge.duplexGame`, the verifier's calls of the permutation direct
duplexing calls (`Sponge.duplexCallQuery`) and its hashes queries of the hash oracle (`hR`). -/

/-- Keccak-256 among the verifier's oracles, LeanDA's bytes as EthLib's message. -/
abbrev hR (a : List UInt8) :
    OracleComp (DuplexRomSpec ByteArray (Vector UInt8 32) State) (Vector UInt8 32) :=
  duplexHashQuery ⟨a.toArray⟩

section Games

variable (r : ℕ) {Crs Proof : Type}
  {rel : Unit × Vector UInt8 32 × MembershipChallenge → (Fin (r * 128) → Cell) → Bool}
  (ps : Nark (Unit × Vector UInt8 32 × MembershipChallenge) (Fin (r * 128) → Cell) Crs
      Proof rel)

/-- The verifier's part of the code-binding game: every opening verifies, and no codeword agrees
with the opened cells. -/
noncomputable def codeBindingPost (crs : Crs)
    (out : (Vector UInt8 32 × Proof) × List (Fin (r * 128) × Cell × ByteOpening)) :
    OracleComp (DuplexRomSpec ByteArray (Vector UInt8 32) State) Bool := do
  let verdicts ← out.2.mapM fun o ↦
    verifyRpm hR (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32)) r ps crs out.1 o.1
      o.2.1 o.2.2
  pure (verdicts.all id && !decide ((leanDaErasureCode r).Consistent (out.2.map fun o ↦ (o.1,
      o.2.1))))

/-- The code-binding game in EthLib's three-part form. -/
noncomputable def codeBindingGame2 (A : CodeBindingAdvB r Crs Proof) :
    OracleComp (DuplexGameSpec State ByteArray (Vector UInt8 32)) Bool :=
  duplexGame (liftM ps.setup) (fun crs ↦ A ((), crs)) (codeBindingPost r ps)

end Games

end LeanDa

end

/-! ## LeanDA's challenge duplex -/

section

set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open EthLib.Cryptography.Sponge
open EthLib.Cryptography.Hash.Keccak (lanes4BytesEquiv Lanes4)
open LeanVM.Protocol.Compile (seedInput dsPowNonce challengeOf)
open scoped ENNReal

namespace LeanDa

/-- The rest of an answer after its draw: lanes `3 … 15`, and the capacity, lanes `16 … 24`. -/
abbrev DaW := (Fin 13 → UInt64) × (Fin 9 → UInt64)

/-- The capacity: lanes `16 … 24`, `576` bits. -/
abbrev DaCp := Fin 9 → UInt64

/-- The lanes of a draw: the challenge's two limbs, then the proof of work. -/
def drawLanes (d : Draw) : Fin 3 → UInt64 := ![(d.1.limb 0).lane, (d.1.limb 1).lane, d.2.lane]

/-- **An answer from its draw and its rest**: the draw in lanes `0 … 2`, the rest in lanes
`3 … 24`. -/
def daBuild : Draw × DaW ≃ State where
  toFun x := State.ofFn fun i ↦
    if h : i.val < 3 then drawLanes x.1 ⟨i.val, h⟩
    else if h' : i.val < 16 then x.2.1 ⟨i.val - 3, by omega⟩ else x.2.2 ⟨i.val - 16, by omega⟩
  invFun y := (drawOfState y, fun j ↦ y.get ⟨3 + j.val, by omega⟩,
    fun j ↦ y.get ⟨16 + j.val, by omega⟩)
  left_inv x := by
    obtain ⟨⟨z, k⟩, w, c⟩ := x
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · refine CompPoly.Extension.Ext.ext fun i ↦ ?_
      obtain ⟨i, hi⟩ := i
      have hi' : i < 2 := hi
      interval_cases i <;> rfl
    · rfl
    · funext j
      simp only [State.get_ofFn, show ¬ 3 + j.val < 3 by omega, show 3 + j.val < 16 by omega,
        ↓reduceDIte, show 3 + j.val - 3 = j.val from by omega]
    · funext j
      simp only [State.get_ofFn, show ¬ 16 + j.val < 3 by omega, show ¬ 16 + j.val < 16 by omega,
        ↓reduceDIte, show 16 + j.val - 16 = j.val from by omega]
  right_inv y := by
    refine State.ext_get fun i ↦ ?_
    obtain ⟨i, hi⟩ := i
    simp only [State.get_ofFn]
    by_cases h3 : i < 3
    · simp only [h3, ↓reduceDIte]
      interval_cases i <;> rfl
    · by_cases h16 : i < 16
      · simp only [h3, h16, ↓reduceDIte]
        congr 1
        exact Fin.ext (by simp only; omega)
      · simp only [h3, h16, ↓reduceDIte]
        congr 1
        exact Fin.ext (by simp only; omega)

/-- **The first state of a root's chain** (`seedInput`): the label's hash in lanes `0 … 3`, the
root in lanes `4 … 7`, the rest zero. -/
def daFirst (root iv : Vector UInt8 32) : State :=
  seedInput (lanes4BytesEquiv.symm iv) (lanes4BytesEquiv.symm root)

/-- **Different roots start different chains.** -/
theorem daFirst_injective (iv : Vector UInt8 32) : Function.Injective fun r ↦ daFirst r iv := by
  intro r r' h
  have hl : ∀ i : Fin 4, (daFirst r iv).get ⟨4 + i.val, by omega⟩ =
      (daFirst r' iv).get ⟨4 + i.val, by omega⟩ := fun i ↦ by
    simp only at h
    rw [h]
  apply lanes4BytesEquiv.symm.injective
  have h0 := hl 0
  have h1 := hl 1
  have h2 := hl 2
  have h3 := hl 3
  simp [daFirst, seedInput] at h0 h1 h2 h3
  exact Lanes4.ext h0 h1 h2 h3

/-- Lane `0` of a nonce's state is the nonce's limb `0`. -/
theorem daNext_lane0 (j : Fin nLabels) (y : State) :
    (daNext j y).get 0 = (K.ofBits (j.val - 1)).lane := by
  simp [daNext, LeanVM.Protocol.Compile.duplexInput, LeanVM.Protocol.Compile.pendingLanes,
    LeanVM.Protocol.Verifier.eOfNat]
  rfl

theorem lane_ofBits_toNat (a : ℕ) : (K.ofBits a).lane.toNat = a % 2 ^ 64 := by
  show (BitVec.ofNat 64 a).toNat = a % 2 ^ 64
  simp

/-- **Different nonces, different states.** -/
theorem daNext_inj (j j' : Fin nLabels) (y : State) (hj : j.val ≠ 0) (hj' : j'.val ≠ 0)
    (h : daNext j y = daNext j' y) : j = j' := by
  have h' := congrArg (fun L : State ↦ L.get 0) h
  simp only [daNext_lane0] at h'
  have e := congrArg UInt64.toNat h'
  rw [lane_ofBits_toNat, lane_ofBits_toNat] at e
  have h1 := j.isLt
  have h2 := j'.isLt
  simp only [nLabels, nonceCount] at h1 h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  exact Fin.ext (by omega)

/-- **LeanDA's challenge as a seeded duplex** (`membership_challenge`): a root's derivation starts
at `daFirst r iv`, the label's hash and the root, and branches from its answer, label `j`
absorbing the nonce `j - 1` (`daNext`); a draw is lanes `0 … 2` of an answer; the deployed
challenge is read off the nonces' draws by the nonce search (`selectChal`). Every first state
has the zero capacity, and a branch keeps the seeded answer's lanes `16 … 24`. -/
noncomputable def daDuplex :
    SeededDuplex ByteArray (Vector UInt8 32) State (Vector UInt8 32) Draw DaW DaCp nLabels where
  label := ⟨membershipLabel.toArray⟩
  capInit _ := 0
  first := daFirst
  next := daNext
  build := daBuild
  capW := Prod.snd
  first_inj := daFirst_injective
  n_pos := by simp
  cap_first r d := by
    funext j
    simp [daBuild, daFirst, seedInput]
    omega
  cap_next j y := by
    funext j'
    simp [daBuild, daNext, LeanVM.Protocol.Compile.duplexInput]
  next_inj := daNext_inj

end LeanDa

end

/-! ## The simulated adversary -/

section

set_option linter.unusedSectionVars false

open OracleComp OracleSpec PqDas
open EthLib.Cryptography.Sponge EthLib.Cryptography.Sponge.SeededDuplex
open EthLib.Cryptography.Indifferentiability
open EthLib.Cryptography.Hash.Keccak (duplexSimulator256 duplexSimInit256)
open scoped ENNReal

namespace LeanDa

section Adversary

variable (r : ℕ) {Crs Proof : Type}

/-- The adversary in the simulated world: the label hashed, then the code-binding adversary with
its permutation queries answered by EthLib's simulator (`duplexAdversary`), and the duplexing
calls by the seeded duplex's simulator (`seedSim`). -/
noncomputable def advSim (A : CodeBindingAdvB r Crs Proof) (crs : Crs) :
    OracleComp (ChallengeSpec ByteArray (Vector UInt8 32) (Vector UInt8 32) Draw nLabels)
      ((Vector UInt8 32 × Proof) × List (Fin (r * 128) × Cell × ByteOpening)) :=
  (simulateQ daDuplex.seedSim (duplexHashQuery daDuplex.label >>= fun _ ↦
    duplexAdversary duplexSimulator256 duplexSimInit256 (A ((), crs)))).run' SeedState.init

end Adversary

end LeanDa

end
end

end

-- LeanDa/HashOracle.lean
section

@[expose] public section

/-!
# LeanDA's position binding with a Keccak-256 oracle, a proof device

The statement's model has coins, `π` and `π⁻¹` and nothing else (`Common.RandomPermutationOracles`),
and LeanDA's verifier hashes with Keccak-256 over `π`. The proofs reason with Keccak-256 as one
more oracle (EthLib's `Indifferentiability.GameSpec`): here is the position-binding game in that
model, with an argument that queries the oracles and whose verification the game runs
(`NarkRpmH`, `posBindingGameH`, `PositionBindingRpmH`). The statement's game, which has no
argument, is this game for the argument that accepts everything, each hash call unfolded into its
permutation calls (EthLib's `Hash.Keccak.keccakToPerm`, `LeanDa.End`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

open Polynomial OracleComp OracleSpec ENNReal Common MeasureTheory
open EthLib.Cryptography.Indifferentiability
open EthLib.Cryptography.Hash.Keccak (keccak256Cost keccakToPerm)

namespace LeanDa

open PqDas

/-- Keccak-256 among the oracles of the random-permutation model, LeanDA's bytes as EthLib's
message. -/
abbrev hK (a : List UInt8) : OracleComp (GameSpec State ByteArray (Vector UInt8 32)) (Vector UInt8 32) :=
  liftM ((GameSpec State ByteArray (Vector UInt8 32)).query (.inr ⟨a.toArray⟩))

/-- A call `π x` of the permutation among the oracles. -/
abbrev pK (x : State) : OracleComp (GameSpec State ByteArray (Vector UInt8 32)) State :=
  liftM ((GameSpec State ByteArray (Vector UInt8 32)).query (.inl (.inr (.inl x))))

/-- **An argument in the random-permutation model** (Wagner's arguments of knowledge, Foundations
Definition 18, with oracle access): its prover and verifier query the model's oracles (`GameSpec`:
coins, `π`, `π⁻¹` and Keccak-256), the oracles the adversary and LeanDA's verifier query. -/
structure NarkRpmH (Stmt Wit Crs Proof : Type) where
  /-- Sample a common reference string. -/
  setup : ProbComp Crs
  /-- Produce a proof for `stmt` from witness `wit`, querying the oracles. -/
  prove : Crs → Stmt → Wit → OracleComp (GameSpec State ByteArray (Vector UInt8 32)) Proof
  /-- Verify a proof, querying the oracles. -/
  verify : Crs → Stmt → Proof → OracleComp (GameSpec State ByteArray (Vector UInt8 32)) Bool

/-- An argument for LeanDA's relation: the statement a root, the witness the cells. -/
abbrev ArgumentRpmH (r : ℕ) (Crs Proof : Type) :=
  NarkRpmH (Vector UInt8 32) (Fin (r * 128) → Cell) Crs Proof

/-! ## The position-binding game

Every party queries the same oracles (`GameSpec`): the adversary and the argument's verifier
coins, `π`, `π⁻¹` and Keccak-256; LeanDA's verifier Keccak-256. The game is run against the lazily
sampled permutation, each hash unfolded into its permutation calls (`keccakToPerm`), and its cost
counts every party's calls (`WithinCost keccak256Cost`). -/

variable (r : ℕ) {Crs Proof : Type} (ps : ArgumentRpmH r Crs Proof)

/-- A position-binding adversary: from the commitment key, a commitment, a position, and two cells
with their openings. -/
abbrev PosBindingAdvRpmH (Crs Proof : Type) :=
  Unit × Crs → OracleComp (GameSpec State ByteArray (Vector UInt8 32))
    ((Vector UInt8 32 × Proof) × Fin (r * 128) × Cell × ByteOpening × Cell × ByteOpening)

/-- **The position-binding game**: the argument's setup, the adversary, then the verifications:
the argument's of the root's proof and the two openings'; it wins when all verify, at two
different cells. -/
def posBindingGameH (A : PosBindingAdvRpmH r Crs Proof) :
    OracleComp (GameSpec State ByteArray (Vector UInt8 32)) Bool := do
  let crs ← liftM ps.setup
  let (com, p, x, τ, x', τ') ← A ((), crs)
  let ok ← ps.verify crs com.1 com.2
  let b ← verifyCellMWithHash hK r com.1 p x τ
  let b' ← verifyCellMWithHash hK r com.1 p x' τ'
  pure (decide (x ≠ x') && ok && b && b')

/-! ### The propositions, in the model with the hash oracle -/

/-- **LeanDA is position binding in the random-permutation model.** For every argument `ps` (any
prover and verifier) and every adversary whose game, verifications included, costs at most `Q`
calls of the permutation on every path (`WithinCost keccak256Cost`: a hash of `n` bytes costs
`⌊n / 136⌋ + 1`, a call of `π` or `π⁻¹` one, the argument's verifier's included), the probability
of opening a position to two different cells is at most `(Q + 1)² · 2^-256`, for every `Q` (past
`2^128` the bound exceeds one). Proved by `LeanDa.leanDa_positionBinding_rpmH`. -/
abbrev PositionBindingRpmH : Prop :=
  ∀ (r : ℕ) {Crs Proof : Type} (ps : ArgumentRpmH r Crs Proof) (A : PosBindingAdvRpmH r Crs Proof)
    (Q : ℕ), WithinCost keccak256Cost (posBindingGameH r ps A) Q →
      Pr{let b ← runWithRandomPermutation (simulateQ keccakToPerm (posBindingGameH r ps A))}[
          b = true] ≤
        ((Q : ℝ≥0∞) + 1) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256

end LeanDa
end

end

-- LeanDa/Merkle.lean
section

@[expose] public section

/-!
# The Merkle commitment to the cells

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

variable (H : List UInt8 → Vector UInt8 32)

/-! ## Byte encodings are injective -/

theorem pairBytes_injective {a b c d : Vector UInt8 32} (h : pairBytes a b = pairBytes c d) :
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
  apply BF64.ext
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

theorem length_eBytes (x : E) : (LeanVM.Parameters.E.toBytes x).length = 16 := by
  simp [LeanVM.Parameters.E.toBytes, length_kBytes]

theorem length_cellBytes (x : Cell) : (cellBytes x).length = 2048 := by
  rw [cellBytes, List.length_flatMap]
  simp only [length_eBytes, List.map_const', List.length_ofFn, List.sum_replicate, smul_eq_mul, cellSymbols]

theorem length_pairBytes (a b : Vector UInt8 32) : (pairBytes a b).length = 64 := by
  simp [pairBytes]

/-- A symbol's bytes, its two limbs' in turn, determine it. -/
theorem eBytes_injective : Function.Injective LeanVM.Parameters.E.toBytes := by
  intro x y h
  unfold LeanVM.Parameters.E.toBytes at h
  obtain ⟨h0, h1⟩ := List.append_inj h (by rw [length_kBytes, length_kBytes])
  refine CompPoly.Extension.Ext.ext fun i ↦ ?_
  fin_cases i
  · exact kBytes_injective h0
  · exact kBytes_injective h1

theorem flatMap_eBytes_injective {l₁ l₂ : List E} (hl : l₁.length = l₂.length)
    (h : l₁.flatMap LeanVM.Parameters.E.toBytes = l₂.flatMap LeanVM.Parameters.E.toBytes) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.flatMap_cons] at h
      obtain ⟨hab, hrest⟩ := List.append_inj h (by rw [length_eBytes, length_eBytes])
      rw [eBytes_injective hab, ih (by simpa using hl) hrest]

theorem cellBytes_injective : Function.Injective cellBytes := by
  intro x y h
  exact List.ofFn_injective (flatMap_eBytes_injective (by rw [List.length_ofFn, List.length_ofFn]) h)

/-! ## Completeness -/

theorem walk_merklePath (d : ℕ) (f : ℕ → Vector UInt8 32) (idx : ℕ) (h : idx < 2 ^ d) :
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

theorem length_merklePath (d : ℕ) (f : ℕ → Vector UInt8 32) (idx : ℕ) :
    (merklePathWithHash H d f idx).length = d := by
  induction d generalizing f idx with
  | zero => rfl
  | succ d ih => simp [merklePathWithHash, ih]

/-- A climb reads the index's low bits only, one per sibling. -/
theorem walk_mod : ∀ (path : List (Vector UInt8 32)) (idx : ℕ) (node : Vector UInt8 32),
    walk H idx node path = walk H (idx % 2 ^ path.length) node path
  | [], _, _ => rfl
  | s :: rest, idx, node => by
    have h2 : idx % 2 ^ (rest.length + 1) % 2 = idx % 2 := by
      rw [pow_succ, Nat.mod_mul_left_mod]
    have hd : idx % 2 ^ (rest.length + 1) / 2 % 2 ^ rest.length = idx / 2 % 2 ^ rest.length := by
      rw [pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]
    rw [List.length_cons, walk, walk, h2, walk_mod rest (idx / 2), walk_mod rest (idx % _ / 2), hd]

/-- A climb along two paths in turn. -/
theorem walk_append : ∀ (l₁ l₂ : List (Vector UInt8 32)) (idx : ℕ) (node : Vector UInt8 32),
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

theorem findCollision_spec (idx : ℕ) (a b : List UInt8) (p q : List (Vector UInt8 32))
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
theorem openingsCollision_spec {r : ℕ} {com : Vector UInt8 32} {p : Fin (r * 128)} {x x' : Cell}
    {τ τ' : ByteOpening} (hx : x ≠ x') (hτ : verifyCell H r com p x τ = true)
    (hτ' : verifyCell H r com p x' τ' = true) :
    (openingsCollision H r p x τ x' τ').1 ≠ (openingsCollision H r p x τ x' τ').2 ∧
      H (openingsCollision H r p x τ x' τ').1 = H (openingsCollision H r p x τ x' τ').2 := by
  simp only [verifyCell, Bool.and_eq_true, decide_eq_true_eq] at hτ hτ'
  exact findCollision_spec H _ _ _ _ _ (by simp only [List.length_append, hτ.1, hτ'.1])
    (fun h ↦ hx (cellBytes_injective h)) (hτ.2.trans hτ'.2.symm)

end LeanDa
end

end

-- LeanDa/Code.lean
section

@[expose] public section

/-!
# LeanDA's code and its membership test

The erasure code (`leanDaErasureCode`): `r` payloads, each encoded by the systematic Reed-Solomon
encoder and cut into `128` cells; a matrix is in the code exactly when every row is a codeword
(`mem_code_iff`). The membership test accepts a matrix of codewords on every challenge
(`membershipCheckOpt_of_mem_code`), and the facts the straight-line argument reads of it and of
the nonce search's draws (`not_mem_code_row`, `mem_code_of_forall_check`, `selIdxFrom_spec`,
`prob_valid_accept_le`).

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

theorem encodeMatrix_firstHalf {r : ℕ} (c : Fin (r * 128) → Cell) (h : ∀ i, matrixRow c i ∈ rsCode) :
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

/-- A matrix is a codeword when every row is. -/
theorem mem_code_iff {r : ℕ} (c : Fin (r * 128) → Cell) :
    c ∈ (leanDaErasureCode r).code ↔ ∀ i, matrixRow c i ∈ rsCode := by
  constructor
  · rintro ⟨msg, rfl⟩ i
    change matrixRow (encodeMatrix msg) i ∈ rsCode
    rw [rowOf_encodeMatrix]
    exact encodeRow_mem _
  · intro h
    exact ⟨fun i ↦ firstHalf (matrixRow c i), encodeMatrix_firstHalf c h⟩

/-! ## The membership test -/

theorem membershipCheck_iff {r : ℕ} (z : E) (c : Fin (r * 128) → Cell) :
    membershipCheck z c = true ↔ ∀ i, innerProduct (dualCodewordAt z) (matrixRow c i) = 0 :=
  decide_eq_true_iff

/-- Without a challenge, the check is on every challenge. -/
theorem membershipCheckOpt_none {r : ℕ} (c : Fin (r * 128) → Cell) :
    membershipCheckOpt none c = true ↔ ∀ z, membershipCheck z c = true :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- **A codeword passes the check of every challenge, or of none.** -/
theorem membershipCheckOpt_of_mem_code {r : ℕ} {c : Fin (r * 128) → Cell}
    (hc : c ∈ (leanDaErasureCode r).code) (o : Option E) : membershipCheckOpt o c = true := by
  rw [mem_code_iff] at hc
  have h : ∀ z, membershipCheck z c = true := fun z ↦
    (membershipCheck_iff z c).mpr fun i ↦ dot_dual_eq_zero (hc i) z
  cases o with
  | none => exact (membershipCheckOpt_none c).mpr h
  | some z => exact h z

theorem card_K : Fintype.card K = 2 ^ 64 := by
  rw [← Nat.card_eq_fintype_card]
  exact BF64.nat_card_bf64

theorem card_E : Fintype.card E = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card, CompPoly.Extension.Ext.nat_card_ext]
  norm_num [LeanVM.Parameters.eParams]

/-! ### The label the nonce search selects

The nonce search reads only the proofs of work to choose its label (`selIdxFrom`), and returns that
label's challenge (`selectFrom_eq`). -/

/-- The proof of work of label `j`, zero past the labels. -/
def powAt (k : Fin nLabels → K) (j : ℕ) : K := if h : j < nLabels then k ⟨j, h⟩ else 0

/-- **The label the nonce search selects** from `nonce` with `fuel` nonces left, from the proofs
of work alone; none if no nonce is valid. -/
def selIdxFrom (k : Fin nLabels → K) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | nonce, fuel + 1 =>
    if powValid (powAt k (nonce + 1)).lane then some (nonce + 1) else selIdxFrom k (nonce + 1) fuel

theorem drawAt_snd (v : MembershipChallenge) (j : ℕ) :
    (drawAt v j).2 = powAt (fun j ↦ (v j).2) j := by
  unfold drawAt powAt
  split <;> rfl

theorem selectFrom_eq (v : MembershipChallenge) : ∀ fuel nonce,
    selectFrom v nonce fuel = (selIdxFrom (fun j ↦ (v j).2) nonce fuel).map fun j ↦ (drawAt v j).1
  | 0, _ => rfl
  | fuel + 1, nonce => by
    simp only [selectFrom, selIdxFrom, drawAt_snd]
    split
    · rfl
    · exact selectFrom_eq v fuel (nonce + 1)

/-- **The label the search selects**: past `nonce`, within the fuel, with a valid proof of work,
and every label between invalid. -/
theorem selIdxFrom_spec (k : Fin nLabels → K) : ∀ fuel nonce j, selIdxFrom k nonce fuel = some j →
    nonce < j ∧ j ≤ nonce + fuel ∧ powValid (powAt k j).lane = true ∧
      ∀ i, nonce < i → i < j → powValid (powAt k i).lane = false
  | 0, _, _, h => by cases h
  | fuel + 1, nonce, j, h => by
    simp only [selIdxFrom] at h
    split at h
    · next hv =>
      cases h
      exact ⟨by omega, by omega, hv, fun i h1 h2 ↦ by omega⟩
    · next hv =>
      obtain ⟨h1, h2, h3, h4⟩ := selIdxFrom_spec k fuel (nonce + 1) j h
      refine ⟨by omega, by omega, h3, fun i hi1 hi2 ↦ ?_⟩
      by_cases hi : i = nonce + 1
      · subst hi
        simpa using hv
      · exact h4 i (by omega) hi2

/-! ### The grind's draws -/

/-- A matrix that is not a codeword has a row that is not. -/
theorem not_mem_code_row {r : ℕ} {c : Fin (r * 128) → Cell} (h : c ∉ (leanDaErasureCode r).code) :
    ∃ i, matrixRow c i ∉ rsCode := by
  rw [mem_code_iff] at h
  push Not at h
  exact h

/-- **A matrix every challenge accepts is a codeword**: a row that is not a codeword is accepted
by at most `2^13 - 1 < |E|` challenges. -/
theorem mem_code_of_forall_check {r : ℕ} {c : Fin (r * 128) → Cell}
    (h : ∀ z : E, membershipCheck z c = true) : c ∈ (leanDaErasureCode r).code := by
  by_contra hc
  obtain ⟨i, hi⟩ := not_mem_code_row hc
  have hcard := card_acceptSet_le hi
  have hlt : (acceptSet (matrixRow c i)).card < Fintype.card E := by
    rw [card_E]; omega
  obtain ⟨z₀, -, hz₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := acceptSet (matrixRow c i)) (t := Finset.univ) (by rw [Finset.card_univ]; exact hlt)
  rw [mem_acceptSet] at hz₀
  exact hz₀ ((membershipCheck_iff z₀ c).mp (h z₀) i)

/-- A `K` word's lane determines it (the proof of work's lane). -/
theorem lane_injective : Function.Injective K.lane := fun _ _ h ↦
  BF64.toBitVec_injective (congrArg UInt64.toBitVec h)

/-- **Valid proofs of work**: at most `2^54` of the `2^64` lanes have `10` low zero bits. -/
theorem card_valid_le :
    (Finset.univ.filter fun k : K ↦ powValid k.lane = true).card ≤ 2 ^ 54 := by
  classical
  have hv : ∀ k : K, k ∈ Finset.univ.filter (fun k : K ↦ powValid k.lane = true) →
      k.lane.toNat % 2 ^ 10 = 0 := fun k hk ↦ by
    have := (Finset.mem_filter.mp hk).2
    unfold powValid membershipGrindingBits at this
    exact of_decide_eq_true this
  calc _ ≤ (Finset.range (2 ^ 54)).card := by
        refine Finset.card_le_card_of_injOn (fun k ↦ k.lane.toNat / 2 ^ 10) (fun k _ ↦ ?_)
          (fun a ha b hb hab ↦ ?_)
        · have := k.lane.toNat_lt
          show k.lane.toNat / 2 ^ 10 ∈ (Finset.range (2 ^ 54) : Set ℕ)
          rw [Finset.mem_coe, Finset.mem_range]
          omega
        · have ha' := hv a (Finset.mem_coe.mp ha)
          have hb' := hv b (Finset.mem_coe.mp hb)
          have hab' : a.lane.toNat / 2 ^ 10 = b.lane.toNat / 2 ^ 10 := hab
          have e : a.lane.toNat = b.lane.toNat := by
            have h1 := Nat.div_add_mod a.lane.toNat (2 ^ 10)
            have h2 := Nat.div_add_mod b.lane.toNat (2 ^ 10)
            omega
          exact lane_injective (UInt64.toNat_inj.mp e)
    _ = 2 ^ 54 := Finset.card_range _

/-- **A uniform draw has a valid proof of work and a challenge in `A`** with probability at most
`2^-10 · |A| / 2^128`: the two parts of a draw are independent. -/
theorem prob_valid_accept_le {A : Finset E} (hA : A.card ≤ 2 ^ 13 - 1) :
    Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[powValid x.2.lane = true ∧ x.1 ∈ A] ≤
      (2 ^ 13 - 1) / 2 ^ 138 := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have hf : (Finset.univ.filter fun x : Draw ↦ powValid x.2.lane = true ∧ x.1 ∈ A) =
      A ×ˢ (Finset.univ.filter fun k : K ↦ powValid k.lane = true) := by
    ext x
    simp [and_comm]
  rw [hf, Finset.card_product, Fintype.card_prod, card_E, card_K]
  have hV := card_valid_le
  calc ((A.card * (Finset.univ.filter fun k : K ↦ powValid k.lane = true).card : ℕ) : ℝ≥0∞) /
        ((2 ^ 128 * 2 ^ 64 : ℕ) : ℝ≥0∞)
      ≤ (((2 ^ 13 - 1) * 2 ^ 54 : ℕ) : ℝ≥0∞) / ((2 ^ 128 * 2 ^ 64 : ℕ) : ℝ≥0∞) := by
        gcongr
    _ = (2 ^ 13 - 1) / 2 ^ 138 := by
        rw [show (2 ^ 128 * 2 ^ 64 : ℕ) = 2 ^ 54 * 2 ^ 138 by norm_num,
          show ((2 ^ 13 - 1) * 2 ^ 54 : ℕ) = 2 ^ 54 * (2 ^ 13 - 1) by ring, Nat.cast_mul,
          Nat.cast_mul, ENNReal.mul_div_mul_left _ _ (by simp) (by simp), ENNReal.natCast_sub]
        norm_num

/-- **A uniform draw's proof of work is valid**, and has a challenge in `A`, with the probability
of the one times `|A| / |E|`: the two parts of a draw are independent. -/
theorem prob_valid_accept_eq (A : Finset E) :
    Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[powValid x.2.lane = true ∧ x.1 ∈ A] =
      Pr{let x ← ($ᵗ Draw : ProbComp Draw)}[powValid x.2.lane = true] * (A.card / Fintype.card E) := by
  classical
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
  have hf : (Finset.univ.filter fun x : Draw ↦ powValid x.2.lane = true ∧ x.1 ∈ A) =
      A ×ˢ (Finset.univ.filter fun k : K ↦ powValid k.lane = true) := by
    ext x
    simp [and_comm]
  have hg : (Finset.univ.filter fun x : Draw ↦ powValid x.2.lane = true) =
      Finset.univ ×ˢ (Finset.univ.filter fun k : K ↦ powValid k.lane = true) := by
    ext x
    simp
  rw [hf, hg, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  have hE : (Fintype.card E : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hE' : (Fintype.card E : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  push_cast
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hE) (Or.inl hE')]
  calc ((Fintype.card E : ℝ≥0∞)⁻¹ * (Fintype.card K : ℝ≥0∞)⁻¹) *
        (A.card * (Finset.univ.filter fun k : K ↦ powValid k.lane = true).card)
      = ((Fintype.card E : ℝ≥0∞)⁻¹ * (Fintype.card K : ℝ≥0∞)⁻¹) *
        (Fintype.card E * (Finset.univ.filter fun k : K ↦ powValid k.lane = true).card) *
          ((Fintype.card E : ℝ≥0∞)⁻¹ * A.card) := by
        rw [show ((Fintype.card E : ℝ≥0∞)⁻¹ * (Fintype.card K : ℝ≥0∞)⁻¹) *
            (Fintype.card E * (Finset.univ.filter fun k : K ↦ powValid k.lane = true).card) *
            ((Fintype.card E : ℝ≥0∞)⁻¹ * A.card) =
            ((Fintype.card E : ℝ≥0∞)⁻¹ * (Fintype.card K : ℝ≥0∞)⁻¹) *
            ((Finset.univ.filter fun k : K ↦ powValid k.lane = true).card * A.card) *
            ((Fintype.card E : ℝ≥0∞) * (Fintype.card E : ℝ≥0∞)⁻¹) by ring,
          ENNReal.mul_inv_cancel hE hE', mul_one]
        ring
    _ = _ := rfl

end LeanDa
end

end

-- LeanDa/RpmScheme.lean
section

@[expose] public section

/-!
# LeanDA's hashing and challenges over oracles

The definitions of `LeanDa.Scheme` take the hash `H` and the sponge's permutation `P` as
functions; over pure ones they are the scheme's own (`verifyCellM_id`). Over EthLib's random
oracles with duplexing calls, every permutation call of the challenges' sponge is a duplexing call
of Keccak-256 (EthLib's `Hash.Keccak.IsDuplexCall256`): the seeded sponge overwrites eight lanes of
the zero state, and each nonce sixteen lanes of the seeded answer
(`duplexP_membershipChallengeR`). That is the discipline of EthLib's transfer
(`Hash.Keccak.keccak256_prEvent_duplexGame_le`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open EthLib.Cryptography.Sponge
open EthLib.Cryptography.Hash.Keccak (IsDuplexCall256 isDuplexCall256_iff lanes4BytesEquiv)
open LeanVM.Protocol.Compile (seedInput challengeOf dsPowNonce)

namespace LeanDa

/-! ## The challenges and the openings' verification, over oracles -/

section Pure

variable (H : List UInt8 → Vector UInt8 32)

theorem walkM_id (idx : ℕ) (node : Vector UInt8 32) (path : List (Vector UInt8 32)) :
    walkMWithHash (m := Id) (fun a ↦ pure (H a)) idx node path = walk H idx node path := by
  induction path generalizing idx node with
  | nil => rfl
  | cons s rest ih =>
    simp only [walkMWithHash, walk, apply_ite H]
    exact ih _ _

/-- **Over a pure function, the verification is `verifyCell`.** -/
theorem verifyCellM_id (r : ℕ) (com : Vector UInt8 32) (p : Fin (r * 128)) (x : Cell)
    (τ : ByteOpening) :
    verifyCellMWithHash (m := Id) (fun a ↦ pure (H a)) r com p x τ = verifyCell H r com p x τ := by
  simp only [verifyCellMWithHash, verifyCell, walkM_id, cellDigestWithHash]
  rfl

end Pure

/-! ## The duplex discipline of the challenges -/

/-- **One step of the nonce search over duplexing calls**: the call at the nonce's state, then a
valid proof of work returns the ground challenge, and otherwise the search goes on. -/
theorem grindWith_succ (y : State) (nonce fuel : ℕ) :
    grindWith (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32)) ⟨y, [], none⟩ nonce
        (fuel + 1) =
      duplexCallQuery (LeanVM.Protocol.Compile.duplexInput
          ⟨y, [(LeanVM.Protocol.Verifier.eOfNat nonce, dsPowNonce)], none⟩) >>= fun o ↦
        if powValid (o.get 2) then pure (some (challengeOf o))
        else grindWith (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32))
          ⟨y, [], none⟩ (nonce + 1) fuel := by
  simp only [grindWith, LeanVM.Protocol.Compile.absorbNonce, LeanVM.Protocol.Compile.absorb,
    LeanVM.Protocol.Compile.duplex, LeanVM.Protocol.Compile.squeeze,
    LeanVM.Protocol.Compile.rateScalars, List.length_nil, List.nil_append, bind_assoc,
    pure_bind]
  simp

/-- **The nonce search follows the duplex discipline**: each nonce's call keeps lanes `16 … 24`
of the seeded answer `y`, an earlier answer. -/
theorem duplexP_grindR (y : State) : ∀ (fuel nonce : ℕ) (hist : List State), y ∈ hist →
    DuplexCallsRomP IsDuplexCall256
      (grindWith (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32)) ⟨y, [], none⟩ nonce
        fuel) hist (fun _ hist' ↦ hist ⊆ hist')
  | 0, _, hist, _ => List.Subset.refl hist
  | fuel + 1, nonce, hist, hy => by
    rw [grindWith_succ]
    refine (duplexCallsRomP_call_bind _ _ _ _).mpr ⟨?_, fun o ↦ ?_⟩
    · refine isDuplexCall256_iff.mpr ⟨y, List.mem_cons_of_mem _ hy, fun i hi ↦ ?_⟩
      simp [LeanVM.Protocol.Compile.duplexInput, show ¬ i.val < 16 by omega]
    · split
      · exact List.subset_cons_self _ _
      · exact (duplexP_grindR y fuel (nonce + 1) (o :: hist) (List.mem_cons_of_mem _ hy)).mono
          fun _ _ hs ↦ List.Subset.trans (List.subset_cons_self _ _) hs

/-- **The challenge's sponge follows the duplex discipline**: its first call overwrites eight lanes
of the zero state, and each nonce's call the rate of the seeded answer. -/
theorem duplexP_membershipChallengeR (root : Vector UInt8 32) (hist : List State) :
    DuplexCallsRomP IsDuplexCall256
      (membershipChallengeMWithHash hR (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32))
        root) hist (fun _ hist' ↦ hist ⊆ hist') := by
  unfold membershipChallengeMWithHash
  refine (duplexCallsRomP_hash_bind _ _ _ _).mpr fun iv ↦ ?_
  refine (duplexCallsRomP_call_bind _ _ _ _).mpr ⟨⟨State.zero, List.mem_cons_self, 8,
    by omega, _, rfl⟩, fun y ↦ ?_⟩
  exact (duplexP_grindR y _ _ (y :: hist) List.mem_cons_self).mono
    fun _ _ hs ↦ List.Subset.trans (List.subset_cons_self _ _) hs

end LeanDa
end

end

-- LeanDa/RpmDuplex.lean
section

@[expose] public section

/-!
# LeanDA's challenges as a seeded duplex

The challenge's sponge (`membershipChallengeMWithHash`, and the draws of all its nonces,
`membershipChallengeVecM`) over EthLib's duplexing calls is a seeded duplex in the sense of
EthLib's `Sponge.SeededDuplex` (`daDuplex`, `2^64 + 1` labels): a root's derivation starts at
the seeded sponge of the label's hash and the root (`daFirst`), label `j` writes the nonce `j - 1`
and its tag over the rate of the seeded answer (`daNext`), and a draw is the three lanes `0 … 2`
of an answer (`out`: the challenge and the proof of work). The first states have the zero
capacity, and a nonce keeps lanes `16 … 24` of the seeded answer: `576` bits, so a uniform rest
has a given capacity with probability `2^-576` (`daDuplex_cap`). Over the duplexing calls, the
draws are the duplex's challenges (`membershipChallengeVecM_eq_chalP`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open EthLib.Cryptography.Sponge EthLib.Cryptography.Sponge.SeededDuplex
open scoped ENNReal

namespace LeanDa

/-- **A capacity is hit with probability `2^-576`.** -/
theorem daDuplex_cap (c : DaCp) :
    Pr{let w ← ($ᵗ DaW : ProbComp DaW)}[daDuplex.capW w = c] ≤ (2 ^ 576 : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have hf : (Finset.univ.filter fun w : DaW ↦ daDuplex.capW w = c) =
      (Finset.univ : Finset (Fin 13 → UInt64)) ×ˢ {c} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton]
    exact Iff.rfl
  have hU : Fintype.card UInt64 = 2 ^ 64 := by
    rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt64]
  simp only [hf, Finset.card_product, Finset.card_singleton, mul_one, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hU, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have h576 : ((2 : ℝ≥0∞) ^ 64) ^ 9 = 2 ^ 576 := by rw [← pow_mul]
  have ha : ((2 : ℝ≥0∞) ^ 64) ^ 13 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by norm_num))
  have ha' : ((2 : ℝ≥0∞) ^ 64) ^ 13 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  refine le_of_eq ?_
  rw [h576, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl ha) (Or.inl ha'),
    mul_comm (((2 : ℝ≥0∞) ^ 64) ^ 13)⁻¹, mul_assoc, ENNReal.inv_mul_cancel ha ha', mul_one]

/-! ## The challenges over the duplexing calls are the duplex's -/

theorem daDuplex_out (y : State) : daDuplex.out y = drawOfState y := rfl

/-- Over the duplexing calls, the nonces' draws are the duplex's branches. -/
theorem branchDrawsM_eq_mapM (y : State) : ∀ js : List (Fin nLabels),
    branchDrawsM (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32)) y js =
      js.mapM fun j ↦ daDuplex.out <$> duplexCallQuery (Msg := ByteArray)
        (Dg := Vector UInt8 32) (daDuplex.next j y)
  | [] => rfl
  | j :: js => by
    simp only [branchDrawsM, List.mapM_cons, branchDrawsM_eq_mapM y js, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply, daDuplex_out]
    rfl

/-- **Over the duplexing calls, LeanDA's draws are the duplex's challenges** (`n = nLabels`): the
seeded sponge's answer at `daFirst root iv`, then each nonce's at `daNext`. -/
theorem membershipChallengeVecM_eq_chalP (root : Vector UInt8 32) :
    membershipChallengeVecM hR (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32)) root =
      drawsVec <$> daDuplex.challenges root := by
  unfold membershipChallengeVecM challenges
  simp only [map_bind, map_pure, branchDrawsM_eq_mapM]
  rfl

end LeanDa
end

end

-- LeanDa/RpmGames.lean
section

@[expose] public section

/-!
# The verifier's oracle programs through simulations

The verifier's oracle programs are written for any monad, so they commute with a monad morphism
such as a simulation (`grindM_map`, `membershipChallengeM_map`, `walkM_map`, `verifyCellM_map`,
`merkleRootM_map`, `commitCellsM_map`). Over EthLib's random oracles with duplexing calls, a
duplexing call read as a forward query (EthLib's `Sponge.Duplex.toOne`) gives back the programs
over the hash oracle and `π` (`toK`, `toK_membershipChallengeM`, `toK_commitCellsM`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec PqDas
open EthLib.Cryptography.Sponge EthLib.Cryptography.Indifferentiability

namespace LeanDa

/-! ## Oracle programs through a monad morphism -/

section Map

variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : List UInt8 → m (Vector UInt8 32)) (P : State → m State)

include hpure hbind

/-- **The nonce search through a monad morphism.** -/
theorem grindM_map (s : LeanVM.Protocol.Compile.Sponge) : ∀ (fuel nonce : ℕ),
    φ (grindWith P s nonce fuel) = grindWith (fun L ↦ φ (P L)) s nonce fuel
  | 0, _ => hpure _
  | fuel + 1, nonce => by
    simp only [grindWith, LeanVM.Protocol.Compile.absorbNonce, LeanVM.Protocol.Compile.absorb,
      LeanVM.Protocol.Compile.duplex, LeanVM.Protocol.Compile.squeeze, bind_assoc, pure_bind,
      hbind, hpure, apply_ite φ, grindM_map s fuel (nonce + 1)]

/-- **The challenge's sponge through a monad morphism.** -/
theorem membershipChallengeM_map (root : Vector UInt8 32) :
    φ (membershipChallengeMWithHash H P root) =
      membershipChallengeMWithHash (fun a ↦ φ (H a)) (fun L ↦ φ (P L)) root := by
  simp only [membershipChallengeMWithHash, hbind, grindM_map φ hpure hbind P]

theorem walkM_map (idx : ℕ) (node : Vector UInt8 32) (path : List (Vector UInt8 32)) :
    φ (walkMWithHash H idx node path) = walkMWithHash (fun a ↦ φ (H a)) idx node path := by
  induction path generalizing idx node with
  | nil => exact hpure _
  | cons s rest ih =>
    simp only [walkMWithHash, hbind, ih]

theorem verifyCellM_map (r : ℕ) (com : Vector UInt8 32) (p : Fin (r * 128)) (x : Cell)
    (τ : ByteOpening) :
    φ (verifyCellMWithHash H r com p x τ) = verifyCellMWithHash (fun a ↦ φ (H a)) r com p x τ := by
  simp only [verifyCellMWithHash, hbind, hpure, walkM_map φ hpure hbind]

theorem merkleRootM_map (d : ℕ) : ∀ f : ℕ → m (Vector UInt8 32),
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
theorem commitCellsM_map {r : ℕ} (c : Fin (r * 128) → Cell) :
    φ (commitCellsMWithHash H c) = commitCellsMWithHash (fun a ↦ φ (H a)) c := by
  have hb : (fun i ↦ φ (blobRootMWithHash H c i)) = blobRootMWithHash (fun a ↦ φ (H a)) c := by
    funext i
    simp only [blobRootMWithHash, merkleRootM_map φ hpure hbind, cellLeavesMWithHash]
    rfl
  simp only [commitCellsMWithHash, hbind, merkleRootM_map φ hpure hbind, hb]

end Map

/-! ## Duplexing calls as `π` queries -/

/-- The verifier's oracles as the adversary's: a duplexing call a forward query of `π`. -/
abbrev toK : QueryImpl (DuplexRomSpec ByteArray (Vector UInt8 32) State)
    (OracleComp (GameSpec State ByteArray (Vector UInt8 32))) :=
  Duplex.toOne ∘ₛ duplexRomToGame

theorem toK_hR (a : List UInt8) : simulateQ toK (hR a) = hK a := by
  simp [toK, hR, duplexRomToGame, Duplex.toOne]

theorem toK_pR (x : State) :
    simulateQ toK (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32) x) = pK x := by
  simp [toK, duplexRomToGame, Duplex.toOne]

theorem toK_membershipChallengeM (root : Vector UInt8 32) :
    simulateQ toK (membershipChallengeMWithHash hR
        (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32)) root) =
      membershipChallengeMWithHash hK pK root := by
  rw [membershipChallengeM_map (fun x ↦ simulateQ toK x) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [toK_hR, toK_pR]

theorem toK_verifyCellM (r : ℕ) (com : Vector UInt8 32) (p : Fin (r * 128)) (x : Cell)
    (τ : ByteOpening) :
    simulateQ toK (verifyCellMWithHash hR r com p x τ) = verifyCellMWithHash hK r com p x τ := by
  rw [verifyCellM_map (fun x ↦ simulateQ toK x) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [toK_hR]

theorem toK_commitCellsM {r : ℕ} (c : Fin (r * 128) → Cell) :
    simulateQ toK (commitCellsMWithHash hR c) = commitCellsMWithHash hK c := by
  rw [commitCellsM_map (fun x ↦ simulateQ toK x) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [toK_hR]

end LeanDa
end

end

-- LeanDa/RomHash.lean
section

@[expose] public section

/-!
# Hashing among EthLib's random oracles with duplexing calls

After EthLib's transfer (`Hash.Keccak.keccak256_prEvent_duplexGame_le`), LeanDA's hash is a random
oracle beside the duplexing calls. Here is its hashing there: the climbs' cached inputs
(`walkInputs`, `hashInputs_eq`, `run_walkM`, `run_verifyCellM`) in the hash part of the cache
(VCVio's `QueryCache.fst`), where two openings that verify give a collision (`findCollision_mem`;
EthLib's `Merkle.RandomOracle.Collision`, whose probability `Sponge.prEvent_hashCollision_le`
bounds), and the verifier's duplex discipline (`duplexP_verifyCellM`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec PqDas MeasureTheory
open EthLib.Cryptography.Sponge
open EthLib.Cryptography.Hash.Keccak (IsDuplexCall256)
open scoped ENNReal

namespace LeanDa

/-! ## Hashing in the random-oracle model -/

/-- The hash function a cache gives: its cached answers, `default` elsewhere. -/
def hOf (c : (DuplexOracleSpec ByteArray (Vector UInt8 32) State).QueryCache) (a : List UInt8) :
    Vector UInt8 32 :=
  (c.fst ⟨a.toArray⟩).getD default

theorem hOf_of_le {c c' : (DuplexOracleSpec ByteArray (Vector UInt8 32) State).QueryCache}
    (h : c ≤ c') {a : List UInt8} {d : Vector UInt8 32} (ha : c.fst ⟨a.toArray⟩ = some d) :
    hOf c' a = d := by
  rw [QueryCache.fst_apply] at ha
  simp [hOf, h ha]

/-- A hash query caches its answer. -/
theorem mem_support_run_hR (a : List UInt8)
    (c : (DuplexOracleSpec ByteArray (Vector UInt8 32) State).QueryCache)
    {z : Vector UInt8 32 × (DuplexOracleSpec ByteArray (Vector UInt8 32) State).QueryCache}
    (hz : z ∈ support ((simulateQ (DuplexOracleSpec ByteArray (Vector UInt8 32) State).romImpl
      (hR a)).run c)) :
    c ≤ z.2 ∧ z.2.fst ⟨a.toArray⟩ = some z.1 := by
  have e : hR a = EthLib.Cryptography.queryRight
      (hs := DuplexOracleSpec ByteArray (Vector UInt8 32) State) (.inl ⟨a.toArray⟩) := rfl
  rw [e, EthLib.Cryptography.run_queryRight] at hz
  obtain ⟨h1, h2, -⟩ := EthLib.Cryptography.caches_of_mem_support_randomOracle_run _ c hz
  exact ⟨h1, by rw [QueryCache.fst_apply]; exact h2⟩

/-- The inputs a climb hashes. -/
def walkInputs (H : List UInt8 → Vector UInt8 32) :
    ℕ → Vector UInt8 32 → List (Vector UInt8 32) → List (List UInt8)
  | _, _, [] => []
  | idx, node, s :: rest =>
    (if idx % 2 = 0 then pairBytes node s else pairBytes s node) ::
      walkInputs H (idx / 2) (H (if idx % 2 = 0 then pairBytes node s else pairBytes s node)) rest

theorem walk_cons (H : List UInt8 → Vector UInt8 32) (idx : ℕ) (node s : Vector UInt8 32)
    (rest : List (Vector UInt8 32)) :
    walk H idx node (s :: rest) =
      walk H (idx / 2) (H (if idx % 2 = 0 then pairBytes node s else pairBytes s node)) rest := by
  rw [walk, apply_ite H]

/-- The inputs of an opening's climb are the cell's bytes and the climb's. -/
theorem hashInputs_eq (H : List UInt8 → Vector UInt8 32) (idx : ℕ) (a : List UInt8)
    (path : List (Vector UInt8 32)) :
    hashInputs H idx a path = a :: walkInputs H idx (H a) path := by
  induction path generalizing idx a with
  | nil => rfl
  | cons s rest ih =>
    rw [hashInputs, ih, walkInputs]

/-- **A climb's run**: the cache grows, and in every later cache the climb's result and inputs
are those of the cache's hash function, its inputs cached. -/
theorem run_walkM (idx : ℕ) (node : Vector UInt8 32) (path : List (Vector UInt8 32))
    (c : (DuplexOracleSpec ByteArray (Vector UInt8 32) State).QueryCache)
    {z : Vector UInt8 32 × (DuplexOracleSpec ByteArray (Vector UInt8 32) State).QueryCache}
    (hz : z ∈ support ((simulateQ (DuplexOracleSpec ByteArray (Vector UInt8 32) State).romImpl
      (walkMWithHash hR idx node path)).run c)) :
    c ≤ z.2 ∧ ∀ c', z.2 ≤ c' → z.1 = walk (hOf c') idx node path ∧
      ∀ a ∈ walkInputs (hOf c') idx node path, c'.fst ⟨a.toArray⟩ ≠ none := by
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
      · rw [QueryCache.fst_apply] at hwa ⊢
        rw [(hwz.trans hc') hwa]; simp
      · exact h2 a ha

/-- **An opening's verification run**: the cache grows, and in every later cache the result is
`verifyCell` of the cache's hash function, the opening's hash inputs cached. -/
theorem run_verifyCellM (r : ℕ) (com : Vector UInt8 32) (p : Fin (r * 128)) (x : Cell)
    (τ : ByteOpening) (c : (DuplexOracleSpec ByteArray (Vector UInt8 32) State).QueryCache)
    {z : Bool × (DuplexOracleSpec ByteArray (Vector UInt8 32) State).QueryCache}
    (hz : z ∈ support ((simulateQ (DuplexOracleSpec ByteArray (Vector UInt8 32) State).romImpl
      (verifyCellMWithHash hR r com p x τ)).run c)) :
    c ≤ z.2 ∧ ∀ c', z.2 ≤ c' → z.1 = verifyCell (hOf c') r com p x τ ∧
      ∀ a ∈ hashInputs (hOf c') p (cellBytes x) (τ.path ++ [countBytes r]),
        c'.fst ⟨a.toArray⟩ ≠ none := by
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
    · rw [QueryCache.fst_apply] at hd ⊢
      rw [(hc2.trans hc') hd]; simp
    · exact hin a ha

/-- `findCollision` returns inputs of its two lists, unless it returns two equal ones. -/
theorem findCollision_mem (H : List UInt8 → Vector UInt8 32) (l₁ l₂ : List (List UInt8))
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

/-- A cached answer is the cache's hash. -/
theorem cache_eq_hOf {c : (DuplexOracleSpec ByteArray (Vector UInt8 32) State).QueryCache}
    {a : List UInt8} (h : c.fst ⟨a.toArray⟩ ≠ none) :
    c.fst ⟨a.toArray⟩ = some (hOf c a) := by
  rcases hc : c.fst ⟨a.toArray⟩ with _ | d
  · exact absurd hc h
  · rw [hOf, hc]
    rfl

/-! ## The duplex discipline of the verifier -/

theorem duplexP_walkM (idx : ℕ) (node : Vector UInt8 32) (path : List (Vector UInt8 32))
    (hist : List State) :
    DuplexCallsRomP IsDuplexCall256 (walkMWithHash hR idx node path) hist fun _ _ ↦ True := by
  induction path generalizing idx node with
  | nil => trivial
  | cons s rest ih => exact (duplexCallsRomP_hash_bind _ _ _ _).mpr fun d ↦ ih _ _

theorem duplexP_verifyCellM (r : ℕ) (com : Vector UInt8 32) (p : Fin (r * 128)) (x : Cell)
    (τ : ByteOpening) (hist : List State) :
    DuplexCallsRomP IsDuplexCall256 (verifyCellMWithHash hR r com p x τ) hist fun _ _ ↦ True :=
  (duplexCallsRomP_hash_bind _ _ _ _).mpr fun _ ↦
    (duplexP_walkM _ _ _ hist).bind fun _ _ _ ↦ trivial

end LeanDa
end

end

-- LeanDa/SimWorld.lean
section

@[expose] public section

/-!
# The simulated world: the hash among coins

A helper of the straight-line argument's simulated world (`LeanDa.StraightBound`): the hash among
coins (`hH`, EthLib's `Indifferentiability.RomSpec`), and the probability of `true` (`prT`).

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec PqDas
open EthLib.Cryptography.Sponge EthLib.Cryptography.Indifferentiability
open scoped ENNReal

namespace LeanDa

/-- The hash among coins, LeanDA's bytes as EthLib's message. -/
abbrev hH (a : List UInt8) : OracleComp (RomSpec ByteArray (Vector UInt8 32)) (Vector UInt8 32) :=
  liftM ((RomSpec ByteArray (Vector UInt8 32)).query (.inr ⟨a.toArray⟩))

theorem simulateQ_embH_hH (a : List UInt8) :
    simulateQ (romToDuplexRom (S := State)) (hH a) = hR a := by
  rw [hH, simulateQ_spec_query]
  rfl

/-- The probability that a computation returns `true`. -/
noncomputable abbrev prT (x : ProbComp Bool) : ℝ≥0∞ := Pr{let b ← x}[b = true]

end LeanDa
end

end
