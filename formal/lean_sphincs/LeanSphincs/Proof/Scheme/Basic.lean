module

public import LeanSphincs.Proof.Generic.Definitions
public import LeanSphincs.Proof.Base.Probability
public import LeanSphincs.Scheme.Spec

@[expose] public section

/-!
# The scheme's definitions: what only the proofs use

Facts and definitions over `Proof/Generic/Definitions.lean` that no algorithm of the scheme needs: the values and
bounds of the parameters, the SHAKE256 oracle that answers the longest read and a call as its prefix, the
first digest call, the level of a FORS root, and the two keys.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs

variable [Params]

/-! ### The parameters -/

theorem hashBytes_eq : hashBytes = 18 := Params.code.1

theorem winternitzBits_eq : winternitzBits = 4 := Params.code.2.1

theorem numChains_eq : numChains = 36 := Params.code.2.2.1

theorem targetSum_eq : targetSum = 340 := Params.code.2.2.2

theorem digestBits_eq : digestBits = 144 := by
  rw [digestBits, hashBytes_eq]

theorem digestBits_pos : 0 < digestBits := by
  rw [digestBits_eq]
  decide

theorem digestBits_le_output : digestBits ≤ hashOutputBits := by
  rw [digestBits_eq]
  decide

theorem digestAttemptLimit_lt : digestAttemptLimit < 2 ^ digestBits := by
  rw [digestBits_eq]
  exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem digestAttemptLimit_le : digestAttemptLimit ≤ 2 ^ digestBits := digestAttemptLimit_lt.le

theorem two_pow_digestBits : 2 ^ digestBits = 2 * 2 ^ (digestBits - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel digestBits_pos]

theorem chainLength_eq : chainLength = 16 := by
  rw [chainLength, winternitzBits_eq]
  decide

theorem numChains_mul_winternitzBits : digestBits ≤ numChains * winternitzBits := by
  rw [digestBits_eq, numChains_eq, winternitzBits_eq]

theorem numChains_le : numChains ≤ 96 := by
  rw [numChains_eq]
  decide

theorem numChains_ge : 32 ≤ numChains := by
  rw [numChains_eq]
  decide

theorem chainLength_ge : 4 ≤ chainLength := by
  rw [chainLength_eq]
  decide

theorem two_le_chainLength : 2 ≤ chainLength := by
  rw [chainLength_eq]
  decide

theorem chainLength_le : chainLength ≤ 16 := by
  rw [chainLength_eq]

theorem forsTrees_le_96 : forsTrees ≤ 96 := Params.forsTrees_le.trans numChains_le

/-! ### SHAKE256 as an oracle -/

theorem ShakeRead.bytes_le (read : ShakeRead) : read.bytes ≤ shakeBytes := by
  have hn := hashBytes_eq
  have hv := numChains_eq
  cases read
  · simp only [ShakeRead.bytes, shakeBytes, hn, hv]
    have : 36 ≤ max 36 (2 ^ forsHeight) := le_max_left _ _
    omega
  · exact Nat.mul_le_mul_left _ (le_max_left _ _)
  · exact Nat.mul_le_mul_left _ (le_max_right _ _)
  · refine Nat.mul_le_mul_left _ (le_trans ?_ (le_max_left _ _))
    have := Params.topHeight_le
    have := Params.below_le
    omega

/-- What a call reads of a SHAKE256 answer: its first `read.bytes` bytes, the others zeroed. -/
def shakePrefix (read : ShakeRead) (output : ShakeOutput) : ShakeOutput :=
  BitVec.ofNat shakeOutputBits (output.toNat % 2 ^ (8 * read.bytes))

/-- SHAKE256 as an oracle: a byte string to the bytes of the longest read (`shakeBytes`). -/
abbrev ShakeSpec := HashInput →ₒ ShakeOutput

/-- The two hash functions of the scheme: Keccak-256 and SHAKE256. -/
abbrev HashesSpec := HashSpec + ShakeSpec

/-- A SHAKE256 call over the SHAKE256 oracle: the oracle's answer cut to the bytes read. -/
instance shakeCallOfOracle {m : Type → Type} [Functor m] [HasQuery ShakeSpec m] :
    HasQuery ShakeCallSpec m where
  query call := shakePrefix call.2 <$> HasQuery.query (spec := ShakeSpec) (m := m) call.1

/-! ### The digest calls -/

theorem forsMessageBytes_pos : 0 < forsMessageBytes := by
  have hk := Params.forsTrees_pos
  have ha := Params.forsHeight_ge
  unfold forsMessageBytes
  have : 1 ≤ forsTrees * forsHeight := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem digestCalls_pos : 0 < digestCalls := by
  have := forsMessageBytes_pos
  unfold digestCalls digestBytes
  omega

def firstCall : DigestCall := ⟨0, digestCalls_pos⟩

namespace Concrete

/-- The root's level as a `forsNode` level: `a - 1`. -/
def rootLevel : FLevel := ⟨forsHeight - 1, by have := Params.forsHeight_ge; omega⟩

end Concrete

/-! ### The keys of the two profiles, with the limits of `Scheme/Spec.lean` -/

/-- The standard users' key: `2^10` of the `2^18` leaves of the top layer. -/
abbrev standardUsersKey : Params :=
  .hyper18 (H := 28) (lay := 3) (low := 5) (b := 10) (k := 16) (a := 10) (N := Spec.Profile.limit .standard)

/-- The automated users' key: every leaf of the top layer. -/
abbrev automatedUsersKey : Params :=
  .hyper18 (H := 28) (lay := 3) (low := 5) (b := 18) (k := 16) (a := 10) (N := Spec.Profile.limit .automated)

end leanSphincs
