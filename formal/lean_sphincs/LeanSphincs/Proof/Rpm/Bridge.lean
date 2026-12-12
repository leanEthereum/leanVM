module

public import LeanSphincs.Proof.Rpm.TwoHashes
public import LeanSphincs.Proof.Rom.Game
public import LeanSphincs.Proof.Reduction.Natural
public import LeanSphincs.Proof.Scheme.Bytes

public import LeanSphincs.Proof.Transfer.AdvBudget
@[expose] public section

/-! The random-oracle theorems in the form of the transfer: the library's game is the transfer's generic
experiment for `scheme` (`experiment_eq`), so `bits` bits of security at the adversary's own count are its
hypothesis (`romBoundOwn_of_bits`). `shakeXofReading` states how SHAKE256 is read in the two models. -/

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

namespace leanSphincs.Rpm

variable [Params]

/-! ## The reading of SHAKE256 -/

/-- `n` bytes as a little-endian number of `8 n` bits: byte `i` is bits `8 i … 8 i + 7`. -/
def bytesEquivBitVec (n : ℕ) : Vector UInt8 n ≃ BitVec (8 * n) :=
  (arrayVectorEquivFin UInt8 n).trans <|
    (Equiv.arrowCongr (Equiv.refl _) uInt8EquivFin).trans <|
      finFunctionFinEquiv.trans <|
        (finCongr (show 256 ^ n = 2 ^ (8 * n) by rw [pow_mul]; norm_num)).trans
          ⟨BitVec.ofFin, BitVec.toFin, fun _ ↦ rfl, fun _ ↦ rfl⟩

omit [Params] in
theorem foldr_bytes_lt : ∀ l : List UInt8,
    l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 < 256 ^ l.length
  | [] => by simp
  | b :: l => by
    have ih := foldr_bytes_lt l
    have hb := b.toNat_lt
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    omega

omit [Params] in
theorem foldr_bytes_take : ∀ (l : List UInt8) (L : ℕ),
    (l.take L).foldr (fun b acc ↦ b.toNat + 256 * acc) 0 =
      l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 % 256 ^ L
  | [], L => by simp
  | b :: l, 0 => by simp [Nat.mod_one]
  | b :: l, L + 1 => by
    have hb := b.toNat_lt
    simp only [List.take_succ_cons, List.foldr_cons, foldr_bytes_take l L, pow_succ]
    rw [Nat.mul_comm (256 ^ L) 256, Nat.mod_mul]
    have h1 : (b.toNat + 256 * List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 l) % 256 = b.toNat := by
      omega
    have h2 : (b.toNat + 256 * List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 l) / 256 =
        List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 l := by
      omega
    rw [h1, h2]

omit [Params] in
theorem bytesEquivBitVec_toNat (n : ℕ) (d : Vector UInt8 n) :
    (bytesEquivBitVec n d).toNat = d.toList.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 := by
  have hval : (bytesEquivBitVec n d).toNat =
      ∑ i : Fin n, (d[(i : ℕ)]).toNat * 256 ^ (i : ℕ) := by
    change ((finFunctionFinEquiv
      (fun i : Fin n ↦ uInt8EquivFin (d[(i : ℕ)])) : Fin (256 ^ n)) : ℕ) = _
    rw [finFunctionFinEquiv_apply]
    rfl
  have hsum : ∑ i : Fin n, (d[(i : ℕ)]).toNat * 256 ^ (i : ℕ) =
      ∑ i ∈ Finset.range d.toList.length, (d.toList.getD i 0).toNat * 256 ^ i := by
    rw [Vector.length_toList,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ (d.toList.getD i 0).toNat * 256 ^ i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [List.getD_eq_getElem?_getD]
  rw [hval, hsum, foldr_bytes_eq_sum]

theorem shakeBytes_pos : 0 < shakeBytes := by
  have hn := hashBytes_eq
  have hv := numChains_eq
  have : 36 ≤ max numChains (2 ^ forsHeight) := by rw [hv]; exact le_max_left _ _
  unfold shakeBytes
  rw [hn]
  omega

/-- How SHAKE256 is read in the two models: over the permutation as a little-endian number (`shakeReading`),
with the random oracle as the prefix that a call reads of its answer (`shakePrefix`). The two agree. -/
noncomputable def shakeXofReading :
    XofReading ShakeOutput ShakeRead 136 ((shakeBytes - 1) / 136 + 1) shakeBytes where
  e₂ := bytesEquivBitVec shakeBytes
  len := ShakeRead.bytes
  cut := shakePrefix
  rd := fun _ ↦ shakeReading
  len_le := ShakeRead.bytes_le
  le_blocks := by omega
  rate_pos := by decide
  long_pos := shakeBytes_pos
  cut_eq := fun read w ↦ by
    apply BitVec.eq_of_toNat_eq
    have hlt := foldr_bytes_lt w.toList
    rw [Vector.length_toList] at hlt
    have hpow : (256 : ℕ) ^ read.bytes = 2 ^ (8 * read.bytes) := by rw [pow_mul]; norm_num
    have hle : (256 : ℕ) ^ read.bytes ≤ 2 ^ shakeOutputBits := by
      rw [hpow]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 read.bytes_le)
    rw [shakePrefix_toNat]
    refine Eq.trans (congrArg (· % 2 ^ (8 * read.bytes))
      (bytesEquivBitVec_toNat shakeBytes w)) ?_
    rw [shakeReading, BitVec.toNat_ofNat, foldr_bytes_take, ← hpow]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hle)).symm

/-! ## The library's game is the generic game -/

theorem countedOracle_eq : Game.countedOracle = countedImpl HashOutput ShakeOutput := by
  unfold Game.countedOracle countedImpl
  congr 1
  funext t
  rcases t with _ | _ <;> rfl

open Security.Natural in
/-- The scheme's hash calls answered by the two random oracles. -/
noncomputable def romHom : SchemeHom (OracleComp SchemeHashSpec) (OracleComp HashWorld) where
  map := fun x ↦ simulateQ (hashW shakePrefix) x
  map_pure := fun a ↦ simulateQ_pure _ a
  map_bind := fun x f ↦ simulateQ_bind _ x f
  map_hash := fun input ↦ simulateQ_spec_query (hashW shakePrefix) (.inl input)
  map_shake := fun call ↦ simulateQ_spec_query (hashW shakePrefix) (.inr call)

open Security.Natural in
noncomputable def liftHom : SchemeHom (OracleComp HashesSpec) (OracleComp HashWorld) where
  map := fun x ↦ liftM x
  map_pure := fun a ↦ liftM_pure a
  map_bind := fun x f ↦ liftM_bind x f
  map_hash := fun input ↦ rfl
  map_shake := fun call ↦ by
    show (liftM (shakePrefix call.2 <$>
      (liftM (HashesSpec.query (.inr call.1)) : OracleComp HashesSpec ShakeOutput)) :
        OracleComp HashWorld ShakeOutput) = _
    rw [liftM_map]
    rfl

theorem simulateQ_hashW_keygen (seed : MasterSeed) :
    simulateQ (hashW shakePrefix) (Seeded.keygenFromSeed seed :
        OracleComp SchemeHashSpec (PublicKey × Seeded.SecretKey)) =
      (liftM (Seeded.keygenFromSeed seed : OracleComp HashesSpec (PublicKey × Seeded.SecretKey)) :
        OracleComp HashWorld _) :=
  (romHom.map_keygenFromSeed seed).trans (liftHom.map_keygenFromSeed seed).symm

theorem simulateQ_hashW_sign (sk : Seeded.SecretKey) (message : Message) :
    simulateQ (hashW shakePrefix) (Seeded.sign sk message :
        OracleComp SchemeHashSpec (Option Signature)) =
      (liftM (Seeded.sign sk message : OracleComp HashesSpec (Option Signature)) :
        OracleComp HashWorld _) :=
  (romHom.map_sign sk message).trans (liftHom.map_sign sk message).symm

theorem simulateQ_hashW_keccakOnly {β : Type} (X : OracleComp HashSpec β) :
    simulateQ (hashW shakePrefix) (simulateQ keccakOnly X) =
      (liftM X : OracleComp HashWorld β) := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_bind, liftM_bind]
    simp only [simulateQ_spec_query, keccakOnly, ih]
    rfl

theorem gameCore_eq
    (main : PublicKey → OracleComp (World HashOutput ShakeOutput + SigningSpec) SignedMessage) :
    Game.gameCore ⟨main⟩ = romGame shakePrefix scheme main := by
  simp only [Game.gameCore, romGame, scheme, Transfer.signingOracle, Game.signingOracle,
    simulateQ_hashW_keygen, simulateQ_hashW_sign, simulateQ_hashW_keccakOnly]

theorem experiment_eq
    (main : PublicKey → OracleComp (World HashOutput ShakeOutput + SigningSpec) SignedMessage) :
    Game.experiment ⟨main⟩ = romExperiment shakePrefix scheme main := by
  unfold Game.experiment romExperiment
  rw [countedOracle_eq, gameCore_eq]

/-- The adversary's own hash calls are counted the same way in the library's game and in the transfer. -/
theorem ownHashCost_eq :
    Game.ownHashCost = (advHashCalls : (World HashOutput ShakeOutput + SigningSpec).Domain → ℕ) := by
  funext t
  rcases t with (_ | _) | _ <;> rfl

/-- `bits` bits of security at the adversary's own count in the library's game, with the constant `slack`,
are the transfer's hypothesis for `scheme`, with at most `2^70` hash calls of the honest parties. -/
theorem romBoundOwn_of_bits {bits slack : ℕ} (h : Game.HasSecurityBits bits slack) (maxRequests : ℕ) :
    RomBoundOwn shakePrefix scheme bits slack maxRequests (2 ^ 70) := by
  intro q main hq _ hsupp
  have hown : Game.HasOwnQueryBound ⟨main⟩ q := fun pk ↦ by
    rw [ownHashCost_eq]
    exact hq pk
  have hbound : Game.HasHashQueryBound ⟨main⟩ (q + 2 ^ 70) := by
    intro r hr
    rw [experiment_eq] at hr
    exact hsupp r hr
  have := h q ⟨main⟩ hown hbound
  rw [Game.forgeAdvantage, experiment_eq] at this
  exact this

end leanSphincs.Rpm
