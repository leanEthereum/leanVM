module

public import FORS.TwoOracle.Game
public import Common.Codec

@[expose] public section

/-!
# The material in the XOF table

Over a uniform XOF table and uniform material, writing the material's key and secrets into the
answers of the seed's XOF inputs keeps the table uniform (`evalDist_swap`): the write is the first
component of a bijection of tables and materials, two involutions that exchange the read bytes with
the material's (`swapS` the secrets at the material's `PK.seed`, `swapK` then the key). The written
table carries the material (`swapIn_agreement`) and changes no input that does not name the seed
(`swapIn_other`).
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.TwoOracle

variable [Params]

open SeedModel Crate2 HashSig

attribute [local instance] Classical.propDecidable

/-! ### Bytes at the front of an answer -/

/-- `w` with its first bytes replaced by `bytes`. -/
def putFront (w : XofAnswer) (bytes : List UInt8) : XofAnswer :=
  Vector.ofFn fun i : Fin xofLongBytes => bytes.getD i.val w[i.val]

theorem take_putFront (w : XofAnswer) {bytes : List UInt8} {n : ℕ} (h : bytes.length = n) (hn : n ≤ xofLongBytes) :
    (putFront w bytes).toList.take n = bytes := by
  subst h
  apply List.ext_getElem
  · simp only [List.length_take, Vector.length_toList]
    omega
  · intro i h1 h2
    simp only [putFront, Vector.toList_ofFn, List.getElem_take, List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ h2

theorem putFront_take (w : XofAnswer) (n : ℕ) : putFront w (w.toList.take n) = w := by
  apply Vector.ext
  intro i hi
  simp only [putFront, Vector.getElem_ofFn]
  by_cases hin : i < n
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, Vector.getElem_toList]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem putFront_putFront (w : XofAnswer) {bytes bytes' : List UInt8} (h : bytes.length = bytes'.length) :
    putFront (putFront w bytes) bytes' = putFront w bytes' := by
  apply Vector.ext
  intro i hi
  simp only [putFront, Vector.getElem_ofFn]
  by_cases hin : i < bytes'.length
  · rw [List.getD_eq_getElem _ _ hin, List.getD_eq_getElem _ _ hin]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by omega)]

theorem xofTake_putFront (w : XofAnswer) (k : XofKind) {bytes : List UInt8} (h : bytes.length = xofLength k) :
    xofTake k (putFront w bytes) = bytes :=
  take_putFront w h (xofLength_le k)

theorem tableFn_val (gs : XT) (y : XIn X72) : tableFn gs y.1 = gs y := by
  rw [tableFn, dite_eq_left y.2]

theorem digestsOf_digestsPayload {n : ℕ} (digests : Fin n → Digest) :
    digestsOf n (digestsPayload digests) = digests :=
  digestsOfPayload_digestsPayload digests

/-! ### The low bits of a hash output -/

/-- `v` with its low `144` bits replaced by `d`. -/
def setLow (v : HashOutput) (d : Digest) : HashOutput :=
  BitVec.ofNat hashOutputBits (v.toNat / 2 ^ digestBits * 2 ^ digestBits + d.toNat)

theorem setLow_toNat (v : HashOutput) (d : Digest) :
    (setLow v d).toNat = v.toNat / 2 ^ digestBits * 2 ^ digestBits + d.toNat := by
  rw [setLow, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hv := v.isLt
  have hd := d.isLt
  have hsplit : 2 ^ hashOutputBits = 2 ^ (hashOutputBits - digestBits) * 2 ^ digestBits := by
    rw [← pow_add]
    rfl
  have hq : v.toNat / 2 ^ digestBits < 2 ^ (hashOutputBits - digestBits) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hsplit]
    exact hv
  have : (v.toNat / 2 ^ digestBits + 1) * 2 ^ digestBits ≤ 2 ^ hashOutputBits := by
    rw [hsplit]
    exact Nat.mul_le_mul_right _ hq
  rw [Nat.add_mul, one_mul] at this
  omega

theorem truncateHash_setLow (v : HashOutput) (d : Digest) : truncateHash (setLow v d) = d := by
  apply BitVec.eq_of_toNat_eq
  rw [Det.truncateHash_toNat, setLow_toNat, show (2 : ℕ) ^ digestBits = 2 ^ 144 from rfl, Nat.mul_comm,
    Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt d.isLt

theorem setLow_setLow_truncateHash (v : HashOutput) (d : Digest) :
    setLow (setLow v d) (truncateHash v) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [setLow_toNat, setLow_toNat, Det.truncateHash_toNat, show (2 : ℕ) ^ digestBits = 2 ^ 144 from rfl]
  have hd : d.toNat < 2 ^ 144 := d.isLt
  have h1 : (v.toNat / 2 ^ 144 * 2 ^ 144 + d.toNat) / 2 ^ 144 = v.toNat / 2 ^ 144 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hd, Nat.zero_add]
  rw [h1, Nat.mul_comm, Nat.div_add_mod]

/-! ### The secrets' inputs -/

/-- A secrets' XOF call: a one-time key's or a FORS tree's. -/
abbrev Slot := (Layer × TreeIndex × LeafIndex) ⊕ (Index × FTree)

/-- The XOF input of a secrets' call. -/
def slotInput (parameter : PublicParameter) (seed : MasterSeed) : Slot → HashInput
  | .inl (lay, tree, leaf) => otsInput parameter lay tree leaf seed
  | .inr (index, κ) => forsInput parameter index κ seed

theorem slotInput_injective (parameter : PublicParameter) (seed : MasterSeed) :
    Function.Injective (slotInput parameter seed) := by
  rintro (⟨l, t, e⟩ | ⟨i, κ⟩) (⟨l', t', e'⟩ | ⟨i', κ'⟩) h <;>
    have hd := (keygenInput_injective h).2.1 <;> simp_all

theorem slotInput_namesSeed (parameter : PublicParameter) (seed : MasterSeed) (s : Slot) :
    NamesSeed seed (slotInput parameter seed s) := by
  rcases s with ⟨_, _, _⟩ | ⟨_, _⟩ <;> exact namesSeed_keygenHashInput _ _ _

/-- The kind of a secrets' call. -/
def slotKind : Slot → XofKind
  | .inl _ => .oneTimeKey
  | .inr _ => .forsTree

/-- The bytes of the secrets of a call, each the truncation of the material's value. -/
def slotPayload (outs : SecretOutputs) : Slot → List UInt8
  | .inl (lay, tree, leaf) => digestsPayload fun chain => truncateHash (outs (.inl (lay, tree, leaf, chain)))
  | .inr (index, κ) => digestsPayload fun leaf => truncateHash (outs (.inr (.inl (index, κ, leaf))))

theorem slotPayload_length (outs : SecretOutputs) (s : Slot) : (slotPayload outs s).length = xofLength (slotKind s) := by
  rcases s with ⟨_, _, _⟩ | ⟨_, _⟩ <;> exact digestsPayload_length _

/-- The material's secrets with the low bits read from the table's secrets' calls. -/
def outsOf (gs : XT) (parameter : PublicParameter) (seed : MasterSeed) (outs : SecretOutputs) :
    SecretOutputs
  | .inl (lay, tree, leaf, chain) => setLow (outs (.inl (lay, tree, leaf, chain)))
      (digestsOf numChains (xofTake .oneTimeKey (tableFn gs (otsInput parameter lay tree leaf seed))) chain)
  | .inr (.inl (index, κ, leaf)) => setLow (outs (.inr (.inl (index, κ, leaf))))
      (digestsOf (2 ^ forsHeight) (xofTake .forsTree (tableFn gs (forsInput parameter index κ seed))) leaf)
  | .inr (.inr level) => outs (.inr (.inr level))

/-- The table with the material's secrets written at the secrets' calls of `parameter`. -/
noncomputable def tableS (gs : XT) (parameter : PublicParameter) (seed : MasterSeed) (outs : SecretOutputs) :
    XT := fun y =>
  if h : ∃ s, slotInput parameter seed s = y.1 then putFront (gs y) (slotPayload outs (Classical.choose h))
  else gs y

theorem tableS_slot (gs : XT) (parameter : PublicParameter) (seed : MasterSeed) (outs : SecretOutputs)
    (s : Slot) : tableFn (tableS gs parameter seed outs) (slotInput parameter seed s) =
      putFront (tableFn gs (slotInput parameter seed s)) (slotPayload outs s) := by
  have hx : X72 (slotInput parameter seed s) := (slotInput_namesSeed parameter seed s).1
  have h : ∃ s', slotInput parameter seed s' = slotInput parameter seed s := ⟨s, rfl⟩
  rw [tableFn, dite_eq_left hx, tableS, dite_eq_left h, slotInput_injective parameter seed
    (Classical.choose_spec h), tableFn, dite_eq_left hx]

theorem tableS_other (gs : XT) (parameter : PublicParameter) (seed : MasterSeed) (outs : SecretOutputs)
    (y : XIn X72) (hy : ∀ s, slotInput parameter seed s ≠ y.1) : tableS gs parameter seed outs y = gs y := by
  rw [tableS, dite_eq_right fun ⟨s, hs⟩ => hy s hs]

/-- **The secrets' exchange**, at the material's `PK.seed`. -/
noncomputable def swapS (seed : MasterSeed) (pair : XT × Material) : XT × Material :=
  (tableS pair.1 (parameter pair.2) seed pair.2.2,
    (pair.2.1, outsOf pair.1 (parameter pair.2) seed pair.2.2))

theorem outsOf_tableS (gs : XT) (parameter : PublicParameter) (seed : MasterSeed) (outs : SecretOutputs) :
    outsOf (tableS gs parameter seed outs) parameter seed (outsOf gs parameter seed outs) = outs := by
  have hread : ∀ s, xofTake (slotKind s) (tableFn (tableS gs parameter seed outs) (slotInput parameter seed s)) =
      slotPayload outs s := fun s => by
    rw [tableS_slot, xofTake_putFront _ _ (slotPayload_length outs s)]
  funext p
  rcases p with ⟨lay, tree, leaf, chain⟩ | ⟨index, κ, leaf⟩ | level
  · have h := hread (.inl (lay, tree, leaf))
    simp only [slotInput, slotKind, slotPayload] at h
    simp only [outsOf, h, digestsOf_digestsPayload]
    exact setLow_setLow_truncateHash _ _
  · have h := hread (.inr (index, κ))
    simp only [slotInput, slotKind, slotPayload] at h
    simp only [outsOf, h, digestsOf_digestsPayload]
    exact setLow_setLow_truncateHash _ _
  · rfl

theorem slotPayload_outsOf (gs : XT) (parameter : PublicParameter) (seed : MasterSeed) (outs : SecretOutputs)
    (s : Slot) : slotPayload (outsOf gs parameter seed outs) s =
      xofTake (slotKind s) (tableFn gs (slotInput parameter seed s)) := by
  have hlen : ∀ k w, (xofTake k w).length = xofLength k := fun k w => by
    simp only [xofTake, List.length_take, Vector.length_toList]
    exact Nat.min_eq_left (xofLength_le k)
  rcases s with ⟨lay, tree, leaf⟩ | ⟨index, κ⟩
  · simp only [slotPayload, outsOf, truncateHash_setLow, slotInput, slotKind]
    exact digestsPayload_digestsOfPayload (hlen _ _)
  · simp only [slotPayload, outsOf, truncateHash_setLow, slotInput, slotKind]
    exact digestsPayload_digestsOfPayload (hlen _ _)

theorem tableS_tableS (gs : XT) (parameter : PublicParameter) (seed : MasterSeed) (outs : SecretOutputs) :
    tableS (tableS gs parameter seed outs) parameter seed (outsOf gs parameter seed outs) = gs := by
  funext y
  by_cases hy : ∃ s, slotInput parameter seed s = y.1
  · obtain ⟨s, hs⟩ := hy
    have h1 : tableFn (tableS (tableS gs parameter seed outs) parameter seed (outsOf gs parameter seed outs))
        (slotInput parameter seed s) = tableFn gs (slotInput parameter seed s) := by
      rw [tableS_slot, tableS_slot, putFront_putFront _ (by rw [slotPayload_length, slotPayload_length]),
        slotPayload_outsOf, xofTake, putFront_take]
    rwa [hs, tableFn_val, tableFn_val] at h1
  · have hy' : ∀ s, slotInput parameter seed s ≠ y.1 := fun s hs => hy ⟨s, hs⟩
    rw [tableS_other _ _ _ _ y hy', tableS_other _ _ _ _ y hy']

theorem swapS_involutive (seed : MasterSeed) : Function.Involutive (swapS seed) := by
  rintro ⟨gs, ⟨keys, outs⟩⟩
  simp only [swapS]
  rw [show parameter (keys, outsOf gs (parameter (keys, outs)) seed outs) = parameter (keys, outs) from rfl,
    tableS_tableS, outsOf_tableS]

/-! ### The key -/

/-- The value of 18 little-endian bytes. -/
def digestOfBytes (bytes : List UInt8) : Digest := ofLittleEndianBytes 18 bytes

/-- The value of 32 little-endian bytes. -/
def outputOfBytes (bytes : List UInt8) : HashOutput := ofLittleEndianBytes 32 bytes

theorem digestOfBytes_bytes (d : Digest) : digestOfBytes (littleEndianBytes 18 d) = d :=
  ofLittleEndianBytes_littleEndianBytes 18 d

theorem outputOfBytes_bytes (v : HashOutput) : outputOfBytes (littleEndianBytes 32 v) = v :=
  ofLittleEndianBytes_littleEndianBytes 32 v

theorem bytes_digestOfBytes {bytes : List UInt8} (h : bytes.length = 18) :
    littleEndianBytes 18 (digestOfBytes bytes) = bytes :=
  littleEndianBytes_ofLittleEndianBytes h

theorem bytes_outputOfBytes {bytes : List UInt8} (h : bytes.length = 32) :
    littleEndianBytes 32 (outputOfBytes bytes) = bytes :=
  littleEndianBytes_ofLittleEndianBytes h

theorem length_bytes18 (d : Digest) : (littleEndianBytes 18 d).length = 18 := by simp [littleEndianBytes]

theorem length_bytes32 (v : HashOutput) : (littleEndianBytes 32 v).length = 32 := by simp [littleEndianBytes]

/-- The key derivation's bytes of a material: `PK.seed`, then `SK.prf`. -/
def keysPayload (material : Material) : List UInt8 :=
  littleEndianBytes 18 (truncateHash material.1.1) ++ littleEndianBytes 32 material.1.2

theorem keysPayload_length (material : Material) : (keysPayload material).length = xofLength .keys := by
  rw [keysPayload, List.length_append, length_bytes18, length_bytes32]
  rfl

/-- The material's key with its read bits taken from the key derivation's bytes `bytes`. -/
def keysOf (bytes : List UInt8) (keys : HashOutput × HashOutput) : HashOutput × HashOutput :=
  (setLow keys.1 (digestOfBytes (bytes.take 18)), outputOfBytes ((bytes.drop 18).take 32))

/-- The table with the material's key written at the key derivation. -/
noncomputable def tableK (gs : XT) (seed : MasterSeed) (material : Material) : XT := fun y =>
  if y.1 = keyDerivationInput seed then putFront (gs y) (keysPayload material) else gs y

/-- **The key's exchange.** -/
noncomputable def swapK (seed : MasterSeed) (pair : XT × Material) : XT × Material :=
  (tableK pair.1 seed pair.2,
    (keysOf (xofTake .keys (tableFn pair.1 (keyDerivationInput seed))) pair.2.1, pair.2.2))

theorem keyDerivation_x72 (seed : MasterSeed) : X72 (keyDerivationInput seed) :=
  (namesSeed_keyDerivationInput seed).1

theorem tableK_key (gs : XT) (seed : MasterSeed) (material : Material) :
    tableFn (tableK gs seed material) (keyDerivationInput seed) =
      putFront (tableFn gs (keyDerivationInput seed)) (keysPayload material) := by
  rw [tableFn, dite_eq_left (keyDerivation_x72 seed), tableK, ite_eq_left rfl, tableFn,
    dite_eq_left (keyDerivation_x72 seed)]

theorem tableK_other (gs : XT) (seed : MasterSeed) (material : Material) (y : XIn X72)
    (hy : y.1 ≠ keyDerivationInput seed) : tableK gs seed material y = gs y := by
  rw [tableK, ite_eq_right hy]

theorem keysPayload_keysOf (bytes : List UInt8) (hb : bytes.length = xofLength .keys) (keys : HashOutput × HashOutput)
    (outs : SecretOutputs) : keysPayload (keysOf bytes keys, outs) = bytes := by
  have hb' : bytes.length = 50 := hb
  simp only [keysPayload, keysOf, truncateHash_setLow]
  rw [bytes_digestOfBytes (by simp [hb']), bytes_outputOfBytes (by simp [hb'])]
  conv_rhs => rw [← List.take_append_drop 18 bytes]
  congr 1
  exact List.take_of_length_le (by simp [hb'])

theorem keysOf_keysPayload (keys : HashOutput × HashOutput) (outs : SecretOutputs) (bytes : List UInt8) :
    keysOf (keysPayload (keys, outs)) (keysOf bytes keys) = keys := by
  have h18 := length_bytes18 (truncateHash keys.1)
  simp only [keysOf, keysPayload, List.take_left' h18, List.drop_left' h18,
    List.take_of_length_le (le_of_eq (length_bytes32 keys.2)), digestOfBytes_bytes, outputOfBytes_bytes,
    setLow_setLow_truncateHash]

theorem swapK_involutive (seed : MasterSeed) : Function.Involutive (swapK seed) := by
  rintro ⟨gs, keys, outs⟩
  have hb : (xofTake .keys (tableFn gs (keyDerivationInput seed))).length = xofLength .keys := by
    simp only [xofTake, List.length_take, Vector.length_toList]
    exact Nat.min_eq_left (xofLength_le _)
  simp only [swapK, tableK_key, xofTake_putFront _ _ (keysPayload_length _), keysOf_keysPayload]
  refine Prod.ext ?_ rfl
  funext y
  dsimp only
  by_cases hy : y.1 = keyDerivationInput seed
  · rw [tableK, ite_eq_left hy, tableK, ite_eq_left hy,
      putFront_putFront _ (by rw [keysPayload_length, keysPayload_length]), keysPayload_keysOf _ hb, xofTake,
      ← tableFn_val gs y, hy, putFront_take]
  · rw [tableK_other _ _ _ y hy, tableK_other _ _ _ y hy]

/-! ### The written table -/

theorem keyDerivationInput_ne_keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed seed' : MasterSeed) : keyDerivationInput seed ≠ keygenHashInput parameter domain seed' := by
  intro h
  have hprefix : bytesLE 18 (digestOfBytes (seedTag ++ List.replicate 6 0 ++ [UInt8.ofNat (layerHeight topLayer)])) =
      seedTag ++ List.replicate 6 0 ++ [UInt8.ofNat (layerHeight topLayer)] :=
    bytes_digestOfBytes (by simp [seedTag])
  rw [keyDerivationInput, ← hprefix] at h
  have hfields := congrArg Adrs.type (fieldInput_injective h).1
  obtain ⟨t, ht, htype⟩ := keygenDomainFields_type domain
  rw [htype, keysFields, makeAdrs_type] at hfields
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> exact absurd hfields (by decide)

theorem tableK_fn_other (gs : XT) (seed : MasterSeed) (material : Material) {x : HashInput}
    (hx : x ≠ keyDerivationInput seed) : tableFn (tableK gs seed material) x = tableFn gs x := by
  unfold tableFn
  split
  · rw [tableK_other _ _ _ _ hx]
  · rfl

/-- **The table with the material written** at the seed's XOF inputs. -/
noncomputable def swapIn (seed : MasterSeed) (gs : XT) (material : Material) : XT :=
  (swapK seed (swapS seed (gs, material))).1

theorem swapIn_eq (seed : MasterSeed) (gs : XT) (material : Material) :
    swapIn seed gs material = tableK (tableS gs (parameter material) seed material.2) seed
      (material.1, outsOf gs (parameter material) seed material.2) := rfl

theorem swapIn_slot (seed : MasterSeed) (gs : XT) (material : Material) (s : Slot) :
    xofTake (slotKind s) (tableFn (swapIn seed gs material) (slotInput (parameter material) seed s)) =
      slotPayload material.2 s := by
  have hne : slotInput (parameter material) seed s ≠ keyDerivationInput seed := by
    rcases s with ⟨_, _, _⟩ | ⟨_, _⟩ <;> exact (keyDerivationInput_ne_keygenHashInput _ _ _ _).symm
  rw [swapIn_eq, tableK_fn_other _ _ _ hne, tableS_slot, xofTake_putFront _ _ (slotPayload_length _ _)]

/-- The written table carries the material. -/
theorem swapIn_agreement (seed : MasterSeed) (gs : XT) (material : Material) :
    XofAgreement (tableFn (swapIn seed gs material)) seed material where
  keys := by
    have h18 := length_bytes18 (truncateHash material.1.1)
    rw [swapIn_eq, tableK_key, xofTake_putFront _ _ (keysPayload_length _)]
    simp only [expandedOf, keysPayload, List.take_left' h18, List.drop_left' h18,
      List.take_of_length_le (le_of_eq (length_bytes32 material.1.2))]
    change (⟨seed, outputOfBytes (littleEndianBytes 32 material.1.2),
      digestOfBytes (littleEndianBytes 18 (truncateHash material.1.1))⟩ : Crate.ExpandedKey) = _
    rw [outputOfBytes_bytes, digestOfBytes_bytes]
    rfl
  ots lay tree leaf := by
    have h := swapIn_slot seed gs material (.inl (lay, tree, leaf))
    simp only [slotInput, slotKind, slotPayload] at h
    rw [h, digestsOf_digestsPayload]
  fors index κ := by
    have h := swapIn_slot seed gs material (.inr (index, κ))
    simp only [slotInput, slotKind, slotPayload] at h
    rw [h, digestsOf_digestsPayload]

/-- The written table changes no input that does not name the seed. -/
theorem swapIn_other (seed : MasterSeed) (gs : XT) (material : Material) (y : XIn X72)
    (hy : ¬NamesSeed seed y.1) : swapIn seed gs material y = gs y := by
  rw [swapIn_eq, tableK_other _ _ _ _ fun h => hy (h ▸ namesSeed_keyDerivationInput seed),
    tableS_other _ _ _ _ _ fun s hs => hy (hs ▸ slotInput_namesSeed _ seed s)]

/-! ### The uniform law -/

noncomputable local instance : SampleableType SecretOutputs := secretOutputsSampleableType

theorem evalDist_sampleMaterial : sampleMaterial =ᵈ ($ᵗ Material : ProbComp Material) := by
  have hkeys := Common.evalDist_independent_uniform_pair (α := HashOutput) (β := HashOutput)
  have hmat := Common.evalDist_independent_uniform_pair (α := HashOutput × HashOutput) (β := SecretOutputs)
  unfold sampleMaterial
  calc _ =ᵈ (do
        let parameterOutput ← $ᵗ HashOutput
        let prf ← $ᵗ HashOutput
        let outputs ← $ᵗ SecretOutputs
        pure ((parameterOutput, prf), outputs) : ProbComp Material) :=
        EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_bind_swap _ _ _
    _ = ((do
        let parameterOutput ← $ᵗ HashOutput
        let prf ← $ᵗ HashOutput
        pure (parameterOutput, prf)) >>= fun keys =>
          ($ᵗ SecretOutputs) >>= fun outputs => (pure (keys, outputs) : ProbComp Material)) := by
        simp only [bind_assoc, pure_bind]
    _ =ᵈ (($ᵗ (HashOutput × HashOutput)) >>= fun keys =>
          ($ᵗ SecretOutputs) >>= fun outputs => (pure (keys, outputs) : ProbComp Material)) :=
        hkeys.bind_left _
    _ =ᵈ _ := hmat

/-- **The exchange keeps the uniform law**: a uniform XOF table is a uniform table with uniform
material written at the seed's XOF inputs. -/
theorem evalDist_swap (seed : MasterSeed) {β : Type} (G : XT → ProbComp β) :
    (($ᵗ XT : ProbComp XT) >>= G) =ᵈ
      (sampleMaterial >>= fun material => ($ᵗ XT : ProbComp XT) >>= fun gs => G (swapIn seed gs material)) := by
  have hσ : Function.Bijective (swapK seed ∘ swapS seed) :=
    (swapK_involutive seed).bijective.comp (swapS_involutive seed).bijective
  have hpair : ∀ L : XT × Material → ProbComp β, (do
      let gs ← ($ᵗ XT : ProbComp XT)
      let material ← ($ᵗ Material : ProbComp Material)
      L (gs, material)) =ᵈ (($ᵗ (XT × Material) : ProbComp (XT × Material)) >>= L) := by
    intro L
    calc _ = ((do
          let gs ← ($ᵗ XT : ProbComp XT)
          let material ← ($ᵗ Material : ProbComp Material)
          pure (gs, material)) >>= L) := by simp only [bind_assoc, pure_bind]
      _ =ᵈ _ := (Common.evalDist_independent_uniform_pair (α := XT) (β := Material)).bind_left L
  have hmap := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (α := XT × Material) (β := XT × Material) hσ
  symm
  calc _ =ᵈ (($ᵗ Material : ProbComp Material) >>= fun material => ($ᵗ XT : ProbComp XT) >>= fun gs =>
        G ((swapK seed ∘ swapS seed) (gs, material)).1) := evalDist_sampleMaterial.bind_left _
    _ =ᵈ (($ᵗ XT : ProbComp XT) >>= fun gs => ($ᵗ Material : ProbComp Material) >>= fun material =>
        G ((swapK seed ∘ swapS seed) (gs, material)).1) := OracleComp.EvalDistEq.bind_bind_swap _ _ _
    _ =ᵈ (($ᵗ (XT × Material) : ProbComp (XT × Material)) >>= fun pair => G ((swapK seed ∘ swapS seed) pair).1) :=
        hpair fun pair => G ((swapK seed ∘ swapS seed) pair).1
    _ = (((swapK seed ∘ swapS seed) <$> ($ᵗ (XT × Material) : ProbComp (XT × Material))) >>= fun pair =>
        G pair.1) := by rw [bind_map_left]
    _ =ᵈ (($ᵗ (XT × Material) : ProbComp (XT × Material)) >>= fun pair => G pair.1) := hmap.bind_left _
    _ =ᵈ (($ᵗ XT : ProbComp XT) >>= fun gs => ($ᵗ Material : ProbComp Material) >>= fun _ => G gs) :=
        (hpair fun pair => G pair.1).symm
    _ =ᵈ _ := EvalDistEq.bind_right _ fun gs => OracleComp.EvalDistEq.bind_const _ _

end FORS.Security.TwoOracle
