module

public import LeanSphincs.Proof.Scheme.Bytes
public import LeanSphincs.Proof.Scheme.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Injectivity and separation of the byte inputs of the scheme's hash calls. -/

namespace leanSphincs.Completeness

variable [Params]

/-- Tweakable inputs of different types differ, whatever their parameters and payloads: the type is
byte `n + 9` of every input. -/
theorem fieldInput_ne_of_tag_ne_across (parameter parameter' : PublicParameter)
    {fields1 fields2 : TweakFields} (htag : fields1.type ≠ fields2.type)
    (payload1 payload2 : HashInput) :
    bytesLE hashBytes parameter ++ fieldBytes fields1 ++ payload1 ≠
      bytesLE hashBytes parameter' ++ fieldBytes fields2 ++ payload2 := by
  intro h
  apply htag
  obtain ⟨hprefix, _⟩ := List.append_inj h (by simp [fieldBytes_length, bytesLE_length])
  obtain ⟨_, hfields⟩ := List.append_inj hprefix (by simp [bytesLE_length])
  rw [leanSphincs.fieldBytes_injective hfields]

end leanSphincs.Completeness

namespace leanSphincs.Security

variable [Params]

/-- The prefix `P ‖ ADRS` determines the parameter and the address fields, whatever the payloads. -/
theorem fieldInput_injective {fields fields' : TweakFields}
    {parameter parameter' : PublicParameter} {payload payload' : HashInput}
    (h : bytesLE hashBytes parameter ++ fieldBytes fields ++ payload =
      bytesLE hashBytes parameter' ++ fieldBytes fields' ++ payload') :
    fields = fields' ∧ parameter = parameter' ∧ payload = payload' := by
  obtain ⟨hprefix, hpayload⟩ := List.append_inj h (by simp [fieldBytes_length, bytesLE_length])
  obtain ⟨hparameter, hfields⟩ := List.append_inj hprefix (by simp [bytesLE_length])
  exact ⟨fieldBytes_injective hfields, bytesLE_injective hparameter, hpayload⟩

theorem treeFields_inj {type type' : Nat} {lay lay' : Layer} {tree tree' : TreeIndex}
    {keypair keypair' word2 word2' word3 word3' : Nat}
    (h : treeFields type lay tree keypair word2 word3 = treeFields type' lay' tree' keypair' word2' word3') :
    lay = lay' ∧ tree = tree' ∧ BitVec.ofNat 32 keypair = BitVec.ofNat 32 keypair' ∧
      BitVec.ofNat 32 word2 = BitVec.ofNat 32 word2' ∧ BitVec.ofNat 32 word3 = BitVec.ofNat 32 word3' :=
  ⟨layerAddress_ofNat_injective (congrArg TweakFields.layer h), tree_ofNat_injective (congrArg TweakFields.tree h),
    congrArg TweakFields.keypair h, congrArg TweakFields.word2 h, congrArg TweakFields.word3 h⟩

theorem instanceFields_inj {type type' : Nat} {index index' : Index} {word2 word2' word3 word3' : Nat}
    (h : instanceFields type index word2 word3 = instanceFields type' index' word2' word3') :
    index = index' ∧ BitVec.ofNat 32 word2 = BitVec.ofNat 32 word2' ∧
      BitVec.ofNat 32 word3 = BitVec.ofNat 32 word3' :=
  have ⟨_, htree, hkeypair, h2, h3⟩ := treeFields_inj h
  ⟨instance_injective htree (leaf_ofNat_injective hkeypair), h2, h3⟩

theorem tweakableInput_injective {parameter parameter' : PublicParameter}
    {domain domain' : HashDomain} {payload payload' : HashInput}
    (h : tweakableHashInput parameter domain payload =
      tweakableHashInput parameter' domain' payload') :
    hashDomainFields domain = hashDomainFields domain' ∧
      parameter = parameter' ∧ payload = payload' :=
  fieldInput_injective h

/-! ### FORS addresses -/

theorem child_index_bound {height level index : Nat} (hlevel : level + 1 ≤ height)
    (hindex : index < 2 ^ (height - (level + 1))) :
    2 * index + 1 < 2 ^ (height - level) := by
  have hsub : height - level = height - (level + 1) + 1 := by omega
  rw [hsub, Nat.pow_succ]
  omega

/-- The `word3` of a `FORS_TREE` or `FORS_PRF` address, the tree index `κ 2^(a - z) + j` of a node in
the range of its height `z`, names the tree and the node. -/
theorem forsTreeIndex_ofNat_injective {κ κ' : FTree} {height node node' : Nat}
    (hnode : node < 2 ^ (forsHeight - height)) (hnode' : node' < 2 ^ (forsHeight - height))
    (h : BitVec.ofNat 32 (forsTreeIndex κ height node) = BitVec.ofNat 32 (forsTreeIndex κ' height node')) :
    κ = κ' ∧ node = node' := by
  have hM : 2 ^ (forsHeight - height) ≤ 2 ^ 13 :=
    Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans Params.forsHeight_le)
  have hlt (κ : FTree) (node : Nat) (hnode : node < 2 ^ (forsHeight - height)) :
      forsTreeIndex κ height node < 2 ^ 32 := by
    have := Nat.mul_le_mul (κ.isLt.trans_le forsTrees_le_96) hM
    rw [Nat.succ_mul] at this
    unfold forsTreeIndex
    omega
  have h := ofNat_inj_of_lt (hlt κ node hnode) (hlt κ' node' hnode') h
  unfold forsTreeIndex at h
  have hpos := Nat.two_pow_pos (forsHeight - height)
  generalize 2 ^ (forsHeight - height) = M at hnode hnode' h hpos
  have hdiv : (κ.val * M + node) / M = (κ'.val * M + node') / M := by rw [h]
  have hmod : (κ.val * M + node) % M = (κ'.val * M + node') % M := by rw [h]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hnode, Nat.zero_add,
    Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hnode', Nat.zero_add] at hdiv
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnode,
    Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnode'] at hmod
  exact ⟨Fin.ext hdiv, hmod⟩

theorem forsLeaf_ne_forsNode (index index' : Index) (κ κ' : FTree) (leaf node : FLeaf) (level : FLevel) :
    hashDomainFields (.forsLeaf index κ leaf) ≠ hashDomainFields (.forsNode index' κ' level node) := by
  intro h
  have := level.isLt; have := Params.forsHeight_le
  have := ofNat_inj_of_lt (w := 32) (a := 0) (b := level.val + 1) (by decide) (by omega)
    (congrArg TweakFields.word2 h)
  omega

theorem deriveFields_injective : Function.Injective keygenDomainFields := by
  intro left right h
  cases left <;> cases right <;> simp only [keygenDomainFields] at h
  all_goals try
    have htype := congrArg TweakFields.type h
    simp [globalFields, instanceFields, treeFields] at htype
    done
  · rename_i lay tree leaf lay' tree' leaf'
    obtain ⟨rfl, rfl, hleaf, -, -⟩ := treeFields_inj h
    cases leaf_ofNat_injective hleaf
    rfl
  · rename_i index κ index' κ'
    obtain ⟨rfl, -, hword3⟩ := instanceFields_inj h
    obtain ⟨rfl, -⟩ := forsTreeIndex_ofNat_injective (height := 0)
      (Nat.two_pow_pos _) (Nat.two_pow_pos _) hword3
    rfl
  · rfl
  · rfl

theorem keygenInput_injective {parameter parameter' : PublicParameter}
    {domain domain' : KeygenDomain} {seed seed' : MasterSeed}
    (h : keygenHashInput parameter domain seed = keygenHashInput parameter' domain' seed') :
    parameter = parameter' ∧ domain = domain' ∧ seed = seed' := by
  obtain ⟨hfields, hp, hs⟩ := fieldInput_injective h
  exact ⟨hp, deriveFields_injective hfields, bytesLE_injective hs⟩

theorem derive_tag_ne_hash_tag (derive : KeygenDomain) (hash : HashDomain) :
    (keygenDomainFields derive).type ≠ (hashDomainFields hash).type := by
  cases derive <;> cases hash <;>
    simp [keygenDomainFields, hashDomainFields, globalFields, instanceFields, treeFields]

theorem keygenInput_ne_hashInput (parameter parameter' : PublicParameter)
    (derive : KeygenDomain) (hash : HashDomain) (seed : MasterSeed) (payload : HashInput) :
    keygenHashInput parameter derive seed ≠ tweakableHashInput parameter' hash payload :=
  Completeness.fieldInput_ne_of_tag_ne_across parameter parameter'
    (derive_tag_ne_hash_tag derive hash) _ _

/-! ### The inputs without an address, told apart by their length -/

theorem tweakableHashInput_length' (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) : (tweakableHashInput parameter domain payload).length = hashBytes + 22 + payload.length := by
  simp only [tweakableHashInput, tweakBytes, List.length_append, fieldBytes_length, bytesLE_length]

theorem keygenHashInput_length' (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) : (keygenHashInput parameter domain seed).length = hashBytes + 54 := by
  simp only [keygenHashInput, List.length_append, fieldBytes_length, bytesLE_length]

theorem randomizerHashInput_length (prf : HashOutput) (parameter : PublicParameter) (message : Message) :
    (randomizerHashInput prf parameter message).length = hashBytes + 110 := by
  simp only [randomizerHashInput, framedMessage, messageContext, seedTag, List.length_append, bytesLE_length,
    List.length_cons, List.length_nil]
  omega

theorem messageDigestInput_length' (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    (messageDigestInput parameter root message randomness).length = 3 * hashBytes + 78 := by
  simp only [messageDigestInput, framedMessage, messageContext, seedTag, List.length_append, bytesLE_length,
    bytesBE_length, List.length_cons, List.length_nil]
  omega

theorem randomizerHashInput_injective {prf prf' : HashOutput} {parameter parameter' : PublicParameter}
    {message message' : Message}
    (h : randomizerHashInput prf parameter message = randomizerHashInput prf' parameter' message') :
    prf = prf' ∧ parameter = parameter' ∧ message = message' := by
  unfold randomizerHashInput at h
  obtain ⟨h, hf⟩ := List.append_inj h (by simp [bytesLE_length])
  obtain ⟨hk, hp⟩ := List.append_inj h (by simp [bytesLE_length])
  unfold framedMessage at hf
  obtain ⟨-, hm⟩ := List.append_inj' hf (by simp [bytesLE_length])
  exact ⟨bytesLE_injective hk, bytesLE_injective hp, bytesLE_injective hm⟩

theorem messageDigestInput_injective {parameter parameter' : PublicParameter} {root root' : Digest}
    {message message' : Message} {randomness randomness' : Randomness}
    (h : messageDigestInput parameter root message randomness =
      messageDigestInput parameter' root' message' randomness') :
    parameter = parameter' ∧ root = root' ∧ message = message' ∧ randomness = randomness' := by
  unfold messageDigestInput at h
  obtain ⟨h, hf⟩ := List.append_inj h (by simp [bytesLE_length, bytesBE_length])
  obtain ⟨h, hroot⟩ := List.append_inj h (by simp [bytesLE_length, bytesBE_length])
  obtain ⟨hr, hp⟩ := List.append_inj h (by simp [bytesBE_length])
  unfold framedMessage at hf
  obtain ⟨-, hm⟩ := List.append_inj' hf (by simp [bytesLE_length])
  exact ⟨bytesLE_injective hp, bytesLE_injective hroot, bytesLE_injective hm, bytesBE_injective hr⟩

theorem digestCalls_eq_one : digestCalls = 1 := by
  have := Params.forsBits_le
  have : 1 ≤ forsTrees * forsHeight :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp Params.forsTrees_pos)
      (by have := Params.forsHeight_ge; omega))
  have := totalHeight_le_34
  have := Concrete.bottomHeight_le
  unfold digestCalls digestBytes forsMessageBytes treeIndexBytes leafIndexBytes
  omega

theorem digestCall_eq_first (call : DigestCall) : call = firstCall :=
  Fin.ext (by have := call.isLt; have := digestCalls_eq_one; simp only [firstCall]; omega)

/-- The digest's input (`3 n + 78` bytes) is no tweakable input whose payload is not `2 n + 56` bytes. -/
theorem messageDigestInput_ne_tweakable (parameter parameter' : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) (domain : HashDomain)
    (payload : HashInput) (hlen : payload.length ≠ 2 * hashBytes + 56) :
    messageDigestInput parameter root message randomness ≠
      tweakableHashInput parameter' domain payload := by
  intro h
  have := congrArg List.length h
  rw [messageDigestInput_length', tweakableHashInput_length'] at this
  omega

theorem hashBytes_mul_ne (count : Nat) : hashBytes * count ≠ 2 * hashBytes + 56 := by
  rw [hashBytes_eq]
  omega

theorem two_hashBytes_le : 2 * hashBytes ≤ hashBytes * numChains := by
  have := Nat.mul_le_mul_left hashBytes numChains_ge
  omega

end leanSphincs.Security
