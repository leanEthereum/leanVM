module

public import LeanCircuitFormal.Hash.Lanes
public import Statement.LeanXmss
public import LeanCircuit.Circuits.Xmss
public import LeanCircuitFormal.Spec.Statement
public import LeanCircuitFormal.Hash.Xmss.Address
public import LeanCircuitFormal.Hash.Xmss.Codeword

/-!
# leanXMSS verification on lanes

What the leaf circuit proves about one layer of a leanXMSS signature, in 64-bit lanes
(`LayerLanes`): the message digest's lanes hold the base-4 digits of a codeword, each chain walks
from its digit to its end, the leaf hashes the chain ends, and the path folds the leaf into the
root, every hash a Keccak-256 of lanes. It makes the layer recover its root
(`layerRoot_of_lanes`), and two layers make the signature verify (`verifyWithKeccak_of_lanes`).
-/

@[expose] public section

namespace LeanCircuitFormal.Hash

open LeanVM.Semantics (KeccakState keccakF1600)
open LeanCircuit.Circuits.Xmss (address)

/-- `Truncate_16` of Keccak-256 of words, as two lanes. -/
def h16 (ws : List UInt64) : UInt64 × UInt64 :=
  (LeanVM.Semantics.Keccak.lane (spongeState ws (ws.length / 17 + 1)) 0,
    LeanVM.Semantics.Keccak.lane (spongeState ws (ws.length / 17 + 1)) 1)

/-- **One layer of a signature in lanes**: parameter `pp`, key `key`, message lanes `msg`,
randomizer `rand`, the codeword's digits, chain `i`'s value at position `s` (`values i s`), the
path's siblings and the nodes from the leaf (`node 0`) to the root (`node 16`). -/
structure LayerLanes (θ : LeanXmss.Layer) (pp : UInt64 × UInt64) (key : Nat) (msg : List UInt64)
    (rand : UInt64 × UInt64) (digits : Fin 58 → Fin 4) (values : Fin 58 → Nat → UInt64 × UInt64)
    (sib node : Nat → UInt64 × UInt64) : Prop where
  key_lt : key < 2 ^ 32
  digest_lo : (h16 ([pp.1, pp.2, key.toUInt64 ^^^ address 12 0 (LeanCircuit.Circuits.Xmss.layerHi θ.val) 0, 0] ++
      msg ++ [rand.1, rand.2])).1.toNat = ∑ i : Fin 32, (digits ⟨i.val, by omega⟩).val * 4 ^ i.val
  digest_hi : (h16 ([pp.1, pp.2, key.toUInt64 ^^^ address 12 0 (LeanCircuit.Circuits.Xmss.layerHi θ.val) 0, 0] ++
      msg ++ [rand.1, rand.2])).2.toNat = ∑ i : Fin 26, (digits ⟨32 + i.val, by omega⟩).val * 4 ^ i.val
  digit_sum : ∑ i, (digits i).val = 106
  chain : ∀ i (s : Nat), (digits i).val ≤ s → s < 3 →
    values i (s + 1) = h16 [pp.1, pp.2,
      (key.toUInt64 ^^^ address 1 0 (LeanCircuit.Circuits.Xmss.layerHi θ.val) 0) ^^^ (s.toUInt64 <<< 61), 0,
      (values i s).1, (values i s).2, i.val.toUInt64, 0]
  leaf : node 0 = h16 ([pp.1, pp.2, key.toUInt64 ^^^ address 2 0 (LeanCircuit.Circuits.Xmss.layerHi θ.val) 0, 0] ++
    (List.ofFn fun i : Fin 58 ↦ [(values i 3).1, (values i 3).2]).flatten)
  path : ∀ l < 16, node (l + 1) = h16 ([pp.1, pp.2,
      (key / 2 ^ (l + 1)).toUInt64 ^^^
        address 3 0 ((l + 1).toUInt64 ||| LeanCircuit.Circuits.Xmss.layerHi θ.val) 0, 0] ++
    if key.testBit l then [(sib l).1, (sib l).2, (node l).1, (node l).2]
    else [(node l).1, (node l).2, (sib l).1, (sib l).2])

/-- The layer signature a `LayerLanes` describes. -/
def layerSig (rand : UInt64 × UInt64) (digits : Fin 58 → Fin 4)
    (values : Fin 58 → Nat → UInt64 × UInt64) (sib : Nat → UInt64 × UInt64) :
    LeanXmss.LayerSignature :=
  ⟨digW rand, fun i ↦ digW (values i (digits i)), fun l ↦ digW (sib l)⟩

section Proofs

open LeanXmss HashSig HashSig.OverPermutation LeanXmss.Verification

theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

theorem digestOf_get0 (s : KeccakState) : (digestOf s)[0] = LeanVM.Semantics.Keccak.lane s 0 := rfl

theorem digestOf_get1 (s : KeccakState) : (digestOf s)[1] = LeanVM.Semantics.Keccak.lane s 1 := rfl

/-- **A tweakable hash of lanes**: the address and the payload are bytes of lanes. -/
theorem th_lanes {pp : UInt64 × UInt64} {f : TweakFields} {payload : HashInput} {a : UInt64}
    {ws : List UInt64} (ha : addressBytes f = wordsBytes [a, 0]) (hp : payload = wordsBytes ws) :
    th (m := Id) keccakF1600 (digW pp) f payload = digW (h16 ([pp.1, pp.2, a, 0] ++ ws)) := by
  have hin : thInput (digW pp) f payload = wordsBytes ([pp.1, pp.2, a, 0] ++ ws) := by
    simp only [thInput, hasherInput, littleEndianBytes_digW, ha, hp, ← wordsBytes_append,
      List.cons_append, List.nil_append]
  show truncateHash (keccakHash (m := Id) keccakF1600 (thInput (digW pp) f payload)) = _
  rw [truncateHash_keccakHash, hin, keccak256_wordsBytes, h16, digestOf_get0, digestOf_get1]

theorem sequenceFin_id {α : Type} : ∀ {n : Nat} (f : Fin n → Id α), sequenceFin f = f
  | 0, f => funext fun i ↦ i.elim0
  | n + 1, f => by
      have ih := sequenceFin_id fun i : Fin n ↦ f i.succ
      simp only [sequenceFin, ih, id_bind, id_pure]
      funext i
      induction i using Fin.cases <;> simp

theorem littleEndianBytes_ofNat {n : Nat} (h : n < 2 ^ 64) :
    littleEndianBytes 16 (BitVec.ofNat 128 n) = wordsBytes [n.toUInt64, 0] := by
  have e : (BitVec.ofNat 128 n : Digest) = digW (n.toUInt64, 0) := by
    rw [digW, toNat_toUInt64_of_lt h]
    rfl
  rw [e, littleEndianBytes_digW]

theorem chainPayload_digW (i : ChainIndex) (v : UInt64 × UInt64) :
    chainPayload i (digW v) = wordsBytes [v.1, v.2, i.val.toUInt64, 0] := by
  have hi : i.val < 2 ^ 64 := by have := i.isLt; unfold chainCount at this; omega
  simp only [chainPayload, littleEndianBytes_digW, littleEndianBytes_ofNat hi, ← wordsBytes_append,
    List.cons_append, List.nil_append]

theorem nodePayload_digW (a b : UInt64 × UInt64) :
    nodePayload (digW a) (digW b) = wordsBytes [a.1, a.2, b.1, b.2] := by
  simp only [nodePayload, littleEndianBytes_digW, ← wordsBytes_append, List.cons_append,
    List.nil_append]

theorem flatMap_digW : ∀ L : List (UInt64 × UInt64),
    (L.map digW).flatMap (littleEndianBytes 16) = wordsBytes (L.map fun p ↦ [p.1, p.2]).flatten
  | [] => rfl
  | p :: L => by
      show littleEndianBytes 16 (digW p) ++ (L.map digW).flatMap (littleEndianBytes 16) =
        wordsBytes ([p.1, p.2] ++ (L.map fun p ↦ [p.1, p.2]).flatten)
      rw [littleEndianBytes_digW, flatMap_digW L, wordsBytes_append]

theorem digestsPayload_digW {n : Nat} (g : Fin n → UInt64 × UInt64) :
    digestsPayload (fun i ↦ digW (g i)) = wordsBytes (List.ofFn fun i ↦ [(g i).1, (g i).2]).flatten := by
  have e1 : List.ofFn (fun i ↦ digW (g i)) = (List.ofFn g).map digW := by rw [List.map_ofFn]; rfl
  have e2 : (List.ofFn fun i ↦ [(g i).1, (g i).2]) = (List.ofFn g).map fun p ↦ [p.1, p.2] := by
    rw [List.map_ofFn]; rfl
  rw [digestsPayload, e1, e2, flatMap_digW]

theorem chainWalk_succ_id (pp : UInt64 × UInt64) (θ : Layer) (k : KeyIndex) (i : ChainIndex)
    (s n : Nat) (v : Digest) :
    chainWalk (m := Id) keccakF1600 (digW pp) θ k i s (n + 1) v =
      if h : s + n < chainLength - 1 then
        tweakableHash (m := Id) keccakF1600 (digW pp) (.chain θ k ⟨s + n, h⟩)
          (chainPayload i (chainWalk (m := Id) keccakF1600 (digW pp) θ k i s n v))
      else 0 := rfl

theorem treeFold_succ_id (pp : UInt64 × UInt64) (θ : Layer) (k : KeyIndex)
    (path : Fin layerHeight → Digest) (l : Nat) (v : Digest) :
    treeFold (m := Id) keccakF1600 (digW pp) θ k path (l + 1) v =
      tweakableHash (m := Id) keccakF1600 (digW pp) (.node θ (l + 1) (k.val / 2 ^ (l + 1)))
        (if k.val.testBit l then
          nodePayload (if h : l < layerHeight then path ⟨l, h⟩ else 0)
            (treeFold (m := Id) keccakF1600 (digW pp) θ k path l v)
        else
          nodePayload (treeFold (m := Id) keccakF1600 (digW pp) θ k path l v)
            (if h : l < layerHeight then path ⟨l, h⟩ else 0)) := rfl

variable {θ : LeanXmss.Layer} {pp : UInt64 × UInt64} {key : Nat} {msg : List UInt64}
  {rand : UInt64 × UInt64} {digits : Fin 58 → Fin 4} {values : Fin 58 → Nat → UInt64 × UInt64}
  {sib node : Nat → UInt64 × UInt64}

theorem walk_lanes (h : LayerLanes θ pp key msg rand digits values sib node)
    (hkey : key < LeanXmss.lifetime) (i : ChainIndex) :
    ∀ n s, (digits i).val ≤ s → s + n ≤ 3 →
      chainWalk (m := Id) keccakF1600 (digW pp) θ ⟨key, hkey⟩ i s n (digW (values i s)) =
        digW (values i (s + n))
  | 0, _, _, _ => rfl
  | n + 1, s, hd, hn => by
      have hc : chainLength - 1 = 3 := rfl
      rw [chainWalk_succ_id, dite_eq_left (by rw [hc]; omega), walk_lanes h hkey i n s hd (by omega)]
      refine (th_lanes (addressBytes_chain θ h.key_lt hkey _) (chainPayload_digW i _)).trans ?_
      rw [show s + (n + 1) = s + n + 1 by omega, h.chain i (s + n) (by omega) (by omega)]
      rfl

theorem recover_lanes (h : LayerLanes θ pp key msg rand digits values sib node)
    (hkey : key < LeanXmss.lifetime) (i : ChainIndex) :
    recoverChain (m := Id) keccakF1600 (digW pp) θ ⟨key, hkey⟩ i (digits i)
      (digW (values i (digits i))) = digW (values i 3) := by
  have hd := (digits i).isLt
  have := walk_lanes h hkey i (3 - (digits i).val) (digits i).val le_rfl (by omega)
  rw [Nat.add_sub_cancel' (by omega)] at this
  exact this

theorem leaf_lanes (h : LayerLanes θ pp key msg rand digits values sib node)
    (hkey : key < LeanXmss.lifetime) :
    leafHash (m := Id) keccakF1600 (digW pp) θ ⟨key, hkey⟩ (fun i ↦ digW (values i 3)) =
      digW (node 0) := by
  refine (th_lanes (addressBytes_leaf θ h.key_lt hkey)
    (digestsPayload_digW (n := chainCount) fun i ↦ values i 3)).trans ?_
  rw [h.leaf]
  rfl

theorem fold_lanes (h : LayerLanes θ pp key msg rand digits values sib node)
    (hkey : key < LeanXmss.lifetime) :
    ∀ l ≤ 16, treeFold (m := Id) keccakF1600 (digW pp) θ ⟨key, hkey⟩ (fun l ↦ digW (sib l)) l
      (digW (node 0)) = digW (node l)
  | 0, _ => rfl
  | l + 1, hl => by
      have hl' : l < layerHeight := by unfold layerHeight; omega
      simp only [treeFold_succ_id, fold_lanes h hkey l (by omega), hl', dite_true]
      rw [h.path l (by omega)]
      by_cases hb : key.testBit l
      · simp only [hb, ite_true]
        exact th_lanes (addressBytes_node θ h.key_lt (by omega)) (nodePayload_digW _ _)
      · simp only [hb]
        exact th_lanes (addressBytes_node θ h.key_lt (by omega)) (nodePayload_digW _ _)

theorem messageDigest_lanes (h : LayerLanes θ pp key msg rand digits values sib node)
    (hkey : key < LeanXmss.lifetime) :
    messageDigest (m := Id) keccakF1600 (digW pp) θ ⟨key, hkey⟩ (wordsBytes msg) (digW rand) =
      digW (h16 ([pp.1, pp.2,
        key.toUInt64 ^^^ address 12 0 (LeanCircuit.Circuits.Xmss.layerHi θ.val) 0, 0] ++
          msg ++ [rand.1, rand.2])) := by
  rw [List.append_assoc]
  exact th_lanes (addressBytes_message θ h.key_lt hkey)
    (by rw [littleEndianBytes_digW, wordsBytes_append])

end Proofs

/-- **A layer in lanes recovers its root.** -/
theorem layerRoot_of_lanes {θ : LeanXmss.Layer} {pp : UInt64 × UInt64} {key : Nat}
    {msg : List UInt64} {rand : UInt64 × UInt64} {digits : Fin 58 → Fin 4}
    {values : Fin 58 → Nat → UInt64 × UInt64} {sib node : Nat → UInt64 × UInt64}
    (h : LayerLanes θ pp key msg rand digits values sib node) (hkey : key < LeanXmss.lifetime) :
    LeanXmss.Verification.layerRoot (m := Id) keccakF1600 (digW pp) θ ⟨key, hkey⟩ (wordsBytes msg)
      (layerSig rand digits values sib) = some (digW (node 16)) := by
  have hdec := decode_digW h.digest_lo h.digest_hi h.digit_sum
  have hfold : LeanXmss.Verification.treeFold (m := Id) keccakF1600 (digW pp) θ ⟨key, hkey⟩
      (fun l ↦ digW (sib l)) LeanXmss.layerHeight (digW (node 0)) = digW (node 16) :=
    fold_lanes h hkey 16 le_rfl
  simp only [LeanXmss.Verification.layerRoot, LeanXmss.Verification.otsLeaf, layerSig,
    messageDigest_lanes h hkey, hdec, id_bind, id_pure, sequenceFin_id, recover_lanes h hkey,
    leaf_lanes h hkey, hfold]

theorem verify_of_roots {pk : HashSig.PublicKey} {msg : HashSig.Message} {σ : LeanXmss.Signature}
    {r0 : HashSig.Digest}
    (h1 : LeanXmss.Verification.layerRoot (m := Id) keccakF1600 pk.parameter LeanXmss.bottomLayer
      (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.bottomLayer) (HashSig.littleEndianBytes 32 msg)
      (σ.layers LeanXmss.bottomLayer) = some r0)
    (h2 : LeanXmss.Verification.layerRoot (m := Id) keccakF1600 pk.parameter LeanXmss.topLayer
      (LeanXmss.keyIndexOnLayer σ.leafIndex LeanXmss.topLayer) (HashSig.littleEndianBytes 16 r0)
      (σ.layers LeanXmss.topLayer) = some pk.root) :
    LeanXmss.verifyWithKeccak pk msg σ = true := by
  simp only [LeanXmss.verifyWithKeccak, LeanXmss.Verification.verify, h1, h2, id_bind, id_pure,
    decide_true, Id.run]

/-- The signature of leaf index `idx` with the two layers' lanes. -/
def xmssSig (idx : Nat) (hidx : idx < LeanXmss.lifetime) (rand : Fin 2 → UInt64 × UInt64)
    (digits : Fin 2 → Fin 58 → Fin 4) (values : Fin 2 → Fin 58 → Nat → UInt64 × UInt64)
    (sib : Fin 2 → Nat → UInt64 × UInt64) : LeanXmss.Signature :=
  ⟨⟨idx, hidx⟩, fun θ ↦ layerSig (rand ⟨θ.val, θ.isLt⟩) (digits ⟨θ.val, θ.isLt⟩) (values ⟨θ.val, θ.isLt⟩)
    (sib ⟨θ.val, θ.isLt⟩)⟩

/-- **A signature in lanes verifies**: the bottom layer, on the message, reaches the bottom root;
the top layer, on the bottom root, reaches the public key's root. -/
theorem verifyWithKeccak_of_lanes {idx : Nat} (hidx : idx < LeanXmss.lifetime)
    {root pp bottom : UInt64 × UInt64} {m0 m1 m2 m3 : UInt64} {rand : Fin 2 → UInt64 × UInt64}
    {digits : Fin 2 → Fin 58 → Fin 4} {values : Fin 2 → Fin 58 → Nat → UInt64 × UInt64}
    {sib node : Fin 2 → Nat → UInt64 × UInt64}
    (h0 : LayerLanes LeanXmss.bottomLayer pp idx [m0, m1, m2, m3] (rand 0) (digits 0) (values 0)
      (sib 0) (node 0))
    (h0r : node 0 16 = bottom)
    (h1 : LayerLanes LeanXmss.topLayer pp (idx / 2 ^ 16) [bottom.1, bottom.2] (rand 1) (digits 1)
      (values 1) (sib 1) (node 1))
    (h1r : node 1 16 = root) :
    LeanXmss.verifyWithKeccak ⟨digW root, digW pp⟩ (msgW m0 m1 m2 m3)
      (xmssSig idx hidx rand digits values sib) = true := by
  have hidx1 : idx / 2 ^ 16 < LeanXmss.lifetime := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hidx
  have hk0 : LeanXmss.keyIndexOnLayer ⟨idx, hidx⟩ LeanXmss.bottomLayer = ⟨idx, hidx⟩ :=
    Fin.ext (by simp [LeanXmss.keyIndexOnLayer, LeanXmss.bottomLayer])
  have hk1 : LeanXmss.keyIndexOnLayer ⟨idx, hidx⟩ LeanXmss.topLayer = ⟨idx / 2 ^ 16, hidx1⟩ := rfl
  apply verify_of_roots (r0 := digW bottom)
  · show LeanXmss.Verification.layerRoot (m := Id) keccakF1600 (digW pp) LeanXmss.bottomLayer
      (LeanXmss.keyIndexOnLayer ⟨idx, hidx⟩ LeanXmss.bottomLayer)
      (HashSig.littleEndianBytes 32 (msgW m0 m1 m2 m3)) (layerSig (rand 0) (digits 0) (values 0) (sib 0)) =
        some (digW bottom)
    rw [hk0, littleEndianBytes_msgW, ← h0r]
    exact layerRoot_of_lanes h0 hidx
  · show LeanXmss.Verification.layerRoot (m := Id) keccakF1600 (digW pp) LeanXmss.topLayer
      (LeanXmss.keyIndexOnLayer ⟨idx, hidx⟩ LeanXmss.topLayer)
      (HashSig.littleEndianBytes 16 (digW bottom)) (layerSig (rand 1) (digits 1) (values 1) (sib 1)) =
        some (digW root)
    rw [hk1, littleEndianBytes_digW, ← h1r]
    exact layerRoot_of_lanes h1 hidx1

/-- A leanXMSS claim's bytes in lanes. -/
theorem xmssClaimBytes_lanes (root pp : UInt64 × UInt64) (m0 m1 m2 m3 : UInt64) :
    LeanCircuitFormal.xmssClaimBytes (⟨digW root, digW pp⟩, msgW m0 m1 m2 m3) =
      wordsBytes [root.1, root.2, pp.1, pp.2, m0, m1, m2, m3] := by
  simp only [LeanCircuitFormal.xmssClaimBytes, HashSig.PublicKey.toBytes, littleEndianBytes_digW,
    littleEndianBytes_msgW, ← wordsBytes_append, List.cons_append, List.nil_append]

end LeanCircuitFormal.Hash

end
