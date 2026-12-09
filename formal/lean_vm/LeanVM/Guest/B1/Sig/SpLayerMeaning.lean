/-
  LeanVM.Guest.B1.Sig.SpLayerMeaning

  What `sp_layer`'s reference function establishes at a table reader: the layer's key signs the
  message the layer below gives, and the token it returns names the node at height `8` above the
  key's leaf.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SpRows
public import LeanVM.Guest.B1.Sig.SphincsVerify
public import LeanVM.Guest.B1.Sig.XmssMeaning
public import LeanVM.Guest.CoreKeccak
import Common.Codec
import LeanVM.Parameters.Field
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `sp_layer`, sound

`sp_layer` is leanXMSS's one-time key in shape over leanSPHINCS's addresses: its chain rows,
digit groups and key rows are leanXMSS's commands, read here over the prefix `PK.seed ‖ ADRSc` of
layer `L`'s key `(T, lf)` (`SpCells`): the key's cell the number `x^40 T + lf`, the window cell
`(x^40 T + x^32 TREE, x^8 w)`.

* `sp_enc_sound`: the encoding row continues the row the token `.dt 2` names and hashes its value
  and the counter, the hinted value's first four bytes, into the two encoding cells.
* `sp_groups_sound`: the groups' arms spell the encoding's bytes, sum to `142`, and each chain's
  end (the stream's window) is the chain recovered from its value (`XmssWots.chain_soundG`).
* `sp_leaf_sound`: the key's ten rows hash the ends into the leaf (`XmssPath.xLeaf_soundG`).
* `sp_path_sound`: the window's eight nodes fold the leaf up to height `8`, the node whose row the
  returned token `.tk 19` names.
* `spLayer_sound`: in the scheme's terms, at index `idx`'s key of layer `L`: the key signs the
  message `D` the token `.dt 2` names (`spSigns`), and `.tk 19` names the node at height `8`
  above the key's leaf (`spUp8`), the layer's root `spUp` for layers `0` and `1`
  (`spLayer_sound_low`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : XName → E}

/-! ## The layer's cells -/

/-- **Layer `L`'s cells at the key `(T, lf)`**: the QP cells of `L` under `PK.seed` `P`, the key's
cell the number `x^40 T + lf` (a tree below `2^24`), the window cell's low limb
`x^40 T + x^32 TREE` and high limb `x^8 w`. -/
structure SpCells (ρ : XName → E) (P : Sphincs.PublicParameter) (L : Sphincs.Layer)
    (T : Sphincs.TreeIndex) (lf : Sphincs.TreeLeafIndex) (w : ℕ) : Prop where
  qp : SpQP (ρ (.c 0)) (ρ (.c 1)) P L.val
  tree : T.val < 2 ^ 24
  key0 : (ρ (.his 0)).limb 0 = K.ofBits (2 ^ 40 * T.val + lf.val)
  key1 : (ρ (.his 0)).limb 1 = 0
  win0 : (ρ (.his 1)).limb 0 = K.ofBits (2 ^ 40 * T.val + 2 ^ 32 * Sphincs.AddressType.tree.word)
  win1 : (ρ (.his 1)).limb 1 = K.ofBits (2 ^ 8 * w)

theorem layer_lt (L : Sphincs.Layer) : L.val < 256 := by have := L.isLt; unfold Sphincs.layerCount at this; omega

theorem leaf_lt (lf : Sphincs.TreeLeafIndex) : lf.val < 2 ^ 10 := lf.isLt

/-- A tree of a layer is below `2^24`. -/
theorem treeOfIndex_lt (L : Sphincs.Layer) (idx : Sphincs.Index) : (Sphincs.treeOfIndex L idx).val < 2 ^ 24 := by
  have h := idx.isLt
  have hd : 2 ^ 8 ≤ 2 ^ (Sphincs.bitsBelowLayer L + Sphincs.layerHeight L) :=
    Nat.pow_le_pow_right (by norm_num) (by unfold Sphincs.layerHeight; split <;> omega)
  show idx.val / 2 ^ (Sphincs.bitsBelowLayer L + Sphincs.layerHeight L) < 2 ^ 24
  unfold Sphincs.indexBits at h
  calc idx.val / 2 ^ (Sphincs.bitsBelowLayer L + Sphincs.layerHeight L) ≤ idx.val / 2 ^ 8 :=
        Nat.div_le_div_left hd (by norm_num)
    _ < 2 ^ 24 := by omega

/-- The key's cell plus a type at bit `32`: the number `x^40 τ + x^32 t + e`. -/
theorem ofBits_key_add {τ t e c : ℕ} (ht : t < 2 ^ 8) (he : e < 2 ^ 32) (hc : c = t * 2 ^ 32) :
    K.ofBits (2 ^ 40 * τ + e) + K.ofBits c = K.ofBits (2 ^ 40 * τ + 2 ^ 32 * t + e) := by
  rw [← K.ofBits_xor, hc]
  congr 1
  have h1 : 2 ^ 40 * τ + e = 2 ^ 32 * (2 ^ 8 * τ) ^^^ e := by
    rw [LeanVM.Guest.Value.two_pow_mul_xor he]; ring
  rw [h1, Nat.mul_comm t, Nat.xor_assoc, Nat.xor_comm e, ← Nat.xor_assoc, ← two_pow_mul_xor_distrib,
    LeanVM.Guest.Value.two_pow_mul_xor he, LeanVM.Guest.Value.two_pow_mul_xor ht]
  ring

/-! ## The chains -/

/-- Chain `i`'s step `j`'s prefix: `PK.seed` and the step's address. -/
def spChainPre (P : Sphincs.PublicParameter) (L : Sphincs.Layer) (T : Sphincs.TreeIndex)
    (lf : Sphincs.TreeLeafIndex) (i j : ℕ) : List UInt8 :=
  spPrefix P (Sphincs.makeAddress L.val T.val .wotsHash lf.val i j)

variable {P : Sphincs.PublicParameter} {L : Sphincs.Layer} {T : Sphincs.TreeIndex}
  {lf : Sphincs.TreeLeafIndex} {w : ℕ}

/-- **The chain rows read the chain steps' addresses.** -/
theorem SpCells.chainPre (hc : SpCells ρ P L T lf w) {i : ℕ} (hi : i < 72) :
    ChainPre ρ i (spChainPre P L T lf i) := by
  intro f hk hs hd hl j hj
  obtain ⟨e0, e1, e2, -⟩ := chain_cells hd hl ρ
  refine rowPrefix_make hk (layer_lt L) hc.tree (by have := leaf_lt lf; omega) (by omega) (by omega)
    (by rw [e0, e1]; exact hc.qp) ?_ ?_
  · rw [e2, hc.key0]; simp [Sphincs.AddressType.word]
  · simp only [lane4, hs, e2, hc.key1, zero_add, chainImm]
    exact lane_chainImm (by omega) (by omega)

/-- A chain step: the addressed hash of the value at step `j` of chain `i`. -/
def spChainStep (P : Sphincs.PublicParameter) (L : Sphincs.Layer) (T : Sphincs.TreeIndex)
    (lf : Sphincs.TreeLeafIndex) (i j : ℕ) (x : Sphincs.Digest) : Sphincs.Digest :=
  Id.run (Sphincs.Verification.addressedHash (m := Id) keccakF1600 P
    (Sphincs.makeAddress L.val T.val .wotsHash lf.val i j) (HashSig.littleEndianBytes 18 x))

theorem kstep_spChainPre (i j : ℕ) (x : Sphincs.Digest) :
    kstep (spChainPre P L T lf i j) (HashSig.littleEndianBytes 18 x) =
      HashSig.littleEndianBytes 18 (spChainStep P L T lf i j x) :=
  sp_value P _ (by simp [HashSig.littleEndianBytes])

/-- **A recovered chain, step by step**: from digit `d`, the steps `d` to `2`. -/
theorem sp_recoverChain_steps (I : Sphincs.ChainIndex) (x : Sphincs.Digest) :
    Id.run (Sphincs.Verification.recoverChain (m := Id) keccakF1600 P L T lf I ⟨0, by decide⟩ x) =
      spChainStep P L T lf I 2 (spChainStep P L T lf I 1 (spChainStep P L T lf I 0 x)) ∧
    Id.run (Sphincs.Verification.recoverChain (m := Id) keccakF1600 P L T lf I ⟨1, by decide⟩ x) =
      spChainStep P L T lf I 2 (spChainStep P L T lf I 1 x) ∧
    Id.run (Sphincs.Verification.recoverChain (m := Id) keccakF1600 P L T lf I ⟨2, by decide⟩ x) =
      spChainStep P L T lf I 2 x ∧
    Id.run (Sphincs.Verification.recoverChain (m := Id) keccakF1600 P L T lf I ⟨3, by decide⟩ x) = x :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The walk over the chain's prefixes is the recovered chain.** -/
theorem kWalk_sp {i d : ℕ} (hi : i < 72) (hd : d < 4) (x : Sphincs.Digest) :
    kWalk (spChainPre P L T lf i) d (HashSig.littleEndianBytes 18 x) =
      HashSig.littleEndianBytes 18 (Id.run (Sphincs.Verification.recoverChain (m := Id) keccakF1600 P L T
        lf ⟨i, hi⟩ ⟨d, hd⟩ x)) := by
  have hst := sp_recoverChain_steps (P := P) (L := L) (T := T) (lf := lf) ⟨i, hi⟩ x
  have hw := kWalk_enc (HashSig.littleEndianBytes 18) (spChainStep P L T lf i) (kstep_spChainPre i) x
  interval_cases d
  · exact hw.1.trans (congrArg _ hst.1.symm)
  · exact hw.2.1.trans (congrArg _ hst.2.1.symm)
  · exact hw.2.2.1.trans (congrArg _ hst.2.2.1.symm)
  · exact congrArg (HashSig.littleEndianBytes 18) hst.2.2.2.symm

/-- **Chain `i`'s end is the chain recovered from its value**: the hinted value below digit `3`,
the stream's window at it. -/
theorem sp_chain_sound (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) (hc : SpCells ρ P L T lf w)
    {g k t i d : ℕ} (hi : i < 72) (hd : d < 4) (hs : Cmd.SatList rd ρ (lxChain g k t i d))
    {v : List UInt8} (hv : v.length = 18)
    (hfit : d ≠ 3 → CmdFits rd ρ ((lxChain g k t i d).headD (.eq (kc 0) (kc 0))) v) :
    xEnd ρ i = HashSig.littleEndianBytes 18 (Id.run (Sphincs.Verification.recoverChain (m := Id)
      keccakF1600 P L T lf ⟨i, hi⟩ ⟨d, hd⟩
      (HashSig.ofLittleEndianBytes 18 (if d = 3 then xEnd ρ i else v)))) := by
  have hu : (if d = 3 then xEnd ρ i else v).length = 18 := by
    split
    · exact length_xEnd ρ i
    · exact hv
  refine (chain_soundG hfree hrows (hc.chainPre hi) hd hs hv hfit).trans ?_
  generalize (if d = 3 then xEnd ρ i else v) = u at hu
  conv_lhs => rw [← le18_le18 hu]
  exact kWalk_sp hi hd _

/-! ## The encoding -/

/-- The encoding row's flags. -/
abbrev spEncFlags : KeccakFlags :=
  .ofBits { odd := true, w0 := true, w1 := true, trunc := true, kp := true, chain := true, enc := true }

theorem spEncFlags_facts : spEncFlags.kp = true ∧ spEncFlags.shift = none ∧ spEncFlags.chain = true ∧
    spEncFlags.enc = true ∧ spEncFlags.linked = true ∧ spEncFlags.sw = none ∧ spEncFlags.w0 = true ∧
    spEncFlags.w1 = true ∧ spEncFlags.trunc = true ∧ ∀ c, spEncFlags.skips c = false := by
  decide

/-- The encoding row's message words. -/
def spEncWords : List (Tm XName) :=
  [.v (.c 0), .v (.c 1), .add (.v (.his 0)) (kc (spType 7)), kc 0, kc (2 ^ 48), kc 0, kc 0, kc 0, kLast]

theorem spEncCmd_eq : spEncCmd = .keccak spEncWords (.v (.dt 2)) [.v (.dig 0), .v (.dig 1)] 0 spEncFlags := rfl

/-- **The encoding row's prefix**: `PK.seed` and the key's encoding address. -/
theorem SpCells.encPrefix (hc : SpCells ρ P L T lf w) :
    RowPrefix spEncFlags (cellsOf spEncFlags (spEncWords.map (Tm.eval ρ))) (K.ofBits 0)
      (spPrefix P (Sphincs.makeAddress L.val T.val .wotsEncoding lf.val 0 0)) := by
  obtain ⟨hk, hsh, -, -, -, -, -, -, -, hsk⟩ := spEncFlags_facts
  have hcells : cellsOf spEncFlags (spEncWords.map (Tm.eval ρ)) = cells9 (spEncWords.map (Tm.eval ρ)) := by
    funext c; simp only [cellsOf, hsk]; rfl
  rw [hcells]
  refine rowPrefix_make hk (layer_lt L) hc.tree (by have := leaf_lt lf; omega) (by norm_num) (by norm_num)
    hc.qp ?_ ?_
  · show (ρ (.his 0) + word (spType 7) 0).limb 0 = _
    rw [limb_add, hc.key0]
    exact ofBits_key_add (by decide) (by have := leaf_lt lf; omega) rfl
  · show (((ρ (.his 0) + word (spType 7) 0).limb 1 + K.ofBits 0)).lane = _
    rw [limb_add, hc.key1]
    rfl

/-- **The encoding cells hold the encoding digest's 18 bytes**: the row continues the row the token
`.dt 2` names, its value `S`'s, and hashes it with the counter, the hinted value's first four
bytes. -/
theorem sp_enc_sound (hrows : rd.rows ≤ 2 ^ 30) (hc : SpCells ρ P L T lf w) {S : KeccakState}
    (htok : rd.TokenOf (ρ (.dt 2)) S) {v : List UInt8} (hv : v.length = 18)
    (hfit : CmdFitsG rd ρ spEncCmd v) :
    (ρ (.dig 0)).toBytes ++ (ρ (.dig 1)).toBytes.take 2 = HashSig.littleEndianBytes 18
      (Id.run (Sphincs.Verification.addressedHash (m := Id) keccakF1600 P
        (Sphincs.makeAddress L.val T.val .wotsEncoding lf.val 0 0) (outputValue S ++ v.take 4))) := by
  obtain ⟨-, -, hch, he, hli, hsw, hw0, hw1, htr, hsk⟩ := spEncFlags_facts
  rw [spEncCmd_eq] at hfit
  obtain ⟨p, hp, hK, input, hin, hout⟩ := hfit
  have hprev := hK.prev_of_tokenOf hrows hp hli htok
  rw [hprev] at hin
  have ht : OddTail (cellsOf spEncFlags (spEncWords.map (Tm.eval ρ))) (2 ^ 48) 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [cellsOf, hsk, cells9, spEncWords, Tm.eval] <;> rfl
  rw [keccakInput_enc hch he hc.encPrefix ht S hv] at hin
  rw [← Option.some.inj hin] at hout
  have hw := hK.2.2.1
  rw [hsw] at hw
  have d0 := hw.1 hw0
  have d1 := hw.2 hw1
  rw [htr] at d1
  simp only [List.map_cons, List.map_nil, Tm.eval, List.getD_cons_zero, List.getD_cons_succ] at d0 d1
  rw [d0, d1, ← outputValue_cells, hout]
  exact sp_value P _ (by simp; omega)

/-- Big-endian bytes of what four bytes decode to. -/
theorem be4_ofBE4 {bytes : List UInt8} (h : bytes.length = 4) :
    HashSig.bigEndianBytes 4 (Sphincs.ofBigEndianBytes 4 bytes) = bytes := by
  have e : ∀ v : BitVec (8 * 4), HashSig.bigEndianBytes 4 v = (HashSig.littleEndianBytes 4 v).reverse := by
    intro v
    apply List.ext_getElem (by simp [HashSig.bigEndianBytes, HashSig.littleEndianBytes])
    intro i h₁ h₂
    simp only [HashSig.bigEndianBytes, HashSig.littleEndianBytes, List.getElem_ofFn, List.getElem_reverse,
      List.length_ofFn]
  rw [Sphincs.ofBigEndianBytes, e, HashSig.littleEndianBytes_ofLittleEndianBytes (by simpa using h),
    List.reverse_reverse]

/-! ## The digit groups -/

/-- The target sum in the exponent. -/
theorem spTargetW_eq_addr : spTargetW = ofK (addressOfIndex 142) := by decide +kernel

/-- **The codeword**: each group's dispatch takes the arm of its byte, the encoding's 18 bytes are
the groups' bytes, the digits sum to `142`, and each chain's end (the stream's window) is the
chain recovered from its value: the hinted value fitting its row below digit `3`, the window
itself at it. -/
theorem sp_groups_sound (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) (hc : SpCells ρ P L T lf w)
    (hs : Cmd.SatList rd ρ spGroups) {u : ℕ → List UInt8} (hlen : ∀ i, (u i).length = 18)
    (hfit : ∀ i < 72, xDigit ρ i ≠ 3 → CmdFits rd ρ (xChainCmd ρ i) (u i)) :
    (∀ g < 18, xArm ρ g < 256) ∧
    (ρ (.dig 0)).toBytes ++ (ρ (.dig 1)).toBytes.take 2 =
      (List.range 18).map (fun g => UInt8.ofNat (xArm ρ g)) ∧
    (Finset.range 18).sum (fun g => digitSum4 (xArm ρ g)) = 142 ∧
    ∀ (i : ℕ) (hi : i < 72), xEnd ρ i = HashSig.littleEndianBytes 18
      (Id.run (Sphincs.Verification.recoverChain (m := Id) keccakF1600 P L T lf ⟨i, hi⟩
        ⟨xDigit ρ i, xDigit_lt ρ i⟩
        (HashSig.ofLittleEndianBytes 18 (if xDigit ρ i = 3 then xEnd ρ i else u i)))) := by
  simp only [spGroups, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.Sat, Tm.eval,
    Cmd.satList_nil, and_true] at hs
  obtain ⟨hg, hd0, hd1, ht⟩ := hs
  have harm := fun g (h : g < 18) => group_arm (rd := rd) (ρ := ρ) (g := g) ⟨hg g (Nat.zero_le _) h, trivial⟩
  have heqs := fun g (h : g < 18) => group_eqs (harm g h).2.2
  have hk := fun g (h : g < 18) => (harm g h).1
  refine ⟨hk, digest_bytes (fun g h => (heqs g h).2.2) hk hd0 hd1,
    digit_sumG spTargetW_eq_addr (by norm_num) (fun g h => (heqs g h).2.1) ht, fun i hi => ?_⟩
  have hg4 : i / 4 < 18 := by omega
  have hch := (heqs (i / 4) hg4).1 (i % 4) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at hch
  exact sp_chain_sound hfree hrows hc hi (byteDigit_lt _ _) hch (hlen _) (hfit i hi)

/-! ## The key's leaf -/

/-- **The key rows' first prefix**: `PK.seed` and the key's leaf address. -/
theorem SpCells.leafPrefix (hc : SpCells ρ P L T lf w) :
    RowPrefix leafFlags0 (cells9 (leafMsgs0.map (Tm.eval ρ))) (K.ofBits 0)
      (spPrefix P (Sphincs.makeAddress L.val T.val .wotsPublicKey lf.val 0 0)) := by
  refine rowPrefix_make (by decide) (layer_lt L) hc.tree (by have := leaf_lt lf; omega) (by norm_num)
    (by norm_num) hc.qp ?_ ?_
  · show (ρ (.his 0) + word (2 ^ 32) 0).limb 0 = _
    rw [limb_add, hc.key0]
    exact ofBits_key_add (by decide) (by have := leaf_lt lf; omega) rfl
  · show (((ρ (.his 0) + word (2 ^ 32) 0).limb 1 + K.ofBits 0)).lane = _
    rw [limb_add, hc.key1]
    rfl

/-- **The key's leaf**: the ten rows over the stream hash the 72 ends into the leaf, and the last
names it by its token. -/
theorem sp_leaf_sound (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) (hc : SpCells ρ P L T lf w)
    (h : Cmd.SatList rd ρ xLeaf) {tips : Sphincs.ChainIndex → Sphincs.Digest}
    (htip : ∀ i : Sphincs.ChainIndex, xEnd ρ i.val = HashSig.littleEndianBytes 18 (tips i)) :
    ∃ q < rd.rows, rd.TokenOf (ρ (.tk 11)) (rd.out q) ∧
      outputValue (rd.out q) = HashSig.littleEndianBytes 18
        (Id.run (Sphincs.Verification.leafHash (m := Id) keccakF1600 P L T lf tips)) := by
  obtain ⟨q, hq, htok, hval⟩ := xLeaf_soundG hfree hrows h (length_spPrefix _ _) hc.leafPrefix
  refine ⟨q, hq, htok, hval.trans ?_⟩
  have hpay : Sphincs.digestsPayload tips = xEnds ρ :=
    (flatMap_range_ofFn (xEnd ρ) tips htip).symm
  simp only [Sphincs.Verification.leafHash, Sphincs.Verification.tweakableHash,
    Sphincs.Verification.addressedHash, Sphincs.hashDomainFields, Sphincs.keyAddress, hpay,
    addressedHashInput_eq]
  rfl

/-! ## The window's nodes -/

/-- **The window's dispatch**: it takes the arm `xWin ρ 0 < 256`, which returns its byte. -/
theorem sp_win_arm (h : Cmd.SatList rd ρ [.match_ (.v (.win 0)) ((List.range 256).map spNodesArm)]) :
    xWin ρ 0 < 256 ∧ ρ (.win 0) = ofK (addressOfIndex (xWin ρ 0)) ∧ ρ (.his 2) = word (xWin ρ 0) 0 ∧
      Cmd.SatList rd ρ (spNodesArm (xWin ρ 0)) := by
  obtain ⟨⟨i, hi, e, hs⟩, -⟩ := (Cmd.satList_cons).mp h |>.imp_left (Cmd.satArms_iff 0 _).mp
  simp only [List.length_map, List.length_range] at hi
  simp only [Tm.eval, Nat.zero_add] at e
  have hk : xWin ρ 0 = i := logG_eq hi (by norm_num) e
  rw [hk]
  have hs' : Cmd.SatList rd ρ (spNodesArm i) := by simpa using hs
  have h2 : ρ (.his 2) = word i 0 := by
    have := ((Cmd.satList_append _ _).mp hs').2
    simpa [Cmd.SatList, Cmd.Sat, Tm.eval] using this
  exact ⟨hi, e, h2, hs'⟩

/-- The window's node rows' message words. -/
def spNodeMsgsW : List (Tm XName) := [.v (.c 0), .v (.c 1), .v (.his 1), kc 0, kc 0, kc (2 ^ 32), kc 0, kc 0, kLast]

/-- The shift of node `r + 1`: `7 - r`. -/
def nodeShift (r : ℕ) : Fin 8 := ⟨7 - r, Nat.lt_of_le_of_lt (Nat.sub_le 7 r) (by decide)⟩

/-- Node `r + 1`'s flags, its children in the order `l`. -/
abbrev spNodeBits (l : Bool) (r : ℕ) : KeccakFlags :=
  .ofBits { odd := true, more := true, kp := true, nodeL := l, nodeR := !l, shift := some (nodeShift r) }

theorem spNode_eq (b r : ℕ) :
    spNode b (r + 1) = .keccak spNodeMsgsW (.v (.tk (r + 11)))
      [.v (.tk (r + 10)), .v (.tk (r + 11)), .v (.tk (r + 12))] (nodeImm 0 b r)
      (spNodeBits (b / 2 ^ r % 2 == 0) r) := by
  simp only [spNode, Nat.add_sub_cancel]
  rw [show 10 + (r + 1) = r + 11 by omega]
  rfl

theorem spNodeBits_facts (l : Bool) (r : ℕ) :
    (spNodeBits l r).kp = true ∧ (spNodeBits l r).shift = some (nodeShift r) ∧
      (spNodeBits l r).nodeL = l ∧ (spNodeBits l r).nodeR = !l ∧
      (spNodeBits l r).more = true ∧ (spNodeBits l r).linked = true ∧
      (spNodeBits l r).dig = false := by
  cases l <;> simp [KeccakFlags.ofBits, KeccakFlagBits.valid, KeccakFlagBits.linked]

/-- The window's node rows' cells: `c[0]`, `c[1]`, the window cell, the node's padding. -/
theorem spNode_cells (f : KeccakFlags) (hd : f.dig = false) :
    cellsOf f (spNodeMsgsW.map (Tm.eval ρ)) 0 = ρ (.c 0) ∧
      cellsOf f (spNodeMsgsW.map (Tm.eval ρ)) 1 = ρ (.c 1) ∧
      cellsOf f (spNodeMsgsW.map (Tm.eval ρ)) 2 = ρ (.his 1) ∧
      OddTail (cellsOf f (spNodeMsgsW.map (Tm.eval ρ))) 0 (2 ^ 32) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [cellsOf, cells9, KeccakFlagBits.skips, hd, spNodeMsgsW, Tm.eval] <;>
    first | rfl | (intros; rfl) | (split <;> rfl)

/-- A node's immediate: `x^(r + 1) ((r + 1) x^32 + b / 2^(r + 1))`. -/
theorem nodeImm_zero {b r : ℕ} (hr : r < 8) :
    nodeImm 0 b r = 2 ^ (8 - (7 - r)) * (2 ^ 32 * (r + 1) + b / 2 ^ (r + 1)) := by
  rw [nodeImm, show 8 - (7 - r) = r + 1 by omega]
  ring

/-- The node at height `r + 1` above the leaf `256 w + b`: its index. -/
theorem node_index {w b r : ℕ} (hr : r < 8) :
    (256 * w + b) / 2 ^ (r + 1) = 2 ^ (7 - r) * w + b / 2 ^ (r + 1) := by
  have e : 256 * w = 2 ^ (r + 1) * (2 ^ (7 - r) * w) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, show r + 1 + (7 - r) = 8 by omega]
  rw [e, Nat.mul_add_div (Nat.two_pow_pos _)]

/-- A tree node's hash is the addressed hash at its address. -/
theorem tweak_node (L : Sphincs.Layer) (T : Sphincs.TreeIndex) (z n : ℕ) (payload : List UInt8) :
    Id.run (Sphincs.Verification.tweakableHash (m := Id) keccakF1600 P (.node L T z n) payload) =
      Id.run (Sphincs.Verification.addressedHash (m := Id) keccakF1600 P
        (Sphincs.makeAddress L.val T.val .tree 0 z n) payload) := rfl

/-- **One node of the window**: from the token naming the state whose value is the current node,
the node row with a fitting sibling `v` computes the parent at height `r + 1` and names it by its
token. -/
theorem sp_node_step (hrows : rd.rows ≤ 2 ^ 30) (hc : SpCells ρ P L T lf w) {b r : ℕ} (hb : b < 256)
    (hr : r < 8) (hlf : lf.val = 256 * w + b) {S : KeccakState} {cur : Sphincs.Digest}
    (htok : rd.TokenOf (ρ (.tk (r + 11))) S) (hS : outputValue S = HashSig.littleEndianBytes 18 cur)
    {v : List UInt8} (hv : v.length = 18) (hfit : CmdFitsG rd ρ (spNode b (r + 1)) v) :
    ∃ p < rd.rows, rd.TokenOf (ρ (.tk (r + 12))) (rd.out p) ∧
      outputValue (rd.out p) = HashSig.littleEndianBytes 18
        (Id.run (Sphincs.Verification.tweakableHash (m := Id) keccakF1600 P
          (.node L T (r + 1) (lf.val / 2 ^ (r + 1)))
          (if lf.val.testBit r then Sphincs.nodePayload (HashSig.ofLittleEndianBytes 18 v) cur
            else Sphincs.nodePayload cur (HashSig.ofLittleEndianBytes 18 v)))) := by
  rw [spNode_eq b r] at hfit
  set l : Bool := b / 2 ^ r % 2 == 0 with hl
  obtain ⟨hk, hsh, hnl, hnr, hmore, hli, hd⟩ := spNodeBits_facts l r
  obtain ⟨p, hp, hK, input, hin, hout⟩ := hfit
  have hprev := hK.prev_of_tokenOf hrows hp hli htok
  rw [hprev] at hin
  obtain ⟨e0, e1, e2, ht⟩ := spNode_cells (ρ := ρ) (spNodeBits l r) hd
  have hw4 : w < 4 := by have := leaf_lt lf; omega
  have hy : b / 2 ^ (r + 1) < 2 ^ (7 - r) := by interval_cases r <;> omega
  have hpre := rowPrefix_shift (f := spNodeBits l r)
    (cells := cellsOf (spNodeBits l r) (spNodeMsgsW.map (Tm.eval ρ))) (imm := K.ofBits (nodeImm 0 b r))
    (t := .tree) (e := 0) (τ := T.val) (w := w) (l := L.val) (P := P) (y := b / 2 ^ (r + 1)) (z := r + 1)
    hk hsh (layer_lt L) hc.tree (by norm_num) (by rw [e0, e1]; exact hc.qp) (by rw [e2, hc.win0, Nat.add_zero])
    (by rw [e2, hc.win1]) (by rw [nodeImm_zero hr]; rfl) hy
    (by show 2 ^ (7 - r) * w + b / 2 ^ (r + 1) < 2 ^ 32; interval_cases r <;> omega) (by omega)
  have hidx : 2 ^ (nodeShift r).val * w + b / 2 ^ (r + 1) = lf.val / 2 ^ (r + 1) := by
    rw [hlf, node_index hr]; rfl
  rw [hidx] at hpre
  have hrt := le18_le18 hv
  refine ⟨p, hp, ?_, ?_⟩
  · have := KeccakAt.tokenOf_more hp hK hmore
    simpa [Tm.eval] using this
  · have hbit : lf.val.testBit r = !l := by
      rw [hlf, Nat.testBit_eq_decide_div_mod_eq, hl]
      have : (256 * w + b) / 2 ^ r % 2 = b / 2 ^ r % 2 := by interval_cases r <;> omega
      rw [this]
      cases h : b / 2 ^ r % 2 == 0 <;> simp_all
    rw [hout, hbit]
    refine Eq.trans ?_ (congrArg (HashSig.littleEndianBytes 18) (tweak_node L T (r + 1) _ _).symm)
    cases hlv : l
    · have hR : (spNodeBits l r).nodeR = true := by rw [hnr, hlv]; rfl
      rw [spNodeR_input hR hpre ht S hv hin, sp_value P _ (by simp [hv])]
      simp only [Bool.not_false, ↓reduceIte, Sphincs.nodePayload, hrt, hS]
      rfl
    · have hL : (spNodeBits l r).nodeL = true := by rw [hnl, hlv]
      rw [spNodeL_input hL hpre ht S hv hin, sp_value P _ (by simp [hv])]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Sphincs.nodePayload, hrt, hS]
      rfl

/-- The key's leaf folded `n` levels up its tree. -/
noncomputable abbrev spFold (P : Sphincs.PublicParameter) (L : Sphincs.Layer) (T : Sphincs.TreeIndex)
    (lf : Sphincs.TreeLeafIndex) (path : ℕ → Sphincs.Digest) (n : ℕ) (x : Sphincs.Digest) : Sphincs.Digest :=
  Id.run (Sphincs.Verification.treeFold (m := Id) keccakF1600 P L T lf path n x)

theorem spFold_succ (path : ℕ → Sphincs.Digest) (n : ℕ) (x : Sphincs.Digest) :
    spFold P L T lf path (n + 1) x = Id.run (Sphincs.Verification.tweakableHash (m := Id) keccakF1600 P
      (.node L T (n + 1) (lf.val / 2 ^ (n + 1)))
      (if lf.val.testBit n then Sphincs.nodePayload (path n) (spFold P L T lf path n x)
        else Sphincs.nodePayload (spFold P L T lf path n x) (path n))) := rfl

/-- **The window's path**: from the leaf's token, the eight node rows with fitting siblings fold the
leaf up to height `8`, the node whose row the token `.tk 19` names. -/
theorem sp_path_sound (hrows : rd.rows ≤ 2 ^ 30) (hc : SpCells ρ P L T lf w)
    (hlf : lf.val = 256 * w + xWin ρ 0) (hb : xWin ρ 0 < 256) {Sleaf : KeccakState} {leaf : Sphincs.Digest}
    (htok : rd.TokenOf (ρ (.tk 11)) Sleaf) (hleaf : outputValue Sleaf = HashSig.littleEndianBytes 18 leaf)
    {path : ℕ → Sphincs.Digest} {sib : ℕ → List UInt8} (hlen : ∀ z < 8, (sib z).length = 18)
    (hpath : ∀ z < 8, path z = HashSig.ofLittleEndianBytes 18 (sib z))
    (hfit : ∀ z < 8, CmdFitsG rd ρ (spNode (xWin ρ 0) (z + 1)) (sib z)) :
    ∃ S, rd.TokenOf (ρ (.tk 19)) S ∧
      outputValue S = HashSig.littleEndianBytes 18 (spFold P L T lf path 8 leaf) := by
  have inv : ∀ z ≤ 8, ∃ S, rd.TokenOf (ρ (.tk (z + 11))) S ∧
      outputValue S = HashSig.littleEndianBytes 18 (spFold P L T lf path z leaf) := by
    intro z
    induction z with
    | zero => intro _; exact ⟨Sleaf, htok, hleaf⟩
    | succ z ih =>
      intro hz
      obtain ⟨S, hS1, hS2⟩ := ih (by omega)
      obtain ⟨p, -, ht, hv⟩ := sp_node_step hrows hc hb (by omega) hlf hS1 hS2 (hlen z (by omega))
        (hfit z (by omega))
      refine ⟨rd.out p, by simpa [Nat.add_right_comm] using ht, ?_⟩
      rw [hv, spFold_succ, hpath z (by omega)]
      rfl
  exact inv 8 le_rfl

/-! ## The layer -/

theorem cmdFitsG_iff {c : Cmd XName} {v : List UInt8} : CmdFitsG rd ρ c v ↔ CmdFits rd ρ c v := by
  cases c <;> rfl

/-- The digit groups' range checks. -/
def spRanges : List (Cmd XName) :=
  unroll 0 18 (fun g => [.range (.v (.grp g)) (.v (.rc g 0)) (.v (.rc g 1)) (.v (.rc g 2)) (.const xBound)])

/-- The window's dispatch. -/
def spWindow : Cmd XName := .match_ (.v (.win 0)) ((List.range 256).map spNodesArm)

theorem spLayerRef_body : spLayerRef.body = spEncCmd :: (spRanges ++ spGroups ++ xLeaf ++ [spWindow]) := rfl

/-- Layer `L`'s node at height `8` above its key's leaf at the encoding of `message`: the layer's
root for layers `0` and `1`. -/
def spUp8 (P : Sphincs.PublicParameter) (idx : Sphincs.Index) (σ : Sphincs.SignatureFields)
    (L : Sphincs.Layer) (message : Sphincs.Digest) : Sphincs.Digest :=
  Id.run (Sphincs.Verification.treeFold (m := Id) keccakF1600 P L (Sphincs.treeOfIndex L idx)
    (Sphincs.leafOfIndex L idx) (Sphincs.Verification.layerPath σ L) 8
    (spLeaf P idx σ L (spEnc P idx σ L message)))

theorem spUp8_eq (P : Sphincs.PublicParameter) (idx : Sphincs.Index) (σ : Sphincs.SignatureFields)
    {L : Sphincs.Layer} (hL : L.val < 2) (message : Sphincs.Digest) :
    spUp8 P idx σ L message = spUp P idx σ L message := by
  have h : Sphincs.layerHeight L = 8 := by
    unfold Sphincs.layerHeight; split <;> omega
  unfold spUp8 spUp spRoot
  rw [h]

/-- **`sp_layer` at index `idx`'s key of layer `L`, sound**: at a table reader, the reference
function's commands satisfied, the layer's cells at the key `(treeOfIndex L idx, leafOfIndex L idx)`
(the window's byte its leaf's low byte, `w` the rest), the layer's values fitting their rows and
read into `σ`'s layer `L`, and the token `.dt 2` naming a row whose value is `D`: the key signs
`D`, and the token `.tk 19` names a row whose value is the node at height `8` above the key's
leaf. -/
theorem spLayer_sound (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30)
    (hs : Cmd.SatList rd ρ spLayerRef.body) {idx : Sphincs.Index}
    (hc : SpCells ρ P L (Sphincs.treeOfIndex L idx) (Sphincs.leafOfIndex L idx) w)
    (hb : (Sphincs.leafOfIndex L idx).val = 256 * w + xWin ρ 0)
    {vals : SpSlot → List UInt8} (hlen : ∀ s, (vals s).length = 18) (hfit : SpLayerFits rd ρ L.val vals)
    {σ : Sphincs.SignatureFields}
    (hctr : (σ.layers L).counter = Sphincs.ofBigEndianBytes 4 ((vals (.ctr L.val)).take 4))
    (hcv : ∀ i, (σ.layers L).chainValues i = HashSig.ofLittleEndianBytes 18 (vals (.chain L.val i.val)))
    (hsib : ∀ z (hz : z < Sphincs.layerHeight L),
      (σ.layers L).authenticationPath ⟨z, hz⟩ = HashSig.ofLittleEndianBytes 18 (vals (.sib L.val z)))
    {S : KeccakState} {D : Sphincs.Digest} (htok : rd.TokenOf (ρ (.dt 2)) S)
    (hD : outputValue S = HashSig.littleEndianBytes 18 D) :
    spSigns P idx σ L D ∧ ∃ S', rd.TokenOf (ρ (.tk 19)) S' ∧
      outputValue S' = HashSig.littleEndianBytes 18 (spUp8 P idx σ L D) := by
  rw [spLayerRef_body, Cmd.satList_cons, Cmd.satList_append, Cmd.satList_append,
    Cmd.satList_append] at hs
  obtain ⟨-, ⟨⟨-, hgrp⟩, hleaf⟩, hwin⟩ := hs
  obtain ⟨hfenc, hfch, hfsib⟩ := hfit
  set T := Sphincs.treeOfIndex L idx
  set lf := Sphincs.leafOfIndex L idx
  -- the encoding
  have henc := sp_enc_sound hrows hc htok (hlen _) hfenc
  have hcnt : HashSig.bigEndianBytes 4 (σ.layers L).counter = (vals (.ctr L.val)).take 4 := by
    rw [hctr]; exact be4_ofBE4 (by simp [hlen])
  have hE : HashSig.littleEndianBytes 18 (spEnc P idx σ L D) =
      (ρ (.dig 0)).toBytes ++ (ρ (.dig 1)).toBytes.take 2 := by
    refine Eq.trans ?_ henc.symm
    unfold spEnc
    rw [hcnt, hD]
    rfl
  -- the codeword and the chains
  have hfch' : ∀ i < 72, xDigit ρ i ≠ 3 → CmdFits rd ρ (xChainCmd ρ i) (vals (.chain L.val i)) := by
    intro i hi hd
    have := hfch i hi
    simp only [hd, ↓reduceIte] at this
    exact cmdFitsG_iff.mp this
  obtain ⟨harm, hbytes, hsum, hends⟩ := sp_groups_sound hfree hrows hc hgrp (fun i => hlen _) hfch'
  have hbyte := fun g (hg : g < 18) => digest_arm (hE.trans hbytes) harm hg
  have hdig : ∀ i : Sphincs.ChainIndex,
      Sphincs.TargetSum.base2bDigits (spEnc P idx σ L D) i = ⟨xDigit ρ i.val, xDigit_lt ρ i.val⟩ := by
    intro i
    have hi : i.val < 72 := i.isLt
    ext
    refine (digestDigits_val (spEnc P idx σ L D) hi).trans ?_
    rw [hbyte (i.val / 4) (by omega)]
    rfl
  have hsigns : spSigns P idx σ L D := by
    have h1 := digitSum_bytes (spEnc P idx σ L D)
    have h2 : ∑ g ∈ Finset.range 18, digitSum4 ((spEnc P idx σ L D).toNat / 2 ^ (8 * g) % 256) = 142 := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun g hg => congrArg digitSum4 (hbyte g (Finset.mem_range.mp hg))
    exact h1.trans h2
  refine ⟨hsigns, ?_⟩
  -- the leaf
  have htip : ∀ i : Sphincs.ChainIndex,
      xEnd ρ i.val = HashSig.littleEndianBytes 18 (spTip P idx σ L (spEnc P idx σ L D) i) := by
    intro i
    have hv : (if xDigit ρ i.val = 3 then xEnd ρ i.val else vals (.chain L.val i.val)) =
        vals (.chain L.val i.val) := by
      have := hfch i.val i.isLt
      split
      · rename_i h; simp only [h, ↓reduceIte] at this; exact this.symm
      · rfl
    rw [hends i.val i.isLt, hv]
    unfold spTip
    rw [hdig i, hcv i]
    rfl
  obtain ⟨q, -, htokL, hvalL⟩ := sp_leaf_sound hfree hrows hc hleaf htip
  -- the window
  obtain ⟨hb256, -, -, -⟩ := sp_win_arm hwin
  have hpath : ∀ z < 8, Sphincs.Verification.layerPath σ L z = HashSig.ofLittleEndianBytes 18 (vals (.sib L.val z)) := by
    intro z hz
    have hh : z < Sphincs.layerHeight L := by unfold Sphincs.layerHeight; split <;> omega
    unfold Sphincs.Verification.layerPath
    simp only [hh, ↓reduceDIte]
    exact hsib z hh
  exact sp_path_sound hrows hc hb hb256 htokL hvalL (fun z _ => hlen _) hpath hfsib

/-- **`sp_layer` at layers `0` and `1`**: the key signs `D`, and the token `.tk 19` names a row
whose value is the layer's root above `D`. -/
theorem spLayer_sound_low (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30)
    (hs : Cmd.SatList rd ρ spLayerRef.body) {idx : Sphincs.Index} (hL : L.val < 2)
    (hc : SpCells ρ P L (Sphincs.treeOfIndex L idx) (Sphincs.leafOfIndex L idx) w)
    (hb : (Sphincs.leafOfIndex L idx).val = 256 * w + xWin ρ 0)
    {vals : SpSlot → List UInt8} (hlen : ∀ s, (vals s).length = 18) (hfit : SpLayerFits rd ρ L.val vals)
    {σ : Sphincs.SignatureFields}
    (hctr : (σ.layers L).counter = Sphincs.ofBigEndianBytes 4 ((vals (.ctr L.val)).take 4))
    (hcv : ∀ i, (σ.layers L).chainValues i = HashSig.ofLittleEndianBytes 18 (vals (.chain L.val i.val)))
    (hsib : ∀ z (hz : z < Sphincs.layerHeight L),
      (σ.layers L).authenticationPath ⟨z, hz⟩ = HashSig.ofLittleEndianBytes 18 (vals (.sib L.val z)))
    {S : KeccakState} {D : Sphincs.Digest} (htok : rd.TokenOf (ρ (.dt 2)) S)
    (hD : outputValue S = HashSig.littleEndianBytes 18 D) :
    spSigns P idx σ L D ∧ ∃ S', rd.TokenOf (ρ (.tk 19)) S' ∧
      outputValue S' = HashSig.littleEndianBytes 18 (spUp P idx σ L D) := by
  rw [← spUp8_eq P idx σ hL D]
  exact spLayer_sound hfree hrows hs hc hb hlen hfit hctr hcv hsib htok hD

end
end LeanVM.Guest.B1.Sig
