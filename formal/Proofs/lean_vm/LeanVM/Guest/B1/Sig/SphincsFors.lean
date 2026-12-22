/-
  LeanVM.Guest.B1.Sig.SphincsFors

  `verify_lean_sphincs`'s FORS trees and FORS key, read off its commands.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.KeyStream
public import LeanVM.Guest.B1.Sig.SpDigestBits
public import LeanVM.Guest.B1.Sig.SpVerifyParts
public import LeanVM.Guest.B1.Sig.SphincsVerify
public import LeanVM.Guest.B1.Sig.Codeword
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The FORS trees and the FORS key

The cells a FORS row reads are `EP0` (`spC0`, `P`'s first sixteen bytes), the T cell (`spTf` for the
trees, `spTr` for the key: `P`'s last four bytes, the layer, the tree, the type and the key pair's
first two bytes) and the address cell (the key pair's last two bytes, then the words `w2` and
`w3`). `SpForsAddr` states them as bytes: what the claim's hint and the index's pieces give. Then a
row's prefix is `P ‖ ADRS` (`spf_pre`).

FORS tree `ch`'s rows (`sp_fors_tree`): the low arm's leaf over the hinted secret and its nodes `1`
to `5`, their address cells the arm's constant plus `kp` and `fq[z]`, which the high arm pins; the
high arm's nodes `6` to `10`, the top one writing the root at its place in the key's stream
(`chainEndCells`). With the leaf index `s = 32 hb + b` of the two arms, node `z`'s slot is
`Sphincs.OverPermutation.forsNode` of the node below and the sibling in the order of bit `z - 1` of `s`
(`spf_low_arm`, `spf_high_arm`, the addresses `spf_low_addr`, `spf_high_addr`), so the climb
from the leaf reaches the root (`sp_fors_tree`).

The FORS key's rows are `stream_hash`'s three blocks (`spForsKey_eq`): the first two roots in value
slots, the others in the stream's grid, whose last cell holds the edges `edge 0`, `edge 1` and the
padding byte. The signed slot holds the key's truncated hash (`sp_fors_key`), so it is
`Sphincs.OverPermutation.forsPublicKeyFromSignature` of the signature's FORS part `spForsBytes` at the leaf indices
the arms spell (`sp_fors_sound`, `sp_fors_sound_ref`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}
/-! ## Words and bytes -/

theorem spf_wordN_add (a b : ℕ) : wordN a + wordN b = wordN (a ^^^ b) := by
  rw [wordN, wordN, wordN, word_add_word, Nat.xor_mod_two_pow]
  congr 1
  simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]

theorem spf_wordN_small {n : ℕ} (h : n < 2 ^ 64) : wordN n = word n 0 := by
  rw [wordN, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

theorem spf_cellNat_wordN {n : ℕ} (h : n < 2 ^ 128) : cellNat (wordN n) = n := by
  simp only [cellNat, wordN, word, ofLimbs_limb0, ofLimbs_limb1, kToNat_ofBits]
  omega

theorem spf_cellBytes_wordN {n : ℕ} (h : n < 2 ^ 128) : cellBytes (wordN n) = leBytes n 16 := by
  rw [cellBytes_eq_leBytes, spf_cellNat_wordN h]

theorem spf_take_leBytes (n : ℕ) : (leBytes n 16).take 10 = leBytes n 10 := by
  rw [show (16 : ℕ) = 10 + 6 from rfl, ← leBytes_append, List.take_left' (length_leBytes _ _)]

/-- A row's prefix: the cells `EP0` and the T cell, then the address cell's first ten bytes. -/
theorem spf_thPre_eq (c0 t a : E) :
    thPre c0 t a = cellBytes c0 ++ cellBytes t ++ (cellBytes a).take 10 := by
  have h8 : (K.toBytes (a.limb 0)).length = 8 := length_toBytes _
  rw [show cellBytes a = K.toBytes (a.limb 0) ++ K.toBytes (a.limb 1) from rfl, List.take_append,
    List.take_of_length_le (by omega), h8]
  rfl

/-- The number of little-endian bytes. -/
def spfByteNum : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 256 * spfByteNum bs

theorem spf_leBytes_byteNum : ∀ {bs : List ℕ}, (∀ b ∈ bs, b < 256) →
    leBytes (spfByteNum bs) bs.length = bs.map UInt8.ofNat
  | [], _ => rfl
  | b :: bs, h => by
    have hb := h b (List.mem_cons_self ..)
    rw [List.length_cons, Nat.add_comm, spfByteNum, show 256 = 256 ^ 1 from rfl,
      leBytes_add_mul _ _ _ _ (by omega), spf_leBytes_byteNum fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp [leBytes]

theorem spf_bigEndian_four (x : ℕ) : HashSig.bigEndian 4 x =
    [(x / 256 ^ 3).toUInt8, (x / 256 ^ 2).toUInt8, (x / 256 ^ 1).toUInt8, (x / 256 ^ 0).toUInt8] := rfl

/-- **An address cell's ten bytes**: the key pair's last two bytes, `w2` and `w3` big-endian, from
the number `kp + z x^40 + BE32(j)` (`spBeWord`). -/
theorem spf_addr_bytes {leaf z j : ℕ} (hl : leaf < 32) (hz : z < 256) :
    leBytes (leaf * 2 ^ 8 + z * 2 ^ 40 + spBeWord j) 10 =
      (HashSig.bigEndian 4 leaf).drop 2 ++ HashSig.bigEndian 4 z ++ HashSig.bigEndian 4 j := by
  have hb : leaf * 2 ^ 8 + z * 2 ^ 40 + spBeWord j =
      spfByteNum [0, leaf, 0, 0, 0, z, j / 2 ^ 24 % 256, j / 2 ^ 16 % 256, j / 2 ^ 8 % 256, j % 256] := by
    simp only [spfByteNum, spBeWord]
    norm_num
    omega
  rw [hb, show (10 : ℕ) = [0, leaf, 0, 0, 0, z, j / 2 ^ 24 % 256, j / 2 ^ 16 % 256, j / 2 ^ 8 % 256,
    j % 256].length from rfl, spf_leBytes_byteNum (by simp; omega)]
  simp only [spf_bigEndian_four, List.map_cons, List.map_nil, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [Nat.toUInt8, toNat_uint8_ofNat] <;> norm_num <;> omega

theorem spf_spBeWord_lt (j : ℕ) : spBeWord j < 2 ^ 80 := by
  unfold spBeWord
  omega

/-- A multiple of `2^40` XORed with a number below it adds. -/
theorem spf_xor_low {k Y : ℕ} (hk : k < 2 ^ 40) (hY : 2 ^ 40 ∣ Y) : k ^^^ Y = k + Y := by
  obtain ⟨q, rfl⟩ := hY
  rw [Nat.xor_comm, two_pow_mul_xor hk, Nat.add_comm]

theorem spf_dvd_addr (z j : ℕ) : 2 ^ 40 ∣ z * 2 ^ 40 + spBeWord j :=
  ⟨z + 2 ^ 8 * (j / 2 ^ 24 % 256 + j / 2 ^ 16 % 256 * 2 ^ 8 + j / 2 ^ 8 % 256 * 2 ^ 16 + j % 256 * 2 ^ 24), by
    unfold spBeWord; ring⟩

/-- `z x^40` and `BE32(v)` XOR to their sum. -/
theorem spf_inner_xor (z v : ℕ) (hz : z < 2 ^ 8) : z * 2 ^ 40 ^^^ spBeWord v = z * 2 ^ 40 + spBeWord v := by
  have e : spBeWord v = 2 ^ 48 * (v / 2 ^ 24 % 256 + v / 2 ^ 16 % 256 * 2 ^ 8 + v / 2 ^ 8 % 256 * 2 ^ 16 +
      v % 256 * 2 ^ 24) := by unfold spBeWord; ring
  rw [e, Nat.xor_comm, two_pow_mul_xor (by omega)]
  ring

/-! ## The FORS address -/

/-- **The cells a FORS tree's rows read, as bytes of `P ‖ ADRS`**: `EP0` holds `P`'s first sixteen
bytes, the T cell `P`'s last four, the layer, the tree, the type and the key pair's first two bytes
(`tf` for the FORS trees' type, `tr` for the FORS key's), and the key pair's cell holds the key
pair's last two bytes (`leaf < 32`). -/
structure SpForsAddr (ρ : SphName → E) (P : List UInt8) (tree leaf : ℕ) : Prop where
  len : P.length = 20
  leaf_lt : leaf < 32
  c0 : cellBytes (spC0.eval ρ) = P.take 16
  tf : cellBytes (spTf.eval ρ) = P.drop 16 ++ HashSig.bigEndian 1 0 ++ HashSig.bigEndian 8 tree ++
    HashSig.bigEndian 1 Sphincs.OverPermutation.AddressType.forsTree ++ (HashSig.bigEndian 4 leaf).take 2
  tr : cellBytes (spTr.eval ρ) = P.drop 16 ++ HashSig.bigEndian 1 0 ++ HashSig.bigEndian 8 tree ++
    HashSig.bigEndian 1 Sphincs.OverPermutation.AddressType.forsRoots ++ (HashSig.bigEndian 4 leaf).take 2
  kp : (spKp 0).eval ρ = word (leaf * 2 ^ 8) 0

/-- **A row's prefix is `P ‖ ADRS`** when the cells hold the bytes (`SpForsAddr`) and the address
cell is `kp + z x^40 + BE32(j)`. -/
theorem spf_pre {c0 t a : E} {P : List UInt8} {tree leaf type z j : ℕ} (hl : leaf < 32) (hz : z < 256)
    (hc0 : cellBytes c0 = P.take 16)
    (ht : cellBytes t = P.drop 16 ++ HashSig.bigEndian 1 0 ++ HashSig.bigEndian 8 tree ++
      HashSig.bigEndian 1 type ++ (HashSig.bigEndian 4 leaf).take 2)
    (ha : a = wordN (leaf * 2 ^ 8 + z * 2 ^ 40 + spBeWord j)) :
    thPre c0 t a = P ++ HashSig.address 0 tree type leaf z j := by
  have hlt : leaf * 2 ^ 8 + z * 2 ^ 40 + spBeWord j < 2 ^ 128 := by
    have := spf_spBeWord_lt j
    omega
  rw [spf_thPre_eq, hc0, ht, ha, spf_cellBytes_wordN hlt, spf_take_leBytes, spf_addr_bytes hl hz,
    HashSig.address]
  conv_rhs => rw [← List.take_append_drop 16 P, ← List.take_append_drop 2 (HashSig.bigEndian 4 leaf)]
  simp only [List.append_assoc]

/-- A FORS node's prefix. -/
theorem SpForsAddr.pre_node {P : List UInt8} {tree leaf : ℕ} (h : SpForsAddr ρ P tree leaf) {a : E} {z j : ℕ}
    (hz : z < 256) (ha : a = wordN (leaf * 2 ^ 8 + z * 2 ^ 40 + spBeWord j)) :
    thPre (spC0.eval ρ) (spTf.eval ρ) a =
      P ++ HashSig.address 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf z j :=
  spf_pre h.leaf_lt hz h.c0 h.tf ha

/-- The FORS key's prefix, its address cell the key pair's alone. -/
theorem SpForsAddr.pre_key {P : List UInt8} {tree leaf : ℕ} (h : SpForsAddr ρ P tree leaf) :
    thPre (spC0.eval ρ) (spTr.eval ρ) ((spKp 0).eval ρ) =
      P ++ HashSig.address 0 tree Sphincs.OverPermutation.AddressType.forsRoots leaf := by
  refine spf_pre (z := 0) (j := 0) h.leaf_lt (by norm_num) h.c0 h.tr ?_
  rw [h.kp, ← spf_wordN_small (by have := h.leaf_lt; omega)]
  simp [spBeWord]

/-! ## The address terms -/

theorem spInner_eval {z : ℕ} (hz : z < 2 ^ 8) (v : ℕ) :
    (spInner z v : Tm SphName).eval ρ = wordN (z * 2 ^ 40 ^^^ spBeWord v) := by
  rw [spf_inner_xor z v hz]
  rfl

/-- The low half's number lemma: node `z`'s address, over the arms' bits. -/
theorem spf_low_num : ∀ z < 6, ∀ ch < 17, ∀ hb < 32, ∀ b' < 2 ^ (5 - z),
    spBeWord (hb * 2 ^ (5 - z)) ^^^ (z * 2 ^ 40 ^^^ spBeWord (ch * 2 ^ (10 - z) + b')) =
      z * 2 ^ 40 + spBeWord (ch * 2 ^ (10 - z) + (hb * 2 ^ (5 - z) + b')) := by native_decide

/-- **A low node's address cell** `kp + fq[z] + (z x^40 + BE32(ch 2^(10-z) + b >> z))`, with
`fq[z] = BE32(hb 2^(5-z))`: node `z`'s address at the leaf index `32 hb + b`. -/
theorem spf_low_addr {ch hb b z leaf : ℕ} (hch : ch < 17) (hh : hb < 32) (hb' : b < 32) (hz : z ≤ 5)
    (hl : leaf < 32) (hkp : (spKp 0).eval ρ = word (leaf * 2 ^ 8) 0)
    (hfq : ρ (.fq ch z) = wordN (spBeWord (hb * 2 ^ (5 - z)))) :
    (Tm.add (Tm.add (spKp 0) (sv (.fq ch z))) (spInner z (ch * 2 ^ (spHeight - z) + b / 2 ^ z))).eval ρ =
      wordN (leaf * 2 ^ 8 + z * 2 ^ 40 + spBeWord (ch * 2 ^ (10 - z) + (32 * hb + b) / 2 ^ z)) := by
  have hsh : (32 * hb + b) / 2 ^ z = hb * 2 ^ (5 - z) + b / 2 ^ z := by
    interval_cases z <;> omega
  have hH : spHeight = 10 := rfl
  have hb2 : b / 2 ^ z < 2 ^ (5 - z) := by interval_cases z <;> omega
  simp only [Tm.eval, spInner_eval (by omega : z < 2 ^ 8), hkp, hfq, hH]
  rw [← spf_wordN_small (show leaf * 2 ^ 8 < 2 ^ 64 by omega), spf_wordN_add, spf_wordN_add, Nat.xor_assoc, hsh,
    spf_low_num z (by omega) ch hch hb hh _ hb2]
  rw [spf_xor_low (by omega) (spf_dvd_addr _ _), Nat.add_assoc]

/-- **A high node's address cell** `kp + (z x^40 + BE32(ch 2^(10-z) + hb >> (z - 5)))`, `5 ≤ z`:
node `z`'s address at the leaf index `32 hb + b`. -/
theorem spf_high_addr {ch hb b z leaf : ℕ} (hb' : b < 32) (hz5 : 5 ≤ z) (hz : z ≤ 10)
    (hl : leaf < 32) (hkp : (spKp 0).eval ρ = word (leaf * 2 ^ 8) 0) :
    (Tm.add (spKp 0) (spInner z (ch * 2 ^ (spHeight - z) + hb / 2 ^ (z - spHalf)))).eval ρ =
      wordN (leaf * 2 ^ 8 + z * 2 ^ 40 + spBeWord (ch * 2 ^ (10 - z) + (32 * hb + b) / 2 ^ z)) := by
  have hsh : (32 * hb + b) / 2 ^ z = hb / 2 ^ (z - 5) := by
    interval_cases z <;> omega
  have hH : spHeight = 10 := rfl
  have hHalf : spHalf = 5 := rfl
  simp only [Tm.eval, spInner_eval (by omega : z < 2 ^ 8), hkp, hH, hHalf, hsh]
  rw [← spf_wordN_small (show leaf * 2 ^ 8 < 2 ^ 64 by omega), spf_wordN_add,
    spf_inner_xor _ _ (by omega)]
  rw [spf_xor_low (by omega) (spf_dvd_addr _ _), Nat.add_assoc]

/-! ## One-block hashes -/

/-- **`Th(P, ADRS, x)` is one step**: the output value of `P ‖ ADRS ‖ x`'s padded block. -/
theorem spf_th_kstep {P adr x : List UInt8} (h : (P ++ adr ++ x).length < 136) :
    Id.run (Sphincs.OverPermutation.tweakableHash (m := Id) keccakF1600 P adr x) = kstep (P ++ adr) x := by
  rw [kstep_eq_kHash (by simpa using h)]
  rfl

theorem spf_length_address (layer tree type keyPair w2 w3 : ℕ) :
    (HashSig.address layer tree type keyPair w2 w3).length = 22 := by
  simp [HashSig.address, HashSig.bigEndian]

/-- A FORS node or leaf, over at most 40 bytes. -/
theorem spf_forsNode_kstep {P : List UInt8} (hP : P.length = 20) (tree leaf c z i : ℕ) {x : List UInt8}
    (hx : x.length ≤ 40) :
    Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf c z i x) =
      kstep (P ++ HashSig.address 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf z
        (c * 2 ^ (Sphincs.forsTreeHeight - z) + i)) x :=
  spf_th_kstep (by simp only [List.length_append, hP, spf_length_address]; omega)

theorem spf_zipIdx_map_range {α : Type} (n : ℕ) (g : ℕ → α) :
    ((List.range n).map g).zipIdx = (List.range n).map fun i => (g i, i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem spf_zip_map_range {α β : Type} (n : ℕ) (f : ℕ → α) (g : ℕ → β) :
    ((List.range n).map f).zip ((List.range n).map g) = (List.range n).map fun i => (f i, g i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem spf_mapM_id {α β : Type} (f : α → Id β) : ∀ l : List α,
    Id.run (l.mapM f) = l.map fun a => Id.run (f a)
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, List.map_cons]
    simp only [Id.run_bind, Id.run_pure]
    rw [spf_mapM_id f l]

/-- **A climb is its nodes**: when node `z + 1` is the hash of node `z` and the sibling `z` in the
order of the index's bit `z`, the climb from node `0` over the first `n` siblings reaches node `n`. -/
theorem spf_climb_of_nodes {node : ℕ → ℕ → HashSig.HashInput → Id HashSig.HashInput} {index : ℕ}
    {sib cur : ℕ → HashSig.HashInput} :
    ∀ n, (∀ z < n, cur (z + 1) = Id.run (node (z + 1) (index / 2 ^ (z + 1))
        (if index / 2 ^ z % 2 = 0 then cur z ++ sib z else sib z ++ cur z))) →
      Id.run (Sphincs.OverPermutation.climb node (cur 0) index ((List.range n).map sib)) = cur n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := spf_climb_of_nodes n fun z hz => h z (by omega)
    unfold Sphincs.OverPermutation.climb at ih ⊢
    rw [spf_zipIdx_map_range] at ih ⊢
    rw [List.range_succ, List.map_append, List.foldlM_append]
    simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, bind_pure, Id.run_bind]
    rw [ih]
    exact (h n (by omega)).symm

/-! ## Rows -/

/-- **An addressed one-value row** of a FORS tree: the step over the prefix of the slot. -/
theorem spf_thValue_step {P : List UInt8} {tree leaf z j : ℕ} (hA : SpForsAddr ρ P tree leaf) (hz : z < 256)
    {a x0 x1 : Tm SphName} {outs : List (Tm SphName)} {p : ℕ}
    (ha : a.eval ρ = wordN (leaf * 2 ^ 8 + z * 2 ^ 40 + spBeWord j))
    (h : (thValue spC0 spTf a [x0, x1] outs p).Sat rd ρ) :
    placedBytes (placeAt p) (outs.map (Tm.eval ρ)) =
      kstep (P ++ HashSig.address 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf z j)
        (slotValue (x0.eval ρ) (x1.eval ρ)) := by
  rw [thValue_sat h, hA.pre_node hz ha]

/-- **A node row** of a FORS tree: the step over the prefix of the two slots, in the order of its
bit. -/
theorem spf_node_row {P : List UInt8} {tree leaf z j bit : ℕ} (hA : SpForsAddr ρ P tree leaf) (hz : z < 256)
    {a x0 x1 y0 y1 : Tm SphName} {outs : List (Tm SphName)} {p : ℕ}
    (ha : a.eval ρ = wordN (leaf * 2 ^ 8 + z * 2 ^ 40 + spBeWord j))
    (h : Cmd.SatList rd ρ [if bit = 0 then thNode spC0 spTf a [x0, x1] [y0, y1] outs p
      else thNode spC0 spTf a [y0, y1] [x0, x1] outs p]) :
    placedBytes (placeAt p) (outs.map (Tm.eval ρ)) =
      kstep (P ++ HashSig.address 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf z j)
        (if bit = 0 then slotValue (x0.eval ρ) (x1.eval ρ) ++ slotValue (y0.eval ρ) (y1.eval ρ)
          else slotValue (y0.eval ρ) (y1.eval ρ) ++ slotValue (x0.eval ρ) (x1.eval ρ)) := by
  by_cases hb : bit = 0
  · rw [ite_eq_left hb] at h ⊢
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true] at h
    rw [thNode_sat h, hA.pre_node hz ha]
  · rw [ite_eq_right hb] at h ⊢
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true] at h
    rw [thNode_sat h, hA.pre_node hz ha]

/-! ## A FORS tree -/

/-- Tree `ch`'s secret value. -/
noncomputable def spfSec (ρ : SphName → E) (ch : ℕ) : List UInt8 := slotValue (ρ (.fsec ch 0)) (ρ (.fsec ch 1))

/-- Tree `ch`'s sibling `z`. -/
noncomputable def spfSib (ρ : SphName → E) (ch z : ℕ) : List UInt8 :=
  slotValue (ρ (.fsib ch (2 * z))) (ρ (.fsib ch (2 * z + 1)))

/-- Tree `ch`'s node `z`'s slot, `z < 10`. -/
noncomputable def spfCur (ρ : SphName → E) (ch z : ℕ) : List UInt8 :=
  slotValue (ρ (.fcur ch (2 * z))) (ρ (.fcur ch (2 * z + 1)))

/-- Tree `ch`'s root, where its top node writes it: the FORS key's stream, at byte `chainEndAt ch`
of the cells `chainEndCells`. -/
noncomputable def spfRoot (ρ : SphName → E) (ch : ℕ) : List UInt8 :=
  placedBytes (placeAt (chainEndAt ch)) ((chainEndCells (fun k => sv (.rv k)) spRgTm ch).map (Tm.eval ρ))

/-- Tree `ch`'s node `z`'s value: its slot below the top, the root at the top. -/
noncomputable def spfNode (ρ : SphName → E) (ch z : ℕ) : List UInt8 :=
  if z = Sphincs.forsTreeHeight then spfRoot ρ ch else spfCur ρ ch z

/-- Tree `ch`'s opening in the signature: its secret, then its siblings. -/
noncomputable def spfOpen (ρ : SphName → E) (ch : ℕ) : List UInt8 :=
  spfSec ρ ch ++ (List.range Sphincs.forsTreeHeight).flatMap (spfSib ρ ch)

theorem length_spfOpen (ch : ℕ) : (spfOpen ρ ch).length = (Sphincs.forsTreeHeight + 1) * HashSig.valueBytes := by
  rw [spfOpen, List.length_append, spfSec, length_slotValue,
    length_flatMap_range (f := spfSib ρ ch) (k := 20) (fun _ => length_slotValue _ _)]
  rfl

/-- The prefix of FORS node `z` of tree `ch` at the leaf index `s`. -/
def spfPre (P : List UInt8) (tree leaf ch s z : ℕ) : List UInt8 :=
  P ++ HashSig.address 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf z (ch * 2 ^ (Sphincs.forsTreeHeight - z) + s / 2 ^ z)

/-- Children `u` (the node below) and `v` (the sibling) in the order of the index's bit `z`. -/
def spfOrder (s z : ℕ) (u v : List UInt8) : List UInt8 := if s / 2 ^ z % 2 = 0 then u ++ v else v ++ u

/-- **A tree's low arm** (`sp_fors_low`): the leaf over the secret and nodes `1` to `5`, over the
pins `fq` the high arm makes. -/
theorem spf_low_arm {ch b hb : ℕ} {P : List UInt8} {tree leaf : ℕ} (hA : SpForsAddr ρ P tree leaf)
    (hch : ch < 17) (hb' : b < 32) (hh : hb < 32)
    (hfq : ∀ z ≤ 5, ρ (.fq ch z) = wordN (spBeWord (hb * 2 ^ (5 - z))))
    (hlow : Cmd.SatList rd ρ (spForsLow ch b)) :
    spfCur ρ ch 0 = kstep (spfPre P tree leaf ch (32 * hb + b) 0) (spfSec ρ ch) ∧
      ∀ z < 5, spfCur ρ ch (z + 1) = kstep (spfPre P tree leaf ch (32 * hb + b) (z + 1))
        (spfOrder (32 * hb + b) z (spfCur ρ ch z) (spfSib ρ ch z)) := by
  simp only [spForsLow, Cmd.satList_unroll] at hlow
  refine ⟨?_, fun z hz => ?_⟩
  · have h0 := hlow 0 le_rfl (by show 0 < 5 + 1; omega)
    simp only [↓reduceIte, Cmd.satList_cons, Cmd.satList_nil, and_true] at h0
    have e := spf_thValue_step hA (by omega : 0 < 256)
      (spf_low_addr hch hh hb' (by omega) hA.leaf_lt hA.kp (hfq 0 (by omega))) h0
    simp only [spfPre, Sphincs.forsTreeHeight, Nat.pow_zero, Nat.div_one] at e ⊢
    exact e
  · have hn := hlow (z + 1) (Nat.zero_le _) (by show z + 1 < 5 + 1; omega)
    simp only [Nat.add_one_ne_zero, ↓reduceIte] at hn
    have e := spf_node_row hA (by omega : z + 1 < 256)
      (spf_low_addr hch hh hb' (by omega) hA.leaf_lt hA.kp (hfq (z + 1) (by omega))) hn
    have hbit : b / 2 ^ (z + 1 - 1) % 2 = (32 * hb + b) / 2 ^ z % 2 := by
      rw [Nat.add_sub_cancel]
      interval_cases z <;> omega
    have e1 : 2 * (z + 1) - 2 = 2 * z := by omega
    have e2 : 2 * (z + 1) - 1 = 2 * z + 1 := by omega
    simp only [Tm.eval, sv, e1, e2, hbit] at e
    simp only [spfPre, spfOrder, Sphincs.forsTreeHeight]
    exact e

/-- **A tree's high arm** (`sp_fors_high`): its pins, then nodes `6` to `10`, the top one writing
the root. -/
theorem spf_high_arm {ch b hb : ℕ} {P : List UInt8} {tree leaf : ℕ} (hA : SpForsAddr ρ P tree leaf)
    (hb' : b < 32) (hhigh : Cmd.SatList rd ρ (spForsHigh ch hb)) :
    (∀ z ≤ 5, ρ (.fq ch z) = wordN (spBeWord (hb * 2 ^ (5 - z)))) ∧
      ∀ z, 5 ≤ z → z < 10 → spfNode ρ ch (z + 1) = kstep (spfPre P tree leaf ch (32 * hb + b) (z + 1))
        (spfOrder (32 * hb + b) z (spfCur ρ ch z) (spfSib ρ ch z)) := by
  simp only [spForsHigh, Cmd.satList_append, Cmd.satList_unroll] at hhigh
  obtain ⟨hpin, hnode⟩ := hhigh
  refine ⟨fun z hz => ?_, fun z hz5 hz => ?_⟩
  · have := hpin z (Nat.zero_le _) (by show z < 5 + 1; omega)
    have h1 : ρ (.fq ch z) = wordN (adrsW 0 (hb * 2 ^ (5 - z))) := this.1
    rw [h1]
    exact congrArg wordN (by simp only [adrsW, spBeWord, Nat.zero_mul, Nat.zero_add])
  · have hn := hnode (z + 1) (by show 5 + 1 ≤ z + 1; omega) (by show z + 1 < 10 + 1; omega)
    have hbit : hb / 2 ^ (z + 1 - 1 - spHalf) % 2 = (32 * hb + b) / 2 ^ z % 2 := by
      show hb / 2 ^ (z + 1 - 1 - 5) % 2 = _
      rw [Nat.add_sub_cancel]
      interval_cases z <;> omega
    have e1 : 2 * (z + 1) - 2 = 2 * z := by omega
    have e2 : 2 * (z + 1) - 1 = 2 * z + 1 := by omega
    have hne : z + 1 ≠ spHeight → spfNode ρ ch (z + 1) = spfCur ρ ch (z + 1) := fun h => by
      unfold spfNode
      rw [ite_eq_right (show z + 1 ≠ Sphincs.forsTreeHeight from h)]
    by_cases ht : z + 1 = spHeight
    · rw [ite_eq_left ht, ite_eq_left ht] at hn
      have e := spf_node_row hA (by omega : z + 1 < 256)
        (spf_high_addr hb' (by omega) (by omega) hA.leaf_lt hA.kp) hn
      simp only [Tm.eval, sv, e1, e2, hbit] at e
      rw [spfNode, ite_eq_left (show z + 1 = Sphincs.forsTreeHeight from ht)]
      simp only [spfPre, spfOrder, Sphincs.forsTreeHeight]
      exact e
    · rw [ite_eq_right ht, ite_eq_right ht] at hn
      have e := spf_node_row hA (by omega : z + 1 < 256)
        (spf_high_addr hb' (by omega) (by omega) hA.leaf_lt hA.kp) hn
      simp only [Tm.eval, sv, e1, e2, hbit] at e
      rw [hne ht]
      simp only [spfPre, spfOrder, Sphincs.forsTreeHeight]
      exact e

/-! ## The dispatches -/

/-- FORS window `i`'s arm, below `SP_FORS_ARMS`. -/
noncomputable def spfArm (ρ : SphName → E) (i : ℕ) : ℕ := logG (ρ (.fw i)) spArms

/-- **A dispatch takes the arm of its word**, below `n ≤ 256`. -/
theorem spf_match_arm {X : Type} {rd : Reader} {ρ : X → E} {x : X} {n : ℕ} (hn : n ≤ 256)
    {f : ℕ → List (Cmd X)} (h : Cmd.Sat rd ρ (.match_ (.v x) ((List.range n).map f))) :
    logG (ρ x) n < n ∧ Cmd.SatList rd ρ (f (logG (ρ x) n)) := by
  obtain ⟨i, hi, e, hs⟩ := (Cmd.satArms_iff 0 _).mp h
  simp only [List.length_map, List.length_range] at hi
  simp only [Tm.eval, Nat.zero_add] at e
  have hk : logG (ρ x) n = i := logG_eq hi (by omega) e
  rw [hk]
  exact ⟨hi, by simpa using hs⟩

/-- **A FORS tree's dispatches**: the arms of its two halves, and their commands. -/
theorem spf_tree_arms {ch : ℕ} (h : Cmd.SatList rd ρ (spForsTree ch)) :
    spfArm ρ (2 * ch) < 32 ∧ spfArm ρ (2 * ch + 1) < 32 ∧
      Cmd.SatList rd ρ (spForsLowArm ch (spfArm ρ (2 * ch))) ∧
      Cmd.SatList rd ρ (spForsHighArm ch (spfArm ρ (2 * ch + 1))) := by
  simp only [spForsTree, Cmd.satList_cons, Cmd.satList_nil, and_true] at h
  obtain ⟨hlo, hl⟩ := spf_match_arm (by native_decide) h.1
  obtain ⟨hho, hh⟩ := spf_match_arm (by native_decide) h.2
  exact ⟨hlo, hho, hl, hh⟩

/-- **A FORS tree reaches its root**: with its cells the FORS tree address's, the leaf over the
hinted secret at the arms' leaf index `32 hb + b` is node `0`'s value, and the climb from it over
the hinted siblings reaches the root the top node writes into the FORS key's stream. -/
theorem sp_fors_tree {ch : ℕ} (hch : ch < 17) {P : List UInt8} {tree leaf : ℕ} (hA : SpForsAddr ρ P tree leaf)
    (hs : Cmd.SatList rd ρ (spForsTree ch)) :
    Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch 0
        (32 * spfArm ρ (2 * ch + 1) + spfArm ρ (2 * ch)) (spfSec ρ ch)) = spfCur ρ ch 0 ∧
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch) (spfCur ρ ch 0)
        (32 * spfArm ρ (2 * ch + 1) + spfArm ρ (2 * ch))
        ((List.range Sphincs.forsTreeHeight).map (spfSib ρ ch))) = spfRoot ρ ch := by
  obtain ⟨hb, hh, hlo, hhi⟩ := spf_tree_arms hs
  generalize spfArm ρ (2 * ch) = b at hb hlo ⊢
  generalize spfArm ρ (2 * ch + 1) = hb' at hh hhi ⊢
  have hlowrows : Cmd.SatList rd ρ (spForsLow ch b) := by
    simp only [spForsLowArm, Cmd.satList_append] at hlo
    exact hlo.1.1
  have hhighrows : Cmd.SatList rd ρ (spForsHigh ch hb') := by
    simp only [spForsHighArm, Cmd.satList_append] at hhi
    exact hhi.1
  obtain ⟨hfq, hhigh⟩ := spf_high_arm hA hb hhighrows
  obtain ⟨h0, hlow⟩ := spf_low_arm hA hch hb hh hfq hlowrows
  have hlen : ∀ z, (spfOrder (32 * hb' + b) z (spfCur ρ ch z) (spfSib ρ ch z)).length ≤ 40 := fun z => by
    unfold spfOrder
    split <;> simp [spfCur, spfSib]
  have hcur : ∀ z < Sphincs.forsTreeHeight, spfNode ρ ch z = spfCur ρ ch z := fun z hz => by
    unfold spfNode
    rw [ite_eq_right (by omega)]
  refine ⟨?_, ?_⟩
  · rw [spf_forsNode_kstep hA.len _ _ _ _ _ (by simp [spfSec]), h0]
    simp [spfPre]
  · have hroot : spfNode ρ ch Sphincs.forsTreeHeight = spfRoot ρ ch := by
      unfold spfNode
      rw [ite_eq_left rfl]
    have hc0 : spfCur ρ ch 0 = spfNode ρ ch 0 := (hcur 0 (by native_decide)).symm
    rw [hc0, ← hroot]
    refine spf_climb_of_nodes (cur := spfNode ρ ch) (sib := spfSib ρ ch) Sphincs.forsTreeHeight fun z hz => ?_
    rw [spf_forsNode_kstep hA.len _ _ _ _ _ (by rw [hcur z hz]; exact hlen z), hcur z hz]
    have hz' : z < 10 := hz
    by_cases hz5 : z < 5
    · rw [hcur (z + 1) (by show z + 1 < 10; omega)]
      exact hlow z hz5
    · exact hhigh z (by omega) hz'

/-! ## The FORS key -/

/-- **The stream's last cell's edges**: the low limb's word `edge 0`, in `K`, and `edge 1`, in `K`
below `2^48`, which the stream's last cell `edge 0 + y (edge 1 + x^48)` holds before the padding
byte `0x01`. -/
def SpEdges (ρ : SphName → E) : Prop :=
  ∃ e0 e1 : ℕ, e0 < 2 ^ 64 ∧ e1 < 2 ^ 48 ∧ ρ (.edge 0) = word e0 0 ∧ ρ (.edge 1) = word e1 0

/-- The FORS key's rows are `stream_hash`'s three blocks, over the stream's first two values `rv`,
its grid `rg` with the last cell's edges, and the states `rst`. -/
theorem spForsKey_eq : spForsKey = streamHash spC0 spTr (spKp 0) (fun k => sv (.rv k)) spRgTm
    (fun j => sv (.rst j)) [sv (.signed 0 0), sv (.signed 0 1)] spRootsLast 3 := rfl

/-- Roots `0` and `1` are the first two value slots. -/
theorem spfRoot_zero : spfRoot ρ 0 = slotValue (ρ (.rv 0)) (ρ (.rv 1)) := rfl

theorem spfRoot_one : spfRoot ρ 1 = slotValue (ρ (.rv 2)) (ρ (.rv 3)) := rfl

/-- **Root `i ≥ 2`** is the grid's value `i`. -/
theorem spfRoot_grid {i : ℕ} (hi : 2 ≤ i) : spfRoot ρ i = gridValue (fun k => (spRgTm k).eval ρ) i := by
  unfold spfRoot gridValue
  rw [chainEndCells, chainEndAt, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hp : placeAt ((42 + 20 * i) % 16) = gridPlace i := Fin.ext (by simp only [placeAt, gridPlace]; omega)
  rw [hp, List.map_map]
  rfl

theorem length_spfRoot_grid {i : ℕ} (hi : 2 ≤ i) : (spfRoot ρ i).length = 20 := by
  rw [spfRoot_grid hi]
  exact length_gridValue _ _

theorem spf_gridValue_congr {st st' : ℕ → E} {i : ℕ}
    (h : ∀ k < (42 + 20 * i) / 16 - gridStart + placedCells (gridPlace i), st k = st' k) :
    gridValue st i = gridValue st' i := by
  unfold gridValue
  congr 1
  refine List.map_congr_left fun k hk => h _ ?_
  have := List.mem_range.mp hk
  omega

/-- The grid's cells a value reads are among the stream's. -/
theorem spf_grid_in : ∀ i < 17, 2 ≤ i → ∀ k < (42 + 20 * i) / 16 - gridStart + placedCells (gridPlace i),
    k < 20 := by native_decide

theorem spf_streamGrid_getD (ρ : SphName → E) {k : ℕ} (hk : k < 20) :
    (streamGrid ρ spRgTm spRootsLast).getD k 0 = (spRgTm k).eval ρ := by
  rw [List.getD_eq_getElem?_getD, streamGrid, List.getElem?_map, List.getElem?_range (by
    show k < 23 + 1 - gridStart; simp only [gridStart]; omega)]
  rfl

/-- The stream's last cell: `edge 0 + y (edge 1 + x^48)`, whose last two bytes are `0x01`, `0`. -/
theorem spf_lastCell (hE : SpEdges ρ) :
    (cellBytes ((spRgTm 19).eval ρ)).drop 14 = [1, 0] := by
  obtain ⟨e0, e1, h0, h1, he0, he1⟩ := hE
  have e : (spRgTm 19).eval ρ = cellOf e0 (e1 + 2 ^ 48) := by
    have hh : spRootsLast - gridStart = 19 := rfl
    unfold spRgTm
    rw [ite_eq_right (show (19 : ℕ) ≠ 0 by omega), ite_eq_left hh.symm]
    simp only [Tm.eval, he0, he1, yW_eq]
    have hx : e1 ^^^ 2 ^ 48 = e1 + 2 ^ 48 := by
      have := two_pow_mul_xor (s := 48) (q := 1) (r := e1) h1
      rw [Nat.mul_one] at this
      rw [Nat.xor_comm, this]
      omega
    rw [word_add_word, hx, show (0 : ℕ) ^^^ 0 = 0 from rfl, pack_y]
  rw [e, cellBytes_cellOf h0 (by omega), List.drop_append, List.drop_of_length_le (by simp)]
  simp only [length_leBytes, List.nil_append]
  rw [show (14 : ℕ) - 8 = 6 from rfl, show (8 : ℕ) = 6 + 2 from rfl, ← leBytes_append, List.drop_left' (length_leBytes _ _)]
  have : (e1 + 2 ^ 48) / 256 ^ 6 = 1 := by omega
  rw [this]
  rfl

theorem spf_flatMap_range (f : ℕ → List UInt8) (n : ℕ) :
    (List.range (n + 2)).flatMap f = f 0 ++ f 1 ++ (List.range n).flatMap (fun j => f (j + 2)) := by
  induction n with
  | zero => simp [List.range_succ]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 from rfl, List.range_succ, List.flatMap_append, ih, @List.range_succ n,
      List.flatMap_append]
    simp [List.append_assoc]

/-- **The stream's grid bytes**: from byte `18`, the roots `2` to `16`, then the padding byte `0x01`
and a zero. -/
theorem spf_grid_bytes (hE : SpEdges ρ) :
    (cellsBytes (streamGrid ρ spRgTm spRootsLast)).drop 18 =
      (List.range 15).flatMap (fun j => spfRoot ρ (j + 2)) ++ 1 :: List.replicate 1 0 := by
  set G := streamGrid ρ spRgTm spRootsLast with hG
  have hlen : G.length = 20 := by
    rw [hG, length_streamGrid (by native_decide)]
    rfl
  have h1 := gridValues_bytes G (n := 17) (by omega)
  have h2 : ∀ j < 15, gridValue (fun k => G.getD k 0) (j + 2) = spfRoot ρ (j + 2) := fun j hj => by
    rw [spfRoot_grid (by omega)]
    refine spf_gridValue_congr fun k hk => ?_
    rw [hG, spf_streamGrid_getD ρ (spf_grid_in (j + 2) (by omega) (by omega) k hk)]
  rw [show 17 - 2 = 15 from rfl, List.flatMap_congr fun j hj => h2 j (List.mem_range.mp hj)] at h1
  rw [h1]
  have hG18 : G = (List.range 19).map (fun k => (spRgTm k).eval ρ) ++ [(spRgTm 19).eval ρ] := by
    rw [hG, streamGrid, show spRootsLast + 1 - gridStart = 19 + 1 from rfl, List.range_succ, List.map_append]
    rfl
  have hA : (cellsBytes ((List.range 19).map (fun k => (spRgTm k).eval ρ))).length = 304 := by
    rw [length_cellsBytes]
    simp
  have htl : ((cellsBytes G).drop 18).drop 300 = [1, 0] := by
    rw [List.drop_drop, hG18, cellsBytes_append, List.drop_append, List.drop_of_length_le (by omega), hA]
    simp only [List.nil_append, cellsBytes_cons, cellsBytes_nil, List.append_nil]
    rw [show 300 + 18 - 304 = 14 from rfl]
    exact spf_lastCell hE
  have hsplit := List.take_append_drop 300 ((cellsBytes G).drop 18)
  rw [htl] at hsplit
  rw [show 20 * (17 - 2) = 300 from rfl]
  exact hsplit.symm

/-- **The FORS key's slot**: the three blocks' last output is the truncated hash of the key's input,
`P ‖ ADRS ‖ roots`, with the roots the trees' tops write into its stream. -/
theorem sp_fors_key {P : List UInt8} {tree leaf : ℕ} (hA : SpForsAddr ρ P tree leaf) (hE : SpEdges ρ)
    (hk : Cmd.SatList rd ρ spForsKey) :
    slotValue (ρ (.signed 0 0)) (ρ (.signed 0 1)) =
      kHash (P ++ HashSig.address 0 tree Sphincs.OverPermutation.AddressType.forsRoots leaf ++
        (List.range 17).flatMap (spfRoot ρ)) := by
  rw [spForsKey_eq] at hk
  have hvb : ((List.range 15).flatMap fun j => spfRoot ρ (j + 2)).length + 40 = 20 * 17 := by
    rw [length_flatMap_range (k := 20) (fun j => length_spfRoot_grid (by omega))]
  have h := streamHash_value (B := 3) (last := spRootsLast) (n := 17) (z := 1) (by norm_num) (by native_decide)
    (by native_decide) (spf_grid_bytes hE) hvb (by norm_num) (by norm_num) rfl hk
  rw [hA.pre_key] at h
  rw [show (17 : ℕ) = 15 + 2 from rfl, spf_flatMap_range, spfRoot_zero, spfRoot_one]
  simp only [List.append_assoc] at h ⊢
  exact h

/-- **The FORS trees and the FORS key**: when the commands of the trees and of the key hold, with the
cells holding `P ‖ ADRS` (`SpForsAddr`) and the stream's last cell's edges (`SpEdges`), the bottom
layer's signed slot is the FORS key `Sphincs.OverPermutation.forsPublicKeyFromSignature` reaches from the FORS
part of the signature at the leaf indices the arms spell. -/
theorem sp_fors_sound (hts : Cmd.SatList rd ρ (unroll 0 spTrees spForsTree)) (hk : Cmd.SatList rd ρ spForsKey)
    {P : List UInt8} {tree leaf : ℕ} (hA : SpForsAddr ρ P tree leaf) (hE : SpEdges ρ) :
    slotValue (ρ (.signed 0 0)) (ρ (.signed 0 1)) =
      Id.run (Sphincs.OverPermutation.forsPublicKeyFromSignature (m := Id) keccakF1600 P tree leaf
        (spIndicesN (spfArm ρ)) (spForsBytes ρ)) := by
  have htrees : ∀ ch < 17, Cmd.SatList rd ρ (spForsTree ch) := fun ch hch =>
    (Cmd.satList_unroll _ _ _).mp hts ch (Nat.zero_le _) hch
  have hch : Sphincs.OverPermutation.chunks (spForsBytes ρ) ((Sphincs.forsTreeHeight + 1) * HashSig.valueBytes) =
      (List.range 17).map (spfOpen ρ) :=
    chunks_flatMap (f := spfOpen ρ) (by native_decide) length_spfOpen 17
  have hroot : ∀ ch < 17, Id.run (do
      let lh ← Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch 0
        (32 * spfArm ρ (2 * ch + 1) + spfArm ρ (2 * ch)) ((spfOpen ρ ch).take HashSig.valueBytes)
      Sphincs.OverPermutation.climb (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch) lh
        (32 * spfArm ρ (2 * ch + 1) + spfArm ρ (2 * ch))
        (Sphincs.OverPermutation.chunks ((spfOpen ρ ch).drop HashSig.valueBytes) HashSig.valueBytes)) = spfRoot ρ ch := by
    intro ch hc
    obtain ⟨h0, h1⟩ := sp_fors_tree hc hA (htrees ch hc)
    have hl : (spfSec ρ ch).length = HashSig.valueBytes := length_slotValue _ _
    rw [spfOpen, List.take_left' hl, List.drop_left' hl,
      chunks_flatMap (f := spfSib ρ ch) (k := HashSig.valueBytes) (by native_decide) (fun _ => length_slotValue _ _),
      Id.run_bind, h0]
    exact h1
  have hroots : Id.run (((spIndicesN (spfArm ρ)).zip (Sphincs.OverPermutation.chunks (spForsBytes ρ)
      ((Sphincs.forsTreeHeight + 1) * HashSig.valueBytes))).zipIdx.mapM fun (x : (ℕ × List UInt8) × ℕ) => do
        let lh ← Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf x.2 0 x.1.1 (x.1.2.take HashSig.valueBytes)
        Sphincs.OverPermutation.climb (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf x.2) lh x.1.1
          (Sphincs.OverPermutation.chunks (x.1.2.drop HashSig.valueBytes) HashSig.valueBytes)) =
      (List.range 17).map (spfRoot ρ) := by
    rw [hch, spIndicesN, show Sphincs.forsTreeCount = 17 from rfl, spf_zip_map_range, spf_zipIdx_map_range,
      spf_mapM_id, List.map_map]
    exact List.map_congr_left fun ch hc => hroot ch (List.mem_range.mp hc)
  have hkv := sp_fors_key hA hE hk
  unfold Sphincs.OverPermutation.forsPublicKeyFromSignature
  simp only [Id.run_bind] at hroots ⊢
  rw [hroots, hkv, ← List.flatMap_def]
  rfl

/-- **The trees' and the key's commands of `verify_lean_sphincs`**. -/
theorem spf_ref_parts (hs : Cmd.SatList rd ρ sphincsRef) :
    Cmd.SatList rd ρ (unroll 0 spTrees spForsTree) ∧ Cmd.SatList rd ρ spForsKey := by
  simp only [sphincsRef, Cmd.satList_append] at hs
  obtain ⟨⟨⟨⟨-, h2⟩, h3⟩, -⟩, -⟩ := hs
  exact ⟨h2, h3⟩

/-- **`sp_fors_sound` for the whole of `verify_lean_sphincs`'s commands.** -/
theorem sp_fors_sound_ref (hs : Cmd.SatList rd ρ sphincsRef) {P : List UInt8} {tree leaf : ℕ}
    (hA : SpForsAddr ρ P tree leaf) (hE : SpEdges ρ) :
    slotValue (ρ (.signed 0 0)) (ρ (.signed 0 1)) =
      Id.run (Sphincs.OverPermutation.forsPublicKeyFromSignature (m := Id) keccakF1600 P tree leaf
        (spIndicesN (spfArm ρ)) (spForsBytes ρ)) :=
  sp_fors_sound (spf_ref_parts hs).1 (spf_ref_parts hs).2 hA hE

end
end LeanVM.Guest.B1.Sig
