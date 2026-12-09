/-
  LeanVM.Guest.B1.Sig.SphincsFors

  `verify_lean_sphincs`'s FORS trees and FORS key, read off its commands at a table reader.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsMdBits
public import LeanVM.Guest.B1.Sig.SpRows
public import LeanVM.Guest.B1.Sig.KStream
public import LeanVM.Guest.CoreKeccak
import LeanVM.Guest.B1.Sig.KDigest
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Tower
import LeanVM.Parameters.Field
import Common.Codec
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The FORS trees and the FORS key

* `spForsTree_sound`: FORS tree `ch`'s leaf row (`start`, under the shift `SP_FORS_HALF`) and its
  ten node rows, each with a value that fits its row (`CmdFitsG`), compute the root
  `Sphincs.Verification.forsTreeRecover` reaches at the leaf its two windows spell, and the top
  node writes it into the roots' stream at its slot (`spRootWindow`). A row's address is
  `forsNodeAddress`: lane `3` from the base cell `hx[SP_K0] + SP_FORS_TYPE`, lane `4` from the
  window cell and the immediate under the shift (`rowPrefix_shift`).
* `spForsKey_sound`: the key's five rows absorb `PK.seed`, the roots' address and the stream's
  first `504` bytes, then the padding block: the last row's value is
  `Sphincs.Verification.forsPublicKey` of the roots, named by the token `fk[6]`.

Both read `hx[SP_K0]` as the number `2^40 τ + e` of the bottom layer's tree and leaf (`hK0`), and
`PK.seed` in the claim's cells `0` and `1` (`SpQP`, layer `0`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## Words -/

theorem word_add_word (a b c d : ℕ) : word a b + word c d = word (a ^^^ c) (b ^^^ d) := by
  rw [eq_ofLimbs (word a b + word c d), limb_add, limb_add]
  simp only [word, ofLimbs_limb0, ofLimbs_limb1, K.ofBits_xor]

/-- `y x^k` times a word of `K` below `x^(64 - k)`. -/
theorem word_y_mul {k n : ℕ} (hk : k < 64) (hn : n < 2 ^ (64 - k)) :
    word 0 (2 ^ k) * word n 0 = word 0 (n * 2 ^ k) := by
  rw [word_eOfNat n, eOfNat, word, ofLimbs_mul_ofK, mul_comm (K.ofBits (2 ^ k)),
    ofBits_mul_two_pow hk hn, K.ofBits_zero, zero_mul]
  rfl

/-- `yShl k` is `y x^k`. -/
theorem eval_yShl (k : ℕ) : (yShl k).eval ρ = word 0 (2 ^ k) := by
  simp only [yShl, Tm.eval, spWordN, yTower]
  rw [show (18446744073709551616 : ℕ) * 2 ^ k = 2 ^ 64 * 2 ^ k from rfl, Nat.mul_mod_right,
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- The words of an address cell: the tree above bit `40`, the type above bit `32`, the key pair. -/
theorem addr_xor {τ e t : ℕ} (he : e < 2 ^ 32) (ht : t < 2 ^ 8) :
    (2 ^ 40 * τ + e) ^^^ 2 ^ 32 * t = 2 ^ 40 * τ + 2 ^ 32 * t + e := by
  have e1 : 2 ^ 40 * τ + e = 2 ^ 32 * (2 ^ 8 * τ) ^^^ e := by
    rw [two_pow_mul_xor he]; ring
  rw [e1, Nat.xor_assoc, Nat.xor_comm e, ← Nat.xor_assoc, ← two_pow_mul_xor_distrib,
    two_pow_mul_xor ht, two_pow_mul_xor he]
  ring

/-! ## The flags -/

theorem spNodeFlags_bits (l : Bool) (s : ℕ) : (spNodeFlags l s).toKeccakFlagBits =
    { odd := true, kp := true, nodeL := l, nodeR := !l, shift := some (fin8 s), more := true } := by
  have hv : ∀ (l : Bool) (x : Fin 8),
      KeccakFlagBits.valid { odd := true, kp := true, nodeL := l, nodeR := !l, shift := some x, more := true } =
        true := by decide
  simp only [spNodeFlags, KeccakFlags.ofBits, hv, ↓reduceDIte]

theorem spTopFlags_bits (l : Bool) (s j : ℕ) : (spTopFlags l s j).toKeccakFlagBits =
    { odd := true, kp := true, nodeL := l, nodeR := !l, shift := some (fin8 s), w0 := true,
      w1 := true, sw := some (fin8 j) } := by
  have hv : ∀ (l : Bool) (x y : Fin 8),
      KeccakFlagBits.valid
        { odd := true, kp := true, nodeL := l, nodeR := !l, shift := some x, w0 := true, w1 := true, sw := some y } =
        true := by decide
  simp only [spTopFlags, KeccakFlags.ofBits, hv, ↓reduceDIte]

/-- The leaf row's flags. -/
abbrev spStartFlags : KeccakFlags :=
  .ofBits { odd := true, kp := true, start := true, shift := some (fin8 spHalf), more := true }

theorem spStartFlags_bits : spStartFlags.toKeccakFlagBits =
    { odd := true, kp := true, start := true, shift := some (fin8 spHalf), more := true } := by
  decide

/-! ## The cells of a row -/

/-- The cells a row reads below its payload: its first three message words, the flags skipping
none of them. -/
theorem cellsOf_low {f : KeccakFlags} (hd : f.dig = false) (ws : List E) {c : Fin 9}
    (hc : c.val < 3) : cellsOf f ws c = ws.getD c.val 0 := by
  have : f.skips c = false := by
    simp only [KeccakFlagBits.skips, hd, Bool.and_false, Bool.false_or, Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    omega
  simp [cellsOf, this, cells9]

theorem spNode_oddTail (f : KeccakFlags) (c1 cell : Tm SphName) :
    OddTail (cellsOf f ((spNodeMsgs c1 cell).map (Tm.eval ρ))) 0 (2 ^ 32) := by
  unfold cellsOf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split <;>
    first | rfl | (rename_i h; simp [KeccakFlagBits.skips] at h)

theorem start_oddTail {f : KeccakFlags} (hl : f.nodeL = false) (cell : Tm SphName) :
    OddTail (cellsOf f ((spStartMsgs cell).map (Tm.eval ρ))) (2 ^ 16) 0 := by
  unfold cellsOf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split <;>
    first | rfl | (rename_i h; simp [KeccakFlagBits.skips, hl] at h)

/-! ## The FORS cells -/

/-- The base cell `hx[SP_K0] + SP_FORS_TYPE`: the bottom tree above bit `40`, the type, the
bottom leaf. -/
theorem eval_spBase {τ e : ℕ} (he : e < 2 ^ 32) (hK0 : ρ (.hx spK0) = word (2 ^ 40 * τ + e) 0) :
    spBase.eval ρ = word (2 ^ 40 * τ + 2 ^ 32 * Sphincs.AddressType.forsTree.word + e) 0 := by
  simp only [spBase, Tm.eval, hK0, word_add_word, Nat.xor_zero]
  rw [show spForsType = 2 ^ 32 * Sphincs.AddressType.forsTree.word from rfl,
    addr_xor he (by decide)]

/-- The low window's cell: the base, `fh[ch] + SP_FORS_ARMS ch` at `x^8 y`. -/
theorem eval_spCellL {ch h N : ℕ} (hch : ch < spTrees) (hh : h < spArms)
    (hbase : spBase.eval ρ = word N 0) (hfh : ρ (.fh ch) = word h 0) :
    (spCellL ch).eval ρ = word N (2 ^ 8 * (2 ^ 5 * ch + h)) := by
  have hs : (yShl 8).eval ρ = word 0 (2 ^ 8) := eval_yShl 8
  unfold spCellL
  by_cases h0 : ch = 0
  · subst h0
    simp only [↓reduceIte, Tm.eval, hbase, hs, hfh]
    rw [word_y_mul (by norm_num) (by simp only [spArms] at hh; omega), word_add_word]
    congr 1
    · simp
    · simp; ring
  · simp only [h0, ↓reduceIte, Tm.eval, hbase, hs, hfh, word_add_word, Nat.xor_zero]
    have hx : h ^^^ spArms * ch = 2 ^ 5 * ch + h := by
      rw [Nat.xor_comm, show spArms = 2 ^ 5 from rfl, two_pow_mul_xor (by simp only [spArms] at hh; omega)]
    rw [hx, word_y_mul (by norm_num) (by simp only [spTrees, spArms] at hch hh; omega), word_add_word]
    congr 1
    · simp
    · simp; ring

/-- The high window's cell: the base, `ch` at `x^8 y`. -/
theorem eval_spCellH {ch N : ℕ} (hbase : spBase.eval ρ = word N 0) :
    (spCellH ch).eval ρ = word N (2 ^ 8 * ch) := by
  unfold spCellH
  by_cases h0 : ch = 0
  · subst h0
    simp only [↓reduceIte, hbase, Nat.mul_zero]
  · simp only [h0, ↓reduceIte, Tm.eval, hbase, spWordN, yTower, word_add_word]
    rw [show (18446744073709551616 : ℕ) * 2 ^ 8 * ch = 2 ^ 64 * (2 ^ 8 * ch) by ring, Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ (by norm_num), Nat.xor_zero, Nat.zero_xor]

/-! ## Addresses -/

theorem forsNodeAddress_eq (idx : Sphincs.Index) (ch : Sphincs.ForsTreeIndex) (z node : ℕ) :
    Sphincs.forsNodeAddress idx ch z node = Sphincs.makeAddress 0 (idx.val / 2 ^ 8) .forsTree
      (idx.val % 2 ^ 8) z (ch.val * 2 ^ (10 - z) + node) := by
  simp [Sphincs.forsNodeAddress, Sphincs.forsAddress, Sphincs.keyAddress, Sphincs.treeOfIndex,
    Sphincs.leafOfIndex, Sphincs.bitsBelowLayer, Sphincs.layerHeight, Sphincs.forsTreeHeight]

/-- A FORS row's prefix: `PK.seed` and the node `node` at height `z` of tree `ch`, from the base
cell's low limb and the window cell's high limb `x^8 w` under the shift `s`, `2^s w + y` the
address's last word. -/
theorem fors_prefix {f : KeccakFlags} (hk : f.kp = true) {s : Fin 8} (hsh : f.shift = some s)
    {cells : Fin 9 → E} {imm : K} {P : Sphincs.PublicParameter} {idx : Sphincs.Index}
    {ch : Sphincs.ForsTreeIndex} {z w y node : ℕ} (hq : SpQP (cells 0) (cells 1) P 0)
    (h3 : (cells 2).limb 0 = K.ofBits (2 ^ 40 * (idx.val / 2 ^ 8) +
      2 ^ 32 * Sphincs.AddressType.forsTree.word + idx.val % 2 ^ 8))
    (hc : (cells 2).limb 1 = K.ofBits (2 ^ 8 * w))
    (himm : imm = K.ofBits (2 ^ (8 - s.val) * (2 ^ 32 * z + y))) (hy : y < 2 ^ s.val)
    (hw : 2 ^ s.val * w + y < 2 ^ 32) (hz : z < 2 ^ 24)
    (hn : 2 ^ s.val * w + y = ch.val * 2 ^ (10 - z) + node) :
    RowPrefix f cells imm (spPrefix P (Sphincs.forsNodeAddress idx ch z node)) := by
  have hi := idx.isLt
  have hτ : idx.val / 2 ^ 8 < 2 ^ 24 := by
    simp only [Sphincs.indexBits] at hi; omega
  rw [forsNodeAddress_eq, ← hn]
  exact rowPrefix_shift hk hsh (by norm_num) hτ (by omega) hq h3 hc himm hy hw hz

/-! ## A node row -/

/-- **A node row's output**: its token naming `S`, a `nodeR` row (`b`) hashes the hinted value,
then `S`'s; a `nodeL` row the other way round. -/
theorem sp_node_out (hrows : rd.rows ≤ 2 ^ 30) {p : ℕ} (hp : p < rd.rows) {f : KeccakFlags}
    {msgs : List E} {tok : E} {outs : List E} {imm : ℕ} (hK : KeccakAt rd p msgs tok outs imm f)
    {S : KeccakState} (htok : rd.TokenOf tok S) {v : List UInt8} (hv : v.length = 18)
    {input : KeccakState} (hin : keccakInput f (cellsOf f msgs) (K.ofBits imm) (rd.prev p) v = some input)
    (hout : rd.out p = keccakF1600 input) {pre : List UInt8}
    (hpre : RowPrefix f (cellsOf f msgs) (K.ofBits imm) pre) (ht : OddTail (cellsOf f msgs) 0 (2 ^ 32))
    {b : Bool} (hR : f.nodeR = b) (hL : f.nodeL = !b) :
    rd.out p = keccakF1600 (xorRate zeroState (padBlock (pre ++
      (if b then v ++ outputValue S else outputValue S ++ v)))) := by
  have hlink : f.linked = true := by
    cases b <;> simp [KeccakFlagBits.linked, hR, hL]
  rw [hK.prev_of_tokenOf hrows hp hlink htok] at hin
  rw [hout]
  cases b
  · rw [spNodeL_input hL hpre ht S hv hin]; rfl
  · rw [spNodeR_input hR hpre ht S hv hin]; rfl

/-- **An addressed node's value**: the output value of a row hashing `PK.seed`, the address and
two values. -/
theorem sp_node_value (P : Sphincs.PublicParameter) (a : Sphincs.Address) (u w : List UInt8)
    (hu : u.length = 18) (hw : w.length = 18) :
    outputValue (keccakF1600 (xorRate zeroState (padBlock (spPrefix P a ++ (u ++ w))))) =
      HashSig.littleEndianBytes 18
        (Id.run (Sphincs.Verification.addressedHash (m := Id) keccakF1600 P a (u ++ w))) :=
  sp_value P a (by simp [hu, hw])

/-! ## A FORS tree -/

/-- The cell of the roots' stream FORS tree `ch`'s top node writes first. -/
abbrev spRootCell (ch : ℕ) : ℕ := (48 + 18 * ch) / 16 - 3

/-- **Where FORS tree `ch`'s root sits**: the window at its slot of the two stream cells its top
node writes. -/
def spRootWindow (ρ : SphName → E) (ch : ℕ) : List UInt8 :=
  streamWindow (fin8 ch) (ρ (.root (spRootCell ch))) (ρ (.root (spRootCell ch + 1)))

/-- The digest an 18-byte value reads as. -/
abbrev spDigestOfBytes (v : List UInt8) : Sphincs.Digest := HashSig.ofLittleEndianBytes 18 v

theorem le18_spDigestOfBytes {v : List UInt8} (hv : v.length = 18) :
    HashSig.littleEndianBytes 18 (spDigestOfBytes v) = v :=
  HashSig.littleEndianBytes_ofLittleEndianBytes hv

/-- FORS tree `ch`'s path folded `n` levels up from the value `value`. -/
noncomputable abbrev spForsFold (P : Sphincs.PublicParameter) (idx : Sphincs.Index)
    (ch : Sphincs.ForsTreeIndex) (leaf : ℕ) (op : Sphincs.ForsTreeOpening) (n : ℕ)
    (value : Sphincs.Digest) : Sphincs.Digest :=
  Id.run (Sphincs.foldPath (m := Id)
    (fun level node ↦ Sphincs.Verification.tweakableHash keccakF1600 P (.forsNode idx ch (level + 1) node))
    leaf (fun level ↦ if h : level < Sphincs.forsTreeHeight then op.path ⟨level, h⟩ else 0) n value)

theorem le18_forsTreeRecover (P : Sphincs.PublicParameter) (idx : Sphincs.Index)
    (ch : Sphincs.ForsTreeIndex) (leaf : Sphincs.ForsLeafIndex) (op : Sphincs.ForsTreeOpening) :
    HashSig.littleEndianBytes 18 (Id.run (Sphincs.Verification.forsTreeRecover (m := Id) keccakF1600 P idx ch
        leaf op)) =
      HashSig.littleEndianBytes 18 (spForsFold P idx ch leaf.val op 10
        (Id.run (Sphincs.Verification.forsLeafHash (m := Id) keccakF1600 P idx ch leaf op.secret))) :=
  rfl

theorem spForsFold_succ (P : Sphincs.PublicParameter) (idx : Sphincs.Index)
    (ch : Sphincs.ForsTreeIndex) (leaf : ℕ) (op : Sphincs.ForsTreeOpening) {z : ℕ} (hz : z < 10)
    (value : Sphincs.Digest) :
    spForsFold P idx ch leaf op (z + 1) value =
      Id.run (Sphincs.Verification.addressedHash (m := Id) keccakF1600 P
        (Sphincs.forsNodeAddress idx ch (z + 1) (leaf / 2 ^ (z + 1)))
        (if leaf.testBit z then Sphincs.nodePayload (op.path ⟨z, hz⟩) (spForsFold P idx ch leaf op z value)
          else Sphincs.nodePayload (spForsFold P idx ch leaf op z value) (op.path ⟨z, hz⟩))) := by
  simp only [spForsFold, Sphincs.foldPath, Sphincs.forsTreeHeight, hz, ↓reduceDIte]
  rfl

theorem testBit_eq_bne (x n : ℕ) : x.testBit n = !(x / 2 ^ n % 2 == 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with h | h <;> simp [h]

/-! ## The rows' commands -/

theorem spSecretCmd_eq (ρ : SphName → E) (ch : ℕ) :
    spSecretCmd ρ ch = .keccak (spStartMsgs (spCellL ch)) nLast
      [.v (.ftk ch 0), .v (.ftk ch 1), .v (.ftk ch 2)] (spFw ρ (2 * ch) * 2 ^ (8 - spHalf)) spStartFlags := by
  simp only [spSecretCmd, spForsLow, List.cons_append, List.headD_cons]

theorem spForsSibCmd_low (ρ : SphName → E) {ch z : ℕ} (hz : z < spHalf) :
    spForsSibCmd ρ ch z = .keccak (spNodeMsgs (.v (.c 1)) (spCellL ch)) (.v (.ftk ch (z + 2)))
      [.v (.ftk ch (z + 1)), .v (.ftk ch (z + 2)), .v (.ftk ch (z + 3))]
      (((z + 1) * 2 ^ 32 + spFw ρ (2 * ch) / 2 ^ (z + 1)) * 2 ^ (8 - spHalf + (z + 1)))
      (spNodeFlags (spFw ρ (2 * ch) / 2 ^ z % 2 == 0) (spHalf - (z + 1))) := by
  have hz5 : z < 5 := hz
  simp only [spForsSibCmd, hz, ↓reduceIte, spForsLow, List.cons_append]
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_map, List.length_range']; exact hz),
    List.getElem?_map, List.getElem?_range' (by exact hz)]
  simp only [Option.map_some, Option.getD_some, Nat.one_mul, show 1 + z = z + 1 by omega,
    Nat.add_sub_cancel]

theorem spForsSibCmd_mid (ρ : SphName → E) {ch z : ℕ} (hz : spHalf ≤ z) (hz' : z + 1 < spHeight) :
    spForsSibCmd ρ ch z = .keccak (spNodeMsgs (.v (.c 1)) (spCellH ch)) (.v (.ftk ch (z + 2)))
      [.v (.ftk ch (z + 1)), .v (.ftk ch (z + 2)), .v (.ftk ch (z + 3))]
      (((z + 1) * 2 ^ 32 + spFw ρ (2 * ch + 1) / 2 ^ (z + 1 - spHalf)) * 2 ^ (z + 1 + 8 - spHeight))
      (spNodeFlags (spFw ρ (2 * ch + 1) / 2 ^ (z - spHalf) % 2 == 0) (spHeight - (z + 1))) := by
  have h5 : ¬ z < spHalf := by omega
  simp only [spHalf, spHeight] at hz hz'
  simp only [spForsSibCmd, h5, ↓reduceIte, spForsHigh]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_map, List.length_range', spHalf]; omega),
    List.getElem?_map, List.getElem?_range' (by simp only [spHalf]; omega)]
  simp only [Option.map_some, Option.getD_some, Nat.one_mul, spHalf, spHeight,
    show 5 + 1 + (z - 5) = z + 1 by omega, show z + 1 ≠ 10 by omega, ↓reduceIte,
    show z + 1 - 1 - 5 = z - 5 by omega]

theorem spForsSibCmd_top (ρ : SphName → E) (ch : ℕ) :
    spForsSibCmd ρ ch (spHeight - 1) = .keccak (spNodeMsgs (.v (.c 1)) (spCellH ch)) (.v (.ftk ch 11))
      [.v (.root (spRootCell ch)), .v (.root (spRootCell ch + 1))] (10 * 2 ^ 32 * 2 ^ 8)
      (spTopFlags (spFw ρ (2 * ch + 1) / 2 ^ 4 % 2 == 0) 0 ch) := by
  simp only [spForsSibCmd, spHalf, spHeight, show ¬ (10 - 1 < 5) by omega, ↓reduceIte, spForsHigh]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_map, List.length_range']; omega),
    List.getElem?_map, List.getElem?_range' (by omega)]
  simp only [Option.map_some, Option.getD_some]
  rfl

/-! ## FORS tree `ch` -/

/-- FORS tree `ch`'s leaf, its windows' arms: the low window the low five bits. -/
noncomputable def spForsLeaf (ρ : SphName → E) (ch : ℕ) : ℕ := spFw ρ (2 * ch) + 32 * spFw ρ (2 * ch + 1)

section Tree

variable {P : Sphincs.PublicParameter} {idx : Sphincs.Index} {ch : ℕ} {N : ℕ}

/-- **A node of FORS tree `ch`**: from the token naming the state whose value is the current node,
the row at height `z + 1` with a fitting sibling `v` computes the parent, names it by its token, and
the top one writes it at the root's window. -/
theorem spFors_node (hrows : rd.rows ≤ 2 ^ 30) (hch : ch < spTrees)
    (hq : SpQP (ρ (.c 0)) (ρ (.c 1)) P 0)
    (hbase : spBase.eval ρ = word (2 ^ 40 * (idx.val / 2 ^ 8) +
      2 ^ 32 * Sphincs.AddressType.forsTree.word + idx.val % 2 ^ 8) 0)
    (hk : spFw ρ (2 * ch) < spArms) (hh : spFw ρ (2 * ch + 1) < spArms)
    (hfh : ρ (.fh ch) = word (spFw ρ (2 * ch + 1)) 0) {z : ℕ} (hz : z < spHeight)
    {S : KeccakState} {cur : Sphincs.Digest} (htok : rd.TokenOf (ρ (.ftk ch (z + 2))) S)
    (hS : outputValue S = HashSig.littleEndianBytes 18 cur) {v : List UInt8} (hv : v.length = 18)
    (hfit : CmdFitsG rd ρ (spForsSibCmd ρ ch z) v) :
    ∃ p < rd.rows, outputValue (rd.out p) = HashSig.littleEndianBytes 18
        (Id.run (Sphincs.Verification.addressedHash (m := Id) keccakF1600 P
          (Sphincs.forsNodeAddress idx ⟨ch, hch⟩ (z + 1) (spForsLeaf ρ ch / 2 ^ (z + 1)))
          (if (spForsLeaf ρ ch).testBit z then Sphincs.nodePayload (spDigestOfBytes v) cur
            else Sphincs.nodePayload cur (spDigestOfBytes v)))) ∧
      (z + 1 < spHeight → rd.TokenOf (ρ (.ftk ch (z + 3))) (rd.out p)) ∧
      (z + 1 = spHeight → spRootWindow ρ ch = outputValue (rd.out p)) := by
  simp only [spArms, spHeight, spTrees] at hk hh hz hch
  have hpay : ∀ b : Bool, (if b then v ++ outputValue S else outputValue S ++ v) =
      (if b then Sphincs.nodePayload (spDigestOfBytes v) cur
        else Sphincs.nodePayload cur (spDigestOfBytes v)) := by
    intro b
    cases b <;> simp [Sphincs.nodePayload, le18_spDigestOfBytes hv, hS]
  have hlen : ∀ b : Bool, (if b then v ++ outputValue S else outputValue S ++ v).length = 36 := by
    intro b; cases b <;> simp [hv]
  -- the three kinds of row
  by_cases hlow : z < 5
  · rw [spForsSibCmd_low ρ (by simpa only [spHalf] using hlow)] at hfit
    obtain ⟨p, hp, hK, input, hin, hout⟩ := hfit
    set f := spNodeFlags (spFw ρ (2 * ch) / 2 ^ z % 2 == 0) (spHalf - (z + 1))
    have hfb := spNodeFlags_bits (spFw ρ (2 * ch) / 2 ^ z % 2 == 0) (spHalf - (z + 1))
    have hd : f.dig = false := by exact congrArg KeccakFlagBits.dig hfb
    set msgs := (spNodeMsgs (.v (.c 1)) (spCellL ch)).map (Tm.eval ρ)
    have hc0 := cellsOf_low hd msgs (c := 0) (by decide)
    have hc1 := cellsOf_low hd msgs (c := 1) (by decide)
    have hc2 := cellsOf_low hd msgs (c := 2) (by decide)
    have hcell := eval_spCellL (ρ := ρ) (by simpa only [spTrees] using hch)
      (by simpa only [spArms] using hh) hbase hfh
    have hpre : RowPrefix f (cellsOf f msgs) (K.ofBits (((z + 1) * 2 ^ 32 + spFw ρ (2 * ch) / 2 ^ (z + 1)) *
        2 ^ (8 - spHalf + (z + 1)))) (spPrefix P (Sphincs.forsNodeAddress idx ⟨ch, hch⟩ (z + 1)
          (spForsLeaf ρ ch / 2 ^ (z + 1)))) := by
      refine fors_prefix (s := fin8 (spHalf - (z + 1))) (w := 2 ^ 5 * ch + spFw ρ (2 * ch + 1)) (y := spFw ρ (2 * ch) / 2 ^ (z + 1))
        (by exact congrArg KeccakFlagBits.kp hfb) (by exact congrArg KeccakFlagBits.shift hfb) ?_ ?_ ?_ ?_ ?_ ?_
        (by omega) ?_
      · rw [hc0, hc1]; exact hq
      · rw [hc2]; show ((spCellL ch).eval ρ).limb 0 = _; rw [hcell]; rfl
      · rw [hc2]; show ((spCellL ch).eval ρ).limb 1 = _; rw [hcell]; rfl
      · congr 1; simp only [fin8, spHalf]; interval_cases z <;> norm_num <;> ring
      · simp only [fin8, spHalf]; interval_cases z <;> norm_num <;> omega
      · simp only [fin8, spHalf]; interval_cases z <;> norm_num <;> omega
      · simp only [fin8, spHalf, spForsLeaf]; interval_cases z <;> norm_num <;> omega
    have e : spFw ρ (2 * ch) / 2 ^ z % 2 = spForsLeaf ρ ch / 2 ^ z % 2 := by
      simp only [spForsLeaf]; interval_cases z <;> omega
    have hb : f.nodeR = (spForsLeaf ρ ch).testBit z := by
      rw [show f.nodeR = _ from congrArg KeccakFlagBits.nodeR hfb, testBit_eq_bne]
      dsimp only
      rw [e]
    have hb' : f.nodeL = !(spForsLeaf ρ ch).testBit z := by
      rw [show f.nodeL = _ from congrArg KeccakFlagBits.nodeL hfb, testBit_eq_bne, Bool.not_not]
      dsimp only
      rw [e]
    have hval := sp_node_out hrows hp hK htok hv hin hout hpre (spNode_oddTail f _ _) hb hb'
    refine ⟨p, hp, ?_, fun _ => ?_, fun he => absurd he (by simp only [spHeight]; omega)⟩
    · rw [hval, ← hpay]
      exact sp_value P _ (by rw [hlen]; omega)
    · have := KeccakAt.tokenOf_more hp hK (by exact congrArg KeccakFlagBits.more hfb)
      simpa [Tm.eval] using this
  by_cases hmid : z < 9
  · rw [spForsSibCmd_mid ρ (by simp only [spHalf]; omega) (by simp only [spHeight]; omega)] at hfit
    obtain ⟨p, hp, hK, input, hin, hout⟩ := hfit
    set f := spNodeFlags (spFw ρ (2 * ch + 1) / 2 ^ (z - spHalf) % 2 == 0) (spHeight - (z + 1))
    have hfb := spNodeFlags_bits (spFw ρ (2 * ch + 1) / 2 ^ (z - spHalf) % 2 == 0) (spHeight - (z + 1))
    have hd : f.dig = false := by exact congrArg KeccakFlagBits.dig hfb
    set msgs := (spNodeMsgs (.v (.c 1)) (spCellH ch)).map (Tm.eval ρ)
    have hc0 := cellsOf_low hd msgs (c := 0) (by decide)
    have hc1 := cellsOf_low hd msgs (c := 1) (by decide)
    have hc2 := cellsOf_low hd msgs (c := 2) (by decide)
    have hcell := eval_spCellH (ρ := ρ) (ch := ch) hbase
    have hpre : RowPrefix f (cellsOf f msgs) (K.ofBits (((z + 1) * 2 ^ 32 + spFw ρ (2 * ch + 1) / 2 ^ (z + 1 - spHalf)) *
        2 ^ (z + 1 + 8 - spHeight))) (spPrefix P (Sphincs.forsNodeAddress idx ⟨ch, hch⟩ (z + 1)
          (spForsLeaf ρ ch / 2 ^ (z + 1)))) := by
      refine fors_prefix (s := fin8 (spHeight - (z + 1))) (w := ch) (y := spFw ρ (2 * ch + 1) / 2 ^ (z + 1 - spHalf))
        (by exact congrArg KeccakFlagBits.kp hfb) (by exact congrArg KeccakFlagBits.shift hfb) ?_ ?_ ?_ ?_ ?_ ?_
        (by omega) ?_
      · rw [hc0, hc1]; exact hq
      · rw [hc2]; show ((spCellH ch).eval ρ).limb 0 = _; rw [hcell]; rfl
      · rw [hc2]; show ((spCellH ch).eval ρ).limb 1 = _; rw [hcell]; rfl
      · congr 1; simp only [fin8, spHalf, spHeight]
        interval_cases z <;> first | omega | (norm_num; ring)
      · simp only [fin8, spHalf, spHeight]; interval_cases z <;> first | omega | (norm_num; omega)
      · simp only [fin8, spHalf, spHeight]; interval_cases z <;> first | omega | (norm_num; omega)
      · simp only [fin8, spHalf, spHeight, spForsLeaf]; interval_cases z <;> first | omega | (norm_num; omega)
    have e : spFw ρ (2 * ch + 1) / 2 ^ (z - spHalf) % 2 = spForsLeaf ρ ch / 2 ^ z % 2 := by
      simp only [spForsLeaf, spHalf]; interval_cases z <;> omega
    have hb : f.nodeR = (spForsLeaf ρ ch).testBit z := by
      rw [show f.nodeR = _ from congrArg KeccakFlagBits.nodeR hfb, testBit_eq_bne]
      dsimp only
      rw [e]
    have hb' : f.nodeL = !(spForsLeaf ρ ch).testBit z := by
      rw [show f.nodeL = _ from congrArg KeccakFlagBits.nodeL hfb, testBit_eq_bne, Bool.not_not]
      dsimp only
      rw [e]
    have hval := sp_node_out hrows hp hK htok hv hin hout hpre (spNode_oddTail f _ _) hb hb'
    refine ⟨p, hp, ?_, fun _ => ?_, fun he => absurd he (by simp only [spHeight]; omega)⟩
    · rw [hval, ← hpay]
      exact sp_value P _ (by rw [hlen]; omega)
    · have := KeccakAt.tokenOf_more hp hK (by exact congrArg KeccakFlagBits.more hfb)
      simpa [Tm.eval] using this
  · have hz9 : z = 9 := by omega
    subst hz9
    rw [show (9 : ℕ) = spHeight - 1 from rfl, spForsSibCmd_top] at hfit
    obtain ⟨p, hp, hK, input, hin, hout⟩ := hfit
    set f := spTopFlags (spFw ρ (2 * ch + 1) / 2 ^ 4 % 2 == 0) 0 ch
    have hfb := spTopFlags_bits (spFw ρ (2 * ch + 1) / 2 ^ 4 % 2 == 0) 0 ch
    have hd : f.dig = false := by exact congrArg KeccakFlagBits.dig hfb
    set msgs := (spNodeMsgs (.v (.c 1)) (spCellH ch)).map (Tm.eval ρ)
    have hc0 := cellsOf_low hd msgs (c := 0) (by decide)
    have hc1 := cellsOf_low hd msgs (c := 1) (by decide)
    have hc2 := cellsOf_low hd msgs (c := 2) (by decide)
    have hcell := eval_spCellH (ρ := ρ) (ch := ch) hbase
    have hpre : RowPrefix f (cellsOf f msgs) (K.ofBits (10 * 2 ^ 32 * 2 ^ 8))
        (spPrefix P (Sphincs.forsNodeAddress idx ⟨ch, hch⟩ (9 + 1) (spForsLeaf ρ ch / 2 ^ (9 + 1)))) := by
      refine fors_prefix (s := fin8 0) (w := ch) (y := 0)
        (by exact congrArg KeccakFlagBits.kp hfb) (by exact congrArg KeccakFlagBits.shift hfb) ?_ ?_ ?_ ?_ ?_ ?_
        (by omega) ?_
      · rw [hc0, hc1]; exact hq
      · rw [hc2]; show ((spCellH ch).eval ρ).limb 0 = _; rw [hcell]; rfl
      · rw [hc2]; show ((spCellH ch).eval ρ).limb 1 = _; rw [hcell]; rfl
      · rfl
      · simp [fin8]
      · simp only [fin8]; norm_num; omega
      · simp only [fin8, spForsLeaf]; norm_num; omega
    have e : spFw ρ (2 * ch + 1) / 2 ^ 4 % 2 = spForsLeaf ρ ch / 2 ^ 9 % 2 := by
      simp only [spForsLeaf]; omega
    have hb : f.nodeR = (spForsLeaf ρ ch).testBit 9 := by
      rw [show f.nodeR = _ from congrArg KeccakFlagBits.nodeR hfb, testBit_eq_bne]
      dsimp only
      rw [e]
    have hb' : f.nodeL = !(spForsLeaf ρ ch).testBit 9 := by
      rw [show f.nodeL = _ from congrArg KeccakFlagBits.nodeL hfb, testBit_eq_bne, Bool.not_not]
      dsimp only
      rw [e]
    have hval := sp_node_out hrows hp hK htok hv hin hout hpre (spNode_oddTail f _ _) hb hb'
    refine ⟨p, hp, ?_, fun he => absurd he (by simp only [spHeight]; omega), fun _ => ?_⟩
    · rw [hval, ← hpay]
      exact sp_value P _ (by rw [hlen]; omega)
    · have hsw := hK.2.2.1
      have e : f.sw = some (fin8 ch) := by exact congrArg KeccakFlagBits.sw hfb
      rw [e] at hsw
      exact hsw.2

/-- **FORS tree `ch`'s leaf row**: the `start` row over the hinted secret `v` computes the leaf
`F(PK.seed, ADRS, v)` at the leaf the windows spell, and names it by the token `toks[2]`. -/
theorem spFors_leaf (hch : ch < spTrees) (hq : SpQP (ρ (.c 0)) (ρ (.c 1)) P 0)
    (hbase : spBase.eval ρ = word (2 ^ 40 * (idx.val / 2 ^ 8) +
      2 ^ 32 * Sphincs.AddressType.forsTree.word + idx.val % 2 ^ 8) 0)
    (hk : spFw ρ (2 * ch) < spArms) (hh : spFw ρ (2 * ch + 1) < spArms)
    (hfh : ρ (.fh ch) = word (spFw ρ (2 * ch + 1)) 0) {v : List UInt8} (hv : v.length = 18)
    (hfit : CmdFitsG rd ρ (spSecretCmd ρ ch) v) :
    ∃ p < rd.rows, rd.TokenOf (ρ (.ftk ch 2)) (rd.out p) ∧ outputValue (rd.out p) =
      HashSig.littleEndianBytes 18 (Id.run (Sphincs.Verification.addressedHash (m := Id) keccakF1600 P
        (Sphincs.forsNodeAddress idx ⟨ch, hch⟩ 0 (spForsLeaf ρ ch)) v)) := by
  rw [spSecretCmd_eq] at hfit
  obtain ⟨p, hp, hK, input, hin, hout⟩ := hfit
  have hfb := spStartFlags_bits
  have hd : spStartFlags.dig = false := congrArg KeccakFlagBits.dig hfb
  set msgs := (spStartMsgs (spCellL ch)).map (Tm.eval ρ)
  have hc0 := cellsOf_low hd msgs (c := 0) (by decide)
  have hc1 := cellsOf_low hd msgs (c := 1) (by decide)
  have hc2 := cellsOf_low hd msgs (c := 2) (by decide)
  have hcell := eval_spCellL (ρ := ρ) hch hh hbase hfh
  simp only [spArms, spTrees] at hk hh hch
  have hpre : RowPrefix spStartFlags (cellsOf spStartFlags msgs) (K.ofBits (spFw ρ (2 * ch) * 2 ^ (8 - spHalf)))
      (spPrefix P (Sphincs.forsNodeAddress idx ⟨ch, hch⟩ 0 (spForsLeaf ρ ch))) := by
    refine fors_prefix (s := fin8 spHalf) (w := 2 ^ 5 * ch + spFw ρ (2 * ch + 1)) (y := spFw ρ (2 * ch))
      (z := 0) (congrArg KeccakFlagBits.kp hfb) (congrArg KeccakFlagBits.shift hfb) ?_ ?_ ?_ ?_ ?_ ?_
      (by norm_num) ?_
    · rw [hc0, hc1]; exact hq
    · rw [hc2]; show ((spCellL ch).eval ρ).limb 0 = _; rw [hcell]; rfl
    · rw [hc2]; show ((spCellL ch).eval ρ).limb 1 = _; rw [hcell]; rfl
    · congr 1; simp only [fin8, spHalf]; norm_num; ring
    · simp only [fin8, spHalf]; norm_num; omega
    · simp only [fin8, spHalf]; norm_num; omega
    · simp only [fin8, spHalf, spForsLeaf]; norm_num; omega
  have hst : spStartFlags.start = true := congrArg KeccakFlagBits.start hfb
  have hnl : spStartFlags.nodeL = false := congrArg KeccakFlagBits.nodeL hfb
  have hi := spStart_input hst hpre (start_oddTail hnl _) _ hv hin
  refine ⟨p, hp, ?_, ?_⟩
  · have := KeccakAt.tokenOf_more hp hK (congrArg KeccakFlagBits.more hfb)
    simpa [Tm.eval] using this
  · rw [hout, hi]
    exact sp_value P _ (by rw [hv]; omega)

/-- **FORS tree `ch`**: its leaf row and its ten node rows, the values fitting them, compute the
root `forsTreeRecover` reaches from the opening at the leaf its windows spell, written at the
root's window of the stream. -/
theorem spForsTree_sound (hrows : rd.rows ≤ 2 ^ 30) (hch : ch < spTrees)
    (hs : Cmd.SatList rd ρ (spForsTree ch)) (hq : SpQP (ρ (.c 0)) (ρ (.c 1)) P 0)
    (hK0 : ρ (.hx spK0) = word (2 ^ 40 * (idx.val / 2 ^ 8) + idx.val % 2 ^ 8) 0)
    {vals : SpSlot → List UInt8} (hlen : ∀ s, (vals s).length = 18)
    (hsec : CmdFitsG rd ρ (spSecretCmd ρ ch) (vals (.forsSecret ch)))
    (hsib : ∀ z < spHeight, CmdFitsG rd ρ (spForsSibCmd ρ ch z) (vals (.forsSib ch z))) :
    spRootWindow ρ ch = HashSig.littleEndianBytes 18
      (Id.run (Sphincs.Verification.forsTreeRecover (m := Id) keccakF1600 P idx ⟨ch, hch⟩
        (Sphincs.forsLeafOfNat (spForsLeaf ρ ch)) ((spSigOf ρ vals).forsOpening ⟨ch, hch⟩))) := by
  obtain ⟨hk, -, -, hh, -, shigh⟩ := spForsTree_arms hs
  have hfh := (spForsHigh_acc shigh).1
  have hbase := eval_spBase (ρ := ρ) (τ := idx.val / 2 ^ 8) (e := idx.val % 2 ^ 8) (by omega) hK0
  have hL : spForsLeaf ρ ch < 2 ^ 10 := by
    simp only [spForsLeaf]; simp only [spArms] at hk hh; omega
  have hLv : (Sphincs.forsLeafOfNat (spForsLeaf ρ ch)).val = spForsLeaf ρ ch := by
    simp only [Sphincs.forsLeafOfNat, Sphincs.forsTreeHeight]; exact Nat.mod_eq_of_lt hL
  set op := (spSigOf ρ vals).forsOpening ⟨ch, hch⟩
  set leafv := Id.run (Sphincs.Verification.forsLeafHash (m := Id) keccakF1600 P idx ⟨ch, hch⟩
    (Sphincs.forsLeafOfNat (spForsLeaf ρ ch)) op.secret)
  obtain ⟨p0, -, ht0, hv0⟩ := spFors_leaf hch hq hbase hk hh hfh (hlen _) hsec
  have hleaf : outputValue (rd.out p0) = HashSig.littleEndianBytes 18 leafv := by
    have e1 : HashSig.littleEndianBytes 18 op.secret = vals (.forsSecret ch) :=
      le18_spDigestOfBytes (hlen _)
    show _ = HashSig.littleEndianBytes 18 (Id.run (Sphincs.Verification.addressedHash (m := Id) keccakF1600 P
      (Sphincs.forsNodeAddress idx ⟨ch, hch⟩ 0 (Sphincs.forsLeafOfNat (spForsLeaf ρ ch)).val)
      (HashSig.littleEndianBytes 18 op.secret)))
    rw [hLv, e1]
    exact hv0
  have step := fun z (hz : z < spHeight) S cur htok hS =>
    spFors_node (idx := idx) hrows hch hq hbase hk hh hfh hz (S := S) (cur := cur) htok hS (hlen _) (hsib z hz)
  have inv : ∀ z ≤ 9, ∃ S, rd.TokenOf (ρ (.ftk ch (z + 2))) S ∧
      outputValue S = HashSig.littleEndianBytes 18 (spForsFold P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) op z leafv) := by
    intro z
    induction z with
    | zero => intro _; exact ⟨_, ht0, hleaf⟩
    | succ z ih =>
      intro hz
      obtain ⟨S, hS1, hS2⟩ := ih (by omega)
      obtain ⟨p, -, hv, ht, -⟩ := step z (by simp only [spHeight]; omega) S _ hS1 hS2
      refine ⟨rd.out p, ht (by simp only [spHeight]; omega), ?_⟩
      rw [hv, spForsFold_succ P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) op (z := z) (by omega) leafv]
      rfl
  obtain ⟨S, hS1, hS2⟩ := inv 9 le_rfl
  obtain ⟨p, -, hv, -, hroot⟩ := step 9 (by simp only [spHeight]; omega) S _ hS1 hS2
  have h10 := spForsFold_succ P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) op (z := 9) (by omega) leafv
  have hp9 : op.path ⟨9, by decide⟩ = spDigestOfBytes (vals (.forsSib ch 9)) := rfl
  rw [hp9] at h10
  rw [hroot rfl, hv, le18_forsTreeRecover, hLv]
  show _ = HashSig.littleEndianBytes 18 (spForsFold P idx ⟨ch, hch⟩ (spForsLeaf ρ ch) op (9 + 1) leafv)
  rw [h10]
  rfl

end Tree

/-! ## The FORS key -/

/-- The roots' stream: its `SP_ROOTS` cells. -/
def spRootsS (ρ : SphName → E) : List E := (List.range spRoots).map fun j => ρ (.root j)

theorem length_spRootsS (ρ : SphName → E) : (spRootsS ρ).length = 32 := by
  simp [spRootsS, spRoots]

theorem getD_spRootsS (ρ : SphName → E) {j : ℕ} (hj : j < 32) : (spRootsS ρ).getD j 0 = ρ (.root j) := by
  simp [spRootsS, spRoots, List.getD_eq_getElem?_getD, hj]

theorem forsRootsAddress_eq (idx : Sphincs.Index) :
    Sphincs.forsAddress .forsRoots idx 0 0 =
      Sphincs.makeAddress 0 (idx.val / 2 ^ 8) .forsRoots (idx.val % 2 ^ 8) 0 0 := by
  simp [Sphincs.forsAddress, Sphincs.keyAddress, Sphincs.treeOfIndex, Sphincs.leafOfIndex,
    Sphincs.bitsBelowLayer, Sphincs.layerHeight]

/-- The key's first row's flags. -/
abbrev spKeyFlags0 : KeccakFlags := .ofBits { odd := true, kp := true, more := true }

/-- Block `b ≥ 1`'s flags: a continued plain block in the layout of its parity. -/
abbrev spKeyFlagsB (b : ℕ) : KeccakFlags := .ofBits { odd := b % 2 == 0, cont := true, more := true }

theorem spKeyFlags0_bits : spKeyFlags0.toKeccakFlagBits = { odd := true, kp := true, more := true } := by
  decide

theorem spKeyFlagsB_bits (b : ℕ) :
    (spKeyFlagsB b).toKeccakFlagBits = { odd := b % 2 == 0, cont := true, more := true } := by
  unfold spKeyFlagsB KeccakFlags.ofBits
  cases (b % 2 == 0) <;> rfl

theorem spForsKey_eq : spForsKey =
    .keccak ([.v (.c 0), .v (.c 1), .add (.v (.hx spK0)) (nc spRootsType)] ++
      (List.range 6).map fun j => .v (.root j)) (.v (.root 5)) [.v (.fk 0), .v (.fk 1), .v (.fk 2)] 0
      spKeyFlags0 ::
    ((List.range' 1 3).map fun b => .keccak ((List.range 9).map fun j => .v (.root ((17 * b + 1) / 2 - 3 + j)))
      (.v (.fk (b + 1))) [.v (.fk b), .v (.fk (b + 1)), .v (.fk (b + 2))] 0 (spKeyFlagsB b)) ++
    [.keccak [yShl 0, nc 0, nc 0, nc 0, nc 0, nc 0, nc 0, nc 0, nLast] (.v (.fk 5))
      [.v (.fk 4), .v (.fk 5), .v (.fk 6)] 0 (spKeyFlagsB 4)] := rfl

private theorem satList_map {α : Type} {f : α → Cmd SphName} :
    ∀ {l : List α}, Cmd.SatList rd ρ (l.map f) → ∀ a ∈ l, Cmd.Sat rd ρ (f a)
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, hs, x, hx => by
    rw [List.map_cons, Cmd.satList_cons] at hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hs.1
    · exact satList_map hs.2 x hx

/-- A `KECCAK` command at a table reader holds at a row. -/
theorem sp_keccak_at (hfree : rd.free = false) {msgs : List (Tm SphName)} {tok : Tm SphName}
    {outs : List (Tm SphName)} {imm : ℕ} {flags : KeccakFlags}
    (h : Cmd.Sat rd ρ (.keccak msgs tok outs imm flags)) :
    ∃ p, p < rd.rows ∧ KeccakAt rd p (msgs.map (Tm.eval ρ)) (tok.eval ρ) (outs.map (Tm.eval ρ)) imm flags := by
  obtain ⟨-, -, h | h⟩ := h
  · rw [hfree] at h; cases h
  · exact h

private theorem blockBytes_take9 (odd : Bool) (L : List E) (hL : 9 ≤ L.length) :
    (blockBytes odd (L.take 9)).take rate = (blockBytes odd L).take rate := by
  have hl : (cellsBytes (L.take 9)).length = 144 := by simp; omega
  have e : cellsBytes L = cellsBytes (L.take 9) ++ cellsBytes (L.drop 9) := by
    rw [← cellsBytes_append, List.take_append_drop]
  unfold blockBytes
  rw [e]
  split
  · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [rate]; omega)]
  · rw [List.take_append_of_le_length (by simp [rate]; omega)]

/-- **A continued row of the key**: its token naming `S`, it absorbs its nine cells' block into
`S`. -/
theorem key_cont_row (hrows : rd.rows ≤ 2 ^ 30) {p b : ℕ} (hp : p < rd.rows) {msgs : List E} {tok : E}
    {outs : List E} (hK : KeccakAt rd p msgs tok outs 0 (spKeyFlagsB b)) {S : KeccakState}
    (htok : rd.TokenOf tok S) :
    rd.out p = absorbBlock S (blockBytes (b % 2 == 0) msgs) := by
  have hfb := spKeyFlagsB_bits b
  have hlink : (spKeyFlagsB b).linked = true := by
    rw [show (spKeyFlagsB b).linked = KeccakFlagBits.linked (spKeyFlagsB b).toKeccakFlagBits from rfl, hfb]
    simp [KeccakFlagBits.linked]
  have hprev := hK.prev_of_tokenOf hrows hp hlink htok
  obtain ⟨⟨v, input, hin, hout⟩, -⟩ := hK
  have hplain : plainFlags (spKeyFlagsB b) = true := by
    unfold spKeyFlagsB KeccakFlags.ofBits; cases (b % 2 == 0) <;> rfl
  have hcont : (spKeyFlagsB b).cont = true := congrArg KeccakFlagBits.cont hfb
  have hodd : (spKeyFlagsB b).odd = (b % 2 == 0) := congrArg KeccakFlagBits.odd hfb
  have hcells : cellsOf (spKeyFlagsB b) msgs = blockMsg msgs := by
    funext c
    have : (spKeyFlagsB b).skips c = false := by
      rw [show (spKeyFlagsB b).skips c = KeccakFlagBits.skips (spKeyFlagsB b).toKeccakFlagBits c from rfl, hfb]
      simp [KeccakFlagBits.skips]
    simp only [cellsOf, this]; rfl
  rw [keccakInput_plain hplain, hcont, ite_eq_left rfl, withImmediate_zero, hcells, hodd, hprev] at hin
  rw [hout, ← Option.some.inj hin, keccak_cont]

/-- **The FORS key**: its five rows absorb `PK.seed`, the roots' address and the roots, padded:
the last row's value is `forsPublicKey` of the roots each tree's window holds, named by the token
`fk[6]`. -/
theorem spForsKey_sound (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30)
    (hs : Cmd.SatList rd ρ spForsKey) {P : Sphincs.PublicParameter}
    (hq : SpQP (ρ (.c 0)) (ρ (.c 1)) P 0) {idx : Sphincs.Index}
    (hK0 : ρ (.hx spK0) = word (2 ^ 40 * (idx.val / 2 ^ 8) + idx.val % 2 ^ 8) 0)
    (roots : Sphincs.ForsTreeIndex → Sphincs.Digest)
    (hroots : ∀ ch : Sphincs.ForsTreeIndex, spRootWindow ρ ch = HashSig.littleEndianBytes 18 (roots ch)) :
    ∃ q < rd.rows, rd.TokenOf (ρ (.fk 6)) (rd.out q) ∧
      outputValue (rd.out q) = HashSig.littleEndianBytes 18
        (Id.run (Sphincs.Verification.forsPublicKey (m := Id) keccakF1600 P idx roots)) := by
  rw [spForsKey_eq, List.cons_append, Cmd.satList_cons, Cmd.satList_append] at hs
  obtain ⟨h0, hB, h4⟩ := hs
  rw [Cmd.satList_cons] at h4
  obtain ⟨h4, -⟩ := h4
  -- the rows
  have hrow : ∀ b, ∃ q, 1 ≤ b → b < 4 → q < rd.rows ∧ KeccakAt rd q
      (((List.range 9).map fun j => (Tm.v (SphName.root ((17 * b + 1) / 2 - 3 + j)) : Tm SphName)).map
        (Tm.eval ρ)) (ρ (.fk (b + 1))) [ρ (.fk b), ρ (.fk (b + 1)), ρ (.fk (b + 2))] 0 (spKeyFlagsB b) := by
    intro b
    by_cases hb : 1 ≤ b ∧ b < 4
    · obtain ⟨q, hq', hK⟩ := sp_keccak_at hfree (satList_map hB b (List.mem_range'_1.mpr ⟨hb.1, by omega⟩))
      exact ⟨q, fun _ _ => ⟨hq', hK⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
  choose qB hqB using hrow
  obtain ⟨q0, hq0, hK0'⟩ := sp_keccak_at hfree h0
  obtain ⟨q4, hq4, hK4⟩ := sp_keccak_at hfree h4
  let q : ℕ → ℕ := fun b => if b = 0 then q0 else if b = 4 then q4 else qB b
  have hqr : ∀ b < 5, q b < rd.rows := by
    intro b hb
    by_cases e0 : b = 0
    · simp only [q, e0, ↓reduceIte]; exact hq0
    by_cases e4 : b = 4
    · simp only [q, e4, ↓reduceIte]; exact hq4
    · simp only [q, e0, e4, ↓reduceIte]; exact (hqB b (by omega) (by omega)).1
  have hKB : ∀ b, 1 ≤ b → b < 4 → KeccakAt rd (q b)
      (((List.range 9).map fun j => (Tm.v (SphName.root ((17 * b + 1) / 2 - 3 + j)) : Tm SphName)).map
        (Tm.eval ρ)) (ρ (.fk (b + 1))) [ρ (.fk b), ρ (.fk (b + 1)), ρ (.fk (b + 2))] 0 (spKeyFlagsB b) := by
    intro b h1 hb
    simp only [q, show b ≠ 0 by omega, show b ≠ 4 by omega, ↓reduceIte]
    exact (hqB b h1 hb).2
  have hmore : ∀ b, (spKeyFlagsB b).more = true := fun b => congrArg KeccakFlagBits.more (spKeyFlagsB_bits b)
  have htok : ∀ b < 5, rd.TokenOf (ρ (.fk (b + 2))) (rd.out (q b)) := by
    intro b hb
    by_cases e0 : b = 0
    · subst e0
      have := KeccakAt.tokenOf_more hq0 hK0' (congrArg KeccakFlagBits.more spKeyFlags0_bits)
      simpa [q, Tm.eval] using this
    by_cases e4 : b = 4
    · subst e4
      have := KeccakAt.tokenOf_more hq4 hK4 (hmore 4)
      simpa [q, Tm.eval] using this
    · have := KeccakAt.tokenOf_more (hqr b hb) (hKB b (by omega) (by omega)) (hmore b)
      simpa using this
  -- the message
  set pre := spPrefix P (Sphincs.forsAddress .forsRoots idx 0 0)
  have hpre : pre.length = 40 := length_spPrefix _ _
  set S := spRootsS ρ
  have hpay : (cellsBytes S).take (18 * 28) = Sphincs.digestsPayload roots := by
    refine stream_payload (n := 28) roots (fun i => ?_) (fun i => ?_)
    · have := hroots i
      unfold spRootWindow at this
      rw [getD_spRootsS ρ (by have := i.isLt; omega), getD_spRootsS ρ (by have := i.isLt; omega)]
      have hc : spRootCell i.val = 18 * i.val / 16 := by unfold spRootCell; omega
      rw [← hc]
      exact this
    · have := i.isLt; rw [length_spRootsS]; omega
  set data := pre ++ Sphincs.digestsPayload roots
  have hlenp : (Sphincs.digestsPayload roots).length = 504 := by
    rw [← hpay]; simp [S, length_spRootsS]
  have hld : data.length = 544 := by rw [List.length_append, hpre, hlenp]
  set M := data ++ padBlock []
  have hM : M.take (rate * 5) = padBytes data := by
    have hlM : M.length = rate * 5 := by
      rw [List.length_append, hld, length_padBlock _ (by simp [rate])]; rfl
    rw [List.take_of_length_le hlM.le, padBytes, hld, show rate * (544 / rate) = 544 from rfl,
      List.take_of_length_le hld.le, List.drop_of_length_le hld.le]
  have hdata : (pre ++ cellsBytes S).take 544 = data := by
    rw [List.take_append, List.take_of_length_le (by rw [hpre]; omega), hpre,
      show 544 - 40 = 18 * 28 from rfl, hpay]
  have hMtake : M.take 544 = data := by
    simp only [M]; rw [List.take_left' hld]
  let O : ℕ → KeccakState := fun b => rd.out (q b)
  let X : ℕ → List UInt8 := fun b =>
    if b = 0 then pre ++ cellsBytes S else if b = 4 then padBlock []
    else blockBytes (b % 2 == 0) (((List.range 9).map fun j =>
      (Tm.v (SphName.root ((17 * b + 1) / 2 - 3 + j)) : Tm SphName)).map (Tm.eval ρ))
  have hX : ∀ b < 5, (X b).take rate = (M.drop (rate * b)).take rate := by
    intro b hb
    by_cases e4 : b = 4
    · subst e4
      simp only [X, show (4 : ℕ) ≠ 0 by omega, ↓reduceIte, M]
      rw [show rate * 4 = 544 from rfl, List.drop_left' hld]
    have hblk : (X b).take rate = ((pre ++ cellsBytes S).drop (rate * b)).take rate := by
      by_cases e0 : b = 0
      · subst e0; simp [X]
      · simp only [X, e0, e4, ↓reduceIte]
        have hm : ((List.range 9).map fun j => (Tm.v (SphName.root ((17 * b + 1) / 2 - 3 + j)) :
            Tm SphName)).map (Tm.eval ρ) = (S.drop ((17 * b + 1) / 2 - 3)).take 9 := by
          apply List.ext_getElem
          · simp [S, length_spRootsS]; omega
          · intro i h1 h2
            simp [S, spRootsS, spRoots, Tm.eval]
        rw [hm, blockBytes_take9 _ _ (by simp [S, length_spRootsS]; omega),
          streamBlock_bytes hpre _ (by omega)]
    rw [hblk]
    exact block_of_take (hdata.trans hMtake.symm) (by simp only [rate]; omega)
  have hO : ∀ b < 5, O b = absorbBlock (chainPrev zeroState O b) (X b) := by
    intro b hb
    by_cases e0 : b = 0
    · subst e0
      obtain ⟨v, input, hin, hout⟩ := hK0'.1
      have hfb := spKeyFlags0_bits
      have hd : spKeyFlags0.dig = false := congrArg KeccakFlagBits.dig hfb
      set msgs := ([Tm.v (SphName.c 0), Tm.v (SphName.c 1), Tm.add (Tm.v (SphName.hx spK0)) (nc spRootsType)] ++
        (List.range 6).map fun j => (Tm.v (SphName.root j) : Tm SphName)).map (Tm.eval ρ)
      have hc0 := cellsOf_low hd msgs (c := 0) (by decide)
      have hc1 := cellsOf_low hd msgs (c := 1) (by decide)
      have hc2 := cellsOf_low hd msgs (c := 2) (by decide)
      have hcell : msgs.getD 2 0 = word (2 ^ 40 * (idx.val / 2 ^ 8) +
          2 ^ 32 * Sphincs.AddressType.forsRoots.word + idx.val % 2 ^ 8) 0 := by
        simp only [msgs, List.map_append, List.map_cons, List.map_nil, List.cons_append,
          List.getD_cons_succ, List.getD_cons_zero, Tm.eval, hK0, nc, word_add_word, Nat.xor_zero]
        rw [show spRootsType = 2 ^ 32 * Sphincs.AddressType.forsRoots.word from rfl,
          addr_xor (by omega) (by decide)]
      have hshift : spKeyFlags0.shift = none := congrArg KeccakFlagBits.shift hfb
      have hp : RowPrefix spKeyFlags0 (cellsOf spKeyFlags0 msgs) (K.ofBits 0) pre := by
        have hi := idx.isLt
        rw [show pre = spPrefix P (Sphincs.makeAddress 0 (idx.val / 2 ^ 8) .forsRoots (idx.val % 2 ^ 8) 0 0)
          by rw [← forsRootsAddress_eq]]
        refine rowPrefix_make (congrArg KeccakFlagBits.kp hfb) (by norm_num)
          (by simp only [Sphincs.indexBits] at hi; omega) (by omega) (by norm_num) (by norm_num) ?_ ?_ ?_
        · rw [hc0, hc1]; exact hq
        · rw [hc2]; show (msgs.getD 2 0).limb 0 = _; rw [hcell]; rfl
        · simp only [lane4, hshift, hc2]
          show ((msgs.getD 2 0).limb 1 + K.ofBits 0).lane = _
          rw [hcell]
          show ((0 : K) + K.ofBits 0).lane = byteSwap (UInt64.ofNat (2 ^ 32 * 0 + 0))
          decide
      have hS : ∀ c : Fin 9, 3 ≤ c.val → cellsOf spKeyFlags0 msgs c = S.getD (c.val - 3) 0 := by
        intro c hc
        have hsk : spKeyFlags0.skips c = false := by
          rw [show spKeyFlags0.skips c = KeccakFlagBits.skips spKeyFlags0.toKeccakFlagBits c from rfl, hfb]
          simp [KeccakFlagBits.skips]
        rw [getD_spRootsS ρ (by omega)]
        simp only [cellsOf, hsk, Bool.false_eq_true, ↓reduceIte, cells9]
        fin_cases c <;> simp_all [msgs, Tm.eval]
      rw [keccakInput_streamHead (congrArg KeccakFlagBits.odd hfb) (congrArg KeccakFlagBits.cont hfb)
        hshift (congrArg KeccakFlagBits.start hfb) (congrArg KeccakFlagBits.chain hfb)
        (congrArg KeccakFlagBits.nodeL hfb) (congrArg KeccakFlagBits.nodeR hfb) hd hp hS] at hin
      simp only [O, q, X, chainPrev, ↓reduceIte, absorbBlock_eq]
      rw [hout, ← Option.some.inj hin]
    · have ht := htok (b - 1) (by omega)
      rw [show b - 1 + 2 = b + 1 by omega] at ht
      by_cases e4 : b = 4
      · subst e4
        have hpad : ([yShl 0, nc 0, nc 0, nc 0, nc 0, nc 0, nc 0, nc 0, nLast] : List (Tm SphName)).map
            (Tm.eval ρ) = [word 0 1, 0, 0, 0, 0, 0, 0, 0, word 0 (2 ^ 63)] := by
          simp only [List.map_cons, List.map_nil, eval_yShl, Tm.eval, nc, word_zero, pow_zero]
        have e := key_cont_row hrows hq4 hK4 (by simpa [Tm.eval] using ht)
        rw [hpad, show ((4 : ℕ) % 2 == 0) = true from rfl, padOnly_blockBytes] at e
        simp only [O, q, X, chainPrev, show (4 : ℕ) ≠ 0 by omega, ↓reduceIte]
        exact e
      · have e := key_cont_row hrows (hqr b hb) (hKB b (by omega) (by omega)) ht
        simp only [O, X, chainPrev, e0, e4, ↓reduceIte]
        exact e
  have hB : (5 : ℕ) = data.length / rate + 1 := by rw [hld]; rfl
  have hval := stream_value hX hO hB hM
  refine ⟨q 4, hqr 4 (by omega), htok 4 (by omega), ?_⟩
  refine hval.trans ?_
  simp only [Sphincs.Verification.forsPublicKey, Sphincs.Verification.tweakableHash,
    Sphincs.Verification.addressedHash, Sphincs.hashDomainFields, addressedHashInput_eq]
  rfl

end
end LeanVM.Guest.B1.Sig
