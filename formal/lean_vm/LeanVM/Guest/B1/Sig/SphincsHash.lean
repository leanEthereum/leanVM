/-
  LeanVM.Guest.B1.Sig.SphincsHash

  EthLib's leanSPHINCS tweakable hash (`Th`, over Keccak-f[1600] in `Id`) as a function of the
  guest's cells (`lean_ethereum.py`).
-/

module

public import LeanVM.Guest.B1.Sig.XmssScheme
public import LeanVM.Guest.B1.Sig.WotsSound
public import LeanVM.Guest.B1.Sig.SphincsAdrs
public import EthLib.Cryptography.Proofs.Sphincs.TweakableHash
public import EthLib.Cryptography.Proofs.Sphincs.Address
public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Cryptography.Proofs.HashSig.Bytes

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 keccak256ToLanes)

/-!
# leanSPHINCS's hash over cells

EthLib's tweakable hash `Th(PK.seed, ADRS, M)` is `Trunc_16(H(PK.seed ‖ ADRS ‖ M))`, the address 32
bytes of big-endian words (`encodeAdrs`). The guest hashes cells, 16 little-endian bytes each, and
holds the address as two (`adrsCell0`, `adrsCell1`, `lean_ethereum.py`):

* `sF`, `sF_bytes`: the hash over Keccak-f[1600] is the guest's Keccak-256 of the bytes;
* `toBE_four`: a big-endian word's bytes are the little-endian bytes of its byte reversal,
  `beWordAt 0`;
* `toList_adrs_cells`, `toList_keyAdrs_cells`: an address's bytes are its two cells' (no bound on
  the fields: both sides read them modulo `2^32`, the tree modulo `2^64`);
* `th_cells`: the hash of the bytes of cells is the cell of the first cell of the `hcell` of
  `PK.seed`, the two address cells and the cells; `data_sd`, `data_pair`, `data_packDigests`: a
  payload of one, two, or a vector of digests that are cells;
* `th_encoding`: the encoding's 68 bytes, `PK.seed ‖ ADRS ‖ M ‖ BE_32(c)` (`encode`), are the first
  68 bytes of the cells `[P, A0, A1, M, counter]`, the counter cell holding `BE_32(c)` in its low
  four bytes: the number `beWordAt 0 c`, `c`'s bytes reversed. The guest builds that number from
  four hinted bytes, the first lowest (`sp_from_bytes`, `sp_layer`, `lean_ethereum.py`), so the
  hinted bytes are `BE_32(c)` in order;
* `adrsCell1_add_words23`, `adrsCell1_add_word0`, `adrsCell1_add_step`, `adrsCell1_add_type`: the
  guest's constants added to an `A1` cell (field addition is XOR, the bits disjoint) set its words:
  a chain step's `i·2^88 + s·2^120` (`walk`, `lean_ethereum.py`), a type's `t·2^24`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open EthLib.Cryptography.Sphincs (Adrs AdrsType OtsKey th thInput packDigests toByte keyAdrs)

@[expose] public section

/-! ## The hash -/

theorem sphincsHash_eq_pureHash :
    LeanSphincs.sphincsHash (m := Id) keccakF = EthLib.Cryptography.Sphincs.pureHash sF := rfl

/-- **The hash of bytes is the guest's Keccak-256 of them.** -/
theorem sF_bytes (l : List UInt8) :
    sF ⟨l.toArray⟩ = (keccak256ToLanes ⟨l.toArray⟩).bytes :=
  rfl

theorem byteArray_eq_mk {b : ByteArray} {l : List UInt8} (h : b.data.toList = l) :
    b = ⟨l.toArray⟩ := by
  rcases b with ⟨d⟩
  subst h
  simp

/-! ## Big-endian words as little-endian bytes -/

theorem toNat_getElem_toByte (k x i : Nat) (hi : i < k) :
    (toByte k x)[i].toNat = x / 256 ^ (k - 1 - i) % 256 := by
  rw [toByte, EthLib.Base.ByteOrder.getElem_toBE hi, UInt8.toNat_ofNat', Nat.mod_mod]

theorem beWordAt_eq (k w : Nat) : beWordAt k w = 2 ^ (32 * k) * beWordAt 0 w := by
  simp [beWordAt]

/-- A word's byte reversal is a 32-bit number. -/
theorem beWordAt_zero_lt (w : Nat) : beWordAt 0 w < 2 ^ 32 := by
  simp only [beWordAt]
  omega

/-- A byte of a number below `2^b` is the number's. -/
theorem modDiv (w b j : Nat) (hj : 8 * j + 8 ≤ b) :
    w % 2 ^ b / 2 ^ (8 * j) % 256 = w / 2 ^ (8 * j) % 256 := by
  rw [show (2 : Nat) ^ b = 2 ^ (8 * j) * (256 * 2 ^ (b - 8 * j - 8)) by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← pow_add, ← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- Byte `i` of a word's byte reversal is the word's byte `3 - i`. -/
theorem beDigit (w i : Nat) (hi : i < 4) :
    w / 2 ^ (8 * (4 - 1 - i)) % 256 = beWordAt 0 w / 256 ^ i % 256 := by
  have h0 : w / 2 ^ 24 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h1 : w / 2 ^ 16 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h2 : w / 2 ^ 8 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h3 : w % 256 < 256 := Nat.mod_lt _ (by norm_num)
  interval_cases i <;>
  · simp only [Nat.reduceSub, Nat.reduceMul, pow_zero, Nat.div_one, one_mul, beWordAt]
    generalize w / 2 ^ 24 % 256 = a at *
    generalize w / 2 ^ 16 % 256 = b at *
    generalize w / 2 ^ 8 % 256 = c at *
    generalize w % 256 = d at *
    simp only [Nat.reducePow]
    omega

/-- **A big-endian 32-bit word's bytes** are the little-endian bytes of its byte reversal. -/
theorem toBE_four (w : Nat) :
    (EthLib.Base.ByteOrder.toBE 4 w).toList = leBytes (beWordAt 0 w) 4 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [length_leBytes] at h2
  rw [Vector.getElem_toList, EthLib.Base.ByteOrder.getElem_toBE h2, getElem_leBytes]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_mod, ← beDigit w i h2,
    show (256 : Nat) ^ (4 - 1 - i) = 2 ^ (8 * (4 - 1 - i)) by rw [pow_mul]; norm_num]

theorem beWordAt_zero_mod (w : Nat) : beWordAt 0 (w % 2 ^ 32) = beWordAt 0 w := by
  have h3 := modDiv w 32 3 (by norm_num)
  have h2 := modDiv w 32 2 (by norm_num)
  have h1 := modDiv w 32 1 (by norm_num)
  have h0 := modDiv w 32 0 (by norm_num)
  simp only [beWordAt, Nat.reduceMul, pow_zero, Nat.div_one, one_mul] at h0 h1 h2 h3 ⊢
  rw [h0, h1, h2, h3]

theorem leBytes_beWords (a b c d : Nat) :
    leBytes (beWordAt 0 a + beWordAt 1 b + beWordAt 2 c + beWordAt 3 d) 16 =
      leBytes (beWordAt 0 a) 4 ++ leBytes (beWordAt 0 b) 4 ++ leBytes (beWordAt 0 c) 4 ++
        leBytes (beWordAt 0 d) 4 := by
  have ha := beWordAt_zero_lt a
  have hb := beWordAt_zero_lt b
  have hc := beWordAt_zero_lt c
  rw [beWordAt_eq 1, beWordAt_eq 2, beWordAt_eq 3,
    show beWordAt 0 a + 2 ^ (32 * 1) * beWordAt 0 b + 2 ^ (32 * 2) * beWordAt 0 c +
        2 ^ (32 * 3) * beWordAt 0 d =
      beWordAt 0 a + 256 ^ 4 * (beWordAt 0 b + 256 ^ 4 * (beWordAt 0 c + 256 ^ 4 * beWordAt 0 d))
      by ring,
    show 16 = 4 + (4 + (4 + 4)) from rfl,
    leBytes_add_mul _ _ _ _ (by norm_num; omega), leBytes_add_mul _ _ _ _ (by norm_num; omega),
    leBytes_add_mul _ _ _ _ (by norm_num; omega)]
  simp only [List.append_assoc]

/-- The bytes of a cell of four words. -/
theorem cellBytes_beWords (a b c d : Nat) :
    cellBytes (cellOf128 (BitVec.ofNat 128 (beWordAt 0 a + beWordAt 1 b + beWordAt 2 c +
        beWordAt 3 d))) =
      leBytes (beWordAt 0 a) 4 ++ leBytes (beWordAt 0 b) 4 ++ leBytes (beWordAt 0 c) 4 ++
        leBytes (beWordAt 0 d) 4 := by
  rw [cellBytes_eq_leBytes, cellNat_cellOf128, BitVec.toNat_ofNat,
    show (2 : Nat) ^ 128 = 256 ^ 16 by norm_num, leBytes_mod, leBytes_beWords]

/-! ## The address as two cells -/

/-- **An address's bytes are its two cells'.** -/
theorem toList_adrs_cells (type : AdrsType) (layer : EthLib.Cryptography.Sphincs.Layer)
    (tree kp w2 w3 : Nat) :
    (EthLib.Cryptography.Sphincs.adrs type layer tree kp w2 w3).toList =
      cellBytes (adrsCell0 layer.toNat tree) ++ cellBytes (adrsCell1 type.code.toNat kp w2 w3) := by
  have e0 : adrsCell0 layer.toNat tree = cellOf128 (BitVec.ofNat 128 (beWordAt 0 layer.toNat +
      beWordAt 1 0 + beWordAt 2 (tree / 2 ^ 32) + beWordAt 3 tree)) := by
    simp [adrsCell0, beWordAt]
  have h12 : (EthLib.Base.ByteOrder.toBE 12 (tree % 2 ^ 64)).toList =
      leBytes (beWordAt 0 0) 4 ++ leBytes (beWordAt 0 (tree / 2 ^ 32)) 4 ++
        leBytes (beWordAt 0 tree) 4 := by
    rw [show 12 = 4 + (4 + 4) from rfl, EthLib.Base.ByteOrder.toList_toBE_add,
      EthLib.Base.ByteOrder.toList_toBE_add, toBE_four, toBE_four, toBE_four, List.append_assoc]
    have a : tree % 2 ^ 64 / 256 ^ (4 + 4) = 0 := Nat.div_eq_of_lt (by
      have := Nat.mod_lt tree (show 2 ^ 64 > 0 by norm_num); norm_num at this ⊢; omega)
    have b : beWordAt 0 (tree % 2 ^ 64 / 256 ^ 4) = beWordAt 0 (tree / 2 ^ 32) := by
      rw [show (256 : Nat) ^ 4 = 2 ^ 32 by norm_num, show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num,
        Nat.mod_mul_right_div_self, beWordAt_zero_mod]
    have c : beWordAt 0 (tree % 2 ^ 64) = beWordAt 0 tree := by
      rw [← beWordAt_zero_mod, Nat.mod_mod_of_dvd _ (by norm_num), beWordAt_zero_mod]
    rw [a, b, c]
  rw [e0, adrsCell1, cellBytes_beWords, cellBytes_beWords, EthLib.Cryptography.Sphincs.toList_adrs,
    h12, toBE_four, toBE_four, toBE_four, toBE_four, toBE_four]
  simp only [List.append_assoc]

/-- **A one-time key's address bytes are its two cells'.** -/
theorem toList_keyAdrs_cells (type : AdrsType) (key : OtsKey) (w2 w3 : Nat) :
    (keyAdrs type key w2 w3).toList =
      cellBytes (adrsCell0 key.layer.toNat key.tree) ++
        cellBytes (adrsCell1 type.code.toNat key.leaf w2 w3) :=
  toList_adrs_cells _ _ _ _ _ _

/-! ## The tweakable hash of cells -/

theorem digestBytes_take16 (d : Lanes4) :
    (Lanes4.bytes d).toList.take 16 = cellBytes (digestHalves d).1 := by
  rw [toBytes_toList, digestBytes_eq, List.take_left' (length_cellBytes _)]

/-- **The tweakable hash of bytes**: the cell of the first half of the guest's Keccak-256 of
`PK.seed ‖ ADRS ‖ M`. -/
theorem thS_bytes (pp : E) (adr : Adrs) (payload : ByteArray) :
    (th (EthLib.Cryptography.Sphincs.pureHash sF) (sd pp) adr payload).run =
      sd (digestHalves (keccak256ToLanes
            ⟨(cellBytes pp ++ adr.toList ++ payload.data.toList).toArray⟩)).1 := by
  apply Vector.toList_inj.mp
  rw [EthLib.Cryptography.Sphincs.th_run, EthLib.Cryptography.Sphincs.toList_trunc, toList_sd,
    byteArray_eq_mk (EthLib.Cryptography.Sphincs.toList_data_thInput (sd pp) adr payload),
    sF_bytes, toList_sd]
  exact digestBytes_take16 _

/-- **The tweakable hash of cells**: at an address whose bytes are the cells `a0`, `a1`, the hash
of the bytes of cells is the first cell of the `hcell` of `PK.seed`, the address and the cells. -/
theorem thS_cells {pp a0 a1 : E} {adr : Adrs} (ha : adr.toList = cellBytes a0 ++ cellBytes a1)
    {payload : ByteArray} {vs : List E} (hp : payload.data.toList = vs.flatMap cellBytes) :
    (th (EthLib.Cryptography.Sphincs.pureHash sF) (sd pp) adr payload).run =
      sd (hcell ([pp, a0, a1] ++ vs)).1 := by
  rw [thS_bytes, ha, hp, hcell]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

/-! ## Payloads of digests -/

/-- One digest that is a cell. -/
theorem data_sd (x : E) : (EthLib.Base.packBytes (sd x)).data.toList = [x].flatMap cellBytes := by
  simp only [EthLib.Cryptography.HashSig.toList_data_packBytes, toList_sd, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

/-- Two digests that are cells, a node's children. -/
theorem data_pair (l r : E) :
    (EthLib.Base.packBytes (sd l) ++ EthLib.Base.packBytes (sd r)).data.toList =
      [l, r].flatMap cellBytes := by
  simp only [ByteArray.data_append, Array.toList_append,
    EthLib.Cryptography.HashSig.toList_data_packBytes, toList_sd, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

/-- A vector of digests that are cells. -/
theorem data_packDigests {n : Nat} (c : Fin n → E) :
    (packDigests (Vector.ofFn fun i => sd (c i))).data.toList = (List.ofFn c).flatMap cellBytes := by
  rw [EthLib.Cryptography.Sphincs.toList_data_packDigests, Vector.toList_ofFn]
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.flatMap_cons, List.flatMap_cons, toList_sd,
        ih (fun i => c i.succ)]

/-! ## The encoding: a digest and a counter -/

/-- **The counter's bytes**: `BE_32(c)` is the first four bytes of the cell of `c`'s byte
reversal. -/
theorem toByte_counter (ctr : UInt32) :
    (toByte 4 ctr.toNat).toList = (cellBytes (eOfNat (beWordAt 0 ctr.toNat))).take 4 := by
  rw [cellBytes_eOfNat (lt_of_lt_of_le (beWordAt_zero_lt _) (by norm_num)),
    ← leBytes_append _ 4 12, List.take_left' (by simp), toByte, toBE_four]

theorem length_flatMap_cellBytes : ∀ cs : List E, (cs.flatMap cellBytes).length = 16 * cs.length
  | [] => rfl
  | c :: cs => by
      simp only [List.flatMap_cons, List.length_append, length_cellBytes,
        length_flatMap_cellBytes cs, List.length_cons]
      ring

/-- Cells cut `k ≤ 16` bytes into the last. -/
theorem take_cellsBytes_append (cs : List E) (x : E) (k : Nat) (hk : k ≤ 16) :
    (cellsBytes (cs ++ [x])).take (16 * cs.length + k) =
      cs.flatMap cellBytes ++ (cellBytes x).take k := by
  have hl := length_flatMap_cellBytes cs
  rw [cellsBytes_eq_flatMap, List.flatMap_append, List.take_append,
    List.take_of_length_le (by omega), hl, show 16 * cs.length + k - 16 * cs.length = k by omega]
  simp

/-- **The encoding's hash over cells**: `PK.seed ‖ ADRS ‖ M ‖ BE_32(c)`, `M` a digest that is a
cell, is the hash of the first 68 bytes of `PK.seed`, the address cells, `M` and the counter's cell,
which holds `c`'s byte reversal. -/
theorem thS_encoding {pp a0 a1 : E} {adr : Adrs} (ha : adr.toList = cellBytes a0 ++ cellBytes a1)
    (m : E) (ctr : UInt32) :
    (th (EthLib.Cryptography.Sphincs.pureHash sF) (sd pp) adr
        (EthLib.Base.packBytes (sd m) ++ EthLib.Base.packBytes (toByte 4 ctr.toNat))).run =
      sd (digestHalves (keccak256ToLanes ⟨((cellsBytes [pp, a0, a1, m,
        eOfNat (beWordAt 0 ctr.toNat)]).take 68).toArray⟩)).1 := by
  rw [thS_bytes, ha]
  refine congrArg (fun l : List UInt8 ↦
    sd (digestHalves (keccak256ToLanes ⟨l.toArray⟩)).1) ?_
  rw [show (68 : Nat) = 16 * [pp, a0, a1, m].length + 4 from rfl,
    show [pp, a0, a1, m, eOfNat (beWordAt 0 ctr.toNat)] =
      [pp, a0, a1, m] ++ [eOfNat (beWordAt 0 ctr.toNat)] from rfl,
    take_cellsBytes_append _ _ 4 (by norm_num), ← toByte_counter]
  simp only [ByteArray.data_append, Array.toList_append,
    EthLib.Cryptography.HashSig.toList_data_packBytes, toList_sd, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

theorem cellsBytes_counterCell_zero (cs : List E) (ctr : Nat) :
    ∀ j, 16 * cs.length + 4 ≤ j → (cellsBytes (cs ++ [eOfNat (beWordAt 0 ctr)])).getD j 0 = 0 := by
  intro j hj
  have hN := beWordAt_zero_lt ctr
  have hl := length_flatMap_cellBytes cs
  rw [cellsBytes_eq_flatMap, List.flatMap_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), hl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [cellBytes_eOfNat (by omega)]
  by_cases h16 : j - 16 * cs.length < 16
  · rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some, getElem_leBytes]
    have : beWordAt 0 ctr / 256 ^ (j - 16 * cs.length) = 0 := Nat.div_eq_of_lt (by
      calc beWordAt 0 ctr < 2 ^ 32 := hN
        _ ≤ 256 ^ 4 := by norm_num
        _ ≤ 256 ^ (j - 16 * cs.length) := Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [this]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-! ## Constants added to an address cell -/

/-- A cell is the 128-bit word of its number. -/
theorem cellOf128_eq_eOfNat128 {n : Nat} (h : n < 2 ^ 128) :
    cellOf128 (BitVec.ofNat 128 n) = eOfNat128 n := by
  simp only [cellOf128, eOfNat128]
  congr 1
  · apply BF64.toBitVec_injective
    simp only [K.ofBits, BF64.toBitVec_ofBitVec]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat]
  · apply BF64.toBitVec_injective
    simp only [K.ofBits, BF64.toBitVec_ofBitVec]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt h]

theorem beWordAt_of_zero (k : Nat) : beWordAt k 0 = 0 := by simp [beWordAt]

/-- The number `adrsCell1 type keyPair word2 word3` holds. -/
def adrsNat1 (type keyPair word2 word3 : Nat) : Nat :=
  beWordAt 0 type + beWordAt 1 keyPair + beWordAt 2 word2 + beWordAt 3 word3

theorem adrsNat1_lt (type keyPair word2 word3 : Nat) : adrsNat1 type keyPair word2 word3 < 2 ^ 128 := by
  have h0 := beWordAt_zero_lt type
  have h1 := beWordAt_zero_lt keyPair
  have h2 := beWordAt_zero_lt word2
  have h3 := beWordAt_zero_lt word3
  simp only [adrsNat1, beWordAt_eq 1 keyPair, beWordAt_eq 2 word2, beWordAt_eq 3 word3,
    Nat.reduceMul, Nat.reducePow] at h0 h1 h2 h3 ⊢
  omega

/-- The second address cell is the 128-bit word of its number. -/
theorem adrsCell1_eq (type keyPair word2 word3 : Nat) :
    adrsCell1 type keyPair word2 word3 = eOfNat128 (adrsNat1 type keyPair word2 word3) :=
  cellOf128_eq_eOfNat128 (adrsNat1_lt type keyPair word2 word3)

/-- **Words 2 and 3 added to an address cell whose words 2 and 3 are zero** (field addition is
XOR, and the bits are disjoint). -/
theorem adrsCell1_add_words23 (type keyPair word2 word3 : Nat) :
    adrsCell1 type keyPair 0 0 + lit (beWordAt 2 word2 + beWordAt 3 word3) =
      adrsCell1 type keyPair word2 word3 := by
  have h0 := beWordAt_zero_lt type
  have h1 := beWordAt_zero_lt keyPair
  have h2 := beWordAt_zero_lt word2
  have h3 := beWordAt_zero_lt word3
  have hc : beWordAt 2 word2 + beWordAt 3 word3 =
      2 ^ 64 * (beWordAt 0 word2 + 2 ^ 32 * beWordAt 0 word3) := by
    rw [beWordAt_eq 2, beWordAt_eq 3]; ring
  have hN : adrsNat1 type keyPair 0 0 = beWordAt 0 type + 2 ^ 32 * beWordAt 0 keyPair := by
    simp only [adrsNat1, beWordAt_of_zero, beWordAt_eq 1 keyPair]; ring
  have hlo : adrsNat1 type keyPair 0 0 < 2 ^ 64 := by rw [hN]; omega
  rw [adrsCell1_eq, adrsCell1_eq, lit_eq (beWordAt 2 word2 + beWordAt 3 word3) (by rw [hc]; omega),
    ← eOfNat128_xor, hc, Nat.xor_comm, two_pow_mul_xor hlo, hN]
  congr 1
  simp only [adrsNat1, beWordAt_eq 1 keyPair, beWordAt_eq 2 word2, beWordAt_eq 3 word3]
  ring

/-- **The type word added to an address cell of type zero.** -/
theorem adrsCell1_add_word0 (type keyPair word2 word3 : Nat) :
    adrsCell1 0 keyPair word2 word3 + lit (beWordAt 0 type) = adrsCell1 type keyPair word2 word3 := by
  have hr := beWordAt_zero_lt type
  have hN : adrsNat1 0 keyPair word2 word3 = 2 ^ 32 * (beWordAt 0 keyPair +
      2 ^ 32 * beWordAt 0 word2 + 2 ^ 64 * beWordAt 0 word3) := by
    simp only [adrsNat1, beWordAt_of_zero, beWordAt_eq 1 keyPair, beWordAt_eq 2 word2,
      beWordAt_eq 3 word3]
    ring
  rw [adrsCell1_eq, adrsCell1_eq, lit_eq (beWordAt 0 type) (by omega), ← eOfNat128_xor, hN,
    two_pow_mul_xor hr]
  congr 1
  simp only [adrsNat1, beWordAt_eq 1 keyPair, beWordAt_eq 2 word2, beWordAt_eq 3 word3]
  ring

/-- A byte in word slot `0` of a cell: its low byte at bit `24`. -/
theorem beWordAt_zero_of_lt {t : Nat} (h : t < 256) : beWordAt 0 t = t * 2 ^ 24 := by
  simp only [beWordAt, Nat.reduceMul, Nat.reducePow]
  omega

/-- A byte in word slot `2`: at bit `88`. -/
theorem beWordAt_two_of_lt {i : Nat} (h : i < 256) : beWordAt 2 i = i * 2 ^ 88 := by
  simp only [beWordAt, Nat.reduceMul, Nat.reducePow]
  omega

/-- A byte in word slot `3`: at bit `120`. -/
theorem beWordAt_three_of_lt {s : Nat} (h : s < 256) : beWordAt 3 s = s * 2 ^ 120 := by
  simp only [beWordAt, Nat.reduceMul, Nat.reducePow]
  omega

/-- Two bytes in word slot `3`: the low at bit `120`, the high at bit `112`. -/
theorem beWordAt_three_of_lt_pow16 {j : Nat} (h : j < 2 ^ 16) :
    beWordAt 3 j = j % 256 * 2 ^ 120 + j / 256 * 2 ^ 112 := by
  simp only [beWordAt, Nat.reduceMul, Nat.reducePow] at h ⊢
  omega

/-- A literal below `2^64` is a word. -/
theorem lit_of_lt {c : Nat} (h : c < 2 ^ 64) : lit c = word c 0 := by
  rw [lit, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.zero_mod]

/-- **A chain step's constant** (`spStepC i s = i·2^88 + s·2^120`, `walk`,
`lean_ethereum.py`) added to the key's address cell: chain `i`, step `s`. -/
theorem adrsCell1_add_step {type keyPair i s : Nat} (hi : i < 256) (hs : s < 256) :
    adrsCell1 type keyPair 0 0 + lit (i * 2 ^ 88 + s * 2 ^ 120) = adrsCell1 type keyPair i s := by
  rw [← beWordAt_two_of_lt hi, ← beWordAt_three_of_lt hs]
  exact adrsCell1_add_words23 type keyPair i s

/-- **A type constant** (`t·2^24`, as `SP_WOTS_PK` and the others) added to an address cell of type
zero. -/
theorem adrsCell1_add_type {t keyPair word2 word3 : Nat} (ht : t < 256) :
    adrsCell1 0 keyPair word2 word3 + word (t * 2 ^ 24) 0 = adrsCell1 t keyPair word2 word3 := by
  rw [← lit_of_lt (c := t * 2 ^ 24) (by omega), ← beWordAt_zero_of_lt ht]
  exact adrsCell1_add_word0 t keyPair word2 word3

end
end LeanVM.Guest.B1.Sig
