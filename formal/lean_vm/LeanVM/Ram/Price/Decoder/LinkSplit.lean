module

public import LeanVM.Ram.Decoder.CompiledEntry
public import LeanVM.Ram.Price.Kit
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Decoder.LinkBytes
import LeanVM.Ram.Price.Decoder.LinkRead
import LeanVM.Ram.Price.Decoder.LinkSigsXmss
import LeanVM.Ram.Price.Decoder.LinkWalk
import LeanVM.Ram.Price.Extractor.LinkKit
import LeanVM.Ram.Price.Extractor.LinkAsmBytes
import LeanVM.Ram.Price.Extractor.LinkAsmSponge

/-!
# Compiled prices: the raw checks split

A raw check's eight cells read as a claim (`xmssOfCells_le`, `sphincsOfCells_le`), the claim's
cells (`xmssCells_le`, `sphincsCells_le`: its key's fields, the message digest's input, its first
block's lanes, `packedClaimCells_le`), compared with the check's (`beq_le`), its signature's
bytes: **`splitXmssOne_le`**, **`splitSphincsOne_le`**, a price a raw check.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-! ## The cells read as a claim -/

theorem length_eToBytes (x : E) : x.toBytes.length = 16 := rfl

theorem length_flatMap_eToBytes (cells : List E) : (cells.flatMap E.toBytes).length = 16 * cells.length := by
  induction cells with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, length_eToBytes, List.length_cons]; ring

/-- `36` bytes of an array at two ranges. -/
theorem vec36Of_le (bs : Array UInt8) {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    Auto.LeanVM.Ram.Decoder.vec36Of.c0.price bs a b ≤ 25000 := by
  have hf := ofFnFrom_zero_le (n := 36) (c := 200)
    (fun i : Fin 36 ↦ bs.getD (if i.val < 18 then a + i.val else b + (i.val - 18)) 0)
    (fun i ↦ Auto.LeanVM.Ram.Decoder.vec36Of.c0.lam0.price bs a b i + capture 3) (by norm_num)
    fun i ↦ by
      have := i.isLt
      rw [Auto.LeanVM.Ram.Decoder.vec36Of.c0.lam0.price_eq]
      split_ifs <;> bound_ops <;> link_norm <;> omega
  rw [Auto.LeanVM.Ram.Decoder.vec36Of.c0.price_eq, length_ofFnFrom]
  link_norm
  omega

/-- Eight cells' `128` bytes. -/
theorem cellsBytes_le {cells : List E} (hl : cells.length = 8) :
    closure 0 + List.map.c0.price E.toBytes
        (fun x ↦ Auto.LeanVM.Ram.Decoder.xmssOfCells.c0.lam0.price x + capture 0) cells + call 2 +
      List.flatten.c0.price (cells.map E.toBytes) + call 1 +
      arrOfList (cells.flatMap E.toBytes).length ≤ 97300 := by
  have hm := map_le E.toBytes (fun x ↦ Auto.LeanVM.Ram.Decoder.xmssOfCells.c0.lam0.price x + capture 0)
    (c := 3500) cells fun x _ ↦ by
      have := eToBytes_price x
      rw [Auto.LeanVM.Ram.Decoder.xmssOfCells.c0.lam0.price_eq]
      link_norm
      omega
  have hf := flatten_le (cells.map E.toBytes)
  rw [← List.flatMap_def, length_flatMap_eToBytes] at hf
  rw [length_flatMap_eToBytes]
  simp only [List.length_map, hl] at hm hf ⊢
  link_norm
  omega

/-- **Eight cells read as a leanXMSS claim**: their bytes, two ranges of `36`. -/
theorem xmssOfCells_le {cells : List E} (hl : cells.length = 8) :
    Auto.LeanVM.Ram.Decoder.xmssOfCells.c0.price cells ≤ 160000 := by
  have := cellsBytes_le hl
  have := length_le cells (by omega)
  have := vec36Of_le (cells.flatMap E.toBytes).toArray (a := 52) (b := 8) (by norm_num) (by norm_num)
  have := vec36Of_le (cells.flatMap E.toBytes).toArray (a := 82) (b := 100) (by norm_num) (by norm_num)
  rw [Auto.LeanVM.Ram.Decoder.xmssOfCells.c0.price_eq]
  simp only [hl, le_refl, ↓reduceIte]
  bound_ops
  link_norm
  omega

/-- **Eight cells read as a leanSPHINCS claim**. -/
theorem sphincsOfCells_le {cells : List E} (hl : cells.length = 8) :
    Auto.LeanVM.Ram.Decoder.sphincsOfCells.c0.price cells ≤ 160000 := by
  have := cellsBytes_le hl
  have := length_le cells (by omega)
  have := vec36Of_le (cells.flatMap E.toBytes).toArray (a := 8) (b := 52) (by norm_num) (by norm_num)
  have := vec36Of_le (cells.flatMap E.toBytes).toArray (a := 80) (b := 98) (by norm_num) (by norm_num)
  rw [Auto.LeanVM.Ram.Decoder.sphincsOfCells.c0.price_eq]
  simp only [hl, le_refl, ↓reduceIte]
  bound_ops
  link_norm
  omega

/-- **Cells compared**: `300` a cell of the first list. -/
theorem beq_le : ∀ a b : List E, List.beq.c0.price a b ≤ 400 * a.length + 200
  | [], b => by
    rw [List.beq.c0.price_eq]
    cases b <;> simp only [List.length_nil] <;> link_norm <;> omega
  | x :: a, [] => by
    rw [List.beq.c0.price_eq]
    simp only [List.length_cons]
    link_norm
    omega
  | x :: a, y :: b => by
    have ih := beq_le a b
    rw [List.beq.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    split_ifs <;> link_norm <;> omega

/-! ## A claim's cells -/

/-- The facts a key's fields' price needs: its two halves' numbers, the primitives. -/
theorem fields36_facts (bs : List UInt8) (hl : bs.length = 36) :
    Auto.LeanVM.Ram.Decoder.leNum.c0.price (List.take 18 bs) ≤ 3660 ∧
      Auto.LeanVM.Ram.Decoder.leNum.c0.price (List.drop 18 bs) ≤ 3660 ∧
      op .modulo (leNum (List.take 18 bs)) (2 ^ (8 * 18)) ≤ 39 ∧
      op .modulo (leNum (List.drop 18 bs)) (2 ^ (8 * 18)) ≤ 39 ∧
      List.take.c0.price 18 bs ≤ loop 18 0 ∧ List.drop.c0.price 18 bs ≤ loop 18 0 := by
  have h1 : (List.take 18 bs).length = 18 := by simp [hl]
  have h2 : (List.drop 18 bs).length = 18 := by simp [hl]
  have e1 := leNum_le _ h1.le
  have e2 := leNum_le _ h2.le
  have l1 := leNum_lt (List.take 18 bs)
  have l2 := leNum_lt (List.drop 18 bs)
  rw [h1] at e1 l1
  rw [h2] at e2 l2
  exact ⟨by omega, by omega,
    op_mod_le_192 (lt_of_lt_of_le l1 (by norm_num)) (by norm_num),
    op_mod_le_192 (lt_of_lt_of_le l2 (by norm_num)) (by norm_num),
    take_le 18 bs (by norm_num), drop_le 18 bs (by norm_num)⟩

theorem xmssFields_le (pk : LeanXmss.PublicKey) :
    Auto.LeanXmss.PublicKey.fields.c0.price pk ≤ 30000 := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := fields36_facts pk.bytes.toList (by simp)
  have := op_shl_144_le
  have := Ext.op_le_word (o := .multiply) (a := 8) (b := 18) (by norm_num) (by norm_num)
  rw [Auto.LeanXmss.PublicKey.fields.c0.price_eq]
  link_norm
  omega

theorem sphincsFields_le (pk : Sphincs.PublicKey) :
    Auto.Sphincs.PublicKey.fields.c0.price pk ≤ 30000 := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := fields36_facts pk.bytes.toList (by simp)
  have := op_shl_144_le
  have := Ext.op_le_word (o := .multiply) (a := 8) (b := 18) (by norm_num) (by norm_num)
  rw [Auto.Sphincs.PublicKey.fields.c0.price_eq]
  link_norm
  omega

theorem length_littleEndianBytes (n : ℕ) (v : BitVec (8 * n)) :
    (HashSig.littleEndianBytes n v).length = n := by
  simp [HashSig.littleEndianBytes]

/-- `18` bytes of a value. -/
theorem bytes18_le (v : BitVec (8 * 18)) : bytesOntoC.price 18 v.toNat [] ≤ 5500 :=
  (bytesOnto_le 18 v.toNat [] (v.isLt.trans (by norm_num)) (by norm_num)).trans (by norm_num)

theorem framedXmss_le (m : HashSig.Message) : Auto.LeanXmss.framedMessage.c0.price m ≤ 40000 := by
  have := length_le LeanXmss.context (by decide)
  have := append_le LeanXmss.context [0, UInt8.ofNat (List.length LeanXmss.context)]
  have := append_le m.bytes.toList ([0, UInt8.ofNat (List.length LeanXmss.context)] ++ LeanXmss.context)
  rw [Auto.LeanXmss.framedMessage.c0.price_eq, Auto.LeanXmss.context.c0.price_eq]
  simp only [List.length_append, List.length_cons, List.length_nil,
    show LeanXmss.context.length = 26 from rfl] at *
  bound_ops
  link_norm
  omega

theorem framedSphincs_le (m : HashSig.Message) : Auto.Sphincs.framedMessage.c0.price m ≤ 60000 := by
  have := length_le Sphincs.contextString (by decide)
  have := append_le Sphincs.contextString [0, UInt8.ofNat (List.length Sphincs.contextString)]
  have := append_le m.bytes.toList
    ([0, UInt8.ofNat (List.length Sphincs.contextString)] ++ Sphincs.contextString)
  rw [Auto.Sphincs.framedMessage.c0.price_eq, Auto.Sphincs.contextString.c0.price_eq]
  simp only [List.length_append, List.length_cons, List.length_nil,
    show Sphincs.contextString.length = 40 from rfl] at *
  bound_ops
  link_norm
  omega

/-- A value's `k` big-endian bytes: `300` each. -/
theorem beOnto_le : ∀ (k n : ℕ) (tl : List UInt8), n < 2 ^ 192 → k < 2 ^ 64 →
    Auto.LeanVM.Ram.Decoder.beOnto.c0.price k n tl ≤ 300 * k + 100
  | 0, n, tl, _, _ => by
    rw [Auto.LeanVM.Ram.Decoder.beOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    dl_ops; dl_omega
  | k + 1, n, tl, hn, hk => by
    have ih := beOnto_le k (n >>> 8) (UInt8.ofNat n :: tl)
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le n 8) hn) (by omega)
    have h1 := op_and_le_192 hn (show 255 < 2 ^ 192 by norm_num)
    have h2 := op_shr_le_192 hn (show 8 < 2 ^ 192 by norm_num)
    rw [Auto.LeanVM.Ram.Decoder.beOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    dl_ops; dl_omega

/-- **The message digest's input** `R ‖ P ‖ root ‖ M' ‖ BE_32(e)`, `122` bytes. -/
theorem digestInput_le (r : HashSig.Randomizer) (p : HashSig.PublicParameter) (root : HashSig.Digest)
    (m : HashSig.Message) (e : LeanXmss.LeafIndex) :
    Auto.LeanXmss.digestInput.c0.price r p root m e ≤ 170000 := by
  have := bytes18_le r
  have := bytes18_le p
  have := bytes18_le root
  have := framedXmss_le m
  have := beOnto_le 4 (BitVec.ofNat 32 e.val).toNat [] (by have := (BitVec.ofNat 32 e.val).isLt; omega)
    (by norm_num)
  have := append_le (HashSig.littleEndianBytes 18 p) (HashSig.littleEndianBytes 18 r)
  have := append_le (HashSig.littleEndianBytes 18 root)
    (HashSig.littleEndianBytes 18 r ++ HashSig.littleEndianBytes 18 p)
  have := append_le (LeanXmss.framedMessage m)
    (HashSig.littleEndianBytes 18 r ++ HashSig.littleEndianBytes 18 p ++ HashSig.littleEndianBytes 18 root)
  have := append_le (HashSig.bigEndianBytes 4 (BitVec.ofNat 32 e.val))
    (HashSig.littleEndianBytes 18 r ++ HashSig.littleEndianBytes 18 p ++
      HashSig.littleEndianBytes 18 root ++ LeanXmss.framedMessage m)
  have hk := e.isLt
  have := Ext.op_le_word (o := .bitwiseAnd) (a := e.val) (b := 2 ^ 32 - 1) (by
    have : LeanXmss.lifetime = 2 ^ 32 := rfl; omega) (by norm_num)
  have := length_littleEndianBytes 18 r
  have := length_littleEndianBytes 18 p
  have := length_littleEndianBytes 18 root
  rw [Auto.LeanXmss.digestInput.c0.price_eq]
  simp only [List.length_append,
    show ∀ m, (LeanXmss.framedMessage m).length = 64 from fun m ↦ by
      simp [LeanXmss.framedMessage, show LeanXmss.context.length = 26 from rfl]] at *
  link_norm
  omega

/-- **A claim's eight cells** off the key's bytes `p` and the message digest's input `x`, at
most `135` bytes, its message's lanes from `m ≤ 12`: the padded block once, a lane `8` bytes
past the last's start. -/
theorem packedClaimCells_le (p x : List UInt8) {m : ℕ} (hm : m ≤ 12) (hx : x.length ≤ 135) :
    Auto.LeanVM.Node.packedClaimCells.c0.price p x m ≤ 890000 := by
  have := length_le x (by omega)
  have := padBlock_price_le hx
  have hr : x.length < LeanVM.Protocol.KeccakHash.rate := by unfold LeanVM.Protocol.KeccakHash.rate; omega
  rw [Auto.LeanVM.Node.packedClaimCells.c0.price_eq]
  simp only [hr, ↓reduceIte]
  bound_by [drop_le, leWordGo_price_le]
  bound_ops
  link_norm
  omega

/-- The message digest's input with the randomizer and the leaf index zero. -/
theorem claimDigestInput_le (f : LeanXmss.PublicKeyFields) (m : HashSig.Message) :
    Auto.LeanXmss.claimDigestInput.c0.price f m ≤ 171000 := by
  have := digestInput_le 0 f.parameter f.root m ⟨0, by decide⟩
  have := op_and_le_192 (a := 0) (b := 2 ^ HashSig.digestBits - 1) (by norm_num)
    (by unfold HashSig.digestBits; norm_num)
  rw [Auto.LeanXmss.claimDigestInput.c0.price_eq]
  link_norm
  omega

theorem length_claimDigestInput (f : LeanXmss.PublicKeyFields) (m : HashSig.Message) :
    (LeanXmss.claimDigestInput f m).length = 122 := by
  have := length_littleEndianBytes 18 (0 : HashSig.Randomizer)
  have := length_littleEndianBytes 18 f.parameter
  have := length_littleEndianBytes 18 f.root
  simp only [LeanXmss.claimDigestInput, LeanXmss.digestInput, LeanXmss.framedMessage,
    List.length_append, List.length_cons, List.length_nil, Vector.length_toList,
    HashSig.bigEndianBytes, List.length_ofFn, show LeanXmss.context.length = 26 from rfl] at *
  omega

/-- **A leanXMSS claim's cells**: its key's fields, the message digest's input, its lanes. -/
theorem xmssCells_le (c : Node.LeanXmssClaim) :
    Auto.LeanVM.Node.LeanXmssClaim.cells.c0.price c ≤ 1100000 := by
  have := xmssFields_le c.1
  have := bytes18_le c.1.fields.parameter
  have := claimDigestInput_le c.1.fields c.2
  have := packedClaimCells_le (HashSig.littleEndianBytes 18 c.1.fields.parameter)
    (LeanXmss.claimDigestInput c.1.fields c.2) (m := 10) (by norm_num)
    (by rw [length_claimDigestInput]; norm_num)
  rw [Auto.LeanVM.Node.LeanXmssClaim.cells.c0.price_eq]
  link_norm
  omega

/-- The leanSPHINCS message digest's input `R ‖ PK.seed ‖ root ‖ M'`. -/
theorem messageDigestInput_le (r : Sphincs.Randomizer) (p : Sphincs.PublicParameter)
    (root : Sphincs.Digest) (m : HashSig.Message) :
    Auto.Sphincs.Verification.messageDigestInput.c0.price r p root m ≤ 170000 := by
  have := bytes18_le r
  have := bytes18_le p
  have := bytes18_le root
  have := framedSphincs_le m
  have := length_littleEndianBytes 18 r
  have := length_littleEndianBytes 18 p
  have := length_littleEndianBytes 18 root
  have := append_le (HashSig.littleEndianBytes 18 p) (HashSig.littleEndianBytes 18 r)
  have := append_le (HashSig.littleEndianBytes 18 root)
    (HashSig.littleEndianBytes 18 r ++ HashSig.littleEndianBytes 18 p)
  have := append_le (Sphincs.framedMessage m)
    (HashSig.littleEndianBytes 18 r ++ HashSig.littleEndianBytes 18 p ++ HashSig.littleEndianBytes 18 root)
  rw [Auto.Sphincs.Verification.messageDigestInput.c0.price_eq]
  simp only [List.length_append] at *
  link_norm
  omega

theorem length_messageDigestInput (p : Sphincs.PublicParameter) (root : Sphincs.Digest)
    (m : HashSig.Message) : (Sphincs.Verification.messageDigestInput 0 p root m).length = 132 := by
  have := length_littleEndianBytes 18 (0 : Sphincs.Randomizer)
  have := length_littleEndianBytes 18 p
  have := length_littleEndianBytes 18 root
  simp only [Sphincs.Verification.messageDigestInput, Sphincs.framedMessage, List.length_append,
    List.length_cons, List.length_nil, Vector.length_toList,
    show Sphincs.contextString.length = 40 from rfl] at *
  omega

/-- **A leanSPHINCS claim's cells**. -/
theorem sphincsCells_le (c : Node.LeanSphincsClaim) :
    Auto.LeanVM.Node.LeanSphincsClaim.cells.c0.price c ≤ 1100000 := by
  have := sphincsFields_le c.1
  have := bytes18_le c.1.fields.publicSeed
  have := messageDigestInput_le 0 c.1.fields.publicSeed c.1.fields.root c.2
  have := packedClaimCells_le (HashSig.littleEndianBytes 18 c.1.fields.publicSeed)
    (Sphincs.Verification.messageDigestInput 0 c.1.fields.publicSeed c.1.fields.root c.2)
    (m := 12) (by norm_num) (by rw [length_messageDigestInput]; norm_num)
  have := op_and_le_192 (a := 0) (b := 2 ^ Sphincs.digestBits - 1) (by norm_num)
    (by unfold Sphincs.digestBits; norm_num)
  rw [Auto.LeanVM.Node.LeanSphincsClaim.cells.c0.price_eq]
  link_norm
  omega

theorem length_packedClaimCells (p x : List UInt8) (m : ℕ) :
    (Node.packedClaimCells p x m).length = 8 := rfl

/-! ## The split -/

/-- **The raw leanXMSS checks split**, each of eight cells: its claim, its claim's cells
compared, its signature's bytes. -/
theorem splitXmssOne_le : ∀ raws : List (List E × LeanXmss.SignatureFields),
    (∀ r ∈ raws, r.1.length = 8) →
      Auto.LeanVM.Ram.Decoder.splitXmssOne.c0.price raws ≤ raws.length * 1600000 + 100
  | [], _ => by
    rw [Auto.LeanVM.Ram.Decoder.splitXmssOne.c0.price_eq]
    link_norm
    omega
  | r :: rs, h => by
    have ih := splitXmssOne_le rs fun r hr ↦ h r (List.mem_cons_of_mem _ hr)
    have := xmssOfCells_le (h r List.mem_cons_self)
    have := xmssCells_le (Node.LeanXmssClaim.ofCells r.1)
    have := beq_le (Node.LeanXmssClaim.ofCells r.1).cells r.1
    have := xmssSigBytes_le r.2 []
    have hn : LeanXmss.signatureByteCount = 1894 := rfl
    rw [Auto.LeanVM.Ram.Decoder.splitXmssOne.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, length_xmssSigBytes, hn,
      Node.LeanXmssClaim.cells, length_packedClaimCells] at *
    split_ifs <;> link_norm <;> rw [Nat.succ_mul] <;> omega

/-- **The raw leanSPHINCS checks split**, each of eight cells. -/
theorem splitSphincsOne_le : ∀ raws : List (List E × Sphincs.SignatureFields),
    (∀ r ∈ raws, r.1.length = 8) →
      Auto.LeanVM.Ram.Decoder.splitSphincsOne.c0.price raws ≤ raws.length * 2850000 + 100
  | [], _ => by
    rw [Auto.LeanVM.Ram.Decoder.splitSphincsOne.c0.price_eq]
    link_norm
    omega
  | r :: rs, h => by
    have ih := splitSphincsOne_le rs fun r hr ↦ h r (List.mem_cons_of_mem _ hr)
    have := sphincsOfCells_le (h r List.mem_cons_self)
    have := sphincsCells_le (Node.LeanSphincsClaim.ofCells r.1)
    have := beq_le (Node.LeanSphincsClaim.ofCells r.1).cells r.1
    have := sphincsSigBytes_le r.2 []
    have hn : Sphincs.signatureByteCount = 9930 := rfl
    rw [Auto.LeanVM.Ram.Decoder.splitSphincsOne.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, length_sphincsSigBytes, hn,
      Node.LeanSphincsClaim.cells, length_packedClaimCells] at *
    split_ifs <;> link_norm <;> rw [Nat.succ_mul] <;> omega

end

end LeanVM.Ram.Price.Dec
