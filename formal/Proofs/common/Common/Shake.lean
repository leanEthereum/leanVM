module

public import Common.Lanes
public import Common.Keccak
public import Spec.Schemes.LeanPcsVerifier

/-!
# SHAKE256-320 as a sponge of `common`

leanPCS hashes its Merkle trees with SHAKE256 read to 320 bits (`LeanPcs.shake256_320With`). In
`common`'s terms it is the sponge over Keccak-f[1600] whose digest part is the first 40 bytes of
the state, with 96 more bytes of rate and the capacity of 64 bytes of Keccak-256
(`Common.SState`), and the SHAKE padding `msg ‖ 0x1F ‖ 0^* ‖ 0x80` (`Common.shakePadding`).

* `Common.SState`, `Common.shakePadding`: the state and the padding.
* `LeanVM.SState.toRpm`, `LeanVM.SState.ofRpm`, `LeanVM.Digest320.ofRpm`, `LeanVM.Digest320.toRpm`:
  the state and the digest on lanes and on bytes, byte `8i + k` byte `k` of lane `i`,
  little-endian.
-/

@[expose] public section

namespace Common

/-- The digest part of the SHAKE256-320 state: bytes 0 to 39. -/
abbrev SDigest := Vector UInt8 40

/-- The rate bytes of the SHAKE256-320 state after the digest: bytes 40 to 135. -/
abbrev SRest := Vector UInt8 96

/-- The Keccak-f[1600] state as 200 bytes, split for SHAKE256-320 into digest, rest of the rate
and capacity. -/
abbrev SState := SpState SDigest SRest KCap

/-- A SHAKE256-320 block: the 136 rate bytes. -/
abbrev SBlock := SDigest × SRest

/-- The 200 bytes of a state, in order. -/
def SState.toBytes (s : SState) : List UInt8 := s.1.1.toList ++ s.1.2.toList ++ s.2.toList

/-- The state of 200 bytes (missing bytes read as zero). -/
def SState.ofBytes (bs : List UInt8) : SState :=
  ((Vector.ofFn fun i : Fin 40 ↦ bs.getD i 0, Vector.ofFn fun i : Fin 96 ↦ bs.getD (40 + i) 0),
    Vector.ofFn fun i : Fin 64 ↦ bs.getD (136 + i) 0)

/-- The all-zero initial state. -/
def SState.zero : SState := ((Vector.replicate 40 0, Vector.replicate 96 0), Vector.replicate 64 0)

/-- The block of the 136 bytes `bs` (missing bytes read as zero). -/
def SBlock.ofBytes (bs : List UInt8) : SBlock :=
  (Vector.ofFn fun i : Fin 40 ↦ bs.getD i 0, Vector.ofFn fun i : Fin 96 ↦ bs.getD (40 + i) 0)

/-- The 136 bytes of a block. -/
def SBlock.toBytes (B : SBlock) : List UInt8 := B.1.toList ++ B.2.toList

/-- The padded message: `msg ‖ 0x1F ‖ 0^* ‖ 0x80`, with `0x1F` and `0x80` merged into `0x9F` when
`msg` leaves one byte in its last block; the length is the next multiple of 136. -/
def shakePadBytes (msg : List UInt8) : List UInt8 :=
  if msg.length % 136 = 135 then msg ++ [0x9F]
  else msg ++ [0x1F] ++ List.replicate (134 - msg.length % 136) 0 ++ [0x80]

/-- Split a byte list into 136-byte blocks. -/
def toSBlocks : List UInt8 → List SBlock
  | [] => []
  | b :: bs => SBlock.ofBytes ((b :: bs).take 136) :: toSBlocks ((b :: bs).drop 136)
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- The bytes of a block list. -/
def sBlocksToBytes (β : List SBlock) : List UInt8 := β.flatMap SBlock.toBytes

/-- Undo the SHAKE padding of a padded byte list (arbitrary on other inputs). -/
def stripShakePad (bs : List UInt8) : List UInt8 :=
  match bs.reverse with
  | 0x9F :: rest => rest.reverse
  | _ :: rest => (((rest.dropWhile (· = 0)).drop 1)).reverse
  | [] => []

/-- The SHAKE256 padding of a message into blocks. -/
def shakePad (msg : List UInt8) : List SBlock := toSBlocks (shakePadBytes msg)

/-- The SHAKE256 decoder: strip the padding, and accept when it pads back. -/
def shakeUnpad (β : List SBlock) : Option (List UInt8) :=
  let msg := stripShakePad (sBlocksToBytes β)
  if shakePad msg = β then some msg else none

/-- **The SHAKE256 padding**, with its decoder. -/
def shakePadding : Padding (List UInt8) SBlock := ⟨shakePad, shakeUnpad⟩

/-! ## The padding's laws -/

/-- The bytes of a block made of 136 bytes are those bytes. -/
theorem SBlock.toBytes_ofBytes {bs : List UInt8} (h : bs.length = 136) :
    (SBlock.ofBytes bs).toBytes = bs := by
  apply List.ext_getElem
  · simp [SBlock.toBytes, SBlock.ofBytes, h]
  intro i h1 h2
  simp only [SBlock.toBytes, SBlock.ofBytes] at h1 ⊢
  rw [List.getElem_append]
  split_ifs with hi
  · simp only [Vector.toList_ofFn, List.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · simp only [Vector.toList_ofFn, List.getElem_ofFn, List.length_ofFn]
    simp only [Vector.toList_ofFn, List.length_ofFn] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 1
    omega

/-- Splitting a list whose length is a multiple of 136 into blocks and back gives the list. -/
theorem sBlocksToBytes_toSBlocks (bs : List UInt8) (h : bs.length % 136 = 0) :
    sBlocksToBytes (toSBlocks bs) = bs := by
  induction bs using toSBlocks.induct with
  | case1 => simp [toSBlocks, sBlocksToBytes]
  | case2 b bs ih =>
    rw [toSBlocks]
    simp only [sBlocksToBytes, List.flatMap_cons] at ih ⊢
    have hlen : 136 ≤ (b :: bs).length := by
      have : 0 < (b :: bs).length := by simp
      omega
    rw [SBlock.toBytes_ofBytes (by simp only [List.length_take]; omega),
      ih (by simp only [List.length_drop]; omega), List.take_append_drop]

/-- The padded bytes have a length that is a positive multiple of 136. -/
theorem shakePadBytes_length (msg : List UInt8) :
    (shakePadBytes msg).length = 136 * (msg.length / 136 + 1) := by
  unfold shakePadBytes
  split_ifs with h
  · simp; omega
  · simp; omega

/-- Stripping the padding recovers the message. -/
theorem stripShakePad_shakePadBytes (msg : List UInt8) :
    stripShakePad (shakePadBytes msg) = msg := by
  unfold shakePadBytes
  split_ifs with h
  · simp [stripShakePad]
  · have hz : ∀ k, List.dropWhile (· = (0 : UInt8)) (List.replicate k 0 ++ (0x1F :: msg.reverse)) =
        0x1F :: msg.reverse := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih]
    simp only [stripShakePad, List.append_assoc, List.cons_append, List.nil_append,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_replicate]
    simp [hz]

/-- Padded block lists are never empty. -/
theorem shakePad_ne_nil (msg : List UInt8) : shakePad msg ≠ [] := by
  unfold shakePad
  have hlen := shakePadBytes_length msg
  cases h : shakePadBytes msg with
  | nil => rw [h] at hlen; simp at hlen
  | cons b bs => rw [toSBlocks]; exact List.cons_ne_nil _ _

/-- The decoder inverts the padding. -/
theorem shakeUnpad_shakePad (msg : List UInt8) : shakeUnpad (shakePad msg) = some msg := by
  have hb : sBlocksToBytes (shakePad msg) = shakePadBytes msg :=
    sBlocksToBytes_toSBlocks _ (by rw [shakePadBytes_length]; omega)
  simp [shakeUnpad, hb, stripShakePad_shakePadBytes]

/-- **The SHAKE256 padding's laws.** -/
instance : shakePadding.Lawful where
  unpad_eq_some_iff β m := by
    constructor
    · intro h
      simp only [shakePadding, shakeUnpad] at h
      split_ifs at h with hp
      · cases h; exact hp
    · rintro rfl
      exact shakeUnpad_shakePad m
  pad_ne_nil := shakePad_ne_nil

/-! ## The two-oracle transfer -/

/-- The SHAKE256-320 state has `2^1600` values. -/
theorem card_sState : Fintype.card SState = 2 ^ 1600 := by
  simp only [SState, SpState, Fintype.card_prod, SDigest, SRest, KCap, card_vector_uInt8]
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
    ← pow_add]

/-- A **non-final** SHAKE256 block: its last byte (byte 135 of the state) has its top bit clear. -/
def shakeNF (B : SBlock) : Prop := B.2[95] < 0x80

instance : DecidablePred shakeNF := fun B ↦ by unfold shakeNF; infer_instance

/-- The last block of a padded message is final: its last byte is `0x9F` or `0x80`. -/
theorem not_shakeNF_of_pad (m : List UInt8) (β : List SBlock) (B : SBlock)
    (h : shakePadding.pad m = β ++ [B]) : ¬ shakeNF B := by
  have hb : sBlocksToBytes (shakePad m) = shakePadBytes m :=
    sBlocksToBytes_toSBlocks _ (by rw [shakePadBytes_length]; omega)
  have h1 : (shakePadBytes m).getLast? = some B.2[95] := by
    have h' : shakePad m = β ++ [B] := h
    rw [← hb, h']
    simp [sBlocksToBytes, SBlock.toBytes, List.getLast?_eq_getElem?]
  obtain ⟨l, b, hl, hb'⟩ : ∃ l b, shakePadBytes m = l ++ [b] ∧ (b = 0x9F ∨ b = 0x80) := by
    unfold shakePadBytes
    split_ifs
    · exact ⟨m, 0x9F, rfl, Or.inl rfl⟩
    · exact ⟨m ++ [0x1F] ++ List.replicate (134 - m.length % 136) 0, 0x80, rfl, Or.inr rfl⟩
  rw [hl, List.getLast?_concat, Option.some_inj] at h1
  unfold shakeNF
  rw [← h1]
  rcases hb' with rfl | rfl <;> decide

/-- A duplexing that keeps byte 135 and the capacity absorbs a non-final block. -/
theorem shakeNF_blockTo (y x : SState) (h : x.1.2[95] = y.1.2[95]) :
    shakeNF (blockTo y x) := by
  simp only [shakeNF, blockTo, rxor]
  change (Vector.zipWith (· ^^^ ·) y.1.2 x.1.2)[95] < 0x80
  rw [Vector.getElem_zipWith, h, UInt8.xor_self]
  decide

open scoped ENNReal in
/-- **The two-oracle SHAKE256-320 bound**: `indiffBound2 ≤ q² / 2^508`. -/
theorem shake_indiffBound2_le (q : ℕ) :
    indiffBound2 (Fintype.card SState) (Fintype.card KCap) q ≤ (q ^ 2 : ℝ≥0∞) / 2 ^ 508 := by
  rw [card_sState, ← card_kState]
  exact keccak_indiffBound2_le q

open scoped ENNReal in
open OracleComp OracleSpec in
/-- **The two-oracle ROM-to-RPM transfer for SHAKE256-320**: for a game with an honest part
hashing through `H`, an adversary with `H`, `π` and `π⁻¹`, and an honest part hashing through `H`
and calling `F = π` in a duplex (`Duplex shakeNF`, e.g. by `shakeNF_blockTo`), of cost `q` in all,
every event has probabilities in the RPM and in the two-oracle ROM against
`advS2 shakePadding SState.zero A` within `q² / 2^508`. -/
theorem shake_transfer2 {β γ δ : Type}
    (pre : OracleComp (unifSpec + roSpec (List UInt8) SDigest) β)
    (A : β → OracleComp (dSpec (List UInt8) SDigest SState) γ)
    (post : β → γ → OracleComp (unifSpec + hfSpec (List UInt8) SDigest SState) δ)
    (hpost : ∀ x a, Duplex SState.zero shakeNF (post x a) []) (q : ℕ)
    (hq : QueryCostAtMost (rpmGame2 pre A post) (queryCost2 (Dg := SDigest) shakePadding) q)
    (p : δ → Prop) :
    Pr{let a ← realGame2 shakePadding SState.zero (rpmGame2 pre A post)}[p a] ≤
        Pr{let a ← romRun2 (simulateQ hInF pre >>= fun x ↦
          advS2 shakePadding SState.zero (A x) >>= fun a ↦ post x a)}[p a] +
          (q ^ 2 : ℝ≥0∞) / 2 ^ 508 ∧
      Pr{let a ← romRun2 (simulateQ hInF pre >>= fun x ↦
          advS2 shakePadding SState.zero (A x) >>= fun a ↦ post x a)}[p a] ≤
        Pr{let a ← realGame2 shakePadding SState.zero (rpmGame2 pre A post)}[p a] +
          (q ^ 2 : ℝ≥0∞) / 2 ^ 508 := by
  obtain ⟨h1, h2⟩ := transfer2 shakePadding SState.zero shakeNF not_shakeNF_of_pad pre A
    post hpost q hq p
  exact ⟨h1.trans (by gcongr; exact shake_indiffBound2_le q),
    h2.trans (by gcongr; exact shake_indiffBound2_le q)⟩

end Common

namespace LeanVM

open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- The 200 bytes of a Keccak state, as `common` splits them for SHAKE256-320: byte `8i + k` is
byte `k` of lane `i`, little-endian. -/
def SState.toRpm (s : KeccakState) : Common.SState :=
  Common.SState.ofBytes (s.toList.flatMap wordBytes)

/-- The lane state of 200 bytes: lane `i` is bytes `8i` to `8i + 7`, little-endian. -/
def SState.ofRpm (x : Common.SState) : KeccakState :=
  Vector.ofFn fun i : Fin 25 ↦ littleEndianLane x.toBytes i

/-- A digest of 40 bytes as five little-endian words. -/
def Digest320.ofRpm (d : Common.SDigest) : LeanPcs.Digest320 := LeanPcs.digestOfBytes d.toList

/-- The 40 bytes of a digest. -/
def Digest320.toRpm (d : LeanPcs.Digest320) : Common.SDigest :=
  Vector.ofFn fun i : Fin 40 ↦ (LeanPcs.digestBytes d).getD i 0

/-- A query on the bytes of the states, split for SHAKE256-320. -/
def permQueryToS : Common.PermutationQuery KeccakState → Common.PermutationQuery Common.SState
  | .forward x => .forward (SState.toRpm x)
  | .inverse y => .inverse (SState.toRpm y)

end LeanVM

end
