/-
  LeanVM.Guest.B1.Sig.XmssHonestK

  `XmssK` split into its data and its tokens; the honest names' data, from a verifying signature.
-/

module

public import LeanVM.Guest.B1.Sig.XmssKeccak
import LeanVM.Guest.B1.Sig.TopPops
import LeanVM.Guest.B1.Sig.KStream
import LeanVM.Semantics.KeccakBytes
import Common.Codec
import LeanVM.Semantics.KeccakCells
import LeanVM.Semantics.Lemmas
import Mathlib.Data.List.GetD
import LeanXmss.Codec
import Mathlib.Tactic.IntervalCases

/-!
# `XmssK`, honestly

`XmssKD`: the fields of `XmssK` that read no token value (the claim's cells, the claim's words, the
digest's cells, the chains' ends, the root); `XmssKT`: its token fields. `XmssKD` reads the names
`xKNames` only (`XmssKD.congr`).

`xHonest_kd`: the honest names of a signature that verifies (`xHonest`) satisfy `XmssKD` with the
signature's randomizer, chain values and siblings (`xhR`, `xhVals`, `xhSib`): the claim's words are
the hash of its cells (`claim_outputs_xmss`), the digest's cells the message digest's
(`digest_cells`), each chain's end the walk from its value to the end the stream holds
(`recoverChain_steps`), and the path from the key's leaf reaches the key's root (`xmss_verify_iff`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## Data and tokens -/

/-- **`XmssK`'s data**: its fields that read no token value. -/
structure XmssKD (ρ : XName → E) (pk : LeanXmss.PublicKey) (m : HashSig.Message)
    (R : Vector UInt8 18) (vals sib : ℕ → Vector UInt8 18) : Prop where
  can : xCs ρ = Node.LeanXmssClaim.cells (pk, m)
  claim : ρ (.sk 0) = firstOutputCell (xClaimState ρ) ∧ ρ (.sk 1) = secondOutputCell false (xClaimState ρ)
  dig : ρ (.dig 0) = firstOutputCell (xDigState pk.fields m (xKey ρ) R) ∧
    ρ (.dig 1) = secondOutputCell true (xDigState pk.fields m (xKey ρ) R)
  chainEnd : ∀ i < 72, xDigit ρ i < 3 →
    xEnd ρ i = kWalk (chainPre pk.fields.parameter (xIdx ρ) i) (xDigit ρ i) (vals i).toList
  root : xRootBytes ρ = outputValue
    (xNodeState pk.fields.parameter (xIdx ρ) (xLeafState pk.fields.parameter ρ 9) sib 32)

/-- **`XmssK`'s tokens**: each chain's, the key's rows' and the path's. -/
structure XmssKT (rd : Reader) (ρ : XName → E) (pk : LeanXmss.PublicKey)
    (vals sib : ℕ → Vector UInt8 18) : Prop where
  chainTok : ∀ i < 72, ∀ k, xDigit ρ i + k < 2 →
    rd.TokenOf (ρ (.ctk (i / 4) (xArm ρ (i / 4)) (tokStart (xArm ρ (i / 4)) (i % 4) + 2 + k)))
      (kstate (chainPre pk.fields.parameter (xIdx ρ) i (xDigit ρ i + k))
        (cval (chainPre pk.fields.parameter (xIdx ρ) i) (xDigit ρ i) (vals i).toList k))
  leafTok : ∀ b < 10, rd.TokenOf (ρ (.tk (b + 2))) (xLeafState pk.fields.parameter ρ b)
  nodeTok : ∀ z < 31, rd.TokenOf (ρ (.tk (z + 12)))
    (xNodeState pk.fields.parameter (xIdx ρ) (xLeafState pk.fields.parameter ρ 9) sib (z + 1))

variable {ρ ρ' : XName → E} {pk : LeanXmss.PublicKey} {m : HashSig.Message} {R : Vector UInt8 18}
  {vals sib : ℕ → Vector UInt8 18}

theorem XmssK.of_parts {rd : Reader} (hd : XmssKD ρ pk m R vals sib) (ht : XmssKT rd ρ pk vals sib) :
    XmssK rd ρ pk m R vals sib :=
  ⟨hd.can, hd.claim, hd.dig, ht.chainTok, hd.chainEnd, ht.leafTok, ht.nodeTok, hd.root⟩

/-- **`main_loop2`'s `KECCAK`s are exact** from `XmssK`'s data and tokens. -/
theorem main_loop2_keccakExactD {rd rdm : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «main_loop2»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hd : XmssKD (xMap.rho σ) pk m R vals sib) (ht : XmssKT rd (xMap.rho σ) pk vals sib) :
    KeccakExactAt coreProgram rd fn_idx% «main_loop2» σ :=
  main_loop2_keccakExact hw hes (.of_parts hd ht)

/-! ## The names the data reads -/

/-- The names `XmssKD` reads: the claim's cells and words, the digest's cells, the windows, the
groups, the stream. -/
def xKNames : List XName :=
  (List.range 8).map .c ++ (List.range 2).map .sk ++ (List.range 2).map .dig ++
    (List.range 4).map .win ++ (List.range 18).map .grp ++ (List.range 81).map .st

theorem xEndCell_lt {i : ℕ} (hi : i < 72) : xEndCell i + 1 < 81 := by
  unfold xEndCell; omega

/-- **`XmssKD` reads `xKNames` only.** -/
theorem XmssKD.congr (h : ∀ x ∈ xKNames, ρ' x = ρ x) (hd : XmssKD ρ pk m R vals sib) :
    XmssKD ρ' pk m R vals sib := by
  have hc : ∀ i < 8, ρ' (.c i) = ρ (.c i) := fun i hi => h _ (by simp [xKNames]; omega)
  have hsk : ∀ j < 2, ρ' (.sk j) = ρ (.sk j) := fun j hj => h _ (by simp [xKNames]; omega)
  have hdg : ∀ j < 2, ρ' (.dig j) = ρ (.dig j) := fun j hj => h _ (by simp [xKNames]; omega)
  have hw : ∀ w < 4, ρ' (.win w) = ρ (.win w) := fun w hw => h _ (by simp [xKNames]; omega)
  have hg : ∀ g < 18, ρ' (.grp g) = ρ (.grp g) := fun g hg => h _ (by simp [xKNames]; omega)
  have hs : ∀ k < 81, ρ' (.st k) = ρ (.st k) := fun k hk => h _ (by simp [xKNames]; omega)
  have ecs : xCs ρ' = xCs ρ := List.map_congr_left fun i hi => hc i (List.mem_range.mp hi)
  have ecl : xClaimState ρ' = xClaimState ρ := by
    unfold xClaimState xClaimMsgs
    rw [claim_msgs, claim_msgs, ecs]
  have ewin : ∀ w < 4, xWin ρ' w = xWin ρ w := fun w hw' => by unfold xWin; rw [hw w hw']
  have eidx : xIdx ρ' = xIdx ρ := by
    unfold xIdx
    rw [ewin 0 (by omega), ewin 1 (by omega), ewin 2 (by omega), ewin 3 (by omega)]
  have ekey : xKey ρ' = xKey ρ := Fin.ext (by simp only [xKey, eidx])
  have edig : ∀ i < 72, xDigit ρ' i = xDigit ρ i := fun i hi => by
    unfold xDigit xArm; rw [hg (i / 4) (by omega)]
  have eend : ∀ i < 72, xEnd ρ' i = xEnd ρ i := fun i hi => by
    have := xEndCell_lt hi
    unfold xEnd; rw [hs _ (by omega), hs _ this]
  have eroot : xRootBytes ρ' = xRootBytes ρ := by
    unfold xRootBytes; rw [hc 3 (by omega), hc 4 (by omega)]
  have est : xStreamCells ρ' = xStreamCells ρ := by
    unfold xStreamCells
    refine List.map_congr_left fun k hk => ?_
    have hk := List.mem_range.mp hk
    unfold stCell
    split_ifs
    · rfl
    · rfl
    · exact hs k (by omega)
  have eleaf : ∀ P b, xLeafState P ρ' b = xLeafState P ρ b := fun P b => by
    unfold xLeafState leafMsg; rw [est, eidx]
  refine ⟨by rw [ecs]; exact hd.can, ?_, ?_, fun i hi hd3 => ?_, ?_⟩
  · rw [hsk 0 (by omega), hsk 1 (by omega), ecl]; exact hd.claim
  · rw [hdg 0 (by omega), hdg 1 (by omega), ekey]; exact hd.dig
  · rw [edig i hi] at hd3 ⊢
    rw [eend i hi, eidx]
    exact hd.chainEnd i hi hd3
  · rw [eroot, eidx, eleaf]; exact hd.root

/-! ## The honest names' data -/

/-- A digest's eighteen bytes. -/
def v18 (d : HashSig.Digest) : Vector UInt8 18 :=
  ⟨(HashSig.littleEndianBytes 18 d).toArray, by simp [HashSig.littleEndianBytes]⟩

theorem v18_toList (d : HashSig.Digest) : (v18 d).toList = HashSig.littleEndianBytes 18 d := by
  simp [v18]

/-- The signature's randomizer, chain values and siblings, as `XmssK` reads them. -/
def xhR (sig : LeanXmss.SignatureFields) : Vector UInt8 18 := v18 sig.randomizer

def xhVals (sig : LeanXmss.SignatureFields) (i : ℕ) : Vector UInt8 18 :=
  if h : i < 72 then v18 (sig.chainValues ⟨i, h⟩) else v18 0

def xhSib (sig : LeanXmss.SignatureFields) (z : ℕ) : Vector UInt8 18 :=
  if h : z < 32 then v18 (sig.authenticationPath ⟨z, h⟩) else v18 0

section Honest

variable {read : K → Option E} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
  {sig : LeanXmss.SignatureFields} {p : E}

local notation "ρh" => xHonest read pk m sig p

theorem xh_cs : xCs ρh = Node.LeanXmssClaim.cells (pk.toPublicKey, m) := by
  apply List.ext_getElem (by simp [xCs, Node.LeanXmssClaim.cells, length_packedClaimCells])
  intro i h1 h2
  simp only [xCs, List.getElem_map, List.getElem_range, xHonest]
  rw [List.getD_eq_getElem _ _ h2]

theorem xh_win {w : ℕ} : xWin ρh w = xhWin sig w :=
  logG_gen_pow_256 (xhWin_lt w)

theorem xh_idx : xIdx ρh = sig.leafIndex.val := by
  have hL : sig.leafIndex.val < 2 ^ 32 := sig.leafIndex.isLt
  unfold xIdx
  simp only [xh_win, xhWin]
  omega

theorem xh_key : xKey ρh = sig.leafIndex :=
  Fin.ext (by simp [xKey, xh_idx, Nat.mod_eq_of_lt sig.leafIndex.isLt])

theorem xh_arm {g : ℕ} : xArm ρh g = xhByte pk m sig g :=
  logG_gen_pow_256 (xhByte_lt g)

theorem xh_digit {i : ℕ} (hi : i < 72) :
    xDigit ρh i = (HashSig.digestDigits (xhD pk m sig) (⟨i, hi⟩ : Fin 72)).val := by
  rw [digestDigits_val _ hi, xDigit, xh_arm]
  rfl

/-- The claim row's state: the eight cells' padded block. -/
theorem xClaimState_eq (ρ : XName → E) :
    xClaimState ρ = keccakF1600 (xorRate zeroState (padBlock ((xCs ρ).flatMap E.toBytes))) := by
  obtain ⟨hpl, hod, hco, -, -, -, -, -⟩ := xClaimFlags_facts
  have h := keccakInput_claim hpl hod hco (xCs ρ) (by simp [xCs]) zeroState []
  rw [keccakInput_plain hpl, hco, hod, withImmediate_zero] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
  unfold xClaimState plainOut xClaimMsgs
  rw [claim_msgs, hco, hod, withImmediate_zero]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← h]
  rfl

/-- **The claim's words are the hash of its cells.** -/
theorem xh_claim : ρh (.sk 0) = firstOutputCell (xClaimState ρh) ∧
    ρh (.sk 1) = secondOutputCell false (xClaimState ρh) := by
  obtain ⟨h0, h1⟩ := claim_outputs_xmss (pk.toPublicKey, m)
  rw [xClaimState_eq, xh_cs]
  exact ⟨h0.symm, h1.symm⟩

/-! ### The digest -/

theorem wordBytes_inj {a b : UInt64} (h : wordBytes a = wordBytes b) : a = b :=
  eq_of_bytes fun k hk => by
    have := congrArg (fun l : List UInt8 => l.getD k 0) h
    simpa [wordBytes_eq_map, List.getD_eq_getElem?_getD, hk] using this

theorem E_toBytes_inj {a b : E} (h : a.toBytes = b.toBytes) : a = b := by
  simp only [E.toBytes, K.toBytes] at h
  obtain ⟨h0, h1⟩ := List.append_inj h (by simp [wordBytes_eq_map])
  refine LeanVM.Semantics.E.ext_limbs ?_ ?_
  · rw [← LeanVM.Semantics.K.ofLane_lane (a.limb 0), ← LeanVM.Semantics.K.ofLane_lane (b.limb 0), wordBytes_inj h0]
  · rw [← LeanVM.Semantics.K.ofLane_lane (a.limb 1), ← LeanVM.Semantics.K.ofLane_lane (b.limb 1), wordBytes_inj h1]

theorem length_E_toBytes (a : E) : a.toBytes.length = 16 := by
  simp [E.toBytes, K.toBytes, wordBytes_eq_map]

theorem xh_enc : ∀ g < 18, ρh (.enc g) = (encTerm g (xArm ρh g)).eval ρh := by
  intro g _
  rw [xh_arm]
  cases g with
  | zero => rfl
  | succ g =>
    show xhEnc pk m sig (g + 1) = (encTerm (g + 1) (xhByte pk m sig (g + 1))).eval _
    by_cases h16 : g + 1 = 16
    · obtain rfl : g = 15 := by omega
      rfl
    · rw [xhEnc, encTerm]
      simp only [h16, ↓reduceIte, Nat.add_one_sub_one]
      by_cases h0 : xhByte pk m sig (g + 1) = 0
      · simp only [h0, ↓reduceIte]; rfl
      · simp only [h0, ↓reduceIte]; rfl

/-- The honest digest's bytes are the groups' bytes. -/
theorem xh_bytes : (List.range 18).map (fun g => UInt8.ofNat (xArm ρh g)) =
    HashSig.littleEndianBytes 18 (xhD pk m sig) := by
  apply List.ext_getElem (by simp [HashSig.littleEndianBytes])
  intro g h1 h2
  have hg : g < 18 := by simpa using h1
  rw [List.getElem_map, List.getElem_range, xh_arm]
  apply UInt8.toNat_inj.mp
  have := le18_byte (xhD pk m sig) hg
  rw [List.getD_eq_getElem _ _ h2] at this
  rw [this, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (xhByte_lt g)]
  rfl

/-- A cell whose high limb is zero and whose low limb's bytes past the second are zero. -/
def Trunc2 (a : E) : Prop := a.limb 1 = 0 ∧ ∀ t, 2 ≤ t → t < 8 → byteOf (a.limb 0).lane t = 0

theorem trunc2_eq {a b : E} (ha : Trunc2 a) (hb : Trunc2 b) (h : a.toBytes.take 2 = b.toBytes.take 2) :
    a = b := by
  refine LeanVM.Semantics.E.ext_limbs ?_ (ha.1.trans hb.1.symm)
  rw [← LeanVM.Semantics.K.ofLane_lane (a.limb 0), ← LeanVM.Semantics.K.ofLane_lane (b.limb 0)]
  congr 1
  refine eq_of_bytes fun t ht => ?_
  by_cases h2 : t < 2
  · have := congrArg (fun l : List UInt8 => l.getD t 0) h
    simpa [E.toBytes, K.toBytes, wordBytes_eq_map, List.getD_eq_getElem?_getD, h2, ht] using this
  · rw [ha.2 t (by omega) ht, hb.2 t (by omega) ht]

theorem trunc2_second (S : KeccakState) : Trunc2 (secondOutputCell true S) := by
  refine ⟨rfl, fun t h2 h8 => ?_⟩
  have h0 : byteOf (0xFFFF : UInt64) t = 0 := by interval_cases t <;> decide
  show byteOf (Keccak.lane S 2 &&& 0xFFFF) t = 0
  rw [byteOf_and, h0]
  simp

theorem trunc2_enc17 : Trunc2 (ρh (.enc 17)) := by
  have hk : ∀ g < 18, xArm ρh g < 256 := fun g _ => by rw [xh_arm]; exact xhByte_lt g
  have e16 : (encTerm 16 (xArm ρh 16)).eval ρh = encConst 16 (xArm ρh 16) := by
    simp [encTerm, Tm.eval]
  refine ⟨?_, fun t h2 h8 => ?_⟩
  · have hl : ((ρh (.enc 17)).limb 1).lane = 0 := eq_of_bytes fun t ht => by
      rw [xh_enc 17 (by omega), encTerm_step (by omega) (by omega), Nat.add_one_sub_one,
        xh_enc 16 (by omega), e16, limb_add, lane_kadd, byteOf_xor,
        (byteOf_encConst (g := 16) (hk 16 (by omega)) ht).2,
        (byteOf_encConst (g := 17) (hk 17 (by omega)) ht).2]
      simp
    rw [← LeanVM.Semantics.K.ofLane_lane ((ρh (.enc 17)).limb 1), hl]
    rfl
  · rw [enc_high xh_enc hk t h8, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The digest's cells are the message digest's.** -/
theorem xh_dig : ρh (.dig 0) = firstOutputCell (xDigState pk m (xKey ρh) (xhR sig)) ∧
    ρh (.dig 1) = secondOutputCell true (xDigState pk m (xKey ρh) (xhR sig)) := by
  have hS : xDigState pk m (xKey ρh) (xhR sig) = keccakF1600 (xorRate zeroState
      (padBlock (LeanXmss.digestInput sig.randomizer pk.parameter pk.root m sig.leafIndex))) := by
    rw [xh_key, xDigState, xhR, v18_toList, rOf, HashSig.ofLittleEndianBytes_littleEndianBytes_digest]
  have h1 := digest_cells pk.parameter pk.root sig.leafIndex m sig.randomizer hS
  have hk : ∀ g < 18, xArm ρh g < 256 := fun g _ => by rw [xh_arm]; exact xhByte_lt g
  have h2 := digest_bytes xh_enc hk rfl rfl
  have e := h1.trans (h2.trans xh_bytes).symm
  obtain ⟨e1, e2⟩ := List.append_inj e (by rw [length_E_toBytes, length_E_toBytes])
  refine ⟨(E_toBytes_inj e1).symm, (trunc2_eq (trunc2_second _) ?_ e2).symm⟩
  exact trunc2_enc17 (read := read) (p := p)

/-! ### The chains' ends -/

theorem flatMap_le18_getD : ∀ (l : List HashSig.Digest) {i j : ℕ}, i < l.length → j < 18 →
    (l.flatMap (HashSig.littleEndianBytes 18)).getD (18 * i + j) 0 =
      (HashSig.littleEndianBytes 18 (l.getD i 0)).getD j 0
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | d :: l, i, j, hi, hj => by
    have h18 : (HashSig.littleEndianBytes 18 d).length = 18 := by simp [HashSig.littleEndianBytes]
    show (HashSig.littleEndianBytes 18 d ++ l.flatMap (HashSig.littleEndianBytes 18)).getD _ 0 = _
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, getD_append_left' (by rw [h18]; exact hj)]
      rfl
    | succ i =>
      rw [getD_append_right' (by rw [h18]; omega), h18,
        show 18 * (i + 1) + j - 18 = 18 * i + j by omega]
      exact flatMap_le18_getD l (by simpa using hi) hj

theorem length_flatMap_le18D : ∀ l : List HashSig.Digest,
    (l.flatMap (HashSig.littleEndianBytes 18)).length = 18 * l.length
  | [] => rfl
  | d :: l => by
    show (HashSig.littleEndianBytes 18 d ++ l.flatMap (HashSig.littleEndianBytes 18)).length = _
    rw [List.length_append, length_flatMap_le18D l, List.length_cons]
    simp [HashSig.littleEndianBytes]
    ring

/-- **A one-time key's stream holds its ends**: byte `j < 1296` of its cells is the ends'. -/
theorem stream_pad_getD_lt {input : List UInt8} (hl : input.length = 1336) {j : ℕ} (hj : j < 1336) :
    (((input ++ List.replicate ((input.length / rate + 1) * rate + 8 - input.length) 0).modify input.length
        (· ^^^ padFirst)).modify ((input.length / rate + 1) * rate - 1) (· ^^^ padLast)).getD j 0 =
      input.getD j 0 := by
  rw [hl, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp only [rate, List.getElem?_modify, List.getElem?_append, hl]
  split_ifs <;> first | omega | simp

theorem wotsStream_getD {ends : List HashSig.Digest} (he : ends.length = 72) {j : ℕ} (hj : j < 1296) :
    (cellsBytes (Prover.wotsStream ends)).getD j 0 =
      (ends.flatMap (HashSig.littleEndianBytes 18)).getD j 0 := by
  have hv : (ends.flatMap (HashSig.littleEndianBytes 18)).length = 1296 := by
    rw [length_flatMap_le18D, he]
  rw [getD_cellsBytes]
  simp only [Prover.wotsStream, Prover.packedStream]
  generalize ends.flatMap (HashSig.littleEndianBytes 18) = vals at hv ⊢
  have hin : (List.replicate 40 (0 : UInt8) ++ vals).length = 1336 := by simp [hv]
  have hpad := fun j' (h : j' < 1336) => stream_pad_getD_lt hin (j := j') h
  have hin' : ∀ j' < 1296, (List.replicate 40 (0 : UInt8) ++ vals).getD (40 + j') 0 = vals.getD j' 0 :=
    fun j' _ => by rw [getD_append_right' (by simp), List.length_replicate, Nat.add_sub_cancel_left]
  rw [hv, List.getD_eq_getElem _ _ (by simp [Prover.streamCells, rate]; omega), List.getElem_map,
    List.getElem_range, cellByte]
  have h16 := Nat.mod_lt j (show 0 < 16 by omega)
  by_cases hlo : j % 16 < 8
  · have e : (⟨j % 16 / 8 % 2, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp; omega)
    rw [e, LeanVM.Guest.Value.ofLimbs_limb0, K.toBytes, lane_ofLane, wordBytes_eq_map,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
      byteOf_lane _ _ (by omega), hpad _ (by omega), ← hin' j hj]
    congr 1; omega
  · have e : (⟨j % 16 / 8 % 2, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp; omega)
    rw [e, LeanVM.Guest.Value.ofLimbs_limb1, K.toBytes, lane_ofLane, wordBytes_eq_map,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
      byteOf_lane _ _ (by omega), hpad _ (by omega), ← hin' j hj]
    congr 1; omega

/-- **Chain `i`'s end in the stream** is the chain recovered from its value. -/
theorem xh_end {i : ℕ} (hi : i < 72) :
    xEnd ρh i = HashSig.littleEndianBytes 18 (Id.run (LeanXmss.Verification.recoverChain (m := Id)
      keccakF1600 pk.parameter sig.leafIndex ⟨i, hi⟩ (HashSig.digestDigits (xhD pk m sig) ⟨i, hi⟩)
      (sig.chainValues ⟨i, hi⟩))) := by
  have hlen : (xhEnds pk m sig).length = 72 := by
    rw [xhEnds, List.length_map, List.length_finRange]; rfl
  have hc : xEndCell i = 18 * i / 16 := by unfold xEndCell; omega
  have hxe : xEnd ρh i = ((cellsBytes (xStreamCells ρh)).drop (18 * i)).take 18 := by
    unfold xEnd
    rw [hc, ← getD_xStreamCells ρh (m := 18 * i / 16) (by omega),
      ← getD_xStreamCells ρh (m := 18 * i / 16 + 1) (by omega)]
    exact streamWindow_cellsBytes _ i (by rw [length_xStreamCells]; omega)
  have hs : xStreamCells ρh = Prover.wotsStream (xhEnds pk m sig) :=
    stream_cells hlen ρh fun k _ => rfl
  rw [hxe, hs]
  have hl18 : (HashSig.littleEndianBytes 18 (Id.run (LeanXmss.Verification.recoverChain (m := Id)
      keccakF1600 pk.parameter sig.leafIndex ⟨i, hi⟩ (HashSig.digestDigits (xhD pk m sig) ⟨i, hi⟩)
      (sig.chainValues ⟨i, hi⟩)))).length = 18 := by simp [HashSig.littleEndianBytes]
  apply List.ext_getElem
  · rw [hl18, List.length_take, List.length_drop, length_cellsBytes, (wotsStream_pad hlen).1]
    omega
  intro j h1 h2
  rw [hl18] at h2
  rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0,
    ← List.getD_eq_getElem _ 0, wotsStream_getD hlen (by omega), flatMap_le18_getD _ (by omega) h2]
  congr 2
  have hi' : i < LeanXmss.chainCount := hi
  simp [xhEnds, List.getD_eq_getElem?_getD, hi']
  rfl

theorem xh_chainEnd : ∀ i < 72, xDigit ρh i < 3 →
    xEnd ρh i = kWalk (chainPre pk.parameter (xIdx ρh) i) (xDigit ρh i) (xhVals sig i).toList := by
  intro i hi hd
  rw [xh_end hi, xh_digit hi, xh_idx, xhVals, dite_eq_left hi, v18_toList]
  rw [xh_digit hi] at hd
  obtain ⟨w0, w1, w2, w3⟩ := kWalk_enc (pre := chainPre pk.parameter sig.leafIndex.val i)
    (HashSig.littleEndianBytes 18) (fun j x => chainStep pk.parameter sig.leafIndex.val i j x)
    (fun j x => kstep_chainPre _ _ _ _ x) (sig.chainValues ⟨i, hi⟩)
  obtain ⟨r0, r1, r2, r3⟩ := recoverChain_steps pk.parameter sig.leafIndex ⟨i, hi⟩ (sig.chainValues ⟨i, hi⟩)
  generalize HashSig.digestDigits (xhD pk m sig) ⟨i, hi⟩ = d at hd ⊢
  obtain ⟨d, hd4⟩ := d
  simp only at hd ⊢
  interval_cases d
  · rw [w0, ← r0]; rfl
  · rw [w1, ← r1]; rfl
  · rw [w2, ← r2]; rfl

/-! ### The root -/

/-- **The key's leaf**: the rows' last state's value is the leaf of the signature's ends. -/
theorem xh_leaf : outputValue (xLeafState pk.parameter ρh 9) =
    HashSig.littleEndianBytes 18 (xmssLeaf pk.parameter sig (xhD pk m sig)) := by
  have hpre : (leafPre pk.parameter (xIdx ρh)).length = 40 := length_thPrefix _ _
  have hval := stream_value (M := leafMsg (leafPre pk.parameter (xIdx ρh)) ρh)
    (data := leafPre pk.parameter (xIdx ρh) ++ xEnds ρh) (B := 10)
    (O := fun b => absorbChunks (b + 1) zeroState (leafMsg (leafPre pk.parameter (xIdx ρh)) ρh))
    (X := fun b => (leafMsg (leafPre pk.parameter (xIdx ρh)) ρh).drop (rate * b))
    (fun _ _ => rfl) (fun b _ => by
      rw [absorbChunks_succ, ← absorbBlock_take _ (List.drop _ _)]
      congr 1
      unfold chainPrev
      split_ifs with h
      · subst h; rfl
      · congr 1; omega)
    (by rw [List.length_append, hpre, length_xEnds]; rfl) (leafMsg_take hpre ρh)
  have hpay : HashSig.digestsPayload (fun i : Fin LeanXmss.chainCount => digestOfBytes (xEnd ρh i.val)) =
      xEnds ρh := by
    unfold HashSig.digestsPayload xEnds
    exact (flatMap_range_ofFn (xEnd ρh) _ fun i => (le18_digestOfBytes (length_xEnd ρh i.val)).symm).symm
  have htip : xmssTip pk.parameter sig (xhD pk m sig) = fun i => digestOfBytes (xEnd ρh i.val) := by
    funext i
    rw [xh_end i.isLt, digestOfBytes]
    exact (HashSig.ofLittleEndianBytes_littleEndianBytes 18 _).symm
  have hkey : sig.leafIndex = ⟨xIdx ρh % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (by simp [xh_idx, Nat.mod_eq_of_lt sig.leafIndex.isLt])
  have hmod : xIdx ρh % LeanXmss.lifetime = xIdx ρh := by
    rw [xh_idx]; exact Nat.mod_eq_of_lt sig.leafIndex.isLt
  unfold xLeafState
  refine hval.trans ?_
  rw [xmssLeaf, htip, hkey]
  simp only [LeanXmss.Verification.leafHash, LeanXmss.Verification.tweakableHash, LeanXmss.th,
    LeanXmss.hashDomainFields, hpay, hmod]
  rfl

/-- **The path's states**: from the leaf, node `z`'s value is the path folded `z` levels up. -/
theorem xh_nodes : ∀ z ≤ 32, outputValue (xNodeState pk.parameter (xIdx ρh)
    (xLeafState pk.parameter ρh 9) (xhSib sig) z) =
    HashSig.littleEndianBytes 18 (Id.run (LeanXmss.Verification.treeFold (m := Id) keccakF1600
      pk.parameter sig.leafIndex sig.authenticationPath z (xmssLeaf pk.parameter sig (xhD pk m sig)))) := by
  intro z
  induction z with
  | zero => intro _; exact xh_leaf
  | succ z ih =>
    intro hz
    have hfold : Id.run (LeanXmss.Verification.treeFold (m := Id) keccakF1600 pk.parameter sig.leafIndex
        sig.authenticationPath (z + 1) (xmssLeaf pk.parameter sig (xhD pk m sig))) =
        nodeHash pk.parameter sig.leafIndex.val z
          (if sig.leafIndex.val.testBit z then
            HashSig.OverPermutation.nodePayload (sig.authenticationPath ⟨z, show z < 32 by omega⟩)
              (Id.run (LeanXmss.Verification.treeFold (m := Id) keccakF1600 pk.parameter sig.leafIndex
                sig.authenticationPath z (xmssLeaf pk.parameter sig (xhD pk m sig))))
          else HashSig.OverPermutation.nodePayload
              (Id.run (LeanXmss.Verification.treeFold (m := Id) keccakF1600 pk.parameter sig.leafIndex
                sig.authenticationPath z (xmssLeaf pk.parameter sig (xhD pk m sig))))
              (sig.authenticationPath ⟨z, show z < 32 by omega⟩)) := by
      unfold LeanXmss.Verification.treeFold
      rw [HashSig.OverPermutation.foldPath, dite_eq_left (show z < LeanXmss.logLifetime from
        show z < 32 by omega)]
      rfl
    have hsib : (xhSib sig z).toList =
        HashSig.littleEndianBytes 18 (sig.authenticationPath ⟨z, show z < 32 by omega⟩) := by
      rw [xhSib, dite_eq_left (show z < 32 by omega), v18_toList]
    refine Eq.trans ?_ (congrArg (HashSig.littleEndianBytes 18) hfold).symm
    rw [le18_nodeHash _ _ _ _ (by split <;> simp only [nodePayload_bytes, List.length_append,
      length_le18_digest]), xNodeState, kstate, ih (by omega), hsib, xh_idx]
    by_cases hb : sig.leafIndex.val.testBit z
    · simp only [hb, nodePayload_bytes, ↓reduceIte]
      rfl
    · simp only [hb, nodePayload_bytes, ↓reduceIte, Bool.false_eq_true]
      rfl

theorem xh_root (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    xRootBytes ρh = outputValue
      (xNodeState pk.parameter (xIdx ρh) (xLeafState pk.parameter ρh 9) (xhSib sig) 32) := by
  have hR := ((xmss_verifyFields_iff pk m sig).mp hv).2
  have hcan := xh_cs (read := read) (pk := pk) (m := m) (sig := sig) (p := p)
  rw [xh_nodes 32 le_rfl, xRootBytes, xCells_eq hcan (i := 3) (by omega), xCells_eq hcan (i := 4) (by omega),
    LeanXmss.PublicKeyFields.toPublicKey_fields, xRoot_canon]
  exact congrArg (HashSig.littleEndianBytes 18) hR.symm

/-- **The honest names' data**: a verifying signature's names satisfy `XmssKD` with its randomizer,
chain values and siblings. -/
theorem xHonest_kd (hv : Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    XmssKD ρh pk.toPublicKey m (xhR sig) (xhVals sig) (xhSib sig) := by
  have hf := LeanXmss.PublicKeyFields.toPublicKey_fields pk
  refine ⟨xh_cs, xh_claim, ?_, ?_, ?_⟩
  · rw [hf]; exact xh_dig
  · rw [hf]; exact xh_chainEnd
  · rw [hf]; exact xh_root hv

end Honest

end
end LeanVM.Guest.B1.Sig
