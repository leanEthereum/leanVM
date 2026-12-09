/-
  LeanVM.Guest.B1.Sig.SpLayerHonestK

  `SpLayerK` split into its data and its tokens; a layer's honest names' data, from a verifying
  signature.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerKeccak
public import LeanVM.Guest.B1.Sig.SphincsHonest
public import LeanVM.Guest.B1.Sig.XmssHonestK
import LeanVM.Guest.B1.Sig.SphincsDigest
import LeanVM.Guest.B1.Sig.SphincsEnd
import LeanVM.Guest.B1.Sig.KStream
import LeanVM.Semantics.KeccakBytes
import LeanVM.Semantics.Lemmas
import Sphincs.Codec
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# `SpLayerK`, honestly

`SpLayerKD`: the fields of `SpLayerK` that read no token value (the layer's cells, the window's byte,
the encoding's cells, the chains' ends), the encoding over the value `vin` of the state the token
`.dt 2` names; `SpLayerKT`: its token fields, with that state's value. `SpLayerKD` reads the names
`slKNames` only (`SpLayerKD.congr`).

`sl_kd`: the honest names `slHonest` of a layer of a signature that verifies satisfy `SpLayerKD` at
the layer's key (`slhT`, `slhLf`), the message it signs (`slhVin`), its counter and chain values
(`slhCtr`, `slhVals`), on arguments carrying the layer's cells; `sl_args`: the arguments
`main_loop3`'s calls pass at the check's honest names carry them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Data and tokens -/

/-- The encoding row's state on the value `vin` of the state its token names. -/
def spEncStateV (P : Sphincs.PublicParameter) (L : Sphincs.Layer) (T : Sphincs.TreeIndex)
    (lf : Sphincs.TreeLeafIndex) (vin : List UInt8) (ctr : Vector UInt8 18) : KeccakState :=
  kstate (spPrefix P (Sphincs.makeAddress L.val T.val .wotsEncoding lf.val 0 0)) (vin ++ ctr.toList.take 4)

theorem spEncState_eq (P : Sphincs.PublicParameter) (L : Sphincs.Layer) (T : Sphincs.TreeIndex)
    (lf : Sphincs.TreeLeafIndex) (Sin : KeccakState) (ctr : Vector UInt8 18) :
    spEncState P L T lf Sin ctr = spEncStateV P L T lf (outputValue Sin) ctr := rfl

/-- **`SpLayerK`'s data**: its fields that read no token value, the encoding over `vin`. -/
structure SpLayerKD (ρ : XName → E) (P : Sphincs.PublicParameter) (L : Sphincs.Layer)
    (T : Sphincs.TreeIndex) (lf : Sphincs.TreeLeafIndex) (w : ℕ) (vin : List UInt8) (ctr : Vector UInt8 18)
    (vals : ℕ → Vector UInt8 18) : Prop where
  cells : SpCells ρ P L T lf w
  c0 : (ρ (.c 0)).limb 0 = 0
  leaf : lf.val = 256 * w + xWin ρ 0
  dig : ρ (.dig 0) = firstOutputCell (spEncStateV P L T lf vin ctr) ∧
    ρ (.dig 1) = secondOutputCell true (spEncStateV P L T lf vin ctr)
  chainEnd : ∀ i < 72, xDigit ρ i < 3 → xEnd ρ i = kWalk (spChainPre P L T lf i) (xDigit ρ i) (vals i).toList

/-- **`SpLayerK`'s tokens**: the state `Sin` the token `.dt 2` names, of value `vin`, each chain's,
the key's rows' and the window's. -/
structure SpLayerKT (rd : Reader) (ρ : XName → E) (P : Sphincs.PublicParameter) (L : Sphincs.Layer)
    (T : Sphincs.TreeIndex) (lf : Sphincs.TreeLeafIndex) (Sin : KeccakState) (vin : List UInt8)
    (vals sib : ℕ → Vector UInt8 18) : Prop where
  tokIn : rd.TokenOf (ρ (.dt 2)) Sin
  inVal : outputValue Sin = vin
  chainTok : ∀ i < 72, ∀ k, xDigit ρ i + k < 2 →
    rd.TokenOf (ρ (.ctk (i / 4) (xArm ρ (i / 4)) (tokStart (xArm ρ (i / 4)) (i % 4) + 2 + k)))
      (kstate (spChainPre P L T lf i (xDigit ρ i + k)) (cval (spChainPre P L T lf i) (xDigit ρ i) (vals i).toList k))
  leafTok : ∀ b < 10, rd.TokenOf (ρ (.tk (b + 2))) (spLeafState P L T lf ρ b)
  nodeTok : ∀ r < 8, rd.TokenOf (ρ (.tk (r + 12)))
    (spNodeState P L T lf (xWin ρ 0) (spLeafState P L T lf ρ 9) sib (r + 1))

variable {ρ ρ' : XName → E} {P : Sphincs.PublicParameter} {L : Sphincs.Layer} {T : Sphincs.TreeIndex}
  {lf : Sphincs.TreeLeafIndex} {w : ℕ} {vin : List UInt8} {ctr : Vector UInt8 18} {vals sib : ℕ → Vector UInt8 18}

theorem SpLayerK.of_parts {rd : Reader} {Sin : KeccakState} (hd : SpLayerKD ρ P L T lf w vin ctr vals)
    (ht : SpLayerKT rd ρ P L T lf Sin vin vals sib) : SpLayerK rd ρ P L T lf w Sin ctr vals sib :=
  ⟨hd.cells, hd.c0, hd.leaf, ht.tokIn, by rw [spEncState_eq, ht.inVal]; exact hd.dig, ht.chainTok, hd.chainEnd,
    ht.leafTok, ht.nodeTok⟩

/-- **`sp_layer`'s `KECCAK`s are exact** from `SpLayerK`'s data and tokens. -/
theorem sp_layer_keccakExactD {rd rdm : Reader} {σ : Val} {es : List Ev} {vs : List V} {Sin : KeccakState}
    (hw : walk σ (fn% «sp_layer»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hd : SpLayerKD (slMap.rho σ) P L T lf w vin ctr vals) (ht : SpLayerKT rd (slMap.rho σ) P L T lf Sin vin vals sib) :
    KeccakExactAt coreProgram rd fn_idx% «sp_layer» σ :=
  sp_layer_keccakExact hw hes (.of_parts hd ht)

/-! ## The names the data reads -/

/-- The names `SpLayerKD` reads: the QP cells, the key's and the window's cells, the window, the
encoding's cells, the groups, the stream. -/
def slKNames : List XName :=
  [.c 0, .c 1, .his 0, .his 1, .win 0, .dig 0, .dig 1] ++ (List.range 18).map .grp ++ (List.range 81).map .st

/-- **`SpLayerKD` reads `slKNames` only.** -/
theorem SpLayerKD.congr (h : ∀ x ∈ slKNames, ρ' x = ρ x) (hd : SpLayerKD ρ P L T lf w vin ctr vals) :
    SpLayerKD ρ' P L T lf w vin ctr vals := by
  have e : ∀ x ∈ [XName.c 0, .c 1, .his 0, .his 1, .win 0, .dig 0, .dig 1], ρ' x = ρ x :=
    fun x hx => h x (List.mem_append_left _ (List.mem_append_left _ hx))
  have hg : ∀ g < 18, ρ' (.grp g) = ρ (.grp g) := fun g hg => h _ (by simp [slKNames]; omega)
  have hs : ∀ k < 81, ρ' (.st k) = ρ (.st k) := fun k hk => h _ (by simp [slKNames]; omega)
  have ewin : xWin ρ' 0 = xWin ρ 0 := by unfold xWin; rw [e _ (by simp)]
  have edig : ∀ i < 72, xDigit ρ' i = xDigit ρ i := fun i hi => by
    unfold xDigit xArm; rw [hg (i / 4) (by omega)]
  have eend : ∀ i < 72, xEnd ρ' i = xEnd ρ i := fun i hi => by
    have := xEndCell_lt hi
    unfold xEnd; rw [hs _ (by omega), hs _ this]
  obtain ⟨hc, hc0, hl, hdg, he⟩ := hd
  refine ⟨⟨?_, hc.tree, ?_, ?_, ?_, ?_⟩, by rw [e (.c 0) (by simp)]; exact hc0, by rw [ewin]; exact hl, ?_,
    fun i hi hd3 => ?_⟩
  · rw [e (.c 0) (by simp), e (.c 1) (by simp)]; exact hc.qp
  · rw [e (.his 0) (by simp)]; exact hc.key0
  · rw [e (.his 0) (by simp)]; exact hc.key1
  · rw [e (.his 1) (by simp)]; exact hc.win0
  · rw [e (.his 1) (by simp)]; exact hc.win1
  · rw [e (.dig 0) (by simp), e (.dig 1) (by simp)]; exact hdg
  · rw [edig i hi] at hd3 ⊢
    rw [eend i hi]
    exact he i hi hd3

/-! ## A layer's honest data -/

/-- A cell whose bytes past the second are the encoding's high bytes, by its groups' terms. -/
theorem trunc2_enc17_of {ρ : XName → E} (henc : ∀ g < 18, ρ (.enc g) = (encTerm g (xArm ρ g)).eval ρ)
    (hk : ∀ g < 18, xArm ρ g < 256) : Trunc2 (ρ (.enc 17)) := by
  have e16 : (encTerm 16 (xArm ρ 16)).eval ρ = encConst 16 (xArm ρ 16) := by
    simp [encTerm, Tm.eval]
  refine ⟨?_, fun t h2 h8 => ?_⟩
  · have hl : ((ρ (.enc 17)).limb 1).lane = 0 := eq_of_bytes fun t ht => by
      rw [henc 17 (by omega), encTerm_step (by omega) (by omega), Nat.add_one_sub_one,
        henc 16 (by omega), e16, limb_add, lane_kadd, byteOf_xor,
        (byteOf_encConst (g := 16) (hk 16 (by omega)) ht).2,
        (byteOf_encConst (g := 17) (hk 17 (by omega)) ht).2]
      simp
    rw [← LeanVM.Semantics.K.ofLane_lane ((ρ (.enc 17)).limb 1), hl]
    rfl
  · rw [enc_high henc hk t h8, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Layer `L`'s key's tree at the signature's index. -/
noncomputable def slhT (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields)
    (L : Sphincs.Layer) : Sphincs.TreeIndex :=
  Sphincs.treeOfIndex L (shIdx pk m sig)

/-- Layer `L`'s key's leaf at the signature's index. -/
noncomputable def slhLf (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields)
    (L : Sphincs.Layer) : Sphincs.TreeLeafIndex :=
  Sphincs.leafOfIndex L (shIdx pk m sig)

/-- What layer `l` signs, as bytes. -/
noncomputable def slhVin (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields)
    (l : ℕ) : List UInt8 :=
  HashSig.littleEndianBytes 18 (shS pk m sig l)

/-- Layer `L`'s counter's four bytes, padded. -/
def slhCtr (sig : Sphincs.SignatureFields) (L : Sphincs.Layer) : Vector UInt8 18 :=
  ⟨(HashSig.bigEndianBytes 4 (sig.layers L).counter ++ List.replicate 14 0).toArray, by
    simp [HashSig.bigEndianBytes]⟩

/-- Layer `L`'s chain values. -/
def slhVals (sig : Sphincs.SignatureFields) (L : Sphincs.Layer) (i : ℕ) : Vector UInt8 18 :=
  if h : i < 72 then v18 ((sig.layers L).chainValues ⟨i, h⟩) else v18 0

theorem slhCtr_take (sig : Sphincs.SignatureFields) (L : Sphincs.Layer) :
    (slhCtr sig L).toList.take 4 = HashSig.bigEndianBytes 4 (sig.layers L).counter := by
  simp [slhCtr, HashSig.bigEndianBytes]

/-- **Layer `L`'s honest names** on the arguments `a0 .. tok`: `slHonest` at the layer's bytes. -/
noncomputable def slhRho (read : K → Option E) (pk : Sphincs.PublicKeyFields) (m : HashSig.Message)
    (sig : Sphincs.SignatureFields) (L : Sphincs.Layer) (a0 a1 kc cell tok : E) : XName → E :=
  slHonest read ((shData pk m sig).lbyte L.val) (fun k => ((shData pk m sig).lstream L.val).getD k 0)
    ((shData pk m sig).byte (38 - L.val)) a0 a1 kc cell tok

/-- The encoding's cells are its groups' last encodings, on any data. -/
theorem slHonest_dig (rd : K → Option E) (bt : ℕ → ℕ) (st : ℕ → E) (b : ℕ) (a0 a1 kc cell tok : E) :
    slHonest rd bt st b a0 a1 kc cell tok (.dig 0) = slHonest rd bt st b a0 a1 kc cell tok (.enc 15) ∧
      slHonest rd bt st b a0 a1 kc cell tok (.dig 1) = slHonest rd bt st b a0 a1 kc cell tok (.enc 17) :=
  ⟨rfl, rfl⟩

theorem slhRho_dig (read : K → Option E) (pk : Sphincs.PublicKeyFields) (m : HashSig.Message)
    (sig : Sphincs.SignatureFields) (L : Sphincs.Layer) (a0 a1 kc cell tok : E) :
    slhRho read pk m sig L a0 a1 kc cell tok (.dig 0) = slhRho read pk m sig L a0 a1 kc cell tok (.enc 15) ∧
      slhRho read pk m sig L a0 a1 kc cell tok (.dig 1) = slhRho read pk m sig L a0 a1 kc cell tok (.enc 17) :=
  slHonest_dig _ _ _ _ _ _ _ _ _

section Honest

variable {read : K → Option E} {pk : Sphincs.PublicKeyFields} {m : HashSig.Message}
  {sig : Sphincs.SignatureFields} {a0 a1 kc cell tok : E}

local notation "ρs" => slhRho read pk m sig L a0 a1 kc cell tok

theorem sl_lbyte (g : ℕ) : (shData pk m sig).lbyte L.val g = shLByte pk m sig L g := by
  show (if h : L.val < Sphincs.layerCount then shLByte pk m sig ⟨L.val, h⟩ g else 0) = _
  rw [dite_eq_left L.isLt]

theorem sl_lstream : (shData pk m sig).lstream L.val = Prover.wotsStream (shEnds pk m sig L) := by
  show (if h : L.val < Sphincs.layerCount then _ else _) = _
  rw [dite_eq_left L.isLt]

theorem sl_arm (g : ℕ) : xArm ρs g = shLByte pk m sig L g := by
  show logG (gen ^ (shData pk m sig).lbyte L.val g) 256 = _
  rw [sl_lbyte]
  exact logG_gen_pow_256 (shLByte_lt _ _)

theorem sl_win (v : ℕ) : xWin ρs v = (shData pk m sig).byte (38 - L.val) :=
  logG_gen_pow_256 (shByte_lt _)

theorem sl_enc : ∀ g < 18, ρs (.enc g) = (encTerm g (xArm ρs g)).eval ρs := by
  intro g _
  have h := sl_group (read := read) (bt := (shData pk m sig).lbyte L.val)
    (st := fun k => ((shData pk m sig).lstream L.val).getD k 0) (b := (shData pk m sig).byte (38 - L.val))
    (a0 := a0) (a1 := a1) (kc := kc) (cell := cell) (tok := tok) g
  rw [lxGroup, Cmd.satList_append, Cmd.satList_unroll] at h
  have e : xArm ρs g = (shData pk m sig).lbyte L.val g := by rw [sl_arm, sl_lbyte]
  rw [e]
  exact h.2.2.1

/-- The encoding's bytes are the layer's groups' bytes. -/
theorem sl_bytes : (List.range 18).map (fun g => UInt8.ofNat (xArm ρs g)) =
    HashSig.littleEndianBytes 18 (shEncD pk m sig L) := by
  apply List.ext_getElem (by simp [HashSig.littleEndianBytes])
  intro g h1 h2
  have hg : g < 18 := by simpa using h1
  rw [List.getElem_map, List.getElem_range, sl_arm]
  apply UInt8.toNat_inj.mp
  have := le18_byte (shEncD pk m sig L) hg
  rw [List.getD_eq_getElem _ _ h2] at this
  rw [this, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (shLByte_lt L g)]
  rfl

/-- **The encoding row's state's value** is the layer's encoding digest's bytes. -/
theorem sl_encValue : outputValue (spEncStateV pk.publicSeed L (slhT pk m sig L) (slhLf pk m sig L)
    (slhVin pk m sig L.val) (slhCtr sig L)) = HashSig.littleEndianBytes 18 (shEncD pk m sig L) := by
  unfold spEncStateV
  rw [slhCtr_take, kstate, sp_value _ _ (by simp [slhVin, HashSig.littleEndianBytes, HashSig.bigEndianBytes])]
  rfl

/-- **The encoding's cells are the encoding row's.** -/
theorem sl_dig : ρs (.dig 0) = firstOutputCell (spEncStateV pk.publicSeed L (slhT pk m sig L) (slhLf pk m sig L)
      (slhVin pk m sig L.val) (slhCtr sig L)) ∧
    ρs (.dig 1) = secondOutputCell true (spEncStateV pk.publicSeed L (slhT pk m sig L) (slhLf pk m sig L)
      (slhVin pk m sig L.val) (slhCtr sig L)) := by
  have hk : ∀ g < 18, xArm ρs g < 256 := fun g _ => by rw [sl_arm]; exact shLByte_lt _ _
  have hd := slhRho_dig read pk m sig L a0 a1 kc cell tok
  have h2 := digest_bytes sl_enc hk hd.1 hd.2
  have e := (outputValue_cells _).symm.trans (sl_encValue.trans (h2.trans sl_bytes).symm)
  obtain ⟨e1, e2⟩ := List.append_inj e (by rw [length_E_toBytes, length_E_toBytes])
  exact ⟨(E_toBytes_inj e1).symm, (trunc2_eq (trunc2_second _) (by rw [hd.2]; exact trunc2_enc17_of sl_enc hk) e2).symm⟩

theorem shEnds_length : (shEnds pk m sig L).length = 72 := by
  unfold shEnds layerEnds
  exact (List.length_map _).trans List.length_finRange

/-- **Chain `i`'s end in the stream** is the layer's end. -/
theorem sl_end {i : ℕ} (hi : i < 72) :
    xEnd ρs i = HashSig.littleEndianBytes 18 ((shEnds pk m sig L).getD i 0) := by
  have hlen := shEnds_length (pk := pk) (m := m) (sig := sig) (L := L)
  have hc : xEndCell i = 18 * i / 16 := by unfold xEndCell; omega
  have hxe : xEnd ρs i = ((cellsBytes (xStreamCells ρs)).drop (18 * i)).take 18 := by
    unfold xEnd
    rw [hc, ← getD_xStreamCells ρs (m := 18 * i / 16) (by omega),
      ← getD_xStreamCells ρs (m := 18 * i / 16 + 1) (by omega)]
    exact streamWindow_cellsBytes _ i (by rw [length_xStreamCells]; omega)
  have hs : xStreamCells ρs = Prover.wotsStream (shEnds pk m sig L) :=
    stream_cells hlen ρs fun k _ => by show ((shData pk m sig).lstream L.val).getD k 0 = _; rw [sl_lstream]
  rw [hxe, hs]
  have hl18 : (HashSig.littleEndianBytes 18 ((shEnds pk m sig L).getD i 0)).length = 18 := by
    simp [HashSig.littleEndianBytes]
  apply List.ext_getElem
  · rw [hl18, List.length_take, List.length_drop, length_cellsBytes, (wotsStream_pad hlen).1]
    omega
  intro j h1 h2
  rw [hl18] at h2
  rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0,
    ← List.getD_eq_getElem _ 0, wotsStream_getD hlen (by omega), flatMap_le18_getD _ (by omega) h2]

/-- Layer `L`'s chain `i`'s end, recovered at the encoding's digit, when the layer signs. -/
theorem sl_ends {i : ℕ} (hi : i < 72) (hs : spSigns pk.publicSeed (shIdx pk m sig) sig L (shS pk m sig L.val)) :
    (shEnds pk m sig L).getD i 0 = Id.run (Sphincs.Verification.recoverChain (m := Id) keccakF1600 pk.publicSeed L
      (slhT pk m sig L) (slhLf pk m sig L) ⟨i, hi⟩ (Sphincs.TargetSum.base2bDigits (shEncD pk m sig L) ⟨i, hi⟩)
      ((sig.layers L).chainValues ⟨i, hi⟩)) := by
  unfold shEnds layerEnds
  simp only
  rw [sh_encode hs, Option.getD_some, List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_finRange]; exact hi), List.getElem_map,
    List.getElem_finRange]
  rfl

/-- **The chains' ends**: each the walk from its value at its digit. -/
theorem sl_chainEnd (hs : spSigns pk.publicSeed (shIdx pk m sig) sig L (shS pk m sig L.val)) :
    ∀ i < 72, xDigit ρs i < 3 → xEnd ρs i =
      kWalk (spChainPre pk.publicSeed L (slhT pk m sig L) (slhLf pk m sig L) i) (xDigit ρs i) (slhVals sig L i).toList := by
  intro i hi _
  have hd : xDigit ρs i = (HashSig.digestDigits (shEncD pk m sig L) ⟨i, hi⟩).val := by
    rw [digestDigits_val _ hi, xDigit, sl_arm, shLByte]
  have hd4 : xDigit ρs i < 4 := lt_of_lt_of_le (byteDigit_lt _ _) le_rfl
  have hdig : (Sphincs.TargetSum.base2bDigits (shEncD pk m sig L) ⟨i, hi⟩ : Fin 4) = ⟨xDigit ρs i, hd4⟩ :=
    Fin.ext hd.symm
  have hv : (slhVals sig L i).toList = HashSig.littleEndianBytes 18 ((sig.layers L).chainValues ⟨i, hi⟩) := by
    unfold slhVals; rw [dite_eq_left hi]; exact v18_toList _
  rw [hv, kWalk_sp hi hd4, sl_end hi, sl_ends hi hs, hdig]
  rfl

/-- **A layer's honest names' data**: at a layer of a verifying signature, on arguments carrying
the layer's QP cells, its key's cell and its window's cell, with the window's byte its leaf's low
byte. -/
theorem sl_kd (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true)
    (hq : SpQP a0 a1 pk.publicSeed L.val) (hc0 : a0.limb 0 = 0)
    (hk : kc = word (2 ^ 40 * (slhT pk m sig L).val + (slhLf pk m sig L).val) 0)
    (hw : cell = word (2 ^ 40 * (slhT pk m sig L).val + 2 ^ 32 * Sphincs.AddressType.tree.word)
      (2 ^ 8 * ((slhLf pk m sig L).val / 256)))
    (hb : (slhLf pk m sig L).val % 256 = (shData pk m sig).byte (38 - L.val)) :
    SpLayerKD ρs pk.publicSeed L (slhT pk m sig L) (slhLf pk m sig L) ((slhLf pk m sig L).val / 256)
      (slhVin pk m sig L.val) (slhCtr sig L) (slhVals sig L) where
  cells := spCells_of hq (treeOfIndex_lt L _) hk hw
  c0 := hc0
  leaf := by rw [sl_win]; omega
  dig := sl_dig
  chainEnd := sl_chainEnd (sh_signs hv L)

end Honest

/-! ## The calls' arguments -/

/-- Every layer's call passes the QP cell `0` first, at any names. -/
theorem spLayerArgs_c0 (ρ : SphName → E) (l : ℕ) (hl : l < 3) : ((spLayerArgs l).map (Tm.eval ρ)).getD 0 0 = ρ (.c 0) := by
  interval_cases l <;> rfl

/-- The words layer `L`'s call passes at the check's honest names. -/
noncomputable def slArgs (read : K → Option E) (pk : Sphincs.PublicKeyFields) (m : HashSig.Message)
    (sig : Sphincs.SignatureFields) (p bb : E) (L : Sphincs.Layer) : List E :=
  (spLayerArgs L.val).map (Tm.eval (sphHonest read (shData pk m sig) p bb))

section Args

variable {read : K → Option E} {pk : Sphincs.PublicKeyFields} {m : HashSig.Message}
  {sig : Sphincs.SignatureFields} {p bb : E}

local notation "ρh" => sphHonest read (shData pk m sig) p bb

/-- The check's honest claim cells are the key's and the message's. -/
theorem sph_cs : spCs ρh = Node.LeanSphincsClaim.cells (pk.toPublicKey, m) := by
  apply List.ext_getElem (by simp [spCs, Node.LeanSphincsClaim.cells, length_packedClaimCells])
  intro i h1 h2
  simp only [spCs, List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

/-- The check's honest QP cells: `PK.seed`, layer `0`. -/
theorem sph_qp0 : SpQP (ρh (.c 0)) (ρh (.c 1)) pk.publicSeed 0 := by
  have h := spQP_of_canon (sph_cs (read := read) (pk := pk) (m := m) (sig := sig) (p := p) (bb := bb))
  rwa [Sphincs.PublicKeyFields.toPublicKey_fields] at h

/-- The check's honest QP cell `0`'s low limb is zero. -/
theorem sph_c0 : (ρh (.c 0)).limb 0 = 0 := by
  rw [spCells_eq (sph_cs (read := read) (pk := pk) (m := m) (sig := sig) (p := p) (bb := bb)) (i := 0) (by norm_num),
    Sphincs.PublicKeyFields.toPublicKey_fields]
  simp [spClaimCell, Node.packedClaimCells]

/-- Every layer's call passes the check's QP cell `0` first. -/
theorem slArgs_c0 (L : Sphincs.Layer) : (slArgs read pk m sig p bb L).getD 0 0 = ρh (.c 0) :=
  spLayerArgs_c0 _ L.val L.isLt

/-- The index's pieces' honest words, on any data. -/
theorem sphData_hx (D : SphData) :
    sphHonest read D p bb (.hx spK0) = word (D.idx / 2 ^ 8 * 2 ^ 40 + D.idx % 2 ^ 8) 0 ∧
    sphHonest read D p bb (.hx spK1) = word (D.idx / 2 ^ 16 * 2 ^ 40 + D.idx / 2 ^ 8 % 2 ^ 8) 0 ∧
    sphHonest read D p bb (.hx spT0) = word (D.idx / 2 ^ 8) 0 ∧
    sphHonest read D p bb (.hx spT1) = word (D.idx / 2 ^ 16) 0 ∧
    sphHonest read D p bb (.hx spH3) = word (D.idx / 2 ^ 16 / 2 ^ 8) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [word_eOfNat]; rfl)

theorem sph_hx_eq (j : ℕ) : ρh (.hx j) = word ((shData pk m sig).hx.getD j 0) 0 := by
  rw [word_eOfNat]; rfl

theorem slhT_val (L : Sphincs.Layer) : (slhT pk m sig L).val =
    (shIdx pk m sig).val / 2 ^ (8 * L.val + if L.val = 2 then 10 else 8) := rfl

theorem slhLf_val (L : Sphincs.Layer) : (slhLf pk m sig L).val =
    (shIdx pk m sig).val / 2 ^ (8 * L.val) % 2 ^ (if L.val = 2 then 10 else 8) := rfl

/-- **The arguments of layer `L`'s call carry its cells**: the QP cells of `L`, the key's cell, the
window's cell, and the window's byte is the leaf's low byte. -/
theorem sl_args (L : Sphincs.Layer) :
    SpQP ((slArgs read pk m sig p bb L).getD 0 0) ((slArgs read pk m sig p bb L).getD 1 0) pk.publicSeed L.val ∧
    (slArgs read pk m sig p bb L).getD 2 0 = word (2 ^ 40 * (slhT pk m sig L).val + (slhLf pk m sig L).val) 0 ∧
    (slArgs read pk m sig p bb L).getD 3 0 = word (2 ^ 40 * (slhT pk m sig L).val +
      2 ^ 32 * Sphincs.AddressType.tree.word) (2 ^ 8 * ((slhLf pk m sig L).val / 256)) ∧
    (slhLf pk m sig L).val % 256 = (shData pk m sig).byte (38 - L.val) := by
  have hI := sh_idx (pk := pk) (m := m) (sig := sig)
  have b35 := shByte_lt (pk := pk) (m := m) (sig := sig) 35
  have b36 := shByte_lt (pk := pk) (m := m) (sig := sig) 36
  have b37 := shByte_lt (pk := pk) (m := m) (sig := sig) 37
  have b38 := shByte_lt (pk := pk) (m := m) (sig := sig) 38
  have hi := (shIdx pk m sig).isLt
  have hq0 := sph_qp0 (read := read) (pk := pk) (m := m) (sig := sig) (p := p) (bb := bb)
  obtain ⟨x0, x1, x2, x3, x4⟩ := sphData_hx (read := read) (p := p) (bb := bb) (shData pk m sig)
  rw [show (shData pk m sig).idx = (shIdx pk m sig).val from rfl] at x0 x1 x2 x3 x4
  have hb : (shData pk m sig).byte = shByte pk m sig := rfl
  rw [slhT_val, slhLf_val, hb]
  generalize (shIdx pk m sig).val = i at hI hi x0 x1 x2 x3 x4
  simp only [Sphincs.indexBits] at hi
  obtain ⟨l, hl⟩ := L
  have hl3 : l < 3 := hl
  interval_cases l
  · rw [show slArgs read pk m sig p bb ⟨0, hl⟩ = _ from spLayerArgs_eval0 (ρ := ρh)]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨hq0, ?_, ?_, ?_⟩
    · show ρh (.hx spK0) = _
      rw [x0]
      congr 1
      norm_num
      omega
    · show (spLayerCell spT0).eval ρh = _
      rw [eval_spLayerCell (τ := i / 2 ^ 8) (by omega) x2]
      congr 1
      norm_num
    · norm_num at hI ⊢
      omega
  · rw [show slArgs read pk m sig p bb ⟨1, hl⟩ = _ from spLayerArgs_eval1 (ρ := ρh)]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := spQP_layer hq0 1
      rw [Nat.mul_one] at h
      show SpQP (ρh (.c 0)) (spC1.eval ρh) _ 1
      simpa only [spC1, Tm.eval, eval_yShl] using h
    · show ρh (.hx spK1) = _
      rw [x1]
      congr 1
      norm_num
      omega
    · show (spLayerCell spT1).eval ρh = _
      rw [eval_spLayerCell (τ := i / 2 ^ 16) (by omega) x3]
      congr 1
      norm_num
    · norm_num at hI ⊢
      omega
  · rw [show slArgs read pk m sig p bb ⟨2, hl⟩ = _ from spLayerArgs_eval2 (ρ := ρh)]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := spQP_layer hq0 2
      rw [show (2 : ℕ) ^ 16 * 2 = 2 ^ 17 by norm_num] at h
      show SpQP (ρh (.c 0)) (spC2.eval ρh) _ 2
      simpa only [spC2, Tm.eval, eval_yShl] using h
    · show ρh (.hx spT1) = _
      rw [x3]
      congr 1
      norm_num
      omega
    · show (Tm.add (nc spTreeType) (.mul (yShl 8) (.v (SphName.hx spH3)))).eval ρh = _
      rw [spTopCell_eval (w := i / 2 ^ 16 / 2 ^ 8) (by omega) x4]
      congr 1 <;> norm_num <;> omega
    · norm_num at hI ⊢
      omega

/-- **The honest data of layer `L`'s call** at `main_loop3`'s honest names. -/
theorem sl_kdA (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true)
    (L : Sphincs.Layer) :
    SpLayerKD (slhRho read pk m sig L ((slArgs read pk m sig p bb L).getD 0 0) ((slArgs read pk m sig p bb L).getD 1 0)
        ((slArgs read pk m sig p bb L).getD 2 0) ((slArgs read pk m sig p bb L).getD 3 0)
        ((slArgs read pk m sig p bb L).getD 4 0))
      pk.publicSeed L (slhT pk m sig L) (slhLf pk m sig L) ((slhLf pk m sig L).val / 256)
      (slhVin pk m sig L.val) (slhCtr sig L) (slhVals sig L) :=
  let ⟨hq, hk, hw, hb⟩ := sl_args (read := read) (pk := pk) (m := m) (sig := sig) (p := p) (bb := bb) L
  sl_kd hv hq (by rw [slArgs_c0]; exact sph_c0) hk hw hb

end Args

end
end LeanVM.Guest.B1.Sig
