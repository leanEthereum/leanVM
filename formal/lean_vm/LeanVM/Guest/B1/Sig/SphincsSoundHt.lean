/-
  LeanVM.Guest.B1.Sig.SphincsSoundHt

  A hypertree layer of `verify_sig_lean_sphincs` (`sp_layer`, `lean_ethereum.py`) against EthLib's
  leanSPHINCS: its counter and encoding, the call of `sp_wots` and the path reach EthLib's layer
  root (`LayerReaches`, EthLib's `layerRoot`).
-/

module

public import LeanVM.Guest.B1.Sig.SphincsSoundWots
public import LeanVM.Guest.B1.Sig.SphincsSoundPath
public import LeanVM.Guest.B1.Sig.SphincsSoundBlocks
public import LeanVM.Guest.B1.Sig.SphincsSoundDigest
public import LeanVM.Guest.B1.Sig.SphincsBridge
public import LeanVM.Guest.B1.Sig.SphincsBridgeCells
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sig_lean_sphincs»
public import LeanVM.Guest.Data.NameStrings

open EthLib.Cryptography.Hash.Keccak (keccak256ToLanes)

/-!
# A layer, sound

Layer `l` at `sLayerBase l`:

* `sLayerPre_sound`: the counter read is a number `N < 2^32` (`sFromMarks_sound`), `enc_at = a1 +
  WOTS_ENC` the encoding's address cell (`adrsCell1_add_type`), and the encoding `KECCAK` of 68
  bytes `encDigestCell` of the message and the counter's cell (the guest reads `BE_32(c)` lowest
  byte first, so its counter is `c`'s byte reversal);
* `sLayerPath_sound`, `sPathSib_eq`, `sPathPos_layer`: the path, its siblings at `sPathKid l j`
  (`SphincsSig`'s positions);
* `layer_sound`: the layer reaches EthLib's root (`layerRoot_run`, `otsLeaf_cellsS`,
  `fold_cellsS`), the signature `sLayerOf σ V l`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat kToNat)
open EthLib.Cryptography.Sphincs (Layer OtsKey)

@[expose] public section

/-! ## The counter's bytes -/

/-- A 32-bit word's bytes reversed, digit by digit. -/
theorem beWordAt_zero_digits {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256)
    (hd : d < 256) :
    beWordAt 0 (a + 256 * b + 65536 * c + 16777216 * d) = d + 256 * c + 65536 * b + 16777216 * a := by
  simp only [beWordAt, Nat.mul_zero, pow_zero, one_mul, Nat.reducePow]
  omega

/-- A 32-bit word's bytes reversed twice. -/
theorem beWordAt_zero_beWordAt_zero {N : Nat} (h : N < 2 ^ 32) : beWordAt 0 (beWordAt 0 N) = N := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ : ∃ a b c d, a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 256 ∧
      N = a + 256 * b + 65536 * c + 16777216 * d :=
    ⟨N % 256, N / 256 % 256, N / 65536 % 256, N / 16777216, by omega, by omega, by omega, by omega,
      by omega⟩
  rw [beWordAt_zero_digits ha hb hc hd, beWordAt_zero_digits hd hc hb ha]

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## The layer's counter and encoding -/

/-- **A layer before its call, over cells**: the counter read is a number `N < 2^32` at
`sCtrOf l`, `enc_at` is `a1 + WOTS_ENC`, and the encoding digest at `sEncOf l` is the hash of the 68
bytes of `[P, a0, enc_at, signed, counter]`. -/
theorem sLayerPre_cells {κ : Nat} (hκ : κ ≤ 32) {L : MemoryImage κ}
    (hbb : ByteBits L.read (σ (.n (val% «verify_sig_lean_sphincs» "byte_bits")))) (hp : PadOK σ sPad) {l : Nat} {a0 a1 signed : V}
    (h : AtomsHold L.read σ (sLayerPre l a0 a1 signed)) :
    ∃ N < 2 ^ 32, σ (sCtrOf l) = eOfNat N ∧
      σ (sEncOf l) = (digestHalves (keccak256ToLanes ⟨((cellsBytes [σ sPP, a0Val σ a0 (sAcOf l),
        σ a1 + lit (7 * 2 ^ 24), σ signed, eOfNat N]).take 68).toArray⟩)).1 := by
  have hC : AtomsHold L.read σ (sLayerCtr l).1 := h.left.left.left.left.right
  obtain ⟨N, hN, hlt⟩ := sFromMarks_sound hκ hbb (b := sLayerBase l) (n := 4) (x := sLayerBase l + 4)
    (by norm_num) (by norm_num) hC
  have hlt' : N < 2 ^ 32 := by simpa using hlt
  have hctr : σ (sLayerCtr l).2.2 = eOfNat N := hN
  refine ⟨N, hlt', by rw [← (sLayerCtr_out l).1]; exact hctr, ?_⟩
  have hA : AtomsHold L.read σ [cst (sLayerCtr l).2.1 (lit (7 * 2 ^ 24)),
      addS (.n ((sLayerCtr l).2.1 + 1)) a1 (.n (sLayerCtr l).2.1)] := h.left.left.left.right
  have c0 : σ (.n (sLayerCtr l).2.1) = lit (7 * 2 ^ 24) := hA.atom (a := .const _ _) (by simp [cst])
  have c1 : σ (.n ((sLayerCtr l).2.1 + 1)) = σ a1 + σ (.n (sLayerCtr l).2.1) :=
    hA.atom (a := .add _ _ _) (by simp [addS])
  have ha := a0Pre_sound (a0 := a0) h.left.left.right
  have hK : AtomsHold L.read σ (sLayerK l a0 signed).1 := h.left.right
  have hrev : eOfNat N = eOfNat (beWordAt 0 (beWordAt 0 N)) := by
    rw [beWordAt_zero_beWordAt_zero hlt']
  have hz := cellsBytes_counterCell_zero [σ sPP, σ (a0Cell a0 (sAcOf l) ((sLayerCtr l).2.1 + 2)),
    σ (.n ((sLayerCtr l).2.1 + 1)), σ signed] (beWordAt 0 N)
  rw [← hrev] at hz
  have k := kMsg_sound (cells := [.cell sPP, .cell (a0Cell a0 (sAcOf l) ((sLayerCtr l).2.1 + 2)),
      .cell (.n ((sLayerCtr l).2.1 + 1)), .cell signed, .cell (sLayerCtr l).2.2]) (len := 68)
    (tailRun := false) (out := none) hp
    (fun h => absurd h (by simp)) hK (by simp) (fun j hj => by
      simp only [List.map_cons, List.map_nil, KC.val, hctr]
      exact hz j (by simpa using hj))
  have e : sEncOf l = .n (sLayerK l a0 signed).2.2 := by rw [(sLayerK_out l a0 signed).1]; rfl
  have k1 := k
  simp only [List.map_cons, List.map_nil, KC.val, hctr, c1, c0, ha] at k1
  rw [e]
  exact k1

/-- The call's `A0` holds the layer's `A0`. -/
theorem sLayerPre_a0 {rd : Reader} {l : Nat} (hl : l < 3) {a1 signed : V}
    (h : AtomsHold rd σ (sLayerPre l (sA0Of l) a1 signed)) :
    σ (sA0Of l) = a0Val σ (sA0Of l) (sAcOf l) := by
  have := a0Pre_sound (a0 := sA0Of l) h.right
  rwa [sLayerCall_a0 hl] at this

/-- **A layer before its call, sound**: the counter read is a number `N < 2^32` at `sCtrOf l`, and
the encoding digest at `sEncOf l` is `encDigestCell` of the message `signed` and the counter's cell
`N`, at the one-time key whose address cells are `a0`, `a1`. -/
theorem sLayerPre_sound {κ : Nat} (hκ : κ ≤ 32) {L : MemoryImage κ}
    (hbb : ByteBits L.read (σ (.n (val% «verify_sig_lean_sphincs» "byte_bits")))) (hp : PadOK σ sPad) {l : Nat} {a0 a1 signed : V}
    (h : AtomsHold L.read σ (sLayerPre l a0 a1 signed)) {tree leaf : Nat}
    (ha0 : a0Val σ a0 (sAcOf l) = adrsCell0 l tree) (ha1 : σ a1 = adrsCell1 0 leaf 0 0) :
    ∃ N < 2 ^ 32, σ (sCtrOf l) = eOfNat N ∧
      σ (sEncOf l) = encDigestCell (σ sPP) (adrsCell0 l tree) (adrsCell1 7 leaf 0 0) (σ signed)
        (eOfNat N) := by
  obtain ⟨N, hN, hctr, hE⟩ := sLayerPre_cells hκ hbb hp h
  refine ⟨N, hN, hctr, ?_⟩
  have hEA : σ a1 + lit (7 * 2 ^ 24) = adrsCell1 7 leaf 0 0 := by
    rw [ha1, lit_of_lt (by norm_num)]
    exact adrsCell1_add_type (by norm_num)
  rw [hE, hEA, ha0]
  rfl

/-! ## The layer's path -/

/-- Where `sPath … m z x` hints its level `j`'s children. -/
def sPathPos (ac : Option E) : Nat → Nat → Nat → Nat → Nat
  | 0, _, x, _ => x
  | m + 1, z, x, j => if j = z then x else sPathPos ac m (z + 1) (x + pathWidth ac m) j

/-- `sPathSib`'s siblings, at `sPathPos`. -/
theorem sPathSib_eq (bit : Nat → V) (off : Nat) (ac : Option E) :
    ∀ (m z x j : Nat), z ≤ j → j < z + m →
      sPathSib σ bit off ac m z x j = siblingOf σ (bit (off + j)) (sPathPos ac m z x j)
  | 0, _, _, _, _, h => absurd h (by omega)
  | m + 1, z, x, j, h1, h2 => by
      by_cases hj : j = z
      · subst hj; simp [sPathSib, sPathPos]
      · simp only [sPathSib, sPathPos, hj, ↓reduceIte]
        exact sPathSib_eq bit off ac m (z + 1) (x + pathWidth ac m) j (by omega) (by omega)

/-- The layers' siblings at `SphincsSig`'s positions. -/
theorem sPathPos_layer : ∀ l < 3, ∀ j < sHeightOf l,
    sPathPos (sAcOf l) (sHeightOf l) 0 (sLayerBase l + 48 + 2 * a0W (sAcOf l)) j = sPathKid l j := by
  decide +kernel

/-- **A layer's path, sound**: the bits of the layer's leaf `layerLeafN T l` and its shifts as the
digest block gives them, the root is `pFold` of `pNodeE` from the leaf `sp_wots` returns. -/
theorem sLayerPath_sound (hp : PadOK σ sPad) {T : Nat} (hD : DigestAt σ T) {l : Nat} (hl : l < 3)
    {a0 signed : V} (h : AtomsHold rd σ (sLayerPath l a0 signed).1) :
    σ (sLayerPath l a0 signed).2.2 = pFold (pNodeE (σ sPP) (a0Val σ a0 (sAcOf l)) (layerLeafN T l)
      (sPathSib σ sLeafBit (sOffOf l) (sAcOf l) (sHeightOf l) 0
        ((sLayerK l a0 signed).2.1 + a0W (sAcOf l) + 1)))
        (sHeightOf l) (σ (.n ((sLayerK l a0 signed).2.1 + a0W (sAcOf l)))) := by
  have hlen : sLeafLen l ≤ 10 := sLeafLen_le.2
  have hb := sPath_sound (rd := rd) (σ := σ) (pad := sPad) (pp := sPP) (a0 := a0) (ac := sAcOf l)
    (bit := sLeafBit) (val := sLVal) (off := sOffOf l) (e := layerLeafN T l) (height := sHeightOf l) hp
    (by unfold sHeightOf; omega) (layerLeafN_lt T l)
    (fun z hz => by
      have hb26 : sLeafOff l + z < 26 := by
        unfold sHeightOf at hz; unfold sLeafOff; unfold sLeafLen at hz; split_ifs at hz <;> omega
      rw [sOffOf, hD.leafBit hb26, testBit_layerLeafN]
      simp only [show z < sLeafLen l from hz, decide_true, Bool.true_and]
      rfl)
    (fun z hz => hD.2.2.2.1 l hl z hz)
    (sHeightOf l) 0 (.n ((sLayerK l a0 signed).2.1 + a0W (sAcOf l)))
    ((sLayerK l a0 signed).2.1 + a0W (sAcOf l) + 1) (by omega) h
  rw [← nIter_zero]
  exact hb

/-! ## A layer -/

theorem ofIndex_layer (l : Layer) (idx : Nat) : (OtsKey.ofIndex l idx).layer = l := rfl

theorem height_eq_sHeightOf (l : Layer) : l.height = sHeightOf l.toNat := by
  cases l <;> rfl

/-- **A layer, sound**: under a call relation that unfolds at `V`, its counter and encoding, its
call of `sp_wots` at the key `K_l(idx)`'s address cells (`a0 = sA0Of l`, `a1 = sA1Of l`) and its
path reach, from the message `signed`, the root the path computes, with the layer's signature
`sLayerOf σ Vm l`, when the digest `T` gives the leaf. -/
theorem layer_sound {P : Program} [Finds P fn_idx% «sp_wots» Fn.«sp_wots».core] {κ : Nat} (hκ : κ ≤ 32)
    {L : MemoryImage κ} {Vm : FrameMap} (hV : UnfoldsVP P L.read C Vm) (hbb : ByteBits L.read (σ (.n 1))) (hp : PadOK σ sPad) {T : Nat}
    (hD : DigestAt σ T) (l : Layer) {signed : V}
    (hpre : AtomsHold L.read σ (sLayerPre l.toNat (sA0Of l.toNat) (sA1Of l.toNat) signed))
    (hcall : C fn_idx% «sp_wots» ([sPP, sA0Of l.toNat, sA1Of l.toNat,
      .n (sLayerK l.toNat (sA0Of l.toNat) signed).2.2].map σ)
      ([.n ((sLayerK l.toNat (sA0Of l.toNat) signed).2.1 + a0W (sAcOf l.toNat))].map σ))
    (hpath : AtomsHold L.read σ (sLayerPath l.toNat (sA0Of l.toNat) signed).1) {idx : Nat}
    (ha0 : a0Val σ (sA0Of l.toNat) (sAcOf l.toNat) = adrsCell0 l.toNat (OtsKey.ofIndex l idx).tree)
    (ha1 : σ (sA1Of l.toNat) = adrsCell1 0 (OtsKey.ofIndex l idx).leaf 0 0)
    (hleaf : (OtsKey.ofIndex l idx).leaf = layerLeafN T l.toNat) :
    LayerReaches (sd (σ sPP)) idx l (sLayerOf σ Vm l) (sd (σ signed))
      (sd (σ (sLayerPath l.toNat (sA0Of l.toNat) signed).2.2)) := by
  have hl3 := EthLib.Cryptography.Sphincs.Layer.toNat_lt l
  obtain ⟨N, hN, hctr, henc⟩ := sLayerPre_sound hκ hbb hp hpre ha0 ha1
  have ha0' : σ (sA0Of l.toNat) = adrsCell0 l.toNat (OtsKey.ofIndex l idx).tree :=
    (sLayerPre_a0 hl3 hpre).trans ha0
  have eK := sLayerK_out l.toNat (sA0Of l.toNat) signed
  have eL : sLeafOf l.toNat = .n ((sLayerK l.toNat (sA0Of l.toNat) signed).2.1 +
      a0W (sAcOf l.toNat)) := by
    rw [eK.2, sLeafOf, show sLayerBase l.toNat + 47 + a0W (sAcOf l.toNat) + a0W (sAcOf l.toNat) =
      sLayerBase l.toNat + 47 + 2 * a0W (sAcOf l.toNat) by omega]
  have eE : sEncOf l.toNat = .n (sLayerK l.toNat (sA0Of l.toNat) signed).2.2 := by rw [eK.1]; rfl
  simp only [List.map_cons, List.map_nil] at hcall
  obtain ⟨hv, hw⟩ := wots_call_sound hV hcall (OtsKey.ofIndex l idx) (by rw [ha0', ha1]; rfl)
  have hc : (sLayerOf σ Vm l).counter = UInt32.ofNat (beWordAt 0 N) := by
    simp only [sLayerOf, hctr, cellNat_eOfNat (show N < 2 ^ 64 by omega)]
  have hcN : eOfNat (beWordAt 0 (UInt32.ofNat (beWordAt 0 N)).toNat) = eOfNat N := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (beWordAt_zero_lt N), beWordAt_zero_beWordAt_zero hN]
  have hvals : (sLayerOf σ Vm l).chainValues =
      sChainValuesOf (Vm fn_idx% «sp_wots» [σ sPP, σ (sA0Of l.toNat), σ (sA1Of l.toNat),
        σ (.n (sLayerK l.toNat (sA0Of l.toNat) signed).2.2)]
        [σ (.n ((sLayerK l.toNat (sA0Of l.toNat) signed).2.1 + a0W (sAcOf l.toNat)))]) := by
    rw [← eL, eK.1]
    rfl
  have hpth := sLayerPath_sound (rd := L.read) hp hD hl3 hpath
  unfold LayerReaches
  rw [EthLib.Cryptography.Sphincs.layerRoot_run, otsLeaf_cellsS, ofIndex_layer, hc, hcN, ← henc,
    eE]
  simp only [hv, ↓reduceIte, Option.map_some]
  rw [hvals, ← hw]
  refine congrArg some ?_
  have he : (OtsKey.ofIndex l idx).leaf < 2 ^ 10 := by
    have h1 := EthLib.Cryptography.Sphincs.OtsKey.ofIndex_leaf_lt l idx
    have h2 := EthLib.Cryptography.Sphincs.Layer.height_le l
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
  have hh := height_eq_sHeightOf l
  rw [show (sLayerOf σ Vm l).path = Vector.ofFn fun j : Fin l.height =>
      sd (siblingOf σ (sLeafBit (sOffOf l.toNat + j.val)) (sPathKid l.toNat j.val)) from rfl,
    fold_cellsS _ _ _ _ he fun j => siblingOf σ (sLeafBit (sOffOf l.toNat + j)) (sPathKid l.toNat j),
    hpth, ha0, ← hleaf, hh]
  refine congrArg sd ?_
  refine pFold_congr_lt _ _ _ _ fun j hj => funext fun v => ?_
  rw [pNodeE, pNodeE, sPathSib_eq sLeafBit _ _ _ 0 _ j (by omega) (by omega), eK.2,
    show sLayerBase l.toNat + 47 + a0W (sAcOf l.toNat) + a0W (sAcOf l.toNat) + 1 =
      sLayerBase l.toNat + 48 + 2 * a0W (sAcOf l.toNat) by omega,
    sPathPos_layer l.toNat hl3 j hj]

end
end LeanVM.Guest.B1.Sig
