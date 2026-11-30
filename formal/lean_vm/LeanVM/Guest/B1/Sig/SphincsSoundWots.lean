/-
  LeanVM.Guest.B1.Sig.SphincsSoundWots

  `sp_wots` (`lean_ethereum.py`) against EthLib's leanSPHINCS: whenever its body holds, at a
  one-time key's address cells, the encoding digest is a codeword and its leaf is `wotsLeafOf` of
  the chain values its frame hints.
-/

module

public import LeanVM.Guest.B1.Sig.SpWotsSound
public import LeanVM.Guest.B1.Sig.SphincsHash
public import LeanVM.Guest.B1.Sig.SphincsCompleteSpec
public import LeanVM.Guest.B1.Sig.SphincsSig
public import EthLib.Cryptography.Proofs.Sphincs.Encoding
public import EthLib.Cryptography.Proofs.Sphincs.Ots
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«sp_wots»
public import LeanVM.Guest.Data.NameStrings

/-!
# `sp_wots` against EthLib

`sp_wots_sound_cells` (over cells) gives the leaf as `spLeafCell` of the digits `spDigitR σ` and
the starts `spStartR σ`, the encoding digest the `XOR` of the digits' fields (`spX`). Here:

* `ofLE_sd`, `digits_spX`: EthLib's `digits` of that cell are the digits (`spX_digit`), so it is
  a codeword (`codeword_spX`);
* `chainStep_cellsS`, `chain_cellsS`: a chain step at a key's address is `spStepCell`
  (`adrsCell1_add_step`), a walk `chainT`;
* `wotsLeafOf_cells`: the leaf of the chain values is `spLeafCell`'s (`adrsCell1_add_type`:
  `a1 + SP_WOTS_PK`);
* `sChainValuesOf_eq`: `SphincsSig`'s chain values are the values at `spStartR σ`;
* `sp_wots_sound_stmt`, `wots_call_sound`: the body, and a call under a call relation that unfolds at
  a frame map.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier
open EthLib.Cryptography.Sphincs (OtsKey digits chain chainStep otsLeafHash chainEnd)
open EthLib.Cryptography.Sphincs.Constants (V CHAIN_LENGTH TARGET_SUM)

@[expose] public section

/-! ## The digits -/

/-- A cell's value. -/
theorem cellVal_eOfNat128 {X : Nat} (hX : X < 2 ^ 128) : cellVal (eOfNat128 X) = BitVec.ofNat 128 X :=
  BitVec.eq_of_toNat_eq (by rw [toNat_cellVal, cellNat_eOfNat128 hX, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hX])

/-- A cell's bytes read little endian are its number. -/
theorem ofLE_sd (x : E) : EthLib.Base.ByteOrder.ofLE (sd x) = cellNat x := by
  rw [EthLib.Base.ByteOrder.ofLE_eq_foldr, toList_sd, cellBytes_eq_leBytes]
  show leNat (leBytes (cellNat x) 16) = _
  rw [leNat_leBytes, Nat.mod_eq_of_lt (by have := cellNat_lt x; norm_num at this ⊢; omega)]

/-- **EthLib's digits of the encoding cell are the digits.** -/
theorem digits_spX {d : Nat → Nat} (hd : ∀ j, d j < 4) (i : Fin V) :
    ((digits (sd (eOfNat128 (spX d 64))))[i]).val = d i.val := by
  have hi : i.val < 64 := i.isLt
  have hX := spX_lt hd (m := 64) le_rfl
  rw [Fin.getElem_fin, EthLib.Cryptography.Sphincs.digits_getElem_val_ofLE, ofLE_sd,
    cellNat_eOfNat128 hX, ← spX_digit hd hi]
  congr 3
  unfold spDigitPos
  have : i.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
  omega

/-- **Digits of sum `128` are a codeword.** -/
theorem codeword_spX {d : Nat → Nat} (hd : ∀ j, d j < 4) (hs : ∑ i ∈ Finset.range 64, d i = 128) :
    CodewordDigest (sd (eOfNat128 (spX d 64))) := by
  unfold CodewordDigest
  rw [EthLib.Cryptography.Sphincs.digitSum_eq_sum]
  simp only [digits_spX hd]
  exact (Fin.sum_univ_eq_sum_range d 64).trans hs

/-! ## The chains -/

/-- **A chain step over cells**: at the key's address cells, step `mu` of chain `i` is
`spStepCell`'s. -/
theorem chainStep_cellsS (pp y : E) (key : OtsKey) (i : Fin V) (mu : Fin (CHAIN_LENGTH - 1)) :
    (chainStep sH (sd pp) key i mu (sd y)).run =
      sd (spStepCell pp (adrsCell0 key.layer.toNat key.tree) (adrsCell1 0 key.leaf 0 0) i.val
        mu.val y) := by
  have hi : i.val < 256 := lt_of_lt_of_le i.isLt (by decide)
  have hm : mu.val < 256 := lt_of_lt_of_le mu.isLt (by decide)
  rw [spStepCell, spStepC, adrsCell1_add_step hi hm]
  exact thS_cells (toList_keyAdrs_cells .wotsHash key i.val mu.val) (data_sd y)

/-- **A chain walked over cells** is `chainT` of `spStepCell`. -/
theorem chain_cellsS (pp : E) (key : OtsKey) (i : Fin V) :
    ∀ (n start : Nat) (h : start + n < CHAIN_LENGTH) (y : E),
      (chain sH (sd pp) key i start n h (sd y)).run =
        sd (chainT (spStepCell pp (adrsCell0 key.layer.toNat key.tree) (adrsCell1 0 key.leaf 0 0))
          i.val n start y)
  | 0, _, _, _ => rfl
  | n + 1, start, h, y => by
      rw [EthLib.Cryptography.Sphincs.chain_succ_run h, chainStep_cellsS]
      exact chain_cellsS pp key i n (start + 1) (by omega) _

/-- **The leaf over cells**: at the key's address cells, the leaf the values `sd (starts i)`
recover at the digits `d` of `enc` is `spLeafCell`'s. -/
theorem wotsLeafOf_cells (pp : E) (key : OtsKey) (enc : EthLib.Cryptography.Sphincs.Digest)
    (d : Nat → Nat) (starts : Nat → E) (hd : ∀ i : Fin V, ((digits enc)[i]).val = d i.val) :
    wotsLeafOf (sd pp) key enc (Vector.ofFn fun i => sd (starts i.val)) =
      sd (spLeafCell pp (adrsCell0 key.layer.toNat key.tree) (adrsCell1 0 key.leaf 0 0) d
        starts) := by
  have hv : Vector.ofFn (chainEnd sF (sd pp) key (digits enc)
      (Vector.ofFn fun i => sd (starts i.val))) =
      Vector.ofFn fun i : Fin V => sd (chainT (spStepCell pp (adrsCell0 key.layer.toNat key.tree)
        (adrsCell1 0 key.leaf 0 0)) i.val (3 - d i.val) (d i.val) (starts i.val)) := by
    refine congrArg Vector.ofFn (funext fun i => ?_)
    have h4 := ((digits enc)[i]).isLt
    have hdi := hd i
    simp only [CHAIN_LENGTH] at h4
    rw [EthLib.Cryptography.Sphincs.chainEnd_eq_chain (k := 3 - d i.val)
      (by simp only [CHAIN_LENGTH]; omega)]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn] at hdi ⊢
    rw [chain_cellsS, hdi]
  show (otsLeafHash sH (sd pp) key (Vector.ofFn (chainEnd sF (sd pp) key (digits enc)
    (Vector.ofFn fun i => sd (starts i.val))))).run = _
  rw [hv]
  refine (thS_cells (toList_keyAdrs_cells .wotsPk key 0 0) (data_packDigests _)).trans ?_
  rw [spLeafCell]
  have hpk : adrsCell1 0 key.leaf 0 0 + spPkC = adrsCell1 1 key.leaf 0 0 := by
    rw [show spPkC = word (1 * 2 ^ 24) 0 by rw [one_mul]; rfl]
    exact adrsCell1_add_type (by norm_num)
  rw [hpk, ofFn_val_eq V (fun j => chainT (spStepCell pp (adrsCell0 key.layer.toNat key.tree)
    (adrsCell1 0 key.leaf 0 0)) j (3 - d j) (d j) (starts j))]
  rfl

/-! ## `sp_wots`, against EthLib -/

/-- `SphincsSig`'s chain values are the values at the starts. -/
theorem sChainValuesOf_eq (σ : Val) :
    sChainValuesOf σ = Vector.ofFn fun i => sd (σ (spStartR σ i.val)) :=
  rfl

variable {C : CallRel} {rd : Reader}

/-- **`sp_wots`'s body, against EthLib**: it returns one word, and at a one-time key's address
cells the digest is a codeword and the word is the leaf the chain values `sChainValuesOf σ`
recover. -/
theorem sp_wots_sound_stmt {σ : Val} {rets : List E}
    (h : Stmt.HoldsList C rd σ (Fn.«sp_wots».core).body False (fun rs => rs = rets)) :
    ∃ leaf, rets = [leaf] ∧ ∀ key : OtsKey,
      (σ (.n (val% «sp_wots» "a0")), σ (.n (val% «sp_wots» "a1"))) =
          keyAdrsCells key.layer.toNat key.tree key.leaf →
        CodewordDigest (sd (σ (.n (val% «sp_wots» "encoding")))) ∧
        sd leaf = wotsLeafOf (sd (σ (.n (val% «sp_wots» "pp")))) key
          (sd (σ (.n (val% «sp_wots» "encoding")))) (sChainValuesOf σ) := by
  obtain ⟨leaf, hr, hd, hs, h3, hl⟩ := sp_wots_sound_cells h
  refine ⟨leaf, hr, fun key hk => ⟨?_, ?_⟩⟩
  · rw [h3]; exact codeword_spX hd hs
  · simp only [keyAdrsCells, adrsWotsHash, Prod.mk.injEq] at hk
    rw [hl, hk.1, hk.2, sChainValuesOf_eq, h3,
      wotsLeafOf_cells _ key _ (spDigitR σ) (fun i => σ (spStartR σ i)) (digits_spX hd)]

/-- **A call of `sp_wots`** under a call relation that unfolds at `V`: at a one-time key's address
cells, the encoding is a codeword and the leaf is the one the chain values of its frame
recover. -/
theorem wots_call_sound {P : Program} [Finds P fn_idx% «sp_wots» Fn.«sp_wots».core] {V : FrameMap}
    (hV : UnfoldsVP P rd C V) {pp a0 a1 enc leaf : E}
    (hc : C fn_idx% «sp_wots» [pp, a0, a1, enc] [leaf]) :
    ∀ key : OtsKey, (a0, a1) = keyAdrsCells key.layer.toNat key.tree key.leaf →
      CodewordDigest (sd enc) ∧
        sd leaf = wotsLeafOf (sd pp) key (sd enc)
          (sChainValuesOf (V fn_idx% «sp_wots» [pp, a0, a1, enc] [leaf])) := by
  obtain ⟨fn, hf, hp, hb⟩ := hV _ _ _ hc
  rw [Finds.find (P := P) (f := fn_idx% «sp_wots») (fn := Fn.«sp_wots».core)] at hf
  cases hf
  rw [sp_wots_params] at hp
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
  obtain ⟨h0, h1, h2, h3⟩ := hp
  obtain ⟨l, hl, hw⟩ := sp_wots_sound_stmt hb
  simp only [List.cons.injEq, and_true] at hl
  intro key hk
  have := hw key (by rw [h1, h2]; exact hk)
  rw [h0, h3, ← hl] at this
  exact this

end
end LeanVM.Guest.B1.Sig
