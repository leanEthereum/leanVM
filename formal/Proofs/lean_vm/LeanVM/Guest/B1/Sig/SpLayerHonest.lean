/-
  LeanVM.Guest.B1.Sig.SpLayerHonest

  `sp_layer`'s commands hold at the honest words of a call.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerMeaning
public import LeanVM.Guest.B1.Sig.InterfaceP
public import LeanVM.Guest.B1.Sig.KeyStreamHonest
public import LeanVM.Guest.B1.Sig.RowHonest
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `sp_layer`, honestly

The converse of `sl_sound` (`B1/Sig/SpLayerMeaning`): the words an honest call gives `sp_layer`'s
names (`slHonest`) satisfy every command of `spLayerRef.body` (`sl_honest`), on a memory holding its
first `256` words.

An honest call's data (`SlData`) is what `Prover.sphincsLayer` reads: the parameter `P`, the index,
the layer, the layer's part of the signature and the value it signs. Its words are the digits `d i`, below `16`,
with their products and the encoding's words, each chain's values from its digit, the last where the key's stream
holds it, and the stream's blocks' states. The encoding's word spells the value whose nibbles the digits are
(`sl_enc_value`), which is what its row writes.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## An honest call's data -/

/-- **An honest call's data**, as `Prover.sphincsLayer` reads it: the parameter `P`, the index,
the layer, the layer's part of the signature and the value it signs. -/
structure SlData where
  P : List UInt8
  index : ℕ
  layer : ℕ
  sig : List UInt8
  signed : List UInt8

namespace SlData

/-- The bytes of a WOTS+C signature: the counter's, then the chains' values'. -/
abbrev wotsBytes : ℕ := 4 + Sphincs.chainCount * HashSig.valueBytes

variable (D : SlData)

/-- The layer's key's tree and leaf. -/
def tree : ℕ := (Sphincs.position D.index D.layer).1
def leaf : ℕ := (Sphincs.position D.index D.layer).2

/-- The WOTS+C signature: the counter's four bytes, then the chains' values. -/
def wots : List UInt8 := D.sig.take wotsBytes

/-- The counter's bytes. -/
def ctr : List UInt8 := D.wots.take 4

/-- The digits of what the key signs under the counter. -/
def digits : List ℕ :=
  Id.run (Sphincs.OverPermutation.digits (m := Id) keccakF1600 D.P D.layer D.tree D.leaf D.signed D.ctr)

/-- Digit `i`. -/
def d (i : ℕ) : ℕ := D.digits.getD i 0

/-- The chains' values. -/
def values : List (List UInt8) := Sphincs.OverPermutation.chunks (D.wots.drop 4) HashSig.valueBytes

/-- Chain `i`'s value after `k` steps from its digit. -/
def chainAt (i k : ℕ) : List UInt8 :=
  Id.run (Sphincs.OverPermutation.chain (m := Id) keccakF1600 D.P D.layer D.tree D.leaf i (D.values.getD i [])
    (D.d i) (D.d i + k))

/-- Chain `i`'s end, the value the key reads. -/
def endAt (i : ℕ) : List UInt8 := D.chainAt i (spSteps - D.d i)

/-- The chains' ends, as `Prover.sphincsLayer` computes them. -/
def ends : List (List UInt8) :=
  D.values.zipIdx.map fun (v, i) => Id.run (Sphincs.OverPermutation.chain (m := Id) keccakF1600 D.P D.layer D.tree
    D.leaf i v (D.digits.getD i 0) (Sphincs.chainLength - 1))

/-- The key's input: `P`, the key's address and the ends. -/
def keyInput : List UInt8 :=
  D.P ++ HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.wotsPublicKey D.leaf ++ D.ends.flatten

/-- The key the layer reaches: the truncated hash of its input. -/
def key : List UInt8 := kHash D.keyInput

end SlData

/-! ## An honest call's data, facts -/

namespace SlData

variable {D : SlData}

theorem wots_length (hsig : wotsBytes ≤ D.sig.length) : D.wots.length = wotsBytes := by
  rw [wots, List.length_take, min_eq_left hsig]

theorem ctr_length (hsig : wotsBytes ≤ D.sig.length) : D.ctr.length = 4 := by
  simp [ctr, wots_length hsig, wotsBytes]

theorem values_eq (hsig : wotsBytes ≤ D.sig.length) :
    D.values = (List.range 40).map fun i => ((D.wots.drop 4).drop (20 * i)).take 20 := by
  simp only [values, Sphincs.OverPermutation.chunks, HashSig.valueBytes, List.length_drop, wots_length hsig,
    wotsBytes, Sphincs.chainCount]

theorem value_length (hsig : wotsBytes ≤ D.sig.length) {i : ℕ} (hi : i < 40) : (D.values.getD i []).length = 20 := by
  rw [values_eq hsig, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp [wots_length hsig, wotsBytes, Sphincs.chainCount, HashSig.valueBytes]; omega

theorem digits_eq : D.digits = (List.range 40).map fun i =>
    HashSig.ofBigEndian (Id.run (Sphincs.OverPermutation.keccak (m := Id) keccakF1600 (D.P ++
      HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.encoding D.leaf ++ D.signed ++ D.ctr))) /
      2 ^ (256 - 4 * (i + 1)) % 16 := rfl

theorem d_lt (i : ℕ) : D.d i < 16 := by
  rw [d, digits_eq, List.getD_eq_getElem?_getD]
  by_cases hi : i < 40
  · rw [List.getElem?_map, List.getElem?_range hi]; exact Nat.mod_lt _ (by decide)
  · rw [List.getElem?_eq_none (by simp; omega)]; decide

theorem chainAt_walk (hP : D.P.length = 20) (hsig : wotsBytes ≤ D.sig.length) {i : ℕ} (hi : i < 40) (k : ℕ) :
    D.chainAt i k = kWalk (fun j => D.P ++ HashSig.address D.layer D.tree
      Sphincs.OverPermutation.AddressType.chain D.leaf i j) (D.d i) k (D.values.getD i []) :=
  sp_chain_kWalk hP _ _ _ _ k _ _ (value_length hsig hi)

theorem chainAt_length (hP : D.P.length = 20) (hsig : wotsBytes ≤ D.sig.length) {i : ℕ} (hi : i < 40) (k : ℕ) :
    (D.chainAt i k).length = 20 := by
  rw [chainAt_walk hP hsig hi]
  cases k with
  | zero => exact value_length hsig hi
  | succ k => rw [kWalk_succ]; exact length_kstep _ _

theorem chainAt_zero (hP : D.P.length = 20) (hsig : wotsBytes ≤ D.sig.length) {i : ℕ} (hi : i < 40) :
    D.chainAt i 0 = D.values.getD i [] := by
  rw [chainAt_walk hP hsig hi]
  rfl

theorem ends_eq (hsig : wotsBytes ≤ D.sig.length) : D.ends = (List.range 40).map D.endAt := by
  have hv : D.values = (List.range 40).map fun i => D.values.getD i [] := by
    conv_lhs => rw [values_eq hsig]
    rw [values_eq hsig]
    refine List.map_congr_left fun i hi => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (List.mem_range.mp hi)]
    rfl
  rw [ends, hv, zipIdx_map_range, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have h16 := d_lt (D := D) i
  simp only [Function.comp, chainAt, endAt, d]
  simp only [d] at h16
  rw [show Sphincs.chainLength - 1 = D.digits.getD i 0 + (spSteps - D.digits.getD i 0) by
    simp only [Sphincs.chainLength, spSteps]; omega]

theorem endAt_length (hP : D.P.length = 20) (hsig : wotsBytes ≤ D.sig.length) {i : ℕ} (hi : i < 40) :
    (D.endAt i).length = 20 :=
  chainAt_length hP hsig hi _

theorem sum_d : D.digits.sum = ∑ i ∈ Finset.range spV, D.d i := by
  rw [← list_sum_range]
  refine congrArg List.sum ?_
  conv_lhs => rw [digits_eq]
  refine List.map_congr_left fun i hi => ?_
  rw [d, digits_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (List.mem_range.mp hi)]
  rfl

end SlData

/-! ## The encoding's value -/

/-- **The encoding's word spells the value whose nibbles the digits are.** -/
theorem sl_enc_value {ρ : LName → E} {d : ℕ → ℕ}
    (henc : ∀ i, ρ (.encd i) = (encodeTerm .encd slEncConst i (d i)).eval ρ) {o : List UInt8}
    (ho : o.length = 20) (hdig : ∀ i < spV, d i = nibble o i) : ρ (.encd (spV - 1)) = valueWord o := by
  have hd : ∀ i < spV, d i < 16 := fun i hi => by
    rw [hdig i hi, nibble]; split <;> [have := (o.getD (i / 2) 0).toNat_lt; skip] <;> omega
  rw [sl_enc_bytes hd fun i _ => henc i]
  congr 1
  refine List.ext_getElem (by simp [ho]) fun j h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  rw [hdig _ (by show 2 * j < 40; omega), hdig _ (by show 2 * j + 1 < 40; omega), nibble, nibble,
    ite_eq_left (by omega), ite_eq_right (by omega), show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  apply UInt8.toNat_inj.mp
  have := (o[j]).toNat_lt
  rw [UInt8.toNat_ofNat']
  omega

/-! ## The honest words -/

/-- **The honest words of a call's names**: the call's words `args`, the digits in the exponent with
their range checks' witnesses, the key's stream (`Prover.keyStream`), each chain's values in its digit's
arm, the products, the encoding's words, the key's states and the leaf. -/
noncomputable def slHonest (rd : Reader) (D : SlData) (args : List E) : LName → E
  | .c0 => args.getD 0 0
  | .t => args.getD 1 0
  | .m => args.getD 2 0
  | .ctr => args.getD 3 0
  | .enc => ∑ j ∈ Finset.range spV, wordN (slEncConst j (D.d j))
  | .st k => (Prover.keyStream D.ends).getD k 0
  | .dig i => Prover.count (D.d i)
  | .rc i k => rcWord rd 15 (D.d i) k
  | .start i => valueWord (D.values.getD i [])
  | .cv i v u => if v = D.d i then valueWord (D.chainAt i u) else 0
  | .prod i => gen ^ ∑ j ∈ Finset.range (i + 1), D.d j
  | .encd i => ∑ j ∈ Finset.range (i + 1), wordN (slEncConst j (D.d j))
  | .state j => streamState D.keyInput (j / 13 + 1) (j % 13)
  | .leaf => valueWord D.key

/-! ## An honest call -/

/-- **An honest call's commands hold**: on a memory holding its first `256` words, with the call's words
layer `l`'s at `(tree, leaf)` under `P`, the signed value's and its counter's, the layer's signature whole
and its digits summing to the target, every command of `sp_layer` holds at the honest words. It is the
converse of `sl_sound`. -/
theorem sl_honest {rd : Reader} {D : SlData} {args : List E} (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome)
    (hsig : SlData.wotsBytes ≤ D.sig.length)
    (hw : HashWords (args.getD 0 0) (args.getD 1 0) D.P D.layer D.tree D.leaf)
    (hM : args.getD 2 0 = valueWord D.signed) (hMl : D.signed.length = 20)
    (hct : args.getD 3 0 = Prover.lowBytesWord D.ctr) (hsum : D.digits.sum = Sphincs.targetSum) :
    Cmd.SatList rd (slHonest rd D args) spLayerRef.body := by
  set ρ := slHonest rd D args with hρ
  have hP := hw.len
  have hc : HashWords (ρ .c0) (ρ .t) D.P D.layer D.tree D.leaf := hw
  have hctr := SlData.ctr_length hsig
  have hd := SlData.d_lt (D := D)
  -- the products and the encodings
  have hprod : ∀ i < spV, i ≠ 0 → ρ (.prod i) = (slProdTerm i).eval ρ := fun i hi h0 =>
    (slProdTerm_eval (d := D.d) (fun _ _ => rfl) hi fun _ => by
      show gen ^ ∑ j ∈ Finset.range _, _ = _
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]).symm
  have hencd : ∀ i, ρ (.encd i) = (encodeTerm .encd slEncConst i (D.d i)).eval ρ := fun i =>
    (encodeTerm_eval slEncConst_zero fun h0 => by
      show ∑ j ∈ Finset.range _, _ = _
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]).symm
  -- the encoding's value
  have hXlen : (D.P ++ HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.encoding D.leaf ++ D.signed ++
      D.ctr).length < 136 := by simp [hP, hMl, hctr]
  set o := kstep (D.P ++ HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.encoding D.leaf)
    (D.signed ++ D.ctr) with ho
  have hdig : ∀ i < spV, D.d i = nibble o i := by
    intro i hi
    have hn := sp_digits_nibbles (P := D.P) D.layer D.tree D.leaf (M := D.signed) (counter := D.ctr) hXlen
    have hoe : o = outputValue (keccakF1600 (xorRate zeroState (padBlock (D.P ++ HashSig.address D.layer D.tree
        Sphincs.OverPermutation.AddressType.encoding D.leaf ++ D.signed ++ D.ctr)))) := by
      simp only [ho, kstep, List.append_assoc]
    rw [SlData.d, SlData.digits, hn, ← hoe, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show i < Sphincs.chainCount from hi)]
    rfl
  have henc : ρ .enc = valueWord o := sl_enc_value (ρ := ρ) (d := D.d) hencd (length_kstep _ _) hdig
  -- the stream
  have hends := D.ends_eq hsig
  have hst : ∀ k, ((lv (.st k) : Tm LName).eval ρ) = (Prover.keyStream D.ends).getD k 0 := fun _ => rfl
  have hel : ∀ v ∈ D.ends, v.length = 20 := by
    rw [hends]
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact D.endAt_length hP hsig (List.mem_range.mp hi)
  have hel40 : D.ends.length = 40 := by rw [hends]; simp
  -- the chains
  have hchain : ∀ i < spV, Cmd.SatList rd ρ (slChain i (D.d i)) := by
    intro i hi
    have hi40 : i < 40 := hi
    refine wotsChain_complete
      (pre := fun j => D.P ++ HashSig.address D.layer D.tree Sphincs.OverPermutation.AddressType.chain D.leaf i j)
      (fun j => hc.row_chain (by omega) j) (SlData.value_length hsig hi40) (fun k => ?_) ?_
    · rw [← D.chainAt_walk hP hsig hi40]
      rcases k with _ | k
      · rw [D.chainAt_zero hP hsig hi40]
        rfl
      · exact ite_eq_left rfl
    · refine (streamCells_hinted hel hst (hel40.symm ▸ hi40)).trans ?_
      simp only [hends, List.getElem_map, List.getElem_range]
      rw [SlData.endAt, D.chainAt_walk hP hsig hi40]
  -- the body
  simp only [spLayerRef, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the encoding's row
    obtain ⟨hy, hyv⟩ := sl_counter (lowBytesWord_lt hctr.le)
    rw [spCounterBytes_low hctr] at hyv
    have hyc : (Tm.add (lv .ctr) (kn (2 ^ 32)) : Tm LName).eval ρ = Prover.lowBytesWord D.ctr + word (2 ^ 32) 0 :=
      congrArg (· + _) hct
    have hx : (lv .m : Tm LName).eval ρ = valueWord D.signed := hM
    obtain ⟨hth, hpre⟩ := sl_rowE hc
    refine (thEnc_iff hctr (by rw [hyc]; exact hyv)).mpr
      ⟨hth, ⟨hx ▸ wordHolds_valueWord hMl, by rw [hyc]; exact hy⟩, ?_⟩
    rw [hx, wordValue_valueWord hMl]
    exact henc.trans (by rw [ho, ← hpre]; rfl)
  · -- the digits' range checks and their products
    rw [slRanges, Cmd.satList_unroll]
    refine fun i _ hi => ⟨range_honest hm (hd i) (by decide) rfl rfl rfl rfl, ?_⟩
    split
    · trivial
    · exact ⟨hprod i hi ‹_›, trivial⟩
  · show gen ^ ∑ j ∈ Finset.range spV, D.d j = spTargetW
    rw [spTargetW_eq, ← D.sum_d, hsum]
  · -- the dispatches
    rw [slDigits, Cmd.satList_append, Cmd.satList_unroll]
    refine ⟨fun i _ hi => ⟨match_honest (a := D.d i) (by simpa using hd i) rfl ?_, trivial⟩, rfl, trivial⟩
    rw [List.getElem_map, List.getElem_range, slDigit, Cmd.satList_append]
    exact ⟨hchain i hi, hencd i, trivial⟩
  · exact streamHash_hinted streamOk_40 hel40 hel (sl_rowPk hc) hst (fun _ => rfl) rfl

end
end LeanVM.Guest.B1.Sig
