/-
  LeanVM.Guest.B1.Sig.SphincsFors

  `verify_lean_sphincs`'s FORS trees and FORS key, read off its commands.
-/

module

public import LeanVM.Guest.B1.Sig.KeyStream
public import LeanVM.Guest.B1.Sig.ChainRows
public import LeanVM.Guest.B1.Sig.SpDigestBits
public import LeanVM.Guest.B1.Sig.SpRows
public import LeanVM.Guest.B1.Sig.SpTop
public import LeanVM.Guest.B1.Sig.SpVerifyParts
public import LeanVM.Guest.B1.Sig.SphincsVerify
public import LeanVM.Guest.B1.Sig.Codeword
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The FORS trees and the FORS key

The FORS rows' words `0` and `1` are the hashes' (`spC0`) and the bottom key pair's (`spTk 0`) with the
type of the trees or of the key (`SpCells`), so a row's prefix is `P ‖ ADRS`.

FORS tree `ch`'s rows (`sp_fors_tree`): the low arm's leaf over the hinted secret and its nodes `1`
to `5`, their address words the arm's constant plus `fq[z]`, which the high arm pins; the high arm's
nodes `6` to `10`, the top one writing the root into the key's stream. With the leaf index
`s = 32 hb + b` of the two arms, node `z` is `Sphincs.OverPermutation.forsNode` of the node below and the
sibling in the order of bit `z - 1` of `s` (`spf_low_arm`, `spf_high_arm`), so the climb from the leaf
reaches the root.

The FORS key's rows are the shared `stream_hash` over the roots (`streamHash_sound`): the word the bottom
layer signs is the key's truncated hash, `Sphincs.OverPermutation.forsPublicKeyFromSignature` of the
signature's FORS part `spForsBytes` at the leaf indices the arms spell (`sp_fors_sound`,
`sp_fors_sound_ref`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## The words read -/

theorem spForsType_eq : spForsType = Sphincs.OverPermutation.AddressType.forsTree * 2 ^ 104 := by
  simp only [spForsType, Sphincs.OverPermutation.AddressType.forsTree]
  decide +kernel

theorem spRootsType_eq : spRootsType = Sphincs.OverPermutation.AddressType.forsRoots * 2 ^ 104 := by
  simp only [spRootsType, Sphincs.OverPermutation.AddressType.forsRoots]
  decide +kernel

/-- The FORS rows' words `0` and `1`: the bottom key pair's, before the type. -/
abbrev SpForsCells (ρ : SphName → E) (P : List UInt8) (tree leaf : ℕ) : Prop :=
  SpCells (spC0.eval ρ) ((spTk 0).eval ρ) P 0 tree leaf

/-- The prefix of FORS node `z` of tree `ch` at the leaf index `s`. -/
def spfPre (P : List UInt8) (tree leaf ch s z : ℕ) : List UInt8 :=
  P ++ HashSig.address 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf z
    (ch * 2 ^ (Sphincs.forsTreeHeight - z) + s / 2 ^ z)

/-- **A FORS row's prefix**, at the address words of node `z`. -/
theorem spf_pre {P : List UInt8} {tree leaf ch s z : ℕ} (hA : SpForsCells ρ P tree leaf) (hz : z < 256) {a : E}
    (ha : a = wordN (adrsW z (ch * 2 ^ (10 - z) + s / 2 ^ z))) :
    thPre (spC0.eval ρ) (spTf.eval ρ) a = spfPre P tree leaf ch s z := by
  rw [ha, show spTf.eval ρ = (spTk 0).eval ρ + wordN spForsType from rfl, spForsType_eq, hA.pre (by decide) hz]
  rfl

/-- **A low node's place**: the arm's `ch 2^(10 - z) + b >> z` and the pin's `hb 2^(5 - z)` are the place at
the leaf index `32 hb + b`. -/
theorem spf_low_place {ch hb b z : ℕ} (hh : hb < 32) (hb' : b < 32) (hz : z ≤ 5) :
    (ch * 2 ^ (10 - z) + b / 2 ^ z) ^^^ hb * 2 ^ (5 - z) = ch * 2 ^ (10 - z) + (32 * hb + b) / 2 ^ z := by
  have hb2 : b / 2 ^ z < 2 ^ (5 - z) := by interval_cases z <;> omega
  have hs : (32 * hb + b) / 2 ^ z = 2 ^ (5 - z) * hb + b / 2 ^ z := by interval_cases z <;> omega
  have h1 : ch * 2 ^ (10 - z) + b / 2 ^ z = 2 ^ (5 - z) * (2 ^ 5 * ch) + b / 2 ^ z := by
    rw [show 10 - z = 5 - z + 5 by omega, pow_add]
    ring
  have h2 : hb * 2 ^ (5 - z) = 2 ^ (5 - z) * hb + 0 := by ring
  have h3 := xor_split (s := 5 - z) (a := 2 ^ 5 * ch) (b := hb) hb2 (Nat.two_pow_pos _)
  rw [two_pow_mul_xor (by omega), Nat.xor_zero] at h3
  rw [h1, h2, h3, hs, show 10 - z = 5 - z + 5 by omega, pow_add]
  ring

/-- A FORS node or leaf, over at most 40 bytes. -/
theorem spf_forsNode_kstep {P : List UInt8} (hP : P.length = 20) (tree leaf c z i : ℕ) {x : List UInt8}
    (hx : x.length ≤ 40) :
    Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf c z i x) =
      kstep (P ++ HashSig.address 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf z
        (c * 2 ^ (Sphincs.forsTreeHeight - z) + i)) x :=
  sp_th_kstep (by simp only [List.length_append, hP, length_address]; omega)

/-! ## A FORS tree -/

/-- Tree `ch`'s secret value. -/
def spfSec (ρ : SphName → E) (ch : ℕ) : List UInt8 := wordValue (ρ (.fsec ch))

/-- Tree `ch`'s sibling `z`. -/
def spfSib (ρ : SphName → E) (ch z : ℕ) : List UInt8 := wordValue (ρ (.fsib ch z))

/-- Tree `ch`'s root, the value `ch` of the FORS key's stream. -/
def spfRoot (ρ : SphName → E) (ch : ℕ) : List UInt8 := streamValue (fun k => ρ (.roots k)) ch

/-- Tree `ch`'s node `z`'s value: its word below the top, the root at the top. -/
def spfNode (ρ : SphName → E) (ch z : ℕ) : List UInt8 :=
  if z = Sphincs.forsTreeHeight then spfRoot ρ ch else wordValue (ρ (.fcur ch z))

theorem length_spfNode (ch z : ℕ) : (spfNode ρ ch z).length = 20 := by
  unfold spfNode
  split
  · exact length_streamValue _ _
  · exact length_wordValue _

/-- Tree `ch`'s opening in the signature: its secret, then its siblings. -/
def spfOpen (ρ : SphName → E) (ch : ℕ) : List UInt8 :=
  spfSec ρ ch ++ (List.range Sphincs.forsTreeHeight).flatMap (spfSib ρ ch)

theorem length_spfOpen (ch : ℕ) : (spfOpen ρ ch).length = (Sphincs.forsTreeHeight + 1) * HashSig.valueBytes := by
  rw [spfOpen, List.length_append, spfSec, length_wordValue,
    length_flatMap_range (f := spfSib ρ ch) (k := 20) (fun _ => length_wordValue _)]
  rfl

/-- **A node of a FORS tree** is the step over its place's prefix of the node below and the sibling, in the
order of the leaf index `s`'s bit. -/
def SpfStep (ρ : SphName → E) (P : List UInt8) (tree leaf ch s z : ℕ) : Prop :=
  spfNode ρ ch (z + 1) = kstep (spfPre P tree leaf ch s (z + 1))
    (nodeOrder (s / 2 ^ z % 2) (spfNode ρ ch z) (spfSib ρ ch z))

/-- **A tree's low arm** (`sp_fors_low`): the leaf over the secret and nodes `1` to `5`, over the
pins `fq` the high arm makes. -/
theorem spf_low_arm {ch b hb : ℕ} {P : List UInt8} {tree leaf : ℕ} (hA : SpForsCells ρ P tree leaf)
    (hb' : b < 32) (hh : hb < 32) (hfq : ∀ z ≤ 5, ρ (.fq ch z) = wordN (adrsW 0 (hb * 2 ^ (5 - z))))
    (hlow : Cmd.SatList rd ρ (spForsLow ch b)) :
    spfNode ρ ch 0 = kstep (spfPre P tree leaf ch (32 * hb + b) 0) (spfSec ρ ch) ∧
      ∀ z < 5, SpfStep ρ P tree leaf ch (32 * hb + b) z := by
  simp only [spForsLow, Cmd.satList_unroll] at hlow
  have ha : ∀ z ≤ 5, (Tm.add (sv (.fq ch z)) (cn (adrsW z (ch * 2 ^ (spHeight - z) + b / 2 ^ z)))).eval ρ =
      wordN (adrsW z (ch * 2 ^ (10 - z) + (32 * hb + b) / 2 ^ z)) := fun z hz => by
    show ρ (.fq ch z) + wordN (adrsW z (ch * 2 ^ (10 - z) + b / 2 ^ z)) = _
    rw [hfq z hz, add_comm, wordN_adrsW_add (by omega), spf_low_place hh hb' hz]
  have hne : ∀ z ≤ 5, spfNode ρ ch z = wordValue (ρ (.fcur ch z)) := fun z hz => by
    rw [spfNode, ite_eq_right (by simp only [Sphincs.forsTreeHeight]; omega)]
  refine ⟨?_, fun z hz => ?_⟩
  · have h := ((thValue_iff (.inl rfl) rfl).mp (hlow 0 le_rfl (by decide)).1).2.2
    rw [ha 0 (by omega), spf_pre hA (by norm_num) rfl] at h
    rw [hne 0 (by omega), show ρ (.fcur ch 0) = _ from (List.cons.inj h).1, wordValue_valueWord (length_kstep _ _)]
    rfl
  · have hn := hlow (z + 1) (Nat.zero_le _) (by show z + 1 < 5 + 1; omega)
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hn
    have h := (spNode_one_iff.mp hn.1).2.2
    rw [ha (z + 1) (by omega), spf_pre hA (by omega) rfl] at h
    have hbit : b / 2 ^ z % 2 = (32 * hb + b) / 2 ^ z % 2 := by interval_cases z <;> omega
    rw [SpfStep, hne (z + 1) (by omega), hne z (by omega), show ρ (.fcur ch (z + 1)) = _ from h,
      wordValue_valueWord (length_kstep _ _), hbit]
    rfl

/-- **A tree's high arm** (`sp_fors_high`): its pins, then nodes `6` to `10`, the top one writing
the root. -/
theorem spf_high_arm {ch b hb : ℕ} {P : List UInt8} {tree leaf : ℕ} (hA : SpForsCells ρ P tree leaf)
    (hb' : b < 32) (hhigh : Cmd.SatList rd ρ (spForsHigh ch hb)) :
    (∀ z ≤ 5, ρ (.fq ch z) = wordN (adrsW 0 (hb * 2 ^ (5 - z)))) ∧
      ∀ z, 5 ≤ z → z < 10 → SpfStep ρ P tree leaf ch (32 * hb + b) z := by
  simp only [spForsHigh, Cmd.satList_append, Cmd.satList_unroll] at hhigh
  obtain ⟨hpin, hnode⟩ := hhigh
  refine ⟨fun z hz => (hpin z (Nat.zero_le _) (by show z < 5 + 1; omega)).1, fun z hz5 hz => ?_⟩
  have hn := (hnode (z + 1) (by show 5 + 1 ≤ z + 1; omega) (by show z + 1 < 10 + 1; omega)).1
  simp only [Nat.add_sub_cancel] at hn
  have hbit : hb / 2 ^ (z - spHalf) % 2 = (32 * hb + b) / 2 ^ z % 2 := by
    show hb / 2 ^ (z - 5) % 2 = _
    interval_cases z <;> omega
  have hplace : hb / 2 ^ (z + 1 - spHalf) = (32 * hb + b) / 2 ^ (z + 1) := by
    show hb / 2 ^ (z + 1 - 5) = _
    interval_cases z <;> omega
  have hbelow : spfNode ρ ch z = wordValue (ρ (.fcur ch z)) := by
    rw [spfNode, ite_eq_right (by simp only [Sphincs.forsTreeHeight]; omega)]
  rw [hbit, hplace] at hn
  have hp := spf_pre hA (ch := ch) (s := 32 * hb + b) (z := z + 1) (by omega) rfl
  by_cases ht : z + 1 = spHeight
  · rw [ite_eq_left ht, ite_eq_left ht] at hn
    have h := ((spNode_iff (streamCut_eq ch) (length_streamCells _ ch)).mp hn).2.2
    rw [streamCells_map] at h
    rw [SpfStep, spfNode, ite_eq_left (show z + 1 = Sphincs.forsTreeHeight from ht), spfRoot, streamValue,
      show streamCells (fun k => ρ (.roots k)) ch = _ from h,
      cutValue_cutWords (streamCut_le ch) (length_kstep _ _), hbelow]
    exact congrArg (kstep · _) hp
  · rw [ite_eq_right ht, ite_eq_right ht] at hn
    have h := (spNode_one_iff.mp hn).2.2
    rw [SpfStep, spfNode, ite_eq_right (show z + 1 ≠ Sphincs.forsTreeHeight from ht),
      show ρ (.fcur ch (z + 1)) = _ from h, wordValue_valueWord (length_kstep _ _), hbelow]
    exact congrArg (kstep · _) hp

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
  obtain ⟨hlo, hl⟩ := spf_match_arm (by decide) h.1
  obtain ⟨hho, hh⟩ := spf_match_arm (by decide) h.2
  exact ⟨hlo, hho, hl, hh⟩

/-- **A FORS tree reaches its root**: the leaf over the hinted secret at the arms' leaf index `32 hb + b`
is node `0`'s value, and the climb from it over the hinted siblings reaches the root the top node writes
into the FORS key's stream. -/
theorem sp_fors_tree {ch : ℕ} {P : List UInt8} {tree leaf : ℕ} (hA : SpForsCells ρ P tree leaf)
    (hs : Cmd.SatList rd ρ (spForsTree ch)) :
    Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch 0
        (32 * spfArm ρ (2 * ch + 1) + spfArm ρ (2 * ch)) (spfSec ρ ch)) = spfNode ρ ch 0 ∧
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch)
        (spfNode ρ ch 0) (32 * spfArm ρ (2 * ch + 1) + spfArm ρ (2 * ch))
        ((List.range Sphincs.forsTreeHeight).map (spfSib ρ ch))) = spfRoot ρ ch := by
  obtain ⟨hb, hh, hlo, hhi⟩ := spf_tree_arms hs
  generalize spfArm ρ (2 * ch) = b at hb hlo ⊢
  generalize spfArm ρ (2 * ch + 1) = hb' at hh hhi ⊢
  simp only [spForsLowArm, Cmd.satList_append] at hlo
  simp only [spForsHighArm, Cmd.satList_append] at hhi
  obtain ⟨hfq, hhigh⟩ := spf_high_arm hA hb hhi.1
  obtain ⟨h0, hlow⟩ := spf_low_arm hA hb hh hfq hlo.1.1
  have hsib : ∀ z, (spfSib ρ ch z).length = 20 := fun _ => length_wordValue _
  refine ⟨?_, ?_⟩
  · rw [spf_forsNode_kstep hA.len _ _ _ _ _ (by simp [spfSec, length_wordValue]), h0]
    simp [spfPre]
  · have hroot : spfRoot ρ ch = spfNode ρ ch Sphincs.forsTreeHeight := by rw [spfNode, ite_eq_left rfl]
    rw [hroot]
    refine climb_of_nodes (cur := spfNode ρ ch) (sib := spfSib ρ ch) Sphincs.forsTreeHeight fun z hz => ?_
    have hz' : z < 10 := hz
    have step : SpfStep ρ P tree leaf ch (32 * hb' + b) z :=
      if hz5 : z < 5 then hlow z hz5 else hhigh z (by omega) hz'
    exact step.trans (spf_forsNode_kstep hA.len _ _ _ _ _
      (length_nodeOrder (length_spfNode ch z) (hsib z)).le).symm

/-! ## The FORS key -/

/-- **The FORS key**: the word the bottom layer signs is the truncated hash of `P ‖ ADRS ‖ roots`. -/
theorem sp_fors_key {P : List UInt8} {tree leaf : ℕ} (hA : SpForsCells ρ P tree leaf)
    (hk : Cmd.SatList rd ρ spForsKey) :
    wordValue (ρ (.signed 0)) =
      kHash (P ++ HashSig.address 0 tree Sphincs.OverPermutation.AddressType.forsRoots leaf ++
        (List.range 17).flatMap (spfRoot ρ)) := by
  have h : ρ (.signed 0) = _ := streamHash_sound streamOk_17 hk
  rw [h, wordValue_valueWord (length_kHash _), keyInput,
    show spTr.eval ρ = (spTk 0).eval ρ + wordN spRootsType from rfl, spRootsType_eq, hA.pre_zero (by decide)]
  rfl

theorem spf_zip_map_range {α β : Type} (n : ℕ) (f : ℕ → α) (g : ℕ → β) :
    ((List.range n).map f).zip ((List.range n).map g) = (List.range n).map fun i => (f i, g i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- **The FORS trees and the FORS key**: when the commands of the trees and of the key hold, with the
words `0` and `1` holding `P ‖ ADRS`, the bottom layer signs the FORS key
`Sphincs.OverPermutation.forsPublicKeyFromSignature` reaches from the FORS part of the signature at the
leaf indices the arms spell. -/
theorem sp_fors_sound (hts : Cmd.SatList rd ρ (unroll 0 spTrees spForsTree)) (hk : Cmd.SatList rd ρ spForsKey)
    {P : List UInt8} {tree leaf : ℕ} (hA : SpForsCells ρ P tree leaf) :
    wordValue (ρ (.signed 0)) =
      Id.run (Sphincs.OverPermutation.forsPublicKeyFromSignature (m := Id) keccakF1600 P tree leaf
        (spIndicesN (spfArm ρ)) (spForsBytes ρ)) := by
  have hch : Sphincs.OverPermutation.chunks (spForsBytes ρ) ((Sphincs.forsTreeHeight + 1) * HashSig.valueBytes) =
      (List.range 17).map (spfOpen ρ) :=
    chunks_flatMap (f := spfOpen ρ) (by decide) length_spfOpen 17
  have hroot : ∀ ch < 17, Id.run (do
      let lh ← Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch 0
        (32 * spfArm ρ (2 * ch + 1) + spfArm ρ (2 * ch)) ((spfOpen ρ ch).take HashSig.valueBytes)
      Sphincs.OverPermutation.climb (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch) lh
        (32 * spfArm ρ (2 * ch + 1) + spfArm ρ (2 * ch))
        (Sphincs.OverPermutation.chunks ((spfOpen ρ ch).drop HashSig.valueBytes) HashSig.valueBytes)) = spfRoot ρ ch := by
    intro ch hc
    obtain ⟨h0, h1⟩ := sp_fors_tree hA ((Cmd.satList_unroll _ _ _).mp hts ch (Nat.zero_le _) hc)
    have hl : (spfSec ρ ch).length = HashSig.valueBytes := length_wordValue _
    rw [spfOpen, List.take_left' hl, List.drop_left' hl,
      chunks_flatMap (f := spfSib ρ ch) (k := HashSig.valueBytes) (by decide) (fun _ => length_wordValue _),
      Id.run_bind, h0]
    exact h1
  have hroots : Id.run (((spIndicesN (spfArm ρ)).zip (Sphincs.OverPermutation.chunks (spForsBytes ρ)
      ((Sphincs.forsTreeHeight + 1) * HashSig.valueBytes))).zipIdx.mapM fun (x : (ℕ × List UInt8) × ℕ) => do
        let lh ← Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf x.2 0 x.1.1 (x.1.2.take HashSig.valueBytes)
        Sphincs.OverPermutation.climb (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf x.2) lh x.1.1
          (Sphincs.OverPermutation.chunks (x.1.2.drop HashSig.valueBytes) HashSig.valueBytes)) =
      (List.range 17).map (spfRoot ρ) := by
    rw [hch, spIndicesN, show Sphincs.forsTreeCount = 17 from rfl, spf_zip_map_range, zipIdx_map_range,
      mapM_id, List.map_map]
    exact List.map_congr_left fun ch hc => hroot ch (List.mem_range.mp hc)
  unfold Sphincs.OverPermutation.forsPublicKeyFromSignature
  simp only [Id.run_bind] at hroots ⊢
  rw [hroots, sp_fors_key hA hk, ← List.flatMap_def]
  rfl

/-- **The trees' and the key's commands of `verify_lean_sphincs`**. -/
theorem spf_ref_parts (hs : Cmd.SatList rd ρ sphincsRef) :
    Cmd.SatList rd ρ (unroll 0 spTrees spForsTree) ∧ Cmd.SatList rd ρ spForsKey := by
  simp only [sphincsRef, Cmd.satList_append] at hs
  obtain ⟨⟨⟨⟨-, h2⟩, h3⟩, -⟩, -⟩ := hs
  exact ⟨h2, h3⟩

/-- **`sp_fors_sound` for the whole of `verify_lean_sphincs`'s commands.** -/
theorem sp_fors_sound_ref (hs : Cmd.SatList rd ρ sphincsRef) {P : List UInt8} {tree leaf : ℕ}
    (hA : SpForsCells ρ P tree leaf) :
    wordValue (ρ (.signed 0)) =
      Id.run (Sphincs.OverPermutation.forsPublicKeyFromSignature (m := Id) keccakF1600 P tree leaf
        (spIndicesN (spfArm ρ)) (spForsBytes ρ)) :=
  sp_fors_sound (spf_ref_parts hs).1 (spf_ref_parts hs).2 hA

end
end LeanVM.Guest.B1.Sig
