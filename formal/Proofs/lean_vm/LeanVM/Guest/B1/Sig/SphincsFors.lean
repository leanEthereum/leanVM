/-
  LeanVM.Guest.B1.Sig.SphincsFors

  `verify_lean_sphincs`'s FORS trees and FORS key, read off its commands.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsMdBits
public import LeanVM.Guest.B1.Sig.SpTop
public import LeanVM.Guest.B1.Sig.SpLayerMeaning
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# The FORS trees and the FORS key

A row's prefix is `P ‖ ADRS` when its T cell is the address's (`SpTCell`: `EP0`, then the T
cell's limbs) and its address word `z x^24 + BE32(j) x^32` (`SpTCell.node`).

FORS tree `ch`'s rows (`sp_fors_tree`): the low arm's leaf over the hinted secret and its nodes `1`
to `5`, their address words the arm's constant plus `fq`, which the high arm pins; the high arm's
nodes `6` to `10`, the top one writing the root into the FORS key's grid. With the leaf index
`s = 32 h + b` of the two arms, node `z`'s slot (`fCur`) is the FORS node `z` over the one below and
the sibling in the order of bit `z - 1` of `s`, so the climb from the leaf reaches the grid's value
`ch`.

The FORS key's rows are `key_blocks`' two blocks over the roots' grid, then its last block into the
bottom layer's signed slot (`spForsKey_eq`), which holds the truncated hash of the key row's prefix
and the grid's 16 values (`sp_fors_key`). So the FORS signature's key is the signed slot
(`sp_fors_sound`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## A T cell's prefix -/

/-- **A T cell of an address**: `EP0` holds `P`'s first sixteen bytes, the T cell's low limb `P`'s
last two, the layer and zeros, its high limb the tree's three bytes, the type and the key pair. -/
structure SpTCell (c0 t : E) (P : List UInt8) (layer tree type keyPair : ℕ) : Prop where
  treeLt : tree < 2 ^ 24
  c0 : cellBytes c0 = P.take 16
  lo : K.toBytes (t.limb 0) = P.drop 16 ++ HashSig.bigEndian 1 layer ++ List.replicate 5 0
  hi : K.toBytes (t.limb 1) = HashSig.bigEndian 3 tree ++ HashSig.bigEndian 1 type ++ HashSig.bigEndian 4 keyPair

/-- A node's prefix, its address word `z x^24 + BE32(j) x^32`. -/
theorem SpTCell.node {c0 t : E} {P : List UInt8} {layer tree type keyPair : ℕ}
    (h : SpTCell c0 t P layer tree type keyPair) {z j : ℕ} (hz : z < 256) (hj : j < 2 ^ 32) :
    thPre c0 t (word (z * 2 ^ 24 + beWordN j 0 0) 0) = P ++ HashSig.address layer tree type keyPair z j :=
  thPre_address h.treeLt h.c0 h.lo h.hi (toBytes_nodeAddr hz hj)

/-- A key row's prefix, its address word zero. -/
theorem SpTCell.zero {c0 t : E} {P : List UInt8} {layer tree type keyPair : ℕ}
    (h : SpTCell c0 t P layer tree type keyPair) :
    thPre c0 t (word 0 0) = P ++ HashSig.address layer tree type keyPair 0 0 := by
  rw [show word 0 0 = word (0 * 2 ^ 24 + beWordN 0 0 0) 0 by simp [beWordN]]
  exact h.node (by norm_num) (by norm_num)

variable {rd : Reader} {ρ : SphName → E}

/-! ## A FORS tree -/

theorem addK_eval (c : ℕ) (t : Tm SphName) : (addK c t).eval ρ = word c 0 + t.eval ρ := by
  unfold addK
  split
  · rename_i h
    subst h
    rw [word_zero, zero_add]
  · rfl

/-- FORS tree `ch`'s node `z`'s value: its slot below the top, the FORS key's grid value `ch` at the
top. -/
noncomputable def fCur (ρ : SphName → E) (ch z : ℕ) : List UInt8 :=
  if z = spHeight then gridValue (fun k => (spRoot k).eval ρ) ch
  else slotValue (ρ (.fcur ch (2 * z))) (ρ (.fcur ch (2 * z + 1)))

/-- FORS tree `ch`'s sibling `z`. -/
noncomputable def fSib (ρ : SphName → E) (ch z : ℕ) : List UInt8 :=
  slotValue (ρ (.fsib ch (2 * z))) (ρ (.fsib ch (2 * z + 1)))

theorem length_fCur (ch z : ℕ) : (fCur ρ ch z).length = 18 := by
  unfold fCur
  split
  · exact length_gridValue _ _
  · exact length_slotValue _ _

/-- FORS tree `ch`'s node `z`'s prefix at the leaf index `s`. -/
def forsPre (P : List UInt8) (tree leaf ch s z : ℕ) : List UInt8 :=
  P ++ HashSig.address 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf z
    (ch * 2 ^ (Sphincs.forsTreeHeight - z) + s / 2 ^ z)

/-- A FORS node is a step over its prefix. -/
theorem forsNode_pre {P : List UInt8} (hP : P.length = 18) (tree leaf ch s z : ℕ) {x : List UInt8}
    (hx : x.length ≤ 36) :
    Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch z (s / 2 ^ z) x) =
      kstep (forsPre P tree leaf ch s z) x :=
  sp_forsNode_kstep hP tree leaf ch z _ hx

/-- **A FORS node's prefix** from its address word, node `z` of tree `ch` at the leaf index
`32 h + b`. -/
theorem fors_pre {c0 t : E} {P : List UInt8} {tree leaf : ℕ}
    (hc : SpTCell c0 t P 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf) {ch h b z : ℕ} (hch : ch < 16)
    (hh : h < 32) (hb : b < 32) (hz : z ≤ 10) :
    thPre c0 t (word (z * 2 ^ 24 + beWordN ((ch * 2 ^ 10 + h * 2 ^ 5 + b) / 2 ^ z) 0 0) 0) =
      forsPre P tree leaf ch (32 * h + b) z := by
  have e : (ch * 2 ^ 10 + h * 2 ^ 5 + b) / 2 ^ z = ch * 2 ^ (Sphincs.forsTreeHeight - z) + (32 * h + b) / 2 ^ z := by
    simp only [Sphincs.forsTreeHeight]
    interval_cases z <;> omega
  rw [hc.node (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)), e]
  rfl

/-- **A node row of a FORS tree**: node `z + 1`'s value is the step over its prefix of node `z`'s and
the sibling's, in the order of the leaf index's bit `z`. -/
theorem fors_node_step {t : E} {P : List UInt8} {tree leaf : ℕ}
    (hc : SpTCell (ρ (.c 0)) t P 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf) {ch h b z bit : ℕ} (hch : ch < 16)
    (hh : h < 32) (hb : b < 32) (hz : z < 10) {T A : Tm SphName} {out : Option (List (Tm SphName) × Fin 8)}
    (hT : T.eval ρ = t)
    (hA : A.eval ρ = word ((z + 1) * 2 ^ 24 + beWordN ((ch * 2 ^ 10 + h * 2 ^ 5 + b) / 2 ^ (z + 1)) 0 0) 0)
    (hbit : bit = (32 * h + b) / 2 ^ z % 2)
    (hout : nodeOut (fun k => sv (.fcur ch k)) (z + 1) out =
      if z + 1 = spHeight then ([spRoot ((8 + 18 * ch) / 16), spRoot ((8 + 18 * ch) / 16 + 1)],
        ⟨(4 + ch) % 8, Nat.mod_lt _ (by decide)⟩)
      else ([sv (.fcur ch (2 * (z + 1))), sv (.fcur ch (2 * (z + 1) + 1))], 0))
    (hn : (spThNode T A (fun k => sv (.fcur ch k)) (fun k => sv (.fsib ch k)) (z + 1) bit out).Sat rd ρ) :
    fCur ρ ch (z + 1) = kstep (forsPre P tree leaf ch (32 * h + b) (z + 1))
      (if (32 * h + b) / 2 ^ z % 2 = 0 then fCur ρ ch z ++ fSib ρ ch z else fSib ρ ch z ++ fCur ρ ch z) := by
  have hz' : z ≠ spHeight := by show z ≠ 10; omega
  have e2 : 2 * (z + 1) - 2 = 2 * z := by omega
  have e1 : 2 * (z + 1) - 1 = 2 * z + 1 := by omega
  have hpre := fors_pre hc hch hh hb (show z + 1 ≤ 10 by omega)
  unfold fCur
  rw [ite_eq_right hz']
  by_cases ht : z + 1 = spHeight
  · rw [ite_eq_left ht] at hout ⊢
    have e := spThNode_sat hout hn
    rw [hA, hT, hpre, e2, e1, hbit] at e
    exact e
  · rw [ite_eq_right ht] at hout ⊢
    have e := spThNode_sat hout hn
    rw [hA, hT, hpre, e2, e1, hbit] at e
    exact e

/-- **A FORS tree reaches its root**: with its T cell the FORS tree address's, the leaf over the
hinted secret at the arms' leaf index `s = 32 h + b` is node `0`'s value, and the climb from it over
the hinted siblings reaches the FORS key's grid value `ch`. -/
theorem sp_fors_tree {ch : ℕ} (hch : ch < 16) {P : List UInt8} (hP : P.length = 18) {tree leaf : ℕ}
    (hc : SpTCell (ρ (.c 0)) ((spT0 spForsType).eval ρ) P 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf)
    (hs : Cmd.SatList rd ρ (spForsTree ch)) :
    Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch 0
        (32 * spFwArm ρ (2 * ch + 1) + spFwArm ρ (2 * ch)) (slotValue (ρ (.fsec ch 0)) (ρ (.fsec ch 1)))) =
      fCur ρ ch 0 ∧
    Id.run (Sphincs.OverPermutation.climb (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch) (fCur ρ ch 0)
        (32 * spFwArm ρ (2 * ch + 1) + spFwArm ρ (2 * ch)) ((List.range 10).map (fSib ρ ch))) =
      gridValue (fun k => (spRoot k).eval ρ) ch := by
  obtain ⟨hb, hh, hlow, hhigh, -⟩ := sp_fors_arms hs
  generalize spFwArm ρ (2 * ch) = b at hb hlow ⊢
  generalize spFwArm ρ (2 * ch + 1) = h at hh hhigh ⊢
  simp only [spForsLow, Cmd.satList_unroll] at hlow
  simp only [spForsHigh, Cmd.satList_append, Cmd.satList_unroll] at hhigh
  obtain ⟨hpin, hnode⟩ := hhigh
  have hfq : ∀ z ≤ 5, ρ (.fq ch z) = word (beWordN h 5 z) 0 := fun z hz => by
    have := hpin z (Nat.zero_le _) (by show z < 6; omega)
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat] at this
    exact this
  have hlowA : ∀ z ≤ 5, (addK (spForsK ch (beWordN b 0 z) z) (sv (.fq ch z))).eval ρ =
      word (z * 2 ^ 24 + beWordN ((ch * 2 ^ 10 + h * 2 ^ 5 + b) / 2 ^ z) 0 0) 0 := fun z hz => by
    rw [addK_eval]
    show word (spForsK ch (beWordN b 0 z) z) 0 + ρ (.fq ch z) = _
    rw [hfq z hz]
    exact forsLow_addr (by omega) (by omega) (by omega)
  have hhighA : ∀ z, 5 ≤ z → z ≤ 10 → (kn (spForsK ch (beWordN h 5 z) z) : Tm SphName).eval ρ =
      word (z * 2 ^ 24 + beWordN ((ch * 2 ^ 10 + h * 2 ^ 5 + b) / 2 ^ z) 0 0) 0 := fun z h1 h2 =>
    forsHigh_addr (b := b) (by omega) (by omega) h1 h2
  refine ⟨?_, ?_⟩
  · -- the leaf
    have h0 := hlow 0 le_rfl (by show 0 < 6; omega)
    simp only [↓reduceIte, Cmd.satList_cons, Cmd.satList_nil, and_true] at h0
    have e := th_one_sat h0
    rw [hlowA 0 (by omega)] at e
    have hl := forsNode_pre hP tree leaf ch (32 * h + b) 0 (x := slotValue (ρ (.fsec ch 0)) (ρ (.fsec ch 1)))
      (by rw [length_slotValue]; omega)
    rw [pow_zero, Nat.div_one] at hl
    rw [hl]
    unfold fCur
    rw [ite_eq_right (show (0 : ℕ) ≠ spHeight by decide), ← fors_pre hc hch hh hb (z := 0) (by omega)]
    exact e.symm
  · -- the nodes
    refine climb_of_nodes 10 fun z hz => ?_
    rw [forsNode_pre hP tree leaf ch (32 * h + b) (z + 1) (by split <;> simp [length_fCur, fSib, length_slotValue])]
    by_cases hlo : z + 1 ≤ 5
    · have hn := hlow (z + 1) (Nat.zero_le _) (by show z + 1 < 6; omega)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Cmd.satList_cons, Cmd.satList_nil, and_true] at hn
      refine fors_node_step hc hch hh hb hz rfl (hlowA (z + 1) hlo) ?_ ?_ hn
      · rw [Nat.add_sub_cancel]
        interval_cases z <;> omega
      · rw [ite_eq_right (show z + 1 ≠ spHeight by show z + 1 ≠ 10; omega)]
        rfl
    · have hn := hnode (z + 1) (by show 6 ≤ z + 1; omega) (by show z + 1 < 11; omega)
      simp only [Cmd.satList_cons, Cmd.satList_nil, and_true] at hn
      refine fors_node_step hc hch hh hb hz rfl (hhighA (z + 1) (by omega) (by omega)) ?_ ?_ hn
      · rw [show z + 1 - 1 - spHalf = z - 5 by show z + 1 - 1 - 5 = z - 5; omega]
        interval_cases z <;> omega
      · by_cases ht : z + 1 = spHeight
        · rw [ite_eq_left ht, ite_eq_left ht]
          rfl
        · rw [ite_eq_right ht, ite_eq_right ht]
          rfl

/-! ## The FORS key -/

/-- The FORS key's rows are `key_blocks`' two blocks, then the last. -/
theorem spForsKey_eq : spForsKey = keyBlocks (sv (.c 0)) (spT0 spRootsType) spRoot spFk 2 ++ [spForsKeyLast] := by
  rfl

/-- The FORS key's cells past `EP0` and `tr` as terms (`forsKeyCells`): the grid's, then the
padding. -/
def spForsGrid (k : ℕ) : Tm SphName :=
  if k < spRootCells then spRoot k else .const (forsPad.getD (k - spRootCells) 0)

/-- **The FORS key's slot**: `key_blocks`' rows and the last, over the grid whose edges are `y·re[0]`
and `re[1] + y` with `re` in `K`, write the truncated hash of the key row's prefix and the grid's 16
values. -/
theorem sp_fors_key (hs : Cmd.SatList rd ρ spForsKey) (hre0 : IsInK (ρ (.re 0))) (hre1 : IsInK (ρ (.re 1))) :
    slotValue (ρ (.signed 0 0)) (ρ (.signed 0 1)) =
      kHash (thPre (ρ (.c 0)) ((spT0 spRootsType).eval ρ) (word 0 0) ++
        (List.range 16).flatMap (gridValue fun k => (spRoot k).eval ρ)) := by
  have h19 : spRootCells = 19 := rfl
  have e : keyBlocks (sv (.c 0)) (spT0 spRootsType) spRoot spFk 2 =
      keyBlocks (sv (.c 0)) (spT0 spRootsType) spForsGrid spFk 2 :=
    keyBlocks_congr fun k hk => by rw [spForsGrid, ite_eq_left (by omega)]
  rw [spForsKey_eq, e] at hs
  simp only [Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true] at hs
  obtain ⟨hblocks, hlast⟩ := hs
  set st : ℕ → E := fun k => (spRoot k).eval ρ with hst
  have hG : ∀ k < 17 * 2 / 2 + 7, (forsKeyCells st).getD k 0 = (spForsGrid k).eval ρ := by
    intro k hk
    unfold spForsGrid forsKeyCells
    by_cases hk19 : k < spRootCells
    · rw [ite_eq_left hk19, List.getD_append _ _ _ _ (by simp; omega), getD_map_range st (by omega)]
    · rw [ite_eq_right hk19, List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_map, List.length_range, h19]
      rfl
  have hLin : KeyIns ((sv (.c 0)).eval ρ :: (spT0 spRootsType).eval ρ :: forsKeyCells st)
      (fun c => (spFk (13 * (2 - 1) + c)).eval ρ) 2 (spForsKeyLastIns.map (Tm.eval ρ)) := by
    refine ⟨fun c hc => ?_, fun c hc => ?_, fun j => ?_⟩
    · rcases c with ⟨c, hc13⟩
      simp only at hc
      interval_cases c <;> first | rfl | exact add_comm _ _ | exact (zero_add _).symm
    · rcases c with ⟨c, hc13⟩
      simp only at hc
      interval_cases c <;> rfl
    · fin_cases j <;> rfl
  have h18 : (st 18).limb 1 = K.ofBits 1 := by
    show (ρ (.re 1) + yW).limb 1 = _
    rw [limb_add, eq_ofK_limb hre1]
    show 0 + K.ofBits 1 = _
    rw [zero_add]
  have h := keyRows_sound (rd := rd) (ρ := ρ) (c0 := sv (.c 0)) (t := spT0 spRootsType) (grid := spForsGrid)
    (state := spFk) (G := forsKeyCells st) (n := 2) (by decide) hG hblocks
    (fl := .mk { outTwo := true, place := some 0 }) (insL := spForsKeyLastIns.map (Tm.eval ρ))
    (o0 := ρ (.signed 0 0)) (o1 := ρ (.signed 0 1)) rfl rfl rfl hlast.2.2 hLin
  have hB : (thPre ((sv (.c 0)).eval ρ) ((spT0 spRootsType).eval ρ) (st 0) ++
      (List.range 16).flatMap (gridValue st)).length / rate + 1 = 3 := by
    rw [List.length_append, length_thPre, length_flatMap_range (length_gridValue st)]
    rfl
  rw [keyHash (forsKey_input _ _ h18) hB] at h
  have hpre : thPre ((sv (.c 0)).eval ρ) ((spT0 spRootsType).eval ρ) (st 0) =
      thPre (ρ (.c 0)) ((spT0 spRootsType).eval ρ) (word 0 0) := by
    unfold thPre
    rw [show (st 0).limb 0 = (word 0 0).limb 0 from yW_mul_limb0 hre0]
    rfl
  rw [hpre] at h
  exact h

/-! ## The FORS key from the signature -/

/-- Tree `ch`'s opening in the signature: its secret, then its siblings. -/
noncomputable def fOpen (ρ : SphName → E) (ch : ℕ) : List UInt8 :=
  slotValue (ρ (.fsec ch 0)) (ρ (.fsec ch 1)) ++ (List.range Sphincs.forsTreeHeight).flatMap (fSib ρ ch)

theorem length_fOpen (ch : ℕ) : (fOpen ρ ch).length = (Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes := by
  rw [fOpen, List.length_append, length_slotValue,
    length_flatMap_range (f := fSib ρ ch) (k := 18) (fun _ => length_slotValue _ _)]
  rfl

theorem zip_map_range {α β : Type} (n : ℕ) (f : ℕ → α) (g : ℕ → β) :
    ((List.range n).map f).zip ((List.range n).map g) = (List.range n).map fun i => (f i, g i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- **The FORS signature's key is the signed slot**: with the FORS trees' and the FORS key's T cells
the addresses', the trees reach the roots the key's grid holds, and the key is the bottom layer's
signed slot. -/
theorem sp_fors_sound (hs : Cmd.SatList rd ρ sphincsRef) {P : List UInt8} (hP : P.length = 18) {tree leaf : ℕ}
    (hc : SpTCell (ρ (.c 0)) ((spT0 spForsType).eval ρ) P 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf)
    (hcr : SpTCell (ρ (.c 0)) ((spT0 spRootsType).eval ρ) P 0 tree Sphincs.OverPermutation.AddressType.forsRoots leaf) :
    Id.run (Sphincs.OverPermutation.forsPublicKeyFromSignature (m := Id) keccakF1600 P tree leaf (spIndicesOf ρ) (spForsBytes ρ)) =
      slotValue (ρ (.signed 0 0)) (ρ (.signed 0 1)) := by
  obtain ⟨hpro, htrees, hkey, -, -⟩ := sp_ref_parts hs
  have hre : IsInK (ρ (.re 0)) ∧ IsInK (ρ (.re 1)) := by
    simp only [spPrologue, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true] at hpro
    exact hpro.2
  have hch : Sphincs.OverPermutation.chunks (spForsBytes ρ) ((Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes) =
      (List.range 16).map (fOpen ρ) :=
    chunks_flatMap (f := fOpen ρ) (by decide) length_fOpen 16
  have hroot : ∀ ch < 16, Id.run (do
      let lh ← Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch 0
        (32 * spFwArm ρ (2 * ch + 1) + spFwArm ρ (2 * ch)) ((fOpen ρ ch).take Sphincs.OverPermutation.valueBytes)
      Sphincs.OverPermutation.climb (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch) lh
        (32 * spFwArm ρ (2 * ch + 1) + spFwArm ρ (2 * ch))
        (Sphincs.OverPermutation.chunks ((fOpen ρ ch).drop Sphincs.OverPermutation.valueBytes) Sphincs.OverPermutation.valueBytes)) =
      gridValue (fun k => (spRoot k).eval ρ) ch := by
    intro ch hch
    obtain ⟨h0, h1⟩ := sp_fors_tree hch hP hc (htrees ch hch)
    have hl : (slotValue (ρ (.fsec ch 0)) (ρ (.fsec ch 1))).length = Sphincs.OverPermutation.valueBytes := length_slotValue _ _
    rw [fOpen, List.take_left' hl, List.drop_left' hl,
      chunks_flatMap (f := fSib ρ ch) (k := Sphincs.OverPermutation.valueBytes) (by decide) (fun _ => length_slotValue _ _),
      Id.run_bind, h0]
    exact h1
  have hroots : Id.run (((spIndicesOf ρ).zip (Sphincs.OverPermutation.chunks (spForsBytes ρ)
      ((Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes))).zipIdx.mapM fun (x : (ℕ × List UInt8) × ℕ) => do
        let lh ← Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf x.2 0 x.1.1 (x.1.2.take Sphincs.OverPermutation.valueBytes)
        Sphincs.OverPermutation.climb (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf x.2) lh x.1.1
          (Sphincs.OverPermutation.chunks (x.1.2.drop Sphincs.OverPermutation.valueBytes) Sphincs.OverPermutation.valueBytes)) =
      (List.range 16).map (gridValue fun k => (spRoot k).eval ρ) := by
    rw [hch, spIndicesOf, show spTrees = 16 from rfl, zip_map_range, zipIdx_map_range, mapM_id, List.map_map]
    exact List.map_congr_left fun ch hc => hroot ch (List.mem_range.mp hc)
  have hkv := sp_fors_key hkey hre.1 hre.2
  rw [hcr.zero] at hkv
  unfold Sphincs.OverPermutation.forsPublicKeyFromSignature
  simp only [Id.run_bind] at hroots ⊢
  rw [hroots, hkv, ← List.flatMap_def]
  rfl

end
end LeanVM.Guest.B1.Sig
