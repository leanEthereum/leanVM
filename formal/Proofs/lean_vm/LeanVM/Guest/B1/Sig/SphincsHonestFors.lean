/-
  LeanVM.Guest.B1.Sig.SphincsHonestFors

  `verify_lean_sphincs`'s FORS trees and FORS key hold at the honest words.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonest
public import LeanVM.Guest.B1.Sig.SphincsFors
import LeanVM.Guest.B1.Sig.SpValues
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.GetD

/-!
# FORS, honestly

* `climbAt`: a climb's nodes, node `z` the climb over the first `z` siblings (`climb_climbAt`).
* `match_arm`: a `match` holds at the arm its scrutinee names.
* `sph_fors_tree_holds`: FORS tree `ch`'s two dispatches hold at its leaf index `s`, when its slots
  hold the secret, the siblings and the climb's nodes, the FORS key's grid holds the root, and the
  accumulators add the arms' constants (`sp_fors_tree` back).
* `sph_fors_key_holds`: the FORS key's rows hold at the honest states, its slot the hash of the grid's
  values (`sp_fors_key` back).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## A climb's nodes -/

/-- Node `z` of the climb from `v` at the index `s` over the siblings `sib`. -/
def climbAt (node : ℕ → ℕ → HashSig.HashInput → Id HashSig.HashInput) (v : HashSig.HashInput) (s : ℕ)
    (sib : ℕ → HashSig.HashInput) : ℕ → HashSig.HashInput
  | 0 => v
  | z + 1 => Id.run (node (z + 1) (s / 2 ^ (z + 1))
      (if s / 2 ^ z % 2 = 0 then climbAt node v s sib z ++ sib z else sib z ++ climbAt node v s sib z))

/-- **A climb reaches its last node.** -/
theorem climb_climbAt (node : ℕ → ℕ → HashSig.HashInput → Id HashSig.HashInput) (v : HashSig.HashInput) (s : ℕ)
    (sib : ℕ → HashSig.HashInput) (n : ℕ) :
    Id.run (Sphincs.OverPermutation.climb node v s ((List.range n).map sib)) = climbAt node v s sib n :=
  climb_of_nodes (cur := climbAt node v s sib) n fun _ _ => rfl

/-- **A `match` holds at the arm `a`** its scrutinee `g^a` names. -/
theorem match_arm {X : Type} {rd : Reader} {ρ : X → E} {c : Tm X} {arms : List (List (Cmd X))} {a : ℕ}
    (ha : a < arms.length) (hc : c.eval ρ = gpow a) (h : Cmd.SatList rd ρ arms[a]) :
    Cmd.Sat rd ρ (.match_ c arms) := by
  show Cmd.SatArms rd ρ _ 0 arms
  rw [Cmd.satArms_iff]
  exact ⟨a, ha, by rw [hc, gpow_eq, Nat.zero_add], h⟩

/-! ## A FORS tree -/

/-- FORS tree `ch`'s node `z` at the leaf index `s`, from the secret `sec` over the siblings `sib`. -/
def forsAt (P : List UInt8) (tree leaf ch s : ℕ) (sec : List UInt8) (sib : ℕ → List UInt8) : ℕ → List UInt8 :=
  climbAt (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch)
    (Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch 0 s sec)) s sib

theorem length_forsAt {P : List UInt8} {tree leaf ch s : ℕ} {sec : List UInt8} {sib : ℕ → List UInt8}
    (z : ℕ) : (forsAt P tree leaf ch s sec sib z).length = 18 := by
  cases z <;> exact sp_length_outputValue _

variable {rd : Reader} {ρ : SphName → E}

/-- The words FORS tree `ch`'s rows read and write at its leaf index `s`: its secret and siblings in
canonical slots, its nodes below the top in its slots, its root in the FORS key's grid. -/
structure ForsSlots (ρ : SphName → E) (P : List UInt8) (tree leaf ch s : ℕ) (sec : List UInt8)
    (sib : ℕ → List UInt8) : Prop where
  secV : slotValue (ρ (.fsec ch 0)) (ρ (.fsec ch 1)) = sec
  secT : SlotTail (ρ (.fsec ch 1))
  sibV : ∀ z < 10, slotValue (ρ (.fsib ch (2 * z))) (ρ (.fsib ch (2 * z + 1))) = sib z
  sibT : ∀ z < 10, SlotTail (ρ (.fsib ch (2 * z + 1)))
  cur : ∀ z < 10, slotValue (ρ (.fcur ch (2 * z))) (ρ (.fcur ch (2 * z + 1))) = forsAt P tree leaf ch s sec sib z
  curT : ∀ z < 10, SlotTail (ρ (.fcur ch (2 * z + 1)))
  root : gridValue (fun k => (spRoot k).eval ρ) ch = forsAt P tree leaf ch s sec sib 10
  secZ : ∀ k, (ρ (.fsec ch k)).limb 2 = 0
  sibZ : ∀ k, (ρ (.fsib ch k)).limb 2 = 0
  curZ : ∀ k, (ρ (.fcur ch k)).limb 2 = 0

/-- **A FORS node row holds**: node `z + 1`, its address word the one of its height and index. -/
theorem fors_node_holds {ch : ℕ} (hch : ch < 16) {P : List UInt8} (hP : P.length = 18) {tree leaf : ℕ}
    (hc : SpTCell (ρ (.c 0)) ((spT0 spForsType).eval ρ) P 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf)
    {h b : ℕ} (hh : h < 32) (hb : b < 32) {sec : List UInt8} {sib : ℕ → List UInt8}
    (hS : ForsSlots ρ P tree leaf ch (32 * h + b) sec sib) {z bit : ℕ} (hz : z < 10) {A : Tm SphName}
    {out : Option (List (Tm SphName) × Fin 8)}
    (hA : A.eval ρ = word ((z + 1) * 2 ^ 24 + beWordN ((ch * 2 ^ 10 + h * 2 ^ 5 + b) / 2 ^ (z + 1)) 0 0) 0)
    (hbit : bit = (32 * h + b) / 2 ^ z % 2)
    (hout : nodeOut (fun k => sv (.fcur ch k)) (z + 1) out =
      if z + 1 = spHeight then ([spRoot ((8 + 18 * ch) / 16), spRoot ((8 + 18 * ch) / 16 + 1)],
        ⟨(4 + ch) % 8, Nat.mod_lt _ (by decide)⟩)
      else ([sv (.fcur ch (2 * (z + 1))), sv (.fcur ch (2 * (z + 1) + 1))], 0))
    (hc0t : (ρ (.c 0)).limb 2 = 0) (hTt : ((spT0 spForsType).eval ρ).limb 2 = 0)
    (hroott : ∀ k, ((spRoot k).eval ρ).limb 2 = 0) :
    (spThNode (spT0 spForsType) A (fun k => sv (.fcur ch k)) (fun k => sv (.fsib ch k)) (z + 1) bit out).Sat rd ρ := by
  have e2 : 2 * (z + 1) - 2 = 2 * z := by omega
  have e1 : 2 * (z + 1) - 1 = 2 * z + 1 := by omega
  have hpre := fors_pre hc hch hh hb (show z + 1 ≤ 10 by omega)
  have hsz : (sib z).length = 18 := by rw [← hS.sibV z hz]; exact length_slotValue _ _
  have hx : (forsAt P tree leaf ch (32 * h + b) sec sib z ++ sib z).length ≤ 36 := by
    rw [List.length_append, length_forsAt, hsz]
  have hx' : (sib z ++ forsAt P tree leaf ch (32 * h + b) sec sib z).length ≤ 36 := by
    rw [List.length_append, length_forsAt, hsz]
  have hnode : forsAt P tree leaf ch (32 * h + b) sec sib (z + 1) =
      kstep (thPre (ρ (.c 0)) ((spT0 spForsType).eval ρ) (A.eval ρ))
        (nodeOrder bit (forsAt P tree leaf ch (32 * h + b) sec sib z) (sib z)) := by
    rw [hA, hpre, hbit]
    show Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 P tree leaf ch (z + 1) ((32 * h + b) / 2 ^ (z + 1))
      (if (32 * h + b) / 2 ^ z % 2 = 0 then forsAt P tree leaf ch (32 * h + b) sec sib z ++ sib z
        else sib z ++ forsAt P tree leaf ch (32 * h + b) sec sib z)) = _
    unfold nodeOrder
    by_cases hb0 : (32 * h + b) / 2 ^ z % 2 = 0
    · rw [ite_eq_left hb0]
      exact forsNode_pre hP tree leaf ch _ (z + 1) hx
    · rw [ite_eq_right hb0]
      exact forsNode_pre hP tree leaf ch _ (z + 1) hx'
  have hcz : slotValue ((sv (.fcur ch (2 * (z + 1) - 2)) : Tm SphName).eval ρ)
      ((sv (.fcur ch (2 * (z + 1) - 1)) : Tm SphName).eval ρ) = forsAt P tree leaf ch (32 * h + b) sec sib z := by
    rw [e2, e1]; exact hS.cur z (by omega)
  have hsz : slotValue ((sv (.fsib ch (2 * (z + 1) - 2)) : Tm SphName).eval ρ)
      ((sv (.fsib ch (2 * (z + 1) - 1)) : Tm SphName).eval ρ) = sib z := by
    rw [e2, e1]; exact hS.sibV z hz
  have hxT : SlotTail ((sv (.fcur ch (2 * (z + 1) - 1)) : Tm SphName).eval ρ) := by
    rw [e1]; exact hS.curT z (by omega)
  have hyT : SlotTail ((sv (.fsib ch (2 * (z + 1) - 1)) : Tm SphName).eval ρ) := by
    rw [e1]; exact hS.sibT z hz
  have ha : (A.eval ρ).limb 1 = 0 := by rw [hA]; rfl
  have hat : (A.eval ρ).limb 2 = 0 := by rw [hA]; rfl
  by_cases ht : z + 1 = spHeight
  · rw [ite_eq_left ht] at hout
    refine spThNode_holds hout ha hxT hyT ?_ hc0t hTt hat (fun k => hS.curZ k) (fun k => hS.sibZ k)
      (hroott _) (hroott _)
    rw [hcz, hsz, ← hnode]
    have hz9 : z = 9 := by simpa [spHeight] using ht
    subst hz9
    exact hS.root
  · rw [ite_eq_right ht] at hout
    refine spThNode_holds hout ha hxT hyT ?_ hc0t hTt hat (fun k => hS.curZ k) (fun k => hS.sibZ k)
      (hS.curZ _) (hS.curZ _)
    rw [hcz, hsz, ← hnode]
    exact hS.cur (z + 1) (by simp [spHeight] at ht; omega)

/-- **FORS tree `ch`'s dispatches hold** at its leaf index `32 h + b`: the low arm `b` (its leaf,
nodes `1` to `5`, its accumulators), the high arm `h` (its pins, nodes `6` to `10`, its
accumulator). -/
theorem sph_fors_tree_holds {ch : ℕ} (hch : ch < 16) {P : List UInt8} (hP : P.length = 18) {tree leaf : ℕ}
    (hc : SpTCell (ρ (.c 0)) ((spT0 spForsType).eval ρ) P 0 tree Sphincs.OverPermutation.AddressType.forsTree leaf)
    {h b : ℕ} (hh : h < 32) (hb : b < 32) {sec : List UInt8} {sib : ℕ → List UInt8}
    (hS : ForsSlots ρ P tree leaf ch (32 * h + b) sec sib)
    (hfw0 : ρ (.fw (2 * ch)) = gpow b) (hfw1 : ρ (.fw (2 * ch + 1)) = gpow h)
    (hfq : ∀ z < 6, ρ (.fq ch z) = word (beWordN h 5 z) 0)
    (hacc0 : ρ (.acc (spCellOf ch) (2 * ch)) =
      (spAccTerm (spCellOf ch) (2 * ch) (spMdBits ch 0 b (spCellOf ch))).eval ρ)
    (hacc0' : spCrosses ch = true → ρ (.acc (spCellOf ch + 1) (2 * ch)) =
      (spAccTerm (spCellOf ch + 1) (2 * ch) (spMdBits ch 0 b (spCellOf ch + 1))).eval ρ)
    (hacc1 : ρ (.acc (spCellOf ch) (2 * ch + 1)) =
      (spAccTerm (spCellOf ch) (2 * ch + 1) (spMdBits ch 1 h (spCellOf ch))).eval ρ)
    (hc0t : (ρ (.c 0)).limb 2 = 0) (hTt : ((spT0 spForsType).eval ρ).limb 2 = 0)
    (hroott : ∀ k, ((spRoot k).eval ρ).limb 2 = 0) :
    Cmd.SatList rd ρ (spForsTree ch) := by
  have hlowA : ∀ z ≤ 5, (addK (spForsK ch (beWordN b 0 z) z) (sv (.fq ch z))).eval ρ =
      word (z * 2 ^ 24 + beWordN ((ch * 2 ^ 10 + h * 2 ^ 5 + b) / 2 ^ z) 0 0) 0 := fun z hz => by
    rw [addK_eval]
    show word (spForsK ch (beWordN b 0 z) z) 0 + ρ (.fq ch z) = _
    rw [hfq z (by omega)]
    exact forsLow_addr (by omega) (by omega) (by omega)
  have hhighA : ∀ z, 5 ≤ z → z ≤ 10 → (kn (spForsK ch (beWordN h 5 z) z) : Tm SphName).eval ρ =
      word (z * 2 ^ 24 + beWordN ((ch * 2 ^ 10 + h * 2 ^ 5 + b) / 2 ^ z) 0 0) 0 := fun z h1 h2 =>
    forsHigh_addr (b := b) (by omega) (by omega) h1 h2
  simp only [spForsTree, Cmd.satList_cons, Cmd.satList_nil, and_true]
  refine ⟨match_arm (by simp [spArms]; omega) hfw0 ?_, match_arm (by simp [spArms]; omega) hfw1 ?_⟩
  · rw [List.getElem_map, List.getElem_range]
    simp only [spForsLowArm, spAccEq, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true]
    refine ⟨⟨?_, hacc0⟩, ?_⟩
    · rw [spForsLow, Cmd.satList_unroll]
      intro z _ hz
      have hz' : z < 6 := hz
      by_cases h0 : z = 0
      · subst h0
        simp only [↓reduceIte, Cmd.satList_cons, Cmd.satList_nil, and_true]
        refine th_one_sat_of (by rw [hlowA 0 (Nat.zero_le 5)]; rfl) hS.secT ?_
          (thWords_tops hc0t hTt (by rw [hlowA 0 (Nat.zero_le 5)]; rfl) rfl rfl rfl rfl (hS.secZ _) (hS.secZ _) rfl
            rfl) (hS.curZ _) (hS.curZ _)
        rw [hlowA 0 (Nat.zero_le 5)]
        have hl := forsNode_pre hP tree leaf ch (32 * h + b) 0 (x := sec) (by rw [← hS.secV, length_slotValue]; omega)
        rw [pow_zero, Nat.div_one] at hl
        have hc0 := hS.cur 0 (by omega)
        simp only [Nat.mul_zero, Nat.zero_add] at hc0
        show slotValue (ρ (.fcur ch 0)) (ρ (.fcur ch 1)) =
          kstep (thPre (ρ (.c 0)) _ _) (slotValue (ρ (.fsec ch 0)) (ρ (.fsec ch 1)))
        rw [fors_pre hc hch hh hb (z := 0) (by omega), hc0, hS.secV]
        exact hl
      · obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Cmd.satList_cons, Cmd.satList_nil, and_true]
        refine fors_node_holds hch hP hc hh hb hS (by omega) (hlowA (z + 1) (by omega)) ?_ ?_ hc0t hTt hroott
        · have hz5 : z < 5 := by omega
          rw [Nat.add_sub_cancel]
          interval_cases z <;> omega
        · rw [ite_eq_right (show z + 1 ≠ spHeight from fun e => by simp [spHeight] at e; omega)]
          rfl
    · split
      · simp only [Cmd.satList_cons, Cmd.satList_nil, and_true]
        exact hacc0' (by assumption)
      · trivial
  · rw [List.getElem_map, List.getElem_range]
    simp only [spForsHighArm, spForsHigh, spAccEq, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil,
      and_true, Cmd.satList_unroll]
    refine ⟨⟨fun z _ hz => hfq z hz, fun z h1 h2 => ?_⟩, hacc1⟩
    have h1' : 6 ≤ z := h1
    have h2' : z < 11 := h2
    obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    have hz5 : 5 ≤ z := by omega
    have hz10 : z < 10 := by omega
    refine fors_node_holds hch hP hc hh hb hS hz10 (hhighA (z + 1) (by omega) (by omega)) ?_ ?_ hc0t hTt hroott
    · rw [show z + 1 - 1 - spHalf = z - 5 by show z + 1 - 1 - 5 = z - 5; omega]
      interval_cases z <;> omega
    · by_cases ht : z + 1 = spHeight
      · rw [ite_eq_left ht, ite_eq_left ht]
        rfl
      · rw [ite_eq_right ht, ite_eq_right ht]
        rfl

/-! ## The FORS key -/

/-- **The FORS key's rows, honestly**: with the grid's edges in `K`, the state cells the honest states
of the key's input `[c0, tr] ‖ grid ‖ padding` and the bottom layer's signed slot the truncated hash
of the key row's prefix and the grid's 16 values, `key_blocks`' two rows and the last hold
(`sp_fors_key` back). -/
theorem sph_fors_key_holds (hre0 : IsInK (ρ (.re 0))) (hre1 : IsInK (ρ (.re 1)))
    (hst : ∀ k < 13 * 2, ρ (.fk k) =
      keyStates (ρ (.c 0) :: (spT0 spRootsType).eval ρ :: forsKeyCells fun k => (spRoot k).eval ρ) k)
    (hsig : placedBytes 0 (ρ (.signed 0 0)) (ρ (.signed 0 1)) =
      kHash (thPre (ρ (.c 0)) ((spT0 spRootsType).eval ρ) (word 0 0) ++
        (List.range 16).flatMap (gridValue fun k => (spRoot k).eval ρ)))
    (hc0t : (ρ (.c 0)).limb 2 = 0) (hTr : ((spT0 spRootsType).eval ρ).limb 2 = 0)
    (hroott : ∀ k, ((spRoot k).eval ρ).limb 2 = 0) (hs0 : (ρ (.signed 0 0)).limb 2 = 0)
    (hs1 : (ρ (.signed 0 1)).limb 2 = 0) :
    Cmd.SatList rd ρ spForsKey := by
  have h19 : spRootCells = 19 := rfl
  have e : keyBlocks (sv (.c 0)) (spT0 spRootsType) spRoot spFk 2 =
      keyBlocks (sv (.c 0)) (spT0 spRootsType) spForsGrid spFk 2 :=
    keyBlocks_congr fun k hk => by rw [spForsGrid, ite_eq_left (by omega)]
  set st : ℕ → E := fun k => (spRoot k).eval ρ with hstd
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
  have hB : (thPre ((sv (.c 0)).eval ρ) ((spT0 spRootsType).eval ρ) (st 0) ++
      (List.range 16).flatMap (gridValue st)).length / rate + 1 = 3 := by
    rw [List.length_append, length_thPre, length_flatMap_range (length_gridValue st)]
    rfl
  have hpre : thPre ((sv (.c 0)).eval ρ) ((spT0 spRootsType).eval ρ) (st 0) =
      thPre (ρ (.c 0)) ((spT0 spRootsType).eval ρ) (word 0 0) := by
    unfold thPre
    rw [show (st 0).limb 0 = (word 0 0).limb 0 from yW_mul_limb0 hre0]
    rfl
  have hlast : placedBytes 0 (ρ (.signed 0 0)) (ρ (.signed 0 1)) =
      outputValue (absorbChunks (2 + 1) zeroState
        (cellsBytes ((sv (.c 0)).eval ρ :: (spT0 spRootsType).eval ρ :: forsKeyCells st))) := by
    rw [keyHash (forsKey_input _ _ h18) hB, hpre, hsig]
  obtain ⟨hblocks, hL⟩ := keyRows_holds (rd := rd) (ρ := ρ) (c0 := sv (.c 0)) (t := spT0 spRootsType)
    (grid := spForsGrid) (state := spFk) (G := forsKeyCells st) (n := 2) (by decide) hG hc0t hTr
    (cellsPad_limb2 hroott forsPad_limb2 19) (fun k hk => hst k hk)
    (fl := .mk { outTwo := true, place := some 0 }) (insL := spForsKeyLastIns.map (Tm.eval ρ))
    (o0 := ρ (.signed 0 0)) (o1 := ρ (.signed 0 1)) rfl rfl rfl hLin hs0 hs1 hlast
  rw [spForsKey_eq, e, Cmd.satList_append]
  exact ⟨hblocks, keccak_sat (by rfl) (by rfl) hL, trivial⟩

end
end LeanVM.Guest.B1.Sig
