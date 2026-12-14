/-
  LeanVM.Guest.B1.Sig.SphincsHonestPath

  `verify_lean_sphincs`'s hypertree paths hold at the honest words.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestFors
import LeanVM.Guest.B1.Sig.SpValues
import Mathlib.Tactic.IntervalCases

/-!
# The hypertree's paths, honestly

Layer `l`'s path climbs from the leaf its call returns (`pathAt`); its slots hold the climb's nodes
and the signature's siblings (`PathSlots`). Then a node row holds (`sph_path_node_holds`), a lower
layer's window holds at its arm (`sph_low_arm_holds`), and so does each top window
(`sph_top_arm_holds`), given its pins.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

/-- Layer `l`'s path node `z` at the leaf index `idx`, from the leaf `v` over the siblings `sib`. -/
def pathAt (P : List UInt8) (l tree idx : ℕ) (v : List UInt8) (sib : ℕ → List UInt8) : ℕ → List UInt8 :=
  climbAt (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P l tree) v idx sib

theorem length_pathAt {P : List UInt8} {l tree idx : ℕ} {v : List UInt8} (hv : v.length = 18)
    {sib : ℕ → List UInt8} (z : ℕ) : (pathAt P l tree idx v sib z).length = 18 := by
  cases z
  · exact hv
  · exact sp_length_outputValue _

variable {rd : Reader} {ρ : SphName → E}

/-- Layer `l`'s path's slots below node `n`: its leaf, its siblings, its nodes `1` to `n - 1`. -/
structure PathSlots (ρ : SphName → E) (l n : ℕ) (P : List UInt8) (tree idx : ℕ) (v : List UInt8)
    (sib : ℕ → List UInt8) : Prop where
  leafV : slotValue (ρ (.leaf l 0)) (ρ (.leaf l 1)) = v
  leafT : SlotTail (ρ (.leaf l 1))
  sibV : ∀ z < n, slotValue (ρ (.sib l (2 * z))) (ρ (.sib l (2 * z + 1))) = sib z
  sibT : ∀ z < n, SlotTail (ρ (.sib l (2 * z + 1)))
  curV : ∀ z, 1 ≤ z → z < n → slotValue (ρ (.cur l (2 * z))) (ρ (.cur l (2 * z + 1))) = pathAt P l tree idx v sib z
  curT : ∀ z, 1 ≤ z → z < n → SlotTail (ρ (.cur l (2 * z + 1)))
  leafZ : ∀ j, (ρ (.leaf l j)).limb 2 = 0
  sibZ : ∀ k, (ρ (.sib l k)).limb 2 = 0
  curZ : ∀ k, (ρ (.cur l k)).limb 2 = 0

theorem PathSlots.spCurZ {l n : ℕ} {P : List UInt8} {tree idx : ℕ} {v : List UInt8} {sib : ℕ → List UInt8}
    (hS : PathSlots ρ l n P tree idx v sib) (k : ℕ) : ((spCur l k).eval ρ).limb 2 = 0 := by
  unfold spCur
  split
  · exact hS.leafZ _
  · exact hS.curZ _

/-- Node `z < n`'s slot, `spCur`: the leaf at `0`, else the node's. -/
theorem PathSlots.cur {l n : ℕ} {P : List UInt8} {tree idx : ℕ} {v : List UInt8} {sib : ℕ → List UInt8}
    (hS : PathSlots ρ l n P tree idx v sib) {z : ℕ} (hz : z < n) :
    slotValue ((spCur l (2 * z)).eval ρ) ((spCur l (2 * z + 1)).eval ρ) = pathAt P l tree idx v sib z ∧
      SlotTail ((spCur l (2 * z + 1)).eval ρ) := by
  by_cases h0 : z = 0
  · subst h0
    exact ⟨hS.leafV, hS.leafT⟩
  · have a : ¬ 2 * z < 2 := by omega
    have b : ¬ 2 * z + 1 < 2 := by omega
    simp only [spCur, a, b, ↓reduceIte]
    exact ⟨hS.curV z (by omega) hz, hS.curT z (by omega) hz⟩

/-- **A path node row holds**: node `z` of layer `l`'s path, its prefix the tree address's at its
height and index. -/
theorem sph_path_node_holds {l z bit : ℕ} (hz : 1 ≤ z) {T A : Tm SphName}
    {out : Option (List (Tm SphName) × Fin 8)} {o0 o1 : Tm SphName} {c : Fin 8}
    (ho : nodeOut (spCur l) z out = ([o0, o1], c)) {P : List UInt8} (hP : P.length = 18) {tree idx n : ℕ}
    {v : List UInt8} (hv : v.length = 18) {sib : ℕ → List UInt8}
    (hS : PathSlots ρ l n P tree idx v sib) (hzn : z ≤ n)
    (hpre : thPre (ρ (.c 0)) (T.eval ρ) (A.eval ρ) =
      P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.tree 0 z (idx / 2 ^ z))
    (ha : (A.eval ρ).limb 1 = 0) (hbit : bit = idx / 2 ^ (z - 1) % 2)
    (hout : placedBytes c (o0.eval ρ) (o1.eval ρ) = pathAt P l tree idx v sib z) (hat : (A.eval ρ).limb 2 = 0)
    (hc0t : (ρ (.c 0)).limb 2 = 0) (hTt : (T.eval ρ).limb 2 = 0) (ho0t : (o0.eval ρ).limb 2 = 0)
    (ho1t : (o1.eval ρ).limb 2 = 0) :
    (spThNode T A (spCur l) (fun k => sv (.sib l k)) z bit out).Sat rd ρ := by
  obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  have e2 : 2 * (z + 1) - 2 = 2 * z := by omega
  have e1 : 2 * (z + 1) - 1 = 2 * z + 1 := by omega
  have hc := hS.cur (z := z) (by omega)
  have hsv := hS.sibV z (by omega)
  have hst := hS.sibT z (by omega)
  have hsz : (sib z).length = 18 := by rw [← hsv]; exact length_slotValue _ _
  rw [Nat.add_sub_cancel] at hbit
  refine spThNode_holds ho ha (by rw [e1]; exact hc.2) (by rw [e1]; exact hst) ?_ hc0t hTt hat hS.spCurZ
    (fun k => hS.sibZ k) ho0t ho1t
  rw [hout, hpre, e2, e1]
  show _ = kstep _ (nodeOrder bit (slotValue ((spCur l (2 * z)).eval ρ) ((spCur l (2 * z + 1)).eval ρ))
    (slotValue (ρ (.sib l (2 * z))) (ρ (.sib l (2 * z + 1)))))
  rw [hc.1, hsv, hbit]
  show Id.run (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 P l tree (z + 1) (idx / 2 ^ (z + 1))
    (if idx / 2 ^ z % 2 = 0 then pathAt P l tree idx v sib z ++ sib z else sib z ++ pathAt P l tree idx v sib z)) = _
  unfold nodeOrder
  have hx : (pathAt P l tree idx v sib z ++ sib z).length = 36 := by
    rw [List.length_append, length_pathAt hv, hsz]
  have hx' : (sib z ++ pathAt P l tree idx v sib z).length = 36 := by
    rw [List.length_append, length_pathAt hv, hsz]
  by_cases hb0 : idx / 2 ^ z % 2 = 0
  · rw [ite_eq_left hb0]
    exact sp_treeNode_kstep hP _ _ _ _ hx
  · rw [ite_eq_right hb0]
    exact sp_treeNode_kstep hP _ _ _ _ hx'

/-! ## A lower layer's window -/

/-- **A lower layer's window holds at its arm `b`**: its five nodes over the leaf index `b mod 32`,
the root into the next layer's signed slot, its index piece and its accumulator. -/
theorem sph_low_arm_holds {l : ℕ} {nArms b : ℕ} (hb : b < nArms) {P : List UInt8}
    (hP : P.length = 18) {tree : ℕ}
    (hc : SpTCell (ρ (.c 0)) ((spTl l).eval ρ) P l tree Sphincs.OverPermutation.AddressType.tree 0)
    {v : List UInt8} (hv : v.length = 18) {sib : ℕ → List UInt8}
    (hS : PathSlots ρ l 5 P tree (b % 32) v sib)
    (hroot : slotValue (ρ (.signed (l + 1) 0)) (ρ (.signed (l + 1) 1)) = pathAt P l tree (b % 32) v sib 5)
    (hwin : ρ (.win l) = gpow b) (hhx : ρ (.hx l) = word (b % 32) 0)
    (hacc : ρ (.acc 1 (32 + l)) = (spAccTerm 1 (32 + l) (b * 2 ^ (8 * (7 - l)))).eval ρ)
    (hc0t : (ρ (.c 0)).limb 2 = 0) (hTt : ((spTl l).eval ρ).limb 2 = 0) (hs0 : (ρ (.signed (l + 1) 0)).limb 2 = 0)
    (hs1 : (ρ (.signed (l + 1) 1)).limb 2 = 0) :
    Cmd.Sat rd ρ (.match_ (sv (.win l)) ((List.range nArms).map (spLowArm l))) := by
  refine match_arm (by simpa using hb) hwin ?_
  rw [List.getElem_map, List.getElem_range]
  simp only [spLowArm, spAccEq, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true]
  refine ⟨?_, hhx, hacc⟩
  rw [spLowPath, Cmd.satList_unroll]
  intro z hz1 hz6
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true]
  have hA : ((kn (z * 2 ^ 24 + beWordN (b % 32) 0 z)) : Tm SphName).eval ρ =
      word (z * 2 ^ 24 + beWordN (b % 32 / 2 ^ z) 0 0) 0 := lowPath_addr b z
  have hpre := hc.node (z := z) (j := b % 32 / 2 ^ z) (by omega)
    (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  rw [← hA] at hpre
  have hbit : b / 2 ^ (z - 1) % 2 = b % 32 / 2 ^ (z - 1) % 2 := by
    have : z < 6 := hz6
    interval_cases z <;> simp <;> omega
  by_cases h5 : z = 5
  · subst h5
    refine sph_path_node_holds (out := some ([sv (.signed (l + 1) 0), sv (.signed (l + 1) 1)], 0))
      (by omega) rfl hP hv hS le_rfl hpre (by rw [hA]; rfl) hbit hroot (by rw [hA]; rfl) hc0t hTt hs0 hs1
  · rw [ite_eq_right h5]
    have hc' := hS.cur (z := z) (by omega)
    refine sph_path_node_holds (out := none) (by omega) rfl hP hv hS (by omega) hpre (by rw [hA]; rfl) hbit
      hc'.1 (by rw [hA]; rfl) hc0t hTt (hS.spCurZ _) (hS.spCurZ _)

/-! ## The top layer's windows -/

/-- **A top window holds at its arm `b`**: its nodes over the top leaf `topLeaf b0 b1 b2`, their
address words the arm's constant plus the `qt` cells, the top node writing the root into `c[3]`,
`c[4]`; its pins, its index piece and its accumulator. -/
theorem sph_top_arm_holds {w : ℕ} (hw : w < 3) {b : ℕ} (hb : b < spTopArms w) {b0 b1 b2 : ℕ}
    (hb0 : b0 < 2 ^ 3) (hb1 : b1 < 2 ^ 8) (hb2 : b2 < 2 ^ 7)
    (hbw : b % 2 ^ spTopN w = if w = 0 then b0 else if w = 1 then b1 else b2)
    {P : List UInt8} (hP : P.length = 18) {tree : ℕ}
    (hc : SpTCell (ρ (.c 0)) ((spTl 2).eval ρ) P 2 tree Sphincs.OverPermutation.AddressType.tree 0)
    {v : List UInt8} (hv : v.length = 18) {sib : ℕ → List UInt8}
    (hS : PathSlots ρ 2 18 P tree (topLeaf b0 b1 b2) v sib)
    (hroot : placedBytes 2 (ρ (.c 3)) (ρ (.c 4)) = pathAt P 2 tree (topLeaf b0 b1 b2) v sib 18)
    (hq1 : ∀ z, 1 ≤ z → z ≤ 3 → ρ (.qt (z - 1)) = word (beWordN b1 3 z) 0)
    (hq2 : ∀ z, 1 ≤ z → z ≤ 11 → ρ (.qt (z + 2)) = word (beWordN b2 11 z) 0)
    (hpins : Cmd.SatList rd ρ ([.eq (sv (.g w)) (kn (be24N (b % 2 ^ spTopN w) (spTopLo w)))] ++
      (if w = 1 then unroll 1 4 fun z => [.eq (sv (.qt (z - 1))) (kn (beWordN b 3 z))]
       else if w = 2 then unroll 1 12 fun z => [.eq (sv (.qt (z + 2))) (kn (beWordN (b % 128) 11 z))]
       else [])))
    (hwin : ρ (.win (w + 2)) = gpow b) (hhx : ρ (.hx (w + 2)) = (spTopIdx w b).eval ρ)
    (hacc : ρ (.acc 1 (34 + w)) = (spAccTerm 1 (34 + w) (b * 2 ^ spTopAt w)).eval ρ)
    (hc0t : (ρ (.c 0)).limb 2 = 0) (hTt : ((spTl 2).eval ρ).limb 2 = 0) (h3 : (ρ (.c 3)).limb 2 = 0)
    (h4 : (ρ (.c 4)).limb 2 = 0) :
    Cmd.Sat rd ρ (.match_ (sv (.win (w + 2))) ((List.range (spTopArms w)).map (spTopArm w))) := by
  refine match_arm (by simpa using hb) hwin ?_
  rw [List.getElem_map, List.getElem_range, spTopArm, spTopWindow, Cmd.satList_append, Cmd.satList_append,
    Cmd.satList_append]
  obtain ⟨hg, hi⟩ := (Cmd.satList_append _ _).mp hpins
  refine ⟨⟨⟨?_, hg⟩, hi⟩, hhx, hacc, trivial⟩
  set L := topLeaf b0 b1 b2 with hLd
  have hL : L < 2 ^ 18 := by simp only [hLd, topLeaf]; omega
  have hpre : ∀ {z : ℕ} {A : Tm SphName}, z < 256 → A.eval ρ = word (z * 2 ^ 24 + beWordN (L / 2 ^ z) 0 0) 0 →
      thPre (ρ (.c 0)) ((spTl 2).eval ρ) (A.eval ρ) =
        P ++ HashSig.address 2 tree Sphincs.OverPermutation.AddressType.tree 0 z (L / 2 ^ z) := fun hz hA => by
    rw [hA]
    exact hc.node hz (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  have hnone : ∀ {z bit : ℕ} {A : Tm SphName}, 1 ≤ z → z < 18 →
      A.eval ρ = word (z * 2 ^ 24 + beWordN (L / 2 ^ z) 0 0) 0 → bit = L / 2 ^ (z - 1) % 2 →
      (spThNode (spTl 2) A (spCur 2) (fun k => sv (.sib 2 k)) z bit none).Sat rd ρ := fun hz1 hz hA hbit =>
    sph_path_node_holds (out := none) hz1 rfl hP hv hS (by omega) (hpre (by omega) hA)
      (by rw [hA]; rfl) hbit (hS.cur (z := _) hz).1 (by rw [hA]; rfl) hc0t hTt (hS.spCurZ _) (hS.spCurZ _)
  rw [Cmd.satList_unroll]
  intro r _ hr
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true]
  have hLb : ∀ {k : ℕ}, L / 2 ^ k % 2 = (b2 * 2 ^ 11 + b1 * 2 ^ 3 + b0) / 2 ^ k % 2 := fun {_} => rfl
  interval_cases w
  · -- window `0`: nodes `1` to `3`, `pa` in their address words
    have e0 : spTopLo 0 = 0 := rfl
    have e3 : spTopN 0 = 3 := rfl
    rw [e3] at hr hbw
    rw [ite_eq_left (show (0 : ℕ) = 0 from rfl), ite_eq_right (show ¬ ((0 : ℕ) = 2 ∧ r + 1 = spTopN 0) by omega),
      e0, e3, Nat.zero_add]
    have hbb : b % 2 ^ 3 = b0 := hbw
    have hb8 : b < 8 := hb
    refine hnone (by omega) (by omega) ?_ ?_
    · show word _ 0 + (ρ (.qt (r + 1 - 1)) + ρ (.qt (r + 1 - 1 + 3))) = _
      rw [hq1 (r + 1) (by omega) (by omega), show r + 1 - 1 + 3 = r + 1 + 2 by omega,
        hq2 (r + 1) (by omega) (by omega), hbb]
      exact topW0_addr hb0 hb1 (by omega)
    · rw [hLb, Nat.add_sub_cancel]
      interval_cases r <;> simp <;> omega
  · -- window `1`: nodes `4` to `11`, `qt` in their address words
    have e0 : spTopLo 1 = 3 := rfl
    have e3 : spTopN 1 = 8 := rfl
    rw [e3] at hr hbw
    rw [ite_eq_right (show ¬ (1 : ℕ) = 0 by omega), ite_eq_left (show (1 : ℕ) = 1 from rfl),
      ite_eq_right (show ¬ ((1 : ℕ) = 2 ∧ r + 1 = spTopN 1) by omega), e0, e3]
    have hbb : b % 2 ^ 8 = b1 := hbw
    have hb8 : b < 256 := hb
    refine hnone (by omega) (by omega) ?_ ?_
    · show word _ 0 + ρ (.qt (3 + r + 1 + 2)) = _
      rw [hq2 (3 + r + 1) (by omega) (by omega), hbb]
      exact topW1_addr hb0 hb1 (by omega) (by omega)
    · rw [hLb, show 3 + r + 1 - 1 = 3 + r by omega]
      interval_cases r <;> simp <;> omega
  · -- window `2`: nodes `12` to `18`, the top one into `c[3]`, `c[4]`
    have e0 : spTopLo 2 = 11 := rfl
    have e3 : spTopN 2 = 7 := rfl
    rw [e3] at hr hbw
    rw [ite_eq_right (show ¬ (2 : ℕ) = 0 by omega), ite_eq_right (show ¬ (2 : ℕ) = 1 by omega), e0, e3]
    have hbb : b % 2 ^ 7 = b2 := hbw
    have hA : ((kn ((11 + r + 1) * 2 ^ 24 + beWordN (b % 2 ^ 7) 11 (11 + r + 1))) : Tm SphName).eval ρ =
        word ((11 + r + 1) * 2 ^ 24 + beWordN (L / 2 ^ (11 + r + 1)) 0 0) 0 := by
      show word _ 0 = _
      rw [hbb]
      exact topW2_addr hb0 hb1 (by omega)
    have hbit : b / 2 ^ r % 2 = L / 2 ^ (11 + r + 1 - 1) % 2 := by
      rw [hLb, show 11 + r + 1 - 1 = 11 + r by omega]
      interval_cases r <;> simp <;> omega
    by_cases h6 : r + 1 = 7
    · rw [ite_eq_left (show (2 : ℕ) = 2 ∧ r + 1 = 7 from ⟨rfl, h6⟩)]
      have e18 : 11 + r + 1 = 18 := by omega
      refine sph_path_node_holds (out := some ([sv (.c 3), sv (.c 4)], 2)) (by omega) rfl hP hv hS
        (by omega) (hpre (by omega) hA) (by rw [hA]; rfl) hbit ?_ (by rw [hA]; rfl) hc0t hTt h3 h4
      rw [e18]
      exact hroot
    · rw [ite_eq_right (show ¬ ((2 : ℕ) = 2 ∧ r + 1 = 7) by omega)]
      exact hnone (by omega) (by omega) hA hbit

end
end LeanVM.Guest.B1.Sig
