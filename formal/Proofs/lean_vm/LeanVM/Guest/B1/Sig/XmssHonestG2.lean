/-
  LeanVM.Guest.B1.Sig.XmssHonestG2

  `verify_lean_xmss`'s groups at the honest words: the range checks, and each group's dispatch
  with its four chains' rows, its product and its encoding.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestG
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Value.Tower
import LeanVM.Parameters.Generator
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The groups, honestly

Chain `i` in the arm its group's byte takes starts from its digit `d` (`xDigit`): its rows are the
steps `d` to `2`, step `j` hashing the slot holding the walk `j - d` steps past the digit
(`xh_slot_pair`) under the address `xChainPre` and writing the next slot, the last writing the
chain's end where the key's stream reads it (`xh_chainEnd_cells`); at the top digit a chain of the
first two copies its start into `vals`. `xGroups_holds` is the groups' dispatches, the digest's
cells and the digit sum, from a verifying signature, `xGroupRanges_holds` their range checks.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Prover
  LeanVM.Guest.Ref LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Verifier
open HashSig LeanXmss

@[expose] public section

/-! ## Range checks -/

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

/-- **The groups' range checks hold.** -/
theorem xGroupRanges_holds (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) :
    Cmd.SatList rd (xHonestAt rd p pk e m sig) (unroll 0 20 fun g ↦ [xGroupRange g]) := by
  rw [Cmd.satList_unroll]
  intro g _ _
  exact ⟨xh_groupRange hm g, trivial⟩

/-! ## Cells of a chain's rows -/

/-- Every command of a mapped list holds. -/
theorem xh_satList_map {X : Type} {rd : Reader} {ρ : X → E} {α : Type} {F : α → Cmd X} :
    ∀ {l : List α}, (∀ a ∈ l, (F a).Sat rd ρ) → Cmd.SatList rd ρ (l.map F)
  | [], _ => trivial
  | a :: l, h => ⟨h a (by simp), xh_satList_map fun b hb ↦ h b (List.mem_cons_of_mem _ hb)⟩

/-- A slot's two cells hold a value's cells: their top limbs are zero. -/
theorem xh_pair_limb2 {a b : E} {w : List UInt8} (h : [a, b] = bytesCells w) :
    a.limb 2 = 0 ∧ b.limb 2 = 0 := by
  have h' := List.cons.inj h
  have h'' := List.cons.inj h'.2
  rw [h'.1, h''.1]
  exact ⟨rfl, rfl⟩

theorem xh_c0_limb2 : ((xC0 : Tm XName).eval (xHonestAt rd p pk e m sig)).limb 2 = 0 := by
  rw [xh_xC0_cell (xdHint_words (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig))
    (xdHint_ok (pk := pk) (m := m))]
  rfl

theorem xh_tc_limb2 : ((xTc : Tm XName).eval (xHonestAt rd p pk e m sig)).limb 2 = 0 := by
  rw [xh_xTc_word (xdHint_words (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig))
    (xdHint_ok (pk := pk) (m := m)) e.isLt (xh_hhis e rd p pk m sig)]
  exact limb2_wordN _

theorem xh_xaTm_limb2 {i j : ℕ} (hi : i < 256) (hj : j < 256) :
    ((xaTm i j).eval (xHonestAt rd p pk e m sig)).limb 2 = 0 := by
  rw [xh_xaTm_eval hi hj, limb_add, limb2_wordN, limb2_wordN, add_zero]

theorem xh_getD_map_limb2 {f : ℕ → E} (hf : ∀ x, (f x).limb 2 = 0) (L : List ℕ) (i : ℕ) :
    ((L.map f).getD i 0).limb 2 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases L[i]? with _ | x
  · rfl
  · exact hf x

/-- A hinted stream cell has a zero top limb. -/
theorem xh_keyStream_limb2 (v : List UInt8) (i : ℕ) : ((keyStream v).1.getD i 0).limb 2 = 0 := by
  unfold keyStream
  dsimp only
  exact xh_getD_map_limb2 (fun _ ↦ rfl) _ _

theorem xh_st_limb2 (k : ℕ) : (xHonestAt rd p pk e m sig (.st k)).limb 2 = 0 :=
  xh_keyStream_limb2 _ _

/-- The grid's cells have zero top limbs: cell `0` is zero, cells `1` to `97` hinted, cell `98` the edge. -/
theorem xh_xGrid_limb2 {k : ℕ} (hk : k < 99) :
    ((xGrid k : Tm XName).eval (xHonestAt rd p pk e m sig)).limb 2 = 0 := by
  by_cases h0 : k = 0
  · subst h0
    rfl
  by_cases h : k < 98
  · have hne : k ≠ guest_const% LX_LAST - gridStart := by
      show k ≠ 102 - 4
      omega
    simp only [xGrid, h0, hne, ↓reduceIte, Tm.eval]
    exact xh_st_limb2 k
  · obtain rfl : k = 98 := by omega
    have hx : (xGrid 98 : Tm XName) = .add (xEdge 0) (.mul yT (.add (xEdge 1) (xPow 16))) := by
      simp only [xGrid, gridStart]
      rfl
    have h0 := edge_inK (xdEnds pk e m sig) 0
    have h1 := edge_inK (xdEnds pk e m sig) 1
    have hin : IsInK (xHonestAt rd p pk e m sig (.edge 1) + word (2 ^ 16) 0) := by
      refine ⟨?_, ?_⟩
      · rw [limb_add]
        exact (add_zero (0 : K)) ▸ congrArg₂ (· + ·) h1.1 rfl
      · rw [limb_add]
        exact (add_zero (0 : K)) ▸ congrArg₂ (· + ·) h1.2 rfl
    rw [hx]
    simp only [Tm.eval]
    rw [limb_add, ← y_word, y_mul_limb2 hin]
    exact (add_zero (0 : K)) ▸ congrArg₂ (· + ·) h0.2 rfl

/-! ## A chain's row -/

theorem xh_thValue_step {i j : ℕ} (hi : i < 80) (hj : j < 3) {outs : List (Tm XName)} {q : ℕ}
    {x0 x1 : Tm XName} {w : List UInt8} (hw : w.length = 20)
    (hx : [x0.eval (xHonestAt rd p pk e m sig), x1.eval (xHonestAt rd p pk e m sig)] = bytesCells w)
    (hlen : outs.length = placedCells (placeAt q))
    (ho : ∀ x ∈ outs.map (Tm.eval (xHonestAt rd p pk e m sig)), x.limb 2 = 0)
    (hp : placedBytes (placeAt q) (outs.map (Tm.eval (xHonestAt rd p pk e m sig))) =
      kstep (xChainPre (xdP pk) e.val i j) w) :
    (thValue xC0 xTc (xaTm i j) [x0, x1] outs q).Sat rd (xHonestAt rd p pk e m sig) := by
  have hx0 : x0.eval (xHonestAt rd p pk e m sig) = (bytesCells w).getD 0 0 := by rw [← hx]; rfl
  have hx1 : x1.eval (xHonestAt rd p pk e m sig) = (bytesCells w).getD 1 0 := by rw [← hx]; rfl
  have hsv : slotValue (x0.eval (xHonestAt rd p pk e m sig)) (x1.eval (xHonestAt rd p pk e m sig)) = w := by
    unfold slotValue
    rw [hx0, hx1]
    exact placedBytes_bytesCells hw
  have hl := xh_pair_limb2 hx
  refine thValue_sat_of ?_ ?_ hlen ?_ ?_ ho
  · exact chainAddr_shr16 (e := e.val) (by omega) (by omega) (xh_xaTm_eval (by omega) (by omega))
  · rw [hx1]
    exact slotTail_bytesCells w
  · rw [hp, xh_xaTm_pre (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig) (by omega) (by omega),
      hsv]
  · exact thWords_tops xh_c0_limb2 xh_tc_limb2 (xh_xaTm_limb2 (by omega) (by omega)) rfl rfl rfl hl.1 hl.2 rfl rfl

theorem xh_placeAt_chainEndAt {i : ℕ} (hi : 2 ≤ i) : placeAt (chainEndAt i) = gridPlace i := by
  apply Fin.ext
  simp only [placeAt, chainEndAt, gridPlace, show i / 2 ≠ 0 by omega, ↓reduceIte]
  omega

theorem xh_placeAt_zero : placeAt 0 = 0 := by native_decide

theorem xh_placedCells_zero : placedCells 0 = 2 := by
  simp [placedCells, placedCellsAt, keccakValueBytes]

/-- **A chain's end cells** hold its end, the first two chains' in `vals`, the others' in the grid. -/
theorem xh_chainEnd_cells {i : ℕ} (hi : i < 80) :
    placedBytes (placeAt (chainEndAt i)) ((chainEndCells xVals xGrid i).map (Tm.eval (xHonestAt rd p pk e m sig))) =
      xdEnd pk e m sig i := by
  by_cases hi2 : i < 2
  · have h0 : i / 2 = 0 := by omega
    have hc : chainEndAt i = 0 := by simp [chainEndAt, h0]
    have hcells : (chainEndCells xVals xGrid i).map (Tm.eval (xHonestAt rd p pk e m sig)) =
        bytesCells (xdEnd pk e m sig i) := by
      simp only [chainEndCells, h0, ↓reduceIte, List.map_cons, List.map_nil, xVals, Tm.eval]
      show [(bytesCells (xdEnd pk e m sig (2 * i / 2))).getD (2 * i % 2) 0,
        (bytesCells (xdEnd pk e m sig ((2 * i + 1) / 2))).getD ((2 * i + 1) % 2) 0] = _
      rw [show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, show 2 * i % 2 = 0 by omega,
        show (2 * i + 1) % 2 = 1 by omega]
      rfl
    rw [hcells, hc, xh_placeAt_zero]
    exact placedBytes_bytesCells (length_xdEnd pk e m sig hi)
  · have h0 : i / 2 ≠ 0 := by omega
    have := xh_gridValue (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig) (by omega) hi
    rw [← this]
    simp only [chainEndCells, h0, ↓reduceIte, List.map_map, xh_placeAt_chainEndAt (i := i) (by omega),
      gridValue]
    rfl

theorem xh_chainEnd_len {i : ℕ} (hi : i < 80) :
    (chainEndCells xVals xGrid i).length = placedCells (placeAt (chainEndAt i)) := by
  by_cases hi2 : i < 2
  · have h0 : i / 2 = 0 := by omega
    have hc : chainEndAt i = 0 := by simp [chainEndAt, h0]
    rw [hc, xh_placeAt_zero, xh_placedCells_zero]
    simp [chainEndCells, h0]
  · have h0 : i / 2 ≠ 0 := by omega
    simp [chainEndCells, h0, xh_placeAt_chainEndAt (i := i) (by omega)]

theorem xh_chainEnd_limb2 {i : ℕ} (hi : i < 80) :
    ∀ x ∈ (chainEndCells xVals xGrid i).map (Tm.eval (xHonestAt rd p pk e m sig)), x.limb 2 = 0 := by
  intro x hx
  by_cases hi2 : i < 2
  · have h0 : i / 2 = 0 := by omega
    simp only [chainEndCells, h0, ↓reduceIte, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact bytesCells_limb2' _ _
    · exact bytesCells_limb2' _ _
  · have h0 : i / 2 ≠ 0 := by omega
    simp only [chainEndCells, h0, ↓reduceIte, List.map_map, List.mem_map, List.mem_range,
      Function.comp] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have hcnt : placedCells (gridPlace i) = (2 * ((42 + 20 * i) % 16 / 2) + 20 + 15) / 16 := rfl
    exact xh_xGrid_limb2 (by rw [hcnt] at hk; simp only [gridStart]; omega)

/-- **Chain `i` in the arm its group's byte takes**, from its digit `d`. -/
theorem xh_chain_arm {i d : ℕ} (hi : i < 80) (hd : xDigit (xdD pk e m sig) i = d) :
    Cmd.SatList rd (xHonestAt rd p pk e m sig) (xChain i (xdByte pk e m sig (i / 4)) d) := by
  have hd4 : d < 4 := hd ▸ Nat.mod_lt _ (by norm_num)
  have hwalk : ∀ k, xdWalk pk e m sig i k =
      kWalk (xChainPre (xdP pk) e.val i) d k (xdVal sig i) := fun k ↦ by
    unfold xdWalk
    rw [hd]
  have hlen := length_xdWalk pk e m sig hi
  unfold xChain
  by_cases h3 : d = 3
  · subst h3
    rw [wotsChain, ite_eq_left rfl]
    by_cases hi2 : i / 2 = 0
    · rw [ite_eq_left hi2]
      have hend : xdEnd pk e m sig i = xdVal sig i := by
        unfold xdEnd
        rw [hd, Nat.sub_self]
        rfl
      refine ⟨?_, ?_, trivial⟩
      · show xHonestAt rd p pk e m sig (.vals (2 * i)) = xHonestAt rd p pk e m sig (.start (2 * i + 0))
        show (bytesCells (xdEnd pk e m sig (2 * i / 2))).getD (2 * i % 2) 0 =
          (bytesCells (xdVal sig ((2 * i + 0) / 2))).getD ((2 * i + 0) % 2) 0
        rw [show 2 * i / 2 = i by omega, show (2 * i + 0) / 2 = i by omega, hend, Nat.add_zero]
      · show xHonestAt rd p pk e m sig (.vals (2 * i + 1)) = xHonestAt rd p pk e m sig (.start (2 * i + 1))
        show (bytesCells (xdEnd pk e m sig ((2 * i + 1) / 2))).getD ((2 * i + 1) % 2) 0 =
          (bytesCells (xdVal sig ((2 * i + 1) / 2))).getD ((2 * i + 1) % 2) 0
        rw [show (2 * i + 1) / 2 = i by omega, hend]
    · rw [ite_eq_right hi2]
      trivial
  · rw [wotsChain, ite_eq_right h3]
    refine xh_satList_map fun j hj ↦ ?_
    obtain ⟨hdj, hj3⟩ := List.mem_range'_1.mp hj
    have hj3 : j < 3 := by omega
    have hpair := xh_slot_pair (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig) i (j - d)
    dsimp only
    by_cases hl : j + 1 = 3
    · rw [ite_eq_left hl]
      refine xh_thValue_step hi hj3 (length_xdWalk pk e m sig hi _) hpair (xh_chainEnd_len hi)
        (xh_chainEnd_limb2 hi) ?_
      rw [xh_chainEnd_cells hi]
      unfold xdEnd
      rw [hd, hwalk, hwalk, show 3 - d = (j - d) + 1 by omega, kWalk_succ, show d + (j - d) = j by omega]
    · rw [ite_eq_right hl]
      have hpair' := xh_slot_pair (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig) i (j - d + 1)
      rw [show 2 * (j - d + 1) = 2 * (j - d) + 2 by omega,
        show 2 * (j - d) + 2 + 1 = 2 * (j - d) + 3 by omega] at hpair'
      have hl' := xh_pair_limb2 hpair'
      refine xh_thValue_step hi hj3 (length_xdWalk pk e m sig hi _) hpair (by rw [xh_placeAt_zero, xh_placedCells_zero]; rfl) ?_ ?_
      · intro x hx
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hl'.1
        · exact hl'.2
      · simp only [List.map_cons, List.map_nil]
        rw [hpair', xh_placeAt_zero, placedBytes_bytesCells (length_xdWalk pk e m sig hi _), hwalk, hwalk,
          kWalk_succ, show d + (j - d) = j by omega]

/-! ## A group -/

/-- **A match takes the honest arm** `a`, its scrutinee `g^a`. -/
theorem xh_match_honest {c : Tm XName} {arms : List (List (Cmd XName))} {a : ℕ} (ha : a < arms.length)
    (hc : c.eval (xHonestAt rd p pk e m sig) = gen ^ a)
    (h : Cmd.SatList rd (xHonestAt rd p pk e m sig) arms[a]) :
    Cmd.Sat rd (xHonestAt rd p pk e m sig) (.match_ c arms) := by
  show Cmd.SatArms rd _ _ 0 arms
  rw [Cmd.satArms_iff]
  exact ⟨a, ha, by rw [hc, gen_pow_eq_ofK, Nat.zero_add], h⟩

/-- **Group `g`'s arm** at the honest words: its four chains, its product and its encoding. -/
theorem xh_lxGroup {g : ℕ} (hg : g < 20) :
    Cmd.SatList rd (xHonestAt rd p pk e m sig) (lxGroup g (xdByte pk e m sig g)) := by
  rw [lxGroup, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun j _ hj ↦ ?_, (xh_prodTerm g).symm, (xh_encTerm hg).symm, trivial⟩
  have e1 : (4 * g + j) / 4 = g := by omega
  have e2 : (4 * g + j) % 4 = j := by omega
  have h := xh_chain_arm (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig) (i := 4 * g + j)
    (d := xdByte pk e m sig g / 4 ^ (3 - j) % 4) (by omega) (by
      unfold xDigit byteDigit
      rw [e1, e2]
      rfl)
  rw [e1] at h
  exact h

theorem xh_targetW : xTargetW = gen ^ 160 := by
  rw [gen_pow_eq_ofK]
  rfl

/-- **The groups** at the honest words: each dispatch takes the digest's byte, the digest's cells
are the encodings, and a verifying signature's digit sum is the target. -/
theorem xGroups_holds (hv : verifyWithKeccak pk m sig = true) (hidx : sig.fields.leafIndex = e) :
    Cmd.SatList rd (xHonestAt rd p pk e m sig) xGroups := by
  rw [xGroups, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun g _ hg ↦ ⟨xh_match_honest (a := xdByte pk e m sig g)
    (by simpa using xdByte_lt g) rfl ?_, trivial⟩, rfl, rfl, ?_, trivial⟩
  · rw [List.getElem_map, List.getElem_range]
    exact xh_lxGroup hg
  · show gen ^ _ = xTargetW
    rw [xh_targetW]
    exact congrArg _ (xd_check pk e m sig hv hidx).1

end
end LeanVM.Guest.B1.Sig
