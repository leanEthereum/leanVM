/-
  LeanVM.Guest.B1.Sig.XmssPathSem

  What `verify_lean_xmss`'s reference function checks of the Merkle path, on its names: each
  window's arm, its nodes up from the window's first one, its sides and the index shift it spells.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSem
import LeanVM.Guest.B1.Sig.SpWotsSem

/-!
# The path, on the names

A node is an 18-byte value, held as the window at byte `2` (a left child) or `4` (a right child)
of its two cells, the window its parent's hash reads it at. The parent of `L` and `R` hashes `P`'s
first cell, its address cell `at_`, `L` from byte `2` and `R` from byte `4` of the next cells: the
truncated hash of those 70 bytes (`lxPair`).

* `lxNodeAt ρ w k r`: the address cell of level `r` of arm `k` of window `w`;
* `sat_lxNode_iff`: a level: from the node's window `1 + b` holding `V`, the parent's window holds
  `lxPair` of `V` and the placed sibling, in the order of `b`;
* `lxUp`: the nodes up a window from its first, `sat_lxArm`: what an arm gives.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

/-- The input cells of a parent's hash, but the last: `P`'s first cell, the address cell, `L`
from byte `2`, then `L`'s last bytes and `R`'s first from byte `4`. -/
def lxPairCells (plo at_ : E) (L R : ℕ) : List E := [plo, at_, wcell 1 L 0, wcell 1 L 1 + wcell 2 R 0]

/-- **A parent**: the truncated hash of the 70 bytes of `lxPairCells` and `R`'s last six. -/
def lxPair (plo at_ : E) (L R : ℕ) : ℕ := hashV (lxPairCells plo at_ L R ++ [wcell 2 R 1]) 70

/-- The parent of `V` and its sibling `S`, `V` the left child at `b = 0`. -/
def lxParent (plo at_ : E) (b V S : ℕ) : ℕ := if b = 0 then lxPair plo at_ V S else lxPair plo at_ S V

/-- The address cell of level `r` of arm `k` of window `w`, on the names. -/
def lxNodeAt (ρ : LxName → E) (w k r : ℕ) : E := (lxNodeAtTm w k r).eval ρ

/-- The sibling of level `r` of arm `k` of window `w`, placed: its value. -/
def lxSibV (ρ : LxName → E) (w k r : ℕ) : ℕ := (valueOf (ρ (.sib w k r 0)) (ρ (.sib w k r 1))).toNat

/-- The nodes up `r` levels of arm `k` of window `w` from its first node `V`. -/
def lxUp (ρ : LxName → E) (w k : ℕ) (V : ℕ) : ℕ → ℕ
  | 0 => V
  | r + 1 => lxParent (ρ .plo) (lxNodeAt ρ w k r) (k / 2 ^ r % 2) (lxUp ρ w k V r) (lxSibV ρ w k r)

variable {rd : Reader} {ρ : LxName → E}

private theorem byteCell_node : byteCell 70 1 = lit lxNodePad := by simp [byteCell, lit, lxNodePad]

private theorem byteCell_last' : byteCell 135 0x80 = lit lxPadLast := by
  simp [byteCell, lit, lxPadLast]

private theorem eval_tz' : tz.eval ρ = 0 := by simp [tz, Tm.eval, word_zero]

theorem lxPair_lt (plo at_ : E) (L R : ℕ) : lxPair plo at_ L R < 2 ^ 144 := hashV_lt _ _

theorem lxUp_lt (w k V : ℕ) (hV : V < 2 ^ 144) : ∀ r, lxUp ρ w k V r < 2 ^ 144
  | 0 => hV
  | r + 1 => by unfold lxUp lxParent; split <;> exact lxPair_lt _ _ _ _

/-- The parent's `KECCAK`, the node and its sibling in the cells it reads. -/
private theorem sat_pair_iff {kw : Fin 8} {at_ : Tm LxName} {l0 l1 r0 r1 : Tm LxName} {o0 o1 : Tm LxName}
    {L R : ℕ} (hR : R < 2 ^ 144) (hl0 : l0.eval ρ = wcell 1 L 0) (hl1 : l1.eval ρ = wcell 1 L 1)
    (hr0 : r0.eval ρ = wcell 2 R 0) (hr1 : r1.eval ρ = wcell 2 R 1) :
    Cmd.Sat rd ρ (.keccakM ([.v .plo, at_, l0, .add l1 r0, .add r1 (tl lxNodePad), tz, tz, tz] ++ lxCap)
      [o0, o1] (.window false kw)) ↔
    [o0.eval ρ, o1.eval ρ] =
      [wcell kw.val (lxPair (ρ .plo) (at_.eval ρ) L R) 0, wcell kw.val (lxPair (ρ .plo) (at_.eval ρ) L R) 1] := by
  have e : ([.v .plo, at_, l0, .add l1 r0, .add r1 (tl lxNodePad), tz, tz, tz] ++ lxCap).map (Tm.eval ρ) =
      lxPairCells (ρ .plo) (at_.eval ρ) L R ++
        [wcell 2 R 1 + byteCell (16 * (lxPairCells (ρ .plo) (at_.eval ρ) L R).length + 6) 1] ++
        List.replicate (7 - (lxPairCells (ρ .plo) (at_.eval ρ) L R).length) 0 ++
        [byteCell 135 0x80, 0, 0, 0, 0] := by
    rw [byteCell_last']
    simp [lxPairCells, lxCap, Tm.eval, tl, hl0, hl1, hr0, hr1, byteCell_node, eval_tz']
  have hl : (lxPairCells (ρ .plo) (at_.eval ρ) L R).length = 4 := rfl
  rw [Cmd.Sat, e, keccakWordsM_short _ _ 6 _ (by simp [lxPairCells]) (by norm_num)
    (lt_of_lt_of_le (wcell_lt hR (by norm_num)) (by norm_num)), hl]
  simp only [lxPair, List.map_cons, List.map_nil]

/-- **A level**: from the node at height `z` in the window `1 + b` holding `V`, its parent's cells
hold the window `s2` of `lxParent` of `V` and the placed sibling. -/
theorem sat_lxNode {w k r z b : ℕ} {at_ : Tm LxName} {s2 : Fin 8} {V : ℕ} (hV : V < 2 ^ 144) (hb : b < 2)
    (h0 : ρ (.node z 0) = wcell (1 + b) V 0) (h1 : ρ (.node z 1) = wcell (1 + b) V 1)
    (h : Cmd.SatList rd ρ (lxNode w k r z b at_ s2)) :
    ρ (.node (z + 1) 0) = wcell s2.val (lxParent (ρ .plo) (at_.eval ρ) b V (lxSibV ρ w k r)) 0 ∧
      ρ (.node (z + 1) 1) = wcell s2.val (lxParent (ρ .plo) (at_.eval ρ) b V (lxSibV ρ w k r)) 1 := by
  have hS : lxSibV ρ w k r < 2 ^ 144 := BitVec.isLt _
  unfold lxNode at h
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp only [ite_true, Cmd.satList_cons, Cmd.satList_nil, and_true] at h
    obtain ⟨hp, hk⟩ := h
    have hp' := sat_lxPlace_iff.mp hp
    simp only [Tm.eval, List.cons.injEq, and_true] at hp'
    have := (sat_pair_iff (L := V) (R := lxSibV ρ w k r) hS (by simpa [Tm.eval] using h0)
      (by simpa [Tm.eval] using h1) (by simpa [Tm.eval, lxSibV] using hp'.1)
      (by simpa [Tm.eval, lxSibV] using hp'.2)).mp hk
    simpa [Tm.eval, lxParent] using this
  · simp only [show (1 : ℕ) ≠ 0 from by decide, ite_false, Cmd.satList_cons, Cmd.satList_nil,
      and_true] at h
    obtain ⟨hp, hk⟩ := h
    have hp' := sat_lxPlace_iff.mp hp
    simp only [Tm.eval, List.cons.injEq, and_true] at hp'
    have := (sat_pair_iff (L := lxSibV ρ w k r) (R := V) hV (by simpa [Tm.eval, lxSibV] using hp'.1)
      (by simpa [Tm.eval, lxSibV] using hp'.2) (by simpa [Tm.eval] using h0)
      (by simpa [Tm.eval] using h1)).mp hk
    simpa [Tm.eval, lxParent] using this

/-- **Arm `k` of window `w`**: the side of its first node, its levels, the next window's side and
the shift it spells. -/
theorem satList_lxArm_iff {w k : ℕ} : Cmd.SatList rd ρ (lxArm w k) ↔
    ρ (.side w) = word (k % 2) 0 ∧
      (∀ r < lxLevels w, Cmd.SatList rd ρ
        (lxNode w k r (7 * w + r) (k / 2 ^ r % 2) (lxNodeAtTm w k r) (lxOutW w k r))) ∧
      (if w = 4 then ρ (.his w) = lit k
        else ρ (.side (w + 1)) = word (k / 2 ^ lxLevels w) 0 ∧
          ρ (.his w) = ρ (.his (w + 1)) * word (2 ^ lxLevels w) 0 + lit (k % 2 ^ lxLevels w)) := by
  simp only [lxArm, Cmd.satList_cons, Cmd.satList_append, Cmd.satList_unroll, zero_le, true_implies]
  split_ifs <;> simp [ref_norm, Tm.eval, tl, tpow, lit_zero', and_assoc, *]

/-- The window of the node at height `7 w + r` of arm `k` of window `w`: the first node's, `1 + k % 2`,
then where each level writes its parent. -/
def lxInWin (w k r : ℕ) : ℕ := if r = 0 then 1 + k % 2 else lxOutWin w k (r - 1)

private theorem lxOutWin_lt {w k r : ℕ} (hk : k < 2 ^ (lxLevels w + 1)) : lxOutWin w k r < 8 := by
  unfold lxOutWin
  have : k / 2 ^ lxLevels w < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at hk; omega
  split_ifs <;> omega

/-- **An arm's nodes**: from its first node in the window `1 + k % 2` holding `V`, the node at
height `7 w + r` holds `lxUp` of `V` up `r` levels, in the window `lxInWin`. -/
theorem sat_lxArm_nodes {w k V : ℕ} (hk : k < 2 ^ (lxLevels w + 1)) (hV : V < 2 ^ 144)
    (h0 : ρ (.node (7 * w) 0) = wcell (1 + k % 2) V 0) (h1 : ρ (.node (7 * w) 1) = wcell (1 + k % 2) V 1)
    (h : Cmd.SatList rd ρ (lxArm w k)) :
    ∀ r ≤ lxLevels w, ρ (.node (7 * w + r) 0) = wcell (lxInWin w k r) (lxUp ρ w k V r) 0 ∧
      ρ (.node (7 * w + r) 1) = wcell (lxInWin w k r) (lxUp ρ w k V r) 1 := by
  have hl := (satList_lxArm_iff.mp h).2.1
  intro r
  induction r with
  | zero => intro _; simpa [lxInWin, lxUp] using And.intro h0 h1
  | succ r ih =>
    intro hr
    obtain ⟨g0, g1⟩ := ih (by omega)
    have hin : lxInWin w k r = 1 + k / 2 ^ r % 2 := by
      unfold lxInWin lxOutWin
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · simp
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), show r - 1 + 1 = r by omega]
    rw [hin] at g0 g1
    have := sat_lxNode (lxUp_lt w k V hV r) (Nat.mod_lt _ (by norm_num)) g0 g1 (hl r (by omega))
    have hw : (lxOutW w k r).val = lxInWin w k (r + 1) := by
      simp only [lxOutW, lxInWin, Nat.add_sub_cancel, ite_eq_right (Nat.succ_ne_zero r)]
      exact Nat.mod_eq_of_lt (lxOutWin_lt hk)
    rw [hw] at this
    simpa [lxUp, lxNodeAt, show 7 * w + (r + 1) = 7 * w + r + 1 by omega] using this

end
end LeanVM.Guest.B1.Sig
