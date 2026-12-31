/-
  LeanVM.Guest.B1.Sig.XmssSoundW

  leanXMSS's path from the guest's four windows: the leaf index their arms spell, and each node's
  hash as `kstep` over its prefix.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRows
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The windows and the path

`xWindow w` range checks the word `windows[w]` and dispatches on it: arm `b` (`xWindowArm`) holds
the window's eight nodes (`xNodeCmd`, one `th_node` row each), the pins of the `q` cells of the nodes
it shares with the windows below, and `his[w] = his[w + 1] x^8 + b`.

* `xWindows_index`: the arms are the bytes of one leaf index `e`, and `his[w]` is `e >> 8 w`.
* `xRoot_holds`: the root's word, which the last node's row writes, holds twenty bytes.
* `xWindows_nodes`: node `z + 1`'s value is `kstep` over `xNodePre` of node `z`'s value and sibling
  `z`'s, ordered by bit `z` of `e`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {ρ : XName → E}

/-- The value of node `z` of the path: `cur[z]`'s for `z ≤ 31`, the root's word's at `32`. -/
def xNodeVal (ρ : XName → E) (z : ℕ) : List UInt8 := wordValue ((xNode z).eval ρ)

/-- The value of sibling `z`. -/
def xSibl (ρ : XName → E) (z : ℕ) : List UInt8 := wordValue (ρ (.sib z))

/-! ## A window's arm -/

/-- **A window's dispatch** takes an arm below `256`. -/
private theorem win_arm {w : ℕ} (h : Cmd.SatList rd ρ (xWindow w)) :
    ∃ b < 256, Cmd.SatList rd ρ (xWindowArm w b) := by
  obtain ⟨i, hi, -, hs⟩ := (Cmd.satArms_iff 0 _).mp h.2.1
  simp only [List.length_map, List.length_range] at hi
  exact ⟨i, hi, by simpa using hs⟩

/-- An arm's last command pins `his[w]`. -/
private theorem arm_his {w b : ℕ} (h : Cmd.SatList rd ρ (xWindowArm w b)) :
    ρ (.his w) = (hisTerm w b).eval ρ := by
  rw [xWindowArm, Cmd.satList_append] at h
  exact h.2.1

/-- An arm's node rows. -/
private theorem arm_node {w b s : ℕ} (h : Cmd.SatList rd ρ (xWindowArm w b)) (h1 : 1 ≤ s) (h8 : s ≤ 8) :
    (xNodeCmd w b s).Sat rd ρ := by
  rw [xWindowArm, Cmd.satList_append, lxLevels, Cmd.satList_append, Cmd.satList_unroll] at h
  exact (h.1.1 s h1 (by omega)).1

/-- **An arm's pins**: arm `b` of window `w ≥ 1` pins its `q` cell of node `z ≤ 8 w` to the part of
the node's address word its window gives. -/
private theorem arm_pin {w b z : ℕ} (h : Cmd.SatList rd ρ (xWindowArm w b)) (hw : w ≠ 0) (h1 : 1 ≤ z)
    (h8 : z ≤ 8 * w) : ρ (.q (4 * w * (w - 1) + z - 1)) = wordN (adrsW 0 (b * 2 ^ (8 * w - z))) := by
  rw [xWindowArm, Cmd.satList_append, lxLevels, Cmd.satList_append, ite_eq_right hw, Cmd.satList_unroll, Cmd.satList_unroll] at h
  exact (h.1.2 z h1 (by omega)).1

/-! ## The index -/

/-- **The leaf index**: each window takes the arm of its byte of one index `e`, `his[w]` being
`e >> 8 w`. -/
theorem xWindows_index (hsat : Cmd.SatList rd ρ (unroll 0 4 xWindow)) :
    ∃ e < 2 ^ 32, (∀ w < 4, ρ (.his w) = word (e / 2 ^ (8 * w)) 0) ∧
      ∀ w < 4, Cmd.SatList rd ρ (xWindowArm w (e / 2 ^ (8 * w) % 256)) := by
  have hwin : ∀ w < 4, ∃ b < 256, Cmd.SatList rd ρ (xWindowArm w b) := fun w hw =>
    win_arm ((Cmd.satList_unroll _ _ _).mp hsat w (Nat.zero_le _) hw)
  choose! k hk harm using hwin
  have k0 := hk 0 (by omega)
  have k1 := hk 1 (by omega)
  have k2 := hk 2 (by omega)
  have k3 := hk 3 (by omega)
  have e3 : ρ (.his 3) = word (k 3) 0 := arm_his (harm 3 (by omega))
  have e2 : ρ (.his 2) = word (2 ^ 8 * k 3 + k 2) 0 :=
    (arm_his (harm 2 (by omega))).trans (hisTerm_eval (by omega) (by omega) k2 e3)
  have e1 : ρ (.his 1) = word (2 ^ 8 * (2 ^ 8 * k 3 + k 2) + k 1) 0 :=
    (arm_his (harm 1 (by omega))).trans (hisTerm_eval (by omega) (by omega) k1 e2)
  have e0 : ρ (.his 0) = word (2 ^ 8 * (2 ^ 8 * (2 ^ 8 * k 3 + k 2) + k 1) + k 0) 0 :=
    (arm_his (harm 0 (by omega))).trans (hisTerm_eval (by omega) (by omega) k0 e1)
  refine ⟨2 ^ 8 * (2 ^ 8 * (2 ^ 8 * k 3 + k 2) + k 1) + k 0, by omega, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · interval_cases w
    · rw [e0]; congr 1; omega
    · rw [e1]; congr 1; omega
    · rw [e2]; congr 1; omega
    · rw [e3]; congr 1; omega
  · have : (2 ^ 8 * (2 ^ 8 * (2 ^ 8 * k 3 + k 2) + k 1) + k 0) / 2 ^ (8 * w) % 256 = k w := by
      interval_cases w <;> omega
    rw [this]
    exact harm w hw

/-! ## The nodes -/

/-- **The root's word holds twenty bytes**: the row of node `32` writes it. -/
theorem xRoot_holds {b : ℕ} (h : Cmd.SatList rd ρ (xWindowArm 3 b)) : WordHolds 20 (xRoot.eval ρ) := by
  have key : ∀ {a l r : Tm XName}, (thNode xC0 xTt a l r [xRoot] 0).Sat rd ρ → WordHolds 20 (xRoot.eval ρ) :=
    fun hs ↦ ((eq_valueWord_iff (length_kstep _ _)).mp
      (List.cons.inj ((thNode_iff (.inl rfl) rfl).mp hs).2.2).1).1
  have hrow := arm_node h (s := 8) (by decide) (by decide)
  simp only [xNodeCmd, xNode, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte] at hrow
  split at hrow <;> exact key hrow

/-- **leanXMSS's path**: node `z + 1`'s value is the step over its prefix of node `z`'s value and
sibling `z`'s, in the order bit `z` of the leaf index gives. -/
theorem xWindows_nodes {h : Hint} {rn e : ℕ} (c : XmssWords ρ h rn e)
    (harm : ∀ w < 4, Cmd.SatList rd ρ (xWindowArm w (e / 2 ^ (8 * w) % 256))) :
    ∀ z < 32, xNodeVal ρ (z + 1) = kstep (xNodePre h.pBytes e (z + 1))
      (if e.testBit z then xSibl ρ z ++ xNodeVal ρ z else xNodeVal ρ z ++ xSibl ρ z) := by
  intro z hz
  obtain ⟨w, s, hw, h1, h8, hz'⟩ : ∃ w s, w < 4 ∧ 1 ≤ s ∧ s ≤ 8 ∧ z + 1 = 8 * w + s :=
    ⟨z / 8, z % 8 + 1, by omega, by omega, by omega, by omega⟩
  have hbit := testBit_index e (w := w) (j := s - 1) (by omega)
  rw [show 8 * w + (s - 1) = z by omega] at hbit
  have ha := nodeAddr_eval c.index_lt (fun u hu1 hu4 z hz1 hz8 ↦ arm_pin (harm u hu4) (by omega) hz1 hz8) hw h1 h8
  have hrow := arm_node (harm w hw) h1 h8
  have hcur : (xNode z).eval ρ = ρ (.cur z) := by rw [xNode, ite_eq_right (by omega)]; rfl
  simp only [xNodeCmd] at hrow
  rw [← hz'] at ha
  rw [← hz', Nat.add_sub_cancel] at hrow
  have key : ∀ {l r : Tm XName}, (thNode xC0 xTt (xNodeAddr w (e / 2 ^ (8 * w) % 256) s) l r [xNode (z + 1)] 0).Sat rd ρ →
      xNodeVal ρ (z + 1) = kstep (xNodePre h.pBytes e (z + 1)) (wordValue (l.eval ρ) ++ wordValue (r.eval ρ)) :=
    fun hs ↦ ((eq_valueWord_iff (length_kstep _ _)).mp ((c.node_row (by omega) ha).mp hs).2).2
  rw [show xNodeVal ρ z = wordValue (ρ (.cur z)) from congrArg wordValue hcur, xSibl]
  split at hrow
  · rw [ite_eq_right (by rw [hbit]; omega)]
    simpa only [Tm.eval] using key hrow
  · rw [ite_eq_left (hbit.mpr (by omega))]
    simpa only [Tm.eval] using key hrow

end
end LeanVM.Guest.B1.Sig
