/-
  LeanVM.Guest.B1.Sig.SpTop

  The top layer's last two levels (`sp_top`): the root they reach, written into the claim's cells.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SpRows
public import LeanVM.Guest.CoreKeccak
import LeanVM.Guest.B1.Sig.XmssPath
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.IntervalCases

/-!
# The top window

The top window's dispatch takes the arm `h = spTopH ρ`, the tree index's first byte (`spTop_arm`).
Its two rows are the top layer's nodes at heights `9` and `10`, over the node at height `8` the
token `t[2]` names and the hinted siblings: node `9` at index `h / 2 mod 2`, its children in the
order of `h`'s bit `0`, node `10` at index `0`, in the order of bit `1`; the second writes the
root's 18 bytes into the claim's cells `3` and `4` at byte `4` (`spTop_root`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-- **The top window's dispatch** takes the arm `spTopH ρ < 256`. -/
theorem spTop_arm (h : Cmd.SatList rd ρ spTop) :
    spTopH ρ < 256 ∧ ρ (.win 3) = gen ^ spTopH ρ ∧ Cmd.SatList rd ρ (spTopArm (spTopH ρ)) := by
  simp only [spTop, Cmd.SatList] at h
  have hm := h.1
  simp only [Cmd.Sat, Tm.eval] at hm
  obtain ⟨i, hi, e, hs⟩ := (Cmd.satArms_iff 0 _).mp hm
  simp only [List.length_map, List.length_range] at hi
  rw [zero_add, ← gen_pow_eq_ofK] at e
  have ha : spTopH ρ = i := by rw [spTopH, e, logG_gen_pow_256 hi]
  rw [ha]
  exact ⟨hi, e, by simpa using hs⟩

/-- A node row's address, the top layer's tree `0` at height `z`, index `y`. -/
def spTopAddr (z y : ℕ) : Sphincs.Address := Sphincs.makeAddress 2 0 .tree 0 z y

/-- The parent of `cur` and `sib`, `cur` on the left when `left`. -/
def spOrder (left : Bool) (cur sib : List UInt8) : List UInt8 := if left then cur ++ sib else sib ++ cur

/-- The value of the top layer's node at height `z`, index `y`, over children in that order. -/
def spTopNode (P : Sphincs.PublicParameter) (z y : ℕ) (payload : List UInt8) : List UInt8 :=
  HashSig.littleEndianBytes 18
    (Id.run (Sphincs.Verification.addressedHash (m := Id) keccakF1600 P (spTopAddr z y) payload))

/-! ## The two rows -/

theorem spTreeType_eq : spTreeType = 2 ^ 32 * Sphincs.AddressType.tree.word := by decide

theorem spNodeFlags_facts (l : Bool) (s : ℕ) :
    (spNodeFlags l s).kp = true ∧ (spNodeFlags l s).shift = some (fin8 s) ∧
      (spNodeFlags l s).nodeL = l ∧ (spNodeFlags l s).nodeR = !l ∧ (spNodeFlags l s).more = true := by
  cases l <;> simp [spNodeFlags, KeccakFlags.ofBits, KeccakFlagBits.valid]

/-- The message cells of a top row: `c[0]`, `c2`, the type, the node's padding. -/
theorem spTop_cells (f : KeccakFlags) (hd : f.dig = false) :
    cellsOf f ((spNodeMsgs spC2 (nc spTreeType)).map (Tm.eval ρ)) 0 = ρ (.c 0) ∧
      cellsOf f ((spNodeMsgs spC2 (nc spTreeType)).map (Tm.eval ρ)) 1 = spC2.eval ρ ∧
      cellsOf f ((spNodeMsgs spC2 (nc spTreeType)).map (Tm.eval ρ)) 2 = word spTreeType 0 ∧
      OddTail (cellsOf f ((spNodeMsgs spC2 (nc spTreeType)).map (Tm.eval ρ))) 0 (2 ^ 32) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [cellsOf, cells9, KeccakFlagBits.skips, hd, spNodeMsgs, Tm.eval, nLast, nc, padNode] <;>
    first | rfl | (intros; rfl) | (split <;> rfl)

/-- A top row's input: the address `(2, 0, TREE, 0, z, y)`, the children in the order of `l`. -/
theorem spTop_input {f : KeccakFlags} {l : Bool} {sv : ℕ} (hf : f = spNodeFlags l sv ∨
      (f.kp = true ∧ f.shift = some (fin8 sv) ∧ f.nodeL = l ∧ f.nodeR = !l))
    (hs : sv < 8) {P : Sphincs.PublicParameter} (hq : SpQP (ρ (.c 0)) (spC2.eval ρ) P 2)
    {z y : ℕ} (hy : y < 2 ^ sv) (hz : z < 2 ^ 24) {prev : KeccakState} {v : List UInt8}
    (hv : v.length = 18) {input : KeccakState}
    (hin : keccakInput f (cellsOf f ((spNodeMsgs spC2 (nc spTreeType)).map (Tm.eval ρ)))
      (K.ofBits (2 ^ (8 - sv) * (2 ^ 32 * z + y))) prev v = some input) :
    input = xorRate zeroState (padBlock (spPrefix P (spTopAddr z y) ++
      spOrder l (outputValue prev) v)) := by
  have hf' : f.kp = true ∧ f.shift = some (fin8 sv) ∧ f.nodeL = l ∧ f.nodeR = !l := by
    rcases hf with rfl | hf
    · exact ⟨(spNodeFlags_facts l sv).1, (spNodeFlags_facts l sv).2.1, (spNodeFlags_facts l sv).2.2.1,
        (spNodeFlags_facts l sv).2.2.2.1⟩
    · exact hf
  obtain ⟨hk, hsh, hl, hr⟩ := hf'
  have hd : f.dig = false := by
    cases l
    · exact (flags_of_nodeR hr).2.2.2.2.2.1
    · exact (flags_of_nodeL hl).2.2.2.2.2.1
  obtain ⟨e0, e1, e2, ht⟩ := spTop_cells (ρ := ρ) f hd
  have hsv : (fin8 sv).val = sv := Nat.mod_eq_of_lt hs
  have h8 : 2 ^ sv ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb : 2 ^ sv * 0 + y < 2 ^ 32 := by omega
  have hp := rowPrefix_shift (t := .tree) (e := 0) (τ := 0) (w := 0) (l := 2) (P := P) hk hsh
    (by norm_num) (by norm_num) (by norm_num) (e0 ▸ e1 ▸ hq)
    (by rw [e2]; simp [word, spTreeType_eq]) (by rw [e2]; rfl)
    (by rw [hsv]) (by rw [hsv]; exact hy) (by rw [hsv]; exact hb) hz
  simp only [hsv, Nat.mul_zero, Nat.zero_add] at hp
  cases l
  · rw [spNodeR_input hr hp ht prev hv hin]; rfl
  · rw [spNodeL_input hl hp ht prev hv hin]; rfl

theorem spTopFlags_facts (l : Bool) (s j : ℕ) :
    (spTopFlags l s j).kp = true ∧ (spTopFlags l s j).shift = some (fin8 s) ∧
      (spTopFlags l s j).nodeL = l ∧ (spTopFlags l s j).nodeR = !l ∧
      (spTopFlags l s j).sw = some (fin8 j) := by
  cases l <;> simp [spTopFlags, KeccakFlags.ofBits, KeccakFlagBits.valid]

theorem spNodeFlags_linked (l : Bool) (s : ℕ) : (spNodeFlags l s).linked = true := by
  cases l <;> simp [spNodeFlags, KeccakFlags.ofBits, KeccakFlagBits.valid, KeccakFlagBits.linked]

theorem spTopFlags_linked (l : Bool) (s j : ℕ) : (spTopFlags l s j).linked = true := by
  cases l <;> simp [spTopFlags, KeccakFlags.ofBits, KeccakFlagBits.valid, KeccakFlagBits.linked]

/-- **The top layer's node at height `9`**: the row the first sibling fits continues the node at
height `8` the token `t[2]` names, and its output's value is the node `9` at index `h / 2 mod 2`. -/
theorem spTop_node9 (hrows : rd.rows ≤ 2 ^ 30) {h : ℕ} {P : Sphincs.PublicParameter}
    (hq : SpQP (ρ (.c 0)) (spC2.eval ρ) P 2) {S : KeccakState} (hT : rd.TokenOf (ρ (.t 2)) S)
    {v : List UInt8} (hv : v.length = 18)
    (hf : CmdFitsG rd ρ ((spTopArm h).getD 0 (.eq (nc 0) (nc 0))) v) :
    ∃ p < rd.rows, rd.TokenOf (ρ (.tt h 2)) (rd.out p) ∧
      outputValue (rd.out p) = spTopNode P 9 (h / 2 % 2) (spOrder (h % 2 == 0) (outputValue S) v) := by
  simp only [spTopArm, List.getD_cons_zero, CmdFitsG] at hf
  obtain ⟨p, hp, hK, input, hin, hout⟩ := hf
  have hprev := hK.prev_of_tokenOf hrows hp (spNodeFlags_linked _ _) hT
  rw [hprev, show (9 * 2 ^ 32 + h / 2 % 2) * 2 ^ 7 = 2 ^ (8 - 1) * (2 ^ 32 * 9 + h / 2 % 2) by omega] at hin
  have hi := spTop_input (Or.inl rfl) (by norm_num) hq (by omega) (by norm_num) hv hin
  refine ⟨p, hp, ?_, ?_⟩
  · have := hK.tokenOf_more hp (spNodeFlags_facts _ _).2.2.2.2
    simpa [Tm.eval] using this
  · rw [hout, hi, sp_value _ _ (by cases h % 2 == 0 <;> simp [spOrder, hv])]
    rfl

/-- **The top layer's root**: the second row, over the node at height `9` and the second sibling,
writes the root's value at byte `4` of the claim's cells `3` and `4`. -/
theorem spTop_node10 (hrows : rd.rows ≤ 2 ^ 30) {h : ℕ} {P : Sphincs.PublicParameter}
    (hq : SpQP (ρ (.c 0)) (spC2.eval ρ) P 2) {S : KeccakState} (hT : rd.TokenOf (ρ (.tt h 2)) S)
    {v : List UInt8} (hv : v.length = 18)
    (hf : CmdFitsG rd ρ ((spTopArm h).getD 1 (.eq (nc 0) (nc 0))) v) :
    streamWindow 2 (ρ (.c 3)) (ρ (.c 4)) =
      spTopNode P 10 0 (spOrder (h / 2 % 2 == 0) (outputValue S) v) := by
  simp only [spTopArm, List.getD_cons_succ, List.getD_cons_zero, CmdFitsG] at hf
  obtain ⟨p, hp, hK, input, hin, hout⟩ := hf
  have hprev := hK.prev_of_tokenOf hrows hp (spTopFlags_linked _ _ _) hT
  obtain ⟨hk, hsh, hl, hr, hsw⟩ := spTopFlags_facts (h / 2 % 2 == 0) 0 2
  rw [hprev, show 10 * 2 ^ 32 * 2 ^ 8 = 2 ^ (8 - 0) * (2 ^ 32 * 10 + 0) by omega] at hin
  have hi := spTop_input (Or.inr ⟨hk, hsh, hl, hr⟩) (by norm_num) hq (by norm_num) (by norm_num) hv hin
  have hw := hK.2.2.1
  rw [hsw] at hw
  have hw2 : streamWindow (fin8 2) (ρ (.c 3)) (ρ (.c 4)) = outputValue (rd.out p) := by
    simpa [Tm.eval] using hw.2
  rw [show (fin8 2) = (2 : Fin 8) from rfl] at hw2
  rw [hw2, hout, hi, sp_value _ _ (by cases h / 2 % 2 == 0 <;> simp [spOrder, hv])]
  rfl

end
end LeanVM.Guest.B1.Sig
