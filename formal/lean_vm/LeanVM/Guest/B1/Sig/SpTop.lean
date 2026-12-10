/-
  LeanVM.Guest.B1.Sig.SpTop

  The check's node rows: a node row hashes its child's slot and the hinted sibling in its bit's
  order, and a window of node rows climbs a path.
-/

module

public import LeanVM.Guest.B1.Sig.SpRows
public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SphincsVerify
public import LeanVM.Guest.B1.Sig.SpIndex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Node rows and windows

A node row (`nodeIns`: the QP cells, the window cell, the child's slot, `PAD_NODE`) under `nodeL`
hashes `pre ‖ child ‖ sibling`, under `nodeR` `pre ‖ sibling ‖ child`, the sibling its hinted value
(`nodeCmd_writes`). It writes its output's value into its slot (`writes_slot`) or, the tree's top,
into a stream's window (`writes_sw`).

A window of `n` node rows (`spWindow`) whose rows have the prefixes `pre r` and fit the siblings
`sib r` climbs from the value in its first child slot: row `r` hashes the value so far with
`sib r` in the order of the window's bit `r` (`kNodeWalk`, `sp_window_sound`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-- A node row's cells. -/
theorem cells_nodeIns (c0 c1 cell a b : Tm SphName) (ρ : SphName → E) (c : Fin 13) :
    cells13 ((nodeIns c0 c1 cell a b).map (Tm.eval ρ)) c =
      if c.val = 0 then c0.eval ρ else if c.val = 1 then c1.eval ρ else if c.val = 2 then cell.eval ρ
      else if c.val = 3 then a.eval ρ else if c.val = 4 then b.eval ρ
      else if c.val = 5 then word (2 ^ 32) 0 else if c.val = 8 then word 0 (2 ^ 63) else 0 := by
  fin_cases c <;> rfl

/-- A node's child and sibling in its order: under `nodeL` the child first. -/
def nodeOrder (left : Bool) (u v : List UInt8) : List UInt8 := if left then u ++ v else v ++ u

/-- **A node row hashes its child and its sibling**: with its prefix `pre`, the child's value `u` in
the slot it reads and the hinted sibling `v`, it writes the permutation of `pre ‖ u ‖ v` under
`nodeL`, of `pre ‖ v ‖ u` under `nodeR`. -/
theorem nodeCmd_writes {ρ : SphName → E} {c0 c1 cell a0 a1 : Tm SphName} {outs : List (Tm SphName)}
    {imm : ℕ} {f : KeccakFlags} (hn : f.nodeL = !f.nodeR) {pre u : List UInt8}
    (hp : CmdPre ρ (.keccak (nodeIns c0 c1 cell a0 a1) outs imm f) pre)
    (hu : SlotOf (a0.eval ρ) (a1.eval ρ) u) {v : Vector UInt8 18}
    (hfit : CmdFits ρ (.keccak (nodeIns c0 c1 cell a0 a1) outs imm f) v) :
    KeccakWrites f (keccakF1600 (xorRate zeroState (padBlock (pre ++ nodeOrder f.nodeL u v.toList))))
      (outs.map (Tm.eval ρ)) := by
  obtain ⟨input, hin, hw⟩ := hfit
  have hht : OddTail (cells13 ((nodeIns c0 c1 cell a0 a1).map (Tm.eval ρ))) (a0.eval ρ) (a1.eval ρ)
      (2 ^ 32) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun c hc9 => ?_⟩ <;> rw [cells_nodeIns] <;>
      first | rfl | (simp only [show c.val ≠ 3 ∧ c.val ≠ 0 ∧ c.val ≠ 1 ∧ c.val ≠ 2 ∧ c.val ≠ 4 ∧
        c.val ≠ 5 ∧ c.val ≠ 8 by omega, ite_false])
  have hcells : ∀ (hst : f.start = false) (hd : f.dig = false),
      cellsOf f ((nodeIns c0 c1 cell a0 a1).map (Tm.eval ρ)) =
        cells13 ((nodeIns c0 c1 cell a0 a1).map (Tm.eval ρ)) := by
    intro hst hd
    funext c
    simp [cellsOf, KeccakFlagBits.unread, hst, hd]
  cases hl : f.nodeL
  · have hr : f.nodeR = true := by cases h : f.nodeR <;> simp_all
    obtain ⟨-, hst, -, -, hd, -⟩ := flags_of_nodeR hr
    rw [hcells hst hd, keccakInput_nodeR hr hp hu hht (by simp)] at hin
    rw [← Option.some.inj hin] at hw
    simpa [nodeOrder] using hw
  · obtain ⟨-, hst, -, -, hd, -⟩ := flags_of_nodeL hl
    rw [hcells hst hd, keccakInput_nodeL hl hp hu hht (by simp)] at hin
    rw [← Option.some.inj hin] at hw
    simpa [nodeOrder] using hw

/-! ## A window -/

/-- A node row's flags: `nodeL` at a left child, the shift, a stream write at the tree's top else a
truncated slot. -/
def nodeBits (left : Bool) (sh sw : Option (Fin 8)) : KeccakFlagBits :=
  { odd := true, w0 := true, w1 := true, trunc := sw.isNone, kp := true, nodeL := left, nodeR := !left,
    shift := sh, sw := sw }

theorem nodeBits_valid (left : Bool) (sh sw : Option (Fin 8)) : (nodeBits left sh sw).valid = true := by
  cases left <;> cases sh <;> cases sw <;> rfl

theorem nodeFlags (left : Bool) (sh sw : Option (Fin 8)) :
    (KeccakFlags.ofBits (nodeBits left sh sw)).toKeccakFlagBits = nodeBits left sh sw :=
  ofBits_bits (nodeBits_valid left sh sw)

/-- Row `r`'s child slot in a window from level `lo`: the key's at the tree's first level, else the
slot of the node below. -/
def winIn (l lo r : ℕ) : Tm SphName × Tm SphName :=
  if lo + r = 0 then (sv (.t l 0), sv (.t l 1))
  else (sv (.pt l (2 * (lo + r + 1) - 4)), sv (.pt l (2 * (lo + r + 1) - 3)))

/-- Row `r`'s output: the claim's cells `3`, `4` at the top of the last window, else its slot. -/
def winOut (l lo n r : ℕ) (last : Bool) : List (Tm SphName) :=
  if last && r + 1 == n then [sv (.c 3), sv (.c 4)]
  else [sv (.pt l (2 * (lo + r + 1) - 2)), sv (.pt l (2 * (lo + r + 1) - 1))]

/-- Row `r` of a window. -/
theorem spWindow_row {l lo n : ℕ} {cell : Tm SphName} {last : Bool} {b r : ℕ} (hr : r < n) :
    (spWindow l cell lo n last b).getD r noCmd =
      .keccak (nodeIns (sv (.c 0)) (spCl l) cell (winIn l lo r).1 (winIn l lo r).2) (winOut l lo n r last)
        (2 ^ (9 - n + r) * ((lo + r + 1) * 2 ^ 32 + b / 2 ^ (r + 1)))
        (.ofBits (nodeBits (b / 2 ^ r % 2 == 0) (some ⟨(n - 1 - r) % 8, Nat.mod_lt _ (by decide)⟩)
          (if last && r + 1 == n then some 2 else none))) := by
  unfold spWindow
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]
  simp only [Option.map_some, Option.getD_some, winIn, winOut]
  by_cases h0 : lo + r = 0 <;> by_cases hl : (last && r + 1 == n) = true <;> simp only [h0, hl] <;> rfl

/-- `n` nodes up from `x`: node `r` hashes the value so far and the sibling `sib r` in the order of
`bit r`, over the prefix `pre r`. -/
def kNodeWalk (pre : ℕ → List UInt8) (bit : ℕ → Bool) (sib : ℕ → List UInt8) : ℕ → List UInt8 → List UInt8
  | 0, x => x
  | r + 1, x => kstep (pre r) (nodeOrder (bit r) (kNodeWalk pre bit sib r x) (sib r))

/-- **A window climbs**: when its rows have the prefixes `pre r` and fit the siblings `sib r`, and its
first child slot holds `x`, its last row writes the walk from `x` into its slot, or at the tree's top
into the claim's cells `3`, `4` at byte `4`. -/
theorem sp_window_sound {ρ : SphName → E} {l lo n : ℕ} {cell : Tm SphName} {last : Bool} {b : ℕ}
    (hn : 0 < n) {pre : ℕ → List UInt8}
    (hpre : ∀ r < n, CmdPre ρ ((spWindow l cell lo n last b).getD r noCmd) (pre r))
    {sib : ℕ → Vector UInt8 18}
    (hfit : ∀ r < n, CmdFits ρ ((spWindow l cell lo n last b).getD r noCmd) (sib r))
    {x : List UInt8} (hx : SlotOf ((winIn l lo 0).1.eval ρ) ((winIn l lo 0).2.eval ρ) x) :
    let W := kNodeWalk pre (fun r => b / 2 ^ r % 2 == 0) (fun r => (sib r).toList) n x
    if last then streamWindow 2 (ρ (.c 3)) (ρ (.c 4)) = W
    else SlotOf (ρ (.pt l (2 * (lo + n) - 2))) (ρ (.pt l (2 * (lo + n) - 1))) W := by
  intro W
  have step : ∀ r < n,
      if last && r + 1 == n then streamWindow 2 (ρ (.c 3)) (ρ (.c 4)) =
        kNodeWalk pre (fun r => b / 2 ^ r % 2 == 0) (fun r => (sib r).toList) (r + 1) x
      else SlotOf (ρ (.pt l (2 * (lo + r + 1) - 2))) (ρ (.pt l (2 * (lo + r + 1) - 1)))
        (kNodeWalk pre (fun r => b / 2 ^ r % 2 == 0) (fun r => (sib r).toList) (r + 1) x) := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hp := hpre 0 hr
      have hf := hfit 0 hr
      rw [spWindow_row hr] at hp hf
      have hw := nodeCmd_writes (by rw [nodeFlags]; simp [nodeBits]) hp hx hf
      rw [nodeFlags] at hw
      by_cases hl : (last && 0 + 1 == n) = true
      · rw [ite_eq_left hl]
        simp only [winOut, hl, ite_true, List.map_cons, List.map_nil] at hw
        exact writes_sw (by rw [nodeFlags]; rfl) (by rw [nodeFlags]; simp [nodeBits]) hw
      · rw [ite_eq_right hl]
        simp only [winOut, hl, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil] at hw
        exact writes_slot (by rw [nodeFlags]; rfl) (by rw [nodeFlags]; simp [nodeBits])
          (by rw [nodeFlags]; rfl) (by rw [nodeFlags]; rfl) (by rw [nodeFlags]; simp [nodeBits]) hw
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      rw [ite_eq_right (by simp; omega)] at hprev
      have hin : SlotOf ((winIn l lo (r + 1)).1.eval ρ) ((winIn l lo (r + 1)).2.eval ρ)
          (kNodeWalk pre (fun r => b / 2 ^ r % 2 == 0) (fun r => (sib r).toList) (r + 1) x) := by
        simp only [winIn, show lo + (r + 1) ≠ 0 by omega, ite_false, Tm.eval]
        rwa [show 2 * (lo + (r + 1) + 1) - 4 = 2 * (lo + r + 1) - 2 by omega,
          show 2 * (lo + (r + 1) + 1) - 3 = 2 * (lo + r + 1) - 1 by omega]
      have hp := hpre (r + 1) hr
      have hf := hfit (r + 1) hr
      rw [spWindow_row hr] at hp hf
      have hw := nodeCmd_writes (by rw [nodeFlags]; simp [nodeBits]) hp hin hf
      rw [nodeFlags] at hw
      by_cases hl : (last && r + 1 + 1 == n) = true
      · rw [ite_eq_left hl]
        simp only [winOut, hl, ite_true, List.map_cons, List.map_nil] at hw
        exact writes_sw (by rw [nodeFlags]; rfl) (by rw [nodeFlags]; simp [nodeBits]) hw
      · rw [ite_eq_right hl]
        simp only [winOut, hl, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil] at hw
        exact writes_slot (by rw [nodeFlags]; rfl) (by rw [nodeFlags]; simp [nodeBits])
          (by rw [nodeFlags]; rfl) (by rw [nodeFlags]; rfl) (by rw [nodeFlags]; simp [nodeBits]) hw
  have h := step (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, show lo + (n - 1) + 1 = lo + n by omega] at h
  cases last
  · simpa using h
  · simpa using h

/-! ## A path, window by window -/

theorem length_kNodeWalk {pre : ℕ → List UInt8} {bit : ℕ → Bool} {sib : ℕ → List UInt8} {x : List UInt8}
    (hx : x.length = 18) : ∀ n, (kNodeWalk pre bit sib n x).length = 18
  | 0 => hx
  | _ + 1 => length_outputValue _

/-- **A walk of `a + n` nodes** is `n` nodes from the walk of `a`. -/
theorem kNodeWalk_add (pre : ℕ → List UInt8) (bit : ℕ → Bool) (sib : ℕ → List UInt8) (a : ℕ)
    (x : List UInt8) : ∀ n, kNodeWalk pre bit sib (a + n) x =
      kNodeWalk (fun r => pre (a + r)) (fun r => bit (a + r)) (fun r => sib (a + r)) n
        (kNodeWalk pre bit sib a x)
  | 0 => rfl
  | n + 1 => by
    rw [← Nat.add_assoc, kNodeWalk, kNodeWalk_add pre bit sib a x n]
    rfl

/-- A walk reads its prefixes, bits and siblings below its length only. -/
theorem kNodeWalk_congr {pre pre' : ℕ → List UInt8} {bit bit' : ℕ → Bool} {sib sib' : ℕ → List UInt8}
    (x : List UInt8) : ∀ n, (∀ r < n, pre r = pre' r ∧ bit r = bit' r ∧ sib r = sib' r) →
      kNodeWalk pre bit sib n x = kNodeWalk pre' bit' sib' n x
  | 0, _ => rfl
  | n + 1, h => by
    obtain ⟨e1, e2, e3⟩ := h n (by omega)
    rw [kNodeWalk, kNodeWalk, kNodeWalk_congr x n fun r hr => h r (by omega), e1, e2, e3]

/-- **A climb is a walk of its nodes**: node `z + 1` hashes the value so far and sibling `z` in the
order of the leaf's bit `z`, over `P` and the address of node `leaf / 2^(z + 1)` at height `z + 1`. -/
theorem sp_climb_walk {P : Sphincs.Bytes} (hP : P.length = 18) (l tree leaf : ℕ) (sib : ℕ → List UInt8)
    (hs : ∀ z, (sib z).length = 18) : ∀ (n : ℕ) (x : List UInt8), x.length = 18 →
      Id.run (Sphincs.climb (m := Id) (Sphincs.treeNode (m := Id) keccakF1600 P l tree) x leaf
          ((List.range n).map sib)) =
        kNodeWalk (fun z => P ++ Sphincs.address l tree Sphincs.AddressType.tree 0 (z + 1) (leaf / 2 ^ (z + 1)))
          (fun z => leaf / 2 ^ z % 2 == 0) sib n x
  | 0, _, _ => rfl
  | n + 1, x, hx => by
    have ih := sp_climb_walk hP l tree leaf sib hs n x hx
    unfold Sphincs.climb at ih ⊢
    rw [zipIdx_map_range] at ih ⊢
    rw [List.range_succ, List.map_append, List.foldlM_append, Id.run_bind, ih, List.map_singleton,
      List.foldlM_cons, kNodeWalk]
    have hW := length_kNodeWalk (pre := fun z => P ++ Sphincs.address l tree Sphincs.AddressType.tree 0 (z + 1)
      (leaf / 2 ^ (z + 1))) (bit := fun z => leaf / 2 ^ z % 2 == 0) (sib := sib) hx n
    generalize kNodeWalk _ _ _ n x = W at hW ⊢
    show Id.run (Sphincs.treeNode (m := Id) keccakF1600 P l tree (n + 1) (leaf / 2 ^ (n + 1))
      (if leaf / 2 ^ n % 2 = 0 then W ++ sib n else sib n ++ W)) = _
    by_cases hb : leaf / 2 ^ n % 2 = 0
    · simp only [hb, ↓reduceIte, nodeOrder, beq_self_eq_true]
      exact sp_treeNode_kstep hP l tree _ _ (by simp [hW, hs])
    · simp only [hb, ↓reduceIte, nodeOrder, beq_iff_eq]
      exact sp_treeNode_kstep hP l tree _ _ (by simp [hW, hs])

/-! ## A window's bits -/

/-- `X / 2^k` from `X`'s bits above `n ≥ k` and below. -/
theorem div_split (X n k : ℕ) (hk : k ≤ n) : X / 2 ^ k = 2 ^ (n - k) * (X / 2 ^ n) + X % 2 ^ n / 2 ^ k := by
  conv_lhs => rw [← Nat.div_add_mod X (2 ^ n)]
  rw [show 2 ^ n * (X / 2 ^ n) = 2 ^ k * (2 ^ (n - k) * (X / 2 ^ n)) by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hk], Nat.add_comm,
    Nat.add_mul_div_left _ _ (by positivity), Nat.add_comm]

/-- Bit `r < n` of a window's `n` bits is the number's. -/
theorem bit_window (X n r : ℕ) (hr : r < n) : X % 2 ^ n / 2 ^ r % 2 = X / 2 ^ r % 2 := by
  rw [div_split X n r hr.le, show n - r = (n - r - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm _ 2,
    Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_left]

/-! ## A node row's prefix -/

/-- Layer `l`'s second QP cell: `c[1]`'s limbs, the layer added at lane `2`'s byte `2`. -/
theorem spCl_lanes {ρ : SphName → E} {l : ℕ} (hl : l < 3) :
    (((spCl l).eval ρ).limb 0).lane = ((ρ (.c 1)).limb 0).lane ∧
      (((spCl l).eval ρ).limb 1).lane = ((ρ (.c 1)).limb 1).lane ^^^ UInt64.ofNat (2 ^ 16 * l) := by
  have hk : ∀ n, (K.ofBits n).lane = UInt64.ofNat n := fun _ => rfl
  interval_cases l
  · exact ⟨rfl, UInt64.xor_zero.symm⟩
  · rw [show (spCl 1).eval ρ = ρ (.c 1) + word 0 (2 ^ 16) from rfl, limb_add, limb_add]
    refine ⟨?_, ?_⟩
    · show _ ^^^ (K.ofBits 0).lane = _
      rw [hk]
      exact UInt64.xor_zero
    · show _ ^^^ (K.ofBits (2 ^ 16)).lane = _
      rw [hk, Nat.mul_one]
  · rw [show (spCl 2).eval ρ = ρ (.c 1) + word 0 (2 ^ 17) from rfl, limb_add, limb_add]
    refine ⟨?_, ?_⟩
    · show _ ^^^ (K.ofBits 0).lane = _
      rw [hk]
      exact UInt64.xor_zero
    · show _ ^^^ (K.ofBits (2 ^ 17)).lane = _
      rw [hk, show 2 ^ 16 * 2 = 2 ^ 17 by norm_num]

/-- **A window's node row reads `P` and its node's address**: the QP cells of layer `l`, the window
cell `(x^40 τ + TREE, x^8 w)` with `w` the index above the window, and the immediate give node
`2^(n - 1 - r) w + b / 2^(r + 1)` at height `lo + r + 1`. -/
theorem sp_nodePre {ρ : SphName → E} {P : Sphincs.Bytes} (hP : P.length = 18) {l : ℕ} (hl : l < 3)
    (h00 : (ρ (.c 0)).limb 0 = 0) (h0 : ((ρ (.c 0)).limb 1).lane = littleEndianLane P 0)
    (h1 : ((ρ (.c 1)).limb 0).lane = littleEndianLane P 1)
    (h2 : ((ρ (.c 1)).limb 1).lane = littleEndianLane P 2) {cell : Tm SphName} {tree w : ℕ}
    (hcell : cell.eval ρ = word (2 ^ 40 * tree + 2 ^ 32 * 2) (2 ^ 8 * w)) (ht : tree < 2 ^ 24) {lo n b : ℕ}
    (hn : n ≤ 8) (hb : b < 2 ^ n) (hw : 2 ^ n * (w + 1) ≤ 2 ^ 32) (hz : lo + n < 2 ^ 24) {last : Bool} {r : ℕ}
    (hr : r < n) :
    CmdPre ρ ((spWindow l cell lo n last b).getD r noCmd)
      (P ++ Sphincs.address l tree Sphincs.AddressType.tree 0 (lo + r + 1) (2 ^ (n - 1 - r) * w + b / 2 ^ (r + 1))) := by
  rw [spWindow_row hr]
  obtain ⟨c1a, c1b⟩ := spCl_lanes (ρ := ρ) hl
  have hs : (n - 1 - r) % 8 = n - 1 - r := Nat.mod_eq_of_lt (by omega)
  have hy : b / 2 ^ (r + 1) < 2 ^ (n - 1 - r) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show n - 1 - r + (r + 1) = n by omega]
    exact hb
  have hsw : 2 ^ (n - 1 - r) * w + b / 2 ^ (r + 1) < 2 ^ 32 := by
    have : 2 ^ (n - 1 - r) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have himm : K.ofBits (2 ^ (9 - n + r) * ((lo + r + 1) * 2 ^ 32 + b / 2 ^ (r + 1))) =
      K.ofBits (2 ^ (8 - (n - 1 - r) % 8) * (2 ^ 32 * (lo + r + 1) + b / 2 ^ (r + 1))) := by
    rw [hs, show 9 - n + r = 8 - (n - 1 - r) by omega, Nat.mul_comm (lo + r + 1)]
  have h4 := lane4_node (f := KeccakFlags.ofBits (nodeBits (b / 2 ^ r % 2 == 0)
      (some ⟨(n - 1 - r) % 8, Nat.mod_lt _ (by decide)⟩) (if last && r + 1 == n then some 2 else none)))
    (s := ⟨(n - 1 - r) % 8, Nat.mod_lt _ (by decide)⟩)
    (cells := cells13 ((nodeIns (sv (.c 0)) (spCl l) cell (winIn l lo r).1 (winIn l lo r).2).map (Tm.eval ρ)))
    (w := w) (y := b / 2 ^ (r + 1)) (z := lo + r + 1) (by rw [nodeFlags]; rfl) (by
      show (cell.eval ρ).limb 1 = _
      rw [hcell]
      rfl) himm (by simp only [hs]; exact hy) (by simp only [hs]; exact hsw) (by omega)
  exact rowPrefix_sp hP h00 h0 (c1a.trans h1) (by show (((spCl l).eval ρ).limb 1).lane = _; rw [c1b, h2]) (by omega) ht (by decide) (by decide) (by omega)
    hsw (lane3_kp (by rw [nodeFlags]; rfl) (by
      show (cell.eval ρ).limb 0 = _
      rw [hcell, Nat.add_zero]
      rfl)) (h4.trans (by simp only [hs]))

/-! ## The layers' paths -/

/-- The path's siblings, cut from its bytes. -/
theorem chunks_spPathBytes (vals : SpSlot → Vector UInt8 18) (l : ℕ) :
    Sphincs.chunks (spPathBytes vals l) Sphincs.valueBytes =
      (List.range (Sphincs.layerHeights.getD l 0)).map fun z => (vals (.sib l z)).toList :=
  chunks_valsBytes _ _

/-- **A lower layer's path**: its window over the leaf's five bits, the window cell its tree's,
climbs from the key's slot into `pt_l[8, 9]`. -/
theorem sp_low_path {ρ : SphName → E} {P : Sphincs.Bytes} (hP : P.length = 18) {l : ℕ} (hl : l < 2)
    (h00 : (ρ (.c 0)).limb 0 = 0) (h0 : ((ρ (.c 0)).limb 1).lane = littleEndianLane P 0)
    (h1 : ((ρ (.c 1)).limb 0).lane = littleEndianLane P 1)
    (h2 : ((ρ (.c 1)).limb 1).lane = littleEndianLane P 2) {tree leaf : ℕ} (ht : tree < 2 ^ 24) (hleaf : leaf < 32)
    (hcell : (spLowCell l).eval ρ = word (2 ^ 40 * tree + 2 ^ 32 * 2) (2 ^ 8 * 0))
    {vals : SpSlot → Vector UInt8 18}
    (hfit : ∀ z < 5, CmdFits ρ ((spWindow l (spLowCell l) 0 5 false leaf).getD z noCmd) (vals (.sib l z)))
    {K : List UInt8} (hK : SlotOf (ρ (.t l 0)) (ρ (.t l 1)) K) :
    SlotOf (ρ (.pt l 8)) (ρ (.pt l 9)) (Id.run (Sphincs.climb (m := Id)
      (Sphincs.treeNode (m := Id) keccakF1600 P l tree) K leaf
      (Sphincs.chunks (spPathBytes vals l) Sphincs.valueBytes))) := by
  have hw := sp_window_sound (ρ := ρ) (l := l) (lo := 0) (n := 5) (cell := spLowCell l) (last := false)
    (b := leaf) (by omega)
    (fun r hr => sp_nodePre hP (by omega) h00 h0 h1 h2 hcell ht (by omega) (by omega) (by norm_num)
      (by norm_num) hr) hfit hK
  simp only [Bool.false_eq_true, ↓reduceIte] at hw
  rw [chunks_spPathBytes, show Sphincs.layerHeights.getD l 0 = 5 by interval_cases l <;> rfl,
    sp_climb_walk hP l tree leaf _ (fun _ => by simp) 5 K hK.length]
  rw [kNodeWalk_congr K 5 fun r hr => ⟨?_, rfl, rfl⟩] at hw
  · exact hw
  · simp

/-- **The top layer's path**: its three windows over the leaf's bits `0` to `2`, `3` to `10` and
`11` to `17`, the window cells the index above each, climb from the key's slot to the root, which
the last row writes into the claim's cells `3`, `4` at byte `4`. -/
theorem sp_top_path {ρ : SphName → E} {P : Sphincs.Bytes} (hP : P.length = 18)
    (h00 : (ρ (.c 0)).limb 0 = 0) (h0 : ((ρ (.c 0)).limb 1).lane = littleEndianLane P 0)
    (h1 : ((ρ (.c 1)).limb 0).lane = littleEndianLane P 1)
    (h2 : ((ρ (.c 1)).limb 1).lane = littleEndianLane P 2) {leaf : ℕ} (hleaf : leaf < 2 ^ 18)
    (hcell : ∀ w < 3, (spTopCell w).eval ρ =
      word (2 ^ 40 * 0 + 2 ^ 32 * 2) (2 ^ 8 * (leaf / 2 ^ (spTopLo w + spTopN w))))
    {vals : SpSlot → Vector UInt8 18}
    (hfit : ∀ w < 3, ∀ r < spTopN w, CmdFits ρ
      ((spWindow 2 (spTopCell w) (spTopLo w) (spTopN w) (w == 2) (leaf / 2 ^ spTopLo w % 2 ^ spTopN w)).getD r
        noCmd) (vals (.sib 2 (spTopLo w + r))))
    {K : List UInt8} (hK : SlotOf (ρ (.t 2 0)) (ρ (.t 2 1)) K) :
    streamWindow 2 (ρ (.c 3)) (ρ (.c 4)) = Id.run (Sphincs.climb (m := Id)
      (Sphincs.treeNode (m := Id) keccakF1600 P 2 0) K leaf
      (Sphincs.chunks (spPathBytes vals 2) Sphincs.valueBytes)) := by
  have win : ∀ w < 3, ∀ {x : List UInt8},
      SlotOf ((winIn 2 (spTopLo w) 0).1.eval ρ) ((winIn 2 (spTopLo w) 0).2.eval ρ) x →
      let W := kNodeWalk (fun r => P ++ Sphincs.address 2 0 Sphincs.AddressType.tree 0 (spTopLo w + r + 1)
          (leaf / 2 ^ (spTopLo w + r + 1))) (fun r => leaf / 2 ^ (spTopLo w + r) % 2 == 0)
          (fun r => (vals (.sib 2 (spTopLo w + r))).toList) (spTopN w) x
      if (w == 2) then streamWindow 2 (ρ (.c 3)) (ρ (.c 4)) = W
      else SlotOf (ρ (.pt 2 (2 * (spTopLo w + spTopN w) - 2))) (ρ (.pt 2 (2 * (spTopLo w + spTopN w) - 1))) W := by
    intro w hw x hx
    have hn : spTopN w ≤ 8 := by interval_cases w <;> decide
    have hn0 : 0 < spTopN w := by interval_cases w <;> decide
    have hln : spTopLo w + spTopN w ≤ 18 := by interval_cases w <;> decide
    have hb : leaf / 2 ^ spTopLo w % 2 ^ spTopN w < 2 ^ spTopN w := Nat.mod_lt _ (by positivity)
    have hW : 2 ^ spTopN w * (leaf / 2 ^ (spTopLo w + spTopN w) + 1) ≤ 2 ^ 32 := by
      have e := div_split leaf (spTopLo w + spTopN w) (spTopLo w) (by omega)
      rw [show spTopLo w + spTopN w - spTopLo w = spTopN w by omega] at e
      have h1 : leaf / 2 ^ spTopLo w < 2 ^ 18 := lt_of_le_of_lt (Nat.div_le_self _ _) hleaf
      have h2 : 2 ^ spTopN w ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hn
      rw [Nat.mul_add, Nat.mul_one]
      generalize 2 ^ spTopN w * (leaf / 2 ^ (spTopLo w + spTopN w)) = A at e ⊢
      have hA : A ≤ leaf / 2 ^ spTopLo w := by rw [e]; exact Nat.le_add_right _ _
      omega
    have hs := sp_window_sound (ρ := ρ) (l := 2) (lo := spTopLo w) (n := spTopN w) (cell := spTopCell w)
      (last := w == 2) (b := leaf / 2 ^ spTopLo w % 2 ^ spTopN w) hn0
      (fun r hr => sp_nodePre hP (by omega) h00 h0 h1 h2 (hcell w hw) (by norm_num) hn hb hW
        (by omega) hr) (hfit w hw) hx
    intro W
    have e : kNodeWalk (fun r => P ++ Sphincs.address 2 0 Sphincs.AddressType.tree 0 (spTopLo w + r + 1)
          (2 ^ (spTopN w - 1 - r) * (leaf / 2 ^ (spTopLo w + spTopN w)) +
            leaf / 2 ^ spTopLo w % 2 ^ spTopN w / 2 ^ (r + 1)))
        (fun r => leaf / 2 ^ spTopLo w % 2 ^ spTopN w / 2 ^ r % 2 == 0)
        (fun r => (vals (.sib 2 (spTopLo w + r))).toList) (spTopN w) x = W := by
      refine kNodeWalk_congr x _ fun r hr => ⟨?_, ?_, rfl⟩
      · have := div_split (leaf / 2 ^ spTopLo w) (spTopN w) (r + 1) (by omega)
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.div_div_eq_div_mul, ← Nat.pow_add,
          show spTopN w - (r + 1) = spTopN w - 1 - r by omega] at this
        rw [show spTopLo w + r + 1 = spTopLo w + (r + 1) by omega, this]
      · rw [bit_window _ _ _ hr, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    rw [← e]
    exact hs
  -- the three windows
  have w0 := win 0 (by omega) hK
  simp only [show spTopLo 0 = 0 from rfl, show spTopN 0 = 3 from rfl, show ((0 : ℕ) == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at w0
  have w1 := win 1 (by omega) w0
  simp only [show spTopLo 1 = 3 from rfl, show spTopN 1 = 8 from rfl, show ((1 : ℕ) == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte] at w1
  have w2 := win 2 (by omega) w1
  simp only [show spTopLo 2 = 11 from rfl, show spTopN 2 = 7 from rfl, show ((2 : ℕ) == 2) = true from rfl,
    ↓reduceIte] at w2
  rw [w2, chunks_spPathBytes, show Sphincs.layerHeights.getD 2 0 = 3 + 8 + 7 from rfl,
    sp_climb_walk hP 2 0 leaf _ (fun _ => by simp) _ K hK.length, kNodeWalk_add, kNodeWalk_add]

end
end LeanVM.Guest.B1.Sig
