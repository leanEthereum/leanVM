/-
  LeanVM.Guest.B1.Sig.XmssSoundW

  leanXMSS's path from the guest's four windows: the leaf index their arms spell, and each node's
  hash as `kstep` over its prefix.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.XmssWots
public import LeanVM.Guest.B1.Sig.Addr
public import LeanVM.Guest.B1.Sig.ClaimHint
public import LeanVM.Guest.B1.Sig.ThRow
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The windows and the path

`xWindow w` range checks the word `windows[w]` and dispatches on it: arm `b` (`xWindowArm`) holds
the window's eight nodes (`xNodeCmd`, one `th_node` row each, the node's address cell the arm's
constant plus the `q` cells of the windows above), the pins of the `q` cells of the nodes it
shares with the windows below, and `his[w] = his[w + 1] x^8 + b`.

* `xWindows_sound`: with the four arms `k w`, the leaf index is `e = ∑ 2^(8 w) k w`, `his[w]` is
  `e >> 8 w` (`word`), and node `z + 1`'s value is `kstep` over `xNodePre` of the node `z`'s value
  and the sibling `z`'s, ordered by bit `z` of `e`; the root, the last node's value, is
  the claim's root (`xNodeVal_root`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

/-- The value of node `z` of the path: the slot `cur[2 z..2 z + 2]` for `z ≤ 31`, and the root
`place_8` writes into the digest input's cells `dg[2]`, `dg[3]`. -/
def xNodeVal (ρ : XName → E) (z : ℕ) : List UInt8 :=
  if z < 32 then slotValue (ρ (.cur (2 * z))) (ρ (.cur (2 * z + 1)))
  else placedBytes 4 [(xDg2).eval ρ, (xDg3).eval ρ]

/-- The value of sibling `z`. -/
def xSibl (ρ : XName → E) (z : ℕ) : List UInt8 := slotValue (ρ (.sib (2 * z))) (ρ (.sib (2 * z + 1)))

namespace PathW

variable {rd : Reader} {ρ : XName → E}

/-! ## The windows -/

/-- **A window's dispatch** takes an arm below `256`. -/
theorem win_arm {w : ℕ} (h : Cmd.SatList rd ρ (xWindow w)) :
    ∃ b < 256, Cmd.SatList rd ρ (xWindowArm w b) := by
  simp only [xWindow, Cmd.SatList] at h
  have hm := h.2.1
  simp only [Cmd.Sat, Tm.eval] at hm
  obtain ⟨i, hi, -, hs⟩ := (Cmd.satArms_iff 0 _).mp hm
  simp only [List.length_map, List.length_range] at hi
  exact ⟨i, hi, by simpa using hs⟩

/-- An arm's last command pins `his[w]`. -/
theorem arm_his {w b : ℕ} (h : Cmd.SatList rd ρ (xWindowArm w b)) :
    ρ (.his w) = (hisTerm w b).eval ρ := by
  rw [xWindowArm, Cmd.satList_append] at h
  simpa [Cmd.SatList, Cmd.Sat, Tm.eval] using h.2

/-- An arm's node rows. -/
theorem arm_node {w b s : ℕ} (h : Cmd.SatList rd ρ (xWindowArm w b)) (h1 : 1 ≤ s) (h8 : s ≤ 8) :
    Cmd.Sat rd ρ (xNodeCmd w b s) := by
  rw [xWindowArm, Cmd.satList_append, lxLevels, Cmd.satList_append, Cmd.satList_unroll] at h
  exact (h.1.1 s h1 (by omega)).1

/-- **An arm's pins**: arm `b` of window `w ≥ 1` pins its `q` cell of node `z ≤ 8 w` to the part of
the node's address word its window gives. -/
theorem arm_pin {w b z : ℕ} (h : Cmd.SatList rd ρ (xWindowArm w b)) (hw : w ≠ 0) (h1 : 1 ≤ z)
    (h8 : z ≤ 8 * w) : ρ (.q (4 * w * (w - 1) + z - 1)) = wordN (beW (b * 2 ^ (8 * w - z))) := by
  rw [xWindowArm, Cmd.satList_append, lxLevels, Cmd.satList_append] at h
  simp only [hw, ↓reduceIte, Cmd.satList_unroll] at h
  have := (h.1.2 z h1 (by omega)).1
  simp only [Cmd.Sat, Tm.eval] at this
  exact this

/-- **The index shifts**: with every window's arm `k w < 256`, `his[w]` is the leaf index above bit
`8 w`. -/
theorem his_eq {k : ℕ → ℕ} (hk : ∀ w < 4, k w < 256)
    (hp : ∀ w < 4, ρ (.his w) = (hisTerm w (k w)).eval ρ) :
    ∀ w < 4, ρ (.his w) =
      eOfNat ((k 0 + 2 ^ 8 * k 1 + 2 ^ 16 * k 2 + 2 ^ 24 * k 3) / 2 ^ (8 * w)) := by
  have k0 := hk 0 (by omega)
  have k1 := hk 1 (by omega)
  have k2 := hk 2 (by omega)
  have k3 := hk 3 (by omega)
  have step : ∀ w < 3, ∀ a, a < 2 ^ 24 → ρ (.his (w + 1)) = eOfNat a →
      ρ (.his w) = eOfNat (2 ^ 8 * a + k w) := by
    intro w hw a ha e
    have hmul : ρ (.his (w + 1)) * word (2 ^ 8) 0 = eOfNat (2 ^ 8 * a) := by
      rw [e, word_eOfNat, mul_comm, eOfNat_two_pow_mul (by omega)]
    rw [hp w (by omega)]
    simp only [hisTerm, show w ≠ 3 by omega, ↓reduceIte]
    split
    · rename_i h0; simp only [Tm.eval, hmul, h0, Nat.add_zero]
    · simp only [Tm.eval, hmul]
      rw [word_eOfNat, eOfNat_add_of_lt (by have := hk w (by omega); omega)]
  have e3 : ρ (.his 3) = eOfNat (k 3) := by
    rw [hp 3 (by omega)]
    simp only [hisTerm, ↓reduceIte]
    simp [Tm.eval, word_eOfNat]
  have e2 := step 2 (by omega) (k 3) (by omega) e3
  have e1 := step 1 (by omega) _ (by omega) e2
  have e0 := step 0 (by omega) _ (by omega) e1
  intro w hw
  interval_cases w
  · rw [e0]; congr 1; omega
  · rw [e1]; congr 1; omega
  · rw [e2]; congr 1; omega
  · rw [e3]; congr 1; omega

/-- Window `w`'s byte of the index `∑ 2^(8 w) k w`. -/
theorem idx_window {k : ℕ → ℕ} (hk : ∀ w < 4, k w < 256) {w : ℕ} (hw : w < 4) :
    (k 0 + 2 ^ 8 * k 1 + 2 ^ 16 * k 2 + 2 ^ 24 * k 3) / 2 ^ (8 * w) % 256 = k w := by
  have k0 := hk 0 (by omega)
  have k1 := hk 1 (by omega)
  have k2 := hk 2 (by omega)
  have k3 := hk 3 (by omega)
  interval_cases w <;> omega

/-- **The bits of the index**: bit `8 w + j` of `e` is bit `j` of the window's arm. -/
theorem testBit_idx {e b w j : ℕ} (hb : e / 2 ^ (8 * w) % 256 = b) (hj : j < 8) :
    e.testBit (8 * w + j) = true ↔ b / 2 ^ j % 2 = 1 := by
  have h1 : e.testBit (8 * w + j) = (e / 2 ^ (8 * w)).testBit j := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have h2 : (e / 2 ^ (8 * w)).testBit j = b.testBit j := by
    rw [← hb, show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
    simp [hj]
  rw [h1, h2, Nat.testBit_eq_decide_div_mod_eq]
  simp

/-! ## A node's address cell -/

theorem eval_foldl (f : ℕ → Tm XName) (c : Tm XName) :
    ∀ l : List ℕ, (l.foldl (fun a u => Tm.add a (f u)) c).eval ρ =
      c.eval ρ + (l.map fun u => (f u).eval ρ).sum
  | [] => by simp
  | a :: l => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [eval_foldl f (.add c (f a)) l]
    simp only [Tm.eval]
    ring

theorem sum_range' {M : Type} [AddCommMonoid M] (g : ℕ → M) :
    ∀ n s : ℕ, ((List.range' s n).map g).sum = ∑ u ∈ Finset.Ico s (s + n), g u
  | 0, s => by simp
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, List.sum_cons, sum_range' g n (s + 1),
      show s + (n + 1) = s + 1 + n by omega,
      Finset.sum_eq_sum_Ico_succ_bot (show s < s + 1 + n by omega)]

/-- The constant of a node's address cell: `z x^40 + be_word(v)` is the two words' sum. -/
theorem node_const_sum {z : ℕ} (hz : z < 256) (v : ℕ) :
    wordN (z * 2 ^ 40 + beW v) = wordN (z * 2 ^ 40) + wordN (beW v) := by
  rw [node_const_xor hz, ← wordN_add, add_comm]

/-- **A node's address cell**: with the windows' arms `k` and the `q` pins, node `8 w + s`'s address
cell is the word of `z x^40 + be_word(e >> z)`. -/
theorem nodeAddr_eval {k : ℕ → ℕ} (hk : ∀ w < 4, k w < 256)
    (hq : ∀ u, 1 ≤ u → u < 4 → ∀ z, 1 ≤ z → z ≤ 8 * u →
      ρ (.q (4 * u * (u - 1) + z - 1)) = wordN (beW (k u * 2 ^ (8 * u - z))))
    {w s : ℕ} (hw : w < 4) (h1 : 1 ≤ s) (h8 : s ≤ 8) :
    (xNodeAddr w (k w) s).eval ρ =
      wordN ((8 * w + s) * 2 ^ 40 +
        beW ((k 0 + 2 ^ 8 * k 1 + 2 ^ 16 * k 2 + 2 ^ 24 * k 3) / 2 ^ (8 * w + s))) := by
  have hz : 8 * w + s < 256 := by omega
  rw [xNodeAddr, eval_foldl (fun u => .v (.q (4 * u * (u - 1) + (8 * w + s) - 1)))
    (.add (cn ((8 * w + s) * 2 ^ 40)) (cn (beW3 (k w / 2 ^ s)))) (List.range' (w + 1) (4 - (w + 1)))]
  rw [sum_range', show w + 1 + (4 - (w + 1)) = 4 by omega]
  have := nodeAddr_word (b := k) hk hw h8 (q := fun u => ρ (.q (4 * u * (u - 1) + (8 * w + s) - 1)))
    (fun u hu1 hu2 => hq u (by omega) hu2 (8 * w + s) (by omega) (by omega))
  simp only [Tm.eval, show beW3 = beW from rfl]
  rw [node_const_sum hz]
  rw [node_const_sum hz] at this
  exact this

/-! ## The hint's cells -/

section Hint

variable {h : Hint} {rn : ℕ}

theorem pBytes_take (h : Hint) : h.pBytes.take 16 =
    leBytes (h.p 0) 4 ++ leBytes (h.p 1) 4 ++ leBytes (h.p 2) 4 ++ leBytes (h.p 3) 4 := by
  rw [Hint.pBytes]
  exact List.take_left' (by simp)

theorem pBytes_drop (h : Hint) : h.pBytes.drop 16 = leBytes (h.p 4) 4 := by
  rw [Hint.pBytes]
  exact List.drop_left' (by simp)

/-- **`EP0`'s bytes**: `claim_cells`'s first cell holds `P`'s first sixteen bytes. -/
theorem xC0_bytes (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) :
    cellBytes ((xC0).eval ρ) = h.pBytes.take 16 := by
  have e01 : ρ (.h 0) + word (2 ^ 32) 0 * ρ (.h 1) = word (h.p 0 + 2 ^ 32 * h.p 1) 0 :=
    hw.pack_p ho (i := 0) (j := 1) (by decide) (by decide)
  have e23 : ρ (.h 2) + word (2 ^ 32) 0 * ρ (.h 3) = word (h.p 2 + 2 ^ 32 * h.p 3) 0 :=
    hw.pack_p ho (i := 2) (j := 3) (by decide) (by decide)
  have p : ∀ i < 5, h.p i < 2 ^ 32 := ho.p
  have hc : (xC0).eval ρ = cellOf (h.p 0 + 2 ^ 32 * h.p 1) (h.p 2 + 2 ^ 32 * h.p 3) := by
    simp only [xC0, xh, xPow, kn, Tm.eval]
    rw [e01, e23, ← y_word, pack_y]
  rw [hc, cellBytes_cellOf (by have := p 0 (by decide); have := p 1 (by decide); omega)
    (by have := p 2 (by decide); have := p 3 (by decide); omega), pBytes_take,
    leBytes_pack32 (p 0 (by decide)), leBytes_pack32 (p 2 (by decide))]
  simp only [List.append_assoc]

/-- The nodes' T cell: `P`'s last four bytes and the type `2`. -/
theorem xTt_eval (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) :
    (xTt).eval ρ = wordN (h.p 4 + 2 ^ 104 * 2) := by
  have h4 : ρ (.h 4) = word (h.p 4) 0 := hw.p 4 (by decide)
  have ht : wordN (guest_const% LX_NODE_TYPE) = tType 2 := by
    simp only [tType, wordN, word]
    norm_num
  simp only [xTt, xh, Tm.eval, h4, ht]
  exact tt_word (ho.p 4 (by decide))

/-- **A node row's prefix**: `P ‖ address 0 0 2 0 z v`, for the address cell of node `z` and the
index above it. -/
theorem node_pre (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) {a : E} {z v : ℕ}
    (hz : z < 256) (ha : a = wordN (z * 2 ^ 40 + beW v)) :
    thPre ((xC0).eval ρ) ((xTt).eval ρ) a = h.pBytes ++ HashSig.address 0 0 2 0 z v :=
  thPre_address (layer := 0) (tree := 0) (type := 2) (keyPair := 0) (xC0_bytes hw ho)
    (tcell_thPre (e := 0) (pBytes_drop h) (ho.p 4 (by decide)) (by norm_num)
      (by rw [xTt_eval hw ho]; simp))
    (by rw [ha]; exact nodeAddr_bytes hz)

/-- **A node's row**: the output cells hold, at the row's place, the step over the node's prefix
of its two slots' values. -/
theorem node_row (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok)
    {a x0 x1 y0 y1 : Tm XName} {outs : List (Tm XName)} {p z v : ℕ} (hz : z < 256)
    (ha : a.eval ρ = wordN (z * 2 ^ 40 + beW v))
    (hrow : (thNode xC0 xTt a [x0, x1] [y0, y1] outs p).Sat rd ρ) :
    placedBytes (placeAt p) (outs.map (Tm.eval ρ)) =
      kstep (h.pBytes ++ HashSig.address 0 0 2 0 z v)
        (slotValue (x0.eval ρ) (x1.eval ρ) ++ slotValue (y0.eval ρ) (y1.eval ρ)) := by
  rw [thNode_sat hrow, node_pre hw ho hz ha]

/-- **The root**: the placed write at byte `8` of `dg[2]`, `dg[3]` holds the claim's root. -/
theorem xNodeVal_root (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) :
    xNodeVal ρ 32 = h.rootBytes := by
  have p : ∀ i < 5, h.p i < 2 ^ 32 := ho.p
  have e34 : ρ (.h 3) + word (2 ^ 32) 0 * ρ (.h 4) = word (h.p 3 + 2 ^ 32 * h.p 4) 0 :=
    hw.pack_p ho (i := 3) (j := 4) (by decide) (by decide)
  have hf : wordN (guest_const% LX_FRAME0) = word (2 ^ 32 * 1701581312) 0 := by
    rw [← word_eq_wordN (by norm_num)]
    norm_num
  have h5 : ρ (.h 5) + word (2 ^ 32 * 1701581312) 0 = word (h.rt + 2 ^ 32 * 1701581312) 0 := by
    rw [show ρ (.h 5) = word h.rt 0 from hw.rt, word_add_word, Nat.xor_comm h.rt,
      two_pow_mul_xor ho.rt, Nat.xor_self, Nat.add_comm]
  have d2 : (xDg2).eval ρ = cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0 := by
    simp only [xDg2, xQ, xh, xPow, kn, Tm.eval]
    rw [e34, show ρ (.h 6) = word h.l0 0 from hw.l0, ← y_word, pack_y]
  have d3 : (xDg3).eval ρ = cellOf h.l1 (h.rt + 2 ^ 32 * 1701581312) := by
    simp only [xDg3, xh, Tm.eval]
    rw [hf, h5, show ρ (.h 7) = word h.l1 0 from hw.l1, ← y_word, pack_y]
  have hrt := ho.rt
  have hb : h.rt + 2 ^ 32 * 1701581312 < 2 ^ 64 := by omega
  have hb0 : h.p 3 + 2 ^ 32 * h.p 4 < 2 ^ 64 := by
    have := p 3 (by decide); have := p 4 (by decide); omega
  simp only [xNodeVal, show ¬ (32 < 32) by omega, ↓reduceIte]
  have hc : cellsBytes [cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * 1701581312)] =
      leBytes (h.p 3 + 2 ^ 32 * h.p 4) 8 ++ (h.rootBytes ++ leBytes 1701581312 4) := by
    simp only [cellsBytes_cons, cellsBytes_nil, cellBytes_cellOf hb0 ho.l0, cellBytes_cellOf ho.l1 hb,
      leBytes_pack32 hrt, List.append_nil, Hint.rootBytes, List.append_assoc]
  have h8 : 2 * (4 : Fin 8).val = 8 := rfl
  rw [d2, d3, placedBytes_cellBytes, hc, h8, List.drop_left' (by simp)]
  exact List.take_left' (by simp [Hint.rootBytes, keccakValueBytes])

/-! ## A node -/

theorem placeAt_zero : placeAt 0 = 0 := rfl

theorem placeAt_eight : placeAt 8 = 4 := rfl

/-- **A node's hash**: in arm `k w` of window `w`, node `z + 1 = 8 w + s`'s value is the step over
its prefix of node `z`'s value and the sibling's, in the order bit `s - 1` of the arm gives. -/
theorem xNode_sound (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) {k : ℕ → ℕ} {e : ℕ}
    (he : e = k 0 + 2 ^ 8 * k 1 + 2 ^ 16 * k 2 + 2 ^ 24 * k 3) (hk : ∀ w < 4, k w < 256)
    (hq : ∀ u, 1 ≤ u → u < 4 → ∀ z, 1 ≤ z → z ≤ 8 * u →
      ρ (.q (4 * u * (u - 1) + z - 1)) = wordN (beW (k u * 2 ^ (8 * u - z))))
    {w s z : ℕ} (hw4 : w < 4) (h1 : 1 ≤ s) (h8 : s ≤ 8) (hz : z + 1 = 8 * w + s)
    (hrow : Cmd.Sat rd ρ (xNodeCmd w (k w) s)) :
    xNodeVal ρ (z + 1) = kstep (xNodePre h.pBytes e (z + 1))
      (if k w / 2 ^ (s - 1) % 2 = 0 then xNodeVal ρ z ++ xSibl ρ z
        else xSibl ρ z ++ xNodeVal ρ z) := by
  subst he
  have hpre : xNodePre h.pBytes (k 0 + 2 ^ 8 * k 1 + 2 ^ 16 * k 2 + 2 ^ 24 * k 3) (z + 1) = h.pBytes ++ HashSig.address 0 0 2 0 (z + 1) ((k 0 + 2 ^ 8 * k 1 + 2 ^ 16 * k 2 + 2 ^ 24 * k 3) / 2 ^ (z + 1)) := rfl
  rw [hpre]
  have haddr := nodeAddr_eval (ρ := ρ) hk hq hw4 h1 h8
  rw [← hz] at haddr
  have hz256 : z + 1 < 256 := by omega
  simp only [xNodeCmd] at hrow
  rw [← hz] at hrow
  have e1 : 2 * (z + 1) - 2 = 2 * z := by omega
  have e2 : 2 * (z + 1) - 1 = 2 * z + 1 := by omega
  simp only [e1, e2] at hrow
  have hzs : xNodeVal ρ z = slotValue (ρ (.cur (2 * z))) (ρ (.cur (2 * z + 1))) := by
    simp [xNodeVal, show z < 32 by omega]
  have hsib : xSibl ρ z = slotValue (ρ (.sib (2 * z))) (ρ (.sib (2 * z + 1))) := rfl
  rw [hzs, hsib]
  by_cases h32 : z + 1 = 32
  · simp only [eq_true h32, ↓reduceIte] at hrow
    simp only [xNodeVal, show ¬ (z + 1 < 32) by omega, ↓reduceIte]
    by_cases hb : k w / 2 ^ (s - 1) % 2 = 0
    · simp only [hb, ↓reduceIte] at hrow ⊢
      have := node_row hw ho hz256 haddr hrow
      simpa only [placeAt_eight, List.map, Tm.eval] using this
    · simp only [hb, ↓reduceIte] at hrow ⊢
      have := node_row hw ho hz256 haddr hrow
      simpa only [placeAt_eight, List.map, Tm.eval] using this
  · simp only [eq_false h32, ↓reduceIte] at hrow
    simp only [xNodeVal, show z + 1 < 32 by omega, ↓reduceIte]
    by_cases hb : k w / 2 ^ (s - 1) % 2 = 0
    · simp only [hb, ↓reduceIte] at hrow ⊢
      have := node_row hw ho hz256 haddr hrow
      simpa only [placeAt_zero, List.map, Tm.eval, slotValue] using this
    · simp only [hb, ↓reduceIte] at hrow ⊢
      have := node_row hw ho hz256 haddr hrow
      simpa only [placeAt_zero, List.map, Tm.eval, slotValue] using this


/-- Node `z + 1` as `xNode_sound` says it, in terms of the bit of `e`. -/
theorem xNode_sound' (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) {k : ℕ → ℕ}
    {e : ℕ} (he : e = k 0 + 2 ^ 8 * k 1 + 2 ^ 16 * k 2 + 2 ^ 24 * k 3) (hk : ∀ w < 4, k w < 256)
    (hq : ∀ u, 1 ≤ u → u < 4 → ∀ z, 1 ≤ z → z ≤ 8 * u →
      ρ (.q (4 * u * (u - 1) + z - 1)) = wordN (beW (k u * 2 ^ (8 * u - z))))
    (harm : ∀ w < 4, Cmd.SatList rd ρ (xWindowArm w (k w))) {z : ℕ} (hz : z < 32) :
    xNodeVal ρ (z + 1) = kstep (xNodePre h.pBytes e (z + 1))
      (if e.testBit z then xSibl ρ z ++ xNodeVal ρ z else xNodeVal ρ z ++ xSibl ρ z) := by
  have hw4 : z / 8 < 4 := by omega
  have hs1 : 1 ≤ z % 8 + 1 := by omega
  have hs8 : z % 8 + 1 ≤ 8 := by omega
  have hz' : z + 1 = 8 * (z / 8) + (z % 8 + 1) := by omega
  have := xNode_sound hw ho he hk hq hw4 hs1 hs8 hz'
    (arm_node (harm _ hw4) hs1 hs8)
  rw [this]
  have hb : e / 2 ^ (8 * (z / 8)) % 256 = k (z / 8) := by
    rw [he]; exact idx_window hk hw4
  have hbit := testBit_idx (j := z % 8) hb (by omega)
  rw [show 8 * (z / 8) + z % 8 = z by omega] at hbit
  by_cases h0 : k (z / 8) / 2 ^ (z % 8 + 1 - 1) % 2 = 0
  · have : ¬ e.testBit z = true := fun t => by
      have := hbit.mp t; simp at h0; omega
    simp only [h0, this, ↓reduceIte, Bool.false_eq_true]
  · have : e.testBit z = true := hbit.mpr (by simp at h0 ⊢; omega)
    simp only [h0, this, ↓reduceIte]

end Hint

end PathW

/-- **leanXMSS's path**: from the four windows' dispatches, the leaf index `e` they spell (`his[w]`
is `e >> 8 w`) and every node's hash: node `z + 1`'s value is the step over its prefix of node `z`'s
value and sibling `z`'s, in the order bit `z` of `e` gives; the root, node `32`, is the claim's
root. -/
theorem xWindows_sound {rd : Reader} {ρ : XName → E} {h : Hint} {rn : ℕ}
    (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok)
    (hsat : Cmd.SatList rd ρ (unroll 0 4 xWindow)) :
    ∃ e < 2 ^ 32, (∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) ∧
      (∀ z < 32, xNodeVal ρ (z + 1) = kstep (xNodePre h.pBytes e (z + 1))
        (if e.testBit z then xSibl ρ z ++ xNodeVal ρ z else xNodeVal ρ z ++ xSibl ρ z)) ∧
      xNodeVal ρ 32 = h.rootBytes := by
  have hwin : ∀ w < 4, ∃ b < 256, Cmd.SatList rd ρ (xWindowArm w b) := fun w hw =>
    PathW.win_arm ((Cmd.satList_unroll _ _ _).mp hsat w (Nat.zero_le _) hw)
  choose! k hk harm using hwin
  have k0 := hk 0 (by omega)
  have k1 := hk 1 (by omega)
  have k2 := hk 2 (by omega)
  have k3 := hk 3 (by omega)
  have hq : ∀ u, 1 ≤ u → u < 4 → ∀ z, 1 ≤ z → z ≤ 8 * u →
      ρ (.q (4 * u * (u - 1) + z - 1)) = wordN (beW (k u * 2 ^ (8 * u - z))) :=
    fun u hu1 hu4 z hz1 hz8 => PathW.arm_pin (harm u hu4) (by omega) hz1 hz8
  refine ⟨k 0 + 2 ^ 8 * k 1 + 2 ^ 16 * k 2 + 2 ^ 24 * k 3, by omega, fun w hw4 => ?_,
    fun z hz => PathW.xNode_sound' hw ho rfl hk hq harm hz, PathW.xNodeVal_root hw ho⟩
  rw [word_eOfNat]
  exact PathW.his_eq hk (fun w hw => PathW.arm_his (harm w hw)) w hw4

end
end LeanVM.Guest.B1.Sig
