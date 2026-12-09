/-
  LeanVM.Guest.B1.Sig.XmssIndex

  `verify_lean_xmss`'s leaf index and address cells, as numbers: the index the path's windows
  spell, the shifts `his[w]` the arms pin, and each address cell as `P`'s last two bytes then the
  statement's address.
-/

module

public import LeanVM.Guest.B1.Sig.XmssPathSem
public import LeanVM.Guest.B1.Sig.LxScheme
import LeanVM.Guest.B1.Sig.SpWotsSem

/-!
# The leaf index and the address cells

The path's windows `K 0, …, K 3` (eight bits, the low seven the window's levels, the high one the
next window's side) and `K 4` (four bits) spell the 32-bit leaf index `lxIndexOf K`, seven bits a
window from the bottom. An address cell holds `P`'s last two bytes, then the 16-byte address
`tweakNat f` from byte `2` (`addressBytes_eq`): its number is `p + 2^16 · tweakNat f`, `p` the
number of `P`'s last two bytes. Field addition is the `xor` of the numbers (`cellNat_add`), and
pieces with disjoint bits add.

* `lxIndexOf`, `lxIndexOf_lt`, `lxIndexOf_div_mod`, `lxIndexOf_div_top`, `lxIndexOf_div_mod_levels`,
  `lxIndexOf_div_mod_eight`: the index and its windows;
* `lx_his_eq`: the shifts the arms pin are the index shifted by `7 w` bits;
* `cellNat_keyed`, `cellNat_lxMsgAddr`, `cellNat_lxLeafAddr`, `cellNat_lxStepAt`,
  `cellNat_lxNodeAt`: the address cells of the message digest, the leaf, the chain steps and the
  path's nodes.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Ref LeanVM.Guest.Value
open LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The leaf index -/

/-- The index from window `w` on, `n` windows below the top one: window `w`'s low seven bits, then
the rest from bit `7`; the top window whole. -/
def lxIdx (K : ℕ → ℕ) : ℕ → ℕ → ℕ
  | w, 0 => K w
  | w, n + 1 => K w % 2 ^ 7 + 2 ^ 7 * lxIdx K (w + 1) n

/-- **The leaf index the windows `K` spell**: the low seven bits of `K 0` to `K 3`, then `K 4`. -/
def lxIndexOf (K : ℕ → ℕ) : ℕ := lxIdx K 0 4

theorem lxIndexOf_eq (K : ℕ → ℕ) : lxIndexOf K =
    K 0 % 2 ^ 7 + 2 ^ 7 * (K 1 % 2 ^ 7 + 2 ^ 7 * (K 2 % 2 ^ 7 + 2 ^ 7 * (K 3 % 2 ^ 7 + 2 ^ 7 * K 4))) :=
  rfl

private theorem lxIdx_lt (K : ℕ → ℕ) : ∀ (n w : ℕ), K (w + n) < 2 ^ 4 → lxIdx K w n < 2 ^ (7 * n + 4)
  | 0, w, h => h
  | n + 1, w, h => by
    have ih := lxIdx_lt K n (w + 1) (by rwa [show w + 1 + n = w + (n + 1) by omega])
    have hm := Nat.mod_lt (K w) (show 0 < 2 ^ 7 by norm_num)
    rw [lxIdx, show 7 * (n + 1) + 4 = 7 + (7 * n + 4) by ring, pow_add]
    generalize 2 ^ (7 * n + 4) = A at ih ⊢
    generalize lxIdx K (w + 1) n = B at ih ⊢
    norm_num at hm ⊢
    omega

/-- The index is below `2^32` when the top window is below `2^4`. -/
theorem lxIndexOf_lt {K : ℕ → ℕ} (h : K 4 < 2 ^ 4) : lxIndexOf K < 2 ^ 32 := lxIdx_lt K 4 0 h

/-- The index shifted by `7 w` bits is the index from window `w` on. -/
theorem lxIndexOf_div (K : ℕ → ℕ) : ∀ w ≤ 4, lxIndexOf K / 2 ^ (7 * w) = lxIdx K w (4 - w)
  | 0, _ => by simp [lxIndexOf]
  | w + 1, hw => by
    rw [show 7 * (w + 1) = 7 * w + 7 by ring, pow_add, ← Nat.div_div_eq_div_mul,
      lxIndexOf_div K w (by omega), show 4 - w = 4 - (w + 1) + 1 by omega, lxIdx,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
      Nat.zero_add]

/-- **Window `w < 4`'s seven bits** of the index are those of `K w`. -/
theorem lxIndexOf_div_mod {K : ℕ → ℕ} {w : ℕ} (hw : w < 4) :
    lxIndexOf K / 2 ^ (7 * w) % 2 ^ 7 = K w % 2 ^ 7 := by
  rw [lxIndexOf_div K w (by omega), show 4 - w = 3 - w + 1 by omega, lxIdx, Nat.add_mul_mod_self_left,
    Nat.mod_mod]

/-- **The index's top four bits** are `K 4`. -/
theorem lxIndexOf_div_top (K : ℕ → ℕ) : lxIndexOf K / 2 ^ 28 = K 4 :=
  lxIndexOf_div K 4 le_rfl

/-- Window `w < 5`'s levels' bits of the index are those of `K w`. -/
theorem lxIndexOf_div_mod_levels {K : ℕ → ℕ} {w : ℕ} (hw : w < 5) :
    lxIndexOf K / 2 ^ (7 * w) % 2 ^ lxLevels w = K w % 2 ^ lxLevels w := by
  by_cases h4 : w = 4
  · subst h4
    rw [show 7 * 4 = 28 from rfl, lxIndexOf_div_top]
  · rw [show lxLevels w = 7 from ite_eq_right h4, lxIndexOf_div_mod (by omega)]

private theorem lxIdx_mod_two (K : ℕ → ℕ) (w : ℕ) : ∀ n, lxIdx K w n % 2 = K w % 2
  | 0 => rfl
  | n + 1 => by
    rw [lxIdx]
    generalize lxIdx K (w + 1) n = B
    norm_num
    omega

/-- **Window `w < 4`'s eight bits**: its seven and the next window's side, when `K w`'s high bit
is the next window's low one. -/
theorem lxIndexOf_div_mod_eight {K : ℕ → ℕ} {w : ℕ} (hw : w < 4) (hK : K w < 2 ^ 8)
    (hc : K w / 2 ^ 7 = K (w + 1) % 2) : lxIndexOf K / 2 ^ (7 * w) % 2 ^ 8 = K w := by
  rw [lxIndexOf_div K w (by omega), show 4 - w = 3 - w + 1 by omega, lxIdx]
  have h2 := lxIdx_mod_two K (w + 1) (3 - w)
  generalize lxIdx K (w + 1) (3 - w) = B at h2 ⊢
  norm_num at hK hc ⊢
  omega

/-! ## The shifts -/

/-- A literal below `2^64` is its `K` word. -/
private theorem lit_eq_eOfNat {n : ℕ} (h : n < 2 ^ 64) : lit n = eOfNat n := by
  rw [lit, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.zero_mod, word_eOfNat]

/-- **The shifts the arms pin**: from `his[4] = K 4` and `his[w] = his[w + 1] · 2^7 + K w mod 2^7`,
`his[w]` is the index shifted by `7 w` bits. -/
theorem lx_his_eq {his : ℕ → E} {K : ℕ → ℕ} (hK4 : K 4 < 2 ^ 4) (h4 : his 4 = lit (K 4))
    (hs : ∀ w < 4, his w = his (w + 1) * word (2 ^ 7) 0 + lit (K w % 2 ^ 7)) :
    ∀ w ≤ 4, his w = eOfNat (lxIndexOf K / 2 ^ (7 * w)) := by
  have hL := lxIndexOf_lt hK4
  suffices h : ∀ j ≤ 4, his (4 - j) = eOfNat (lxIndexOf K / 2 ^ (7 * (4 - j))) by
    intro w hw
    simpa [show 4 - (4 - w) = w by omega] using h (4 - w) (by omega)
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.sub_zero, h4, show 7 * 4 = 28 from rfl, lxIndexOf_div_top,
      lit_eq_eOfNat (by omega)]
  | succ j ih =>
    intro hj
    have hw : 4 - (j + 1) < 4 := by omega
    have e : 4 - (j + 1) + 1 = 4 - j := by omega
    have hX : lxIndexOf K / 2 ^ (7 * (4 - j)) < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hL
    have hY : lxIndexOf K / 2 ^ (7 * (4 - (j + 1))) =
        2 ^ 7 * (lxIndexOf K / 2 ^ (7 * (4 - j))) + K (4 - (j + 1)) % 2 ^ 7 := by
      rw [← lxIndexOf_div_mod hw, ← e, show 7 * (4 - (j + 1) + 1) = 7 * (4 - (j + 1)) + 7 by ring,
        pow_add, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
    rw [hs _ hw, e, ih (by omega), word_eOfNat, mul_comm, eOfNat_two_pow_mul (by omega),
      lit_eq_eOfNat (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)),
      eOfNat_add_of_lt (Nat.mod_lt _ (by norm_num)), hY]

/-! ## Address cells -/

private theorem cellNat_add_low {a b : E} {s q : ℕ} (ha : cellNat a = 2 ^ s * q) (hb : cellNat b < 2 ^ s) :
    cellNat (a + b) = 2 ^ s * q + cellNat b := by
  rw [cellNat_add, ha, two_pow_mul_xor hb]

private theorem cellNat_add_high {a b : E} {s q : ℕ} (ha : cellNat a < 2 ^ s) (hb : cellNat b = 2 ^ s * q) :
    cellNat (a + b) = 2 ^ s * q + cellNat a := by
  rw [add_comm, cellNat_add_low hb ha]

private theorem cellNat_inj {a b : E} (h : cellNat a = cellNat b) : a = b := by
  rw [← eOfNat128_cellNat a, h, eOfNat128_cellNat]

private theorem cellNat_lit_two_pow_mul {s q : ℕ} (hs : s ≤ 128) (hq : q < 2 ^ (128 - s)) :
    cellNat (lit (2 ^ s * q)) = 2 ^ s * q := by
  rw [cellNat_lit, Nat.mod_eq_of_lt]
  calc 2 ^ s * q < 2 ^ s * 2 ^ (128 - s) := Nat.mul_lt_mul_of_pos_left hq (by positivity)
    _ = 2 ^ 128 := by rw [← pow_add, Nat.add_sub_cancel' hs]

private theorem lxLoMul_eq : lxLoMul = 2 ^ 16 := rfl
private theorem lxHiMul_eq : lxHiMul = 2 ^ 48 := rfl
private theorem lxTwMsg_eq : lxTwMsg = 2 ^ 48 * (2 ^ 24 * (12 + 32 * 0) + 0) := rfl
private theorem lxTwLeaf_eq : lxTwLeaf = 2 ^ 48 * (2 ^ 24 * (2 + 32 * 0) + 0) := rfl
private theorem lxTwChain_eq : lxTwChain = 2 ^ 72 := rfl
private theorem lxStepMul_eq : lxStepMul = 2 ^ 72 * 32 := rfl
private theorem lxTwNode_eq : lxTwNode = 2 ^ 48 * (2 ^ 24 * 3) := rfl

/-- The address `tweakFields tag step hi lo` of fields in range, as one number. -/
private theorem tweakNat_tweakFields_of_lt {tag step hi lo : ℕ} (ht : tag < 32) (hs : step < 8)
    (hh : hi < 2 ^ 24) (hl : lo < 2 ^ 32) :
    tweakNat (LeanXmss.tweakFields tag step hi lo) = lo + 2 ^ 32 * hi + 2 ^ 56 * (tag + 32 * step) := by
  rw [tweakNat_tweakFields, addrNat, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hh,
    Nat.mod_eq_of_lt hl]

/-- **An address cell**: the cell of `p` and the index field `lo` from bit `16`, plus the cell of the
fields above bit `48`. -/
private theorem cellNat_addr {x Z p : E} {lo hi ts : ℕ} (hl : lo < 2 ^ 32) (hp : cellNat p < 2 ^ 16)
    (hx : cellNat x = cellNat p + 2 ^ 16 * lo) (hZ : cellNat Z = 2 ^ 48 * (2 ^ 24 * ts + hi)) :
    cellNat (x + Z) = cellNat p + 2 ^ 16 * (lo + 2 ^ 32 * hi + 2 ^ 56 * ts) := by
  have hxl : cellNat x < 2 ^ 48 := by rw [hx]; omega
  rw [cellNat_add_high hxl hZ, hx, show (2 : ℕ) ^ 48 = 2 ^ 16 * 2 ^ 32 by rw [← pow_add],
    show (2 : ℕ) ^ 56 = 2 ^ 32 * 2 ^ 24 by rw [← pow_add]]
  generalize (2 : ℕ) ^ 16 = A
  generalize (2 : ℕ) ^ 32 = B
  generalize (2 : ℕ) ^ 24 = C
  ring

/-- **`keyed`**: the shift `his[0] = L` at the index field, then `P`'s last two bytes. -/
theorem cellNat_keyed {h p : E} {L : ℕ} (hL : L < 2 ^ 32) (hh : h = eOfNat L) (hp : cellNat p < 2 ^ 16) :
    cellNat (h * word lxLoMul 0 + p) = cellNat p + 2 ^ 16 * L := by
  have hm : 2 ^ 16 * L < 2 ^ 64 := by omega
  rw [hh, lxLoMul_eq, word_eOfNat, mul_comm, eOfNat_two_pow_mul hm,
    cellNat_add_low (cellNat_eOfNat hm) hp, add_comm]

/-- **The message digest's address cell**: `keyed` and `TW_MSG`. -/
theorem cellNat_lxMsgAddr {x p : E} (key : LeanXmss.LeafIndex) (hp : cellNat p < 2 ^ 16)
    (hx : cellNat x = cellNat p + 2 ^ 16 * key.val) :
    cellNat (x + lit lxTwMsg) = cellNat p + 2 ^ 16 * tweakNat (LeanXmss.hashDomainFields (.message key)) := by
  have hk : key.val < 2 ^ 32 := key.isLt
  rw [cellNat_addr hk hp hx (by rw [lxTwMsg_eq, cellNat_lit_two_pow_mul (by norm_num) (by norm_num)])]
  simp only [LeanXmss.hashDomainFields]
  rw [tweakNat_tweakFields_of_lt (by norm_num) (by norm_num) (by norm_num) hk]

/-- **The leaf's address cell**: `keyed` and `TW_LEAF`. -/
theorem cellNat_lxLeafAddr {x p : E} (key : LeanXmss.LeafIndex) (hp : cellNat p < 2 ^ 16)
    (hx : cellNat x = cellNat p + 2 ^ 16 * key.val) :
    cellNat (x + lit lxTwLeaf) = cellNat p + 2 ^ 16 * tweakNat (LeanXmss.hashDomainFields (.leaf key)) := by
  have hk : key.val < 2 ^ 32 := key.isLt
  rw [cellNat_addr hk hp hx (by rw [lxTwLeaf_eq, cellNat_lit_two_pow_mul (by norm_num) (by norm_num)])]
  simp only [LeanXmss.hashDomainFields]
  rw [tweakNat_tweakFields_of_lt (by norm_num) (by norm_num) (by norm_num) hk]

/-- **A chain step's address cell**: `steps[s] = keyed + TW_CHAIN + s · LX_STEP_MUL`, the chain
`i` at the high field. -/
theorem cellNat_lxStepAt {st : ℕ → E} {x p : E} (key : LeanXmss.LeafIndex) (hp : cellNat p < 2 ^ 16)
    (hx : cellNat x = cellNat p + 2 ^ 16 * key.val)
    (hst : ∀ s < 3, st s = x + lit (lxTwChain + s * lxStepMul)) {i s : ℕ} (hi : i < 72) (hs : s < 3) :
    cellNat (lxStepAt st i s) =
      cellNat p + 2 ^ 16 * tweakNat (LeanXmss.hashDomainFields (.chain key ⟨i, hi⟩ ⟨s, hs⟩)) := by
  have hk : key.val < 2 ^ 32 := key.isLt
  have e : lxStepAt st i s = x + (lit (2 ^ 72 * (1 + 32 * s)) + lit (2 ^ 48 * i)) := by
    have hc : lxTwChain + s * lxStepMul = 2 ^ 72 * (1 + 32 * s) := by
      rw [lxTwChain_eq, lxStepMul_eq]
      generalize (2 : ℕ) ^ 72 = A
      ring
    unfold lxStepAt
    split
    · subst i
      rw [hst s hs, hc, Nat.mul_zero, lit_zero', add_zero]
    · rw [hst s hs, hc, lxHiMul_eq, mul_comm i, add_assoc]
  have hZ : cellNat (lit (2 ^ 72 * (1 + 32 * s)) + lit (2 ^ 48 * i)) = 2 ^ 48 * (2 ^ 24 * (1 + 32 * s) + i) := by
    have hA : cellNat (lit (2 ^ 72 * (1 + 32 * s))) = 2 ^ 72 * (1 + 32 * s) :=
      cellNat_lit_two_pow_mul (by norm_num) (by omega)
    have hB : cellNat (lit (2 ^ 48 * i)) = 2 ^ 48 * i := cellNat_lit_two_pow_mul (by norm_num) (by omega)
    rw [cellNat_add_low hA (by rw [hB]; omega), hB, show (2 : ℕ) ^ 72 = 2 ^ 48 * 2 ^ 24 by rw [← pow_add]]
    generalize (2 : ℕ) ^ 48 = A
    generalize (2 : ℕ) ^ 24 = B
    ring
  rw [e, cellNat_addr hk hp hx hZ]
  simp only [LeanXmss.hashDomainFields]
  rw [tweakNat_tweakFields_of_lt (tag := 1) (step := s) (hi := i) (by norm_num) (by omega) (by omega) hk]

/-- The node tag's literal: the index's bits below the window `j` at the index field, then the
type and the level above bit `48`. -/
private theorem lit_nodeTag {j lev : ℕ} (hj : j < 2 ^ 32) (hlev : lev < 2 ^ 24) :
    lit (j * lxLoMul + lxTwNode + lev * lxHiMul) =
      lit (2 ^ 16 * j) + lit (2 ^ 48 * (2 ^ 24 * (3 + 32 * 0) + lev)) := by
  have h1 : cellNat (lit (2 ^ 16 * j)) = 2 ^ 16 * j := cellNat_lit_two_pow_mul (by norm_num) (by omega)
  have h2 : cellNat (lit (2 ^ 48 * (2 ^ 24 * (3 + 32 * 0) + lev))) = 2 ^ 48 * (2 ^ 24 * (3 + 32 * 0) + lev) :=
    cellNat_lit_two_pow_mul (by norm_num) (by omega)
  have e : j * lxLoMul + lxTwNode + lev * lxHiMul = 2 ^ 48 * (2 ^ 24 * (3 + 32 * 0) + lev) + 2 ^ 16 * j := by
    rw [lxLoMul_eq, lxTwNode_eq, lxHiMul_eq]
    generalize (2 : ℕ) ^ 48 = A
    generalize (2 : ℕ) ^ 16 = B
    ring
  apply cellNat_inj
  rw [cellNat_add_high (by rw [h1]; omega) h2, h1, e, cellNat_lit, Nat.mod_eq_of_lt (by omega)]

/-- Level `r < 7`'s node index: the index from window `w` on, past the window's `r + 1` bits. -/
private theorem idx_split (L w r : ℕ) (hr : r < 7) :
    L / 2 ^ (7 * w + r + 1) = 2 ^ (6 - r) * (L / 2 ^ (7 * (w + 1))) + L / 2 ^ (7 * w) % 2 ^ 7 / 2 ^ (r + 1) := by
  have e1 : L / 2 ^ (7 * w + r + 1) = L / 2 ^ (7 * w) / 2 ^ (r + 1) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, add_assoc]
  have e2 : L / 2 ^ (7 * (w + 1)) = L / 2 ^ (7 * w) / 2 ^ 7 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, show 7 * w + 7 = 7 * (w + 1) by ring]
  rw [e1, e2]
  generalize L / 2 ^ (7 * w) = Y
  have hY : Y = Y % 2 ^ 7 + 2 ^ (r + 1) * (2 ^ (6 - r) * (Y / 2 ^ 7)) := by
    rw [← mul_assoc, ← pow_add, show r + 1 + (6 - r) = 7 by omega, Nat.mod_add_div]
  conv_lhs => rw [hY]
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_comm]

/-- **A path node's address cell**: level `r` of arm `k` of window `w`, `k`'s levels' bits those of
the index `L` from bit `7 w`, `his[w + 1]` the index shifted past the window. -/
theorem cellNat_lxNodeAt {ρ : LxName → E} {L w k r : ℕ} (hL : L < 2 ^ 32) (hw : w < 5) (hr : r < lxLevels w)
    (hp : cellNat (ρ .ptail) < 2 ^ 16)
    (hh : w < 4 → ρ (.his (w + 1)) = eOfNat (L / 2 ^ (7 * (w + 1))))
    (hk : L / 2 ^ (7 * w) % 2 ^ lxLevels w = k % 2 ^ lxLevels w) :
    cellNat (lxNodeAt ρ w k r) = cellNat (ρ .ptail) +
      2 ^ 16 * tweakNat (LeanXmss.hashDomainFields (.node (7 * w + r + 1) (L / 2 ^ (7 * w + r + 1)))) := by
  have hidx : L / 2 ^ (7 * w + r + 1) < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hL
  have hlev : 7 * w + r + 1 < 2 ^ 24 := by
    have : lxLevels w ≤ 7 := by unfold lxLevels; split <;> omega
    omega
  have hj : k % 2 ^ lxLevels w / 2 ^ (r + 1) < 2 ^ 32 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (by unfold lxLevels; split <;> omega)))
  obtain ⟨Q, hQ, hcell⟩ : ∃ Q : E, cellNat Q = 2 ^ 16 * (L / 2 ^ (7 * w + r + 1)) ∧
      lxNodeAt ρ w k r = Q + ρ .ptail + lit (2 ^ 48 * (2 ^ 24 * (3 + 32 * 0) + (7 * w + r + 1))) := by
    by_cases h4 : w = 4
    · subst h4
      have hl : lxLevels 4 = 4 := rfl
      rw [hl] at hk hj hr
      refine ⟨lit (2 ^ 16 * (k % 2 ^ 4 / 2 ^ (r + 1))), ?_, ?_⟩
      · have htop : L / 2 ^ 28 < 2 ^ 4 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hL
        rw [cellNat_lit_two_pow_mul (by norm_num) (by omega), ← hk, Nat.mod_eq_of_lt htop,
          Nat.div_div_eq_div_mul, ← pow_add, show 28 + (r + 1) = 7 * 4 + r + 1 by ring]
      · simp only [lxNodeAt, lxNodeAtTm, hl, ite_true, Tm.eval, tl]
        rw [lit_nodeTag hj hlev]
        abel
    · have hl : lxLevels w = 7 := ite_eq_right h4
      rw [hl] at hk hj hr
      have hX : L / 2 ^ (7 * (w + 1)) < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hL
      have h6 : 2 ^ (6 - r) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hm1 : 2 ^ (6 - r) * (L / 2 ^ (7 * (w + 1))) < 2 ^ 48 := by
        calc 2 ^ (6 - r) * (L / 2 ^ (7 * (w + 1))) ≤ 2 ^ 6 * (L / 2 ^ (7 * (w + 1))) :=
              Nat.mul_le_mul_right _ h6
          _ < 2 ^ 48 := by omega
      have hm2 : 2 ^ 16 * (2 ^ (6 - r) * (L / 2 ^ (7 * (w + 1)))) < 2 ^ 64 := by omega
      have hP : ρ (.his (w + 1)) * word lxLoMul 0 * word (2 ^ (7 - 1 - r)) 0 =
          eOfNat (2 ^ 16 * (2 ^ (6 - r) * (L / 2 ^ (7 * (w + 1))))) := by
        rw [hh (by omega), lxLoMul_eq, word_eOfNat, word_eOfNat, show 7 - 1 - r = 6 - r by omega,
          show ∀ a b c : E, a * b * c = b * (c * a) from fun a b c => by ring,
          eOfNat_two_pow_mul (by omega), eOfNat_two_pow_mul hm2]
      have hjr : k % 2 ^ 7 / 2 ^ (r + 1) < 2 ^ (6 - r) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 6 - r + (r + 1) = 7 by omega]
        exact Nat.mod_lt _ (by positivity)
      refine ⟨eOfNat (2 ^ 16 * (2 ^ (6 - r) * (L / 2 ^ (7 * (w + 1))))) + lit (2 ^ 16 * (k % 2 ^ 7 / 2 ^ (r + 1))),
        ?_, ?_⟩
      · have ha : cellNat (eOfNat (2 ^ 16 * (2 ^ (6 - r) * (L / 2 ^ (7 * (w + 1)))))) =
            2 ^ (16 + (6 - r)) * (L / 2 ^ (7 * (w + 1))) := by
          rw [cellNat_eOfNat hm2, pow_add 2 16 (6 - r), mul_assoc]
        have hb : cellNat (lit (2 ^ 16 * (k % 2 ^ 7 / 2 ^ (r + 1)))) < 2 ^ (16 + (6 - r)) := by
          rw [cellNat_lit_two_pow_mul (by norm_num) (by omega), pow_add 2 16 (6 - r)]
          exact Nat.mul_lt_mul_of_pos_left hjr (by positivity)
        rw [cellNat_add_low ha hb, cellNat_lit_two_pow_mul (by norm_num) (by omega),
          idx_split L w r (by omega), hk, pow_add 2 16 (6 - r)]
        ring
      · simp only [lxNodeAt, lxNodeAtTm, hl, h4, ite_false, Tm.eval, tl, tpow]
        rw [hP, lit_nodeTag hj hlev]
        abel
  rw [hcell, cellNat_addr hidx hp (by rw [cellNat_add_low hQ hp, Nat.add_comm])
      (cellNat_lit_two_pow_mul (by norm_num) (by omega))]
  simp only [LeanXmss.hashDomainFields]
  rw [tweakNat_tweakFields_of_lt (by norm_num) (by norm_num) hlev hidx]

end
end LeanVM.Guest.B1.Sig
