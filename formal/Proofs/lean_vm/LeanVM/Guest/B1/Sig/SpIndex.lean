/-
  LeanVM.Guest.B1.Sig.SpIndex

  The hypertree index the check's windows spell: the dispatches' arms and the index's pieces they
  pin.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.SharedSpo
public import LeanVM.Guest.B1.Sig.Addr
public import LeanVM.Guest.B1.Sig.Codeword
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Tower
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The index

`verify_lean_sphincs` hints the index's pieces `hx` and dispatches on its five windows `wins`
(`spLayers`): the bottom leaf in window `0`'s arm (`32` arms), the middle leaf in window `1`'s
(`32`), the top leaf's bits `0` to `6`, `7` to `13` and `14` to `19` in windows `2`, `3`, `4`'s arms
(`128`, `128`, `64`; `spTopArm`). The FORS windows have `32` arms. Each arm pins its pieces
(`spLowArm_eqs`, `spTopArm_eqs`), so the pieces are the numbers of the index the arms spell
(`sp_hx_pins`): the hashes' word `1`, `spTc l` at key pair `0` and `spTk l` with it, of the layers'
`(tree, leaf)` (`Sphincs.position`) of the index `spIndexOf`, below `2^30`. The step values `spKv` are the arms:
steps `0` to `33` the FORS windows, `34` and `35` the lower leaves, `36` to `38` the top leaf's
windows (`spIndexN`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Protocol.KeccakHash LeanVM.Core.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## The windows' arms -/

/-- FORS window `i`'s arm, below `SP_FORS_ARMS`. -/
noncomputable def spFwArm (ρ : SphName → E) (i : ℕ) : ℕ := logG (ρ (.fw i)) spArms

/-- Index window `j`'s arm. -/
noncomputable def spWinArm (ρ : SphName → E) (j : ℕ) : ℕ := logG (ρ (.win j)) (spWinArms j)

/-- Step `s`'s value: a FORS window's arm (`s < 34`), an index window's arm (`s - 34`). -/
noncomputable def spKv (ρ : SphName → E) (s : ℕ) : ℕ :=
  if s < 34 then spFwArm ρ s else spWinArm ρ (s - 34)

/-- **The index the windows spell.** -/
noncomputable def spIndexOf (ρ : SphName → E) : ℕ := spIndexN (spKv ρ)

/-- **The FORS leaf indices the dispatches spell**: tree `c`'s high window's arm at `32`, its low
window's. -/
noncomputable def spIndicesOf (ρ : SphName → E) : List ℕ :=
  (List.range spTrees).map fun c => 32 * spFwArm ρ (2 * c + 1) + spFwArm ρ (2 * c)

theorem spIndicesOf_eq (ρ : SphName → E) : spIndicesOf ρ = spIndicesN (spKv ρ) := by
  unfold spIndicesOf spIndicesN
  refine List.map_congr_left fun c hc => ?_
  have hc : c < 17 := List.mem_range.mp hc
  simp only [spKv, show 2 * c + 1 < 34 by omega, show 2 * c < 34 by omega, ↓reduceIte]

theorem spIndexOf_eq (ρ : SphName → E) :
    spIndexOf ρ = (spWinArm ρ 2 + 2 ^ 7 * spWinArm ρ 3 + 2 ^ 14 * spWinArm ρ 4) * 2 ^ 10 +
      spWinArm ρ 1 * 2 ^ 5 + spWinArm ρ 0 := rfl

/-! ## A dispatch -/

/-- **A dispatch takes the arm of its word**, below `n ≤ 256`. -/
theorem sp_match_arm {X : Type} {rd : Reader} {ρ : X → E} {x : X} {n : ℕ} (hn : n ≤ 256)
    {f : ℕ → List (Cmd X)} (h : Cmd.Sat rd ρ (.match_ (.v x) ((List.range n).map f))) :
    logG (ρ x) n < n ∧ Cmd.SatList rd ρ (f (logG (ρ x) n)) := by
  obtain ⟨i, hi, e, hs⟩ := (Cmd.satArms_iff 0 _).mp h
  simp only [List.length_map, List.length_range] at hi
  simp only [Tm.eval, Nat.zero_add] at e
  have hk : logG (ρ x) n = i := logG_eq hi (by omega) e
  rw [hk]
  exact ⟨hi, by simpa using hs⟩

/-- **The hypertree's dispatches take their windows' arms.** -/
theorem sp_layers_arms (h : Cmd.SatList rd ρ spLayers) :
    (∀ l < 2, spWinArm ρ l < 32 ∧ Cmd.SatList rd ρ (spLowArm l (spWinArm ρ l))) ∧
    ∀ w < 3, spWinArm ρ (w + 2) < spWinArms (w + 2) ∧
      Cmd.SatList rd ρ (spTopArm w (spWinArm ρ (w + 2))) := by
  simp only [spLayers, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil,
    and_true] at h
  obtain ⟨⟨-, h0, -, h1, -⟩, ht⟩ := h
  refine ⟨fun l hl => ?_, fun w hw => ?_⟩
  · interval_cases l
    · exact sp_match_arm (by decide) h0
    · exact sp_match_arm (by decide) h1
  · have e : spTopArms w = spWinArms (w + 2) := by interval_cases w <;> rfl
    have := ht w (Nat.zero_le _) hw
    rw [e] at this
    exact sp_match_arm (by interval_cases w <;> decide) this

/-! ## The reference commands' parts -/

/-- The reference commands' parts. -/
theorem sp_ref_parts (hs : Cmd.SatList rd ρ sphincsRef) :
    Cmd.SatList rd ρ spPrologue ∧ (∀ ch < spTrees, Cmd.SatList rd ρ (spForsTree ch)) ∧
      Cmd.SatList rd ρ spForsKey ∧ Cmd.SatList rd ρ spLayers ∧ Cmd.SatList rd ρ spDigest := by
  simp only [sphincsRef, Cmd.satList_append, Cmd.satList_unroll] at hs
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hs
  exact ⟨h1, fun ch hch => h2 ch (Nat.zero_le _) hch, h3, h4, h5⟩

/-! ## The arms' equations -/

/-- A lower layer's arm: its path, its leaf's pin, its accumulator. -/
theorem spLowArm_eqs {l b : ℕ} (h : Cmd.SatList rd ρ (spLowArm l b)) :
    Cmd.SatList rd ρ (spLowPath l b) ∧ ρ (.hx l) = word b 0 ∧
      ρ (.acc 1 (34 + l)) = (spAccTerm 1 (34 + l) (b * 2 ^ (80 - 8 * l))).eval ρ := by
  simp only [spLowArm, spAccEq, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true,
    Cmd.Sat, Tm.eval] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- A top window's arm: its rows and pins, its accumulator. -/
theorem spTopArm_eqs {w b : ℕ} (h : Cmd.SatList rd ρ (spTopArm w b)) :
    Cmd.SatList rd ρ (spTopWindow w b) ∧
      ρ (.acc 1 (36 + w)) = ρ (.acc 1 (35 + w)) + wordN (spTopFold b (spTopLo w) (spTopN w)) := by
  simp only [spTopArm, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true,
    Cmd.Sat, Tm.eval] at h
  exact ⟨h.1, h.2⟩

/-- **A top window's pins**: its four index pieces, from the arm `b`. -/
theorem spTopWindow_hx {w b : ℕ} (h : Cmd.SatList rd ρ (spTopWindow w b)) :
    ρ (.hx (2 + 4 * w)) = word (spBeTree (b * 2 ^ (7 * w + 5))) 0 ∧
      ρ (.hx (3 + 4 * w)) = word (spBeTree (b * 2 ^ (7 * w))) 0 ∧
      ρ (.hx (4 + 4 * w)) = word (b * 2 ^ (7 * w) / 2 ^ 16 % 256 * 2 ^ 56) 0 ∧
      ρ (.hx (5 + 4 * w)) = word (b * 2 ^ (7 * w) / 2 ^ 8 % 256 + b * 2 ^ (7 * w) % 256 * 2 ^ 8) 0 := by
  simp only [spTopWindow, spTopLo, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true,
    Cmd.Sat, Tm.eval] at h
  obtain ⟨⟨-, h1, h2, h3, h4⟩, -⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-! ## Arithmetic of the pieces -/

/-- A value below `2^s` XORed with a multiple of `2^s` is their sum. -/
theorem sp_xor_add_of_lt {a r s : ℕ} (hr : r < 2 ^ s) (ha : 2 ^ s ∣ a) : r ^^^ a = r + a := by
  obtain ⟨q, rfl⟩ := ha
  rw [Nat.xor_comm, two_pow_mul_xor hr, Nat.add_comm]

/-- `XOR` distributes over a byte moved to a place. -/
theorem sp_xor_byte (a c k m : ℕ) :
    (a ^^^ c) / 2 ^ k % 256 * 2 ^ m = (a / 2 ^ k % 256 * 2 ^ m) ^^^ (c / 2 ^ k % 256 * 2 ^ m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : ℕ) = 2 ^ 8 from rfl]
  simp only [Nat.testBit_xor, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  cases decide (m ≤ i) <;> cases decide (i - m < 8) <;> simp

theorem spBeTree_eq_xor (v : ℕ) : spBeTree v = (v / 2 ^ 24 % 256 * 2 ^ 8) ^^^ (v / 2 ^ 16 % 256 * 2 ^ 16) ^^^
    (v / 2 ^ 8 % 256 * 2 ^ 24) ^^^ (v / 2 ^ 0 % 256 * 2 ^ 32) := by
  rw [spBeTree]
  simp only [pow_zero, Nat.div_one]
  have b1 := Nat.mod_lt (v / 2 ^ 24) (show 256 > 0 by norm_num)
  have b2 := Nat.mod_lt (v / 2 ^ 16) (show 256 > 0 by norm_num)
  have b3 := Nat.mod_lt (v / 2 ^ 8) (show 256 > 0 by norm_num)
  generalize v / 2 ^ 24 % 256 = x1 at *
  generalize v / 2 ^ 16 % 256 = x2 at *
  generalize v / 2 ^ 8 % 256 = x3 at *
  have h1 : x1 * 2 ^ 8 < 2 ^ 16 := by omega
  have h2 : x1 * 2 ^ 8 + x2 * 2 ^ 16 < 2 ^ 24 := by clear h1; omega
  have h3 : x1 * 2 ^ 8 + x2 * 2 ^ 16 + x3 * 2 ^ 24 < 2 ^ 32 := by clear h1 h2; omega
  rw [sp_xor_add_of_lt h1 (Nat.dvd_mul_left _ _), sp_xor_add_of_lt h2 (Nat.dvd_mul_left _ _),
    sp_xor_add_of_lt h3 (Nat.dvd_mul_left _ _)]

/-- **`BE32` is `XOR`-linear.** -/
theorem spBeTree_xor (a c : ℕ) : spBeTree (a ^^^ c) = spBeTree a ^^^ spBeTree c := by
  rw [spBeTree_eq_xor, spBeTree_eq_xor, spBeTree_eq_xor, sp_xor_byte, sp_xor_byte, sp_xor_byte,
    sp_xor_byte]
  ac_rfl

theorem spBeTree_small {m : ℕ} (h : m < 32) : spBeTree m = 2 ^ 32 * m := by
  unfold spBeTree
  have : m / 2 ^ 24 = 0 := Nat.div_eq_of_lt (by omega)
  have : m / 2 ^ 16 = 0 := Nat.div_eq_of_lt (by omega)
  have : m / 2 ^ 8 = 0 := Nat.div_eq_of_lt (by omega)
  simp only [*, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (show m < 256 by omega)]
  ring

/-- Three windows of `7` bits at `t` `XOR` to their sum. -/
theorem sp_xor_top3 (t x y z : ℕ) (hx : x < 128) (hy : y < 128) :
    x * 2 ^ t ^^^ y * 2 ^ (t + 7) ^^^ z * 2 ^ (t + 14) = (x + 128 * y + 16384 * z) * 2 ^ t := by
  have p := Nat.two_pow_pos t
  have e7 : 2 ^ (t + 7) = 2 ^ t * 128 := by rw [pow_add]; norm_num
  have e14 : 2 ^ (t + 14) = 2 ^ t * 16384 := by rw [pow_add]; norm_num
  generalize 2 ^ t = u at *
  have h1 : x * u < 2 ^ (t + 7) := by rw [e7]; nlinarith
  have h2 : x * u + y * 2 ^ (t + 7) < 2 ^ (t + 14) := by rw [e7, e14]; nlinarith
  rw [sp_xor_add_of_lt h1 (Nat.dvd_mul_left _ _), sp_xor_add_of_lt h2 (Nat.dvd_mul_left _ _), e7, e14]
  ring

/-- **The tree words of the top windows' pieces and the middle leaf** `XOR` to the tree's. -/
theorem sp_tree0_xor {a1 a2 a3 a4 : ℕ} (h1 : a1 < 32) (h2 : a2 < 128) (h3 : a3 < 128) :
    spBeTree (a2 * 2 ^ 5) ^^^ spBeTree (a3 * 2 ^ (5 + 7)) ^^^ spBeTree (a4 * 2 ^ (5 + 14)) ^^^
      (2 ^ 32 * a1) = spBeTree ((a2 + 128 * a3 + 16384 * a4) * 2 ^ 5 + a1) := by
  rw [← spBeTree_small h1, ← spBeTree_xor, ← spBeTree_xor, ← spBeTree_xor, sp_xor_top3 5 a2 a3 a4 h2 h3,
    Nat.xor_comm, sp_xor_add_of_lt (by omega : a1 < 2 ^ 5) (Nat.dvd_mul_left _ _)]
  simp only [Nat.add_comm]

/-- **The tree words of the top windows' pieces** `XOR` to the top leaf's. -/
theorem sp_tree1_xor {a2 a3 a4 : ℕ} (h2 : a2 < 128) (h3 : a3 < 128) :
    spBeTree (a2 * 2 ^ 0) ^^^ spBeTree (a3 * 2 ^ (0 + 7)) ^^^ spBeTree (a4 * 2 ^ (0 + 14)) =
      spBeTree ((a2 + 128 * a3 + 16384 * a4) * 2 ^ 0) := by
  rw [← spBeTree_xor, ← spBeTree_xor, sp_xor_top3 0 a2 a3 a4 h2 h3]

/-- **The key pair's low bytes of the top windows' pieces** `XOR` to the top leaf's. -/
theorem sp_leaf_xor {a2 a3 a4 : ℕ} (h2 : a2 < 128) (h3 : a3 < 128) :
    ((a2 * 2 ^ (7 * 0) / 2 ^ 8 % 256 + a2 * 2 ^ (7 * 0) % 256 * 2 ^ 8) ^^^
        (a3 * 2 ^ (7 * 1) / 2 ^ 8 % 256 + a3 * 2 ^ (7 * 1) % 256 * 2 ^ 8)) ^^^
      (a4 * 2 ^ (7 * 2) / 2 ^ 8 % 256 + a4 * 2 ^ (7 * 2) % 256 * 2 ^ 8) =
      (a2 + 128 * a3 + 16384 * a4) / 2 ^ 8 % 256 + (a2 + 128 * a3 + 16384 * a4) % 256 * 2 ^ 8 := by
  have e0 : a2 * 2 ^ (7 * 0) / 2 ^ 8 % 256 + a2 * 2 ^ (7 * 0) % 256 * 2 ^ 8 = 2 ^ 8 * a2 := by
    norm_num; omega
  have e1 : a3 * 2 ^ (7 * 1) / 2 ^ 8 % 256 + a3 * 2 ^ (7 * 1) % 256 * 2 ^ 8 = a3 / 2 + 2 ^ 15 * (a3 % 2) := by
    norm_num; omega
  have e2 : a4 * 2 ^ (7 * 2) / 2 ^ 8 % 256 + a4 * 2 ^ (7 * 2) % 256 * 2 ^ 8 = 2 ^ 6 * (a4 % 4) := by
    norm_num; omega
  have e3 : (a2 + 128 * a3 + 16384 * a4) / 2 ^ 8 % 256 + (a2 + 128 * a3 + 16384 * a4) % 256 * 2 ^ 8 =
      (a3 / 2 + 2 ^ 6 * (a4 % 4)) + 2 ^ 8 * a2 + 2 ^ 15 * (a3 % 2) := by
    norm_num; omega
  have p1 : a3 / 2 < 2 ^ 6 := by omega
  have p12 : a3 / 2 + 2 ^ 6 * (a4 % 4) < 2 ^ 8 := by omega
  have p123 : a3 / 2 + 2 ^ 6 * (a4 % 4) + 2 ^ 8 * a2 < 2 ^ 15 := by clear p1 p12; omega
  rw [e0, e1, e2, e3, ← sp_xor_add_of_lt (show a3 / 2 < 2 ^ 15 by omega) (Nat.dvd_mul_right (2 ^ 15) (a3 % 2)),
    show (2 ^ 8 * a2 ^^^ (a3 / 2 ^^^ 2 ^ 15 * (a3 % 2))) ^^^ 2 ^ 6 * (a4 % 4) =
      ((a3 / 2 ^^^ 2 ^ 6 * (a4 % 4)) ^^^ 2 ^ 8 * a2) ^^^ 2 ^ 15 * (a3 % 2) by ac_rfl,
    sp_xor_add_of_lt p1 (Nat.dvd_mul_right _ _), sp_xor_add_of_lt p12 (Nat.dvd_mul_right _ _),
    sp_xor_add_of_lt p123 (Nat.dvd_mul_right _ _)]

/-! ## Words of the pieces -/

theorem spw_add (a b c d : ℕ) : word a b + word c d = word (a ^^^ c) (b ^^^ d) := by
  rw [word, word, word, add_limbs, K.ofBits_xor, K.ofBits_xor, K.ofBits_zero, add_zero]

theorem spw_add3 (a b c : ℕ) : word a 0 + word b 0 + word c 0 = word (a ^^^ b ^^^ c) 0 := by
  rw [spw_add, spw_add]
  simp only [Nat.xor_zero]

theorem spw_add4 (a b c d : ℕ) :
    word a 0 + word b 0 + word c 0 + word d 0 = word (a ^^^ b ^^^ c ^^^ d) 0 := by
  rw [spw_add, spw_add, spw_add]
  simp only [Nat.xor_zero]

theorem spw_two_pow_mul {s a : ℕ} (h : 2 ^ s * a < 2 ^ 64) :
    word (2 ^ s) 0 * word a 0 = word (2 ^ s * a) 0 := by
  rw [show word a 0 = ofK (K.ofBits a) from rfl, show word (2 ^ s) 0 = ofK (K.ofBits (2 ^ s)) from rfl,
    ← ofK_mul, ofBits_two_pow_mul h]
  rfl

theorem spw_add_top (a b c d e f : ℕ) : word a b c + word d e f = word (a ^^^ d) (b ^^^ e) (c ^^^ f) := by
  rw [word, word, word, add_limbs, K.ofBits_xor, K.ofBits_xor, K.ofBits_xor]

/-- `y` times a word of `K` is the word with that number in its second limb. -/
theorem spy_mul (a : ℕ) : y * word a 0 = word 0 a := by
  rw [mul_comm, show word a 0 = E.ofLimbs (K.ofBits a) 0 0 from by simp [word, K.ofBits_zero], ofLimbs_mul_y]
  simp [word, K.ofBits_zero]

/-- `y^2 x^s` times a word of `K` is the word with that number, shifted, in its top limb. -/
theorem spw_top_mul {s a : ℕ} (h : 2 ^ s * a < 2 ^ 64) : word 0 0 (2 ^ s) * word a 0 = word 0 0 (2 ^ s * a) := by
  rw [show word a 0 = ofK (K.ofBits a) from rfl, word, ofLimbs_mul_ofK, ofBits_two_pow_mul h]
  simp [word, K.ofBits_zero]

/-! ## The index's pieces -/

/-- Word `1`'s middle limb: a tree as `BE32`, and a leaf's third byte. -/
def spMid (tree leaf : ℕ) : ℕ := spBeTree tree ^^^ leaf / 2 ^ 16 % 256 * 2 ^ 56

theorem sp_top_byte2 {b2 b3 b4 : ℕ} (h2 : b2 < 128) (h3 : b3 < 128) :
    b4 * 2 ^ 14 / 2 ^ 16 % 256 = (b2 + 128 * b3 + 16384 * b4) / 2 ^ 16 % 256 := by omega

theorem sp_position0 (I : ℕ) : Sphincs.position I 0 = (I / 2 ^ 5, I % 2 ^ 5) := by
  simp [Sphincs.position, Sphincs.layerHeights]

theorem sp_position1 (I : ℕ) : Sphincs.position I 1 = (I / 2 ^ 10, I / 2 ^ 5 % 2 ^ 5) := by
  simp [Sphincs.position, Sphincs.layerHeights, Nat.div_div_eq_div_mul]

theorem sp_position2 {I : ℕ} (h : I < 2 ^ 30) : Sphincs.position I 2 = (0, I / 2 ^ 10) := by
  simp [Sphincs.position, Sphincs.layerHeights, Nat.div_div_eq_div_mul]
  constructor <;> omega

theorem spMid_small (tree : ℕ) {leaf : ℕ} (h : leaf < 32) : spMid tree leaf = spBeTree tree := by
  rw [spMid, Nat.div_eq_of_lt (by omega)]
  simp

theorem kpNum_small {leaf : ℕ} (h : leaf < 32) : kpNum leaf = 2 ^ 8 * leaf := by
  unfold kpNum
  omega

/-- **The index's pieces are the index's.** The arms pin the index `spIndexOf`, below `2^30`, and so the
hashes' word `1` of the `(tree, leaf)` the layers' positions of the index give: `h[4]`, plus the layer, the
tree and the key pair. -/
theorem sp_hx_pins (h : Cmd.SatList rd ρ spLayers) :
    spIndexOf ρ < 2 ^ 30 ∧
      (∀ l < 2, (spTc l).eval ρ = ρ (.h 4) +
        word (2 ^ 32 * l) (spBeTree (Sphincs.position (spIndexOf ρ) l).1)) ∧
      ∀ l < 3, (spTk l).eval ρ = ρ (.h 4) + word (2 ^ 32 * l)
        (spMid (Sphincs.position (spIndexOf ρ) l).1 (Sphincs.position (spIndexOf ρ) l).2)
        (kpNum (Sphincs.position (spIndexOf ρ) l).2) := by
  obtain ⟨hl, ht⟩ := sp_layers_arms h
  have a0 : spWinArm ρ 0 < 32 := (hl 0 (by omega)).1
  have a1 : spWinArm ρ 1 < 32 := (hl 1 (by omega)).1
  have a2 : spWinArm ρ 2 < 128 := (ht 0 (by omega)).1
  have a3 : spWinArm ρ 3 < 128 := (ht 1 (by omega)).1
  have a4 : spWinArm ρ 4 < 64 := (ht 2 (by omega)).1
  have x0 : ρ (.hx 0) = word (spWinArm ρ 0) 0 := (spLowArm_eqs (hl 0 (by omega)).2).2.1
  have x1 : ρ (.hx 1) = word (spWinArm ρ 1) 0 := (spLowArm_eqs (hl 1 (by omega)).2).2.1
  obtain ⟨t20, t30, t40, t50⟩ := spTopWindow_hx (spTopArm_eqs (ht 0 (by omega)).2).1
  obtain ⟨t21, t31, t41, t51⟩ := spTopWindow_hx (spTopArm_eqs (ht 1 (by omega)).2).1
  obtain ⟨t22, t32, t42, t52⟩ := spTopWindow_hx (spTopArm_eqs (ht 2 (by omega)).2).1
  have hI := spIndexOf_eq ρ
  generalize spWinArm ρ 0 = b0 at *
  generalize spWinArm ρ 1 = b1 at *
  generalize spWinArm ρ 2 = b2 at *
  generalize spWinArm ρ 3 = b3 at *
  generalize spWinArm ρ 4 = b4 at *
  generalize spIndexOf ρ = I at *
  simp only [Nat.reduceMul, Nat.reduceAdd] at t20 t30 t40 t50 t21 t31 t41 t51 t22 t32 t42 t52
  have hlt : I < 2 ^ 30 := by omega
  have p0 := sp_position0 I
  have p1 := sp_position1 I
  have tree0 := sp_tree0_xor (a4 := b4) a1 a2 a3
  have tree1 := sp_tree1_xor (a4 := b4) a2 a3
  have leaf := sp_leaf_xor (a4 := b4) a2 a3
  simp only [Nat.reduceMul, Nat.reduceAdd] at tree0 tree1 leaf
  have hq : I / 2 ^ 10 = b2 + 128 * b3 + 16384 * b4 := by omega
  have tc : ∀ l < 2, (spTc l).eval ρ = ρ (.h 4) + word (2 ^ 32 * l) (spBeTree (Sphincs.position I l).1) := by
    intro l hl
    interval_cases l
    · show ρ (.h 4) + y * (ρ (.hx 2) + ρ (.hx 6) + ρ (.hx 10) + word (2 ^ 32) 0 * ρ (.hx 1)) = _
      rw [t20, t21, t22, x1, spw_two_pow_mul (by omega), spw_add4, spy_mul, tree0, p0,
        show (b2 + 128 * b3 + 16384 * b4) * 2 ^ 5 + b1 = I / 2 ^ 5 by omega]
      rfl
    · show ρ (.h 4) + word (2 ^ (31 + 1)) 0 + y * (ρ (.hx 3) + ρ (.hx 7) + ρ (.hx 11)) = _
      rw [t30, t31, t32, spw_add3, spy_mul, add_assoc, spw_add, tree1, p1,
        show (b2 + 128 * b3 + 16384 * b4) * 2 ^ 0 = I / 2 ^ 10 by omega]
      simp only [Nat.xor_zero, Nat.zero_xor]
      rfl
  refine ⟨hlt, tc, fun l hl => ?_⟩
  -- a lower layer's key pair, a window's leaf at byte `1` of the top limb
  have low : ∀ l b, l < 2 → ρ (.hx l) = word b 0 → b < 32 → (Sphincs.position I l).2 = b →
      (spTk l).eval ρ = ρ (.h 4) + word (2 ^ 32 * l)
        (spMid (Sphincs.position I l).1 (Sphincs.position I l).2) (kpNum (Sphincs.position I l).2) := by
    intro l b hl hx hb hp
    have e : (spTk l).eval ρ = (spTc l).eval ρ + wordN (2 ^ 136) * ρ (.hx l) := by
      rw [spTk, ite_eq_left hl]
      rfl
    rw [e, tc l hl, hx, show wordN (2 ^ 136) = word 0 0 (2 ^ 8) by decide +kernel, spw_top_mul (by omega),
      add_assoc, spw_add_top, hp, spMid_small _ hb, kpNum_small hb]
    simp only [Nat.xor_zero, Nat.zero_xor]
  interval_cases l
  · exact low 0 b0 (by omega) x0 a0 (by rw [p0]; show I % 2 ^ 5 = b0; omega)
  · exact low 1 b1 (by omega) x1 a1 (by rw [p1]; show I / 2 ^ 5 % 2 ^ 5 = b1; omega)
  · have e : (spTk 2).eval ρ = ρ (.h 4) + word (2 ^ 33) 0 + y * (ρ (.hx 4) + ρ (.hx 8) + ρ (.hx 12)) +
        word 0 0 1 * (ρ (.hx 5) + ρ (.hx 9) + ρ (.hx 13)) := by
      rw [spTk, ite_eq_right (by omega), spTc, ite_eq_right (by omega)]
      rfl
    have z0 : b2 * 2 ^ 0 / 2 ^ 16 % 256 = 0 := by omega
    have z1 : b3 * 2 ^ 7 / 2 ^ 16 % 256 = 0 := by omega
    have z2 : b4 * 2 ^ 14 / 2 ^ 16 % 256 = I / 2 ^ 10 / 2 ^ 16 % 256 := by rw [hq]; exact sp_top_byte2 a2 a3
    have hk : (b2 + 128 * b3 + 16384 * b4) / 2 ^ 8 % 256 + (b2 + 128 * b3 + 16384 * b4) % 256 * 2 ^ 8 =
        kpNum (I / 2 ^ 10) := by
      rw [hq]
      unfold kpNum
      omega
    have hkl := kpNum_lt (I / 2 ^ 10)
    have ht : word 0 0 1 * word (kpNum (I / 2 ^ 10)) 0 = word 0 0 (kpNum (I / 2 ^ 10)) := by
      have := spw_top_mul (s := 0) (a := kpNum (I / 2 ^ 10)) (by omega)
      rwa [pow_zero, one_mul] at this
    rw [e, t40, t41, t42, t50, t51, t52, z0, z1, z2, spw_add3, spw_add3, leaf, hk, spy_mul, ht,
      add_assoc, add_assoc, spw_add_top, spw_add_top, sp_position2 hlt, spMid, show spBeTree 0 = 0 from rfl]
    simp only [Nat.zero_mul, Nat.xor_zero, Nat.zero_xor, Nat.reducePow, Nat.reduceMul]

end
end LeanVM.Guest.B1.Sig
