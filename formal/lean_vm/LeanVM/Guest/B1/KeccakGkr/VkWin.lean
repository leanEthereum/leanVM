/-
  LeanVM.Guest.B1.KeccakGkr.VkWin

  The windows of the output and input words against the slices: the specification's weights
  (`keccakOutputWeights`, `keccakInputSliceWeights`) as the guest sums them, by byte prefixes of the
  slices and its tables `KECCAK_OWIN_*`, `KECCAK_IWIN_*`.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Protocol.Keccak.SlotWeights
import LeanVM.Protocol.Keccak.Candidate
import LeanVM.Guest.Value.Tower
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.GetD

/-!
# Windows

A window `⟨slot, from, len, to⟩` moves bits `[from, from + len)` of a slot to bits `[to, to + len)`
of a word, so a word weight `w` puts `w·x^(to + t)` on bit `from + t`. The guest groups the
windows' bits a byte at a time: with `pre s k = Σ_(z < 8k) x^z·s_z` (`prefix[k]`), a window whose
bits start and end at bytes weighs the slices `w·scale·(pre (end/8) + pre (from/8))`, `scale` the
word with `scale·x^from = x^to` (`window_run`).

* `sum_outputWeights_gen`: `Σ_j keccakOutputWeights(cs)[j]·b(j)` by words and windows;
* `committed_sum`: the lanes' sums `Σ_l OL_l·Σ_z keccakOutputWeights(cs)[64l + z]·s_z` as the guest
  computes them (`owinLanes`, `owinsOf`);
* `inputs_sum`: `Σ_z keccakInputSliceWeights(es, slots)[z]·s_z` as the flags and the guest's
  groups;
* `flip0_eq`: the first claim's weight at `2^i - 1` is `flip0W`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

/-! ## Prefixes and runs -/

/-- `prefix[k] = Σ_(z < 8k) x^z·s_z`. -/
def pre (s : ℕ → E) (k : ℕ) : E := ∑ z ∈ range (8 * k), gen ^ z * s z

theorem pre_zero (s : ℕ → E) : pre s 0 = 0 := by simp [pre]

/-- **A run of whole bytes**: `Σ_(t < 8(e - f)) x^(8f + t)·s_(8f + t) = pre e + pre f`. -/
theorem pre_run (s : ℕ → E) {f e : ℕ} (hfe : f ≤ e) :
    ∑ t ∈ range (8 * e - 8 * f), gen ^ (8 * f + t) * s (8 * f + t) = pre s e + pre s f := by
  obtain ⟨n, hn⟩ : ∃ n, 8 * e = 8 * f + n := ⟨8 * e - 8 * f, by omega⟩
  rw [show 8 * e - 8 * f = n by omega]
  have h : pre s e = pre s f + ∑ t ∈ range n, gen ^ (8 * f + t) * s (8 * f + t) := by
    rw [pre, pre, hn, Finset.sum_range_add]
  rw [h, add_comm (pre s f), add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem eOfNat_pow {n : ℕ} (h : n < 64) : eOfNat (2 ^ n) = gen ^ n := (gen_pow_eq_eOfNat h).symm

/-- **A window of whole bytes**, its scale `sc` with `sc·x^from = x^to`. -/
theorem window_run (s : ℕ → E) {win : Window} {sc : E} (hto : win.toBit + win.len ≤ 64)
    (hf8 : win.fromBit % 8 = 0) (hl8 : win.len % 8 = 0)
    (hsc : sc * gen ^ win.fromBit = gen ^ win.toBit) (w : E) :
    ∑ t ∈ range win.len, w * eOfNat (2 ^ (win.toBit + t)) * s (win.fromBit + t) =
      w * sc * (pre s ((win.fromBit + win.len) / 8) + pre s (win.fromBit / 8)) := by
  have e := pre_run s (f := win.fromBit / 8) (e := (win.fromBit + win.len) / 8) (by omega)
  rw [show 8 * ((win.fromBit + win.len) / 8) - 8 * (win.fromBit / 8) = win.len by omega,
    show 8 * (win.fromBit / 8) = win.fromBit by omega] at e
  rw [← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.1 ht
  rw [eOfNat_pow (by omega), pow_add, ← hsc, pow_add]
  ring

/-! ## The output words -/

theorem outputWindows_fit' : ∀ w < keccakOutputWords, ∀ win ∈ outputWordWindows w,
    WinFits win ∧ win.slot < 25 := outputWindows_fit

/-- **The first claim's weights against any bit weights**, by words and windows. -/
theorem sum_outputWeights_gen (cs : List E) (b : ℕ → E) :
    ∑ j ∈ range keccakBits, (keccakOutputWeights cs).getD j 0 * b j =
      ∑ w ∈ range keccakOutputWords, ((outputWordWindows w).map fun win ↦
        ∑ t ∈ range win.len, cs.getD w 0 * eOfNat (2 ^ (win.toBit + t)) *
          b (64 * win.slot + win.fromBit + t)).sum := by
  rw [keccakOutputWeights_eq, sum_toList_getD]
  refine (foldl_sum keccakBits b _ (fun w ↦ ((outputWordWindows w).map fun win ↦
    ∑ t ∈ range win.len, cs.getD w 0 * eOfNat (2 ^ (win.toBit + t)) *
      b (64 * win.slot + win.fromBit + t)).sum) _ _ (by simp) ?_).2.trans ?_
  · intro w hw acc hs
    have hfit := outputWindows_fit w (List.mem_range.1 hw)
    refine (foldl_sum keccakBits b _ (fun win ↦ ∑ t ∈ range win.len,
      cs.getD w 0 * eOfNat (2 ^ (win.toBit + t)) * b (64 * win.slot + win.fromBit + t))
        _ _ hs ?_).imp id fun h ↦ ?_
    · intro win hwin acc hs
      obtain ⟨⟨-, -, hfl, -⟩, hsl⟩ := hfit win hwin
      exact sum_run_fold _ acc hs _ _ (by rw [show keccakBits = 1600 from rfl]; omega) _
    · rw [h]
  · rw [Finset.sum_eq_zero fun j hj ↦ by simp [Array.getD_eq_getD_getElem?, Finset.mem_range.1 hj],
      zero_add, sum_map_range]

/-- The output words' windows past the lanes, in the guest's order: `(word, window)`. -/
def owTab : List (ℕ × Window) :=
  (List.range' 25 (keccakOutputWords - 25)).flatMap fun w ↦ (outputWordWindows w).map (w, ·)

/-- The guest's output windows are the table's, in its order (word, lane, first and end bit). -/
theorem owTab_fields : ∀ k < owTab.length, (owTab.getD k default).1 = owinWord.getD k 0 ∧
    (owTab.getD k default).2.slot = owinLane.getD k 0 ∧
    (owTab.getD k default).2.fromBit = owinFrom.getD k 0 ∧
    (owTab.getD k default).2.fromBit + (owTab.getD k default).2.len = owinEnd.getD k 0 := by
  decide +kernel

theorem owTab_length : owTab.length = owinWord.length := by decide +kernel

/-- The windows past the lanes are of whole bytes and fit. -/
theorem owTab_bytes : ∀ p ∈ owTab, p.2.toBit + p.2.len ≤ 64 ∧ p.2.fromBit % 8 = 0 ∧
    p.2.len % 8 = 0 ∧ p.2.fromBit + p.2.len ≤ 64 ∧ 0 < p.2.len := by
  decide +kernel

/-- The guest's scales: `scale_k·x^from = x^to` (in `K`). -/
theorem vkOwScale_K : ∀ k < owTab.length, K.ofBits (owinScale.getD k 0) *
    K.ofBits (2 ^ (owTab.getD k default).2.fromBit) = K.ofBits (2 ^ (owTab.getD k default).2.toBit) := by
  decide +kernel

theorem word_mul_word (a b : ℕ) : word a 0 * word b 0 = ofK (K.ofBits a * K.ofBits b) := by
  rw [word_eOfNat, word_eOfNat, eOfNat, eOfNat, ofK_mul]

theorem vkOwScale {k : ℕ} (hk : k < owTab.length) :
    word (owinScale.getD k 0) 0 * gen ^ (owTab.getD k default).2.fromBit =
      gen ^ (owTab.getD k default).2.toBit := by
  have hm : owTab.getD k default ∈ owTab := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
  obtain ⟨h1, -, -, h4, h5⟩ := owTab_bytes _ hm
  rw [← word_two_pow (show (owTab.getD k default).2.fromBit < 64 by omega),
    ← word_two_pow (show (owTab.getD k default).2.toBit < 64 by omega), word_mul_word,
    vkOwScale_K k hk, word_eOfNat, eOfNat]

theorem owTab_mem {k : ℕ} (hk : k < owTab.length) : owTab.getD k default ∈ owTab := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _

/-- A list's sum by index. -/
theorem list_sum_getD {α : Type} [Inhabited α] (l : List α) (G : α → E) :
    (l.map G).sum = ∑ k ∈ range l.length, G (l.getD k default) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

/-- The sum over the words past the lanes is the sum over `owTab`. -/
theorem sum_owTab (G : ℕ → Window → E) :
    ∑ i ∈ range (keccakOutputWords - 25), ((outputWordWindows (25 + i)).map (G (25 + i))).sum =
      (owTab.map fun p ↦ G p.1 p.2).sum := by
  rw [owTab, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    List.range'_eq_map_range, List.map_map, ← sum_map_range]
  congr 1

/-- A run of positions against a point mass. -/
theorem sum_point (len base p : ℕ) (g : ℕ → E) :
    ∑ t ∈ range len, g t * (if base + t = p then 1 else 0) =
      if base ≤ p ∧ p < base + len then g (p - base) else 0 := by
  split
  · rw [Finset.sum_eq_single (p - base) (fun t _ ht ↦ by simp [show base + t ≠ p by omega])
      (fun h ↦ absurd (Finset.mem_range.2 (by omega)) h)]
    simp [show base + (p - base) = p by omega]
  · exact Finset.sum_eq_zero fun t ht ↦ by
      have := Finset.mem_range.1 ht
      simp [show base + t ≠ p by omega]

theorem vk_sum_filter_range (P : ℕ → Bool) (f : ℕ → E) (n : ℕ) :
    (((List.range n).filter P).map f).sum = ∑ k ∈ range n, if P k then f k else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    by_cases h : P n <;> simp [h]

/-- A window's term on a point mass at `p < 64`. -/
theorem owTab_point (cs : List E) {p k : ℕ} (hp : p < 64) (hk : k < owTab.length) :
    (∑ t ∈ range (owTab.getD k default).2.len, cs.getD (owTab.getD k default).1 0 *
      eOfNat (2 ^ ((owTab.getD k default).2.toBit + t)) *
      (if 64 * (owTab.getD k default).2.slot + (owTab.getD k default).2.fromBit + t = p then 1
        else 0)) =
      if (owinLane.getD k 0 = 0 && owinFrom.getD k 0 ≤ p && p < owinEnd.getD k 0) = true then
        cs.getD (owinWord.getD k 0) 0 * word (owinScale.getD k 0) 0 * gen ^ p else 0 := by
  obtain ⟨f1, f2, f3, f4⟩ := owTab_fields k hk
  obtain ⟨b1, -, -, -, b5⟩ := owTab_bytes _ (owTab_mem hk)
  have hsc := vkOwScale hk
  rw [sum_point]
  split_ifs with h1 h2 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hs0 : (owTab.getD k default).2.slot = 0 := by omega
    rw [f1, hs0, Nat.mul_zero, Nat.zero_add, eOfNat_pow (by omega), pow_add, ← hsc,
      mul_assoc (word _ 0), ← pow_add, Nat.add_sub_cancel' (by omega)]
    ring
  · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h2
    exact absurd (h2 (by omega) (by omega)) (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    omega
  · rfl

/-- **The first claim's weight on lane `0`'s bit `p`** is the guest's `flip0W`. -/
theorem flip0_eq (cs : List E) {p : ℕ} (hp : p < 64) :
    (keccakOutputWeights cs).getD p 0 = flip0W cs p * gen ^ p := by
  have e0 : ∑ j ∈ range keccakBits, (keccakOutputWeights cs).getD j 0 *
      (if j = p then 1 else 0) = (keccakOutputWeights cs).getD p 0 := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
      show p < keccakBits by simp [keccakBits]; omega, ↓reduceIte]
  rw [← e0, sum_outputWeights_gen, show keccakOutputWords = 25 + (keccakOutputWords - 25) from rfl, Finset.sum_range_add]
  have hl : ∀ w < 25, outputWordWindows w = [⟨w, 0, 64, 0⟩] := fun w hw ↦ by
    simp [outputWordWindows, hw]
  rw [Finset.sum_congr rfl fun w hw ↦ by rw [hl w (Finset.mem_range.1 hw)],
    Finset.sum_eq_single 0 (fun w hw hw0 ↦ by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact Finset.sum_eq_zero fun t ht ↦ by
        have := Finset.mem_range.1 ht
        have := Finset.mem_range.1 hw
        split_ifs with hh
        · omega
        · simp) (by simp)]
  rw [sum_owTab (fun w win ↦ ∑ t ∈ range win.len, cs.getD w 0 * eOfNat (2 ^ (win.toBit + t)) *
      if 64 * win.slot + win.fromBit + t = p then 1 else 0), list_sum_getD owTab,
    Finset.sum_congr rfl fun k hk ↦ owTab_point cs hp (Finset.mem_range.1 hk), owTab_length,
    flip0W, owinsAt, vk_sum_filter_range, add_mul, Finset.sum_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [sum_point]
    simp [hp, eOfNat_pow hp]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp

/-! ## The committed outputs' row -/

theorem sum_lanes_bits (f : ℕ → E) : ∀ n, ∑ l ∈ range n, ∑ z ∈ range 64, f (64 * l + z) =
    ∑ j ∈ range (64 * n), f j
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_lanes_bits f n, show 64 * (n + 1) = 64 * n + 64 by ring,
      Finset.sum_range_add]

/-- **The committed outputs' lanes against the slices**: lane `l` weighs `OL l`; the lanes'
words take the whole lane (`pre s 8`), the windows their bytes. -/
theorem committed_sum (cs : List E) (OL s : ℕ → E) :
    ∑ l ∈ range 25, OL l * ∑ z ∈ range 64, (keccakOutputWeights cs).getD (64 * l + z) 0 * s z =
      (∑ l ∈ range 25, OL l * cs.getD l 0) * pre s 8 +
      ∑ k ∈ range owinWord.length, OL (owinLane.getD k 0) * cs.getD (owinWord.getD k 0) 0 *
        word (owinScale.getD k 0) 0 * (pre s (owinEnd.getD k 0 / 8) + pre s (owinFrom.getD k 0 / 8)) := by
  have e1 : ∑ l ∈ range 25, OL l * ∑ z ∈ range 64, (keccakOutputWeights cs).getD (64 * l + z) 0 * s z =
      ∑ j ∈ range keccakBits, (keccakOutputWeights cs).getD j 0 * (OL (j / 64) * s (j % 64)) := by
    rw [show keccakBits = 64 * 25 from rfl, ← sum_lanes_bits _ 25]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz' := Finset.mem_range.1 hz
    rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]
    ring
  rw [e1, sum_outputWeights_gen, show keccakOutputWords = 25 + (keccakOutputWords - 25) from rfl,
    Finset.sum_range_add, Finset.sum_mul]
  have hl : ∀ w < 25, outputWordWindows w = [⟨w, 0, 64, 0⟩] := fun w hw ↦ by
    simp [outputWordWindows, hw]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w hw ↦ ?_) ?_
  · rw [hl w (Finset.mem_range.1 hw)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pre,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.1 ht
    rw [show (64 * w + t) / 64 = w by omega, show (64 * w + t) % 64 = t by omega,
      zero_add, eOfNat_pow (by omega)]
    ring
  · rw [sum_owTab (fun w win ↦ ∑ t ∈ range win.len, cs.getD w 0 * eOfNat (2 ^ (win.toBit + t)) *
        (OL ((64 * win.slot + win.fromBit + t) / 64) * s ((64 * win.slot + win.fromBit + t) % 64))),
      list_sum_getD owTab, owTab_length]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.1 hk
    rw [← owTab_length] at hk'
    obtain ⟨f1, f2, f3, f4⟩ := owTab_fields k hk'
    obtain ⟨b1, b2, b3, b4, -⟩ := owTab_bytes _ (owTab_mem hk')
    have e := window_run s b1 b2 b3 (vkOwScale hk') (cs.getD (owTab.getD k default).1 0 *
      OL (owTab.getD k default).2.slot)
    rw [← f1, ← f2, ← f3, ← f4, mul_comm (OL _) (cs.getD _ 0), ← e]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.1 ht
    rw [show (64 * (owTab.getD k default).2.slot + (owTab.getD k default).2.fromBit + t) / 64 =
      (owTab.getD k default).2.slot by omega,
      show (64 * (owTab.getD k default).2.slot + (owTab.getD k default).2.fromBit + t) % 64 =
      (owTab.getD k default).2.fromBit + t by omega]
    ring

/-- The guest's lanes with windows, their windows, cover the windows once. -/
theorem owinLanes_perm : (owinLanes.flatMap owinsOf).Perm (List.range owinWord.length) := by
  decide +kernel

/-! ## The input words' row -/

/-- The input words past the flags' windows: `(word, window)`. -/
def inTab : List (ℕ × Window) :=
  (List.range' keccakFlagCount (keccakInputWords - keccakFlagCount)).flatMap fun v ↦
    (inputWordWindows v).map (v, ·)

/-- A scale moves bit `f` to bit `t`: `scale·x^f = x^t`. -/
def scaleTo (sc f t : ℕ) : Bool := K.ofBits sc * K.ofBits (2 ^ f) == K.ofBits (2 ^ t)

/-- The bit group `g`'s scale moves its first bit to. -/
def iwinTo (g : ℕ) : ℕ :=
  ((List.range 64).find? fun t ↦ scaleTo (iwinScale.getD g 0) (iwinFrom.getD g 0) t).getD 0

/-- The guest's group of the bits `[f, e)` moved to bit `t`. -/
def inGrp (f e t : ℕ) : ℕ :=
  ((List.range iwinFrom.length).find? fun g ↦
    iwinFrom.getD g 0 = f && iwinEnd.getD g 0 = e && iwinTo g = t).getD 0

/-- The guest's entries: `(word, slot, first bit, end bit, the bit it moves to)` group by group. -/
def guestIn : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range iwinFrom.length).flatMap fun g ↦
    (List.range' (iwinStart.getD g 0) (iwinStart.getD (g + 1) 0 - iwinStart.getD g 0)).map fun e ↦
      (iwinWord.getD e 0, iwinSlot.getD e 0, iwinFrom.getD g 0, iwinEnd.getD g 0, iwinTo g)

theorem inTab_perm : (inTab.map fun p ↦
    (p.1, p.2.slot, p.2.fromBit, p.2.fromBit + p.2.len, p.2.toBit)).Perm guestIn := by
  decide +kernel

theorem inTab_bytes : ∀ p ∈ inTab, p.2.toBit + p.2.len ≤ 64 ∧ p.2.fromBit % 8 = 0 ∧
    p.2.len % 8 = 0 ∧ p.2.fromBit + p.2.len ≤ 64 ∧ 0 < p.2.len := by
  decide +kernel

theorem inScale_K : ∀ p ∈ inTab,
    K.ofBits (iwinScale.getD (inGrp p.2.fromBit (p.2.fromBit + p.2.len) p.2.toBit) 0) *
      K.ofBits (2 ^ p.2.fromBit) = K.ofBits (2 ^ p.2.toBit) := by
  decide +kernel

theorem inGrp_self : ∀ g < iwinFrom.length,
    inGrp (iwinFrom.getD g 0) (iwinEnd.getD g 0) (iwinTo g) = g := by
  decide +kernel

theorem inScale {p : ℕ × Window} (hp : p ∈ inTab) :
    word (iwinScale.getD (inGrp p.2.fromBit (p.2.fromBit + p.2.len) p.2.toBit) 0) 0 * gen ^ p.2.fromBit =
      gen ^ p.2.toBit := by
  obtain ⟨h1, -, -, h4, h5⟩ := inTab_bytes p hp
  rw [← word_two_pow (show p.2.fromBit < 64 by omega), ← word_two_pow (show p.2.toBit < 64 by omega),
    word_mul_word, inScale_K p hp, word_eOfNat, eOfNat]

theorem sum_inTab (G : ℕ → Window → E) :
    ∑ i ∈ range (keccakInputWords - keccakFlagCount),
      ((inputWordWindows (keccakFlagCount + i)).map (G (keccakFlagCount + i))).sum =
      (inTab.map fun p ↦ G p.1 p.2).sum := by
  rw [inTab, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    List.range'_eq_map_range, List.map_map, ← sum_map_range]
  congr 1

/-- **The input words against the slices**: the flags at the flag slot, then the guest's groups,
each its words' weights times their slots' weights, scaled, on its run of bytes. -/
theorem inputs_sum (es slots : List E) (s : ℕ → E) :
    ∑ z ∈ range 64, (keccakInputSliceWeights es slots).getD z 0 * s z =
      slots.getD flagSlot 0 * ∑ v ∈ range keccakFlagCount, es.getD v 0 * s v +
      ∑ g ∈ range iwinFrom.length,
        (((List.range' (iwinStart.getD g 0) (iwinStart.getD (g + 1) 0 - iwinStart.getD g 0)).map
          fun e ↦ es.getD (iwinWord.getD e 0) 0 * slots.getD (iwinSlot.getD e 0) 0).sum) *
        word (iwinScale.getD g 0) 0 * (pre s (iwinEnd.getD g 0 / 8) + pre s (iwinFrom.getD g 0 / 8)) := by
  rw [sum_inputSliceWeights, show keccakInputWords = keccakFlagCount + (keccakInputWords -
    keccakFlagCount) from rfl, Finset.sum_range_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv' := Finset.mem_range.1 hv
    have : inputWordWindows v = [⟨flagSlot, v, 1, 0⟩] := by simp [inputWordWindows, hv']
    rw [this]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Finset.sum_range_one, Value.eOfNat_one, pow_zero]
    ring
  · set T : ℕ × ℕ × ℕ × ℕ × ℕ → E := fun q ↦ es.getD q.1 0 * slots.getD q.2.1 0 *
      word (iwinScale.getD (inGrp q.2.2.1 q.2.2.2.1 q.2.2.2.2) 0) 0 *
      (pre s (q.2.2.2.1 / 8) + pre s (q.2.2.1 / 8)) with hT
    have e1 : (inTab.map fun p ↦ ∑ t ∈ range p.2.len, es.getD p.1 0 * slots.getD p.2.slot 0 *
        eOfNat (2 ^ (p.2.toBit + t)) * s (p.2.fromBit + t)).sum =
        ((inTab.map fun p ↦ (p.1, p.2.slot, p.2.fromBit, p.2.fromBit + p.2.len, p.2.toBit)).map T).sum := by
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun p hp ↦ ?_
      obtain ⟨b1, b2, b3, -, -⟩ := inTab_bytes p hp
      exact window_run s b1 b2 b3 (inScale hp) _
    rw [sum_inTab (fun v win ↦ ∑ t ∈ range win.len, es.getD v 0 * slots.getD win.slot 0 *
      eOfNat (2 ^ (win.toBit + t)) * s (win.fromBit + t)), e1, (inTab_perm.map T).sum_eq, guestIn,
      List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, List.map_map,
      sum_map_range]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hg' := Finset.mem_range.1 hg
    simp only [Function.comp_apply, List.map_map]
    rw [← List.sum_map_mul_right, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun e _ ↦ ?_)
    simp only [hT, Function.comp_apply]
    rw [inGrp_self g hg']

end
end LeanVM.Guest.B1.VerifySub
