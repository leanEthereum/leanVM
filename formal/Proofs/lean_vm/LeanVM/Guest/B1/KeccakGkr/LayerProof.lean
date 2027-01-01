/-
  LeanVM.Guest.B1.KeccakGkr.LayerProof

  `keccak_layer`'s two specializations against `MeaningKeccakLayer`, from the template's
  sections; the weight section enters as `WeightOk first o q`.
-/

module

import LeanVM.Guest.B1.KeccakGkr.LayerSecA
import LeanVM.Guest.B1.KeccakGkr.LayerSecB
import LeanVM.Guest.ValRef
public import LeanVM.Guest.B1.KeccakGkr.LayerT
import LeanVM.Guest.B1.KeccakGkr.FormT
import LeanVM.ToMathlib.List
import LeanVM.ToMathlib.Finset
public import LeanVM.Guest.B1.KeccakGkr.Algebra
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Guest.B1.KeccakGkr.LocalRounds
import LeanVM.Core.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.Data.ValNames.«keccak_layer__L0»
import LeanVM.Guest.Data.ValNames.«keccak_layer__L1»

/-!
# The flips

* `laterWeights_low`: a later claim's weight at `2^i - 1` of lane `0` is the sum over
  `flipOffs i` of the lane weight times the slice weight;
* `eqAt_six`: the slice weight `eqAt a₆ z` is `eqAt a₅ (z % 32)` times the top coordinate's
  factor (`slice_weight`);
* `lflipT_holds`: the block `lflipT` sums those products.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- A sum over `flipOffs`. -/
theorem flipOffs_sum (i : ℕ) (F : ℕ × ℕ → E) :
    ((flipOffs i).map F).sum = F (keccakPi 0, (2 ^ i - 1 + keccakRho.getD 0 0) % 64) +
      ∑ y ∈ range 5, (F (keccakPi (1 + 5 * y), (2 ^ i - 1 + keccakRho.getD (1 + 5 * y) 0) % 64) +
        F (keccakPi (4 + 5 * y), (2 ^ i + keccakRho.getD (4 + 5 * y) 0) % 64)) := by
  simp only [flipOffs, List.map_cons, List.sum_cons, List.map_flatMap]
  rw [← listSum_range]
  congr 1
  rw [List.sum_flatMap]
  simp only [List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- **A later claim's weight at `2^i - 1`** (lane `0`): `θ`'s transpose through `ρ`, `π` on the
lane and slice tables, as `flipOffs` lists them. -/
theorem laterWeights_low (lanes a6 : List E) (ha : a6.length = 6) {i : ℕ} (hi : i < 7) :
    (laterWeights lanes (eqKernel a6)).getD (2 ^ i - 1) 0 =
      ((flipOffs i).map fun o ↦ lanes.getD o.1 0 * (eqKernel a6).getD o.2 0).sum := by
  have hz : 2 ^ i - 1 < 64 := by
    have : 2 ^ i ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hg := gOf_later lanes a6 ha (l := 0) (by omega) hz
  simp only [Nat.mul_zero, zero_add] at hg
  rw [laterWeights, keccakLinearTranspose_getD _ (by omega), thetaT,
    show (2 ^ i - 1) / 64 = 0 from Nat.div_eq_of_lt hz,
    show (2 ^ i - 1) % 64 = 2 ^ i - 1 from Nat.mod_eq_of_lt hz, hg,
    colL_later lanes a6 ha (by omega) hz, colL_later lanes a6 ha (by omega) (by omega),
    flipOffs_sum]
  have he : ∀ k, (eqKernel a6).getD (k % 64) 0 = eqAt a6 (k % 64) := by
    intro k
    rw [eqKernel_getD, ha]
    simp [Nat.mod_lt k (show 0 < 64 by norm_num)]
  have hs : (2 ^ i - 1 + 1) % 64 = 2 ^ i % 64 := by rw [Nat.sub_add_cancel h1]
  simp only [he, kLane, kRho]
  rw [add_assoc, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun y _ ↦ ?_)
  simp only [show (0 % 5 + 1) % 5 = 1 from rfl, show (0 % 5 + 4) % 5 = 4 from rfl]
  rw [hs, Nat.mod_add_mod]

theorem flipOffs_length (i : ℕ) : (flipOffs i).length = 11 := by
  simp [flipOffs, List.length_flatMap]

theorem flipOffs_lt (i : ℕ) : ∀ o ∈ flipOffs i, o.1 < 25 ∧ o.2 < 64 := by
  intro o ho
  simp only [flipOffs, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at ho
  rcases ho with rfl | ⟨y, hy, rfl | rfl⟩
  · exact ⟨keccakPi_lt 0 (by norm_num), Nat.mod_lt _ (by norm_num)⟩
  · exact ⟨keccakPi_lt _ (by omega), Nat.mod_lt _ (by norm_num)⟩
  · exact ⟨keccakPi_lt _ (by omega), Nat.mod_lt _ (by norm_num)⟩

/-- **The slice weight split at the top coordinate** (`slice_weight`). -/
theorem eqAt_six (a6 : List E) (ha : a6.length = 6) {z : ℕ} (hz : z < 64) :
    eqAt a6 z = eqAt (a6.take 5) (z % 32) *
      (if z / 32 = 1 then a6.getD 5 0 else 1 + a6.getD 5 0) := by
  have hs : a6 = a6.take 5 ++ [a6.getD 5 0] := by
    apply List.ext_getElem (by simp [ha])
    intro k h1 h2
    rcases Nat.lt_or_ge k 5 with hk | hk
    · rw [List.getElem_append_left (by simp [ha]; omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp [ha]; omega)]
      have : k = 5 := by simp [ha] at h1; omega
      subst this
      simp [List.getElem?_eq_getElem (show 5 < a6.length by omega)]
  conv_lhs => rw [hs]
  rw [eqAt_append, eqAt_mod (a6.take 5) z, eqAt_cons, eqAt_nil, mul_one]
  simp only [List.length_take, ha, show min 5 6 = 5 from rfl]
  have h32 : z / 2 ^ 5 % 2 = z / 32 := by
    rw [show (2 : ℕ) ^ 5 = 32 from rfl]; omega
  rw [h32, show (2 : ℕ) ^ 5 = 32 from rfl]

/-- **A flip's block**: over `flipOffs i`, the lane weight read at `lp` times the slice weight
`slices[z % 32]·top(z)`, summed into the value `b + 42`. -/
theorem lflipT_holds {lp : V} {sl : ℕ → ℕ} {top top1 i b : ℕ} {lanes : List E}
    (hl : lanes.length = 25) (hlp : ReadsAt rd (σ lp) lanes) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (lflipT lp sl top top1 i b) next kret) :
    σ (.n (b + 42)) = ((flipOffs i).map fun o ↦
      lanes.getD o.1 0 * (σ (.n (sl (o.2 % 32))) * σ (.n (topOf top top1 o.2)))).sum ∧ next := by
  have hlt := flipOffs_lt i
  have hlen := flipOffs_length i
  obtain ⟨o, os, hos⟩ : ∃ o os, flipOffs i = o :: os := by
    rcases h' : flipOffs i with _ | ⟨o, os⟩
    · rw [h'] at hlen; simp at hlen
    · exact ⟨o, os, rfl⟩
  have hosl : os.length = 10 := by rw [hos] at hlen; simpa using hlen
  have hld : ∀ p ∈ flipOffs i, ∀ v, LoadHolds rd (σ lp) p.1 v → v = lanes.getD p.1 0 := by
    intro p hp v hv
    have := hlp p.1 (by rw [hl]; exact (hlt p hp).1)
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact (hlt p hp).1)]
    exact loadHolds_unique hv this
  rw [lflipT, hos] at h
  simp only at h
  rw [holdsList_append, holdsList_range_flatten _ _ (fun _ ↦ rfl)] at h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨l0, m0, p0, hall, hn⟩ := h
  have T : ∀ (q : ℕ × ℕ), q ∈ flipOffs i → ∀ v w x : ℕ, LoadHolds rd (σ lp) q.1 (σ (.n v)) →
      σ (.n w) = σ (.n (sl (q.2 % 32))) * σ (.n (topOf top top1 q.2)) →
      σ (.n x) = σ (.n v) * σ (.n w) →
      σ (.n x) = lanes.getD q.1 0 * (σ (.n (sl (q.2 % 32))) * σ (.n (topOf top top1 q.2)))  := by
    intro q hq v w x hv hw hx
    rw [hx, hw, hld q hq _ hv]
  have hmem0 : o ∈ flipOffs i := by rw [hos]; exact List.mem_cons_self ..
  have hmem : ∀ k < 10, os.getD k default ∈ flipOffs i := by
    intro k hk
    rw [hos, List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_cons_of_mem _ (List.getElem_mem _)
  set F : ℕ × ℕ → E := fun q ↦
    lanes.getD q.1 0 * (σ (.n (sl (q.2 % 32))) * σ (.n (topOf top top1 q.2))) with hF
  have acc : ∀ k ≤ 10, σ (.n (b + 2 + 4 * k)) = F o + ((os.take k).map F).sum := by
    intro k hk
    induction k with
    | zero => simpa [F] using T o hmem0 b (b + 1) (b + 2) l0 m0 p0
    | succ k ih =>
      have hk' := hall k (by omega)
      obtain ⟨lk, mk, pk, ak, -⟩ := hk'
      have tk := T _ (hmem k (by omega)) _ _ _ lk mk pk
      rw [show b + 2 + 4 * (k + 1) = b + 6 + 4 * k by ring, ak, ih (by omega), tk,
        List.take_add_one, List.map_append, List.sum_append, add_assoc]
      congr 2
      rw [List.getElem?_eq_getElem (by omega)]
      simp [F, List.getElem?_eq_getElem (show k < os.length by omega)]
  refine ⟨?_, hn⟩
  have := acc 10 le_rfl
  rw [show b + 2 + 4 * 10 = b + 42 by ring, List.take_of_length_le (by simp [hosl])] at this
  rw [this, hos, List.map_cons, List.sum_cons]

/-- **A later claim's flip**: its weight at `2^i - 1` of lane `0` is the sum over `flipOffs i` of
the lane weight times `eqAt` of the first five slice coordinates and the top one's factor. -/
theorem laterWeights_flip (lanes a6 : List E) (ha : a6.length = 6) {i : ℕ} (hi : i < 7) :
    (laterWeights lanes (eqKernel a6)).getD (2 ^ i - 1) 0 =
      ((flipOffs i).map fun o ↦ lanes.getD o.1 0 * (eqAt (a6.take 5) (o.2 % 32) *
        (if o.2 / 32 = 1 then a6.getD 5 0 else 1 + a6.getD 5 0))).sum := by
  rw [laterWeights_low lanes a6 ha hi]
  refine congrArg List.sum (List.map_congr_left fun o ho ↦ ?_)
  have h64 := (flipOffs_lt i o ho).2
  have h64' : o.2 < 2 ^ 6 := by norm_num; omega
  rw [eqKernel_getD, ha, eqAt_six a6 ha h64]
  simp only [h64', ↓reduceIte]

end
end LeanVM.Guest.B1.VerifySub

/-!
# The first claim's weight

`lanesEqT_holds`: from the lane weights `f` and the local point, the statements compute `low` (`lowT_holds`),
the blocks `Q_k` (`blocksT_holds`), `Σ_lane f[lane]·words[lane]` (`lanesSumT_holds`) times `Q_4`, and per lane
`f[lane]` times its output windows (`owinsT_holds`, `lanesWinT_holds`), all times `low`; with `firstWeight_eq`
(`Algebra`) that is the claim's weights (`firstWeights`) against the equality weights of the local point.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

theorem word_bitc {t : ℕ} (ht : t < 6) : word (2 ^ (2 ^ t) + 1) 0 = 1 + gen ^ 2 ^ t := by
  rw [word_eOfNat, show 2 ^ (2 ^ t) + 1 = 2 ^ (2 ^ t) ^^^ 1 by interval_cases t <;> decide,
    eOfNat_xor, eOfNat_one, ← word_eOfNat, word_two_pow (by interval_cases t <;> decide), add_comm]

/-- A word of the claim's record at `lp`, read. -/
theorem lay_load_word {lp : V} {ws : List E} (h : ReadsAt rd (σ lp) ws) {i : ℕ} (hi : i < ws.length)
    {v : E} (hv : LoadHolds rd (σ lp) i v) : v = ws.getD i 0 := by
  rw [List.getD_eq_getElem _ _ hi]
  exact loadHolds_unique hv (h i hi)

/-- `low`: the low four slice coordinates' factor. -/
theorem lowT_holds {loc : V} {B : ℕ} {locPt : List E} (hloc : ReadsAt rd (σ loc) locPt)
    (hlocL : locPt.length = 11) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (lowT loc B) next kret) :
    σ (.n (B + 22)) = lowF (locPt.take 6) ∧ next := by
  rw [lowT, holdsList_append, holdsList_range_flatten _ _ (fun _ ↦ rfl)] at h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨c0, l1, c2, m3, a4, hT, hn⟩ := h
  have hz : ∀ t < 11, ∀ {v : E}, LoadHolds rd (σ loc) t v → v = locPt.getD t 0 :=
    fun t ht _ hv ↦ lay_load_word hloc (by omega) hv
  have low : ∀ t ≤ 3, σ (.n (B + 4 + 6 * t)) =
      ((List.range (t + 1)).map fun t ↦ 1 + locPt.getD t 0 * (1 + gen ^ 2 ^ t)).prod := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [show B + 4 + 6 * 0 = B + 4 by omega, a4, m3, c0, c2, hz 0 (by omega) l1, word_one,
        show (3 : ℕ) = 2 ^ (2 ^ 0) + 1 from rfl, word_bitc (t := 0) (by omega)]
      simp
    | succ t ih =>
      intro ht
      have hs := hT t (by omega)
      obtain ⟨c1, lt, cw, mt, at', pt, -⟩ := hs
      rw [show B + 4 + 6 * (t + 1) = B + 10 + 6 * t by omega, pt, at', mt, cw, c1,
        ih (by omega), word_one, word_bitc (t := t + 1) (by omega), hz (t + 1) (by omega) lt,
        List.range_succ (n := t + 1), List.map_append, List.prod_append]
      simp
  refine ⟨?_, hn⟩
  rw [show B + 22 = B + 4 + 6 * 3 by omega, low 3 le_rfl, lowF]
  refine congrArg List.prod (List.map_congr_left fun t ht ↦ ?_)
  have := List.mem_range.1 ht
  simp [List.getD_eq_getElem?_getD, show t < 6 by omega]

/-- The blocks: `Q_k` at `blkV B k`. -/
theorem blocksT_holds {loc : V} {B : ℕ} {locPt : List E} (hloc : ReadsAt rd (σ loc) locPt)
    (hlocL : locPt.length = 11) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (blocksT loc B) next kret) :
    (∀ k, k ≤ 4 → σ (.n (blkV B k)) = blockQ (locPt.take 6) k) ∧ next := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, rfl⟩ : ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10,
      locPt = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] := by
    match locPt, hlocL with
    | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], _ =>
      exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, rfl⟩
  simp only [blocksT, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨l4, l5, c2, a3, c4, a5, z6, m6, c7, m8, m9, a10, c11, m12, m13, a14, c15, m16, m17, a18,
    hn⟩ := h
  refine ⟨fun k hk4 ↦ ?_, hn⟩
  have e4 := lay_load_word hloc (by simp) l4
  have e5 := lay_load_word hloc (by simp) l5
  simp only [List.getD_cons_succ, List.getD_cons_zero] at e4 e5
  rw [word_one] at c2 c4
  rw [word_two_pow (a := 16) (by norm_num)] at c7
  rw [word_two_pow (a := 32) (by norm_num)] at c11
  rw [word_two_pow (a := 48) (by norm_num)] at c15
  have hd : (([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] : List E).take 6).drop 4 = [x4, x5] := rfl
  unfold blockQ
  rw [hd]
  interval_cases k <;>
    simp [blkV, Finset.sum_range_succ, eqAt_cons, z6, a18, a14, a10, m6, m17, m13, m9, m8, m12, m16,
      a3, a5, c2, c4, c7, c11, c15, e4, e5]

/-- `Σ_lane f[lane]·words[lane]`. -/
theorem lanesSumT_holds {lp : V} {f : ℕ → ℕ} {B : ℕ} {fl lanes : List E}
    (hfl : ∀ i < 25, σ (.n (f i)) = eqAt fl i) (hlanes : ReadsAt rd (σ lp) lanes)
    (hlen : 25 ≤ lanes.length) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (lanesSumT lp f B) next kret) :
    σ (.n (B + 73)) = ∑ l ∈ range 25, eqAt fl l * lanes.getD l 0 ∧ next := by
  rw [lanesSumT, holdsList_append, holdsList_range_flatten _ _ (fun _ ↦ rfl)] at h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨l0, m0, hL, hn⟩ := h
  have acc : ∀ i ≤ 24, σ (.n (B + 1 + 3 * i)) =
      ∑ l ∈ range (i + 1), eqAt fl l * lanes.getD l 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Finset.sum_range_one]
      rw [m0, hfl 0 (by omega), lay_load_word hlanes (by omega) l0]
    | succ i ih =>
      intro hi
      have hs := hL i (by omega)
      obtain ⟨li, mi, ai, -⟩ := hs
      rw [show B + 1 + 3 * (i + 1) = B + 4 + 3 * i by omega, ai, mi, ih (by omega),
        hfl (i + 1) (by omega), lay_load_word hlanes (by omega) li, Finset.sum_range_succ _ (i + 1)]
  exact ⟨by rw [show B + 73 = B + 1 + 3 * 24 by omega, acc 24 le_rfl], hn⟩

/-- The facts on the output windows the weight section needs. -/
theorem lay_ow_facts : ∀ k < owN, owWord k < keccakOutputWords ∧ 16 ≤ owEnd k ∧ owEnd k ≤ 64 ∧
    owEnd k % 16 = 0 ∧ owFrom k % 16 = 0 ∧ owFrom k < owEnd k := by
  decide

/-- Window `k`'s value: its word times `SCALE` times its blocks. -/
def layOwX (words : List E) (Q : ℕ → E) (k : ℕ) : E :=
  words.getD (owWord k) 0 * owScale k * (Q (owEnd k / 16) + Q (owFrom k / 16))

/-- A running sum's value, `0` before its first term. -/
def layOptV (σ : Val) : Option ℕ → E
  | none => 0
  | some t => σ (.n t)

section windows

variable {lp : V} {blk : ℕ → ℕ} {words : List E} {Q : ℕ → E}
  (hlp : ReadsAt rd (σ lp) words) (hwl : words.length = keccakOutputWords)
  (hblk : ∀ j, j ≤ 4 → σ (.n (blk j)) = Q j)
include hlp hwl hblk

theorem owinCore_holds {k b : ℕ} (hk : k < owN) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (owinCore lp blk k b).1 next kret) :
    σ (.n (owinCore lp blk k b).2) = layOwX words Q k ∧ next := by
  obtain ⟨hw, he16, he64, hem, hfm, hfe⟩ := lay_ow_facts k hk
  have hE := hblk (owEnd k / 16) (by omega)
  have hF := hblk (owFrom k / 16) (by omega)
  have hld : ∀ {v}, LoadHolds rd (σ lp) (owWord k) v → v = words.getD (owWord k) 0 :=
    fun hv ↦ lay_load_word hlp (by omega) hv
  unfold owinCore at h ⊢
  by_cases hS : owScaleW k = (1, 0, 0) <;>
    simp only [hS, ↓reduceIte, List.nil_append, List.cons_append, Stmt.HoldsList, Stmt.Holds,
      Atom.Holds] at h ⊢
  · obtain ⟨l0, a1, m2, hn⟩ := h
    refine ⟨?_, hn⟩
    rw [m2, a1, hld l0, hE, hF]
    simp only [layOwX, owScale, hS, word_one, mul_one]
  · obtain ⟨l0, c1, m2, a3, m4, hn⟩ := h
    refine ⟨?_, hn⟩
    rw [m4, m2, a3, hld l0, c1, hE, hF]
    rfl

theorem owinT_holds {k b : ℕ} (hk : k < owN) {acc : Option ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (owinT lp blk k b acc).1 next kret) :
    σ (.n (owinT lp blk k b acc).2.2) = layOptV σ acc + layOwX words Q k ∧ next := by
  cases acc with
  | none =>
    obtain ⟨hv, hn⟩ := owinCore_holds hlp hwl hblk hk h
    exact ⟨by rw [layOptV, zero_add]; exact hv, hn⟩
  | some t =>
    simp only [owinT, holdsList_append] at h ⊢
    obtain ⟨hv, h⟩ := owinCore_holds hlp hwl hblk hk h
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
    obtain ⟨a, hn⟩ := h
    exact ⟨by rw [a, hv, layOptV], hn⟩

theorem owinsT_holds : ∀ (ks : List ℕ) (b : ℕ) (acc : Option ℕ), (∀ k ∈ ks, k < owN) →
    ∀ {next : Prop} {kret : List E → Prop},
    Stmt.HoldsList C rd σ (owinsT lp blk ks b acc).1 next kret →
    layOptV σ (owinsT lp blk ks b acc).2.2 = layOptV σ acc + (ks.map (layOwX words Q)).sum ∧ next
  | [], b, acc, _, next, kret, h => by simpa [owinsT, Stmt.HoldsList] using h
  | k :: ks, b, acc, hks, next, kret, h => by
    simp only [owinsT, holdsList_append] at h ⊢
    obtain ⟨hv, h⟩ := owinT_holds hlp hwl hblk (hks k (List.mem_cons_self ..)) h
    obtain ⟨hv', hn⟩ := owinsT_holds ks _ _ (fun k' hk' ↦ hks k' (List.mem_cons_of_mem _ hk')) h
    refine ⟨?_, hn⟩
    rw [hv', layOptV, hv, List.map_cons, List.sum_cons, add_assoc]

end windows

theorem owinsT_none (lp : V) (blk : ℕ → ℕ) : ∀ (ks : List ℕ) (b : ℕ) (acc : Option ℕ),
    (owinsT lp blk ks b acc).2.2 = none → ks = [] ∧ acc = none
  | [], _, _, h => ⟨rfl, h⟩
  | k :: ks, b, acc, h => by
    simp only [owinsT] at h
    exact absurd (owinsT_none lp blk ks _ _ h).2 (by simp)

theorem lanesWinT_holds {lp : V} {blk f : ℕ → ℕ} {words : List E} {Q : ℕ → E}
    (hlp : ReadsAt rd (σ lp) words) (hwl : words.length = keccakOutputWords)
    (hblk : ∀ j, j ≤ 4 → σ (.n (blk j)) = Q j) :
    ∀ (ls : List ℕ) (b tot : ℕ) {next : Prop} {kret : List E → Prop},
    Stmt.HoldsList C rd σ (lanesWinT lp blk f ls b tot).1 next kret →
    σ (.n (lanesWinT lp blk f ls b tot).2.2) = σ (.n tot) +
      (ls.map fun l ↦ σ (.n (f l)) * ((owLanes l).map (layOwX words Q)).sum).sum ∧ next
  | [], b, tot, next, kret, h => by simpa [lanesWinT, Stmt.HoldsList] using h
  | l :: ls, b, tot, next, kret, h => by
    have hks : ∀ k ∈ owLanes l, k < owN := fun k hk ↦ by
      simp only [owLanes, List.mem_filter, List.mem_range] at hk
      exact hk.1
    rcases hr : owinsT lp blk (owLanes l) b none with ⟨s, b', _ | w⟩
    · obtain ⟨he, -⟩ := owinsT_none lp blk (owLanes l) b none (by rw [hr])
      simp only [lanesWinT, hr] at h ⊢
      obtain ⟨hv, hn⟩ := lanesWinT_holds hlp hwl hblk ls b tot h
      refine ⟨?_, hn⟩
      rw [hv, List.map_cons, List.sum_cons, he]
      simp
    · simp only [lanesWinT, hr, holdsList_append] at h ⊢
      rw [show s = (owinsT lp blk (owLanes l) b none).1 by rw [hr]] at h
      obtain ⟨hv, h⟩ := owinsT_holds hlp hwl hblk (owLanes l) b none hks h
      rw [hr] at hv
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
      obtain ⟨m, a, h⟩ := h
      obtain ⟨hv', hn⟩ := lanesWinT_holds hlp hwl hblk ls _ _ h
      refine ⟨?_, hn⟩
      simp only [layOptV, zero_add] at hv
      rw [hv', a, m, hv, List.map_cons, List.sum_cons, add_assoc]

/-- **The first claim's weight**, as the guest computes it: `low` times the lanes' part with `Q_4`
and the lanes' windows (`firstWeight_eq`'s form). -/
theorem lanesEqT_holds {lp loc : V} {f : ℕ → ℕ} {B : ℕ} {lanes locPt : List E}
    (hfl : ∀ i < 25, σ (.n (f i)) = eqAt (locPt.drop 6) i) (hlanes : ReadsAt rd (σ lp) lanes)
    (hlen : lanes.length = keccakOutputWords) (hloc : ReadsAt rd (σ loc) locPt)
    (hlocL : locPt.length = 11) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (lanesEqT lp loc f B) next kret) :
    σ (.n (firstWins lp f B).2.1) = lowF (locPt.take 6) * ((∑ l ∈ range 25, eqAt (locPt.drop 6) l *
        lanes.getD l 0) * blockQ (locPt.take 6) 4 +
      ∑ l ∈ range 25, eqAt (locPt.drop 6) l * ((owLanes l).map fun k ↦
        lanes.getD (owWord k) 0 * owScale k *
          (blockQ (locPt.take 6) (owEnd k / 16) + blockQ (locPt.take 6) (owFrom k / 16))).sum) ∧
      next := by
  simp only [lanesEqT, firstWins, holdsList_append] at h ⊢
  obtain ⟨hlow, h⟩ := lowT_holds hloc hlocL h
  obtain ⟨hblk, h⟩ := blocksT_holds hloc hlocL h
  obtain ⟨hsum, h⟩ := lanesSumT_holds hfl hlanes (by rw [hlen]; decide) h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨m117, h⟩ := h
  obtain ⟨hw, h⟩ := lanesWinT_holds hlanes hlen hblk (List.range 25) _ _ h
  obtain ⟨mf, hn⟩ := h
  have hS : ((List.range 25).map fun l ↦ σ (.n (f l)) *
      ((owLanes l).map (layOwX lanes (blockQ (locPt.take 6)))).sum).sum =
      ∑ l ∈ range 25, eqAt (locPt.drop 6) l * ((owLanes l).map fun k ↦
        lanes.getD (owWord k) 0 * owScale k *
          (blockQ (locPt.take 6) (owEnd k / 16) + blockQ (locPt.take 6) (owFrom k / 16))).sum := by
    rw [← Finset.sum_range_eq_sum_map_range]
    exact Finset.sum_congr rfl fun l hl ↦ by rw [hfl l (Finset.mem_range.1 hl)]; rfl
  refine ⟨?_, hn⟩
  rw [mf, hw, hS, hlow, m117, show B + 116 = B + 43 + 73 by omega, hsum, hblk 4 le_rfl]

end
end LeanVM.Guest.B1.VerifySub

/-!
# The tail

`tailT_holds`: from the local point (its lane weights `f` and its words at `loc`), `t`'s words
packed, and the capacity after the local rounds, the tail's statements give the final check, the
squeeze of `β` after `t`, the next claim's value, point, local point, lanes (`lanesOut`) and slices
(`eqKernel` of the local point's first six coordinates), and the return: the capacity after `β`
and the cursor past `t`.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "keccak_layer__L1"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- The next claim's lanes. -/
theorem lanesOutT_holds {beta lp B : ℕ} {f : ℕ → ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (lanesOutT beta f lp B) next kret) :
    (∀ i < 25, σ (.n (B + 4 * i + 3)) = σ (.n (f i)) + σ (.n beta) *
        (σ (.n (f ((i % 5 + 4) % 5 + 5 * (i / 5)))) + σ (.n beta) *
          σ (.n (f ((i % 5 + 3) % 5 + 5 * (i / 5))))) ∧
      LoadHolds rd (σ (.n lp)) i (σ (.n (B + 4 * i + 3)))) ∧ next := by
  rw [lanesOutT, holdsList_range_flatten _ _ (fun _ ↦ rfl)] at h
  refine ⟨fun i hi ↦ ?_, h.2⟩
  have hi' := h.1 i hi
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hi'
  obtain ⟨e0, e1, e2, e3, l⟩ := hi'
  exact ⟨by rw [e3, e2, e1, e0], l⟩

theorem word_2p36 : word 68719476736 0 = gen ^ 36 := by
  rw [show (68719476736 : ℕ) = 2 ^ 36 from rfl]; exact word_two_pow (by decide)

theorem lflipBlk_noRet (lp : V) (sl : ℕ → ℕ) (top top1 i b : ℕ) (s : Stmt) :
    Stmt.noRetList (lflipT lp sl top top1 i b ++ [s]) = Stmt.noRetList [s] := by
  rw [Core.noRetList_append]
  unfold lflipT
  split
  · rfl
  · rw [Core.noRetList_append, noRetList_flatten_map _ (fun k ↦ rfl)]
    rfl

/-- **The tail**, from the capacity the local rounds leave. -/
theorem tailT_holds {o q W wv z : ℕ}
    {locPt : List E} {SR : KeccakState} (hlocL : locPt.length = 11)
    (hloc : ReadsAt rd (σ (.n (o + v% "local_point"))) locPt)
    (hf : ∀ i < 25, σ (.n (laneW q i)) = eqAt (locPt.drop 6) i)
    (hcR : CapV σ (vRun (q + val% «keccak_layer__L0» "round_cap[10]") 5) SR) (hz : σ (.n z) = 0)
    (p1 : FsPackOk σ (.n (q + val% «keccak_layer__L0» "t[0]")) (q + val% «keccak_layer__L0» "t[0]" + 1) dsObserve)
    (p2 : FsPackOk σ (.n (q + val% «keccak_layer__L0» "t[1]")) (q + val% «keccak_layer__L0» "t[1]" + 1) dsObserve)
    (p3 : FsPackOk σ (.n (q + val% «keccak_layer__L0» "t[2]")) (q + val% «keccak_layer__L0» "t[2]" + 1) dsObserve)
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (tailT o q W wv z) next kret) :
      σ (.n wv) * (σ (.n (o + v% "kappa_out")) * σ (.n (q + val% «keccak_layer__L0» "t[0]")) +
        (σ (.n (o + v% "kappa_out")) + σ (.n (q + val% «keccak_layer__L0» "t[1]"))) *
            σ (.n (q + val% «keccak_layer__L0» "t[2]"))) = σ (.n (q + val% «keccak_layer__L0» "local_value")) ∧
      ((⟨SR, []⟩ : Fs).absorbAll
        [σ (.n (q + val% «keccak_layer__L0» "t[0]")), σ (.n (q + val% «keccak_layer__L0» "t[1]")),
          σ (.n (q + val% «keccak_layer__L0» "t[2]"))] dsObserve).squeeze.1 =
        σ (.n (W + 20)) ∧
      ((⟨SR, []⟩ : Fs).absorbAll
        [σ (.n (q + val% «keccak_layer__L0» "t[0]")), σ (.n (q + val% «keccak_layer__L0» "t[1]")),
          σ (.n (q + val% «keccak_layer__L0» "t[2]"))] dsObserve).squeeze.2.pend = [] ∧
      StateAt rd (σ (.n (topV (W + 13) + 306))) ((⟨SR, []⟩ : Fs).absorbAll
        [σ (.n (q + val% «keccak_layer__L0» "t[0]")), σ (.n (q + val% «keccak_layer__L0» "t[1]")),
          σ (.n (q + val% «keccak_layer__L0» "t[2]"))] dsObserve).squeeze.2.state ∧
      LoadHolds rd (σ (.n v% "out")) 0 (σ (.n (q + val% «keccak_layer__L0» "t[0]")) + σ (.n (W + 20)) *
        (σ (.n (q + val% «keccak_layer__L0» "t[1]")) + σ (.n (W + 20)) * σ (.n (q + val% «keccak_layer__L0» "t[2]")))) ∧
      LoadHolds rd (σ (.n v% "out")) 2 (σ (.n (o + v% "points"))) ∧
      LoadHolds rd (σ (.n v% "out")) 4 (σ (.n (o + v% "local_point"))) ∧
      LoadHolds rd (σ (.n v% "out")) 3 (σ (.n (W + 25))) ∧
      ReadsAt rd (σ (.n (W + 25))) (lanesOut locPt (σ (.n (W + 20)))) ∧
      LoadHolds rd (σ (.n v% "out")) 5 (σ (.n (topV (W + 13) + 3))) ∧
      ReadsAt rd (σ (.n (topV (W + 13) + 3)))
        (flipsOf (laterWeights (lanesOut locPt (σ (.n (W + 20)))) (eqKernel (locPt.take 6)))) ∧
      kret [σ (.n (topV (W + 13) + 306)), σ (.n (o + v% "last_cursor")) * gen ^ 36] := by
  simp only [tailT, holdsList_append, List.append_assoc, holds_challengeT] at h
  simp only [permA, addrT, Stmt.HoldsList, Stmt.Holds] at h
  obtain ⟨e0, e2, e3, e4, e5, heq, hk, hch, h⟩ := h
  obtain ⟨o1, o2, o3, o4, lo0, lo2, lo4, -, h⟩ := h
  simp only [Atom.Holds] at e0 e2 e3 e4 e5 heq o1 o2 o3 o4 lo0 lo2 lo4
  obtain ⟨hl, h⟩ := lanesOutT_holds h
  obtain ⟨lo3, h⟩ := h
  simp only [Atom.Holds] at lo3
  obtain ⟨⟨rs, hrsL, hrs, hent⟩, h⟩ := eqfT_holds (by omega) (by omega) (by decide) (by decide) h
  obtain ⟨ltop, c1, etop, -, h⟩ := h
  simp only [Atom.Holds] at ltop c1 etop
  rw [lflipsT, holdsList_range_flatten _ _ (fun i ↦ by rw [lflipBlk_noRet]; rfl)] at h
  obtain ⟨hfl, lo5, h⟩ := h
  simp only [Atom.Holds] at lo5
  obtain ⟨hA, hcp, c0', c1', c2', hret⟩ := h
  simp only [Atom.Holds] at hcp c0' c1' c2'
  obtain ⟨q1, q2, q3⟩ := sq3_run (a := q + val% «keccak_layer__L0» "t[0]") p1
    (by simpa [Nat.add_assoc] using p2) (by simpa [Nat.add_assoc] using p3)
    hz hcR hk hch
  have hst : StateAt rd (σ (.n (topV (W + 13) + 306))) ((⟨SR, []⟩ : Fs).absorbAll
      [σ (.n (q + val% «keccak_layer__L0» "t[0]")), σ (.n (q + val% «keccak_layer__L0» "t[1]")),
        σ (.n (q + val% «keccak_layer__L0» "t[2]"))] dsObserve).squeeze.2.state := by
    rw [hcp]
    exact addrT_stateAt (by simp) hA (by simpa [Nat.add_assoc] using q2)
  have hrs5 : rs = locPt.take 5 := by
    apply List.ext_getElem (by simp [hrsL, hlocL])
    intro k h1 h2
    have := hloc k (by omega)
    simp only [Nat.zero_add] at hrs
    rw [List.getElem_take]
    exact loadHolds_unique (hrs k h1) this
  have htop : σ (.n (topV (W + 13))) = locPt.getD 5 0 := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact loadHolds_unique ltop (hloc 5 (by omega))
  have hlanes : ReadsAt rd (σ (.n (W + 25))) (lanesOut locPt (σ (.n (W + 20)))) := by
    intro k hk
    simp only [lanesOut, List.length_map, List.length_range] at hk
    have := (hl k hk).2
    rw [(hl k hk).1, hf k hk, hf ((k % 5 + 4) % 5 + 5 * (k / 5)) (by omega),
      hf ((k % 5 + 3) % 5 + 5 * (k / 5)) (by omega)] at this
    simp only [lanesOut, List.getElem_map, List.getElem_range]
    exact this
  refine ⟨?_, by simpa [Nat.add_assoc] using q1.symm, q3, hst, ?_, lo2, lo4, lo3, hlanes, lo5, ?_,
    ?_⟩
  · rw [← eq_of_add_eq_zero' heq, e5, e4, e3, e2, e0]
  · rw [o4, o3, o2, o1] at lo0
    simpa [Nat.add_assoc] using lo0
  · intro i hi
    simp only [flipsOf, List.length_map, List.length_range] at hi
    have hb := hfl i hi
    rw [holdsList_append] at hb
    have hlanes' : ReadsAt rd (σ (.n (W + 13 + 12))) (lanesOut locPt (σ (.n (W + 20)))) := hlanes
    obtain ⟨hv, hst⟩ := lflipT_holds (lanesOut_length _ _) hlanes' hb
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at hst
    simp only [flipsOf, List.getElem_map, List.getElem_range]
    rw [laterWeights_flip _ _ (by simp [hlocL]) hi]
    convert hst.1 using 1
    rw [hv]
    refine congrArg List.sum (List.map_congr_left fun o ho ↦ ?_)
    have h64 := (flipOffs_lt i o ho).2
    rw [hent _ (Nat.mod_lt _ (by norm_num)), hrs5, List.take_take, show min 5 6 = 5 from rfl]
    congr 2
    simp only [topOf]
    rw [List.getD_eq_getElem _ _ (by simp [hlocL]), List.getElem_take,
      ← List.getD_eq_getElem _ 0 (by omega), ← htop]
    split
    · rfl
    · rw [etop, c1, word_one]
  · convert hret using 1
    simp only [List.map_cons, List.map_nil, c2', c1', c0', word_2p36]

end
end LeanVM.Guest.B1.VerifySub

/-!
# A layer, assembled

`layer_sound`: a specialization whose body is `layerT first`, given `WeightOk first (layOff first) (locOff first)`
(the weight section computes the claim's weights against the local point's equality weights),
meets `MeaningKeccakLayer first`: its
sections give the facts `LayerW` collects, and `layer_of_w` turns them into the meaning.
`weightOk_one`: the first claim's weight section.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "keccak_layer__L1"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

/-- **What the weight section must compute**: from the claim's record and the local point (at
`loc`, `local_point`, its lane weights at `laneW q`), the weight value is the claim's weights against
the local point's equality weights. -/
def WeightOk (first o q : ℕ) : Prop :=
  ∀ (C : CallRel) (rd : Reader) (σ : Val) (c : KeccakClaim) (y : ℕ) (locPt : List E)
    (next : Prop) (kret : List E → Prop),
    ClaimRec rd (first = 1) (σ (.n v% "claim")) c y → locPt.length = 11 →
    ReadsAt rd (σ (.n (o + v% "local_point"))) locPt →
    (∀ i < 25, σ (.n (laneW q i)) = eqAt (locPt.drop 6) i) →
    Stmt.HoldsList C rd σ (weightT first o q) next kret →
    σ (.n (weightVal first q)) = dot ((eqKernel locPt).take keccakBits) c.weights ∧ next

/-- **The first claim's weight section**. -/
theorem weightOk_one (o q : ℕ) : WeightOk 1 o q := by
  intro C rd σ c y locPt next kret hcr hlocL hloc hf h
  obtain ⟨-, -, -, -, -, -, lp, lanes, hlp, hlanes, hw⟩ := hcr
  simp only [decide_true, ↓reduceIte] at hw
  obtain ⟨hlen, hw⟩ := hw
  simp only [weightT, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨hl3, h⟩ := h
  rw [← loadHolds_unique hl3 hlp] at hlanes
  obtain ⟨hv, hn⟩ := lanesEqT_holds hf hlanes hlen hloc hlocL h
  refine ⟨?_, hn⟩
  rw [show weightVal 1 q = (firstWins (.n (q + val% «keccak_layer__L0» "claim_lanes")) (laneW q)
      (q + val% «keccak_layer__L0» "claim_local")).2.1 by simp [weightVal],
    hv, hw, firstWeight_eq locPt lanes hlocL]

theorem fsNext_load {cur : V} {off b : ℕ} {next : Prop} {kret : List E → Prop} {C : CallRel}
    {rd : Reader} {σ : Val} (h : Stmt.HoldsList C rd σ (fsNextT cur off b) next kret) :
    (LoadHolds rd (σ cur) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsObserve) ∧ next :=
  (holds_fsNextT cur off b next kret).1 h

/-- **A layer, assembled.** -/
theorem layer_sound {first : ℕ} (hfirst : first < 2)
    (hW : WeightOk first (layOff first) (locOff first))
    {fn : Fn} (hfind : coreProgram.find? (layerName first) = some fn)
    (hbody : fn.body = layerT first)
    (hparams : fn.params = (List.range 11).map V.n)
    (rd : Reader)
    (args rets : List E) (h : coreProgram.Rel rd (layerName first) args rets) :
    MeaningKeccakLayer first rd args rets := by
  obtain ⟨σ, hpar, hb⟩ := (rel_iff_sem hfind args rets).mp h
  rw [hparams] at hpar
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append] at hpar
  subst hpar
  simp only [MeaningKeccakLayer]
  intro S htok y step c w hy1 hy32 hyg hsg hrg hcr hw hiota
  rw [hbody, layerT] at hb
  rw [holdsList_append, holdsList_append, holdsList_append, holdsList_append, holdsList_append,
    holdsList_append, holdsList_append, holdsList_append, holdsList_append, holdsList_append] at hb
  rw [layerLocalT, loc0Pre] at hb
  generalize ho : layOff first = o at hb hW
  generalize hq : locOff first = q at hb hW
  have hoff : LayS (o + v% "s") := by
    subst ho
    interval_cases first
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- the product, `s`'s challenge and `s`
  replace hb := layerA_holds hfirst (S := S) htok hcr hw hb
  rw [ho] at hb
  obtain ⟨hrd, hproj, hsq1, hsq2, hsq3, hpad, hb⟩ := hb
  obtain ⟨hpt, hb⟩ := pointT_holds hb
  obtain ⟨hl, -⟩ := prodTab_facts first hfirst
  -- the instance weights
  obtain ⟨hmuOut, hkapOut⟩ := rmfeBlock_holds hoff hb
  have hkap := atom_of_block (rmfeBlock_atoms (o + v% "s")) hb _ (rmfeBlock_kappa hoff)
  simp only [Atom.Holds] at hkap
  rw [show o + v% "s" + 81 = o + v% "kappa_out" by omega] at hkap
  replace hb := ((holdsList_atoms (allAtoms_of_all (rmfeBlock_atoms (o + v% "s"))) _ _).1 hb).2
  -- Horner
  replace hb := hornerT_holds (cs := (prodTab first).map fun p ↦ σ (.n p.a))
    (by simp [hl]) (fun k hk ↦ by
      rw [List.getD_eq_getElem ((prodTab first).map _) _ (by simp [hl]; omega), List.getElem_map,
        List.getD_eq_getElem (prodTab first) _ (by omega)]) hb
  obtain ⟨hhor, hb⟩ := hb
  have e777 : σ (.n (o + v% "prod_s")) =
      polyEval ((prodTab first).map fun p ↦ σ (.n p.a)) (σ (.n (o + v% "s"))) := hhor
  clear hhor
  have hprodL : ((prodTab first).map fun p ↦ σ (.n p.a)).length = productBits := by simp [hl]; rfl
  generalize (prodTab first).map (fun p ↦ σ (.n p.a)) = prod at hrd hproj hsq1 hsq2 hsq3 e777 hprodL
  clear hl
  -- the pack rounds
  replace hb := packSetupT_holds hb
  obtain ⟨hpp, hrec0, hA, hik, hloopC, e787, hik', hremC, hb⟩ := hb
  replace hb := lastT_holds hb
  obtain ⟨e799, hlastR, hb⟩ := hb
  rw [e799, e787] at hlastR
  obtain ⟨-, hptL, -, -, -, ⟨pp', hpp', hppR⟩, -⟩ := id hcr
  have epp : σ (.n (o + v% "prev_point")) = pp' := loadHolds_unique hpp hpp'
  rw [e777, hpt, ← hsq1] at hrec0
  have hp0 := (addrT_stateAt (by simp) hA hsq3).ptrOf
  obtain ⟨msgsP, chs, hmL, hmR, hchR, hchL, hcurL, SL, hpack, htL⟩ :=
    pack_chain hfirst hsg hrg hy32 hptL (epp ▸ hppR) hrec0 hp0 ⟨hik, hloopC⟩
      ⟨hik', hremC⟩ hlastR
  -- the local rounds
  replace hb := localRounds_run (S := SL) (by interval_cases first <;> exact allAtoms_of_all rfl) (fun H ↦ by
    have hst : StLoadOk rd σ (.n (o + v% "last_fs")) (o + v% "local_cap") := fun j hj ↦
      H (.load (.n (o + v% "local_cap" + j)) (.n (o + v% "last_fs")) (8 + j))
        (List.mem_append_left _ (by interval_cases j <;> simp [stLoadT]))
    refine ⟨capV_of_load hst htL, ?_⟩
    interval_cases first
    · exact hpad rfl
    · exact (H (.const (.n (zeroV 1)) 0) (List.mem_append_right _ (by simp [padRunT, zeroV])))) 11 (by omega) hb
  obtain ⟨⟨msgs, hmL', hmR', hlocR, hvR, hpeR, hcR, hz⟩, hb⟩ := hb
  have e10 : lrC (o + v% "round") (q + val% «keccak_layer__L0» "round_run[0]") (11 - 1) = q + val% «keccak_layer__L0»
      "round_run[10]" := by simp [lrC, lrA]
  rw [e10, show q + val% «keccak_layer__L0» "round_run[10]" + 23 = q + val% «keccak_layer__L0» "local_value" by omega]
      at hvR
  rw [e10, show q + val% «keccak_layer__L0» "round_run[10]" + 8 = q + val% «keccak_layer__L0» "round_cap[10]" by omega]
      at hcR
  -- `t`
  rw [tReadsT, holdsList_append, holdsList_append] at hb
  replace hb := fsNext_load hb
  obtain ⟨⟨lt0, p1⟩, hb⟩ := hb
  replace hb := fsNext_load hb
  obtain ⟨⟨lt1, p2⟩, hb⟩ := hb
  replace hb := fsNext_load hb
  obtain ⟨⟨lt2, p3⟩, hb⟩ := hb
  -- the lane weights of the local point
  replace hb := eqfT_holds (by omega) (by omega) (by decide) (by decide) hb
  obtain ⟨⟨rs, hrsL, hrs, hent⟩, hb⟩ := hb
  generalize hlp : (localRunF msgs (σ (.n (o + v% "last_value"))) ⟨SL, []⟩).1.1 = locPt at hlocR
  have hlocL : locPt.length = 11 := by rw [← hlp, localRunF_length, hmL']
  have hrs6 : rs = locPt.drop 6 := by
    apply List.ext_getElem (by simp [hrsL, hlocL])
    intro k h1 h2
    rw [List.getElem_drop]
    exact loadHolds_unique (hrs k h1) (hlocR (6 + k) (by omega))
  have hf' : ∀ i < 25, σ (.n (laneW q i)) = eqAt (locPt.drop 6) i := by
    intro i hi
    rw [← hrs6]
    exact hent i hi
  clear hrs hent hrs6
  -- the weight
  replace hb := hW _ rd σ c y locPt _ _ hcr hlocL hlocR hf' hb
  obtain ⟨hwv, hb⟩ := hb
  -- the tail
  generalize weightEnd first q = WE at hb
  generalize weightVal first q = WV at hb hwv
  replace hb := tailT_holds hlocL hlocR hf' hcR hz p1 p2 p3 hb
  obtain ⟨hfinal, hb1, hb2, hb3, hout0, hout2, hout4, hout3, hlanes, hout5, hflips, hret⟩ := hb
  have hk685 : σ (.n (o + v% "kappa_out")) = sumE (keccakInstanceWeights (σ (.n (o + v% "s")))) :=
    loadHolds_unique hkap hkapOut
  have hcur : σ (.n (o + v% "last_cursor")) =
      σ (.n v% "cursor@1") * gen ^ (productBits + 2 * c.point.length) := by
    rw [hcurL, hptL, mul_assoc, ← pow_add]
    rfl
  have W : LayerW first rd S (σ (.n v% "cursor@1"))
      (σ (.n v% "out")) (σ (.n v% "iota")) rets c w :=
    { prod := prod
      hprodL := hprodL
      hprod := hrd
      hproj := hproj
      hmuOut := by rw [layerPt, hsq1, ← hpt]; exact hmuOut
      hkapOut := by rw [layerPt, hsq1, ← hpt]; exact hkapOut
      pt := σ (.n (o + v% "points"))
      msgsP := msgsP
      chs := chs
      hmPL := hmL.trans hptL.symm
      hmP := hmR
      hchR := hchR
      hchL := hchL.trans hptL.symm
      vL := σ (.n (o + v% "last_value"))
      SL := SL
      hpack := by rw [Fs.eq_of_pend hsq2]; exact hpack
      msgs := msgs
      hmsgsL := hmL'
      hmsgs := by rw [← hcur]; exact hmR'
      loc := σ (.n (o + v% "local_point"))
      locPt := locPt
      vR := σ (.n (q + val% «keccak_layer__L0» "local_value"))
      SR := (localRunF msgs (σ (.n (o + v% "last_value"))) ⟨SL, []⟩).2.state
      hlocal := Prod.ext (Prod.ext hlp hvR) (Fs.eq_of_pend hpeR)
      hloc := hlocR
      t0 := σ (.n (q + val% «keccak_layer__L0» "t[0]"))
      t1 := σ (.n (q + val% «keccak_layer__L0» "t[1]"))
      t2 := σ (.n (q + val% «keccak_layer__L0» "t[2]"))
      ht := by
        rw [pow_add, ← mul_assoc, ← hcur, readsAt_gen_pow_mul]
        intro k hk
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k
        · exact lt0
        · exact lt1
        · exact lt2
      hfin := by rw [layerPt, hsq1, ← hpt, ← hk685, ← hwv]; exact hfinal
      beta := σ (.n (WE + 20))
      SB := ((⟨(localRunF msgs (σ (.n (o + v% "last_value"))) ⟨SL, []⟩).2.state, []⟩ : Fs).absorbAll
        [σ (.n (q + val% «keccak_layer__L0» "t[0]")), σ (.n (q + val% «keccak_layer__L0» "t[1]")),
          σ (.n (q + val% «keccak_layer__L0» "t[2]"))] dsObserve).squeeze.2.state
      hbeta := Prod.ext hb1 (Fs.eq_of_pend hb2)
      tB := σ (.n (topV (WE + 13) + 306))
      htB := hb3
      hout0 := hout0
      hout2 := hout2
      hout4 := hout4
      lo := σ (.n (WE + 25))
      fl := σ (.n (topV (WE + 13) + 3))
      hout3 := hout3
      hlanes := hlanes
      hout5 := hout5
      hflips := hflips
      hrets := by
        rw [← hret, hcur, mul_assoc, ← pow_add] }
  exact layer_of_w hcr hiota W

end
end LeanVM.Guest.B1.VerifySub
