/-
  LeanVM.Guest.B1.KeccakGkr.LayerProof

  `keccak_layer`'s two specializations against `MeaningKeccakLayer`, from the template's
  sections; the weight section enters as `WeightOk first o`.
-/

module

import LeanVM.Guest.B1.KeccakGkr.LayerSecA
import LeanVM.Guest.B1.KeccakGkr.LayerSecB
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
public import LeanVM.Guest.B1.KeccakGkr.LayerT
import LeanVM.Guest.B1.KeccakGkr.FormT
import LeanVM.ToMathlib.List
public import LeanVM.Guest.B1.KeccakGkr.Algebra
public import LeanVM.Guest.B1.Bits.Grind
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Guest.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# The flips

* `laterWeights_low`: a later claim's weight at `2^i - 1` of lane `0` is the sum over
  `flipOffs i` of the lane weight times the slice weight;
* `eqAt_six`: the slice weight `eqAt a₆ z` is `eqAt a₅ (z % 32)` times the top coordinate's
  factor (`slice_weight`);
* `lflipT_holds`: the block `lflipT` sums those products.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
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

`firstWeightT_holds`: the statements compute `low · (lanes · fac₄ fac₅ + pieces)` from the lane
weights `f`, the local point `l` and the word table: `lanes = Σ_lane f[lane]·words[lane]`,
`pieces = Σ_{i < 9} f[⌊i/4⌋]·eq((l₄, l₅), i % 4)·words[25 + i]`, `fac₄ = 1 + l₄ (1 + g^16)`,
`fac₅ = 1 + l₅ (1 + g^32)`, `low = Π_{t < 4} (1 + l_t (1 + g^(2^t)))`; with `firstWeight_eq`
(`Algebra`) that is the claim's weights (`firstWeights`) against the equality weights of the local
point.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

theorem word_bitc {t : ℕ} (ht : t < 6) : word (2 ^ (2 ^ t) + 1) 0 = 1 + gen ^ 2 ^ t := by
  rw [word_eOfNat, show 2 ^ (2 ^ t) + 1 = 2 ^ (2 ^ t) ^^^ 1 by interval_cases t <;> decide,
    eOfNat_xor, eOfNat_one, ← word_eOfNat, word_two_pow (by interval_cases t <;> decide), add_comm]

/-- `eq((a, b), m)` for the four `m < 4`. -/
theorem eqAt_two (a b : E) {m : ℕ} (hm : m < 4) :
    eqAt [a, b] m = (if m % 2 = 1 then a else 1 + a) * (if m / 2 = 1 then b else 1 + b) := by
  rw [eqAt_cons, eqAt_cons, eqAt_nil, mul_one]
  congr 2
  interval_cases m <;> rfl

/-- **The first claim's weight**. -/
theorem firstWeightT_holds {lp loc : V} {f : ℕ → ℕ} {B : ℕ} {fl words locPt : List E}
    (hfl : ∀ i < 25, σ (.n (f i)) = eqAt fl i) (hwords : ReadsAt rd (σ lp) words)
    (hlen : words.length = 34) (hloc : ReadsAt rd (σ loc) locPt) (hlocL : locPt.length = 11)
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (firstWeightT lp loc f B) next kret) :
    σ (.n (B + 153)) = lowProd locPt 4 * ((∑ l ∈ range 25, eqAt fl l * words.getD l 0) *
        ((1 + locPt.getD 4 0 * (1 + gen ^ 16)) * (1 + locPt.getD 5 0 * (1 + gen ^ 32))) +
      ∑ i ∈ range 9, eqAt fl (i / 4) * eqAt [locPt.getD 4 0, locPt.getD 5 0] (i % 4) *
        words.getD (25 + i) 0) ∧ next := by
  rw [firstWeightT, holdsList_append, holdsList_append, holdsList_append, holdsList_append,
    lanesDotT, holdsList_append, lowT, holdsList_append, piecesT, holdsList_append] at h
  simp only [topT, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨l0, m0, h⟩ := h
  rw [holdsList_range_flatten _ _ (fun _ ↦ rfl)] at h
  obtain ⟨hL, c74, l75, c76, m77, a78, h⟩ := h
  rw [holdsList_range_flatten _ _ (fun _ ↦ rfl)] at h
  obtain ⟨hT, l97, l98, c99, a100, c101, a102, m103, m104, m105, m106, m107, l108, m109, h⟩ := h
  rw [holdsList_range_flatten _ _ (fun _ ↦ rfl)] at h
  obtain ⟨hP, c142, c143, m144, a145, c146, c147, m148, a149, m150, m151, a152, m153, hn⟩ := h
  have word : ∀ i < 34, ∀ {v : E}, LoadHolds rd (σ lp) i v → v = words.getD i 0 := by
    intro i hi v hv
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact loadHolds_unique hv (hwords i (by omega))
  have hlocv : ∀ t < 11, ∀ {v : E}, LoadHolds rd (σ loc) t v → v = locPt.getD t 0 := by
    intro t ht v hv
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact loadHolds_unique hv (hloc t (by omega))
  -- the lanes' part
  have acc : ∀ i ≤ 24, σ (.n (B + 1 + 3 * i)) =
      ∑ l ∈ range (i + 1), eqAt fl l * words.getD l 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Finset.sum_range_one]
      rw [m0, hfl 0 (by omega), word 0 (by omega) l0]
    | succ i ih =>
      intro hi
      have hs := hL i (by omega)
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hs
      obtain ⟨li, mi, ai⟩ := hs
      rw [show B + 1 + 3 * (i + 1) = B + 4 + 3 * i by omega, ai, mi, ih (by omega),
        hfl (i + 1) (by omega), word (i + 1) (by omega) li, Finset.sum_range_succ _ (i + 1)]
  -- `low`
  have low : ∀ t ≤ 3, σ (.n (B + 78 + 6 * t)) = lowProd locPt (t + 1) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [show B + 78 + 6 * 0 = B + 78 by omega, a78, m77, c74, c76, word_one,
        hlocv 0 (by omega) l75, show (3 : ℕ) = 2 ^ (2 ^ 0) + 1 from rfl, word_bitc (by omega)]
      simp [lowProd]
    | succ t ih =>
      intro ht
      have hs := hT t (by omega)
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hs
      obtain ⟨c1, lt, cw, mt, at', pt⟩ := hs
      rw [show B + 78 + 6 * (t + 1) = B + 84 + 6 * t by omega, pt, at', mt, cw, c1, ih (by omega),
        word_one, word_bitc (by omega), hlocv (t + 1) (by omega) lt, lowProd, lowProd,
        List.range_succ (n := t + 1), List.map_append, List.prod_append]
      simp
  -- the top coordinates' weights
  have hz4 := hlocv 4 (by omega) l97
  have hz5 := hlocv 5 (by omega) l98
  have top : ∀ m < 4, σ (.n (B + 103 + m)) = eqAt [locPt.getD 4 0, locPt.getD 5 0] m := by
    intro m hm
    rw [eqAt_two _ _ hm]
    interval_cases m
    · rw [m103, a100, a102, c99, c101, word_one, hz4, hz5]; simp
    · rw [m104, a102, c101, word_one, hz4, hz5]; simp
    · rw [m105, a100, c99, word_one, hz4, hz5]; simp
    · rw [m106, hz4, hz5]; simp
  -- the pieces' part
  have pcs : ∀ i ≤ 8, σ (.n (B + 109 + 4 * i)) = ∑ j ∈ range (i + 1),
      eqAt fl (j / 4) * eqAt [locPt.getD 4 0, locPt.getD 5 0] (j % 4) * words.getD (25 + j) 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Finset.sum_range_one]
      rw [m109, m107, hfl 0 (by omega), word 25 (by omega) l108,
        show B + 103 = B + 103 + 0 by omega, top 0 (by omega)]
    | succ i ih =>
      intro hi
      have hs := hP i (by omega)
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hs
      obtain ⟨mi, li, pi, ai⟩ := hs
      rw [show B + 109 + 4 * (i + 1) = B + 113 + 4 * i by omega, ai, pi, mi, ih (by omega),
        hfl _ (by omega), top _ (Nat.mod_lt _ (by norm_num)), word (26 + i) (by omega) li,
        Finset.sum_range_succ _ (i + 1), show 26 + i = 25 + (i + 1) by omega]
  refine ⟨?_, hn⟩
  rw [m153, a152, m151, m150, a145, a149, m144, m148, c142, c143, c146, c147, word_one,
    show (65537 : ℕ) = 2 ^ (2 ^ 4) + 1 from rfl, show (4294967297 : ℕ) = 2 ^ (2 ^ 5) + 1 from rfl,
    word_bitc (by omega), word_bitc (by omega), hz4, hz5,
    show B + 96 = B + 78 + 6 * 3 by omega, low 3 le_rfl,
    show B + 73 = B + 1 + 3 * 24 by omega, acc 24 le_rfl,
    show B + 141 = B + 109 + 4 * 8 by omega, pcs 8 le_rfl]
  norm_num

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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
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
  rw [noRetList_append]
  unfold lflipT
  split
  · rfl
  · rw [noRetList_append, noRetList_flatten_map _ (fun k ↦ rfl)]
    rfl

/-- The weight's copy: `W` holds the weight either way. -/
theorem copyIfT_holds {W wv : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (copyIfT W wv) next kret) : σ (.n W) = σ (.n wv) ∧ next := by
  unfold copyIfT at h
  split at h
  · rename_i hW
    subst hW
    exact ⟨rfl, h⟩
  · simpa [Stmt.HoldsList, Stmt.Holds, Atom.Holds] using h

/-- **The tail**. -/
theorem tailT_holds {o W wv : ℕ} {locPt : List E} (hlocL : locPt.length = 11)
    (hloc : ReadsAt rd (σ (.n (o + 808))) locPt)
    (hf : ∀ i < 25, σ (.n (laneW o i)) = eqAt (locPt.drop 6) i)
    (p1 : FsPackOk σ (.n (o + 1161)) (o + 1161 + 1) dsObserve)
    (p2 : FsPackOk σ (.n (o + 1164)) (o + 1164 + 1) dsObserve)
    (p3 : FsPackOk σ (.n (o + 1167)) (o + 1167 + 1) dsObserve)
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (tailT o W wv) next kret) :
      σ (.n wv) * (σ (.n (o + 687)) * σ (.n (o + 1161)) +
        (σ (.n (o + 687)) + σ (.n (o + 1164))) * σ (.n (o + 1167))) = σ (.n (o + 1160)) ∧
      ((⟨(cap5 (o + 1148)).map σ, []⟩ : Fs).absorbAll
        [σ (.n (o + 1161)), σ (.n (o + 1164)), σ (.n (o + 1167))] dsObserve).squeeze =
        (σ (.n (W + 8)), ⟨(cap5 (W + 16)).map σ, []⟩) ∧
      LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 0 (σ (.n (o + 1161)) + σ (.n (W + 8)) *
        (σ (.n (o + 1164)) + σ (.n (W + 8)) * σ (.n (o + 1167)))) ∧
      LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 2 (σ (.n (o + 781))) ∧
      LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 4 (σ (.n (o + 808))) ∧
      LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 3 (σ (.n (W + 25))) ∧
      ReadsAt rd (σ (.n (W + 25))) (lanesOut locPt (σ (.n (W + 8)))) ∧
      LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 5 (σ (.n (topV W + 3))) ∧
      ReadsAt rd (σ (.n (topV W + 3)))
        (flipsOf (laterWeights (lanesOut locPt (σ (.n (W + 8)))) (eqKernel (locPt.take 6)))) ∧
      kret ((cap5 (W + 16)).map σ ++ [σ (.n (o + 806)) * gen ^ 36]) := by
  simp only [tailT, holdsList_append, List.append_assoc] at h
  obtain ⟨e0, h⟩ := copyIfT_holds h
  simp only [Stmt.HoldsList, Stmt.Holds, keccakA] at h
  obtain ⟨e2, e3, e4, e5, e6, heq, z0, z1, hk, h⟩ := h
  obtain ⟨o1, o2, o3, o4, lo0, lo2, lo4, -, h⟩ := h
  simp only [Atom.Holds] at e2 e3 e4 e5 e6 heq z0 z1 o1 o2 o3 o4 lo0 lo2 lo4
  obtain ⟨hl, h⟩ := lanesOutT_holds h
  obtain ⟨lo3, h⟩ := h
  simp only [Atom.Holds] at lo3
  obtain ⟨⟨rs, hrsL, hrs, hent⟩, h⟩ := eqfT_holds (by omega) (by omega) (by decide) (by decide) h
  obtain ⟨ltop, c1, etop, -, h⟩ := h
  simp only [Atom.Holds] at ltop c1 etop
  rw [lflipsT, holdsList_range_flatten _ _ (fun i ↦ by rw [lflipBlk_noRet]; rfl)] at h
  obtain ⟨hfl, lo5, h⟩ := h
  simp only [Atom.Holds] at lo5
  rw [holdsList_map_atoms] at h
  obtain ⟨hcp, c0', c1', c2', hret⟩ := h
  simp only [Atom.Holds] at hcp c0' c1' c2'
  have hsq := sq3_atoms (a := o + 1161) (o := W + 8) (cap := (cap5 (o + 1148)).map σ) p1
    (by simpa [Nat.add_assoc] using p2) (by simpa [Nat.add_assoc] using p3)
    (by simpa [cap5, Nat.add_assoc] using hk)
    (by rw [z0, word_zero]) (by rw [z1, word_zero]) rfl
  simp only [Nat.add_assoc, Nat.reduceAdd] at hsq
  have hrs5 : rs = locPt.take 5 := by
    apply List.ext_getElem (by simp [hrsL, hlocL])
    intro k h1 h2
    have := hloc k (by omega)
    simp only [Nat.zero_add] at hrs
    rw [List.getElem_take]
    exact loadHolds_unique (hrs k h1) this
  have htop : σ (.n (topV W)) = locPt.getD 5 0 := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact loadHolds_unique ltop (hloc 5 (by omega))
  have hlanes : ReadsAt rd (σ (.n (W + 25))) (lanesOut locPt (σ (.n (W + 8)))) := by
    intro k hk
    simp only [lanesOut, List.length_map, List.length_range] at hk
    have := (hl k hk).2
    rw [(hl k hk).1, hf k hk, hf ((k % 5 + 4) % 5 + 5 * (k / 5)) (by omega),
      hf ((k % 5 + 3) % 5 + 5 * (k / 5)) (by omega)] at this
    simp only [lanesOut, List.getElem_map, List.getElem_range]
    exact this
  refine ⟨?_, ?_, ?_, lo2, lo4, lo3, hlanes, lo5, ?_, ?_⟩
  · rw [← eq_of_add_eq_zero' heq, e6, e5, e4, e3, e2, e0]
  · refine Prod.ext hsq.1.symm ?_
    have hs : ∀ s : Fs, s.squeeze.2 = ⟨s.squeeze.2.cap, []⟩ := fun _ ↦ rfl
    rw [hs, ← hsq.2]
    rfl
  · rw [o4, o3, o2, o1] at lo0
    exact lo0
  · intro i hi
    simp only [flipsOf, List.length_map, List.length_range] at hi
    have hb := hfl i hi
    rw [holdsList_append] at hb
    obtain ⟨hv, hst⟩ := lflipT_holds (lanesOut_length _ _) hlanes hb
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
  · have h0 : σ (.n (topV W + 305)) = σ (.n (W + 16)) := by simpa using hcp 0 (by omega)
    have h1 : σ (.n (topV W + 306)) = σ (.n (W + 17)) := by simpa [Nat.add_assoc] using hcp 1 (by omega)
    have h2 : σ (.n (topV W + 307)) = σ (.n (W + 18)) := by simpa [Nat.add_assoc] using hcp 2 (by omega)
    have h3 : σ (.n (topV W + 308)) = σ (.n (W + 19)) := by simpa [Nat.add_assoc] using hcp 3 (by omega)
    have h4 : σ (.n (topV W + 309)) = σ (.n (W + 20)) := by simpa [Nat.add_assoc] using hcp 4 (by omega)
    convert hret using 1
    simp only [cap5, List.map_cons, List.map_nil, List.cons_append, List.nil_append, c2', c1', c0',
      word_2p36, h0, h1, h2, h3, h4, Nat.add_assoc, Nat.reduceAdd]

end
end LeanVM.Guest.B1.VerifySub

/-!
# A layer, assembled

`layer_sound`: a specialization whose body is `layerT first`, given `WeightOk first (layOff first)`
(the weight section computes the claim's weights against the local point's equality weights) and
`grind_check`'s meaning at `3` bits on the window table, meets `MeaningKeccakLayer first`: its
sections give the facts `LayerW` collects, and `layer_of_w` turns them into the meaning.
`weightOk_one`: the first claim's weight section.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

/-- **What the weight section must compute**: from the claim's record and the local point (at
`loc`, `o + 808`, its lane weights at `laneW o`), the weight value is the claim's weights against
the local point's equality weights. -/
def WeightOk (first o : ℕ) : Prop :=
  ∀ (C : CallRel) (rd : Reader) (σ : Val) (c : KeccakClaim) (y : ℕ) (locPt : List E)
    (next : Prop) (kret : List E → Prop),
    ClaimRec rd (first = 1) (σ (.n (valf% «keccak_layer» "claim"))) c y → locPt.length = 11 →
    ReadsAt rd (σ (.n (o + 808))) locPt →
    (∀ i < 25, σ (.n (laneW o i)) = eqAt (locPt.drop 6) i) →
    Stmt.HoldsList C rd σ (weightT first o) next kret →
    σ (.n (weightVal first o)) = dot ((eqKernel locPt).take keccakBits) c.weights ∧ next

/-- **The first claim's weight section**. -/
theorem weightOk_one (o : ℕ) : WeightOk 1 o := by
  intro C rd σ c y locPt next kret hcr hlocL hloc hf h
  obtain ⟨-, -, -, -, -, -, lp, words, hlp, hwords, hw⟩ := hcr
  simp only [decide_true, ↓reduceIte] at hw
  obtain ⟨hlen, hw⟩ := hw
  simp only [weightT, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨hl3, h⟩ := h
  rw [← loadHolds_unique hl3 hlp] at hwords
  obtain ⟨hv, hn⟩ := firstWeightT_holds (fl := locPt.drop 6) hf hwords hlen hloc hlocL h
  refine ⟨?_, hn⟩
  rw [show weightVal 1 o = o + 1240 + 153 by simp only [weightVal, ↓reduceIte], hv, hw,
    firstWeight_eq locPt words hlocL]

theorem fsNext_load {cur : V} {off b : ℕ} {next : Prop} {kret : List E → Prop} {C : CallRel}
    {rd : Reader} {σ : Val} (h : Stmt.HoldsList C rd σ (fsNextT cur off b) next kret) :
    (LoadHolds rd (σ cur) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsObserve) ∧ next :=
  (holds_fsNextT cur off b next kret).1 h

/-- **A layer, assembled.** -/
theorem layer_sound {first : ℕ} (hf : first < 2) (hW : WeightOk first (layOff first))
    {fn : Fn} (hfind : coreProgram.find? (layerName first) = some fn)
    (hbody : fn.body = layerT first)
    (hparams : fn.params = [.n (valf% «keccak_layer» "fs0"), .n (valf% «keccak_layer» "fs1"), .n (valf% «keccak_layer» "fs2"), .n (valf% «keccak_layer» "fs3"), .n (valf% «keccak_layer» "fs4"), .n (valf% «keccak_layer» "cursor@1"), .n (valf% «keccak_layer» "y_g"), .n (valf% «keccak_layer» "step_g"), .n (valf% «keccak_layer» "rem_g"),
      .n (valf% «keccak_layer» "claim"), .n (valf% «keccak_layer» "out"), .n (valf% «keccak_layer» "iota"), .n (valf% «keccak_layer» "tabs"), .n (valf% «keccak_layer» "stream")])
    (rd : Reader)
    (hgr : GcSoundOn rd 3)
    (args rets : List E) (h : coreProgram.Rel rd (layerName first) args rets) :
    MeaningKeccakLayer first rd args rets := by
  obtain ⟨σ, hpar, hb⟩ := (rel_iff_sem hfind args rets).mp h
  rw [hparams] at hpar
  simp only [List.map_cons, List.map_nil] at hpar
  subst hpar
  simp only [MeaningKeccakLayer]
  intro htabs y step c hy1 hy32 hyg hsg hrg hcr hiota
  rw [hbody, layerT] at hb
  rw [holdsList_append, holdsList_append, holdsList_append, holdsList_append, holdsList_append,
    holdsList_append, holdsList_append, holdsList_append, holdsList_append] at hb
  generalize ho : layOff first = o at hb hW
  have hoff : LayOff o := by rw [← ho]; exact rfl
  -- the product, the grind and `s`
  replace hb := layerA_holds hf hcr hgr htabs hb
  rw [ho] at hb
  obtain ⟨hrd, hproj, hnl, hgrind, hsq, hb⟩ := hb
  obtain ⟨hl, -, -, -, -⟩ := prodTab_facts first hf
  -- the instance weights
  obtain ⟨hmuOut, hkapOut⟩ := rmfeBlock_holds hoff hb
  have hkap := atom_of_block (rmfeBlock_atoms o) hb _ (rmfeBlock_kappa hoff)
  simp only [Atom.Holds] at hkap
  replace hb := ((holdsList_atoms (allAtoms_of_all (rmfeBlock_atoms o)) _ _).1 hb).2
  -- Horner
  replace hb := hornerT_holds (cs := (prodTab first).map fun p ↦ σ (.n p.a))
    (by simp [hl]) (fun k hk ↦ by
      rw [List.getD_eq_getElem ((prodTab first).map _) _ (by simp [hl]; omega), List.getElem_map,
        List.getD_eq_getElem (prodTab first) _ (by omega)]) hb
  obtain ⟨hhor, hb⟩ := hb
  have e717 : σ (.n (o + 779)) =
      polyEval ((prodTab first).map fun p ↦ σ (.n p.a)) (σ (.n (o + 530))) := hhor
  clear hhor
  have hprodL : ((prodTab first).map fun p ↦ σ (.n p.a)).length = productBits := by simp [hl]; rfl
  generalize (prodTab first).map (fun p ↦ σ (.n p.a)) = prod at hrd hproj hsq e717 hprodL hgrind
  clear hl
  -- the pack rounds
  replace hb := packSetupT_holds hb
  obtain ⟨hpp, hrec0, hik, hloopC, e727, hik', hremC, hb⟩ := hb
  replace hb := lastT_holds hb
  obtain ⟨e739, hlastR, hb⟩ := hb
  -- the local rounds
  replace hb := localRounds_run (cap := (cap5 (o + 801)).map σ) rfl 11 (by omega) hb
  obtain ⟨⟨msgs, hmL, hmR, hlocR, hvR, hcapR⟩, hb⟩ := hb
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.add_assoc] at hvR hcapR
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
  generalize hlp : (localRunF msgs (σ (.n (o + 807))) ⟨(cap5 (o + 801)).map σ, []⟩).1.1 = locPt
    at hlocR
  have hlocL : locPt.length = 11 := by rw [← hlp, localRunF_length, hmL]
  have hrs6 : rs = locPt.drop 6 := by
    apply List.ext_getElem (by simp [hrsL, hlocL])
    intro k h1 h2
    rw [List.getElem_drop]
    exact loadHolds_unique (hrs k h1) (hlocR (6 + k) (by omega))
  have hf' : ∀ i < 25, σ (.n (laneW o i)) = eqAt (locPt.drop 6) i := by
    intro i hi
    rw [← hrs6]
    exact hent i hi
  clear hrs hent hrs6
  -- the weight
  replace hb := hW _ rd σ c y locPt _ _ hcr hlocL hlocR hf' hb
  obtain ⟨hwv, hb⟩ := hb
  -- the tail
  generalize weightEnd first o = WE at hb
  generalize weightVal first o = WV at hb hwv
  replace hb := tailT_holds hlocL hlocR hf' p1 p2 p3 hb
  obtain ⟨hfinal, hbeta, hout0, hout2, hout4, hout3, hlanes, hout5, hflips, hret⟩ := hb
  have hk625 : σ (.n (o + 687)) = sumE (keccakInstanceWeights (σ (.n (o + 530)))) :=
    loadHolds_unique hkap hkapOut
  rw [e739, e727] at hlastR
  have W : LayerW first rd (σ (.n (valf% «keccak_layer» "fs0"))) (σ (.n (valf% «keccak_layer» "fs1"))) (σ (.n (valf% «keccak_layer» "fs2"))) (σ (.n (valf% «keccak_layer» "fs3"))) (σ (.n (valf% «keccak_layer» "fs4"))) (σ (.n (valf% «keccak_layer» "cursor@1")))
      (σ (.n (valf% «keccak_layer» "step_g"))) (σ (.n (valf% «keccak_layer» "rem_g"))) (σ (.n (valf% «keccak_layer» "claim"))) (σ (.n (valf% «keccak_layer» "out"))) (σ (.n (valf% «keccak_layer» "iota"))) rets c :=
    { prod := prod
      hprodL := hprodL
      hprod := hrd
      hproj := hproj
      nonce := σ (.n (nonceV first))
      hnonce := hnl
      hgrind := hgrind
      sv := σ (.n (o + 530))
      capS := (cap5 (o + 538)).map σ
      hsq := hsq
      hmuOut := hmuOut
      hkapOut := hkapOut
      rc := σ (.n (o + 782))
      pt := σ (.n (o + 781))
      pp := σ (.n (o + 780))
      hpp := hpp
      tb := σ (.n (valf% «keccak_layer» "tabs"))
      h0 := by rw [← e717, show productBits + 1 = 48 from rfl]; exact hrec0
      hloop := ⟨hik, hloopC⟩
      hrem := ⟨hik', hremC⟩
      capL := (cap5 (o + 801)).map σ
      curL := σ (.n (o + 806))
      vL := σ (.n (o + 807))
      hlast := hlastR
      msgs := msgs
      hmsgsL := hmL
      hmsgs := hmR
      loc := σ (.n (o + 808))
      locPt := locPt
      vR := σ (.n (o + 1160))
      capR := (cap5 (o + 1148)).map σ
      hlocal := Prod.ext (Prod.ext hlp hvR) hcapR
      hloc := hlocR
      t0 := σ (.n (o + 1161))
      t1 := σ (.n (o + 1164))
      t2 := σ (.n (o + 1167))
      ht := by
        rw [readsAt_gen_pow_mul]
        intro k hk
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k
        · exact lt0
        · exact lt1
        · exact lt2
      hfin := by rw [← hk625, ← hwv]; exact hfinal
      beta := σ (.n (WE + 8))
      capB := (cap5 (WE + 16)).map σ
      hbeta := hbeta
      hout0 := hout0
      hout2 := hout2
      hout4 := hout4
      lo := σ (.n (WE + 25))
      fl := σ (.n (topV WE + 3))
      hout3 := hout3
      hlanes := hlanes
      hout5 := hout5
      hflips := hflips
      hrets := hret.symm }
  exact layer_of_w hf hy32 hsg hrg hcr hiota W

end
end LeanVM.Guest.B1.VerifySub
