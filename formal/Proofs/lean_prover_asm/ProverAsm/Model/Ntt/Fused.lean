module

public import ProverAsm.Model.Ntt.Layers
public import Mathlib.Tactic.IntervalCases

/-!
# The NTT's fused sweeps and `run_layers`, as the Rust runs them

`run_layers` (`crates/prover/pcs/src/ntt/layers.rs`) fuses the layers into radix-8 sweeps
(three layers), with radix-4 sweeps (two) where a lone layer would be left over
(`radixLayers`), and a lone layer only at the end. A radix-`2^a` sweep over a layer-`L` block of
`2^a·e` rows takes the groups `r, r + e, …, r + (2^a - 1)e` (`fused_rows`) and runs the butterflies
of its schedule on each group (`radix4_schedule`, `radix8_schedule`, `runSchedule`), with the
group's block's twiddles, breadth-first (`radix8`, or the three of a radix-4 block).

`fused4_eq` and `fused8_eq` prove a radix-4 and a radix-8 sweep the two and three layers they fuse,
`runLayers_eq` the whole of `run_layers` the layers one at a time (`layers`), so that with
`transformFrom_col` it is the specification's `ntt`.

The model runs `run_layers` over the whole domain (`outer_log = 0`, every block live): the plan's
split of the domain into sub-blocks, which depends on the thread count, chooses which rows a call
holds, not what they become.
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

/-- Row `k` of the group at offset `j` of block `b`, in blocks of `n` slabs of `e` rows. -/
def pos (n b e j k : Nat) : Nat := b * (n * e) + k * e + j

/-- `radix4_schedule`: the butterflies `(top, bottom, twiddle)` of a radix-4 group, in order. -/
def radix4Schedule : List (Nat × Nat × Nat) := [(0, 2, 0), (1, 3, 0), (0, 1, 1), (2, 3, 2)]

/-- `radix8_schedule`: the twelve butterflies of a radix-8 group, in order. -/
def radix8Schedule : List (Nat × Nat × Nat) :=
  [(0, 4, 0), (1, 5, 0), (2, 6, 0), (3, 7, 0), (0, 2, 1), (1, 3, 1), (4, 6, 2), (5, 7, 2),
    (0, 1, 3), (2, 3, 4), (4, 5, 5), (6, 7, 6)]

/-- A group's rows (`RowVectors`) after the butterflies of `sched`, with the twiddles `t`: each
butterfly reads its two rows and writes them back. -/
def runSchedule (sched : List (Nat × Nat × Nat)) (t : Array K) (x : List K) : List K :=
  sched.foldl (fun x (top, bot, k) ↦
    let o := bfly (t.getD k 0) (x.getD top 0) (x.getD bot 0)
    (x.set top o.1).set bot o.2) x

/-- A radix-`2^a` sweep from layer `L` on `2^logD` rows, block `b`'s twiddles `twids b`: row `p` of
the group its slab offset gives, after the schedule. -/
def fusedPass (a : Nat) (sched : List (Nat × Nat × Nat)) (twids : Nat → Array K) (logD L : Nat)
    (f : Buf) : Buf := fun p l ↦
  let e := 2 ^ (logD - L - a)
  let n := 2 ^ a
  let b := p / (n * e)
  let r := p % (n * e)
  (runSchedule sched (twids b) ((List.range n).map fun k ↦ f (pos n b e (r % e) k) l)).getD (r / e) 0

/-! ## A layer on a group -/

/-- **Layer `L + c` on row `k` of a group of `2^a`** (`c < a`): the butterfly of the slab pair it
falls in, `2^(a-c-1)` slabs apart, with block `2^c·b + k / 2^(a-c)`'s twiddle. -/
theorem group_layer (tw : Nat → K) (logD L a c layer b j k n e hs : Nat) (f : Buf) (l : Nat)
    (hlayer : layer = L + c) (hc : c < a) (hLa : L + a ≤ logD) (hn : n = 2 ^ a)
    (he : e = 2 ^ (logD - L - a)) (hhs : hs = 2 ^ (a - c - 1)) (hk : k < n) (hj : j < e) :
    layerPass tw logD layer f (pos n b e j k) l =
      if k % (2 * hs) < hs then
        (bfly (tw (2 ^ c * b + k / (2 * hs))) (f (pos n b e j (k / (2 * hs) * (2 * hs) + k % hs)) l)
          (f (pos n b e j (k / (2 * hs) * (2 * hs) + k % hs + hs)) l)).1
      else
        (bfly (tw (2 ^ c * b + k / (2 * hs))) (f (pos n b e j (k / (2 * hs) * (2 * hs) + k % hs)) l)
          (f (pos n b e j (k / (2 * hs) * (2 * hs) + k % hs + hs)) l)).2 := by
  subst hlayer hn he hhs
  set e := 2 ^ (logD - L - a)
  set hs := 2 ^ (a - c - 1)
  have hepos : 0 < e := Nat.two_pow_pos _
  have hspos : 0 < hs := Nat.two_pow_pos _
  have hh : 2 ^ (logD - (L + c) - 1) = hs * e := by
    rw [← Nat.pow_add]; congr 1; omega
  have hn : 2 ^ a = 2 ^ c * (2 * hs) := by
    rw [show a = c + (a - c - 1) + 1 by omega, Nat.pow_add, Nat.pow_succ]
    simp only [hs]
    ring
  set q := k / (2 * hs)
  set s := k % (2 * hs)
  have hs2 : s < 2 * hs := Nat.mod_lt _ (by omega)
  have hk' : k = q * (2 * hs) + s := (Nat.div_add_mod' k (2 * hs)).symm
  have hp : pos (2 ^ a) b e j k = (2 ^ c * b + q) * (2 * (hs * e)) + (s * e + j) := by
    unfold pos; rw [hn, hk']; ring
  have hbound : ∀ m, m ≤ 2 * hs → s < m → s * e + j < m * e := fun m hm hsm ↦ by
    have h1 : (s + 1) * e ≤ m * e := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at h1; omega
  have hr : s * e + j < 2 * (hs * e) := by
    rw [← Nat.mul_assoc]; exact hbound _ le_rfl hs2
  have hdm := div_mod_of_lt (a := 2 ^ c * b + q) hr
  simp only [layerPass]
  rw [hh, hp, hdm.1, hdm.2]
  by_cases hlt : s < hs
  · have hrh : s * e + j < hs * e := hbound _ (by omega) hlt
    have hks : k % hs = s := by
      rw [← Nat.mod_mod_of_dvd k (Dvd.intro_left 2 rfl : hs ∣ 2 * hs), Nat.mod_eq_of_lt hlt]
    have hA : (2 ^ c * b + q) * (2 * (hs * e)) + (s * e + j) = pos (2 ^ a) b e j (q * (2 * hs) + s) := by
      unfold pos; rw [hn]; ring
    have hB : pos (2 ^ a) b e j (q * (2 * hs) + s) + hs * e =
        pos (2 ^ a) b e j (q * (2 * hs) + s + hs) := by
      unfold pos; ring
    simp only [hrh, hlt, ↓reduceIte]
    rw [Nat.mod_eq_of_lt hrh, hks, hA, hB]
  · obtain ⟨t, ht⟩ : ∃ t, s = hs + t := ⟨s - hs, by omega⟩
    have htl : t < hs := by omega
    have hrh : ¬ s * e + j < hs * e := by
      rw [ht, Nat.add_mul]; omega
    have hks : k % hs = t := by
      rw [← Nat.mod_mod_of_dvd k (Dvd.intro_left 2 rfl : hs ∣ 2 * hs)]
      show s % hs = t
      rw [ht, Nat.add_mod_left, Nat.mod_eq_of_lt htl]
    have htb : t * e + j < hs * e := by
      have h1 : (t + 1) * e ≤ hs * e := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at h1; omega
    have hmod : (s * e + j) % (hs * e) = t * e + j := by
      rw [ht, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt htb]
    have hA : (2 ^ c * b + q) * (2 * (hs * e)) + (t * e + j) = pos (2 ^ a) b e j (q * (2 * hs) + t) := by
      unfold pos; rw [hn]; ring
    have hB : pos (2 ^ a) b e j (q * (2 * hs) + t) + hs * e =
        pos (2 ^ a) b e j (q * (2 * hs) + t + hs) := by
      unfold pos; ring
    simp only [hrh, hlt, ↓reduceIte]
    rw [hmod, hks, hA, hB]

/-! ## The fused sweeps are the layers they fuse -/

/-- Row `p` is row `r / e` of the group at offset `r % e` of block `p / (n·e)`, `r = p % (n·e)`. -/
theorem pos_decomp (n e p : Nat) :
    p = pos n (p / (n * e)) e (p % (n * e) % e) (p % (n * e) / e) := by
  unfold pos
  have h1 := Nat.div_add_mod' p (n * e)
  have h2 := Nat.div_add_mod' (p % (n * e)) e
  omega

theorem slab_lt (n e p : Nat) (he : 0 < e) (hn : 0 < n) : p % (n * e) / e < n :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Nat.mod_lt _ (Nat.mul_pos hn he)) (Nat.mul_comm n e))

/-- **A radix-4 sweep is the two layers it fuses.** -/
theorem fused4_eq (tw : Nat → Nat → K) (logD L : Nat) (hL : L + 2 ≤ logD) (f : Buf) :
    fusedPass 2 radix4Schedule (fun b ↦ #[tw L b, tw (L + 1) (2 * b), tw (L + 1) (2 * b + 1)])
        logD L f =
      layerPass (tw (L + 1)) logD (L + 1) (layerPass (tw L) logD L f) := by
  funext p l
  have hepos : 0 < 2 ^ (logD - L - 2) := Nat.two_pow_pos _
  have hp := pos_decomp 4 (2 ^ (logD - L - 2)) p
  have hs := slab_lt 4 (2 ^ (logD - L - 2)) p hepos (by decide)
  have hj := Nat.mod_lt (p % (4 * 2 ^ (logD - L - 2))) hepos
  simp only [fusedPass, Nat.reducePow]
  generalize p / (4 * 2 ^ (logD - L - 2)) = b at hp ⊢
  generalize p % (4 * 2 ^ (logD - L - 2)) % 2 ^ (logD - L - 2) = j at hp hj ⊢
  generalize p % (4 * 2 ^ (logD - L - 2)) / 2 ^ (logD - L - 2) = s at hp hs ⊢
  rw [hp]
  have g1 := fun (g : Buf) (k : Nat) (hk : k < 4) ↦
    group_layer (tw (L + 1)) logD L 2 1 (L + 1) b j k 4 (2 ^ (logD - L - 2)) 1 g l rfl (by decide)
      hL (by decide) rfl (by decide) hk hj
  have g0 := fun (g : Buf) (k : Nat) (hk : k < 4) ↦
    group_layer (tw L) logD L 2 0 L b j k 4 (2 ^ (logD - L - 2)) 2 g l rfl (by decide)
      hL (by decide) rfl (by decide) hk hj
  interval_cases s <;>
    simp only [g1, g0, runSchedule, radix4Schedule, List.foldl_cons, List.foldl_nil, List.range_succ,
      List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
      List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
      Nat.reducePow, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, Nat.one_mul,
      Nat.add_zero, Nat.zero_add]

/-- **A radix-8 sweep is the three layers it fuses.** -/
theorem fused8_eq (tw : Nat → Nat → K) (logD L : Nat) (hL : L + 3 ≤ logD) (f : Buf) :
    fusedPass 3 radix8Schedule (fun b ↦ #[tw L b, tw (L + 1) (2 * b), tw (L + 1) (2 * b + 1),
        tw (L + 2) (4 * b), tw (L + 2) (4 * b + 1), tw (L + 2) (4 * b + 2), tw (L + 2) (4 * b + 3)])
        logD L f =
      layerPass (tw (L + 2)) logD (L + 2)
        (layerPass (tw (L + 1)) logD (L + 1) (layerPass (tw L) logD L f)) := by
  funext p l
  have hepos : 0 < 2 ^ (logD - L - 3) := Nat.two_pow_pos _
  have hp := pos_decomp 8 (2 ^ (logD - L - 3)) p
  have hs := slab_lt 8 (2 ^ (logD - L - 3)) p hepos (by decide)
  have hj := Nat.mod_lt (p % (8 * 2 ^ (logD - L - 3))) hepos
  simp only [fusedPass, Nat.reducePow]
  generalize p / (8 * 2 ^ (logD - L - 3)) = b at hp ⊢
  generalize p % (8 * 2 ^ (logD - L - 3)) % 2 ^ (logD - L - 3) = j at hp hj ⊢
  generalize p % (8 * 2 ^ (logD - L - 3)) / 2 ^ (logD - L - 3) = s at hp hs ⊢
  rw [hp]
  have g2 := fun (g : Buf) (k : Nat) (hk : k < 8) ↦
    group_layer (tw (L + 2)) logD L 3 2 (L + 2) b j k 8 (2 ^ (logD - L - 3)) 1 g l rfl (by decide)
      hL (by decide) rfl (by decide) hk hj
  have g1 := fun (g : Buf) (k : Nat) (hk : k < 8) ↦
    group_layer (tw (L + 1)) logD L 3 1 (L + 1) b j k 8 (2 ^ (logD - L - 3)) 2 g l rfl (by decide)
      hL (by decide) rfl (by decide) hk hj
  have g0 := fun (g : Buf) (k : Nat) (hk : k < 8) ↦
    group_layer (tw L) logD L 3 0 L b j k 8 (2 ^ (logD - L - 3)) 4 g l rfl (by decide)
      hL (by decide) rfl (by decide) hk hj
  interval_cases s <;>
    simp only [g2, g1, g0, runSchedule, radix8Schedule, List.foldl_cons, List.foldl_nil, List.range_succ,
      List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
      List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul,
      Nat.reducePow, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, Nat.one_mul,
      Nat.add_zero, Nat.zero_add]

/-! ## `run_layers` -/

/-- `radix_layers(left)`: radix 8 while three or more layers remain, but never a lone radix-2 one
left over: a radix-4 sweep first then. -/
def radixLayers (left : Nat) : Nat := if 4 ≤ left ∧ left % 3 = 1 then 2 else min left 3

/-- `run_layers` from layer `layer`, `fuel` sweeps at most: a radix-8 sweep with `radix8`'s
twiddles, a radix-4 one with three, or a lone layer, as `radixLayers` says. -/
def runLayersFrom (t : AdditiveNtt) (logD : Nat) : Nat → Nat → Buf → Buf
  | 0, _, f => f
  | fuel + 1, layer, f =>
    if layer < logD then
      let radix := radixLayers (logD - layer)
      if radix = 3 then
        runLayersFrom t logD fuel (layer + 3)
          (fusedPass 3 radix8Schedule (fun b ↦ (t.radix8 layer b).toArray) logD layer f)
      else if radix = 2 then
        runLayersFrom t logD fuel (layer + 2)
          (fusedPass 2 radix4Schedule
            (fun b ↦ #[t.twiddle layer b, t.twiddle (layer + 1) (2 * b), t.twiddle (layer + 1) (2 * b + 1)])
            logD layer f)
      else runLayersFrom t logD fuel (layer + 1) (layerPass (t.twiddle layer) logD layer f)
    else f

/-- `run_layers(first_layer..log_d)` on the whole domain. -/
def runLayers (t : AdditiveNtt) (logD first : Nat) (f : Buf) : Buf :=
  runLayersFrom t logD (logD - first) first f

theorem layers_add (tw : Nat → Nat → K) (logD : Nat) :
    ∀ (a b L : Nat) (f : Buf), layers tw logD L (a + b) f = layers tw logD (L + a) b (layers tw logD L a f)
  | 0, b, L, f => by simp [layers]
  | a + 1, b, L, f => by
    rw [show a + 1 + b = (a + b) + 1 by omega, layers, layers, layers_add tw logD a b (L + 1),
      show L + 1 + a = L + (a + 1) by omega]

/-- **`run_layers` is the layers one at a time.** -/
theorem runLayersFrom_eq (dim : Nat) :
    ∀ (fuel layer : Nat) (f : Buf), dim - layer ≤ fuel →
      runLayersFrom (AdditiveNtt.standard dim) dim fuel layer f =
        layers (AdditiveNtt.standard dim).twiddle dim layer (dim - layer) f
  | 0, layer, f, h => by rw [runLayersFrom, show dim - layer = 0 by omega, layers]
  | fuel + 1, layer, f, h => by
    rw [runLayersFrom]
    by_cases hl : layer < dim
    · simp only [hl, ↓reduceIte]
      by_cases h3 : radixLayers (dim - layer) = 3
      · have hle : layer + 3 ≤ dim := by unfold radixLayers at h3; split at h3 <;> omega
        simp only [h3, ↓reduceIte]
        rw [runLayersFrom_eq dim fuel (layer + 3) _ (by omega)]
        have hr : (fun b ↦ ((AdditiveNtt.standard dim).radix8 layer b).toArray) = fun b ↦
            #[(AdditiveNtt.standard dim).twiddle layer b,
              (AdditiveNtt.standard dim).twiddle (layer + 1) (2 * b),
              (AdditiveNtt.standard dim).twiddle (layer + 1) (2 * b + 1),
              (AdditiveNtt.standard dim).twiddle (layer + 2) (4 * b),
              (AdditiveNtt.standard dim).twiddle (layer + 2) (4 * b + 1),
              (AdditiveNtt.standard dim).twiddle (layer + 2) (4 * b + 2),
              (AdditiveNtt.standard dim).twiddle (layer + 2) (4 * b + 3)] := by
          funext b; rw [radix8_eq dim layer b hle]
        rw [hr, fused8_eq _ dim layer hle, show dim - layer = 3 + (dim - (layer + 3)) by omega,
          layers_add]
        rfl
      · by_cases h2 : radixLayers (dim - layer) = 2
        · have hle : layer + 2 ≤ dim := by unfold radixLayers at h2; split at h2 <;> omega
          simp only [h2, ↓reduceIte]
          rw [runLayersFrom_eq dim fuel (layer + 2) _ (by omega),
            fused4_eq _ dim layer hle, show dim - layer = 2 + (dim - (layer + 2)) by omega, layers_add]
          rfl
        · simp only [h3, h2, ↓reduceIte]
          rw [runLayersFrom_eq dim fuel (layer + 1) _ (by omega),
            show dim - layer = 1 + (dim - (layer + 1)) by omega, layers_add]
          rfl
    · simp only [hl, ↓reduceIte]
      rw [show dim - layer = 0 by omega, layers]

/-- **`run_layers` from layer `R` is the specification's `ntt` of each lane** of a buffer of `2^R`
replicas. -/
theorem runLayers_col (κ R : Nat) (hN : κ + R ≤ 63) (msg : Nat → Array K) (l : Nat) :
    col (κ + R) (runLayers (AdditiveNtt.standard (κ + R)) (κ + R) R
        (fun p l ↦ (msg l).getD (p % 2 ^ κ) 0)) l =
      ntt (nttTwiddles (κ + R) κ) κ R (msg l) := by
  rw [runLayers, runLayersFrom_eq _ _ _ _ le_rfl, ← transformFrom_col κ R hN msg l]
  rfl

end ProverAsm.Model.Ntt

end
