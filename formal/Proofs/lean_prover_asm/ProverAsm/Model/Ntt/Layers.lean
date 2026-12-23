module

public import ProverAsm.Model.Ntt.Twiddles

/-!
# The NTT's layers, as the Rust sweeps them

A buffer (`crates/prover/pcs/src/ntt`) is `2^log_d` rows of `num_ntts` words, word `row·n + lane`,
each lane an independent transform; here a buffer is its words by row and lane (`Buf`). Layer `L`
pairs rows `2^(log_d - L - 1)` apart in blocks of twice that, block `b` with the twiddle
`twiddle(L, b)` (`layerPass`, `forward_transform`'s loop and `butterfly_interleaved_block`), and a
butterfly is `u' = u + v·t, v' = v + u'`, the product skipped where the twiddle is zero
(`butterfly_lanes`, the AVX2 `butterfly_regs`). The rows of a layer's blocks are disjoint, so a
layer is its value at each row.

A lane of the buffer (`col`) is a codeword of the specification: layer `L` is stage
`i = log_d - L - 1` (`layerPass_col`), the layers from `R` on of a buffer holding `2^R` replicas of
a message are `ntt` (`transformFrom_col`), and the stack's 64 lanes are `stackCodes`
(`stackCodes_eq`).
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

/-- A buffer: the word of each row and lane. -/
abbrev Buf := Nat → Nat → K

/-- A butterfly with the twiddle `t`: `u' = u + v·t` (`u` where `t = 0`), `v' = v + u'`. -/
def bfly (t u v : K) : K × K :=
  let u' := if t = 0 then u else u + v * t
  (u', v + u')

/-- Layer `layer` of a transform on `2^logD` rows, block `b`'s twiddle `tw b`: each block's top half
butterflied with its bottom half, row by row. -/
def layerPass (tw : Nat → K) (logD layer : Nat) (f : Buf) : Buf := fun p l ↦
  let h := 2 ^ (logD - layer - 1)
  let b := p / (2 * h)
  let r := p % (2 * h)
  let top := b * (2 * h) + r % h
  let o := bfly (tw b) (f top l) (f (top + h) l)
  if r < h then o.1 else o.2

/-- The layers `first, …, first + count - 1`, in order, each with its twiddles `tw layer`. -/
def layers (tw : Nat → Nat → K) (logD first : Nat) : Nat → Buf → Buf
  | 0, f => f
  | count + 1, f => layers tw logD (first + 1) count (layerPass (tw first) logD first f)

/-- `forward_transform`: every layer, from `0`, with `twiddle(layer, block)`. -/
def forwardTransform (t : AdditiveNtt) (logD : Nat) (f : Buf) : Buf :=
  layers t.twiddle logD 0 logD f

/-- The layers from `first` on, as an encode runs them on a buffer of replicas. -/
def transformFrom (t : AdditiveNtt) (logD first : Nat) (f : Buf) : Buf :=
  layers t.twiddle logD first (logD - first) f

/-- Lane `l` of a buffer on `2^N` rows: a codeword. -/
def col (N : Nat) (f : Buf) (l : Nat) : Array K := Array.ofFn (n := 2 ^ N) fun p ↦ f p.val l

/-! ## A layer is a stage of the specification -/

theorem bfly_fst (t u v : K) : (bfly t u v).1 = u + t * v := by
  unfold bfly
  split <;> rename_i h
  · rw [h, zero_mul, add_zero]
  · rw [mul_comm]

theorem bfly_snd (t u v : K) : (bfly t u v).2 = u + t * v + v := by
  unfold bfly
  split <;> rename_i h
  · rw [h, zero_mul, add_zero, add_comm]
  · rw [mul_comm]; ring

theorem div_mod_of_lt {a m r : Nat} (hr : r < m) : (a * m + r) / m = a ∧ (a * m + r) % m = r := by
  have hm : 0 < m := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem lt_pow_mul {b j m k : Nat} (hb : b < 2 ^ k) (hj : j < 2 ^ m) : b * 2 ^ m + j < 2 ^ (k + m) := by
  have : (b + 1) * 2 ^ m ≤ 2 ^ k * 2 ^ m := Nat.mul_le_mul_right _ hb
  rw [Nat.pow_add]; rw [Nat.succ_mul] at this; omega

/-- **Layer `layer` of a lane is stage `N - layer - 1` of the specification**, with the twiddles `tws` its blocks
take. -/
theorem layerPass_col_of (N layer : Nat) (hl : layer < N) (tw : Nat → K) (tws : Array K)
    (htw : ∀ b < 2 ^ layer, tw b = tws.getD b 0) (f : Buf) (l : Nat) :
    col N (layerPass tw N layer f) l = nttStage N (N - layer - 1) tws (col N f l) := by
  set i := N - layer - 1 with hi
  have hN : N = layer + (i + 1) := by omega
  apply Array.ext
  · simp [col, nttStage, nttStage.nttStageAt]
  · intro p h1 h2
    have hp : p < 2 ^ N := by simpa [col] using h1
    simp only [col, Array.getElem_ofFn, nttStage, nttStage.nttStageAt, layerPass]
    rw [← hi]
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [← hpow]
    -- the block, the offset, the row's pair
    have hpi : 0 < 2 ^ i := Nat.two_pow_pos i
    have hpi1 : 0 < 2 ^ (i + 1) := Nat.two_pow_pos _
    set b := p / 2 ^ (i + 1)
    set r := p % 2 ^ (i + 1)
    have hr : r < 2 ^ (i + 1) := Nat.mod_lt _ hpi1
    have hj : r % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpi
    have hb : b < 2 ^ layer := by
      apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_add, show i + 1 + layer = N by omega]; exact hp
    have hlo : b * 2 ^ (i + 1) + r % 2 ^ i + 2 ^ i < 2 ^ N := by
      have := lt_pow_mul (m := i + 1) hb (show r % 2 ^ i + 2 ^ i < 2 ^ (i + 1) by omega)
      rw [hN]; omega
    have hq : b * 2 ^ i + r % 2 ^ i < 2 ^ (N - 1) := by
      have := lt_pow_mul (m := i) hb hj
      rwa [show layer + i = N - 1 by omega] at this
    have hdm := div_mod_of_lt (a := b) hj
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hq, hlo,
      show b * 2 ^ (i + 1) + r % 2 ^ i < 2 ^ N by omega, ↓reduceDIte, Option.getD_some, hdm.1,
      hdm.2, htw b hb, Option.getD_some]
    rw [show b * 2 ^ (i + 1) + 2 ^ i + r % 2 ^ i = b * 2 ^ (i + 1) + r % 2 ^ i + 2 ^ i by omega]
    split
    · rw [bfly_fst, Option.getD_some]
    · rw [bfly_snd, Option.getD_some]

/-- **Layer `layer` of a lane is stage `N - layer - 1` of the specification**, with that stage's
twiddles. -/
theorem layerPass_col (N layer : Nat) (hl : layer < N) (tw : Nat → K)
    (htw : ∀ b < 2 ^ layer, tw b = (stageTwiddles N (N - layer - 1)).getD b 0) (f : Buf) (l : Nat) :
    col N (layerPass tw N layer f) l = nttStage N (N - layer - 1) (stageTwiddles N (N - layer - 1)) (col N f l) :=
  layerPass_col_of N layer hl tw _ htw f l

/-! ## The transform is the specification's `ntt` -/

/-- The stages `i - 1, …, 0` of `ntt.go`, on the layers `N - i, …, N - 1`. -/
theorem layers_col (κ R : Nat) (hN : κ + R ≤ 63) :
    ∀ (i : Nat) (f : Buf) (l : Nat), i ≤ κ →
      col (κ + R) (layers (AdditiveNtt.standard (κ + R)).twiddle (κ + R) (κ + R - i) i f) l =
        ntt.go (nttTwiddles (κ + R) κ) κ R i (col (κ + R) f l)
  | 0, f, l, _ => rfl
  | i + 1, f, l, hi => by
    have hs : (nttTwiddles (κ + R) κ).getD i #[] = stageTwiddles (κ + R) i := by
      simp [nttTwiddles, Array.getD_eq_getD_getElem?, show i < κ by omega]
    have key := layerPass_col (κ + R) (κ + R - (i + 1)) (by omega)
      ((AdditiveNtt.standard (κ + R)).twiddle (κ + R - (i + 1))) (fun b hb ↦ by
        rw [stageTwiddles_eq _ _ hN (by omega) b (by
          rwa [show κ + R - (κ + R - (κ + R - (i + 1)) - 1 + 1) = κ + R - (i + 1) by omega])]
        congr 1
        omega) f l
    rw [show κ + R - (κ + R - (i + 1)) - 1 = i by omega] at key
    rw [layers, ntt.go, show κ + R - (i + 1) + 1 = κ + R - i by omega, layers_col κ R hN i _ l (by omega),
      hs, key]

/-- **The layers from `R` on, of a buffer whose lane `l` holds `2^R` replicas of `msg l`, are the
specification's `ntt` of each lane.** -/
theorem transformFrom_col (κ R : Nat) (hN : κ + R ≤ 63) (msg : Nat → Array K) (l : Nat) :
    col (κ + R) (transformFrom (AdditiveNtt.standard (κ + R)) (κ + R) R
        (fun p l ↦ (msg l).getD (p % 2 ^ κ) 0)) l =
      ntt (nttTwiddles (κ + R) κ) κ R (msg l) := by
  rw [transformFrom, show κ + R - R = κ by omega, ntt]
  have := layers_col κ R hN κ (fun p l ↦ (msg l).getD (p % 2 ^ κ) 0) l le_rfl
  rw [show κ + R - κ = R by omega] at this
  rw [this]
  rfl

/-- **The stack's 64 lanes, each a block of `2^(μ-6)` cells replicated `2^R` times and transformed
from layer `R` on, are `stackCodes`.** -/
theorem stackCodes_eq (μ R : Nat) (hN : μ - 6 + R ≤ 63) (stack : Array K) (u : Nat) (hu : u < 64) :
    col (μ - 6 + R) (transformFrom (AdditiveNtt.standard (μ - 6 + R)) (μ - 6 + R) R
        (fun p u ↦ stack.getD (p % 2 ^ (μ - 6) + 2 ^ (μ - 6) * u) 0)) u =
      (stackCodes μ R stack).getD u #[] := by
  have hf : (fun p u ↦ stack.getD (p % 2 ^ (μ - 6) + 2 ^ (μ - 6) * u) 0) = fun p u ↦
      (Array.ofFn (n := 2 ^ (μ - 6)) fun v ↦ stack.getD (v.val + 2 ^ (μ - 6) * u) 0).getD
        (p % 2 ^ (μ - 6)) 0 := by
    funext p u
    simp [Array.getD_eq_getD_getElem?, Nat.mod_lt _ (Nat.two_pow_pos _)]
  rw [hf, transformFrom_col (μ - 6) R hN]
  simp [stackCodes, Array.getD_eq_getD_getElem?, hu]

end ProverAsm.Model.Ntt

end
