module

public import X86Bridge.PinNttTw
public import X86.Pilot.TransformCacheModel

/-!
# P6a: the binary's transform is `formal/`'s `ntt`

Both transforms as functions of positions (`blockNtt T k f`: stages `k - 1, ..., 0`, stage `s` the butterfly of
`nttStage` on blocks of `2^(s+1)` positions under the twiddle `T s b` of block `b`, `stageF`):

- `formal/`'s `ntt tws κ R msg` (`Statement/Prover/Ntt.lean`, stage by stage on the whole codeword) is `blockNtt` over
  the replicated message (`nttStage_getD`, `nttGo_getD`, `ntt_getD`);
- the binary's `transform_in_cache` (`TransformCache.tic`, depth first, half by half, interleaved lanes) is, lane by
  lane (`tic_lanes`), `blockNtt` on its block under `twiddle(L + r - 1 - s, x 2^(r - 1 - s) + b)` (`tic_eq`, `ticT`).

`blockNtt` reads a block of `2^N` positions only (`blockNtt_congr`), and a block at `c 2^r` is the transform of its
own positions with the blocks renumbered (`blockNtt_shift`): the codeword's cosets are transformed independently.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Prover
open X86.Pilot.TransformCache (tic)
open X86.Pilot.NttButterfly (fwdU fwdV)

/-! ## The transform on functions -/

/-- Stage `i` at position `p`: `nttStage`'s pair `(u, v)` at `lo` and `lo + 2^i` of block `b` under `T b`. -/
def stageF (i : Nat) (T : Nat → K) (f : Nat → K) (p : Nat) : K :=
  let b := p / 2 ^ (i + 1)
  let r := p % 2 ^ (i + 1)
  let j := r % 2 ^ i
  let lo := b * 2 ^ (i + 1) + j
  let u := f lo + T b * f (b * 2 ^ (i + 1) + 2 ^ i + j)
  if r < 2 ^ i then u else u + f (lo + 2 ^ i)

/-- Stages `k - 1, ..., 0`, stage `s`'s twiddles `T s`. -/
def blockNtt (T : Nat → Nat → K) : Nat → (Nat → K) → Nat → K
  | 0, f => f
  | k + 1, f => blockNtt T k (stageF k (T k) f)

theorem pow_split {i N : Nat} (h : i < N) : 2 ^ N = 2 ^ (i + 1) * 2 ^ (N - 1 - i) := by
  rw [← Nat.pow_add]
  congr 1
  omega

/-- Stage `i` reads the block's positions and its block's twiddle only. -/
theorem stage_congr {N i : Nat} (hi : i < N) {T T' : Nat → K} {f g : Nat → K}
    (hT : ∀ b < 2 ^ (N - 1 - i), T b = T' b) (hf : ∀ q < 2 ^ N, f q = g q) {p : Nat} (hp : p < 2 ^ N) :
    stageF i T f p = stageF i T' g p := by
  have hN := pow_split hi
  have h2 : 2 ^ (i + 1) = 2 * 2 ^ i := Nat.pow_succ'
  have hb : p / 2 ^ (i + 1) < 2 ^ (N - 1 - i) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hN]
    exact hp
  have hb1 : p / 2 ^ (i + 1) * 2 ^ (i + 1) + 2 ^ (i + 1) ≤ 2 ^ N := by
    have := Nat.mul_le_mul_right (2 ^ (i + 1)) hb
    rw [Nat.succ_mul] at this
    rw [hN, Nat.mul_comm (2 ^ (i + 1))]
    exact this
  have hj : p % 2 ^ (i + 1) % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  simp only [stageF]
  rw [hT _ hb, hf _ (by omega), hf _ (by omega), hf _ (by omega)]

/-- **`blockNtt` reads a block of `2^N` positions only**, and the twiddles of its blocks. -/
theorem blockNtt_congr (N : Nat) {T T' : Nat → Nat → K} : ∀ k ≤ N,
    (∀ s < k, ∀ b < 2 ^ (N - 1 - s), T s b = T' s b) →
    ∀ (f g : Nat → K), (∀ q < 2 ^ N, f q = g q) → ∀ p < 2 ^ N, blockNtt T k f p = blockNtt T' k g p
  | 0, _, _, _, _, hf, p, hp => hf p hp
  | k + 1, hk, hT, f, g, hf, p, hp =>
    blockNtt_congr N k (by omega) (fun s hs => hT s (by omega)) _ _
      (fun _ hq => stage_congr (by omega) (hT k (by omega)) hf hq) p hp

/-- Stage `s < r` at `c 2^r + p` is the stage on the block at `c 2^r`, its blocks renumbered. -/
theorem stage_shift {r s : Nat} (hs : s < r) (c : Nat) (T f : Nat → K) (p : Nat) :
    stageF s T f (c * 2 ^ r + p) =
      stageF s (fun b => T (c * 2 ^ (r - 1 - s) + b)) (fun j => f (c * 2 ^ r + j)) p := by
  have hN := pow_split hs
  have hc : c * 2 ^ r = 2 ^ (s + 1) * (c * 2 ^ (r - 1 - s)) := by
    rw [hN, Nat.mul_left_comm]
  have hdiv : (c * 2 ^ r + p) / 2 ^ (s + 1) = c * 2 ^ (r - 1 - s) + p / 2 ^ (s + 1) := by
    rw [hc, Nat.mul_add_div (Nat.two_pow_pos _)]
  have hmod : (c * 2 ^ r + p) % 2 ^ (s + 1) = p % 2 ^ (s + 1) := by
    rw [hc, Nat.add_comm, Nat.add_mul_mod_self_left]
  have e : (c * 2 ^ (r - 1 - s) + p / 2 ^ (s + 1)) * 2 ^ (s + 1) =
      c * 2 ^ r + p / 2 ^ (s + 1) * 2 ^ (s + 1) := by
    rw [Nat.add_mul, hc, Nat.mul_comm (2 ^ (s + 1))]
  simp only [stageF]
  rw [hdiv, hmod, e]
  simp only [Nat.add_assoc]

/-- **A block at `c 2^r` is transformed alone**, its blocks renumbered. -/
theorem blockNtt_shift {r : Nat} (c : Nat) (T : Nat → Nat → K) : ∀ k ≤ r, ∀ (f : Nat → K) (p : Nat), p < 2 ^ r →
    blockNtt T k f (c * 2 ^ r + p) =
      blockNtt (fun s b => T s (c * 2 ^ (r - 1 - s) + b)) k (fun j => f (c * 2 ^ r + j)) p
  | 0, _, _, _, _ => rfl
  | k + 1, hk, f, p, hp => by
    show blockNtt T k (stageF k (T k) f) (c * 2 ^ r + p) = blockNtt _ k (stageF k _ _) p
    rw [blockNtt_shift c T k (by omega) _ p hp]
    exact blockNtt_congr r k (by omega) (fun _ _ _ _ => rfl) _ _
      (fun q _ => stage_shift (by omega) c (T k) f q) p hp

theorem stageF_zero (i : Nat) (T : Nat → K) : stageF i T (fun _ => 0) = fun _ => 0 := by
  funext p
  simp only [stageF, mul_zero, add_zero, ite_self]

/-- The transform of zero is zero. -/
theorem blockNtt_zero (T : Nat → Nat → K) : ∀ k p, blockNtt T k (fun _ => 0) p = 0
  | 0, _ => rfl
  | k + 1, p => by
    show blockNtt T k (stageF k (T k) fun _ => 0) p = 0
    rw [stageF_zero]
    exact blockNtt_zero T k p

/-! ## `formal/`'s `ntt` -/

/-- **`nttStage`** is `stageF` at the positions of the codeword. -/
theorem nttStage_getD {N i : Nat} (hi : i < N) (tw a : Array K) {p : Nat} (hp : p < 2 ^ N) :
    (nttStage N i tw a).getD p 0 = stageF i (fun b => tw.getD b 0) (fun q => a.getD q 0) p := by
  have hN := pow_split hi
  have h2 : 2 ^ (i + 1) = 2 * 2 ^ i := Nat.pow_succ'
  have hb : p / 2 ^ (i + 1) < 2 ^ (N - 1 - i) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hN]
    exact hp
  have hN1 : 2 ^ (N - 1) = 2 ^ i * 2 ^ (N - 1 - i) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hj : p % 2 ^ (i + 1) % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have hq : p / 2 ^ (i + 1) * 2 ^ i + p % 2 ^ (i + 1) % 2 ^ i < 2 ^ (N - 1) := by
    have h1 := Nat.mul_le_mul_right (2 ^ i) hb
    rw [Nat.succ_mul, Nat.mul_comm (2 ^ (N - 1 - i)), ← hN1] at h1
    omega
  have hdj : (p / 2 ^ (i + 1) * 2 ^ i + p % 2 ^ (i + 1) % 2 ^ i) / 2 ^ i = p / 2 ^ (i + 1) := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmj : (p / 2 ^ (i + 1) * 2 ^ i + p % 2 ^ (i + 1) % 2 ^ i) % 2 ^ i = p % 2 ^ (i + 1) % 2 ^ i := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  unfold nttStage nttStage.nttStageAt
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hp, hq, dite_true, Option.getD_some]
  rw [hdj, hmj]
  rfl

theorem nttGo_getD (tws : Array (Array K)) (κ R : Nat) :
    ∀ k, k ≤ κ + R → ∀ (a : Array K) (p : Nat), p < 2 ^ (κ + R) →
    (ntt.go tws κ R k a).getD p 0 = blockNtt (fun s b => (tws.getD s #[]).getD b 0) k (fun q => a.getD q 0) p
  | 0, _, _, _, _ => rfl
  | k + 1, hk, a, p, hp => by
    show (ntt.go tws κ R k (nttStage (κ + R) k (tws.getD k #[]) a)).getD p 0 = blockNtt _ k (stageF k _ _) p
    rw [nttGo_getD tws κ R k (by omega) _ p hp]
    exact blockNtt_congr (κ + R) k (by omega) (fun _ _ _ _ => rfl) _ _
      (fun q hq => nttStage_getD (by omega) _ a hq) p hp

/-- **`formal/`'s `ntt`** is `blockNtt` over the replicated message. -/
theorem ntt_getD (tws : Array (Array K)) (κ R : Nat) (msg : Array K) {p : Nat} (hp : p < 2 ^ (κ + R)) :
    (ntt tws κ R msg).getD p 0 =
      blockNtt (fun s b => (tws.getD s #[]).getD b 0) κ (fun q => msg.getD (q % 2 ^ κ) 0) p := by
  unfold ntt
  rw [nttGo_getD tws κ R κ (by omega) _ p hp]
  exact blockNtt_congr (κ + R) κ (by omega) (fun _ _ _ _ => rfl) _ _
    (fun q hq => by simp [hq]) p hp

/-! ## The binary's transform -/

/-- `transform_in_cache` lane by lane: lane `t` of `nn` is the one-lane transform of its words. -/
theorem tic_lanes (tw : Nat → BitVec 64 → BitVec 64) {nn t : Nat} (ht : t < nn) :
    ∀ r L x (f : Nat → BitVec 64) p, p < 2 ^ r →
      tic tw nn r L x f (p * nn + t) = tic tw 1 r L x (fun q => f (q * nn + t)) p
  | 0, _, _, _, p, hp => by
    obtain rfl : p = 0 := by simpa using hp
    simp only [tic, Nat.zero_mul, Nat.zero_add]
  | r + 1, L, x, f, p, hp => by
    have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := Nat.pow_succ'
    have hc := Nat.mul_comm nn (2 ^ r)
    simp only [tic, Nat.one_mul]
    by_cases hpr : p < 2 ^ r
    · have h1 : (p + 1) * nn ≤ 2 ^ r * nn := Nat.mul_le_mul_right _ hpr
      have h3 : (p + 1) * nn = p * nn + nn := by rw [Nat.add_mul, Nat.one_mul]
      rw [ite_eq_left (show p * nn + t < nn * 2 ^ r by omega), ite_eq_left hpr, tic_lanes tw ht r _ _ _ p hpr]
      refine congrArg (fun g => tic tw 1 r (L + 1) (x + x) g p) (funext fun q => ?_)
      simp only [show (q + 2 ^ r) * nn + t = q * nn + t + nn * 2 ^ r by
        rw [Nat.add_mul, Nat.mul_comm (2 ^ r) nn]; omega]
    · have h1 : 2 ^ r * nn ≤ p * nn := Nat.mul_le_mul_right _ (by omega)
      have h3 := Nat.sub_mul p (2 ^ r) nn
      rw [ite_eq_right (show ¬p * nn + t < nn * 2 ^ r by omega), ite_eq_right hpr,
        show p * nn + t - nn * 2 ^ r = (p - 2 ^ r) * nn + t by omega, tic_lanes tw ht r _ _ _ (p - 2 ^ r) (by omega)]
      refine congrArg (fun g => tic tw 1 r (L + 1) (x + x + 1) g (p - 2 ^ r)) (funext fun q => ?_)
      simp only [show (q + 2 ^ r) * nn + t = q * nn + t + nn * 2 ^ r by
        rw [Nat.add_mul, Nat.mul_comm (2 ^ r) nn]; omega]

/-- `transform_in_cache`'s twiddle of stage `s`, block `b` on a block of `2^r` at layer `L`, index `xn`. -/
def ticT (tw : Nat → BitVec 64 → BitVec 64) (r L xn : Nat) (s b : Nat) : K :=
  BF64.ofBitVec (tw (L + r - 1 - s) (BitVec.ofNat 64 (xn * 2 ^ (r - 1 - s) + b)))

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem kOf_fwdU (a b t : BitVec 64) :
    BF64.ofBitVec (fwdU a b t) = BF64.ofBitVec a + BF64.ofBitVec t * BF64.ofBitVec b := by
  show BF64.ofBitVec a + BF64.ofBitVec (X86.Pilot.XmulXAt.mulF64 b t) = _
  rw [X86Bridge.Field.kOf_mulF64, mul_comm]

theorem kOf_fwdV (a b t : BitVec 64) :
    BF64.ofBitVec (fwdV a b t) = BF64.ofBitVec a + BF64.ofBitVec t * BF64.ofBitVec b + BF64.ofBitVec b := by
  show BF64.ofBitVec b + BF64.ofBitVec (fwdU a b t) = _
  rw [kOf_fwdU, add_comm]

/-- **`transform_in_cache` on one lane** is `blockNtt` on its block, under `ticT`. -/
theorem tic_eq (tw : Nat → BitVec 64 → BitVec 64) : ∀ r L (x : BitVec 64) (f : Nat → BitVec 64) p, p < 2 ^ r →
    (x.toNat + 1) * 2 ^ r ≤ 2 ^ 64 →
    BF64.ofBitVec (tic tw 1 r L x f p) = blockNtt (ticT tw r L x.toNat) r (fun j => BF64.ofBitVec (f j)) p
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, L, x, f, p, hp, hx => by
    have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := Nat.pow_succ'
    have hpos := Nat.two_pow_pos r
    have hm1 : (x.toNat + 1) * 2 ^ (r + 1) = (2 * x.toNat + 2) * 2 ^ r := by rw [h2]; ring
    have hle : 2 * x.toNat + 2 ≤ (2 * x.toNat + 2) * 2 ^ r := Nat.le_mul_of_pos_right _ hpos
    have hb2 : (2 * x.toNat + 2) * 2 ^ r ≤ 2 ^ 64 := by rw [← hm1]; exact hx
    have hxx : (x + x).toNat = 2 * x.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    have hxx1 : (x + x + 1).toNat = 2 * x.toNat + 1 := by
      have h1 : (1 : BitVec 64).toNat = 1 := rfl
      rw [BitVec.toNat_add, hxx, h1, Nat.mod_eq_of_lt (by omega)]
    have hT0 : ticT tw (r + 1) L x.toNat r 0 = BF64.ofBitVec (tw L x) := by
      unfold ticT
      rw [show L + (r + 1) - 1 - r = L by omega, show r + 1 - 1 - r = 0 by omega, Nat.pow_zero, Nat.mul_one,
        Nat.add_zero, ofNat_toNat64]
    simp only [tic, Nat.one_mul]
    show _ = blockNtt (ticT tw (r + 1) L x.toNat) r (stageF r (ticT tw (r + 1) L x.toNat r) _) p
    by_cases hpr : p < 2 ^ r
    · rw [ite_eq_left hpr, tic_eq tw r (L + 1) (x + x) _ p hpr
        (by rw [hxx]; exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hb2), hxx]
      refine blockNtt_congr r r (Nat.le_refl r) (fun s hs b _ => ?_) _ _ (fun q hq => ?_) p hpr
      · unfold ticT
        rw [show L + 1 + r - 1 - s = L + (r + 1) - 1 - s by omega, show r + 1 - 1 - s = (r - 1 - s) + 1 by omega,
          Nat.pow_succ, show 2 * x.toNat * 2 ^ (r - 1 - s) = x.toNat * (2 ^ (r - 1 - s) * 2) by ring]
      · have hq1 : q < 2 ^ (r + 1) := by omega
        simp only [stageF, Nat.div_eq_of_lt hq1, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq, ite_eq_left hq,
          Nat.zero_mul, Nat.zero_add, hT0]
        rw [kOf_fwdU, Nat.add_comm (2 ^ r) q]
    · have hp' : p - 2 ^ r < 2 ^ r := by omega
      rw [ite_eq_right hpr, tic_eq tw r (L + 1) (x + x + 1) _ _ hp'
        (by rw [hxx1, show 2 * x.toNat + 1 + 1 = 2 * x.toNat + 2 by omega]; exact hb2), hxx1]
      have hsh := blockNtt_shift 1 (ticT tw (r + 1) L x.toNat) r (Nat.le_refl r)
        (stageF r (ticT tw (r + 1) L x.toNat r) fun j => BF64.ofBitVec (f j)) _ hp'
      rw [show 1 * 2 ^ r + (p - 2 ^ r) = p by omega] at hsh
      rw [hsh]
      refine blockNtt_congr r r (Nat.le_refl r) (fun s hs b _ => ?_) _ _ (fun q hq => ?_) _ hp'
      · unfold ticT
        rw [show L + 1 + r - 1 - s = L + (r + 1) - 1 - s by omega, show r + 1 - 1 - s = (r - 1 - s) + 1 by omega,
          Nat.pow_succ, show (2 * x.toNat + 1) * 2 ^ (r - 1 - s) + b =
            x.toNat * (2 ^ (r - 1 - s) * 2) + (1 * 2 ^ (r - 1 - s) + b) by ring]
      · have hq1 : 1 * 2 ^ r + q < 2 ^ (r + 1) := by omega
        have hq2 : ¬(1 * 2 ^ r + q < 2 ^ r) := by omega
        have hq3 : (1 * 2 ^ r + q) % 2 ^ r = q := by
          rw [Nat.one_mul, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
        simp only [stageF, Nat.div_eq_of_lt hq1, Nat.mod_eq_of_lt hq1, hq3, ite_eq_right hq2, Nat.zero_mul,
          Nat.zero_add, hT0]
        rw [kOf_fwdV, Nat.add_comm (2 ^ r) q]

end X86Bridge.Pin

end
