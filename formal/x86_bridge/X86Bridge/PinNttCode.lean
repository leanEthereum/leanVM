module

public import X86Bridge.PinNtt
public import X86Bridge.PinOod
public import X86.Model.Pcs.Whir

/-!
# P6a: `whir::commit`'s codeword is `formal/`'s `stackCodes`

At `commit`'s arguments (`Whir.commitArgs msg μ R`, under `Whir.Guard`) the x86 model's codeword `cwM` holds, at row
`P` and lane `t`, `formal/`'s codeword of the stack's lane block `n_lanes - 1 - t` (`stackCodes μ R (padK msg μ)`)
at `P`; the lanes past the message's are zero (`codes_lane`). Both are `blockNtt` on the coset of `P`: the binary's
by `tic_lanes`, `tic_eq` and `twP_eq` (`cwM_eq`), `formal/`'s by `ntt_getD` and `blockNtt_shift` (`codes_eq`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Prover
open X86.Pilot.WhirCommit (Args twP)
open X86.Model.Pcs.Whir (Guard commitArgs nLanes)

/-- The twiddles of the coset `c`: block `b` of stage `s` is block `c 2^(κ - 1 - s) + b` of the codeword. -/
def cosetT (κ c : Nat) (s b : Nat) : K := hatAt s ((c * 2 ^ (κ - 1 - s) + b) * 2 ^ (s + 1))

/-- The guard's size facts: the domain below `2^51`. -/
theorem guard_ld {msg : List (BitVec 64)} {μ R : Nat} (hg : Guard msg μ R) : μ - 6 + R < 51 := by
  obtain ⟨-, -, -, -, -, hb⟩ := hg
  have h1 : 2 ^ (μ - 6 + R) < 2 ^ 51 := by omega
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp h1

/-- **The binary's codeword** at row `c 2^κ + p`, lane `t`: the coset's transform of lane block `n_lanes - 1 - t`. -/
theorem cwM_eq {msg : List (BitVec 64)} {μ R : Nat} (hg : Guard msg μ R) {c p t : Nat} (hc : c < 2 ^ R)
    (hp : p < 2 ^ (μ - 6)) (ht : t < nLanes msg μ) :
    BF64.ofBitVec ((commitArgs msg μ R).cwM ((c * 2 ^ (μ - 6) + p) * nLanes msg μ + t)) =
      blockNtt (cosetT (μ - 6) c) (μ - 6)
        (fun j => BF64.ofBitVec (msg.getD ((nLanes msg μ - 1 - t) * 2 ^ (μ - 6) + j) 0)) p := by
  have hld := guard_ld hg
  obtain ⟨-, -, hn1, -, hml, -⟩ := hg
  have hn0 : 0 < nLanes msg μ := by omega
  have hmr : (commitArgs msg μ R).mr = 2 ^ (μ - 6) := by
    show msg.length / nLanes msg μ = _
    rw [hml, Nat.mul_div_cancel_left _ hn0]
  have hblk : (commitArgs msg μ R).blk = nLanes msg μ * 2 ^ (μ - 6) := by
    show nLanes msg μ * 2 ^ (μ - 6 + R - R) = _
    rw [Nat.add_sub_cancel]
  have hi : (c * 2 ^ (μ - 6) + p) * nLanes msg μ + t =
      nLanes msg μ * 2 ^ (μ - 6) * c + (p * nLanes msg μ + t) := by
    ring
  have hlt : p * nLanes msg μ + t < nLanes msg μ * 2 ^ (μ - 6) := by
    have h1 := Nat.mul_le_mul_right (nLanes msg μ) hp
    rw [Nat.succ_mul, Nat.mul_comm (2 ^ (μ - 6))] at h1
    omega
  have hpos : 0 < nLanes msg μ * 2 ^ (μ - 6) := Nat.mul_pos hn0 (Nat.two_pow_pos _)
  have hdiv : ((c * 2 ^ (μ - 6) + p) * nLanes msg μ + t) / (commitArgs msg μ R).blk = c := by
    rw [hblk, hi, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hmod : ((c * 2 ^ (μ - 6) + p) * nLanes msg μ + t) % (commitArgs msg μ R).blk = p * nLanes msg μ + t := by
    rw [hblk, hi, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hd : (commitArgs msg μ R).ld - (commitArgs msg μ R).lir = μ - 6 := by
    show μ - 6 + R - R = μ - 6
    omega
  have hcR : (c + 1) * 2 ^ (μ - 6) ≤ 2 ^ (μ - 6 + R) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ (μ - 6))]
    exact Nat.mul_le_mul_right _ hc
  have h51 : 2 ^ (μ - 6 + R) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have hc64 : c < 2 ^ 64 := by
    have := Nat.le_mul_of_pos_right (c + 1) (Nat.two_pow_pos (μ - 6))
    omega
  have hcN : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
  unfold Args.cwM
  rw [hdiv, hmod, hd, show (commitArgs msg μ R).rw = nLanes msg μ from rfl,
    show (commitArgs msg μ R).lir = R from rfl,
    tic_lanes _ ht (μ - 6) _ _ _ p hp, tic_eq _ (μ - 6) _ _ _ p hp (by rw [hcN]; omega), hcN]
  refine blockNtt_congr (μ - 6) (μ - 6) (Nat.le_refl _) (fun s hs b hb => ?_) _ _ (fun j hj => ?_) p hp
  · have hcb : c * 2 ^ (μ - 6 - 1 - s) + b < 2 ^ (R + (μ - 6) - 1 - s) := by
      have h1 := Nat.mul_le_mul_right (2 ^ (μ - 6 - 1 - s)) hc
      rw [Nat.succ_mul, ← Nat.pow_add, show R + (μ - 6 - 1 - s) = R + (μ - 6) - 1 - s by omega] at h1
      omega
    unfold ticT cosetT
    rw [show (commitArgs msg μ R).ld = μ - 6 + R from rfl, twP_eq (by omega) (by omega) hcb,
      show μ - 6 + R - (R + (μ - 6) - 1 - s) - 1 = s by omega,
      show μ - 6 + R - (R + (μ - 6) - 1 - s) = s + 1 by omega]
  · have hw : nLanes msg μ * 2 ^ (μ - 6) * c + (j * nLanes msg μ + t) =
        nLanes msg μ * (c * 2 ^ (μ - 6) + j) + t := by ring
    have hw1 : (nLanes msg μ * (c * 2 ^ (μ - 6) + j) + t) % nLanes msg μ = t := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    have hw2 : (nLanes msg μ * (c * 2 ^ (μ - 6) + j) + t) / nLanes msg μ = c * 2 ^ (μ - 6) + j := by
      rw [Nat.mul_add_div hn0, Nat.div_eq_of_lt ht, Nat.add_zero]
    have hw3 : (c * 2 ^ (μ - 6) + j) % 2 ^ (μ - 6) = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    simp only [Args.cw0, Args.laneIx, Args.stride, hblk, hmr]
    rw [Nat.mul_comm (nLanes msg μ * 2 ^ (μ - 6)) c] at hw
    rw [hw, show (commitArgs msg μ R).rw = nLanes msg μ from rfl, hw1, hw2, hw3]
    simp only [show (commitArgs msg μ R).lm = true from rfl, ↓reduceIte, Nat.mul_one]
    rfl

/-- **`formal/`'s codeword** of lane block `u` at row `c 2^κ + p`: the coset's transform of the block. -/
theorem codes_eq {msg : List (BitVec 64)} {μ R : Nat} (hg : Guard msg μ R) {u c p : Nat} (hu : u < 64)
    (hc : c < 2 ^ R) (hp : p < 2 ^ (μ - 6)) :
    ((stackCodes μ R (padK msg μ)).getD u #[]).getD (c * 2 ^ (μ - 6) + p) 0 =
      blockNtt (cosetT (μ - 6) c) (μ - 6) (fun j => BF64.ofBitVec (msg.getD (u * 2 ^ (μ - 6) + j) 0)) p := by
  have hld := guard_ld hg
  obtain ⟨h7, -, -, -, -, -⟩ := hg
  have hcR : (c + 1) * 2 ^ (μ - 6) ≤ 2 ^ (μ - 6 + R) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ (μ - 6))]
    exact Nat.mul_le_mul_right _ hc
  have hP : c * 2 ^ (μ - 6) + p < 2 ^ (μ - 6 + R) := by
    rw [Nat.succ_mul] at hcR
    omega
  have h1 : (stackCodes μ R (padK msg μ)).getD u #[] = ntt (nttTwiddles (μ - 6 + R) (μ - 6)) (μ - 6) R
      (Array.ofFn (n := 2 ^ (μ - 6)) fun v => (padK msg μ).getD (v.val + 2 ^ (μ - 6) * u) 0) := by
    simp [stackCodes, hu]
  rw [h1, ntt_getD _ _ _ _ hP, blockNtt_shift c _ (μ - 6) (Nat.le_refl _) _ p hp]
  refine blockNtt_congr (μ - 6) (μ - 6) (Nat.le_refl _) (fun s hs b hb => ?_) _ _ (fun j hj => ?_) p hp
  · have hidx : c * 2 ^ (μ - 6 - 1 - s) + b < 2 ^ (μ - 6 + R - (s + 1)) := by
      have h2 := Nat.mul_le_mul_right (2 ^ (μ - 6 - 1 - s)) hc
      rw [Nat.succ_mul, ← Nat.pow_add, show R + (μ - 6 - 1 - s) = μ - 6 + R - (s + 1) by omega] at h2
      omega
    simp [nttTwiddles, stageTwiddles, hs, hidx, cosetT]
  · have hm : (c * 2 ^ (μ - 6) + j) % 2 ^ (μ - 6) = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have hμ : 2 ^ μ = 2 ^ (μ - 6) * 2 ^ 6 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hidx : j + 2 ^ (μ - 6) * u < 2 ^ μ := by
      have h2 := Nat.mul_le_mul_left (2 ^ (μ - 6)) (show u + 1 ≤ 64 by omega)
      rw [Nat.mul_succ] at h2
      omega
    simp only [hm, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hj, dite_true, Option.getD_some]
    unfold padK
    simp only [Array.getElem?_ofFn, hidx, dite_true, Option.getD_some]
    rw [Nat.mul_comm (2 ^ (μ - 6)) u, Nat.add_comm j]

/-- **Lane `u` of `formal/`'s codewords at row `P`**: the binary's word of lane `n_lanes - 1 - u`, zero past the
message's lanes. -/
theorem codes_lane {msg : List (BitVec 64)} {μ R : Nat} (hg : Guard msg μ R) {u P : Nat} (hu : u < 64)
    (hP : P < 2 ^ (μ - 6 + R)) :
    ((stackCodes μ R (padK msg μ)).getD u #[]).getD P 0 =
      if u < nLanes msg μ then BF64.ofBitVec ((commitArgs msg μ R).cwM (P * nLanes msg μ + (nLanes msg μ - 1 - u)))
      else 0 := by
  obtain ⟨c, p, hc, hp, rfl⟩ : ∃ c p, c < 2 ^ R ∧ p < 2 ^ (μ - 6) ∧ P = c * 2 ^ (μ - 6) + p := by
    refine ⟨P / 2 ^ (μ - 6), P % 2 ^ (μ - 6), ?_, Nat.mod_lt _ (Nat.two_pow_pos _), (Nat.div_add_mod' P _).symm⟩
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_comm R]
    exact hP
  rw [codes_eq hg hu hc hp]
  by_cases hun : u < nLanes msg μ
  · rw [ite_eq_left hun, cwM_eq hg hc hp (by omega), show nLanes msg μ - 1 - (nLanes msg μ - 1 - u) = u by omega]
  · rw [ite_eq_right hun, ← blockNtt_zero (cosetT (μ - 6) c) (μ - 6) p]
    refine blockNtt_congr (μ - 6) (μ - 6) (Nat.le_refl _) (fun _ _ _ _ => rfl) _ _ (fun j _ => ?_) p hp
    obtain ⟨-, -, -, -, hml, -⟩ := hg
    have h2 := Nat.mul_le_mul_right (2 ^ (μ - 6)) (show nLanes msg μ ≤ u by omega)
    rw [List.getD_eq_default _ _ (by omega)]
    rfl

end X86Bridge.Pin

end
