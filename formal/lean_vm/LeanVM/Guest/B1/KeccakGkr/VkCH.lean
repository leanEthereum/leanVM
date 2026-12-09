/-
  LeanVM.Guest.B1.KeccakGkr.VkCH

  `verify_keccak`'s honest data: the layers' chain, where each part of the stream is, the inputs'
  sponges, the buffers and the claims' records.
-/

module

import LeanVM.ToMathlib.List
public import LeanVM.Guest.B1.KeccakGkr.LayerCLift
public import LeanVM.Guest.B1.KeccakGkr.VkCHon
import LeanVM.Guest.B1.KeccakGkr.LayerCG
import LeanVM.Guest.B1.KeccakGkr.VkIn
import LeanVM.Guest.B1.KeccakGkr.VkFirst
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Guest.Value.Bits
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD

/-!
# The layers' chain

From `ChainOk`, layer `k`'s words have their lengths and its two checks hold (`chainOk_at`), and
the claim and sponge after layer `k` are its `layerClaim` and `layerBeta`. For a `VkData` with its
run's facts: every claim's point has `τ - 4` coordinates (`chain_point`), the sponge before layer
`k` is `(layer k).s0` (`chain_s0`), layer `k` has the facts its completeness takes
(`layer_ok`), and the next layer starts where it ends (`layer_succ`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public section

theorem chainOk_length : ∀ {steps : List ℕ} {c : KeccakClaim} {s : Fs} {Ts : List LT},
    ChainOk steps c s Ts → Ts.length = steps.length
  | _ :: _, _, _, _ :: _, h => by simp [chainOk_length h.2.2.2.2.2.2]
  | [], _, _, [], _ => rfl
  | [], _, _, _ :: _, h => h.elim
  | _ :: _, _, _, [], h => h.elim

/-- **Layer `k` of a chain**: its lengths and its two checks, at the claim and the sponge before
it; and the claim and sponge after it. -/
theorem chainOk_at : ∀ {steps : List ℕ} {c : KeccakClaim} {s : Fs} {Ts : List LT},
    ChainOk steps c s Ts → ∀ k < steps.length,
      let ck := (chainEnd (steps.take k) c s (Ts.take k)).1
      let sk := (chainEnd (steps.take k) c s (Ts.take k)).2
      let T := Ts.getD k default
      T.1.length = productBits ∧ (sk.absorbAll T.1 dsObserve).GrindOk sGrindBits T.2.1 ∧
        T.2.2.1.length = ck.point.length ∧ T.2.2.2.1.length = keccakLocalBits ∧
        projectedOf ck T.1 + keccakIota (steps.getD k 0) ck * sumE ck.mu = ck.value ∧
        LayerFinal ck sk T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∧
        chainEnd (steps.take (k + 1)) c s (Ts.take (k + 1)) =
          (layerClaim ck sk T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2,
            (layerBeta ck sk T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2).2)
  | a :: steps, c, s, T :: Ts, h, 0, _ => by
    obtain ⟨h1, hg, h2, h3, h4, h5, -⟩ := h
    exact ⟨h1, hg, h2, h3, h4, h5, rfl⟩
  | a :: steps, c, s, T :: Ts, h, k + 1, hk => by
    have := chainOk_at h.2.2.2.2.2.2 k (by simpa using hk)
    simpa [chainEnd] using this
  | [], _, _, _, _, _, hk => absurd hk (by simp)
  | _ :: _, _, _, [], h, _, _ => h.elim

theorem chainOk_point : ∀ {steps : List ℕ} {c : KeccakClaim} {s : Fs} {Ts : List LT},
    ChainOk steps c s Ts → ∀ k ≤ steps.length,
      (chainEnd (steps.take k) c s (Ts.take k)).1.point.length = c.point.length
  | _, _, _, _, _, 0, _ => by simp [chainEnd]
  | a :: steps, c, s, T :: Ts, h, k + 1, hk => by
    have ih := chainOk_point h.2.2.2.2.2.2 k (by simpa using hk)
    simp only [List.take_succ_cons, chainEnd]
    rw [ih]
    exact packRunF_chs_length _ _ _ _ h.2.2.1
  | [], _, _, _, _, k + 1, hk => absurd hk (by simp)
  | _ :: _, _, _, [], h, _ + 1, _ => h.elim

theorem squeeze_snd_eq (s : Fs) : s.squeeze.2 = ⟨s.squeeze.2.cap, []⟩ := by
  have hp : s.squeeze.2.pend = [] := rfl
  generalize s.squeeze.2 = t at hp ⊢
  cases t; simp_all

theorem squeezeN_snd_succ (n : ℕ) (s : Fs) :
    (s.squeezeN (n + 1)).2 = (s.squeeze.2.squeezeN n).2 := by
  simp only [Fs.squeezeN]

theorem squeezeN_ok (n : ℕ) : ∀ (s : Fs),
    (s.squeezeN (n + 1)).2 = ⟨(s.squeezeN (n + 1)).2.cap, []⟩ ∧
      (s.squeezeN (n + 1)).2.cap.length = 5 := by
  induction n with
  | zero =>
    intro s
    rw [squeezeN_snd_succ]
    simp only [Fs.squeezeN]
    exact ⟨squeeze_snd_eq s, by simp [Fs.squeeze, capOf]⟩
  | succ n ih =>
    intro s
    rw [squeezeN_snd_succ]
    exact ih _

theorem squeezeN_fst_length : ∀ (n : ℕ) (s : Fs), (s.squeezeN n).1.length = n
  | 0, _ => rfl
  | n + 1, s => by
    show ((s.squeeze.1 :: (s.squeeze.2.squeezeN n).1)).length = n + 1
    rw [List.length_cons, squeezeN_fst_length n]

/-- A squeezed sponge: nothing waiting, five capacity cells. -/
theorem sq_ok (t : Fs) : t.squeeze.2 = ⟨t.squeeze.2.cap, []⟩ ∧ t.squeeze.2.cap.length = 5 :=
  ⟨squeeze_snd_eq t, by simp [Fs.squeeze, capOf]⟩

/-- The specialization layer `k` runs: the first, or a later one. -/
def firstOf (k : ℕ) : ℕ := if k = 0 then 1 else 0

theorem firstOf_lt (k : ℕ) : firstOf k < 2 := by unfold firstOf; split <;> omega

namespace VkData

variable {D : VkData}

theorem ok_Ts (h : D.Ok) : D.Ts.length = 24 := (chainOk_length h.chain).trans (by simp)

theorem chain_at (h : D.Ok) {k : ℕ} (hk : k < 24) :
    let T := D.T k
    T.1.length = productBits ∧ ((D.chain k).2.absorbAll T.1 dsObserve).GrindOk sGrindBits T.2.1 ∧
      T.2.2.1.length = (D.chain k).1.point.length ∧ T.2.2.2.1.length = keccakLocalBits ∧
      projectedOf (D.chain k).1 T.1 + keccakIota k (D.chain k).1 * sumE (D.chain k).1.mu =
        (D.chain k).1.value ∧
      LayerFinal (D.chain k).1 (D.chain k).2 T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∧
      D.chain (k + 1) = (layerClaim (D.chain k).1 (D.chain k).2 T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2,
        (layerBeta (D.chain k).1 (D.chain k).2 T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2).2) := by
  have := chainOk_at h.chain k (by simpa using hk)
  have hg : (List.range 24).getD k 0 = k := by
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_range]
  rw [hg] at this
  exact this

theorem inst_length (h : D.Ok) : D.inst.length = D.τ := by
  have := h.chis_len
  simp [inst]
  omega

theorem inst_getD (h : D.Ok) {i : ℕ} (hi : i < D.τ) : D.inst.getD i 0 = D.chis.getD i 0 := by
  have := h.chis_len
  simp only [inst, List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]

theorem wp_length : D.wp.length = 6 := squeezeN_fst_length _ _

theorem c0_point_eq : D.c0.point = D.inst.drop 4 := rfl

theorem c0_point (h : D.Ok) : D.c0.point.length = D.τ - 4 := by
  rw [c0_point_eq, List.length_drop, inst_length h]

theorem c0_mu_eq (h : D.Ok) : D.c0.mu = eqKernel (D.chis.take 4) := by
  have := h.τ_ge
  simp only [c0, keccakFirstClaim, inst, List.take_take, show min 4 D.τ = 4 by omega]

theorem c0_mu (h : D.Ok) : D.c0.mu.length = 16 := by
  have h1 := h.τ_ge
  have h2 := h.chis_len
  rw [c0_mu_eq h, eqKernel_length, List.length_take, show min 4 D.chis.length = 4 by omega]
  rfl

theorem S0_ok : D.S0 = ⟨D.S0.cap, []⟩ ∧ D.S0.cap.length = 5 := squeezeN_ok 5 _

theorem chain_zero : D.chain 0 = (D.c0, D.S0) := rfl

theorem chain_s0 (h : D.Ok) {k : ℕ} (hk : k < 24) : (D.chain k).2 = (D.layer k).s0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [LayerData.s0, layer, chain_zero]
    exact S0_ok.1
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨-, -, -, -, -, -, he⟩ := D.chain_at h (k := j) (by omega)
    simp only [LayerData.s0, layer]
    rw [he]
    simp only [layerBeta]
    exact squeeze_snd_eq _

theorem chain_point (h : D.Ok) {k : ℕ} (hk : k ≤ 24) : (D.chain k).1.point.length = D.τ - 4 := by
  have := chainOk_point h.chain k (by simpa using hk)
  rw [chain, this, c0_point h]

theorem layer_y (h : D.Ok) {k : ℕ} (hk : k ≤ 24) : (D.layer k).y = D.τ - 4 :=
  D.chain_point h hk

theorem layer_cap (h : D.Ok) {k : ℕ} (hk : k < 24) : (D.layer k).cap.length = 5 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact S0_ok.2
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨-, -, -, -, -, -, he⟩ := D.chain_at h (k := j) (by omega)
    simp only [layer, he, layerBeta]
    simp [Fs.squeeze, capOf]

/-- **Layer `k`'s facts**: what its completeness takes of its data, at its `ι` term. -/
theorem layer_ok (h : D.Ok) {k : ℕ} (hk : k < 24) :
    (D.layer k).Ok (keccakIota k (D.layer k).c) := by
  obtain ⟨h1, hg, h2, h3, h4, h5, -⟩ := D.chain_at h hk
  have hy := D.layer_y h (k := k) (by omega)
  have hτ := h.τ_ge
  have hτ' := h.τ_le
  have hs := D.chain_s0 h hk
  rw [hs] at hg h5
  exact { cap_len := D.layer_cap h hk, y_pos := by rw [hy]; omega, y_le := by rw [hy]; omega,
          product_len := h1, pack_len := h2, local_len := h3, proj := h4, grind := hg, final := h5 }

/-- **The next layer starts where layer `k` ends.** -/
theorem layer_succ (h : D.Ok) {k : ℕ} (hk : k < 24) :
    D.chain (k + 1) = ((D.layer k).next, (D.layer k).beta.2) := by
  obtain ⟨-, -, -, -, -, -, he⟩ := D.chain_at h hk
  rw [he, D.chain_s0 h hk]
  rfl

theorem layer_zero_c : (D.layer 0).c = D.c0 := rfl

theorem L_eq (h : D.Ok) : D.L = D.chain 24 := by
  simp only [chain, L]
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by rw [ok_Ts h])]

theorem L_point (h : D.Ok) : D.L.1.point.length = D.τ - 4 := by
  rw [L_eq h]; exact D.chain_point h le_rfl

theorem L_ok (h : D.Ok) : D.L.2 = ⟨D.L.2.cap, []⟩ ∧ D.L.2.cap.length = 5 := by
  rw [L_eq h, D.layer_succ h (by norm_num : 23 < 24)]
  exact sq_ok _

theorem locPt_length (h : D.Ok) {s : ℕ} (hs : s < 24) : (D.layer s).locPt.length = 11 := by
  rw [LayerData.locPt, LayerData.loc, layerLocal, localRunF_length, (D.layer_ok h hs).local_len]

end VkData

end
end LeanVM.Guest.B1.VerifySub

/-!
# The honest layout

* `eqLevels rs n`: an equality tree's levels, `eqKernel` of the first `t` coordinates for
  `t = 1 … n`, as `eqtree` stores them (`eqLevels_getD`).
* For a `VkData` `D`, from the buffers' base `B`, the table sumcheck's point at `chiE` and the
  layers' buffers' bases `ls`: `D.sizes` and `D.own B chiE ls`, the five buffers' sizes and words
  in the body's order (the output word's coordinates `r_word`, the claim records `claims`, the
  instance tree `mu_tree`, the word tree `word_tree`, the low tree `low_tree`); `D.CL B chiE ls s`,
  where claim `s`'s record and buffers are (`ClaimLay`): the first claim's point is the table
  sumcheck's from its fifth coordinate, its word table the word tree's last level; `D.lcur s`,
  where layer `s` reads past the cursor.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public noncomputable section

/-- An equality tree's levels: `eqKernel` of the first `t` coordinates, `t = 1 … n`. -/
def eqLevels (rs : List E) (n : ℕ) : List E :=
  ((List.range n).map fun t ↦ eqKernel (rs.take (t + 1))).flatten

theorem eqLevels_succ (rs : List E) (n : ℕ) :
    eqLevels rs (n + 1) = eqLevels rs n ++ eqKernel (rs.take (n + 1)) := by
  simp [eqLevels, List.range_succ]

theorem eqLevels_length {rs : List E} : ∀ {n : ℕ}, n ≤ rs.length →
    (eqLevels rs n).length = 2 ^ (n + 1) - 2
  | 0, _ => rfl
  | n + 1, h => by
    rw [eqLevels_succ, List.length_append, eqLevels_length (by omega), eqKernel_length,
      List.length_take, Nat.min_eq_left h, pow_succ 2 (n + 1)]
    have : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- **An equality tree's levels**: level `t` from `2^t - 2`. -/
theorem eqLevels_getD {rs : List E} : ∀ {n : ℕ}, n ≤ rs.length → ∀ t, 1 ≤ t → t ≤ n →
    ∀ i < 2 ^ t, (eqLevels rs n).getD (2 ^ t - 2 + i) 0 = (eqKernel (rs.take t)).getD i 0
  | 0, _, t, h1, h2, _, _ => by omega
  | n + 1, h, t, h1, h2, i, hi => by
    rw [eqLevels_succ]
    have hl := eqLevels_length (rs := rs) (n := n) (by omega)
    rcases Nat.lt_or_ge t (n + 1) with ht | ht
    · have hlt : 2 ^ t - 2 + i < (eqLevels rs n).length := by
        have h2 : 2 ≤ 2 ^ t := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h1
        rw [hl]
        have : 2 ^ (t + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega
      rw [List.getD_append _ _ _ _ hlt]
      exact eqLevels_getD (by omega) t h1 (by omega) i hi
    · obtain rfl : t = n + 1 := by omega
      have h2 : 2 ≤ 2 ^ (n + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [List.getD_append_right _ _ _ _ (by omega), hl]
      congr 1
      omega

/-- `ptr b · g^j` is `ptr (b + j)`. -/
theorem ptr_mul_gen (b j : ℕ) : ptr b * gen ^ j = ptr (b + j) := by
  rw [gen_pow_eq_ofK, ← ofK_mul]
  unfold Parameters.addressOfIndex
  rw [← pow_add]

namespace VkData

variable (D : VkData)

/-- Layer `s`'s specialization. -/
def lname (_D : VkData) (s : ℕ) : FnId := layerName (firstOf s)

/-- The words a layer reads. -/
def lw : ℕ := 48 + 2 * (D.τ - 4) + 36

/-- Where layer `s` reads, past the cursor. -/
def lcur (s : ℕ) : ℕ := s * D.lw

/-- The buffers' sizes: `r_word`, `claims`, `mu_tree`, `word_tree`, `low_tree`. -/
def sizes (_D : VkData) : List ℕ := [6, 550, 30, 126, 30]

/-- Layer `s`'s next claim's record, pointing into its buffers at `ls s`. -/
def outWs (ls : ℕ → ℕ) (s : ℕ) : List E :=
  (D.layer s).outW (ptr (ls s)) (ptr (ls s + (D.layer s).y + 88))
    (ptr (ls s + (D.layer s).y + 77)) (ptr (ls s + (D.layer s).y + 113))

/-- The first claim's record: its point the table sumcheck's from its fifth coordinate
(`chi·g^4`), its word table the word tree's last level (`word_tree·g^62`). -/
def cw0 (B chiE : ℕ) : List E :=
  [D.c0.value, 1, ptr (chiE + 4), ptr (B + 648), 0, 0] ++ D.c0.mu

/-- The claim records. -/
def claims (B chiE : ℕ) (ls : ℕ → ℕ) : List E :=
  D.cw0 B chiE ++ (List.range 24).flatMap (D.outWs ls)

/-- **Where claim `s`'s record and buffers are.** -/
def CL (B chiE : ℕ) (ls : ℕ → ℕ) : ℕ → ClaimLay
  | 0 => ⟨B + 6 + 22 * 0, D.cw0 B chiE, chiE + 4, B + 648, (eqKernel D.wp).take 34, 0, [], 0⟩
  | k + 1 => ⟨B + 6 + 22 * (k + 1), D.outWs ls k, ls k, ls k + (D.layer k).y + 88,
      lanesOut (D.layer k).locPt (D.layer k).beta.1, ls k + (D.layer k).y + 77, (D.layer k).locPt,
      ls k + (D.layer k).y + 113⟩

/-- **The buffers' words.** -/
def own (B chiE : ℕ) (ls : ℕ → ℕ) : List (List E) :=
  [D.wp, D.claims B chiE ls, eqLevels (D.chis.take 4) 4, eqLevels D.wp 6, eqLevels D.I.1 4]

theorem bases_eq (B : ℕ) : bases B D.sizes = [B, B + 6, B + 556, B + 586, B + 712] := by
  simp only [sizes, bases]

theorem bufL_eq (B chiE : ℕ) (ls : ℕ → ℕ) :
    bufL B D.sizes (D.own B chiE ls) =
      [(B, D.wp), (B + 6, D.claims B chiE ls), (B + 556, eqLevels (D.chis.take 4) 4),
        (B + 586, eqLevels D.wp 6), (B + 712, eqLevels D.I.1 4)] := by
  rw [bufL, bases_eq, own]
  simp

end VkData

end
end LeanVM.Guest.B1.VerifySub

/-!
# The honest data, read

For a `VkData` `D` with `D.Ok`:

* `D.xs` split (`xs_reads`): layer `s`'s words at `lcur s`, then the inputs' rounds over the pack,
  over the slot, and the slices.
* The sponges after the layers and after each of the inputs' rounds: nothing waiting (`L_ok`,
  `I_ok`, `S_ok`), so the plain rounds start from their carried capacities (`I_run`, `S_run`).
* `CL_ok`: claim `s`'s record and buffers (`CL`) hold what `ClaimLay.Ok` asks, wherever the
  layers' buffers are.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public section

theorem readsAt_mid {rd : Reader} {p : E} {A B C : List E} (h : ReadsAt rd p (A ++ B ++ C)) :
    ReadsAt rd (p * gen ^ A.length) B :=
  (readsAt_append.1 (readsAt_append.1 h).1).2

theorem flatMap_range_split (f : ℕ → List E) {s n : ℕ} (hs : s < n) :
    (List.range n).flatMap f =
      (List.range s).flatMap f ++ f s ++ (List.range' (s + 1) (n - s - 1)).flatMap f := by
  rw [List.range_eq_range', List.range_eq_range',
    show n = s + (1 + (n - s - 1)) by omega, ← List.range'_append, ← List.range'_append]
  simp [List.flatMap_append]

theorem flatMap_range_length (f : ℕ → List E) {c : ℕ} : ∀ {s : ℕ}, (∀ k < s, (f k).length = c) →
    ((List.range s).flatMap f).length = s * c
  | 0, _ => by simp
  | s + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_range_length f
      (fun k hk ↦ h k (by omega))]
    simp [h s (by omega)]
    ring

namespace VkData

variable {D : VkData}

theorem layer_xs (s : ℕ) : (D.layer s).xs = ltXs (D.T s) := rfl

theorem ltXs_length (h : D.Ok) {s : ℕ} (hs : s < 24) : (ltXs (D.T s)).length = D.lw := by
  rw [← layer_xs]
  have hD := D.layer_ok h hs
  rw [LayerData.xs_length hD.product_len hD.pack_len hD.local_len, D.layer_y h (by omega), lw]

theorem xs_eq (h : D.Ok) : D.xs = (List.range 24).flatMap (fun s ↦ ltXs (D.T s)) ++
    (D.mI.flatMap (fun m ↦ [m.1, m.2]) ++ D.mS.flatMap (fun m ↦ [m.1, m.2]) ++ D.slices) := by
  rw [xs, ← List.flatMap_range_getD ltXs default D.Ts, ok_Ts h]
  simp only [List.append_assoc]
  rfl

theorem xs_length (h : D.Ok) : D.xs.length = D.lcur 24 + 82 := by
  rw [xs_eq h, List.length_append, flatMap_range_length _ (fun k hk ↦ ltXs_length h hk)]
  simp [h.mI_len, h.mS_len, h.slices_len, lcur]

/-- **The stream, split.** -/
theorem xs_reads (h : D.Ok) {rd : Reader} {curE : ℕ} (hr : ReadsAt rd (ptr curE) D.xs) :
    (∀ s < 24, ReadsAt rd (ptr (curE + D.lcur s)) (ltXs (D.T s))) ∧
      ReadsAt rd (ptr (curE + D.lcur 24)) (D.mI.flatMap fun m ↦ [m.1, m.2]) ∧
      ReadsAt rd (ptr (curE + D.lcur 24 + 8)) (D.mS.flatMap fun m ↦ [m.1, m.2]) ∧
      ReadsAt rd (ptr (curE + D.lcur 24 + 18)) D.slices := by
  have hc : ∀ k < 24, (ltXs (D.T k)).length = D.lw := fun k hk ↦ ltXs_length h hk
  simp only [lcur]
  rw [xs_eq h] at hr
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · rw [flatMap_range_split _ hs] at hr
    have := readsAt_mid (A := (List.range s).flatMap fun s ↦ ltXs (D.T s))
      (by simpa only [List.append_assoc] using hr)
    rwa [ptr_mul_gen, flatMap_range_length _ (fun k hk ↦ hc k (by omega))] at this
  · have h1 := (readsAt_append.1 hr).2
    rw [ptr_mul_gen, flatMap_range_length _ hc] at h1
    simp only [readsAt_append, flatMap_pairs_length, List.length_append, h.mI_len, h.mS_len, ptr_mul_gen,
      Nat.add_assoc] at h1
    simp only [Nat.add_assoc]
    obtain ⟨⟨r1, r2⟩, r3⟩ := h1
    exact ⟨r1, r2, r3⟩

theorem plainRun_sq : ∀ (ms : List (E × E)) (v : E) (s : Fs), ms ≠ [] →
    ∃ t : Fs, (plainRun ms v s).2.2 = t.squeeze.2
  | [], _, _, h => absurd rfl h
  | [(c0, c2)], _, s, _ => ⟨(s.absorb c0 dsObserve).absorb c2 dsObserve, by simp only [plainRun]⟩
  | m :: m' :: ms, v, s, _ => by
    obtain ⟨c0, c2⟩ := m
    rw [plainRun_cons_snd]
    exact plainRun_sq (m' :: ms) _ _ (by simp)

theorem plainRun_ok (ms : List (E × E)) (v : E) (s : Fs) (h : ms ≠ []) :
    (plainRun ms v s).2.2 = ⟨(plainRun ms v s).2.2.cap, []⟩ ∧
      (plainRun ms v s).2.2.cap.length = 5 := by
  obtain ⟨t, ht⟩ := plainRun_sq ms v s h
  rw [ht]; exact sq_ok t

theorem plainRun_fst_length : ∀ (ms : List (E × E)) (v : E) (s : Fs),
    (plainRun ms v s).1.length = ms.length
  | [], _, _ => rfl
  | (c0, c2) :: ms, v, s => by
    simp only [plainRun, List.length_cons, plainRun_fst_length ms]

theorem I_ok (h : D.Ok) : D.I.2.2 = ⟨D.I.2.2.cap, []⟩ ∧ D.I.2.2.cap.length = 5 :=
  plainRun_ok _ _ _ (by rw [← List.length_pos_iff_ne_nil, h.mI_len]; norm_num)

theorem S_ok (h : D.Ok) : D.S.2.2 = ⟨D.S.2.2.cap, []⟩ ∧ D.S.2.2.cap.length = 5 :=
  plainRun_ok _ _ _ (by rw [← List.length_pos_iff_ne_nil, h.mS_len]; norm_num)

/-- The pack's rounds from the capacity after the layers. -/
theorem I_run (h : D.Ok) : plainRun D.mI D.L.1.value ⟨D.L.2.cap, []⟩ = D.I := by
  rw [I, ← (L_ok h).1]

/-- The slot's rounds from the capacity after the pack's. -/
theorem S_run (h : D.Ok) : plainRun D.mS D.I.2.1 ⟨D.I.2.2.cap, []⟩ = D.S := by
  rw [S, ← (I_ok h).1]

theorem I1_length (h : D.Ok) : D.I.1.length = 4 := by
  rw [I, plainRun_fst_length, h.mI_len]

theorem S1_length (h : D.Ok) : D.S.1.length = 5 := by
  rw [S, plainRun_fst_length, h.mS_len]

theorem point_length (h : D.Ok) : D.point.length = D.τ + 5 := by
  have := h.τ_ge
  rw [point, List.length_append, List.length_append, I1_length h, L_point h, S1_length h]
  omega

/-- **Claim `s`'s record and buffers hold what `ClaimLay.Ok` asks.** -/
theorem CL_ok (h : D.Ok) (B chiE : ℕ) (ls : ℕ → ℕ) {s : ℕ} (hs : s ≤ 24) :
    (D.CL B chiE ls s).Ok (firstOf s) (D.layer s).c (D.layer s).y := by
  rcases s with _ | k
  · have hmu := c0_mu h
    simp only [CL, ClaimLay.Ok, layer_zero_c, firstOf, ↓reduceIte, cw0]
    refine ⟨by simp [hmu], hmu, rfl, rfl, by simp [c0, keccakFirstClaim, sumE_eqKernel], rfl, rfl,
      fun i hi ↦ by simp [show 6 + i = i + 1 + 1 + 1 + 1 + 1 + 1 by omega], ?_, ?_⟩
    · simp [eqKernel_length, wp_length]
    · simp only [c0, keccakFirstClaim, firstWeights]
      generalize eqKernel D.wp = W
      refine List.map_congr_left fun j hj ↦ ?_
      have hj' : j < 1600 := by simpa [keccakBits] using hj
      have h1 : j / 64 < 34 := by omega
      have ht : ∀ i < 34, (W.take 34).getD i 0 = W.getD i 0 := fun i hi ↦ by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
      rw [ht _ h1]
      split_ifs with h2
      · rw [ht _ (by simp only [keccakPieces] at h2; omega)]
      · rfl
  · have hk : k < 24 := by omega
    have hsucc := D.layer_succ h hk
    have hc : (D.layer (k + 1)).c = (D.layer k).next := by
      show (D.chain (k + 1)).1 = _
      rw [hsucc]
    have hlocL := locPt_length h hk
    have hmu : (D.layer k).next.mu.length = 16 := keccakInstanceWeights_length _
    have hf : firstOf (k + 1) = 0 := rfl
    simp only [CL, ClaimLay.Ok, hf, hc, outWs, LayerData.outW]
    refine ⟨by simp [hmu], hmu, ?_, by simp, by simp, by simp, by simp,
      fun i hi ↦ by simp [show 6 + i = i + 1 + 1 + 1 + 1 + 1 + 1 by omega], lanesOut_length _ _, ?_⟩
    · show (D.layer k).next.point.length = (D.layer (k + 1)).c.point.length
      rw [hc]
    · refine ⟨by simp, by simp, hlocL, ?_⟩
      simp only [LayerData.next, layerClaim]
      rw [laterWeights]
      exact congrArg keccakLinearTranspose (batch_factor _ hlocL _)

end VkData

end
end LeanVM.Guest.B1.VerifySub
