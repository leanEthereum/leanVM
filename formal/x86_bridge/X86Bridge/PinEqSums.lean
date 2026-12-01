module

public import X86Bridge.PinOod
public import X86Bridge.BatchSumsEq
public import X86.Model.Primitives.Multilinear
public import LeanVM.Prover.Mle
public import LeanVM.Protocol.Keccak.Multilinear

/-!
# `eq_sums`' pin (`EqSumsOk`, for P7)

`X86.Model.Primitives.Multilinear.eqSums z [col]`'s sum, read as `E`, is `mleK (padK col n) z` for a point of
`n ≤ 58` coordinates:

* each row `h < 2^(n - L)`, `L = min(n, 10)`, is `eq_hi(h) · Σ_{j < 2^L} eq_lo(j) · col[h 2^L + j]` (`term_vE`): the
  limbs' XORs of carry-less products, reduced, are sums in `K` (`Batch.kOf_xs`), `eq_table`'s model is `eqAt`
  (`elE_eqTab`, split at 10 as `eq_table` does), a row past the column's end is zero;
* the rows' tiles cover `[0, 2^n)` and `eqAt` of the point splits at `L` (`eqAt_append`), so the sum is
  `Σ_i eqAt(z, i) · col[i]`, `formal/`'s `multilinearEval` (`multilinearEval_eq_sum`, `getD_eqKernel`).
-/

@[expose] public section

namespace X86Bridge.Pin

open Finset
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Protocol.KeccakGkr (eqAt eqAt_append eqAt_mod eqKernel_getD)
open X86.Pilot.EqTableSerial (El mulEl eqT toV)
open X86.Pilot.NC39Model (xv)
open X86.Model (V)
open X86.Model.Primitives.Multilinear
open X86Bridge.BatchAD (vE)
open X86Bridge.BatchSums (elE)

/-! ## Sums -/

theorem lsum_fsum (f : ℕ → E) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, lsum_fsum f n, Finset.sum_range_succ, List.map_singleton,
      List.sum_singleton]

theorem vE_xv (f : ℕ → V) : ∀ n, vE (xv n f) = ∑ i ∈ range n, vE (f i)
  | 0 => BatchAD.vE_zero
  | n + 1 => by
    rw [X86.Pilot.NC39Model.xv, BatchAD.vE_xor, vE_xv f n, Finset.sum_range_succ]

/-- Tiles of `a` cover `[0, a B)`. -/
theorem sum_tiles (f : ℕ → E) (a : ℕ) :
    ∀ B, ∑ h ∈ range B, ∑ j ∈ range a, f (j + a * h) = ∑ i ∈ range (a * B), f i
  | 0 => by simp
  | B + 1 => by
    rw [Finset.sum_range_succ, sum_tiles f a B, Nat.mul_succ, Finset.sum_range_add]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm])

theorem xs_eq (f : ℕ → BitVec 64) : ∀ n, X86.Pilot.NC39Model.xs n f = X86.Pilot.NC15Model.xs n f
  | 0 => rfl
  | n + 1 => by rw [X86.Pilot.NC39Model.xs, X86.Pilot.NC15Model.xs, xs_eq f n]

/-! ## `eq_table` is `eqAt` -/

theorem elE_mulEl (a b : El) : elE (mulEl a b) = elE a * elE b := by
  rw [← BatchSums.vE_toV, ← X86.Pilot.EqTableSerial.mulF128_toV _ X86.Pilot.EqTableSerial.gSpill_ok a b,
    show X86.Pilot.EqTableSerial.gSpill = X86Bridge.Field.gSpill from rfl, BatchAD.vE_mul, BatchSums.vE_toV,
    BatchSums.vE_toV]

theorem elE_eqT (rv : ℕ → El) (n : ℕ) {j : ℕ} (hj : j < 2 ^ n) :
    elE (eqT rv n j) = eqAt ((List.range n).map fun k => elE (rv k)) j := by
  rw [← BatchSums.eqT_getD rv n hj, eqKernel_getD, ite_eq_left (by rw [List.length_map, List.length_range]; exact hj)]

/-- **`eq_table`'s model is `eqAt`** of the coordinates. -/
theorem elE_eqTab (rv : ℕ → El) (n : ℕ) {j : ℕ} (hj : j < 2 ^ n) :
    elE (X86.Pilot.EqTab.eqTab rv n j) = eqAt ((List.range n).map fun k => elE (rv k)) j := by
  by_cases hn : n < 16
  · rw [X86.Pilot.EqTab.eqTab_lt _ hn]
    exact elE_eqT rv n hj
  · obtain ⟨m, rfl⟩ : ∃ m, n = 10 + m := ⟨n - 10, by omega⟩
    have hm : j / 1024 < 2 ^ m := by
      rw [Nat.pow_add] at hj
      exact Nat.div_lt_of_lt_mul (by simpa using hj)
    have e : (List.range (10 + m)).map (fun k => elE (rv k)) =
        (List.range 10).map (fun k => elE (rv k)) ++ (List.range m).map fun k => elE (rv (k + 10)) := by
      rw [List.range_add, List.map_append, List.map_map]
      exact congrArg _ (List.map_congr_left fun k _ => by
        show elE (rv (10 + k)) = elE (rv (k + 10))
        rw [Nat.add_comm])
    rw [X86.Pilot.EqTab.eqTab_ge _ hn, Nat.add_sub_cancel_left, elE_mulEl, elE_eqTab _ m hm,
      elE_eqT rv 10 (j := j % 1024) (Nat.mod_lt _ (by decide)), e, eqAt_append, List.length_map, List.length_range,
      eqAt_mod ((List.range 10).map fun k => elE (rv k)) j, List.length_map, List.length_range, mul_comm]
    rfl
termination_by n
decreasing_by omega

/-! ## A row -/

theorem row_limb (I : X86.Pilot.EqSums.Ins) (h t n e : ℕ) :
    BF64.ofBitVec (X86.Pilot.ReduceMap.red64 (I.uw h t n e 0) (I.uw h t n e 1)) =
      ((List.range n).map fun j => BF64.ofBitVec (I.loW j e) * BF64.ofBitVec (I.cwd t (I.z0 h + j))).sum := by
  unfold X86.Pilot.EqSums.Ins.uw
  rw [xs_eq, xs_eq]
  exact X86Bridge.Batch.kOf_xs (fun j => I.loW j e) (fun j => I.cwd t (I.z0 h + j)) n

/-- Row `h`'s reduced sum: `Σ_{j < cnt} lo[j] · col[z0 + j]`. -/
theorem rowV_vE (z : List V) (col : List (BitVec 64)) (h : ℕ) :
    vE ((insOf z [col]).rowV h 0) = ∑ j ∈ range ((insOf z [col]).cnt h 0),
      elE (loT z j) * ofK (BF64.ofBitVec (col.getD ((insOf z [col]).z0 h + j) 0)) := by
  unfold X86.Pilot.EqSums.Ins.rowV
  rw [BatchAD.vE_pair, X86Bridge.Hash.eOf, row_limb, row_limb, X86Bridge.Batch.ofLimbs_sum, lsum_fsum]
  rfl

theorem z0_eq {z : List V} {cols : List (List (BitVec 64))} {h : ℕ} (hn : z.length ≤ 58)
    (hh : h < 2 ^ nh z.length) : (insOf z cols).z0 h = h * 2 ^ lb z.length := by
  have hb : h * 2 ^ lb z.length < 2 ^ 64 :=
    calc h * 2 ^ lb z.length < 2 ^ nh z.length * 2 ^ lb z.length :=
          Nat.mul_lt_mul_of_pos_right hh (Nat.two_pow_pos _)
      _ = 2 ^ (nh z.length + lb z.length) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by unfold nh lb; omega)
  have hh' : h < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hb
  unfold X86.Pilot.EqSums.Ins.z0
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh', Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt hb

/-- `eqAt` of the low coordinates. -/
abbrev zL (z : List V) : List E := (List.range (lb z.length)).map fun k => elE (rOf z k)

/-- `eqAt` of the high coordinates. -/
abbrev zH (z : List V) : List E := (List.range (nh z.length)).map fun k => elE (rOf z (k + lb z.length))

/-- **Row `h`'s term**: `eq_hi(h) · Σ_{j < 2^L} eq_lo(j) · col[h 2^L + j]`. -/
theorem term_vE {z : List V} {col : List (BitVec 64)} {h : ℕ} (hn : z.length ≤ 58) (hh : h < 2 ^ nh z.length) :
    vE ((insOf z [col]).term h 0) = eqAt (zH z) h *
      ∑ j ∈ range (2 ^ lb z.length),
        eqAt (zL z) j * ofK (BF64.ofBitVec (col.getD (h * 2 ^ lb z.length + j) 0)) := by
  have hz := z0_eq (cols := [col]) hn hh
  have hcnt : (insOf z [col]).cnt h 0 = min (2 ^ lb z.length) (col.length - h * 2 ^ lb z.length) := by
    unfold X86.Pilot.EqSums.Ins.cnt
    rw [hz]
    rfl
  have hsum : ∑ j ∈ range (2 ^ lb z.length), eqAt (zL z) j *
      ofK (BF64.ofBitVec (col.getD (h * 2 ^ lb z.length + j) 0)) =
      ∑ j ∈ range ((insOf z [col]).cnt h 0), elE (loT z j) *
        ofK (BF64.ofBitVec (col.getD ((insOf z [col]).z0 h + j) 0)) := by
    rw [hcnt, hz]
    have hle : min (2 ^ lb z.length) (col.length - h * 2 ^ lb z.length) ≤ 2 ^ lb z.length := Nat.min_le_left _ _
    have hsub : range (min (2 ^ lb z.length) (col.length - h * 2 ^ lb z.length)) ⊆ range (2 ^ lb z.length) :=
      fun x hx => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) hle)
    have hF : ∀ j ∈ range (2 ^ lb z.length),
        j ∉ range (min (2 ^ lb z.length) (col.length - h * 2 ^ lb z.length)) →
        eqAt (zL z) j * ofK (BF64.ofBitVec (col.getD (h * 2 ^ lb z.length + j) 0)) = 0 := fun j hj hn => by
      have h1 := Finset.mem_range.mp hj
      have h2 : ¬j < min (2 ^ lb z.length) (col.length - h * 2 ^ lb z.length) := fun h' => hn (Finset.mem_range.mpr h')
      rw [List.getD_eq_default _ _ (by omega), show BF64.ofBitVec (0 : BitVec 64) = (0 : K) from rfl, ofK_zero,
        mul_zero]
    rw [← Finset.sum_subset hsub hF]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [loT, elE_eqTab _ _ (by omega)]
  unfold X86.Pilot.EqSums.Ins.term
  by_cases hc : (insOf z [col]).z0 h < col.length
  · rw [ite_eq_left ⟨Nat.zero_lt_one, hc⟩]
    unfold X86.Pilot.EqSums.Ins.prod
    rw [show (insOf z [col]).tb = X86Bridge.Field.gSpill from rfl, BatchAD.vE_mul, rowV_vE, ← hsum,
      show (insOf z [col]).hiV h = toV (hiT z h) from rfl, BatchSums.vE_toV, hiT, elE_eqTab _ _ hh]
  · rw [ite_eq_right fun hc' => hc hc'.2, BatchAD.vE_zero, Finset.sum_eq_zero fun j _ => ?_, mul_zero]
    rw [hz] at hc
    rw [List.getD_eq_default _ _ (by omega), show BF64.ofBitVec (0 : BitVec 64) = (0 : K) from rfl, ofK_zero, mul_zero]

/-! ## The point -/

theorem split_point (z : List V) : zL z ++ zH z = z.map vE := by
  have hz : z.map vE = (List.range z.length).map fun k => vE (z.getD k 0) :=
    List.ext_getElem (by simp) fun k h1 h2 => by
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (List.length_map (f := vE) ▸ h1), Option.getD_some]
  have hLH : z.length = lb z.length + nh z.length := by unfold nh lb; omega
  rw [hz]
  unfold zL zH
  generalize lb z.length = L at *
  generalize nh z.length = H at *
  rw [hLH, List.range_add, List.map_append, List.map_map]
  refine congrArg _ (List.map_congr_left fun k _ => ?_)
  show vE (z.getD (k + L) 0) = vE (z.getD (L + k) 0)
  rw [Nat.add_comm]

/-- Entry `i` of `formal/`'s kernel. -/
theorem eqEval_boolPoint {p : List E} {n i : ℕ} (hp : p.length = n) (hi : i < 2 ^ n) :
    eqEval (LeanVM.Protocol.EndToEnd.boolPoint n i) p = eqAt p i := by
  subst hp
  rw [← LeanVM.Protocol.Whir.Complete.getD_eqKernel p i hi, eqKernel_getD, ite_eq_left hi]

theorem padK_getD (col : List (BitVec 64)) (n : ℕ) {i : ℕ} (hi : i < 2 ^ n) :
    ((padK col n).toList.map ofK).getD i 0 = ofK (BF64.ofBitVec (col.getD i 0)) := by
  unfold padK
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.toList_ofFn, List.getElem?_ofFn]
  simp [hi]

theorem padK_length (col : List (BitVec 64)) (n : ℕ) : ((padK col n).toList.map ofK).length = 2 ^ n := by
  unfold padK
  rw [List.length_map, Array.length_toList, Array.size_ofFn]

/-! ## The pin -/

/-- **`eq_sums`' pin**: the model's sum of one column at a point of at most 58 coordinates is `formal/`'s `mleK` of
the column zero-padded. -/
theorem eqSums_ok : EqSumsOk eqSums := by
  intro z col hn
  have hlen : (z.map vE).length = z.length := List.length_map _
  have e1 : (eqSums z [col]).getD 0 0 = xv (2 ^ nh z.length) fun h => (insOf z [col]).term h 0 := rfl
  have hLH : 2 ^ lb z.length * 2 ^ nh z.length = 2 ^ z.length := by
    rw [← Nat.pow_add]
    unfold nh lb
    congr 1
    omega
  rw [e1, vE_xv, Finset.sum_congr rfl fun h hh => term_vE (col := col) hn (Finset.mem_range.mp hh), mleK_eq,
    LeanVM.Protocol.Whir.Complete.multilinearEval_eq_sum z.length _ _
      (padK_length col _) hlen]
  have hR : ∀ i ∈ range (2 ^ z.length), ((padK col z.length).toList.map ofK).getD i 0 *
      eqEval (LeanVM.Protocol.EndToEnd.boolPoint z.length i) (z.map vE) =
      eqAt (z.map vE) i * ofK (BF64.ofBitVec (col.getD i 0)) := fun i hi => by
    rw [padK_getD col _ (Finset.mem_range.mp hi), eqEval_boolPoint hlen (Finset.mem_range.mp hi), mul_comm]
  rw [Finset.sum_congr rfl hR, ← hLH, ← sum_tiles]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun j hj => ?_
  have hh' := Finset.mem_range.mp hh
  have hj' := Finset.mem_range.mp hj
  rw [← split_point, eqAt_append, eqAt_mod (zL z) (j + 2 ^ lb z.length * h), List.length_map, List.length_range,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj', Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hj', Nat.zero_add, Nat.mul_comm (2 ^ lb z.length) h, Nat.add_comm j]
  ring

end X86Bridge.Pin

end
