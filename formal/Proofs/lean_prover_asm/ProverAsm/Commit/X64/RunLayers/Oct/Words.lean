module

public import ProverAsm.Commit.X64.RunLayers.Oct.Setup
public import ProverAsm.Model.Whir.Induce.Subspace
public import ProverAsm.Bus.X64.ProductsInto.Facts
public import ProverAsm.Heavy

/-!
# The radix-8 closure: `radix8`'s seven twiddles

`radix8` calls `twiddle` for `t0`, `a` and `c` (layers `layer` to `layer + 2`) and reads three words
of the table's evaluations: `d`, row `i = N - layer - 2`'s entry `1`, and `e0`, `e1`, row
`i' = N - layer - 3`'s entries `1` and `2`. Row `x`'s entry `k` is `Ŵ_x(2^(x + k))` (`evals_get`),
so the words (`WordG`) are those (`words_eq`). `Ŵ_c` is additive over a block's base and an offset
below it (`hatAt_add_block`), so the block's seven twiddles are `t0, a, a + d, c, c + e0, c + e1,
c + e0 + e1` (`tws_eq`), as the code computes them.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open LeanVM.Prover LeanVM.Parameters
open ProverAsm.Bus.X64.ProductsInto (flatMap_getElem?_uniform K.toBytes_length K.toBytes_getElem?
  BytesAt.get?)
open ProverAsm.Model.Whir.Induce (hatAt_add_block)

set_option Elab.async false

@[expose] public section

/-! ## The table's evaluations -/

/-- The rows before row `i` have `rowOff n i` words. -/
theorem rows_before : ∀ n < 64, ∀ i < n + 1, ((List.range i).map fun j ↦ n - j).sum = rowOff n i := by
  heavy_decide

/-- **Row `i`'s entry `k`** in the table's evaluations: `Ŵ_i(2^(i + k))`. -/
theorem evals_get {n i k : Nat} (hn : n < 64) (hk : i + k < n) :
    (nttEvals n)[rowOff n i + k]? = some (hatAt i (2 ^ (i + k))) := by
  have hr : List.range n = List.range i ++ (List.range (n - i - 1 + 1)).map (i + ·) := by
    rw [← List.range_add]; congr 1; omega
  have hlen : ((List.range i).flatMap (evalRow n)).length = rowOff n i := by
    rw [List.length_flatMap, ← rows_before n hn i (by omega)]
    congr 1
    exact List.map_congr_left fun j _ => by simp [evalRow]
  rw [nttEvals, hr, List.flatMap_append, List.getElem?_append_right (by omega), hlen,
    Nat.add_sub_cancel_left, List.range_succ_eq_map, List.map_cons, List.flatMap_cons, Nat.add_zero,
    List.getElem?_append_left (by simp [evalRow]; omega)]
  simp [evalRow, List.getElem?_range (show k < n - i by omega)]

/-- The word of the table's evaluations `o` words in, at the entry: its `o`-th entry's lane. -/
theorem evW_eq [Host] {S : Nat} {a : OctArgs} {m0 : MachineData} (h : OctPre S a m0) {o : Nat}
    {x : K} (hx : (nttEvals a.N)[o]? = some x) : evW a m0 o = x.lane.toBitVec := by
  obtain ⟨ev, tb, hntt, -⟩ := h.2.2.2.2.2.2.2.1
  obtain ⟨⟨⟨c, -, h8, -⟩, -, hby⟩, -⟩ := hntt
  have hev : evP a m0 = ev := by
    show BitVec.ofNat 64 (wordOf m0.dmem (a.self + BitVec.ofNat 64 8) 8) = ev
    rw [wordOf_usize h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ho : o < (nttEvals a.N).length := (List.getElem?_eq_some_iff.mp hx).1
  unfold evW
  rw [hev, Lone.wordOf_byteOf (v := x.lane.toBitVec) fun t ht => ?_, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  rw [addr_add, BytesAt.get? hby (by rw [length_flatMap_toBytes]; omega),
    flatMap_getElem?_uniform K.toBytes K.toBytes_length _ ht, hx, Option.bind_some,
    K.toBytes_getElem? _ ht]

/-! ## The twiddles -/

/-- `twiddle(layer + 1, 2 gb + 1)`: `twiddle(layer + 1, 2 gb)` plus `d`. -/
theorem tw_d {N L gb : Nat} (hN : N ≤ 63) (hL : L + 2 < N) :
    twiddleOf N (L + 1) (2 * gb + 1) =
      twiddleOf N (L + 1) (2 * gb) + hatAt (N - L - 2) (2 ^ (N - L - 2 + 1)) := by
  unfold twiddleOf
  obtain ⟨i, rfl⟩ : ∃ i, N = L + 2 + i := ⟨N - L - 2, by omega⟩
  rw [show L + 2 + i - (L + 1) - 1 = i by omega, show L + 2 + i - (L + 1) = i + 1 by omega,
    show L + 2 + i - L - 2 = i by omega,
    show (2 * gb + 1) * 2 ^ (i + 1) = gb * 2 ^ (i + 2) + 2 ^ (i + 1) by rw [pow_succ 2 (i + 1)]; ring,
    show 2 * gb * 2 ^ (i + 1) = gb * 2 ^ (i + 2) by rw [pow_succ 2 (i + 1)]; ring]
  exact hatAt_add_block i gb _ (i + 2) (by omega) (Nat.pow_lt_pow_right (by decide) (by omega))

/-- `twiddle(layer + 2, 4 gb + j)`, `j < 4`: `twiddle(layer + 2, 4 gb)` plus `Ŵ_i'(j · 2^(i' + 1))`. -/
theorem tw_e {N L gb j : Nat} (hN : N ≤ 63) (hL : L + 2 < N) (hj : j < 4) :
    twiddleOf N (L + 2) (4 * gb + j) =
      twiddleOf N (L + 2) (4 * gb) + hatAt (N - L - 3) (j * 2 ^ (N - L - 3 + 1)) := by
  unfold twiddleOf
  obtain ⟨i, rfl⟩ : ∃ i, N = L + 3 + i := ⟨N - L - 3, by omega⟩
  rw [show L + 3 + i - (L + 2) - 1 = i by omega, show L + 3 + i - (L + 2) = i + 1 by omega,
    show L + 3 + i - L - 3 = i by omega,
    show (4 * gb + j) * 2 ^ (i + 1) = gb * 2 ^ (i + 3) + j * 2 ^ (i + 1) by
      rw [show i + 3 = i + 1 + 2 by omega, pow_add]; ring,
    show 4 * gb * 2 ^ (i + 1) = gb * 2 ^ (i + 3) by rw [show i + 3 = i + 1 + 2 by omega, pow_add]; ring]
  refine hatAt_add_block i gb _ (i + 3) (by omega) ?_
  calc j * 2 ^ (i + 1) < 4 * 2 ^ (i + 1) := Nat.mul_lt_mul_of_pos_right hj (by positivity)
    _ = 2 ^ (i + 3) := by rw [show i + 3 = i + 1 + 2 by omega, pow_add]; ring

/-- `Ŵ_c(3 · 2^(c + 1))`: `Ŵ_c(2^(c + 1)) + Ŵ_c(2^(c + 2))`. -/
theorem hat_three {c : Nat} (hc : c < 64) :
    hatAt c (3 * 2 ^ (c + 1)) = hatAt c (2 ^ (c + 1)) + hatAt c (2 ^ (c + 2)) := by
  rw [show 3 * 2 ^ (c + 1) = 1 * 2 ^ (c + 2) + 2 ^ (c + 1) by rw [pow_succ 2 (c + 1)]; ring,
    hatAt_add_block c 1 _ (c + 2) hc (Nat.pow_lt_pow_right (by decide) (by omega)), Nat.one_mul,
    add_comm]

/-- **The block's seven twiddles**, as `radix8` computes them from `t0`, `a`, `c`, `d`, `e0`, `e1`. -/
theorem tws_eq {a : OctArgs} (hN : a.N ≤ 63) (hL : a.layer + 2 < a.N) :
    a.tws = #[twiddleOf a.N a.layer a.gb, twiddleOf a.N (a.layer + 1) (2 * a.gb),
      twiddleOf a.N (a.layer + 1) (2 * a.gb) + hatAt (a.N - a.layer - 2) (2 ^ (a.N - a.layer - 2 + 1)),
      twiddleOf a.N (a.layer + 2) (4 * a.gb),
      twiddleOf a.N (a.layer + 2) (4 * a.gb) + hatAt (a.N - a.layer - 3) (2 ^ (a.N - a.layer - 3 + 1)),
      twiddleOf a.N (a.layer + 2) (4 * a.gb) + hatAt (a.N - a.layer - 3) (2 ^ (a.N - a.layer - 3 + 2)),
      twiddleOf a.N (a.layer + 2) (4 * a.gb) + hatAt (a.N - a.layer - 3) (2 ^ (a.N - a.layer - 3 + 1)) +
        hatAt (a.N - a.layer - 3) (2 ^ (a.N - a.layer - 3 + 2))] := by
  have e1 := tw_e (gb := a.gb) (j := 1) hN hL (by decide)
  have e2 := tw_e (gb := a.gb) (j := 2) hN hL (by decide)
  have e3 := tw_e (gb := a.gb) (j := 3) hN hL (by decide)
  rw [Nat.one_mul] at e1
  rw [show 2 * 2 ^ (a.N - a.layer - 3 + 1) = 2 ^ (a.N - a.layer - 3 + 2) by
    rw [show a.N - a.layer - 3 + 2 = a.N - a.layer - 3 + 1 + 1 by omega, pow_succ]; ring] at e2
  rw [hat_three (by omega), ← add_assoc] at e3
  simp only [OctArgs.tws, tw_d hN hL, e1, e2, e3]

/-- **`radix8`'s words of the table**: `d`, `e0`, `e1`'s lanes. -/
theorem words_eq [Host] {S : Nat} {a : OctArgs} {m0 : MachineData} (h : OctPre S a m0)
    {g : Nat → BitVec 64} (hW : WordG a m0 g) :
    g 50 = (hatAt (a.N - a.layer - 2) (2 ^ (a.N - a.layer - 2 + 1))).lane.toBitVec ∧
      g 51 = (hatAt (a.N - a.layer - 3) (2 ^ (a.N - a.layer - 3 + 1))).lane.toBitVec ∧
      g 52 = (hatAt (a.N - a.layer - 3) (2 ^ (a.N - a.layer - 3 + 2))).lane.toBitVec := by
  obtain ⟨hN, hL, -⟩ := pre_nums h
  obtain ⟨h50, h51, h52⟩ := hW
  exact ⟨h50.trans (evW_eq h (evals_get (i := a.N - a.layer - 2) (k := 1) (by omega) (by omega))),
    h51.trans (evW_eq h (evals_get (i := a.N - a.layer - 3) (k := 1) (by omega) (by omega))),
    h52.trans (evW_eq h (evals_get (i := a.N - a.layer - 3) (k := 2) (by omega) (by omega)))⟩

end

end ProverAsm.Commit.X64.RunLayers.Oct
