module

public import ProverAsm.Model.KeccakGkr.Clmul.Vector
import ProverAsm.Heavy
public meta import Spec.Prover.KeccakLayer

/-!
# χ's products on `ymm` registers

`kernels::products_clmul` (`kernels.rs:308`), the tier's `kernels::products`: for 32 packs at a
position, `ones·(a + c) + b·c`, four packs to a register, as carry-less products of the packs'
embeddings. `products` is its model. Its word `q` is the specification's χ product at pack `q`,
`chiProduct a b c = κ·a + (κ + b)·c` (`products_eq_chiProduct`), on embeddings, which are under
`2^24`.

The specification's `clmul 24 x y` is the full product when `x < 2^24` (`clmul_eq_toNat`), so both
sides are polynomial identities in `GF(2)[x]`.
-/

namespace ProverAsm.Model.KeccakGkr.Clmul

open Polynomial BinaryField ProverAsm.Field LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## The specification's product as Kraken's -/

/-- Bits of `x` past its width add nothing. -/
theorem clmul_add_of_lt {k x : ℕ} (y : ℕ) (hx : x < 2 ^ k) : ∀ m, clmul (k + m) x y = clmul k x y
  | 0 => rfl
  | m + 1 => by
    rw [← Nat.add_assoc, clmul_succ, clmul_add_of_lt y hx m,
      Nat.testBit_eq_false_of_lt (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp

/-- **`clmul k x y` is Kraken's product of the words `x` and `y`**, for `x` of `k ≤ 64` bits. -/
theorem clmul_eq_toNat {k x y : ℕ} (hk : k ≤ 64) (hx : x < 2 ^ k) (hy : y < 2 ^ 64) :
    clmul k x y = (BitVec.clmul (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)).toNat := by
  rw [toNat_clmul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by norm_num) hk)), Nat.mod_eq_of_lt hy,
    ← clmul_add_of_lt y hx (64 - k), show k + (64 - k) = 64 by omega]

/-- A 128-bit value of degree below `64` is its low word. -/
theorem toNat_lo_of_natDegree {p : BitVec 128} (h : (toPoly p).natDegree < 64) :
    (lo p).toNat = p.toNat := by
  have hp : (lo p).setWidth 128 = p :=
    eq_of_toPoly_eq (by rw [toPoly_setWidth _ _ (by omega), toPoly_lo_of_natDegree h])
  conv_rhs => rw [← hp]
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ((lo p).isLt.trans (by norm_num))]

/-! ## The model -/

/-- `RMFE.ones`, the embedding of sixteen ones, as the compiled constant. -/
def onesBits : ℕ := 0xB1B9B1

/-- The constant is `κ`. -/
theorem onesBits_eq : onesBits = kappaBits := by decide +kernel

/-- `Vector::store` (`vmovdqu`): `v` written over four words of `mem` from `p` on. -/
def Ymm.store (mem : ℕ → BitVec 64) (p : ℕ) (v : Ymm) : ℕ → BitVec 64 := fun i ↦
  if h : p ≤ i ∧ i < p + 4 then v ⟨i - p, by omega⟩ else mem i

/-- **`products_clmul`** (`kernels.rs:308`) on the packs `a`, `b`, `c`: four packs a register, the
even packs' products by `IMM = 0x00`, the odd ones' by `0x11`, interleaved back by `unpacklo`. -/
def products (a b c : ℕ → BitVec 32) : ℕ → BitVec 64 :=
  let ones := Ymm.splat (BitVec.ofNat 64 onesBits)
  (List.range 8).foldl (fun out t ↦
    let q := 4 * t
    let za := Ymm.loadPacks a q
    let zb := Ymm.loadPacks b q
    let zc := Ymm.loadPacks c q
    let linear := za.xor zc
    let even := (Ymm.clmul 0x00 zb zc).xor (Ymm.clmul 0x00 linear ones)
    let odd := (Ymm.clmul 0x11 zb zc).xor (Ymm.clmul 0x11 linear ones)
    Ymm.store out q (Ymm.unpacklo even odd)) fun _ ↦ 0#64

/-! ## Its words -/

/-- One pack's product: `b·c + (a + c)·ones`, its low word. -/
def productAt (a b c : BitVec 32) : BitVec 64 :=
  lo (BitVec.clmul (b.setWidth 64) (c.setWidth 64) ^^^
    BitVec.clmul ((a ^^^ c).setWidth 64) (BitVec.ofNat 64 onesBits))

theorem products_eq (a b c : ℕ → BitVec 32) {q : ℕ} (hq : q < 32) :
    products a b c q = productAt (a q) (b q) (c q) := by
  have step : ∀ n ≤ 8, ∀ q, ((List.range n).foldl (fun out t ↦
      let q := 4 * t
      let za := Ymm.loadPacks a q
      let zb := Ymm.loadPacks b q
      let zc := Ymm.loadPacks c q
      let linear := za.xor zc
      let even := (Ymm.clmul 0x00 zb zc).xor
        (Ymm.clmul 0x00 linear (Ymm.splat (BitVec.ofNat 64 onesBits)))
      let odd := (Ymm.clmul 0x11 zb zc).xor
        (Ymm.clmul 0x11 linear (Ymm.splat (BitVec.ofNat 64 onesBits)))
      Ymm.store out q (Ymm.unpacklo even odd)) fun _ ↦ 0#64) q =
      if q < 4 * n then productAt (a q) (b q) (c q) else 0#64 := by
    intro n hn
    induction n with
    | zero => intro q; simp
    | succ n ih =>
      intro q
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [Ymm.store]
      split_ifs with h1 h2 h2
      · have hs : q = 4 * n + (q - 4 * n) := by omega
        obtain ⟨s, hs4, hsq⟩ : ∃ s, s < 4 ∧ q = 4 * n + s := ⟨q - 4 * n, by omega, hs⟩
        subst hsq
        have : (⟨4 * n + s - 4 * n, by omega⟩ : Fin 4) = ⟨s, hs4⟩ := Fin.ext (by simp)
        rw [this]
        interval_cases s <;>
          simp [Ymm.unpacklo, Ymm.clmul_00, Ymm.clmul_11, Ymm.ofLanes, Ymm.loadPacks, Ymm.splat,
            productAt, lo_xor, BitVec.setWidth_xor]
      · omega
      · rw [ih (by omega)]; simp [show q < 4 * n by omega]
      · rw [ih (by omega)]; simp [show ¬ q < 4 * n by omega]
  rw [products, step 8 le_rfl q]; simp [hq]

/-- **A pack's product is the specification's χ product** of its embeddings. -/
theorem productAt_eq_chiProduct {a b c : BitVec 32} (ha : a.toNat < 2 ^ 24)
    (hb : b.toNat < 2 ^ 24) (hc : c.toNat < 2 ^ 24) :
    (productAt a b c).toNat = chiProduct a.toNat b.toNat c.toNat := by
  have hk : kappaBits < 2 ^ 24 := by rw [← onesBits_eq, onesBits]; norm_num
  have h24 : ∀ {x : BitVec 32}, x.toNat < 2 ^ 24 → (x.setWidth 64).toNat = x.toNat := fun {x} _ ↦ by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.isLt.trans (by norm_num))]
  have hkb : (kappaBits ^^^ b.toNat) < 2 ^ 24 := Nat.xor_lt_two_pow hk hb
  -- Both sides as one 128-bit value.
  set K : BitVec 64 := BitVec.ofNat 64 onesBits
  set A := a.setWidth 64
  set B := b.setWidth 64
  set C := c.setWidth 64
  have hK : K.toNat = kappaBits := by
    rw [BitVec.toNat_ofNat, onesBits_eq, Nat.mod_eq_of_lt (hk.trans (by norm_num))]
  have hspec : chiProduct a.toNat b.toNat c.toNat =
      (BitVec.clmul K A ^^^ BitVec.clmul (K ^^^ B) C).toNat := by
    have h64 : ∀ {x : ℕ} (y : ℕ), x < 2 ^ 24 → clmul 64 x y = clmul 24 x y := fun y hx ↦
      clmul_add_of_lt y hx 40
    rw [BitVec.toNat_xor, toNat_clmul, toNat_clmul, BitVec.toNat_xor, hK, h24 ha, h24 hb, h24 hc,
      h64 _ hk, h64 _ hkb, chiProduct]
  have hpoly : BitVec.clmul B C ^^^ BitVec.clmul ((a ^^^ c).setWidth 64) K =
      BitVec.clmul K A ^^^ BitVec.clmul (K ^^^ B) C :=
    eq_of_toPoly_eq (by
      simp only [toPoly_xor', toPoly_clmul, BitVec.setWidth_xor, A, C]
      ring)
  have hdeg : ∀ {x : BitVec 64}, x.toNat < 2 ^ 24 → (toPoly x).natDegree ≤ 23 :=
    fun {x} hx ↦ natDegree_toPoly_le_of_lt x hx
  rw [productAt, hpoly, hspec, toNat_lo_of_natDegree]
  rw [toPoly_xor', toPoly_clmul, toPoly_clmul]
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · refine natDegree_mul_le.trans_lt ?_
    have := hdeg (x := K) (by rw [hK]; exact hk)
    have := hdeg (x := A) (by rw [h24 ha]; exact ha)
    omega
  · refine natDegree_mul_le.trans_lt ?_
    have := hdeg (x := K ^^^ B) (by rw [BitVec.toNat_xor, hK, h24 hb]; exact hkb)
    have := hdeg (x := C) (by rw [h24 hc]; exact hc)
    omega

/-- **`products_clmul` computes χ's product** at each of the 32 packs, on embeddings. -/
theorem products_eq_chiProduct (a b c : ℕ → BitVec 32) {q : ℕ} (hq : q < 32)
    (ha : (a q).toNat < 2 ^ 24) (hb : (b q).toNat < 2 ^ 24) (hc : (c q).toNat < 2 ^ 24) :
    (products a b c q).toNat = chiProduct (a q).toNat (b q).toNat (c q).toNat := by
  rw [products_eq a b c hq, productAt_eq_chiProduct ha hb hc]

/-- The byte tables of the embedding hold values under `2^24`. -/
theorem embedTables_lt : ∀ b < 256, embedLow.getD b 0 < 2 ^ 24 ∧ embedHigh.getD b 0 < 2 ^ 24 := by
  heavy_decide

/-- **An embedded mask is under `2^24`.** -/
theorem embedMask_lt (m : ℕ) : embedMask m < 2 ^ 24 :=
  Nat.xor_lt_two_pow (embedTables_lt _ (Nat.mod_lt _ (by norm_num))).1
    (embedTables_lt _ (Nat.mod_lt _ (by norm_num))).2

/-- **`products_clmul` on embedded masks** (`kernels::embed`'s packs): word `q` is χ's product of
the masks `ma q`, `mb q`, `mc q`. -/
theorem products_embed (ma mb mc : ℕ → ℕ) {q : ℕ} (hq : q < 32) :
    (products (fun q ↦ BitVec.ofNat 32 (embedMask (ma q))) (fun q ↦ BitVec.ofNat 32 (embedMask (mb q)))
      (fun q ↦ BitVec.ofNat 32 (embedMask (mc q))) q).toNat =
      chiProduct (embedMask (ma q)) (embedMask (mb q)) (embedMask (mc q)) := by
  have h : ∀ m, (BitVec.ofNat 32 (embedMask m)).toNat = embedMask m := fun m ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((embedMask_lt m).trans (by norm_num))]
  rw [products_eq_chiProduct _ _ _ hq (by rw [h]; exact embedMask_lt _)
    (by rw [h]; exact embedMask_lt _) (by rw [h]; exact embedMask_lt _), h, h, h]

end

end ProverAsm.Model.KeccakGkr.Clmul
