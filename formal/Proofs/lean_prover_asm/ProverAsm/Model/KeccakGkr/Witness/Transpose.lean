module

public import ProverAsm.Lanes.Basic
public import ProverAsm.Model.KeccakGkr.Witness.Basic
import ProverAsm.Heavy

/-!
# The pinned tier's bit transpose

The `x86v3clmul` tier (AVX2, no AVX-512) compiles `witness::transpose64` to `witness::avx2::transpose64`
(`crates/prover/keccak_gkr/src/witness.rs:597`): rows `i + 16 l` in qword `l` of register `i`, the
portable form's swaps for `j = 8, 4, 2, 1` across registers (`swap!`), those for `32` and `16` within each
register (`vpermd` by `halves`, then `vpshufb` by `fields`), and the rows stored back. Here, on Kraken's
vector operations on 256-bit values:

* `transpose4`, `set1`, `swap`, `swapStage`, `permd`, `fix`, `loadStage`, `storeStage`, `kernel`: the
  kernel, as the Rust writes it;
* each stage moves bits: a bit of its result is a bit of its input (`bitAt_loadStage`,
  `bitAt_swapStage`, `bitAt_fix`, `storeStage_eq`), at a position its source map gives;
* `kernel_eq`: **the kernel is the reference `transpose64`**, the composed source map being the
  transpose (`chain_ok`, a finite check).
-/

namespace ProverAsm.Model.KeccakGkr.Witness.Avx2

open ProverAsm.Lanes ProverAsm.Model.KeccakGkr.Witness

@[expose] public section

/-- A `ymm` register. -/
abbrev Reg := BitVec 256

/-! ## The kernel, as in the Rust -/

/-- `_mm256_set1_epi64x(x)`. -/
def set1 (x : BitVec 64) : Reg := BitVec.ofLanes .W256 .W64 (fun _ ↦ x) (by decide)

/-- `transpose4` (`witness.rs:580`): a 4 by 4 transpose of qwords, by `vpunpck{l,h}qdq` and
`vperm2i128`. -/
def transpose4 (v : Nat → Reg) : Nat → Reg :=
  let ab0 := BitVec.unpack .W64 false (v 0) (v 1) (by decide)
  let ab1 := BitVec.unpack .W64 true (v 0) (v 1) (by decide)
  let cd0 := BitVec.unpack .W64 false (v 2) (v 3) (by decide)
  let cd1 := BitVec.unpack .W64 true (v 2) (v 3) (by decide)
  fun k ↦
    if k = 0 then BitVec.permute2Halves ab0 cd0 0x20#8
    else if k = 1 then BitVec.permute2Halves ab1 cd1 0x20#8
    else if k = 2 then BitVec.permute2Halves ab0 cd0 0x31#8
    else BitVec.permute2Halves ab1 cd1 0x31#8

/-- One `swap!(j, mask)` on the registers `x = r[i]`, `y = r[i + j]`: `t = (x >> j ^ y) & mask`,
then `r[i + j] ^= t`, `r[i] ^= t << j`, per qword. -/
def swap (j : Nat) (mask : BitVec 64) (x y : Reg) : Reg × Reg :=
  let t := (x.mapLanes .W64 (· >>> j) (by decide) ^^^ y) &&& set1 mask
  (x ^^^ t.mapLanes .W64 (· <<< j) (by decide), y ^^^ t)

/-- `swap!(j, mask)`: the swap on registers `i` and `i + j`, for each `i < 16` with `i & j == 0`. -/
def swapStage (j : Nat) (mask : BitVec 64) (r : Nat → Reg) : Nat → Reg :=
  ((List.range 16).filter (fun i ↦ i &&& j == 0)).foldl (fun r i ↦
    upd (upd r (i + j) (swap j mask (r i) (r (i + j))).2) i (swap j mask (r i) (r (i + j))).1) r

/-- `_mm256_setr_epi32` of a list. -/
def setr32 (l : List Nat) : Reg := BitVec.ofLanes .W256 .W32 (fun i ↦ BitVec.ofNat 32 (l.getD i 0)) (by decide)

/-- `_mm256_broadcastsi128_si256(_mm_setr_epi8(..))` of a list of 16 bytes. -/
def bcast8 (l : List Nat) : Reg :=
  BitVec.ofLanes .W256 .W8 (fun i ↦ BitVec.ofNat 8 (l.getD (i.val % 16) 0)) (by decide)

/-- `vpermd`, Kraken's semantics: dword `i` of `data` at the index dword `i` of `idx`. -/
def permd (data idx : Reg) : Reg :=
  BitVec.ofLanes .W256 .W32 (fun i ↦ data.lane 32 ((idx.lane 32 i).toNat % 8)) (by decide)

def halvesL : List Nat := [0, 4, 2, 6, 1, 5, 3, 7]

def fieldsL : List Nat := [0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15]

/-- The swaps for `j = 32` and `16` within a register: `vpermd` by `halves`, then `vpshufb` by
`fields`. -/
def fix (x : Reg) : Reg := BitVec.shuffleBytes (permd x (setr32 halvesL)) (bcast8 fieldsL)

/-- The loads: rows `4m + 16l ..` into register `l` of batch `m`, transposed into `r[4m ..]`. -/
def loadStage (a : Nat → BitVec 64) : Nat → Reg :=
  (List.range 4).foldl (fun r m ↦
    (List.range 4).foldl (fun r k ↦
      upd r (4 * m + k) (transpose4 (fun l ↦
        BitVec.ofLanes .W256 .W64 (fun q ↦ a (4 * m + 16 * l + q.val)) (by decide)) k)) r)
    (fun _ ↦ 0)

/-- The stores: `r[4m ..]` transposed, register `l` into rows `4m + 16l ..`. -/
def storeStage (r : Nat → Reg) (a : Nat → BitVec 64) : Nat → BitVec 64 :=
  (List.range 4).foldl (fun a m ↦ (List.range 4).foldl (fun a l ↦ (List.range 4).foldl (fun a q ↦
    upd a (4 * m + 16 * l + q) ((transpose4 (fun k ↦ r (4 * m + k)) l).lane 64 q)) a) a) a

/-- **`avx2::transpose64`** on the rows `a`. -/
def kernel (a : Nat → BitVec 64) : Nat → BitVec 64 :=
  let r := loadStage a
  let r := swapStage 8 0x00ff00ff00ff00ff#64 r
  let r := swapStage 4 0x0f0f0f0f0f0f0f0f#64 r
  let r := swapStage 2 0x3333333333333333#64 r
  let r := swapStage 1 0x5555555555555555#64 r
  storeStage (fun i ↦ fix (r i)) a

/-! ## Lanes -/

theorem lane64_ofLanes (f : Fin 4 → BitVec 64) (h) {i : Nat} (hi : i < 4) :
    (BitVec.ofLanes .W256 .W64 f h).lane 64 i = f ⟨i, hi⟩ :=
  lane_ofLanes .W256 .W64 f h i hi

theorem lane128_ofLanes (f : Fin 2 → BitVec 128) (h) {i : Nat} (hi : i < 2) :
    (BitVec.ofLanes .W256 .W128 f h).lane 128 i = f ⟨i, hi⟩ :=
  lane_ofLanes .W256 .W128 f h i hi

theorem lane_and {w : Nat} (a b : BitVec w) (c i : Nat) :
    (a &&& b).lane c i = a.lane c i &&& b.lane c i :=
  BitVec.extractLsb'_and

theorem lane64_mapLanes (f : BitVec 64 → BitVec 64) (a : Reg) (h) {i : Nat} (hi : i < 4) :
    (a.mapLanes .W64 f h).lane 64 i = f (a.lane 64 i) :=
  lane_mapLanes .W64 f a h i hi

theorem permute2Halves_lanes (a b : Reg) :
    (BitVec.permute2Halves a b 0x20#8).lane 128 0 = a.lane 128 0 ∧
    (BitVec.permute2Halves a b 0x20#8).lane 128 1 = b.lane 128 0 ∧
    (BitVec.permute2Halves a b 0x31#8).lane 128 0 = a.lane 128 1 ∧
    (BitVec.permute2Halves a b 0x31#8).lane 128 1 = b.lane 128 1 := by
  simp only [BitVec.permute2Halves, BitVec.ofBitVec128x2, BitVec.toBitVec128x2, Lanes.toBitVec,
    BitVec.toLanes]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [lane128_ofLanes _ _ (by decide)] <;>
    simp [Lanes.get, Tuple.get, Lanes.ofFn, Tuple.ofFn] <;> rfl

theorem lane64_of_128 (x : Reg) (q : Nat) :
    x.lane 64 q = (x.lane 128 (q / 2)).lane 64 (q % 2) := by
  rw [lane_lane_128 _ _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]

/-- Qword `q` of `vperm2i128 $0x20`: the low halves of `a`, then of `b`. -/
theorem lane_permute20 (a b : Reg) {q : Nat} (hq : q < 4) :
    (BitVec.permute2Halves a b 0x20#8).lane 64 q = if q < 2 then a.lane 64 q else b.lane 64 (q - 2) := by
  obtain ⟨h0, h1, -, -⟩ := permute2Halves_lanes a b
  rw [lane64_of_128 (BitVec.permute2Halves a b 0x20#8) q]
  split
  · rename_i h
    rw [show q / 2 = 0 by omega, h0, lane_lane_128 _ _ _ (Nat.mod_lt _ (by decide))]
    congr 1; omega
  · rename_i h
    rw [show q / 2 = 1 by omega, h1, lane_lane_128 _ _ _ (Nat.mod_lt _ (by decide))]
    congr 1; omega

/-- Qword `q` of `vperm2i128 $0x31`: the high halves of `a`, then of `b`. -/
theorem lane_permute31 (a b : Reg) {q : Nat} (hq : q < 4) :
    (BitVec.permute2Halves a b 0x31#8).lane 64 q = if q < 2 then a.lane 64 (q + 2) else b.lane 64 q := by
  obtain ⟨-, -, h0, h1⟩ := permute2Halves_lanes a b
  rw [lane64_of_128 (BitVec.permute2Halves a b 0x31#8) q]
  split
  · rename_i h
    rw [show q / 2 = 0 by omega, h0, lane_lane_128 _ _ _ (Nat.mod_lt _ (by decide))]
    congr 1; omega
  · rename_i h
    rw [show q / 2 = 1 by omega, h1, lane_lane_128 _ _ _ (Nat.mod_lt _ (by decide))]
    congr 1; omega

theorem lane_unpack64 (high : Bool) (a b : Reg) {i : Nat} (hi : i < 4) :
    (BitVec.unpack .W64 high a b (by decide)).lane 64 i =
      (if i % 2 = 0 then a else b).lane 64 (2 * (i / 2) + if high then 1 else 0) :=
  lane_unpack (w := .W256) high a b (by decide) i hi

/-- **`transpose4` transposes**: qword `l` of output `k` is qword `k` of input `l`. -/
theorem lane_transpose4 (v : Nat → Reg) {k l : Nat} (hk : k < 4) (hl : l < 4) :
    (transpose4 v k).lane 64 l = (v l).lane 64 k := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have hl' : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl <;> rcases hl' with rfl | rfl | rfl | rfl <;>
    simp [transpose4, lane_permute20, lane_permute31, lane_unpack64]

/-! ## The loads and the stores -/

/-- After the loads, qword `l` of register `i` is row `i + 16 l`. -/
theorem lane_loadStage (a : Nat → BitVec 64) {i l : Nat} (hi : i < 16) (hl : l < 4) :
    (loadStage a i).lane 64 l = a (i + 16 * l) := by
  have hW : Writes (fun p ↦ ∃ m < 4, ∃ k < 4, p = 4 * m + k)
      (fun p ↦ transpose4 (fun l ↦ BitVec.ofLanes .W256 .W64
        (fun q ↦ a (4 * (p / 4) + 16 * l + q.val)) (by decide)) (p % 4))
      (fun r ↦ (List.range 4).foldl (fun r m ↦ (List.range 4).foldl (fun r k ↦
        upd r (4 * m + k) (transpose4 (fun l ↦
          BitVec.ofLanes .W256 .W64 (fun q ↦ a (4 * m + 16 * l + q.val)) (by decide)) k)) r) r) :=
    Writes.range _ _ 4 fun m _ ↦ writes_range_upd 4 _ _ fun k hk ↦ by
      rw [show (4 * m + k) / 4 = m by omega, show (4 * m + k) % 4 = k by omega]
  rw [loadStage, hW.hit _ ⟨i / 4, by omega, i % 4, by omega, by omega⟩,
    lane_transpose4 _ (Nat.mod_lt _ (by decide)) hl, lane64_ofLanes _ _ (Nat.mod_lt _ (by decide))]
  congr 1
  dsimp only
  omega

/-- After the stores, row `x` is qword `x / 16` of register `x mod 16`. -/
theorem storeStage_eq (r : Nat → Reg) (a : Nat → BitVec 64) {x : Nat} (hx : x < 64) :
    storeStage r a x = (r (x % 16)).lane 64 (x / 16) := by
  have hW : Writes (fun p ↦ ∃ m < 4, ∃ l < 4, ∃ q < 4, p = 4 * m + 16 * l + q)
      (fun p ↦ (transpose4 (fun k ↦ r (4 * (p % 16 / 4) + k)) (p / 16)).lane 64 (p % 4))
      (fun a ↦ (List.range 4).foldl (fun a m ↦ (List.range 4).foldl (fun a l ↦
        (List.range 4).foldl (fun a q ↦ upd a (4 * m + 16 * l + q)
          ((transpose4 (fun k ↦ r (4 * m + k)) l).lane 64 q)) a) a) a) :=
    Writes.range _ _ 4 fun m _ ↦ (Writes.range _ _ 4 fun l _ ↦ writes_range_upd 4 _ _ fun q hq ↦ by
      rw [show (4 * m + 16 * l + q) % 16 / 4 = m by omega, show (4 * m + 16 * l + q) / 16 = l by omega,
        show (4 * m + 16 * l + q) % 4 = q by omega]).congr fun p ↦ Iff.rfl
  rw [storeStage, hW.hit _ ⟨x % 16 / 4, by omega, x / 16, by omega, x % 4, by omega, by omega⟩,
    lane_transpose4 _ (by omega) (Nat.mod_lt _ (by decide))]
  congr 2; omega

/-! ## The swaps -/

/-- The loop of `swap!` over disjoint pairs `(i, i + j)`: each register is its pair's swap. -/
theorem foldPairs {α : Type} (f : α → α → α × α) {j : Nat} (hj : 0 < j) :
    ∀ (l : List Nat) (r : Nat → α), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a ≠ b + j) → ∀ k,
      l.foldl (fun r i ↦ upd (upd r (i + j) (f (r i) (r (i + j))).2) i (f (r i) (r (i + j))).1) r k =
        if k ∈ l then (f (r k) (r (k + j))).1
        else if j ≤ k ∧ k - j ∈ l then (f (r (k - j)) (r k)).2 else r k
  | [], r, _, _, k => by simp
  | i :: l, r, hnd, hsep, k => by
    have hi : i ∉ l := (List.nodup_cons.1 hnd).1
    have hsep' : ∀ a ∈ l, ∀ b ∈ l, a ≠ b + j := fun a ha b hb ↦
      hsep a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have hsi : ∀ b ∈ l, i ≠ b + j := fun b hb ↦ hsep i List.mem_cons_self b (List.mem_cons_of_mem _ hb)
    have hsb : ∀ a ∈ l, a ≠ i + j := fun a ha ↦ hsep a (List.mem_cons_of_mem _ ha) i List.mem_cons_self
    rw [List.foldl_cons, foldPairs f hj l _ (List.nodup_cons.1 hnd).2 hsep' k]
    have other : ∀ p, p ≠ i → p ≠ i + j →
        upd (upd r (i + j) (f (r i) (r (i + j))).2) i (f (r i) (r (i + j))).1 p = r p :=
      fun p h1 h2 ↦ by simp [upd, h1, h2]
    have at_i : upd (upd r (i + j) (f (r i) (r (i + j))).2) i (f (r i) (r (i + j))).1 i =
        (f (r i) (r (i + j))).1 := by simp [upd]
    have at_ij : upd (upd r (i + j) (f (r i) (r (i + j))).2) i (f (r i) (r (i + j))).1 (i + j) =
        (f (r i) (r (i + j))).2 := by
      show (if i + j = i then _ else if i + j = i + j then _ else _) = _
      rw [ite_eq_right (show ¬ (i + j = i) by omega), ite_eq_left rfl]
    generalize upd (upd r (i + j) (f (r i) (r (i + j))).2) i (f (r i) (r (i + j))).1 = r' at other at_i at_ij
    by_cases h1 : k ∈ l
    · have hki : k ≠ i := fun h ↦ hi (h ▸ h1)
      rw [ite_eq_left h1, ite_eq_left (List.mem_cons_of_mem _ h1), other k hki (hsb k h1),
        other (k + j) (fun h ↦ hsi k h1 h.symm) (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : j ≤ k ∧ k - j ∈ l
      · have hk1 : k - j ≠ i := fun h ↦ hi (h ▸ h2.2)
        have hki : k ≠ i := fun h ↦ hsi (k - j) h2.2 (by omega)
        have hkm : k ∉ i :: l := by simp [hki, h1]
        rw [ite_eq_left h2, ite_eq_right hkm, ite_eq_left ⟨h2.1, List.mem_cons_of_mem _ h2.2⟩,
          other (k - j) hk1 (hsb _ h2.2), other k hki (by omega)]
      · rw [ite_eq_right h2]
        by_cases hk : k = i
        · subst hk; rw [ite_eq_left List.mem_cons_self, at_i]
        · by_cases hk2 : k = i + j
          · subst hk2
            have hkm : i + j ∉ i :: l := by
              rw [List.mem_cons, not_or]; exact ⟨by omega, h1⟩
            rw [ite_eq_right hkm, ite_eq_left ⟨by omega, by simp⟩, at_ij, Nat.add_sub_cancel]
          · have hkm : k ∉ i :: l := by simp [hk, h1]
            have h3 : ¬ (j ≤ k ∧ k - j ∈ i :: l) := by
              rintro ⟨hjk, hm⟩
              rcases List.mem_cons.1 hm with h | h
              · exact hk2 (by omega)
              · exact h2 ⟨hjk, h⟩
            rw [ite_eq_right hkm, ite_eq_right h3, other k hk hk2]

/-- **`swap!(j, ..)` on register `i`**: the lower register of its pair gets the pair's first
output, the upper one the second. -/
theorem swapStage_at {j : Nat} (hj : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 8) (m : BitVec 64)
    (r : Nat → Reg) {i : Nat} (hi : i < 16) :
    swapStage j m r i = if i &&& j = 0 then (swap j m (r i) (r (i + j))).1
      else (swap j m (r (i - j)) (r i)).2 := by
  have hj0 : 0 < j := by omega
  have hL : ∀ k < 16, (k ∈ (List.range 16).filter (fun i ↦ i &&& j == 0) ↔ k &&& j = 0) ∧
      (k &&& j ≠ 0 → j ≤ k ∧ k - j ∈ (List.range 16).filter (fun i ↦ i &&& j == 0)) := by
    rcases hj with rfl | rfl | rfl | rfl <;> decide
  have hsep : ∀ a ∈ (List.range 16).filter (fun i ↦ i &&& j == 0),
      ∀ b ∈ (List.range 16).filter (fun i ↦ i &&& j == 0), a ≠ b + j := by
    rcases hj with rfl | rfl | rfl | rfl <;> decide
  rw [swapStage, foldPairs (fun x y ↦ swap j m x y) hj0 _ r (List.nodup_range.filter _) hsep i]
  by_cases h : i &&& j = 0
  · rw [ite_eq_left ((hL i hi).1.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h ((hL i hi).1.1 h')), ite_eq_left ((hL i hi).2 h), ite_eq_right h]

/-- `swap!`'s qword: `t = (x >> j ^ y) & mask`. -/
def swap64 (j : Nat) (mask x y : BitVec 64) : BitVec 64 × BitVec 64 :=
  let t := ((x >>> j) ^^^ y) &&& mask
  (x ^^^ (t <<< j), y ^^^ t)

theorem lane_swap (j : Nat) (m : BitVec 64) (x y : Reg) {l : Nat} (hl : l < 4) :
    (swap j m x y).1.lane 64 l = (swap64 j m (x.lane 64 l) (y.lane 64 l)).1 ∧
    (swap j m x y).2.lane 64 l = (swap64 j m (x.lane 64 l) (y.lane 64 l)).2 := by
  have hs : (set1 m).lane 64 l = m := lane64_ofLanes _ _ hl
  refine ⟨?_, ?_⟩ <;>
    simp only [swap, swap64, lane_xor, lane64_mapLanes _ _ _ hl, lane_and, hs]

theorem swap64_fst_bit (j : Nat) (m x y : BitVec 64) {c : Nat} (hc : c < 64) :
    (swap64 j m x y).1.getLsbD c = if j ≤ c ∧ m.getLsbD (c - j) = true then y.getLsbD (c - j)
      else x.getLsbD c := by
  simp only [swap64, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, hc, decide_true, Bool.true_and]
  by_cases hjc : j ≤ c
  · rw [show j + (c - j) = c by omega]
    cases hm : m.getLsbD (c - j) <;> cases x.getLsbD c <;> cases y.getLsbD (c - j) <;>
      simp [hjc, show ¬ c < j by omega]
  · simp [hjc, show c < j by omega]

theorem swap64_snd_bit (j : Nat) (m x y : BitVec 64) (c : Nat) :
    (swap64 j m x y).2.getLsbD c = if m.getLsbD c = true then x.getLsbD (j + c) else y.getLsbD c := by
  simp only [swap64, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  cases hm : m.getLsbD c <;> cases x.getLsbD (j + c) <;> cases y.getLsbD c <;> simp

/-! ## Positions -/

/-- A bit of the registers: register `i`, qword `l`, bit `c`. -/
abbrev Pos := Nat × Nat × Nat

def bitAt (r : Nat → Reg) (q : Pos) : Bool := (r q.1).getLsbD (64 * q.2.1 + q.2.2)

def InRange (q : Pos) : Prop := q.1 < 16 ∧ q.2.1 < 4 ∧ q.2.2 < 64

instance (q : Pos) : Decidable (InRange q) := inferInstanceAs (Decidable (_ ∧ _))

theorem bitAt_lane (r : Nat → Reg) {i l c : Nat} (hc : c < 64) :
    bitAt r (i, l, c) = ((r i).lane 64 l).getLsbD c := by
  rw [bitAt, getLsbD_lane, decide_eq_true hc, Bool.true_and]

theorem storeStage_bit (r : Nat → Reg) (a : Nat → BitVec 64) {x c : Nat} (hx : x < 64) (hc : c < 64) :
    (storeStage r a x).getLsbD c = bitAt r (x % 16, x / 16, c) := by
  rw [storeStage_eq r a hx, bitAt_lane _ hc]

/-- Where `swap!(j, mask)` takes the bit at `q` from. -/
def srcSwap (j : Nat) (m : BitVec 64) (q : Pos) : Pos :=
  let (i, l, c) := q
  if i &&& j = 0 then (if j ≤ c ∧ m.getLsbD (c - j) = true then (i + j, l, c - j) else (i, l, c))
  else (if m.getLsbD c = true then (i - j, l, c + j) else (i, l, c))

/-- **`swap!(j, mask)` moves bits**, for a mask whose bits stay inside a qword when shifted. -/
theorem bitAt_swapStage {j : Nat} (hj : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 8) (m : BitVec 64)
    (hm : ∀ c < 64, m.getLsbD c = true → c + j < 64) (r : Nat → Reg) {q : Pos} (hq : InRange q) :
    bitAt (swapStage j m r) q = bitAt r (srcSwap j m q) := by
  obtain ⟨i, l, c⟩ := q
  obtain ⟨hi, hl, hc⟩ : i < 16 ∧ l < 4 ∧ c < 64 := hq
  rw [bitAt_lane _ hc, swapStage_at hj m r hi, srcSwap]
  by_cases hij : i &&& j = 0
  · rw [ite_eq_left hij, ite_eq_left hij, (lane_swap j m _ _ hl).1, swap64_fst_bit _ _ _ _ hc]
    split
    · rename_i h; rw [bitAt_lane _ (by omega)]
    · rw [bitAt_lane _ hc]
  · rw [ite_eq_right hij, ite_eq_right hij, (lane_swap j m _ _ hl).2, swap64_snd_bit]
    split
    · rename_i h
      rw [bitAt_lane _ (hm c hc h), Nat.add_comm]
    · rw [bitAt_lane _ hc]

/-! ## Within a register -/

/-- Where `fix` takes the bit at position `p` of a register from. -/
def srcFix (p : Nat) : Nat :=
  let p1 := 8 * (16 * (p / 8 / 16) + fieldsL.getD (p / 8 % 16) 0) + p % 8
  32 * halvesL.getD (p1 / 32) 0 + p1 % 32

theorem fields_lane {b : Nat} (hb : b < 32) :
    ((bcast8 fieldsL).lane 8 b).msb = false ∧
      ((bcast8 fieldsL).lane 8 b).toNat % 16 = fieldsL.getD (b % 16) 0 := by
  rw [bcast8, lane_ofLanes .W256 .W8 _ _ b hb]
  have : ∀ t < 16, (BitVec.ofNat 8 (fieldsL.getD t 0)).msb = false ∧
      (BitVec.ofNat 8 (fieldsL.getD t 0)).toNat % 16 = fieldsL.getD t 0 := by decide
  exact this _ (Nat.mod_lt _ (by decide))

theorem halves_lane {d : Nat} (hd : d < 8) :
    ((setr32 halvesL).lane 32 d).toNat % 8 = halvesL.getD d 0 := by
  rw [setr32, lane_ofLanes .W256 .W32 _ _ d hd]
  have : ∀ t < 8, (BitVec.ofNat 32 (halvesL.getD t 0)).toNat % 8 = halvesL.getD t 0 := by decide
  exact this _ hd

theorem getLsbD_permd (x : Reg) {p : Nat} (hp : p < 256) :
    (permd x (setr32 halvesL)).getLsbD p = x.getLsbD (32 * halvesL.getD (p / 32) 0 + p % 32) := by
  rw [permd, getLsbD_ofLanes _ _ hp]
  simp only [LaneWidth.bits]
  rw [halves_lane (by omega), getLsbD_lane, decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and]

theorem getLsbD_fix (x : Reg) {p : Nat} (hp : p < 256) : (fix x).getLsbD p = x.getLsbD (srcFix p) := by
  rw [fix, BitVec.shuffleBytes, getLsbD_ofLanes _ _ hp]
  simp only [LaneWidth.bits]
  obtain ⟨h1, h2⟩ := fields_lane (b := p / 8) (by omega)
  rw [h1, h2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [getLsbD_lane, decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
    getLsbD_permd _ (by
      have : fieldsL.getD (p / 8 % 16) 0 < 16 := by
        have : ∀ t < 16, fieldsL.getD t 0 < 16 := by decide
        exact this _ (Nat.mod_lt _ (by decide))
      omega)]
  rfl

/-- **`fix` moves bits within each register.** -/
theorem bitAt_fix (r : Nat → Reg) {q : Pos} (hq : InRange q) :
    bitAt (fun i ↦ fix (r i)) q =
      bitAt r (q.1, srcFix (64 * q.2.1 + q.2.2) / 64, srcFix (64 * q.2.1 + q.2.2) % 64) := by
  obtain ⟨i, l, c⟩ := q
  obtain ⟨-, hl, hc⟩ : i < 16 ∧ l < 4 ∧ c < 64 := hq
  simp only [bitAt]
  rw [getLsbD_fix _ (by omega), Nat.div_add_mod]

/-! ## The kernel -/

/-- The kernel's source of output bit `c` of row `x`, stage by stage, back to the input. -/
def chain (x c : Nat) : List Pos :=
  let q6 : Pos := (x % 16, x / 16, c)
  let q5 : Pos := (q6.1, srcFix (64 * q6.2.1 + q6.2.2) / 64, srcFix (64 * q6.2.1 + q6.2.2) % 64)
  let q4 := srcSwap 1 0x5555555555555555#64 q5
  let q3 := srcSwap 2 0x3333333333333333#64 q4
  let q2 := srcSwap 4 0x0f0f0f0f0f0f0f0f#64 q3
  let q1 := srcSwap 8 0x00ff00ff00ff00ff#64 q2
  [q5, q4, q3, q2, q1]

/-- **The composed source map is the transpose**, every stage's position in range: output bit `c`
of row `x` is bit `x` of row `c`. -/
theorem chain_ok : ∀ x < 64, ∀ c < 64, (∀ q ∈ chain x c, InRange q) ∧
    ((chain x c).getD 4 (0, 0, 0)).1 + 16 * ((chain x c).getD 4 (0, 0, 0)).2.1 = c ∧
    ((chain x c).getD 4 (0, 0, 0)).2.2 = x := by
  heavy_decide

theorem masks_ok :
    (∀ c < 64, (0x5555555555555555#64).getLsbD c = true → c + 1 < 64) ∧
    (∀ c < 64, (0x3333333333333333#64).getLsbD c = true → c + 2 < 64) ∧
    (∀ c < 64, (0x0f0f0f0f0f0f0f0f#64).getLsbD c = true → c + 4 < 64) ∧
    (∀ c < 64, (0x00ff00ff00ff00ff#64).getLsbD c = true → c + 8 < 64) := by
  decide

/-- **The pinned tier's `transpose64` is the reference**: row `x` of the kernel's output is row
`x` of `transpose64`. -/
theorem kernel_eq (a : Nat → UInt64) {x : Nat} (hx : x < 64) :
    kernel (fun r ↦ (a r).toBitVec) x = (transpose64 a x).toBitVec := by
  obtain ⟨m1, m2, m4, m8⟩ := masks_ok
  apply BitVec.eq_of_getLsbD_eq
  intro c hc
  obtain ⟨hr, h1, h2⟩ := chain_ok x hx c hc
  simp only [chain, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hr
  simp only [chain, List.getD_cons_succ, List.getD_cons_zero] at h1 h2
  obtain ⟨r5, r4, r3, r2, r1⟩ := hr
  rw [show (transpose64 a x).toBitVec.getLsbD c = (a c).toBitVec.getLsbD x from
    bit_transpose64 a x hc]
  simp only [kernel]
  rw [storeStage_bit _ _ hx hc,
    bitAt_fix _ (show InRange (x % 16, x / 16, c) from
      ⟨show x % 16 < 16 by omega, show x / 16 < 4 by omega, hc⟩),
    bitAt_swapStage (by decide) _ m1 _ r5, bitAt_swapStage (by decide) _ m2 _ r4,
    bitAt_swapStage (by decide) _ m4 _ r3, bitAt_swapStage (by decide) _ m8 _ r2]
  generalize hq : srcSwap 8 0x00ff00ff00ff00ff#64 (srcSwap 4 0x0f0f0f0f0f0f0f0f#64
    (srcSwap 2 0x3333333333333333#64 (srcSwap 1 0x5555555555555555#64
      (x % 16, srcFix (64 * (x / 16) + c) / 64, srcFix (64 * (x / 16) + c) % 64)))) = q at r1 h1 h2
  obtain ⟨i, l, c'⟩ := q
  obtain ⟨hi, hl, hc'⟩ := r1
  dsimp only at h1 h2
  rw [bitAt_lane _ hc', lane_loadStage _ hi hl, h1, h2]

end

end ProverAsm.Model.KeccakGkr.Witness.Avx2
