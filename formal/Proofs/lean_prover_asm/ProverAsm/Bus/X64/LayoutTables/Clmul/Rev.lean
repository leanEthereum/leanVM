module

public import Elf.X64.Sym.Lanes
public import Elf.X64.Sym.LinSound

/-!
# `clmul`'s bit reversal

`clmul` reverses the bits of both operands in one `xmm` register (directives 75 to 85): the bytes of
each word reversed by a `vpshufb` with the constant `.LCPI1155_0`, then each byte's low nibble looked up
in `.LCPI1155_2` (its reversal in the high nibble) and its high nibble in `.LCPI1155_3` (its reversal in
the low nibble), both by `vpshufb` with the nibbles as the mask, and the two ored. The executor's lanes
for it are `revL a b` (`a`, `b` the words), whose lanes are `a` and `b` reversed (`eval_revL`): each
byte's reversal is the two lookups (`rev_byte`, all 256 bytes), placed at the byte the swap moved it to.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clmul

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The low nibble of each byte. -/
def nib : Nat := 0x0f0f0f0f0f0f0f0f

/-- `.LCPI1155_0`'s lanes: the bytes of each word reversed. -/
def swapMask : List Nat := [0x0001020304050607, 0x08090a0b0c0d0e0f]

/-- `.LCPI1155_2`'s lanes: a nibble's reversal, in the high nibble. -/
def tblHi : List Sym := [.lit 0xe060a020c0408000, .lit 0xf070b030d0509010]

/-- `.LCPI1155_3`'s lanes: a nibble's reversal, in the low nibble. -/
def tblLo : List Sym := [.lit 0x0e060a020c040800, .lit 0x0f070b030d050901]

/-- The words `a`, `b` with their bytes reversed. -/
def swapL (a b : Sym) : List Sym := mkLanes 2 (shufLane [a, b] swapMask)

/-- Their low nibbles. -/
def loL (a b : Sym) : List Sym := zipL 2 (mkBin .and .W64) (swapL a b) [.lit nib, .lit nib]

/-- Their high nibbles, by `vpsrlw` by 4 (each word shifted, masked to its word) and the mask. -/
def hiL (a b : Sym) : List Sym :=
  zipL 2 (mkBin .and .W64)
    (mapL 2 (fun x => mkBin .and .W64 (mkBin .shr .W64 x (.lit 4)) (.lit (wordMaskR 4))) (swapL a b))
    [.lit nib, .lit nib]

/-- **The executor's lanes of the reversal** of the words `a` and `b`. -/
def revL (a b : Sym) : List Sym :=
  zipL 2 (mkBin .or .W64) (mkLanes 2 (shufLaneSym tblHi (loL a b)))
    (mkLanes 2 (shufLaneSym tblLo (hiL a b)))

/-! ## Bytes -/

/-- `.LCPI1155_2` and `.LCPI1155_3` as vectors. -/
def tHi : BitVec 128 := 0xf070b030d0509010e060a020c0408000#128
def tLo : BitVec 128 := 0x0f070b030d0509010e060a020c040800#128

/-- **A byte's reversal by the two lookups.** -/
theorem rev_byte : ∀ y : BitVec 8,
    tHi.lane 8 (y &&& 15#8).toNat ||| tLo.lane 8 (y >>> 4).toNat = y.reverse := by
  decide

/-- `.LCPI1155_0` and the nibble mask as vectors. -/
def tSwap : BitVec 128 := 0x08090a0b0c0d0e0f0001020304050607#128
def tNib : BitVec 128 := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#128

/-- The byte the swap moves to byte `p`. -/
theorem swap_byte : ∀ p < 16,
    (tSwap.lane 8 p).msb = false ∧ (tSwap.lane 8 p).toNat % 16 = 8 * (p / 8) + 7 - p % 8 := by
  decide

/-- Byte `p` of a byte shuffle within one 16-byte block. -/
theorem shuffle_lane (x m : BitVec 128) {p : Nat} (hp : p < 16) :
    (BitVec.shuffleBytes (w := .W128) x m).lane 8 p =
      if (m.lane 8 p).msb then 0#8 else x.lane 8 ((m.lane 8 p).toNat % 16) := by
  rw [BitVec.shuffleBytes, lane_ofLanes .W128 .W8 _ _ p (by simp only [LaneWidth.bits]; omega)]
  simp only [show p / 16 = 0 by omega, Nat.mul_zero, Nat.zero_add]

/-- `vpsrlw` by 4 then the nibble mask: each byte's high nibble. -/
theorem hi_nibble (y : BitVec 64) {t : Nat} (ht : t < 8) :
    ((y >>> 4 &&& BitVec.ofNat 64 (wordMaskR 4)) &&& BitVec.ofNat 64 nib).extractLsb' (8 * t) 8 =
      y.extractLsb' (8 * t) 8 >>> 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  have hw : ∀ i < 64, (BitVec.ofNat 64 (wordMaskR 4) &&& BitVec.ofNat 64 nib).getLsbD i =
      decide (i % 8 < 4) := by decide
  simp only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight,
    BitVec.and_assoc, BitVec.getLsbD_and, hw _ (show 8 * t + r < 64 by omega)]
  by_cases h4 : r < 4
  · rw [decide_eq_true (show (8 * t + r) % 8 < 4 by omega), decide_eq_true (show 4 + r < 8 by omega),
      Bool.and_true, Bool.true_and, show 4 + (8 * t + r) = 8 * t + (4 + r) by omega]
  · rw [decide_eq_false (show ¬ (8 * t + r) % 8 < 4 by omega),
      decide_eq_false (show ¬ 4 + r < 8 by omega), Bool.and_false, Bool.false_and]


/-- Two words as a vector, `lo` lane 0. -/
def two (lo hi : BitVec 64) : BitVec AvxWidth.W128.bits := hi ++ lo

theorem lane64_two (lo hi : BitVec 64) : lane64 (two lo hi) 0 = lo ∧ lane64 (two lo hi) 1 = hi := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi' <;>
    simp only [lane64, two, BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and] <;>
    rw [BitVec.getLsbD_append] <;> simp [hi']

/-- A byte of a lane. -/
theorem lane8_lane64 (v : BitVec AvxWidth.W128.bits) {p : Nat} :
    v.lane 8 p = (lane64 v (p / 8)).extractLsb' (8 * (p % 8)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  simp only [BitVec.lane, lane64, BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and,
    show 8 * (p % 8) + r < 64 by omega]
  congr 1
  omega

/-- The nibble mask's lanes. -/
theorem lane64_tNib : ∀ h < 2, lane64 tNib h = BitVec.ofNat 64 nib := by decide

/-- **Byte `p` of the reversal**: byte `p` of the swapped words' byte, reversed. -/
theorem rev_lane8 (x : BitVec AvxWidth.W128.bits) {p : Nat} (hp : p < 16) :
    let X := BitVec.shuffleBytes (w := .W128) x tSwap
    let g := fun y : BitVec 64 => y >>> 4 &&& BitVec.ofNat 64 (wordMaskR 4)
    (BitVec.shuffleBytes (w := .W128) tHi (X &&& tNib) |||
        BitVec.shuffleBytes (w := .W128) tLo (two (g (lane64 X 0)) (g (lane64 X 1)) &&& tNib)).lane 8 p =
      (x.lane 8 (8 * (p / 8) + 7 - p % 8)).reverse := by
  intro X g
  have hX : X.lane 8 p = x.lane 8 (8 * (p / 8) + 7 - p % 8) := by
    rw [shuffle_lane _ _ hp, (swap_byte p hp).1, (swap_byte p hp).2]
    rfl
  have hlo : (X &&& tNib).lane 8 p = X.lane 8 p &&& 15#8 := by
    rw [lane8_lane64, lane8_lane64 (v := X), lane64_and, lane64_tNib _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro r hr
    have hn : (BitVec.ofNat 64 nib).getLsbD (8 * (p % 8) + r) = decide (r < 4) := by
      have : ∀ i < 64, (BitVec.ofNat 64 nib).getLsbD i = decide (i % 8 < 4) := by decide
      rw [this _ (by omega), show (8 * (p % 8) + r) % 8 = r by omega]
    have h15 : (15#8).getLsbD r = decide (r < 4) := by
      have : ∀ r < 8, (15#8).getLsbD r = decide (r < 4) := by decide
      exact this r hr
    simp only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and, BitVec.getLsbD_and, hn, h15]
  have hhi : (two (g (lane64 X 0)) (g (lane64 X 1)) &&& tNib).lane 8 p = X.lane 8 p >>> 4 := by
    rw [lane8_lane64, lane64_and, lane64_tNib _ (by omega), lane8_lane64 (v := X)]
    have hg : lane64 (two (g (lane64 X 0)) (g (lane64 X 1))) (p / 8) = g (lane64 X (p / 8)) := by
      rcases (show p / 8 = 0 ∨ p / 8 = 1 by omega) with h | h <;> rw [h]
      · exact (lane64_two _ _).1
      · exact (lane64_two _ _).2
    rw [hg]
    exact hi_nibble _ (by omega)
  have hlt : ∀ y : BitVec 8, (y &&& 15#8).msb = false ∧ (y &&& 15#8).toNat % 16 = (y &&& 15#8).toNat ∧
      (y >>> 4).msb = false ∧ (y >>> 4).toNat % 16 = (y >>> 4).toNat := by decide
  have hor : ∀ a b : BitVec AvxWidth.W128.bits, (a ||| b).lane 8 p = a.lane 8 p ||| b.lane 8 p :=
    fun a b => by simp [BitVec.lane, BitVec.extractLsb'_or]
  rw [hor, shuffle_lane _ _ hp, shuffle_lane _ _ hp, hlo, hhi, (hlt _).1, (hlt _).2.1, (hlt _).2.2.1,
    (hlt _).2.2.2, hX]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact rev_byte _

/-- **The reversal, lane by lane.** -/
theorem rev_lane (x : BitVec AvxWidth.W128.bits) {j : Nat} (hj : j < 2) :
    let X := BitVec.shuffleBytes (w := .W128) x tSwap
    let g := fun y : BitVec 64 => y >>> 4 &&& BitVec.ofNat 64 (wordMaskR 4)
    lane64 (BitVec.shuffleBytes (w := .W128) tHi (X &&& tNib) |||
        BitVec.shuffleBytes (w := .W128) tLo (two (g (lane64 X 0)) (g (lane64 X 1)) &&& tNib)) j =
      (lane64 x j).reverse := by
  intro X g
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := congrArg (fun v : BitVec 8 => v.getLsbD (i % 8)) (rev_lane8 x (p := 8 * j + i / 8) (by omega))
  have e1 : 8 * (8 * j + i / 8) + i % 8 = 64 * j + i := by omega
  have e2 : 8 * (8 * ((8 * j + i / 8) / 8) + 7 - (8 * j + i / 8) % 8) + (8 - 1 - i % 8) =
      64 * j + (64 - 1 - i) := by omega
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD,
    e1, e2, Nat.mod_lt i (show 0 < 8 by decide), decide_true, Bool.true_and,
    show 8 - 1 - i % 8 < 8 by omega] at h
  rw [getLsbD_lane64, decide_eq_true hi, Bool.true_and, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD,
    getLsbD_lane64, decide_eq_true hi, Bool.true_and, decide_eq_true (show 64 - 1 - i < 64 by omega),
    Bool.true_and]
  exact h

section
variable [Kraken.Labels] {env : Env}

theorem vecOk_two (a b : Sym) : VecOk env [a, b] (two (a.eval env) (b.eval env)) := by
  intro j hj
  have h := lane64_two (a.eval env) (b.eval env)
  match j, hj with
  | 0, _ => exact h.1
  | 1, _ => exact h.2
  | j + 2, hj => exact absurd hj (by simp only [AvxWidth.bits]; omega)

/-- **The executor's reversal lanes are the words reversed.** -/
theorem eval_revL (a b : Sym) :
    (vlaneAt (revL a b) 0).eval env = (a.eval env).reverse ∧
      (vlaneAt (revL a b) 1).eval env = (b.eval env).reverse := by
  have hk : AvxWidth.W128.bits = 64 * 2 := rfl
  have eS : two (BitVec.ofNat 64 0x0001020304050607) (BitVec.ofNat 64 0x08090a0b0c0d0e0f) = tSwap := by
    decide
  have eN : two (BitVec.ofNat 64 nib) (BitVec.ofNat 64 nib) = tNib := by decide
  have eH : two (BitVec.ofNat 64 0xe060a020c0408000) (BitVec.ofNat 64 0xf070b030d0509010) = tHi := by
    decide
  have eL : two (BitVec.ofNat 64 0x0e060a020c040800) (BitVec.ofNat 64 0x0f070b030d050901) = tLo := by
    decide
  let x := two (a.eval env) (b.eval env)
  let X := BitVec.shuffleBytes (w := .W128) x tSwap
  have hX : VecOk env (swapL a b) X := by
    have := vecOk_shuffleBytes (w := .W128) (vecOk_two (env := env) a b)
      (vecOk_two (env := env) (.lit 0x0001020304050607) (.lit 0x08090a0b0c0d0e0f)) (ms := swapMask) rfl
    rwa [show (Sym.lit 0x0001020304050607).eval env = BitVec.ofNat 64 0x0001020304050607 from rfl,
      show (Sym.lit 0x08090a0b0c0d0e0f).eval env = BitVec.ofNat 64 0x08090a0b0c0d0e0f from rfl, eS] at this
  have hN : VecOk env [.lit nib, .lit nib] tNib := eN ▸ vecOk_two (env := env) (.lit nib) (.lit nib)
  have hlo : VecOk env (loL a b) (X &&& tNib) :=
    VecOk.zipL 2 hk (mkBin .and .W64) (· &&& ·) (fun u v => by rw [eval_mkBin, Lin.and_apply])
      (fun j _ => lane64_and _ _ j) hX hN
  let g : BitVec 64 → BitVec 64 := fun y => y >>> 4 &&& BitVec.ofNat 64 (wordMaskR 4)
  have hY : VecOk env (mapL 2 (fun x => mkBin .and .W64 (mkBin .shr .W64 x (.lit 4)) (.lit (wordMaskR 4)))
      (swapL a b)) (two (g (lane64 X 0)) (g (lane64 X 1))) :=
    VecOk.mapL 2 hk _ g
      (fun u => by
        rw [eval_mkBin, eval_mkBin]
        exact congrArg (· &&& _) (Lin.shr_apply _ (show 4 < 64 by decide)))
      (fun j hj => by
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact (lane64_two _ _).1
        · exact (lane64_two _ _).2)
      hX
  have hhi : VecOk env (hiL a b) (two (g (lane64 X 0)) (g (lane64 X 1)) &&& tNib) :=
    VecOk.zipL 2 hk (mkBin .and .W64) (· &&& ·) (fun u v => by rw [eval_mkBin, Lin.and_apply])
      (fun j _ => lane64_and _ _ j) hY hN
  have hTH : VecOk env tblHi tHi := eH ▸ vecOk_two (env := env) (.lit _) (.lit _)
  have hTL : VecOk env tblLo tLo := eL ▸ vecOk_two (env := env) (.lit _) (.lit _)
  have hR : VecOk env (revL a b) (BitVec.shuffleBytes (w := .W128) tHi (X &&& tNib) |||
      BitVec.shuffleBytes (w := .W128) tLo (two (g (lane64 X 0)) (g (lane64 X 1)) &&& tNib)) :=
    VecOk.zipL 2 hk (mkBin .or .W64) (· ||| ·) (fun u v => by rw [eval_mkBin, Lin.or_apply])
      (fun j _ => lane64_or _ _ j) (vecOk_shuffleBytesSym hTH hlo) (vecOk_shuffleBytesSym hTL hhi)
  have hx := lane64_two (a.eval env) (b.eval env)
  refine ⟨?_, ?_⟩
  · rw [← hR 0 (by decide), rev_lane x (j := 0) (by decide)]
    exact congrArg _ hx.1
  · rw [← hR 1 (by decide), rev_lane x (j := 1) (by decide)]
    exact congrArg _ hx.2

end


end

end ProverAsm.Bus.X64.LayoutTables.Clmul
