module

public import X86.Pilot.Gf2Affine
import all Kraken.Mem

/-!
# `transpose_bits`' kernel, bit by bit

The ring's transpose (`New_call_35` 493 to 531) runs `VPERM2I128`, `VINSERTI128`, `VPSHUFB` and `VPBLENDW` on the
block's words, stores, reloads, then `VPERMD` and `VGF2P8AFFINEQB` with constant controls. `vecBitT`/`symBitT`
extend `VecBytes`' `vecBitF`/`symBitF` with `VPBLENDW`, `VPERMD` (a constant index) and `VGF2P8AFFINEQB` (a constant
source, the matrix the data), reading lanes of vectors back into the extension; `region_bitT` reads a region's byte.
-/

namespace X86.Pilot.NC35TurnRingTNF

open X86.Sym X86.Pilot.VecBytes X86.Pilot.Gf2Affine

@[expose] public section

/-- A number below 8 from its three bits. -/
def bits3 (a b c : Bool) : Nat := (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)

/-- `F 0 ⊕ … ⊕ F (n - 1)`. -/
def accN (F : Nat → Option NF) : Nat → Option NF
  | 0 => some .zero
  | k + 1 => do
    let s ← accN F k
    let t ← F k
    some (s.xor t)

mutual

/-- Bit `p < 64` of a symbolic value: lanes of vectors in `vecBitT`'s form, bytes, truncations, else `symBitF`. -/
def symBitT : Nat → Sym → Nat → Option NF
  | 0, _, _ => none
  | f + 1, x, p =>
    match x with
    | .vlane v j => vecBitT f v (64 * j + p)
    | .un (.bytes t n) _ a => if p < 8 * n ∧ 8 * t + p < 64 then symBitT f a (8 * t + p) else some .zero
    | .un .trunc w a => if p < w.bits then symBitT f a p else some .zero
    | _ => symBitF (f + 1) x p

/-- Bit `p` of a symbolic vector: `vecBitF` with `VPBLENDW`, `VPERMD`, `VGF2P8AFFINEQB` and lanes read back. -/
def vecBitT : Nat → VSym → Nat → Option NF
  | 0, _, _ => none
  | f + 1, v, p =>
    match v with
    | .lanes4 a b c d => if p < 256 then symBitT f ([a, b, c, d].getD (p / 64) a) (p % 64) else some .zero
    | .bin (.blendWords imm) w x y =>
      if p < w.bits then vecBitT f (if (BitVec.ofNat 8 imm).getLsbD (p / 16 % 8) then y else x) p
      else some .zero
    | .bin .permd w x y =>
      if p < w.bits then do
        let b0 ← (vecBitT f x (32 * (p / 32))).bind NF.isConst
        let b1 ← (vecBitT f x (32 * (p / 32) + 1)).bind NF.isConst
        let b2 ← (vecBitT f x (32 * (p / 32) + 2)).bind NF.isConst
        if 32 * bits3 b0 b1 b2 + p % 32 < w.bits then vecBitT f y (32 * bits3 b0 b1 b2 + p % 32) else some .zero
      else some .zero
    | .bin (.gf2p8affine imm) w x y =>
      if p < w.bits then do
        let s ← accN (fun k => do
          let a ← vecBitT f y (64 * (p / 64) + 8 * (7 - p % 8) + k)
          let b ← vecBitT f x (8 * (p / 8) + k)
          andNF a b) 8
        some (s.xor (.const ((BitVec.ofNat 8 imm).getLsbD (p % 8))))
      else some .zero
    | .un .low w x => if p < w.bits then vecBitT f x p else some .zero
    | _ => vecBitF (f + 1) v p

end

/-! ## The operations bit by bit -/

theorem mod8_bits (n : Nat) : n % 8 = bits3 (n.testBit 0) (n.testBit 1) (n.testBit 2) := by
  have key : ∀ m < 8, m = bits3 (m.testBit 0) (m.testBit 1) (m.testBit 2) := by decide
  have e : ∀ i < 3, (n % 8).testBit i = n.testBit i := fun i hi => by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow]; simp [hi]
  rw [key (n % 8) (Nat.mod_lt _ (by decide)), e 0 (by decide), e 1 (by decide), e 2 (by decide)]

theorem blendw_bit (imm : Nat) (w : AvxWidth) (X Y : BitVec 512) {p : Nat} (hp : p < w.bits) :
    (VBin.apply (.blendWords imm) w X Y).getLsbD p =
      (if (BitVec.ofNat 8 imm).getLsbD (p / 16 % 8) then Y else X).getLsbD p := by
  simp only [VBin.apply, vext_bit, BitVec.blendWords]
  have hb := bits_cases w
  rw [VecLanes.getLsbD_ofLanes _ (by decide) hp (by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega)]
  split <;> rw [lane_bit _ _ _ _ (Nat.mod_lt _ (by decide)), vlow_bit, Nat.div_add_mod] <;> simp [hp]

theorem permd_bit (w : AvxWidth) (X Y : BitVec 512) {p : Nat} (hp : p < w.bits) :
    (VBin.apply .permd w X Y).getLsbD p =
      (decide (32 * bits3 (X.getLsbD (32 * (p / 32))) (X.getLsbD (32 * (p / 32) + 1))
        (X.getLsbD (32 * (p / 32) + 2)) + p % 32 < w.bits) &&
        Y.getLsbD (32 * bits3 (X.getLsbD (32 * (p / 32))) (X.getLsbD (32 * (p / 32) + 1))
          (X.getLsbD (32 * (p / 32) + 2)) + p % 32)) := by
  simp only [VBin.apply, vext_bit]
  have hb := bits_cases w
  rw [VecLanes.getLsbD_ofLanes _ (by decide) hp (by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega),
    lane_bit _ _ _ _ (Nat.mod_lt _ (by decide)), vlow_bit, mod8_bits, BitVec.testBit_toNat, BitVec.testBit_toNat,
    BitVec.testBit_toNat, lane_bit _ _ _ _ (by decide), lane_bit _ _ _ _ (by decide), lane_bit _ _ _ _ (by decide),
    vlow_bit, vlow_bit, vlow_bit]
  have h0 : 32 * (p / 32) + 2 < w.bits := by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega
  simp only [show 32 * (p / 32) + 0 = 32 * (p / 32) from rfl, show 32 * (p / 32) < w.bits by omega,
    show 32 * (p / 32) + 1 < w.bits by omega, h0, decide_true, Bool.true_and]

/-! ## Soundness -/

theorem accN_ok {E : Env} {F : Nat → Option NF} {G : Nat → Bool} :
    ∀ {n : Nat} {s : NF}, (∀ k < n, ∀ t, F k = some t → t.eval E = G k) → accN F n = some s →
      s.eval E = xorBits G n
  | 0, s, _, h => by
    simp only [accN, Option.some.injEq] at h
    subst h
    rfl
  | n + 1, s, hF, h => by
    simp only [accN, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s0, hs0, t, ht, rfl⟩ := h
    rw [NF.eval_xor, accN_ok (fun k hk => hF k (by omega)) hs0, hF n (by omega) t ht]
    rfl

theorem isConst_ok {E : Env} {a : Option NF} {b : Bool} (h : ∃ n, a = some n ∧ n.isConst = some b) {x : Bool}
    (hx : ∀ n, a = some n → x = n.eval E) : x = b := by
  obtain ⟨n, hn, hc⟩ := h
  rw [hx n hn]
  rcases n with ⟨c, _ | _⟩
  · simp only [NF.isConst, Option.some.injEq] at hc
    subst hc
    simp [NF.eval, xorAll]
  · simp [NF.isConst] at hc

section
variable [Labels]

/-- **The normal form is the bit's value**, at every fuel. -/
theorem nf_okT (E : Env) : ∀ f, (∀ x p n, symBitT f x p = some n → p < 64 → (x.eval E).getLsbD p = n.eval E) ∧
    (∀ v p n, vecBitT f v p = some n → (v.eval E).getLsbD p = n.eval E)
  | 0 => ⟨fun _ _ _ h => by simp [symBitT] at h, fun _ _ _ h => by simp [vecBitT] at h⟩
  | f + 1 => by
    obtain ⟨ihS, ihV⟩ := nf_okT E f
    refine ⟨fun x p n h hp => ?_, fun v p n h => ?_⟩
    · unfold symBitT at h
      split at h
      · rename_i v j
        rw [Sym.eval, BitVec.getLsbD_extractLsb', ← ihV _ _ _ h]
        simp [hp]
      · rename_i t m w a
        simp only [Sym.eval, UnOp.apply, Sym.bytesOf, BitVec.getLsbD_ofNat, hp, decide_true, Bool.true_and]
        rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
        by_cases h2 : p < 8 * m ∧ 8 * t + p < 64
        · simp only [h2, and_self, ↓reduceIte] at h
          rw [← ihS _ _ _ h h2.2, ← BitVec.testBit_toNat, Nat.add_comm]
          simp [h2.1]
        · simp only [h2, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [NF.eval_zero]
          by_cases h3 : p < 8 * m
          · have h4 : 64 ≤ p + 8 * t := by omega
            simp only [h3, decide_true, Bool.true_and]
            rw [BitVec.testBit_toNat]
            exact BitVec.getLsbD_of_ge _ _ h4
          · simp [h3]
      · rename_i w a
        simp only [Sym.eval, UnOp.apply, ext, low, BitVec.getLsbD_setWidth, hp, decide_true, Bool.true_and]
        by_cases h2 : p < w.bits
        · simp only [h2, ↓reduceIte] at h
          rw [← ihS _ _ _ h hp]
          simp only [h2, decide_true, Bool.true_and]
        · simp only [h2, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [h2, decide_false, Bool.false_and, NF.eval_zero]
      · exact symBitF_ok E h hp
    · unfold vecBitT at h
      split at h
      · rename_i a b c d
        rw [VSym.eval, show (Sym.eval E d ++ Sym.eval E c ++ (Sym.eval E b ++ Sym.eval E a)).zeroExtend 512 =
          (Sym.eval E d ++ Sym.eval E c ++ (Sym.eval E b ++ Sym.eval E a)).setWidth 512 from rfl, lanes4_bit]
        by_cases hp : p < 256
        · simp only [hp, ↓reduceIte] at h
          rw [← eval_getD, ← ihS _ _ _ h (Nat.mod_lt _ (by decide))]
          simp [hp]
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp [hp, NF.eval_zero]
      · rename_i imm w x y
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte] at h
          rw [VSym.eval, blendw_bit imm w _ _ hp]
          split <;> rename_i hs <;> simp only [hs, ↓reduceIte] at h <;> exact ihV _ _ _ h
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, NF.eval_zero]
          simp only [VBin.apply, vext_bit]
          exact BitVec.getLsbD_of_ge _ _ (by omega)
      · rename_i w x y
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨b0, h0, b1, h1, b2, h2, h⟩ := h
          rw [VSym.eval, permd_bit w _ _ hp,
            isConst_ok h0 fun n hn => ihV _ _ _ hn, isConst_ok h1 fun n hn => ihV _ _ _ hn,
            isConst_ok h2 fun n hn => ihV _ _ _ hn]
          by_cases hq : 32 * bits3 b0 b1 b2 + p % 32 < w.bits
          · simp only [hq, ↓reduceIte] at h
            rw [← ihV _ _ _ h]
            simp [hq]
          · simp only [hq, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp [hq, NF.eval_zero]
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, NF.eval_zero]
          simp only [VBin.apply, vext_bit]
          exact BitVec.getLsbD_of_ge _ _ (by omega)
      · rename_i imm w x y
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨s, hs, rfl⟩ := h
          rw [VSym.eval, gf2p8affine_bit imm w _ _ hp, NF.eval_xor, NF.eval_const,
            accN_ok (fun k _ t ht => ?_) hs]
          simp only [Option.bind_eq_some_iff] at ht
          obtain ⟨a1, ha1, b1, hb1, hand⟩ := ht
          rw [andNF_ok hand, ← ihV _ _ _ ha1, ← ihV _ _ _ hb1]
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, NF.eval_zero]
          simp only [VBin.apply, vext_bit]
          exact BitVec.getLsbD_of_ge _ _ (by omega)
      · rename_i w x
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte] at h
          rw [VSym.eval, low_bit, ← ihV _ _ _ h]
          simp [hp]
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, NF.eval_zero, low_bit]
          simp [hp]
      · exact vecBitF_ok E h

theorem symBitT_ok (E : Env) {f : Nat} {x : Sym} {p : Nat} {n : NF} (h : symBitT f x p = some n) (hp : p < 64) :
    (x.eval E).getLsbD p = n.eval E := (nf_okT E f).1 x p n h hp

/-- **A region's bit after a walk**, from `symBitT`'s normal form of the byte the walk leaves there. -/
theorem region_bitT {E : Env} {S : SState} {st : MachineData} (hm : Match E S st) (hwf : E.WF) {r o sz : Nat}
    (hr : S.regions[r]? = some sz) (ho : o < sz) {f t : Nat} {n : NF}
    (h : symBitT f (loadSym S.mem r o 1) t = some n) (ht : t < 8) :
    (memByte st.dmem (E.base r + BitVec.ofNat 64 o)).getLsbD t = n.eval E := by
  have hl := hm.read hwf hr (o := o) (n := 1) (by omega) (by decide)
  rw [getLsbD_memByte, ← symBitT_ok E h (by omega), ← BitVec.testBit_toNat]
  cases hg : st.dmem.get? (E.base r + BitVec.ofNat 64 o) with
  | none =>
    exfalso
    simp only [Mem.loadInt, Mem.loadBytes, List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hg,
      List.mapM_cons, id] at hl
    simp at hl
  | some b =>
    rw [loadInt_of_get? _ _ 1 (fun _ => b) (fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using hg)] at hl
    simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil,
      Int.zero_mul, Int.zero_add, Option.some.injEq, Int.ofNat_inj] at hl
    simp only [Option.getD_some]
    rw [hl]

/-- A byte the walk moved: each bit one source bit (`bit k` of the byte from bit `src k` of a region's byte). -/
theorem region_bits {E : Env} {S : SState} {st : MachineData} (hm : Match E S st) (hwf : E.WF) {r o sz : Nat}
    (hr : S.regions[r]? = some sz) (ho : o < sz) {f : Nat} {src : Nat → Nat × Nat × Nat}
    (h : ∀ k < 8, symBitT f (loadSym S.mem r o 1) k = some ⟨false, [.bit (src k).1 (src k).2.1 (src k).2.2]⟩) :
    ∀ k < 8, (memByte st.dmem (E.base r + BitVec.ofNat 64 o)).getLsbD k =
      (memByte E.mem0 (E.base (src k).1 + BitVec.ofNat 64 (src k).2.1)).getLsbD (src k).2.2 := fun k hk => by
  rw [region_bitT hm hwf hr ho (h k hk) hk]
  simp [NF.eval, xorAll, Atom.eval]

end

end

end X86.Pilot.NC35TurnRingTNF
