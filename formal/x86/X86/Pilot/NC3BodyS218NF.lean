module

public import X86.Pilot.NC35TurnRingTNF
import all Kraken.Mem

/-!
# `New_call_3`'s pack turn: `transpose_bits`' kernel over vector registers, bit by bit

The pack turn's second half (241 to 276) runs `VPERM2I128`, `VINSERTI128`, `VPSHUFB`, `VPBLENDW` on the two `chi`
vectors (YMM0, YMM1 at 241), stores, reloads, then `VPERMD` and `VGF2P8AFFINEQB` with constant controls.
`vecBitR`/`symBitR` follow `NC35TurnRingTNF.vecBitT` with `Gf2Affine`'s `GNF`, whose atoms include a bit of a vector
register in the environment (`GAtom.vreg`): each output bit is one bit of YMM0 or YMM1. `region_bitR` reads a
region's byte.
-/

namespace X86.Pilot.NC3BodyS218NF

open X86.Sym X86.Pilot.VecBytes X86.Pilot.Gf2Affine X86.Pilot.NC35TurnRingTNF

@[expose] public section

/-- A constant bit. -/
def cG (o : Option GNF) : Option Bool := o.bind GNF.isConst

/-- A nibble from four bits. -/
def nib4 (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)

mutual

/-- Bit `p < 64` of a symbolic value: lanes of vectors in `vecBitR`'s form, XOR, bytes, truncations, else
`symBitF`. -/
def symBitR : Nat → Sym → Nat → Option GNF
  | 0, _, _ => none
  | f + 1, x, p =>
    match x with
    | .vlane v j => vecBitR f v (64 * j + p)
    | .bin .xor .W64 a b => do
      let u ← symBitR f a p
      let v ← symBitR f b p
      some (u.xor v)
    | .un (.bytes t n) _ a => if p < 8 * n ∧ 8 * t + p < 64 then symBitR f a (8 * t + p) else some .zero
    | .un .trunc w a => if p < w.bits then symBitR f a p else some .zero
    | _ => (symBitF (f + 1) x p).map GNF.ofNF

/-- Bit `p` of a symbolic vector: registers, lanes, `VPERM2I128`, `VINSERTI128`, `VPSHUFB` and `VPERMD` with constant
controls, `VPBLENDW`, `VGF2P8AFFINEQB`, moves, else `vecBitF`. -/
def vecBitR : Nat → VSym → Nat → Option GNF
  | 0, _, _ => none
  | f + 1, v, p =>
    match v with
    | .reg r => some ⟨false, [.vreg r p]⟩
    | .lanes4 a b c d => if p < 256 then symBitR f ([a, b, c, d].getD (p / 64) a) (p % 64) else some .zero
    | .bin (.blendWords imm) w x y =>
      if p < w.bits then vecBitR f (if (BitVec.ofNat 8 imm).getLsbD (p / 16 % 8) then y else x) p
      else some .zero
    | .bin .permd w x y =>
      if p < w.bits then do
        let b0 ← cG (vecBitR f x (32 * (p / 32)))
        let b1 ← cG (vecBitR f x (32 * (p / 32) + 1))
        let b2 ← cG (vecBitR f x (32 * (p / 32) + 2))
        if 32 * bits3 b0 b1 b2 + p % 32 < w.bits then vecBitR f y (32 * bits3 b0 b1 b2 + p % 32) else some .zero
      else some .zero
    | .bin (.gf2p8affine imm) w x y =>
      if p < w.bits then do
        let s ← affAcc (fun k => do
          let a ← vecBitR f y (64 * (p / 64) + 8 * (7 - p % 8) + k)
          let b ← vecBitR f x (8 * (p / 8) + k)
          mulG a b) 8
        some (s.xor ⟨(BitVec.ofNat 8 imm).getLsbD (p % 8), []⟩)
      else some .zero
    | .bin (.permute128 imm) w x y =>
      if p < w.bits then
        if ((imm % 256) >>> (4 * (p / 128))) % 16 / 8 = 1 then some .zero
        else if 128 * (((imm % 256) >>> (4 * (p / 128))) % 16 % 2) + p % 128 < w.bits then
          vecBitR f (if ((imm % 256) >>> (4 * (p / 128))) % 16 / 2 % 2 = 1 then y else x)
            (128 * (((imm % 256) >>> (4 * (p / 128))) % 16 % 2) + p % 128)
        else some .zero
      else some .zero
    | .bin (.insert128 j) w x y =>
      if p < w.bits then (if p / 128 = j then vecBitR f y (p % 128) else vecBitR f x p) else some .zero
    | .bin .shuffleBytes w x y =>
      if p < w.bits then do
        let ms ← cG (vecBitR f y (8 * (p / 8) + 7))
        let b0 ← cG (vecBitR f y (8 * (p / 8)))
        let b1 ← cG (vecBitR f y (8 * (p / 8) + 1))
        let b2 ← cG (vecBitR f y (8 * (p / 8) + 2))
        let b3 ← cG (vecBitR f y (8 * (p / 8) + 3))
        if ms then some .zero else vecBitR f x (8 * (16 * (p / 8 / 16) + nib4 b0 b1 b2 b3) + p % 8)
      else some .zero
    | .un .low w x => if p < w.bits then vecBitR f x p else some .zero
    | _ => (vecBitF (f + 1) v p).map GNF.ofNF

end

/-! ## Soundness -/

theorem cG_ok {E : Env} {o : Option GNF} {b : Bool} (h : cG o = some b) {x : Bool}
    (hx : ∀ n, o = some n → x = n.eval E) : x = b := by
  unfold cG at h
  obtain ⟨n, hn, hc⟩ := Option.bind_eq_some_iff.mp h
  rw [hx n hn, GNF.eval_isConst hc]

theorem vbin_hi {op : VBin} {w : AvxWidth} {X Y : BitVec 512} {p : Nat} (hp : ¬p < w.bits) :
    (VBin.apply op w X Y).getLsbD p = false := by
  cases op <;> simp only [VBin.apply, vext_bit] <;> exact BitVec.getLsbD_of_ge _ _ (by omega)

section
variable [Labels]

/-- **The normal form is the bit's value**, at every fuel. -/
theorem nf_okR (E : Env) : ∀ f, (∀ x p n, symBitR f x p = some n → p < 64 → (x.eval E).getLsbD p = n.eval E) ∧
    (∀ v p n, vecBitR f v p = some n → (v.eval E).getLsbD p = n.eval E)
  | 0 => ⟨fun _ _ _ h => by simp [symBitR] at h, fun _ _ _ h => by simp [vecBitR] at h⟩
  | f + 1 => by
    obtain ⟨ihS, ihV⟩ := nf_okR E f
    refine ⟨fun x p n h hp => ?_, fun v p n h => ?_⟩
    · unfold symBitR at h
      split at h
      · rename_i v j
        rw [Sym.eval, BitVec.getLsbD_extractLsb', ← ihV _ _ _ h]
        simp [hp]
      · rename_i a b
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨x1, hx1, y1, hy1, rfl⟩ := h
        rw [GNF.eval_xor, ← ihS _ _ _ hx1 hp, ← ihS _ _ _ hy1 hp]
        simp [Sym.eval, BinOp.apply, BitVec.getLsbD_xor]
      · rename_i t m w a
        simp only [Sym.eval, UnOp.apply, Sym.bytesOf, BitVec.getLsbD_ofNat, hp, decide_true, Bool.true_and]
        rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
        by_cases h2 : p < 8 * m ∧ 8 * t + p < 64
        · simp only [h2, and_self, ↓reduceIte] at h
          rw [← ihS _ _ _ h h2.2, ← BitVec.testBit_toNat, Nat.add_comm]
          simp [h2.1]
        · simp only [h2, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [GNF.eval_zero]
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
          simp only [h2, decide_false, Bool.false_and, GNF.eval_zero]
      · obtain ⟨nf, hnf, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [GNF.eval_ofNF]
        exact symBitF_ok E hnf hp
    · unfold vecBitR at h
      split at h
      · rename_i r
        simp only [Option.some.injEq] at h
        subst h
        simp [VSym.eval, GNF.eval, xorAllG, GAtom.eval]
      · rename_i a b c d
        rw [VSym.eval, show (Sym.eval E d ++ Sym.eval E c ++ (Sym.eval E b ++ Sym.eval E a)).zeroExtend 512 =
          (Sym.eval E d ++ Sym.eval E c ++ (Sym.eval E b ++ Sym.eval E a)).setWidth 512 from rfl, lanes4_bit]
        by_cases hp : p < 256
        · simp only [hp, ↓reduceIte] at h
          rw [← eval_getD, ← ihS _ _ _ h (Nat.mod_lt _ (by decide))]
          simp [hp]
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp [hp, GNF.eval_zero]
      · rename_i imm w x y
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte] at h
          rw [VSym.eval, blendw_bit imm w _ _ hp]
          split <;> rename_i hs <;> simp only [hs, ↓reduceIte] at h <;> exact ihV _ _ _ h
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, GNF.eval_zero, vbin_hi hp]
      · rename_i w x y
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨b0, h0, b1, h1, b2, h2, h⟩ := h
          rw [VSym.eval, permd_bit w _ _ hp, cG_ok h0 fun n hn => ihV _ _ _ hn, cG_ok h1 fun n hn => ihV _ _ _ hn,
            cG_ok h2 fun n hn => ihV _ _ _ hn]
          by_cases hq : 32 * bits3 b0 b1 b2 + p % 32 < w.bits
          · simp only [hq, ↓reduceIte] at h
            rw [← ihV _ _ _ h]
            simp [hq]
          · simp only [hq, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp [hq, GNF.eval_zero]
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, GNF.eval_zero, vbin_hi hp]
      · rename_i imm w x y
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨s, hs, rfl⟩ := h
          rw [VSym.eval, gf2p8affine_bit imm w _ _ hp, GNF.eval_xor,
            affAcc_ok (G := fun k => (VSym.eval E y).getLsbD (64 * (p / 64) + 8 * (7 - p % 8) + k) &&
              (VSym.eval E x).getLsbD (8 * (p / 8) + k)) (fun k _ t ht => ?_) hs]
          · simp [GNF.eval, xorAllG]
          simp only [Option.bind_eq_some_iff] at ht
          obtain ⟨a1, ha1, b1, hb1, hand⟩ := ht
          rw [mulG_ok hand, ← ihV _ _ _ ha1, ← ihV _ _ _ hb1]
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, GNF.eval_zero, vbin_hi hp]
      · rename_i imm w x y
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte] at h
          rw [VSym.eval, permute128_bit imm w _ _ hp]
          by_cases h8 : ((imm % 256) >>> (4 * (p / 128))) % 16 / 8 = 1
          · simp only [h8, ↓reduceIte, Option.some.injEq] at h ⊢
            subst h
            rfl
          · simp only [h8, ↓reduceIte] at h ⊢
            by_cases hq : 128 * (((imm % 256) >>> (4 * (p / 128))) % 16 % 2) + p % 128 < w.bits
            · simp only [hq, ↓reduceIte] at h ⊢
              by_cases hs : (imm % 256) >>> (4 * (p / 128)) % 16 / 2 % 2 = 1
              · simp only [hs, ↓reduceIte] at h ⊢
                exact ihV _ _ _ h
              · simp only [hs, ↓reduceIte] at h ⊢
                exact ihV _ _ _ h
            · simp only [hq, ↓reduceIte, Option.some.injEq] at h ⊢
              subst h
              rfl
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, GNF.eval_zero, vbin_hi hp]
      · rename_i j w x y
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte] at h
          rw [VSym.eval, insert128_bit j w _ _ hp]
          by_cases hj : p / 128 = j
          · simp only [hj, ↓reduceIte] at h ⊢
            exact ihV _ _ _ h
          · simp only [hj, ↓reduceIte] at h ⊢
            exact ihV _ _ _ h
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, GNF.eval_zero, vbin_hi hp]
      · rename_i w x y
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨ms, hms, b0, h0, b1, h1, b2, h2, b3, h3, h⟩ := h
          rw [VSym.eval, shuffle_bit w _ _ hp, cG_ok hms fun n hn => ihV _ _ _ hn,
            cG_ok h0 fun n hn => ihV _ _ _ hn, cG_ok h1 fun n hn => ihV _ _ _ hn,
            cG_ok h2 fun n hn => ihV _ _ _ hn, cG_ok h3 fun n hn => ihV _ _ _ hn]
          cases ms
          · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact ihV _ _ _ h
          · simp only [↓reduceIte, Option.some.injEq] at h ⊢
            subst h
            rfl
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, GNF.eval_zero, vbin_hi hp]
      · rename_i w x
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte] at h
          rw [VSym.eval, low_bit, ← ihV _ _ _ h]
          simp [hp]
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, GNF.eval_zero, low_bit]
          simp [hp]
      · obtain ⟨nf, hnf, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [GNF.eval_ofNF]
        exact vecBitF_ok E hnf

theorem symBitR_ok (E : Env) {f : Nat} {x : Sym} {p : Nat} {n : GNF} (h : symBitR f x p = some n) (hp : p < 64) :
    (x.eval E).getLsbD p = n.eval E := (nf_okR E f).1 x p n h hp

/-- **A region's bit after a walk**, from `symBitR`'s normal form of the byte the walk leaves there. -/
theorem region_bitR {E : Env} {S : SState} {st : MachineData} (hm : Match E S st) (hwf : E.WF) {r o sz : Nat}
    (hr : S.regions[r]? = some sz) (ho : o < sz) {f t : Nat} {n : GNF}
    (h : symBitR f (loadSym S.mem r o 1) t = some n) (ht : t < 8) :
    (memByte st.dmem (E.base r + BitVec.ofNat 64 o)).getLsbD t = n.eval E := by
  have hl := hm.read hwf hr (o := o) (n := 1) (by omega) (by decide)
  rw [getLsbD_memByte, ← symBitR_ok E h (by omega), ← BitVec.testBit_toNat]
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

/-- A byte the walk moved from vector registers: bit `k` is bit `src k` of register `reg k`. -/
theorem region_vbits {E : Env} {S : SState} {st : MachineData} (hm : Match E S st) (hwf : E.WF) {r o sz : Nat}
    (hr : S.regions[r]? = some sz) (ho : o < sz) {f : Nat} {reg : Nat → RegMm} {src : Nat → Nat}
    (h : ∀ k < 8, symBitR f (loadSym S.mem r o 1) k = some ⟨false, [.vreg (reg k) (src k)]⟩) :
    ∀ k < 8, (memByte st.dmem (E.base r + BitVec.ofNat 64 o)).getLsbD k = (E.zmms (reg k)).getLsbD (src k) :=
  fun k hk => by
    rw [region_bitR hm hwf hr ho (h k hk) hk]
    simp [GNF.eval, xorAllG, GAtom.eval]

end

end

end X86.Pilot.NC3BodyS218NF
