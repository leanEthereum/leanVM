module

public import X86.Pilot.ClmulLow
public import X86.Pilot.XmulXAt
public import X86.Pilot.VecLanes
public import X86.Code.F.Program_g_pow
public meta import X86.Code.F.Program_g_pow
public meta import X86.Sym
public meta import X86.Sym.Facts

/-!
# Pilot: `isa::program::g_pow`, two tables and a product

`g_pow(e)` (`crates/isa/src/program.rs`): `G_LOW[e]` for `e < 2^16`, else `G_LOW[e & 0xFFFF] * G_HIGH[e >> 16]` in
`K`. The binary's product: `clmul_low` of the operands for the low half, `clmul_low` of their bit reversals reversed
for bits 63..126 (`rev_clmul`), then the reduction (`red64`). A bit reversal is `GF2P8AFFINEQB` by the matrix
`1, 2, .., 128` (each byte reversed) then `BSWAP` (`rev_bits`).
-/

namespace X86.Pilot.GPow

open X86.Sym X86.Pilot.VecLanes X86.Code.F.Program_g_pow

@[expose] public section

/-- The matrix that reverses each byte. -/
def Mw : Nat := 9241421688590303745

/-! ## Bit reversal -/

theorem bswap_bit (y : BitVec 64) {p : Nat} (hp : p < 64) :
    (bswap64 y).getLsbD p = y.getLsbD (8 * (7 - p / 8) + p % 8) := by
  simp only [bswap64, BitVec.take, BitVec.drop, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', hp, decide_true, Bool.true_and]
  repeat' split
  all_goals (try simp (disch := omega) only [decide_eq_true, Bool.true_and])
  all_goals (congr 1; omega)

/-- Row `7 - i` of the matrix picks bit `7 - i` of a byte. -/
theorem row_bit : ∀ i < 8, ∀ n < 256, ((((BitVec.ofNat 64 Mw).lane 8 (7 - i) &&& BitVec.ofNat 8 n).cpop.take 1 ^^^
    (BitVec.ofNat 8 0).lane 1 i).getLsbD 0) = (BitVec.ofNat 8 n).getLsbD (7 - i) := by decide +kernel

theorem row_bit' {i : Nat} (hi : i < 8) (x : BitVec 8) : ((((BitVec.ofNat 64 Mw).lane 8 (7 - i) &&& x).cpop.take 1 ^^^
    (BitVec.ofNat 8 0).lane 1 i).getLsbD 0) = x.getLsbD (7 - i) := by
  have h := row_bit i hi x.toNat x.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h

/-- Bit `q` of the image of the low quadword: bit `7 - q % 8` of its byte. -/
theorem gf_bit (X M : BitVec 128) (hM : M.extractLsb' 0 64 = BitVec.ofNat 64 Mw) {q : Nat} (hq : q < 64) :
    (BitVec.gf2p8affine X M (BitVec.ofNat 8 0)).getLsbD q = X.getLsbD (8 * (q / 8) + (7 - q % 8)) := by
  unfold BitVec.gf2p8affine
  rw [getLsbD_ofLanes _ (by decide) (by omega) (by omega)]
  rw [getLsbD_ofLanes _ (by decide) (by omega) (by omega)]
  simp only [Nat.div_one, Nat.mod_one]
  rw [show q / 8 / 8 = 0 by omega, show BitVec.lane 64 0 M = M.extractLsb' 0 64 from rfl, hM,
    row_bit' (Nat.mod_lt _ (by decide))]
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb']
  rw [decide_eq_true (by omega : 7 - q % 8 < 8), Bool.true_and]

/-- **`GF2P8AFFINEQB` by the matrix, then `BSWAP`, reverses a quadword.** -/
theorem rev_bits (X M : BitVec 512) {a : BitVec 64} (hX : (vlow .W128 X).extractLsb' 0 64 = a)
    (hM : (vlow .W128 M).extractLsb' 0 64 = BitVec.ofNat 64 Mw) :
    bswap64 ((VBin.apply (.gf2p8affine 0) .W128 X M).extractLsb' 0 64) = a.reverse := by
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  rw [bswap_bit _ hp, VBin.apply, BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and,
    Nat.zero_add]
  simp only [vext, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  rw [decide_eq_true (by omega), Bool.true_and, gf_bit _ _ hM (by omega),
    BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD, decide_eq_true hp, Bool.true_and, ← hX,
    BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and, Nat.zero_add]
  congr 1
  omega

/-! ## The carry-less product's high bits -/

theorem clmul_fold' (a b : BitVec 64) {p : Nat} (hp : p < 128) : ∀ (l : List Nat) (acc : BitVec 128),
    (l.foldl (fun acc i => if b.getLsbD i then acc ^^^ (a.setWidth 128 <<< i) else acc) acc).getLsbD p =
      l.foldl (fun c i => c ^^ (b.getLsbD i && decide (i ≤ p) && a.getLsbD (p - i))) (acc.getLsbD p)
  | [], _ => rfl
  | x :: xs, acc => by
    simp only [List.foldl_cons]
    rw [clmul_fold' a b hp xs]
    refine congrArg (fun c => xs.foldl _ c) ?_
    cases hb : b.getLsbD x
    · simp
    · by_cases hx : x ≤ p
      · simp [hp, show ¬p < x by omega, hx]
      · simp [show p < x by omega, hx]

theorem clmul_bit' (a b : BitVec 64) {p : Nat} (hp : p < 128) :
    (BitVec.clmul a b).getLsbD p =
      (List.range 64).foldl (fun c i => c ^^ (b.getLsbD i && decide (i ≤ p) && a.getLsbD (p - i))) false := by
  rw [BitVec.clmul, clmul_fold' a b hp, BitVec.getLsbD_zero]

theorem xfold_acc (f : Nat → Bool) : ∀ (l : List Nat) (c : Bool),
    l.foldl (fun c i => c ^^ f i) c = (c ^^ l.foldl (fun c i => c ^^ f i) false)
  | [], c => by simp
  | x :: xs, c => by
    simp only [List.foldl_cons]
    rw [xfold_acc f xs (c ^^ f x), xfold_acc f xs (false ^^ f x)]
    cases c <;> simp

theorem xfold_congr {f g : Nat → Bool} : ∀ {l : List Nat} (c : Bool), (∀ i ∈ l, f i = g i) →
    l.foldl (fun c i => c ^^ f i) c = l.foldl (fun c i => c ^^ g i) c
  | [], _, _ => rfl
  | x :: xs, c, h => by
    simp only [List.foldl_cons]
    rw [h x (List.mem_cons_self ..)]
    exact xfold_congr _ fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem xfold_rev (f : Nat → Bool) : ∀ n,
    (List.range n).foldl (fun c i => c ^^ f i) false = (List.range n).foldl (fun c i => c ^^ f (n - 1 - i)) false
  | 0 => rfl
  | n + 1 => by
    conv => rhs; rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, xfold_rev f n,
      xfold_acc _ (List.range n) (false ^^ _),
      xfold_congr (f := fun i => f (n + 1 - 1 - (i + 1))) (g := fun i => f (n - 1 - i)) _
        fun i _ => by rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega],
      show n + 1 - 1 - 0 = n by omega]
    cases f n <;> simp

theorem xfold_false : ∀ (l : List Nat), l.foldl (fun c (_ : Nat) => c ^^ false) false = false
  | [] => rfl
  | _ :: xs => by
    show List.foldl _ (false ^^ false) xs = false
    exact xfold_false xs

/-- **Bits 63..126 of a carry-less product**: the reversed low half of the reversals' product. -/
theorem rev_clmul (a b : BitVec 64) :
    ((BitVec.clmul a.reverse b.reverse).extractLsb' 0 64).reverse = (BitVec.clmul a b).extractLsb' 63 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD, decide_eq_true hp, Bool.true_and,
    BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_extractLsb', decide_eq_true hp, Bool.true_and, clmul_bit' _ _ (by omega),
    clmul_bit' _ _ (by omega), xfold_rev _ 64]
  refine xfold_congr _ fun i hi => ?_
  have hi' := List.mem_range.mp hi
  simp only [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  by_cases h : p ≤ i
  · simp (disch := omega) only [decide_eq_true, Bool.true_and, Bool.and_true,
      show 64 - 1 - (64 - 1 - i) = i by omega, show 64 - 1 - p - (64 - 1 - i) = i - p by omega,
      show 64 - 1 - (i - p) = 63 + p - i by omega]
  · simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.and_true, Bool.and_false,
      Bool.false_and, show 64 - 1 - (64 - 1 - i) = i by omega]
    rw [BitVec.getLsbD_of_ge a (63 + p - i) (by omega), Bool.and_false]

theorem clmul_127 (a b : BitVec 64) : (BitVec.clmul a b).getLsbD 127 = false := by
  rw [clmul_bit' _ _ (by decide)]
  rw [xfold_congr (g := fun _ => false) _ fun i hi => by
    have hi' := List.mem_range.mp hi
    rw [BitVec.getLsbD_of_ge a (127 - i) (by omega), Bool.and_false]]
  exact xfold_false _

/-- **The binary's reduction is `mulF64`**, from the product's low half and bits 63..126. -/
theorem red_eq (a b : BitVec 64) :
    let H := (BitVec.clmul a b).extractLsb' 63 64
    let v := (H >>> 61 ^^^ H >>> 62) ^^^ H >>> 1
    ((v <<< 1 ^^^ (BitVec.clmul a b).extractLsb' 0 64) ^^^ (v <<< 4 ^^^ v <<< 3)) ^^^ v = XmulXAt.mulF64 a b := by
  intro H v
  have h1 : H >>> 1 = (BitVec.clmul a b).extractLsb' 64 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', decide_eq_true hk]
    by_cases h : k = 63
    · subst h
      rw [clmul_127]
      simp
    · rw [decide_eq_true (by omega), Bool.true_and, Bool.true_and, show 63 + (1 + k) = 64 + k by omega]
  have h63 : (BitVec.clmul a b).extractLsb' 64 64 >>> 63 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
    by_cases h : k = 0
    · subst h
      rw [show 64 + (63 + 0) = 127 from rfl, clmul_127, Bool.and_false]
    · rw [decide_eq_false (by omega), Bool.false_and]
  have hss : ∀ (x : BitVec 64) (m n : Nat), x >>> (m + n) = (x >>> m) >>> n := fun x m n => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_add]
  have h61 : H >>> 61 = (BitVec.clmul a b).extractLsb' 64 64 >>> 60 := by
    rw [← h1, ← hss]
  have h62 : H >>> 62 = (BitVec.clmul a b).extractLsb' 64 64 >>> 61 := by
    rw [← h1, ← hss]
  simp only [v, h1, h61, h62, XmulXAt.mulF64, ReduceMap.red64, h63, BitVec.zero_xor]
  rw [BitVec.xor_comm (BitVec.extractLsb' 64 64 (a.clmul b) >>> 61) (BitVec.extractLsb' 64 64 (a.clmul b) >>> 60)]
  ac_rfl

/-! ## The walks -/

def loL : Label := "_RNvNtCsaLbVFTWdKgj_3isa7program5G_LOW"
def hiL : Label := "_RNvNtCsaLbVFTWdKgj_3isa7program6G_HIGH"
def mL : Label := ".LCPI97_0"
def clL : Label := "_RNvNtCskJOmfFTGJj7_8verifier5field9clmul_low"

/-- `e & 0xFFFF`, `e >> 16` and `e`, as the binary computes them. -/
def loS : Sym := .un (.zext .W16) .W32 (.reg .rdi)
def hiS : Sym := .bin .shr .W32 (.un .trunc .W32 (.reg .rdi)) (.lit 16)
def eS : Sym := .un .trunc .W32 (.reg .rdi)

/-- The frame from 104 below the return address (region 0, the pushes and the calls' return addresses), the tables
(regions 1, 2); the indices below `2^16`. -/
def S0 : SState := init [112, 524288, 524288] [(.rsp, .ptr 0 104)] [(loL, 1), (hiL, 2)] [(loS, 65536), (hiS, 65536)]
/-- Past `e < 2^16`'s check: the frame, `G_LOW`. -/
def S1 : SState := init [112, 524288] [(.rsp, .ptr 0 104)] [(loL, 1)] [(eS, 65536)]
/-- Back from the first `clmul_low`: the frame, 16-byte aligned, the matrix (region 1). -/
def SB : SState := ((init [112, 8] [(.rsp, .ptr 0 64)] [(mL, 1)]).withAlign 0 4).withKnownList [⟨1, 0, 8, .lit Mw⟩]
/-- Back from the second: the frame, the matrix stored at 64. -/
def SC : SState := (init [112] [(.rsp, .ptr 0 64)]).withKnownList [⟨0, 64, 8, .lit Mw⟩, ⟨0, 72, 8, .lit Mw⟩]

sym_walk wA := run code jumps [54] 0 S0
sym_walk wZ := run code jumps [] 54 S1
sym_walk wB := run code jumps [] 15 SB
sym_walk wC := run code jumps [] 27 SC

def kept3 : List Reg64 := [.rbp, .r12, .r13]

/-- A quadword reversed, as the binary computes it. -/
def revS (x : Sym) (mv : VSym) : Sym :=
  .un .bswap .W64 (.vlane (.bin (.gf2p8affine 0) .W128 (.lanes4 x (.lit 0) (.lit 0) (.lit 0)) mv) 0)
def mB : VSym := .un (.broadcast 64) .W128 (.lanes4 (.lit Mw) (.lit 0) (.lit 0) (.lit 0))
def mC : VSym := .lanes4 (.lit Mw) (.lit Mw) (.lit 0) (.lit 0)
/-- The matrix's quadword `k` as `wB` stores it. -/
def stS (k : Nat) : Sym := .vlane (.un .low .W128 mB) k

/-- The reduction's `v` from bits 63..126, and the result, as the binary computes them. -/
def vT (h : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 h (.lit 61)) (.bin .shr .W64 h (.lit 62))) (.bin .shr .W64 h (.lit 1))
def outT (h rb : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (vT h) (vT h)) rb)
    (.bin .xor .W64 (.bin .shl .W64 (vT h) (.lit 4)) (.bin .mul .W64 (vT h) (.lit 8)))) (vT h)

def loX : Sym := .loadx 1 0 (.bin .mul .W64 loS (.lit 8)) 8
def hiX : Sym := .loadx 2 0 (.bin .mul .W64 hiS (.lit 8)) 8

theorem wA_ok : (csOk wA.S0 && wA.S0.reg .rdi == some (.reg .rdi) && wA.S0.reg .rsp == some (.ptr 0 104) &&
    wA.S0.mem == [] &&
    wA.S1.reg .rdi == some loX && wA.S1.reg .rsi == some hiX && wA.S1.reg .r14 == some loX &&
    wA.S1.reg .r15 == some hiX && wA.S1.reg .rsp == some (.ptr 0 56) &&
    kept3.all (fun q => wA.S1.reg q == some (.reg q)) && loadSym wA.S1.mem 0 80 8 == .reg .rbx &&
    loadSym wA.S1.mem 0 88 8 == .reg .r14 && loadSym wA.S1.mem 0 96 8 == .reg .r15 &&
    writesWithin wA.S1 [(0, 56, 104)] && wA.S1.regions == [112, 524288, 524288]) = true := by decide +kernel

theorem wZ_ok : (wZ.S0.reg .rax == some (.loadx 1 0 (.bin .mul .W64 eS (.lit 8)) 8) &&
    wZ.S0.reg .rsp == some (.ptr 0 112) && csOk wZ.S0 && wZ.S0.mem == []) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rdi == some (revS (.reg .r14) mB) && wB.S0.reg .rsi == some (revS (.reg .r15) mB) &&
    wB.S0.reg .rbx == some (.reg .rax) && wB.S0.reg .rsp == some (.ptr 0 56) &&
    kept3.all (fun q => wB.S0.reg q == some (.reg q)) && loadSym wB.S0.mem 0 64 8 == stS 0 &&
    loadSym wB.S0.mem 0 72 8 == stS 1 && writesWithin wB.S0 [(0, 56, 80)] && wB.S0.regions == [112, 8]) = true := by
  decide +kernel

theorem wC_ok : (wC.S0.reg .rax == some (outT (revS (.reg .rax) mC) (.reg .rbx)) &&
    wC.S0.reg .rsp == some (.ptr 0 112) && wC.S0.reg .rbx == some (.load 0 80 8) &&
    wC.S0.reg .r14 == some (.load 0 88 8) && wC.S0.reg .r15 == some (.load 0 96 8) &&
    kept3.all (fun q => wC.S0.reg q == some (.reg q)) && wC.S0.mem == []) = true := by decide +kernel

/-! ## Values of the walks' terms -/

section
variable [Labels] (E : Env)

theorem mB_lane : (vlow .W128 (mB.eval E)).extractLsb' 0 64 = BitVec.ofNat 64 Mw := by
  simp only [mB, VSym.eval, Sym.eval]
  decide
theorem mC_lane : (vlow .W128 (mC.eval E)).extractLsb' 0 64 = BitVec.ofNat 64 Mw := by
  simp only [mC, VSym.eval, Sym.eval]
  decide
theorem stS_eval0 : (stS 0).eval E = BitVec.ofNat 64 Mw := by
  simp only [stS, mB, VSym.eval, Sym.eval]
  decide
theorem stS_eval1 : (stS 1).eval E = BitVec.ofNat 64 Mw := by
  simp only [stS, mB, VSym.eval, Sym.eval]
  decide

theorem revS_eval (x : Sym) {mv : VSym} (hm : (vlow .W128 (mv.eval E)).extractLsb' 0 64 = BitVec.ofNat 64 Mw) :
    (revS x mv).eval E = (x.eval E).reverse := by
  show UnOp.apply .bswap .W64 ((VBin.apply (.gf2p8affine 0) .W128 ((VSym.lanes4 x (.lit 0) (.lit 0) (.lit 0)).eval E)
    (mv.eval E)).extractLsb' (64 * 0) 64) = _
  simp only [UnOp.apply, bswapW, low_W64, ext_W64, Nat.mul_zero]
  refine rev_bits _ _ ?_ hm
  rw [lane_vlow _ _ _ (by simp [AvxWidth.bits])]
  have h := lanes4_lane E x (.lit 0) (.lit 0) (.lit 0) (k := 0) (by decide)
  rw [Nat.mul_zero] at h
  exact h

theorem outT_eval (h rb : Sym) :
    (outT h rb).eval E = (((vT h).eval E <<< 1 ^^^ rb.eval E) ^^^ ((vT h).eval E <<< 4 ^^^ (vT h).eval E <<< 3)) ^^^
      (vT h).eval E := by
  simp only [outT, Sym.eval, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  rw [ReduceMap.add_self_shl, show BitVec.ofNat 64 8 = 8#64 from rfl, ReduceMap.mul8_shl]

theorem vT_eval (h : Sym) :
    (vT h).eval E = ((h.eval E) >>> 61 ^^^ (h.eval E) >>> 62) ^^^ (h.eval E) >>> 1 := by
  have hu : ∀ (x : BitVec 64) (n : Nat), x.ushiftRight n = x >>> n := fun _ _ => rfl
  simp only [vT, Sym.eval, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 61) = 61 from rfl,
    show shiftCount .W64 (BitVec.ofNat 64 62) = 62 from rfl, show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl, hu]

theorem lo_toNat : (loS.eval E).toNat = (E.regs .rdi).toNat % 65536 := by
  simp [loS, Sym.eval, UnOp.apply, low, ext, Width.bits]
  omega

theorem e_toNat : (eS.eval E).toNat = (E.regs .rdi).toNat % 2 ^ 32 := by
  simp [eS, Sym.eval, UnOp.apply, low, ext, Width.bits]
  omega

theorem hi_toNat : (hiS.eval E).toNat = (E.regs .rdi).toNat % 2 ^ 32 / 65536 := by
  simp [hiS, Sym.eval, UnOp.apply, BinOp.apply, low, ext, Width.bits, shiftCount, shiftMask]
  omega

end

theorem eq32 (x y : BitVec 64) : (low .W32 x == low .W32 y) = decide (x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp [low, Width.bits]

theorem ult32 (x y : BitVec 64) : (low .W32 x).ult (low .W32 y) = decide (x.toNat % 2 ^ 32 < y.toNat % 2 ^ 32) := by
  simp [low, Width.bits, BitVec.ult]

section
variable [Labels] (E : Env)

/-- `e >> 16 == 0`. -/
theorem hz_eval : (SBool.cmp .eq .W32 hiS (.lit 0)).eval E = decide ((E.regs .rdi).toNat % 2 ^ 32 / 65536 = 0) := by
  show (low .W32 (hiS.eval E) == low .W32 (BitVec.ofNat 64 0)) = _
  rw [eq32, hi_toNat]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  congr 1
  apply propext
  omega

/-- `e > 0xFFFF`. -/
theorem ja_eval : ((SBool.cmp .ult .W32 (.reg .rdi) (.lit 65535)).not.and
    (SBool.cmp .eq .W32 (.reg .rdi) (.lit 65535)).not).eval E = decide (65535 < (E.regs .rdi).toNat % 2 ^ 32) := by
  show (!((low .W32 (E.regs .rdi)).ult (low .W32 (BitVec.ofNat 64 65535))) &&
    !(low .W32 (E.regs .rdi) == low .W32 (BitVec.ofNat 64 65535))) = _
  rw [ult32, eq32]
  simp only [BitVec.toNat_ofNat]
  by_cases h : 65535 < (E.regs .rdi).toNat % 2 ^ 32
  · simp [h, show ¬(E.regs .rdi).toNat % 2 ^ 32 < 65535 by omega,
      show ¬(E.regs .rdi).toNat % 2 ^ 32 = 65535 by omega]
  · simp only [h, decide_false]
    by_cases h' : (E.regs .rdi).toNat % 2 ^ 32 = 65535
    · simp [h']
    · simp [show (E.regs .rdi).toNat % 2 ^ 32 < 65535 by omega]

end

/-! ## The contract -/

def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 104
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdi).toNat % 2 ^ 32

theorem fk (m : MachineData) : F m + BitVec.ofNat 64 104 = rspOf m := BitVec.sub_add_cancel _ _

def mBytes : List UInt8 := [1, 2, 4, 8, 16, 32, 64, 128]
theorem m_known : knownOk 1 mBytes [⟨1, 0, 8, .lit Mw⟩] = true := by decide

section
variable [Host]

def loT : BitVec 64 := (Labels.label loL).toBitVec
def hiT : BitVec 64 := (Labels.label hiL).toBitVec
def mT : BitVec 64 := (Labels.label mL).toBitVec

def gLo (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (loT + BitVec.ofNat 64 (8 * i))
def gHi (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (hiT + BitVec.ofNat 64 (8 * i))
def aOf (m : MachineData) : BitVec 64 := gLo m (eOf m % 65536)
def bOf (m : MachineData) : BitVec 64 := gHi m (eOf m / 65536)

/-- `g_pow(e)` as the Rust reads its tables: `G_LOW[e]`, or `G_LOW[e & 0xFFFF] * G_HIGH[e >> 16]` in `K`. -/
def gpowM (m : MachineData) : BitVec 64 :=
  if eOf m / 65536 = 0 then gLo m (eOf m) else XmulXAt.mulF64 (aOf m) (bOf m)

/-- The precondition: the stack (104 bytes below the return address, which `clmul_low`'s frames use) aligned as at a
call, the tables and the matrix's bytes data memory, apart, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  kLo : 104 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (F m) 112
  kNw : NoWrap (F m) 112
  lMap : Mapped m.dmem loT 524288
  lNw : NoWrap loT 524288
  hMap : Mapped m.dmem hiT 524288
  hNw : NoWrap hiT 524288
  mAt : BytesAt m.dmem mT mBytes
  mNw : NoWrap mT 8
  lk : Apart loT 524288 (F m) 112
  hk : Apart hiT 524288 (F m) 112
  mF : Apart mT 8 (F m) 112
  lh : Apart loT 524288 hiT 524288

/-- The postcondition: `g_pow(e)`; every byte but the stack's kept; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = gpowM m ∧ SameOutside m.dmem m'.dmem (InRange (F m) 104) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

theorem f_nat {m : MachineData} (hpre : Pre m) : (F m).toNat + 104 = (rspOf m).toNat := by
  have h := hpre.kLo
  unfold F
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem kept3_cs : ∀ r ∈ kept3, calleeSaved r = true := by
  intro r hr
  simp only [kept3, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> rfl

/-- Back from the second `clmul_low`. -/
structure AtC (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  rax : st.data.regs.get64 .rax = (BitVec.clmul (aOf m).reverse (bOf m).reverse).extractLsb' 0 64
  rbx : st.data.regs.get64 .rbx = (BitVec.clmul (aOf m) (bOf m)).extractLsb' 0 64
  rsp : rspOf st.data = F m + BitVec.ofNat 64 64
  w64 : word st.data.dmem (F m + BitVec.ofNat 64 64) = BitVec.ofNat 64 Mw
  w72 : word st.data.dmem (F m + BitVec.ofNat 64 72) = BitVec.ofNat 64 Mw
  w80 : word st.data.dmem (F m + BitVec.ofNat 64 80) = m.regs.get64 .rbx
  w88 : word st.data.dmem (F m + BitVec.ofNat 64 88) = m.regs.get64 .r14
  w96 : word st.data.dmem (F m + BitVec.ofNat 64 96) = m.regs.get64 .r15
  w104 : word st.data.dmem (F m + BitVec.ofNat 64 104) = word m.dmem (rspOf m)
  cs : ∀ r ∈ kept3, st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  frame : SameOutside m.dmem st.data.dmem (InRange (F m) 104)
  kept : Kept m.dmem st.data.dmem
  hi : eOf m / 65536 ≠ 0

/-- **The end**: the reversal of the second product, the reduction, the pops. -/
theorem stepC {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hH : AtC k m st) :
    Eventually (step1 Host.exe) (Ret m) st := by
  have hmK : Mapped st.data.dmem (F m) 112 := hpre.kMap.of_kept hH.kept
  let E := Env.ofMachine st.data [(F m, 112)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmK, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SC st.data := by
    have h0 : Match E (init [112] [(.rsp, .ptr 0 64)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 64).symm, trivial⟩ trivial trivial trivial
    refine h0.withKnownWords ?_
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨rfl, F m, 112, rfl, hmK.shift (by decide), hH.w64⟩
    · exact ⟨rfl, F m, 112, rfl, hmK.shift (by decide), hH.w72⟩
  have hok := wC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hax, hsp⟩, hbx⟩, h14⟩, h15⟩, hk3⟩, hmem⟩ := hok
  refine walk_then hp wC hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hL : ∀ o, o + 8 ≤ 112 → (Sym.load 0 o 8).eval E = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmK ho
  have hpc'' : st'.pc = Int64.ofBitVec ((Sym.load 0 104 8).eval E) := hpc'
  have hred := red_eq (aOf m) (bOf m)
  simp only at hred
  refine ⟨by rw [hpc'', hL 104 (by decide), hH.w104]; rfl, ?_, ?_, hd ▸ hH.frame, fun r hr => ?_, hd ▸ hH.kept,
    hm'.df.trans hH.df⟩
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (r := 0) (sz := 112) rfl 112).trans ?_
    rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [hm'.regs .rax _ hax, outT_eval, vT_eval, revS_eval E _ (mC_lane E), show (Sym.reg .rax).eval E = _ from hH.rax,
      show (Sym.reg .rbx).eval E = _ from hH.rbx, rev_clmul, hred]
    simp only [gpowM, hH.hi, ↓reduceIte]
  · have hcases : r = .rbx ∨ r = .r14 ∨ r = .r15 ∨ r ∈ kept3 := by cases r <;> simp_all [calleeSaved, kept3]
    rcases hcases with rfl | rfl | rfl | hmem3
    · rw [hm'.regs .rbx _ hbx, hL 80 (by decide), hH.w80]
    · rw [hm'.regs .r14 _ h14, hL 88 (by decide), hH.w88]
    · rw [hm'.regs .r15 _ h15, hL 96 (by decide), hH.w96]
    · exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hmem3))).trans (hH.cs r hmem3)

/-- Back from the first `clmul_low`. -/
structure AtB (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 15)
  rax : st.data.regs.get64 .rax = (BitVec.clmul (aOf m) (bOf m)).extractLsb' 0 64
  r14 : st.data.regs.get64 .r14 = aOf m
  r15 : st.data.regs.get64 .r15 = bOf m
  rsp : rspOf st.data = F m + BitVec.ofNat 64 64
  w80 : word st.data.dmem (F m + BitVec.ofNat 64 80) = m.regs.get64 .rbx
  w88 : word st.data.dmem (F m + BitVec.ofNat 64 88) = m.regs.get64 .r14
  w96 : word st.data.dmem (F m + BitVec.ofNat 64 96) = m.regs.get64 .r15
  w104 : word st.data.dmem (F m + BitVec.ofNat 64 104) = word m.dmem (rspOf m)
  cs : ∀ r ∈ kept3, st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  frame : SameOutside m.dmem st.data.dmem (InRange (F m) 104)
  kept : Kept m.dmem st.data.dmem
  hi : eOf m / 65536 ≠ 0

omit [Host] in
theorem fc (m : MachineData) : F m + BitVec.ofNat 64 56 - BitVec.ofNat 64 48 = F m + BitVec.ofNat 64 8 := by
  rw [show (56 : Nat) = 8 + 48 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

/-- **The reversals and the second product**: the operands reversed, the matrix stored, `clmul_low` of them. -/
theorem stepB {k : Nat} (hp : Placed code k) (hcl : Spec (Labels.label clL) ClmulLow.Pre ClmulLow.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hH : AtB k m st) :
    Eventually (step1 Host.exe) (Ret m) st := by
  have hk := f_nat hpre
  have hal := hpre.al
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hmK : Mapped st.data.dmem (F m) 112 := hpre.kMap.of_kept hH.kept
  have hmM : BytesAt st.data.dmem mT mBytes := hpre.mAt.of_sameOutside hH.frame fun i hi => by
    have h := hpre.mF.symm.notIn hpre.kNw hpre.mNw (n := 104) (o := 0) (w := 8) (by decide) (by decide)
      (show i < 8 from hi)
    rwa [BitVec.add_zero] at h
  let E := Env.ofMachine st.data [(F m, 112), (mT, 8)] (fun _ => 0) (Host.addrOf (k + 27)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmK, hpre.kNw⟩, ⟨Mapped.of_bytesAt hmM, hpre.mNw⟩, trivial⟩
    (by simp [E, hpre.mF.symm])
  have hm : Match E SB st.data := by
    have h0 : Match E (init [112, 8] [(.rsp, .ptr 0 64)] [(mL, 1)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 64).symm, trivial⟩ ⟨rfl, trivial⟩
        trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) ?_).withKnownTable (r := 1) ?_ m_known
    · rw [Env.base_eq (b := F m) (n := 112) rfl]
      show (F m).toNat % 16 = 0
      omega
    · rw [Env.base_eq (b := mT) (n := 8) rfl]
      exact hmM
  have hok := wB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hbx⟩, hsp⟩, hk3⟩, h64⟩, h72⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wB hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m + BitVec.ofNat 64 56) (80 - 56)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 112) (lo := 56) (hi := 80) rfl (hpre.kNw.mono (by decide))
      (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hw1 : ∀ o, o + 8 ≤ 112 → word st1.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wB.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 112) (by rw [hr]; rfl) rfl ho
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 56 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 56)
  have hdi1 : st1.data.regs.get64 .rdi = (aOf m).reverse := (hm1.regs .rdi _ hdi).trans
    ((revS_eval E _ (mB_lane E)).trans (by rw [show (Sym.reg .r14).eval E = _ from hH.r14]))
  have hsi1 : st1.data.regs.get64 .rsi = (bOf m).reverse := (hm1.regs .rsi _ hsi).trans
    ((revS_eval E _ (mB_lane E)).trans (by rw [show (Sym.reg .r15).eval E = _ from hH.r15]))
  have hFc : ClmulLow.F st1.data = F m + BitVec.ofNat 64 8 := by
    unfold ClmulLow.F
    rw [hsp1, fc]
  have hpre1 : ClmulLow.Pre st1.data := by
    refine ⟨?_, ?_⟩
    · rw [hFc]; exact ((hpre.kMap.shift (o := 8) (n' := 56) (by decide)).of_kept (hH.kept.trans hk1))
    · rw [hFc]; exact hpre.kNw.shift (by decide) (by decide)
  refine call_leaf hpc1 hcl hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hax2, hf2, hsv2⟩ := hQ
  rw [hFc] at hf2
  have hst : ∀ o, 56 ≤ o → o + 8 ≤ 112 → word st2.data.dmem (F m + BitVec.ofNat 64 o) =
      word st1.data.dmem (F m + BitVec.ofNat 64 o) := fun o h1 h2 => hf2.word fun i hi => by range_omega
  have hst' : ∀ o, 80 ≤ o → o + 8 ≤ 112 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o h1 h2 => hf1.word fun i hi => by range_omega
  refine stepC hp hpre st2 ⟨hpc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, hH.hi⟩
  · rw [hax2, hdi1, hsi1]
  · exact (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hbx).trans hH.rax)
  · rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [hst 64 (by decide) (by decide), hw1 64 (by decide), h64, stS_eval0]
  · rw [hst 72 (by decide) (by decide), hw1 72 (by decide), h72, stS_eval1]
  · rw [hst 80 (by decide) (by decide), hst' 80 (by decide) (by decide), hH.w80]
  · rw [hst 88 (by decide) (by decide), hst' 88 (by decide) (by decide), hH.w88]
  · rw [hst 96 (by decide) (by decide), hst' 96 (by decide) (by decide), hH.w96]
  · rw [hst 104 (by decide) (by decide), hst' 104 (by decide) (by decide), hH.w104]
  · exact (hsv2.1 r (kept3_cs r hr)).trans ((hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hr))).trans
      (hH.cs r hr))
  · exact hsv2.2.2.trans (hm1.df.trans hH.df)
  · refine (hH.frame.trans (hf1.trans hf2)).mono fun p h => ?_
    rcases h with h | h | h
    · exact h
    · exact h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)
    · exact h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)
  · exact hH.kept.trans (hk1.trans hsv2.2.1)

/-- **The contract**: placed anywhere, `g_pow` returns `g^e` as the Rust reads its tables. -/
theorem spec {k : Nat} (hp : Placed code k) (hcl : Spec (Labels.label clL) ClmulLow.Pre ClmulLow.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hk := f_nat hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hl := (m.regs.get64 .rdi).isLt
  simp only [Width.bits] at hl
  let E := Env.ofMachine m [(F m, 112), (loT, 524288), (hiT, 524288)] (fun _ => 0) (Host.addrOf (k + 15)).toBitVec
  have hwf : E.WF := Env.wf_of
    ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.lMap, hpre.lNw⟩, ⟨hpre.hMap, hpre.hNw⟩, trivial⟩
    (by simp [E, hpre.lk.symm, hpre.hk.symm, hpre.lh])
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 104).trans (fk m)).symm, trivial⟩
      ⟨rfl, rfl, trivial⟩
      ⟨by show (loS.eval E).toNat < 65536; rw [lo_toNat]; omega,
        by show (hiS.eval E).toNat < 65536; rw [hi_toNat]; omega, trivial⟩ trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcs0, hdi0⟩, hsp0⟩, hm0⟩, hdi1⟩, hsi1⟩, h141⟩, h151⟩, hsp1⟩, hk31⟩,
    hbx1⟩, h14w⟩, h15w⟩, hww1⟩, hr1⟩ := hok
  have hlo : (BinOp.apply .mul .W64 (loS.eval E) (BitVec.ofNat 64 8)).toNat = 8 * (eOf m % 65536) := by
    have h := lo_toNat E
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [h]
    unfold eOf
    show (m.regs.get64 .rdi).toNat % 65536 * 8 % 2 ^ 64 = 8 * ((m.regs.get64 .rdi).toNat % 2 ^ 32 % 65536)
    omega
  have hhi : (BinOp.apply .mul .W64 (hiS.eval E) (BitVec.ofNat 64 8)).toNat = 8 * (eOf m / 65536) := by
    have h := hi_toNat E
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [h]
    unfold eOf
    show (m.regs.get64 .rdi).toNat % 2 ^ 32 / 65536 * 8 % 2 ^ 64 = 8 * ((m.regs.get64 .rdi).toNat % 2 ^ 32 / 65536)
    omega
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st ⟨hm1, hc, hpc⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- `e >= 2^16` with `e >> 16 = 0`: impossible.
    exfalso
    have h1 : ((SBool.cmp .ult .W32 (.reg .rdi) (.lit 65535)).not.and
      (SBool.cmp .eq .W32 (.reg .rdi) (.lit 65535)).not).eval E = true := hc.1
    have h2 : (SBool.cmp .eq .W32 hiS (.lit 0)).eval E = true := hc.2.1
    rw [ja_eval] at h1
    rw [hz_eval] at h2
    have h1' := of_decide_eq_true h1
    have h2' := of_decide_eq_true h2
    omega
  · -- `e < 2^16`: `G_LOW[e]`.
    have h2 : (SBool.cmp .eq .W32 hiS (.lit 0)).eval E = true := hc.2.1
    rw [hz_eval] at h2
    have h2e : eOf m / 65536 = 0 := of_decide_eq_true h2
    have hd : st.data.dmem = m.dmem := Match.dmem_eq hm1 hwf hm0
    have hdi : st.data.regs.get64 .rdi = m.regs.get64 .rdi := hm1.regs .rdi _ hdi0
    have hsp : rspOf st.data = F m + BitVec.ofNat 64 104 := (hm1.regs .rsp _ hsp0).trans (eval_ptr rfl 104)
    let E1 := Env.ofMachine st.data [(F m, 112), (loT, 524288)] (fun _ => 0) 0
    have hK1 : Mapped st.data.dmem (F m) 112 := by rw [hd]; exact hpre.kMap
    have hL1 : Mapped st.data.dmem loT 524288 := by rw [hd]; exact hpre.lMap
    have hwf1 : E1.WF := Env.wf_of ⟨⟨hK1, hpre.kNw⟩, ⟨hL1, hpre.lNw⟩, trivial⟩
      (by simp [E1, hpre.lk.symm])
    have hm2 : Match E1 S1 st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 104).symm, trivial⟩ ⟨rfl, trivial⟩
        ⟨by show (eS.eval E1).toNat < 65536; rw [e_toNat]; show (st.data.regs.get64 .rdi).toNat % 2 ^ 32 < 65536
            rw [hdi]; unfold eOf at h2e; omega, trivial⟩ trivial
    have hok := wZ_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hax, hspZ⟩, hcsZ⟩, hmZ⟩ := hok
    refine walk_then hp wZ hwf1 (by walk_ret) hpc hm2 ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
    have hd' : st'.data.dmem = m.dmem := (Match.dmem_eq hm' hwf1 hmZ).trans hd
    have hpc'' : st'.pc = Int64.ofBitVec ((Sym.load 0 104 8).eval E1) := hpc'
    refine ⟨?_, ?_, ?_, by rw [hd']; exact fun _ _ => rfl, fun r hr => (hm'.calleeSaved hcsZ r hr).trans
      (hm1.calleeSaved hcs0 r hr), hd' ▸ Kept.refl _, hm'.df.trans hm1.df⟩
    · rw [hpc'', show (Sym.load 0 104 8).eval E1 = E1.load 0 104 8 from rfl,
        load_eq (r := 0) rfl hK1 (by decide), hd, fk]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hspZ]
      refine (eval_ptr (env := E1) (r := 0) (sz := 112) rfl 112).trans ?_
      rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hm'.regs .rax _ hax]
      have he : (BinOp.apply .mul .W64 (eS.eval E1) (BitVec.ofNat 64 8)).toNat = 8 * eOf m := by
        have h := e_toNat E1
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [h]
        show (st.data.regs.get64 .rdi).toNat % 2 ^ 32 * 8 % 2 ^ 64 = 8 * eOf m
        rw [hdi]
        unfold eOf
        omega
      show E1.load 1 (0 + (BinOp.apply .mul .W64 (eS.eval E1) (BitVec.ofNat 64 8)).toNat) 8 = _
      rw [he, Nat.zero_add, load_eq (r := 1) rfl hL1 (by omega), hd]
      simp only [gpowM, h2e, ↓reduceIte]
      rfl
  · -- `e >= 2^16`: the first product.
    have h2 : (SBool.cmp .eq .W32 hiS (.lit 0)).eval E = false := hc.1
    rw [hz_eval] at h2
    have hhi0 : eOf m / 65536 ≠ 0 := of_decide_eq_false h2
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (F m + BitVec.ofNat 64 56) (104 - 56)) :=
      hm1.sameOutside_range hwf hww1 (r := 0) (sz := 112) (lo := 56) (hi := 104) rfl (hpre.kNw.mono (by decide))
        (by decide)
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hw1 : ∀ o, o + 8 ≤ 112 →
        word st1.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 112) (by rw [hr1]; rfl) rfl ho
    have hsp1' : rspOf st1.data = F m + BitVec.ofNat 64 56 := (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 56)
    have hloX : loX.eval E = aOf m := by
      show E.load 1 (0 + (BinOp.apply .mul .W64 (loS.eval E) (BitVec.ofNat 64 8)).toNat) 8 = _
      rw [hlo, Nat.zero_add, load_eq (r := 1) rfl hpre.lMap (by omega)]
      rfl
    have hhiX : hiX.eval E = bOf m := by
      show E.load 2 (0 + (BinOp.apply .mul .W64 (hiS.eval E) (BitVec.ofNat 64 8)).toNat) 8 = _
      rw [hhi, Nat.zero_add, load_eq (r := 2) rfl hpre.hMap (by unfold eOf; omega)]
      rfl
    have hFc : ClmulLow.F st1.data = F m + BitVec.ofNat 64 8 := by
      unfold ClmulLow.F
      rw [hsp1', fc]
    have hpre1 : ClmulLow.Pre st1.data := by
      refine ⟨?_, ?_⟩
      · rw [hFc]; exact (hpre.kMap.shift (o := 8) (n' := 56) (by decide)).of_kept hk1
      · rw [hFc]; exact hpre.kNw.shift (by decide) (by decide)
    refine call_leaf hpc1 hcl hpre1 fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨hax2, hf2, hsv2⟩ := hQ
    rw [hFc] at hf2
    have hst : ∀ o, 56 ≤ o → o + 8 ≤ 112 → word st2.data.dmem (F m + BitVec.ofNat 64 o) =
        word st1.data.dmem (F m + BitVec.ofNat 64 o) := fun o h1 h2 => hf2.word fun i hi => by range_omega
    refine stepB hp hcl hpre st2 ⟨hpc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, hhi0⟩
    · rw [hax2, hm1.regs .rdi _ hdi1, hm1.regs .rsi _ hsi1, hloX, hhiX]
    · exact (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ h141).trans hloX)
    · exact (hsv2.1 .r15 rfl).trans ((hm1.regs .r15 _ h151).trans hhiX)
    · rw [hsp2, hsp1', BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hst 80 (by decide) (by decide), hw1 80 (by decide), hbx1]
      rfl
    · rw [hst 88 (by decide) (by decide), hw1 88 (by decide), h14w]
      rfl
    · rw [hst 96 (by decide) (by decide), hw1 96 (by decide), h15w]
      rfl
    · rw [hst 104 (by decide) (by decide), hf1.word fun i hi => by range_omega, fk]
    · exact (hsv2.1 r (kept3_cs r hr)).trans (hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk31 r hr)))
    · exact hsv2.2.2.trans hm1.df
    · refine (hf1.trans hf2).mono fun p h => ?_
      rcases h with h | h
      · exact h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)
      · exact h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)
    · exact hk1.trans hsv2.2.1

end
