module

public import X86.Pilot.LayoutBuildSplitFe
public import X86.Spec.Kit
public import X86.Code.F.Layout_build_449cb0cf
public import X86.Sym

/-!
# `cpu::layout::build`: the output lanes' and spare runs' loops, shared facts

`x & -2^k` rounds down to a multiple of `2^k` (`andNeg`); the loops' heads `At173 i` (output lane `i`'s window next)
and `At200 j` (spare run `j`'s next).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

theorem andMask {x k : Nat} (hk : k ≤ 64) (hx : x < 2 ^ 64) : x &&& (2 ^ 64 - 2 ^ k) = x / 2 ^ k * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e : 2 ^ 64 - 2 ^ k = (2 ^ (64 - k) - 1) * 2 ^ k := by
    rw [Nat.sub_mul, ← Nat.pow_add, Nat.one_mul, Nat.sub_add_cancel hk]
  rw [Nat.testBit_and, e, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h1 : k ≤ i
  · rw [Nat.sub_add_cancel h1]
    by_cases h2 : i < 64
    · simp [h1, show i - k < 64 - k by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide)
        (by omega)))
      simp [this]
  · simp [h1]

/-- **`x & -2^k`**: `x` rounded down to a multiple of `2^k`. -/
theorem andNeg {x k : Nat} (hk : k < 64) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x &&& -BitVec.ofNat 64 (2 ^ k) = BitVec.ofNat 64 (x / 2 ^ k * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hp : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  have hp0 : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [BitVec.toNat_and, BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by omega), andMask (by omega) hx,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self x _) hx)]

section
variable [AllocModel] [XHostV]

/-- **The output lanes' loop** (directive 173) at lane `i`: RAX `-steps`, RCX the lanes' words left, RDX lane `i`'s
run of `virt`, RSI the column bound's count, RDI past entry `106 + i`'s pointer. -/
structure At173 (D k : Nat) (m : MachineData) (G Q Wp P : BitVec 64) (cap i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 173)
  i_lt : i < lanes
  rsp : rspOf st.data = F m
  rax : reg st.data .rax = -BitVec.ofNat 64 (steps m)
  rcx : reg st.data .rcx = BitVec.ofNat 64 ((lanes - i) * steps m)
  rdx : reg st.data .rdx = P + BitVec.ofNat 64 (8 * (i * steps m))
  rsi : reg st.data .rsi = BitVec.ofNat 64 (53 - i)
  rdi : reg st.data .rdi = Wp + BitVec.ofNat 64 (16 * (outCol + i) + 8)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (steps m)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (8 * steps m)
  r9 : reg st.data .r9 = Wp
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tau m 5 % 64)
  r13 : reg st.data .r13 = layP m
  fw : WordsAt st.data.dmem (F m) (L14w m G ++ LOw m ++ LSw m Q Wp ++ LPw m P cap)
  win : WinsW st.data.dmem Wp (winV m Q P i false 0) (ncol m)
  capB : lanes * steps m ≤ cap ∧ cap * 8 < 2 ^ 63
  pZ : ∀ t < lanes * steps m, word st.data.dmem (P + BitVec.ofNat 64 (8 * t)) = 0
  kk : MK D m G Q (bs3 m G Q Wp ++ [(P, 8 * cap)]) st.data

/-- **The spare runs' loop** (directive 200) at run `j`: RAX its first word's address, RCX the runs' words left, RDX
a run's bytes, RSI `j`, R8 the execution. -/
structure At200 (D k : Nat) (m : MachineData) (G Q Wp P : BitVec 64) (cap j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 200)
  j_lt : j < nSpare (nv m) (steps m)
  rsp : rspOf st.data = F m
  rax : reg st.data .rax = Q + BitVec.ofNat 64 (8 * (wpos0 (nv m) (ncol m) 4 + slots * steps m + j * steps m))
  rcx : reg st.data .rcx = BitVec.ofNat 64 ((nSpare (nv m) (steps m) - j) * steps m)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (steps m)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (8 * steps m)
  rsi : reg st.data .rsi = BitVec.ofNat 64 j
  r8 : reg st.data .r8 = execP m
  r9 : reg st.data .r9 = Wp
  r13 : reg st.data .r13 = layP m
  fw : WordsAt st.data.dmem (F m) (L14w m G ++ LOw m ++ LSw m Q Wp ++ LPw m P cap)
  win : WinsW st.data.dmem Wp (winV m Q P lanes true j) (ncol m)
  capB : lanes * steps m ≤ cap ∧ cap * 8 < 2 ^ 63
  pZ : ∀ t < lanes * steps m, word st.data.dmem (P + BitVec.ofNat 64 (8 * t)) = 0
  kk : MK D m G Q (bs3 m G Q Wp ++ [(P, 8 * cap)]) st.data

end

end

end X86.Pilot.LayoutBuild
