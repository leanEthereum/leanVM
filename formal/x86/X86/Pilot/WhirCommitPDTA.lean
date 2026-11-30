module

public import X86.Pilot.WhirCommitPDTKit2
public import X86.Pilot.WhirCommitPDTNum
public import X86.Pilot.WhirCommitPDTWalks
public import X86.Pilot.WhirCommitPDSB
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: `top_layers`' constants

`runS_eq`, `nrS_eval`: `run` and `n_runs` as `z328` computes them. `W352`: past the division `len / slab`, the
constants stored but `n_runs` at `G + 72` (`tT0`). `tA1`: `T328` to `W352` (`z328`, the division).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

/-- `run` from `g`, as `runS` evaluates. -/
def runF (x : BitVec 64) : BitVec 64 :=
  if !(CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 16384) x) (BitVec.ofNat 64 65)) then
    BinOp.apply .shr .W64 (BitVec.ofNat 64 16384) x else BitVec.ofNat 64 64

/-- `run - 1` from `g`, as `rm1S` evaluates. -/
def rm1F (x : BitVec 64) : BitVec 64 :=
  if !(CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 16384) x) (BitVec.ofNat 64 65)) then
    BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 16384) x) (BitVec.ofNat 64 18446744073709551615)
  else BinOp.apply .add .W64 (BitVec.ofNat 64 64) (BitVec.ofNat 64 18446744073709551615)

theorem runS_eq [Labels] (E : Env) : runS.eval E = runF (tgS.eval E) := rfl
theorem rm1S_eq [Labels] (E : Env) : rm1S.eval E = rm1F (tgS.eval E) := rfl

theorem runF_tab : ∀ g < 8, runF (BitVec.ofNat 64 g) = BitVec.ofNat 64 (2 ^ (14 - g)) := by decide +kernel
theorem rm1F_tab : ∀ g < 8, rm1F (BitVec.ofNat 64 g) = BitVec.ofNat 64 (2 ^ (14 - g) - 1) := by decide +kernel

theorem nrS_eq [Labels] (E : Env) : nrS.eval E = BinOp.apply .sub .W64 (BinOp.apply .sub .W64
    (BinOp.apply .shr .W64 (E.regs .r8) (UnOp.apply .tzcnt .W64 (runF (tgS.eval E))))
    (BitVec.ofNat 64 18446744073709551615)) (if CmpOp.apply .ult .W64 (BinOp.apply .and .W64 (rm1F (tgS.eval E))
      (E.regs .r8)) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) := rfl

theorem shr_ofNat {x s : Nat} (hx : x < 2 ^ 64) (hs : s < 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (x / 2 ^ s) := by
  have hsc : shiftCount .W64 (BitVec.ofNat 64 s) = s := by
    unfold shiftCount shiftMask
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, hsc]
  rw [show (BitVec.ofNat 64 x).ushiftRight s = BitVec.ofNat 64 x >>> s from rfl, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

theorem and_mask {x s : Nat} (hx : x < 2 ^ 64) (hs : s < 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 (2 ^ s - 1)) (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x % 2 ^ s) := by
  have hp : 2 ^ s < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ s - 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt hx, Nat.and_comm,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx)]

/-- `ceil(x / 2^s)` by a shift and the remainder's test. -/
theorem ceil_pow (x s : Nat) :
    (x + 2 ^ s - 1) / 2 ^ s = x / 2 ^ s + (if x % 2 ^ s = 0 then 0 else 1) := by
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  have h := Nat.div_add_mod x (2 ^ s)
  have hl := Nat.mod_lt x hp
  have hc : x / 2 ^ s * 2 ^ s = 2 ^ s * (x / 2 ^ s) := Nat.mul_comm _ _
  have h1 : (x / 2 ^ s + 1) * 2 ^ s = 2 ^ s * (x / 2 ^ s) + 2 ^ s := by rw [Nat.add_mul, Nat.one_mul, hc]
  have h2 : (x / 2 ^ s + 1 + 1) * 2 ^ s = 2 ^ s * (x / 2 ^ s) + 2 ^ s + 2 ^ s := by rw [Nat.add_mul, Nat.one_mul, h1]
  split
  · rw [Nat.add_zero]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem nr_val {s x : Nat} (hs : s < 64) (hx : x < 2 ^ 62) :
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 s))
      (BitVec.ofNat 64 18446744073709551615)) (if CmpOp.apply .ult .W64 (BinOp.apply .and .W64
        (BitVec.ofNat 64 (2 ^ s - 1)) (BitVec.ofNat 64 x)) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1
      else BitVec.ofNat 64 0) = BitVec.ofNat 64 ((x + 2 ^ s - 1) / 2 ^ s) := by
  rw [shr_ofNat (by omega) hs, and_mask (by omega) hs, ceil_pow]
  have hq : x / 2 ^ s < 2 ^ 62 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  have hr : x % 2 ^ s < 2 ^ 62 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
  have hcmp : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (x % 2 ^ s)) (BitVec.ofNat 64 1) = decide (x % 2 ^ s = 0) := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show x % 2 ^ s < 2 ^ 64 by omega)]
    by_cases h : x % 2 ^ s = 0 <;> simp [h] <;> omega
  rw [hcmp]
  apply BitVec.eq_of_toNat_eq
  by_cases h : x % 2 ^ s = 0
  · simp only [h, decide_true, ↓reduceIte, Nat.add_zero, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    omega

/-- `n_runs` as `nrS` evaluates: `ceil(slab / run)`. -/
theorem nrS_eval [Labels] (E : Env) {g x : Nat} (hg : tgS.eval E = BitVec.ofNat 64 g) (hg7 : g ≤ 7)
    (h8 : E.regs .r8 = BitVec.ofNat 64 x) (hx : x < 2 ^ 62) :
    nrS.eval E = BitVec.ofNat 64 ((x + 2 ^ (14 - g) - 1) / 2 ^ (14 - g)) := by
  rw [nrS_eq, hg, runF_tab g (by omega), rm1F_tab g (by omega), h8, tz2 _ (by omega)]
  exact nr_val (by omega) hx

end

end X86.Pilot.WhirCommit
