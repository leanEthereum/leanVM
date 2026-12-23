module

public import ProverAsm.Layout.X64.Build.D4Panic
public import ProverAsm.Layout.X64.Build.D5Cuts
public import ProverAsm.Commit.X64.Arith

/-!
# S5's and D5's panics are unreachable

A walk of S5 or D5 reaches a panic only by a leaf whose conditions are one of `panicsD5`'s (`stopPanic`,
`stop_panic`). Each is false:

- `div5_false`: `num_threads() * 32` is not `0`: the workers' count `T = g 84 + g 85` is at least `1` and below
  `2^32` (`TopologyAt`), so the product does not wrap;
- `threads5_false`: `n & n = 0` makes `n = 0`, below `1`, where `n` is the workers' count;
- `w5_false`: the chunk width (ghost 246) is not `0`;
- `start5_false`: task `c` below `⌈len / w⌉` starts below `len`, at most `bytecode_count`'s length;
- `idx5_false`: a slot's counter is below `g_powers`' length (ghost 26);
- `slot5_false`: before the chunk's end the next slot is below `bytecode_count`'s length (ghost 256).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Commit.X64 (add_toNat shl5_toNat eq_toNat ult_toNat)

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

/-- **`num_threads() * 32` is not `0`**: the workers' count `T` (ghosts 84 and 85) is in `[1, 2^32)`. -/
theorem div5_false {T : Nat} (hT : (env.vars 84).toNat + (env.vars 85).toNat = T) (h1 : 1 ≤ T)
    (h32 : T < 2 ^ 32) : ¬ (∀ c ∈ pDiv5, c.1.eval env = c.2) := fun hc => by
  have h := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval] at h
  have hadd : (BinOp.apply .add .W64 (env.vars 85) (env.vars 84)).toNat = T := by
    rw [add_toNat (by omega)]
    omega
  rw [eq_toNat, shl5_toNat (by rw [hadd]; omega), hadd] at h
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq] at h
  omega

/-- **A worker exists**: `n & n = 0` and `n` neither below `1` nor `1` contradict, `n` the workers' count. -/
theorem threads5_false : ¬ (∀ c ∈ pThreads5, c.1.eval env = c.2) := fun hc => by
  have h1 := hc _ List.mem_cons_self
  have h2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, beq_iff_eq,
    BitVec.and_self] at h1 h2
  rw [BitVec.add_comm, h1] at h2
  exact absurd h2 (by decide)

/-- **The chunk width is not `0`.** -/
theorem w5_false (h : env.vars 246 ≠ 0) : ¬ (∀ c ∈ pW5, c.1.eval env = c.2) := fun hc => by
  have h1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, beq_iff_eq,
    BitVec.and_self] at h1
  exact h h1

/-- `⌈len / w⌉` by the quotient `q` and remainder `r` of `len` by `w > 0`: `q`, plus `1` when `r ≠ 0`. -/
theorem tasksI5_toNat {len w : Nat} (hw : 0 < w) (hl : len < 2 ^ 64) (h250 : (env.vars 250).toNat = len / w)
    (h251 : (env.vars 251).toNat = len % w) :
    (tasksI5.eval env).toNat = if len % w = 0 then len / w else len / w + 1 := by
  have hm : BitVec.ofNat 64 18446744073709551615 = -1#64 := by decide
  simp only [tasksI5, Sym.eval, BinOp.apply, CmpOp.apply, SBool.eval, low_W64, ext_W64, hm, BitVec.sub_neg]
  have hq : len / w ≤ len := Nat.div_le_self _ _
  by_cases hr : len % w = 0
  · simp only [hr, ↓reduceIte]
    have hlt : (env.vars 251).ult (BitVec.ofNat 64 1) = true := by
      rw [BitVec.ult, h251, hr]
      decide
    simp only [hlt, ↓reduceIte, BitVec.add_sub_cancel]
    exact h250
  · simp only [hr, ↓reduceIte]
    have hlt : (env.vars 251).ult (BitVec.ofNat 64 1) = false := by
      rw [BitVec.ult, h251, BitVec.toNat_ofNat, decide_eq_false_iff_not]
      omega
    have hw2 : 2 ≤ w := by
      rcases Nat.lt_or_ge w 2 with h | h
      · obtain rfl : w = 1 := by omega
        exact absurd (Nat.mod_one len) hr
      · exact h
    have hq2 : len / w ≤ len / 2 := Nat.div_le_div_left hw2 (by decide)
    simp only [hlt, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
    rw [BitVec.toNat_add, h250, BitVec.toNat_ofNat]
    omega

/-- **Task `c` below `⌈len / w⌉` starts within `bytecode_count`**: `w c < len ≤ L`, `L` its length (the load at
`264` of the execution). -/
theorem start5_false {len w : Nat} (hw : 0 < w) (hl : len < 2 ^ 64) (h246 : (env.vars 246).toNat = w)
    (h250 : (env.vars 250).toNat = len / w) (h251 : (env.vars 251).toNat = len % w)
    (hL : len ≤ (env.load 1 264 8).toNat) : ¬ (∀ c ∈ pStart5, c.1.eval env = c.2) := fun hc => by
  have h1 := hc _ List.mem_cons_self
  have h3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval, Bool.not_eq_true', Bool.not_eq_false'] at h1 h3
  rw [ult_toNat, tasksI5_toNat hw hl h250 h251, decide_eq_true_eq] at h3
  have hdm := Nat.div_add_mod len w
  have hml := Nat.mod_lt len hw
  have hcw : w * (env.vars 252).toNat < len := by
    split at h3
    · have := Nat.mul_le_mul_left w (show (env.vars 252).toNat + 1 ≤ len / w by omega)
      rw [Nat.mul_add] at this
      omega
    · have := Nat.mul_le_mul_left w (show (env.vars 252).toNat ≤ len / w by omega)
      omega
  have hmul : (BinOp.apply .mul .W64 (env.vars 246) (env.vars 252)).toNat = w * (env.vars 252).toNat := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, h246]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ult_toNat, hmul, decide_eq_false_iff_not] at h1
  omega

/-- **A slot's counter is below `g_powers`' length**: the counter read (`u32` at `0` of region `rN`) below the value
of ghost 26. -/
theorem idx5_false (h : (env.load rN 0 4).toNat < (env.vars 26).toNat) :
    ¬ (∀ c ∈ pIdx5, c.1.eval env = c.2) := fun hc => by
  have h1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h1 | h1
  · rw [BitVec.ult, decide_eq_true_eq] at h1
    omega
  · rw [← h1] at h
    omega

/-- **Before the chunk's end the next slot is within `bytecode_count`** (ghost 256 its length): given that the slot
loop's next index `i + 1` (ghost 255) is below it whenever its end (ghost 259) is not reached. -/
theorem slot5_false
    (h : env.vars 259 ≠ BitVec.ofNat 64 8 + env.vars 258 → (env.vars 255).toNat + 1 < (env.vars 256).toNat) :
    ¬ (∀ c ∈ pSlot5, c.1.eval env = c.2) := fun hc => by
  have h1 := hc _ List.mem_cons_self
  have h2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval, Bool.not_eq_true'] at h1 h2
  rw [CmpOp.apply, low_W64, beq_eq_false_iff_ne] at h2
  have hlt := h (by simpa [BinOp.apply] using h2)
  rw [ult_toNat, decide_eq_false_iff_not] at h1
  apply h1
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (env.vars 256).isLt
  omega

end

end

end ProverAsm.Layout.X64.Build
