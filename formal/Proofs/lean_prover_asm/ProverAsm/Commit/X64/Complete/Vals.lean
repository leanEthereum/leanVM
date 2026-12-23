module

public import ProverAsm.Commit.X64.Complete.Cuts
public import ProverAsm.Commit.X64.Arith
public import ProverAsm.Model.Merkle.Complete.Stage
public import ProverAsm.Bus.X64.Coarsen.Exit

/-!
# `MerkleBuilder::complete`: the values its walks compute

The symbolic values of `Cuts.lean` over an environment, as numbers: the climb's height `hSym`
(`climbHeight 4 n`), `level + h` (`lhSym`), `2N` (`twoNSym`), `(2N) >> cut` (`aSym`, the cut's low byte
loaded, `load_byte`), the low six bits of `level + h` (`r10Sym`), the width there (`wSym`), the unit
(`unitSym`) and `log2 n` (`logSym`).
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Commit ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder
open ProverAsm.Bus.X64 (bytes_of_usizeAt)

@[expose] public section

/-- `max(x >> 2, 1)`, by `cmp $1` and `adc $0`. -/
theorem max_eq (x : BitVec 64) :
    (BinOp.apply .add .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 2))
      (if CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 2)) (BitVec.ofNat 64 1) = true
        then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat = max (x.toNat / 4) 1 := by
  have hs : (BinOp.apply .shr .W64 x (BitVec.ofNat 64 2)).toNat = x.toNat / 4 := by
    rw [shr_toNat x (by decide), Nat.shiftRight_eq_div_pow]; rfl
  have hx := x.isLt
  rw [ult_toNat, hs]
  by_cases h : x.toNat / 4 < 1
  · rw [ite_eq_left (by simpa using h), add_toNat (by rw [hs]; simp; omega), hs]
    simp; omega
  · rw [ite_eq_right (by simpa using h), add_toNat (by rw [hs]; simp; omega), hs]
    simp; omega

section
variable [Kraken.Labels] {env : Env}

/-- **The climb's height**: `log2 max(n / 4, 1)`. -/
theorem hSym_eval : (hSym.eval env).toNat = climbHeight 4 (env.vars 20).toNat := by
  have hm : (mxSym.eval env).toNat = max ((env.vars 20).toNat / 4) 1 := max_eq (env.vars 20)
  have hne : mxSym.eval env ≠ 0 := fun h => by
    have h2 : max ((env.vars 20).toNat / 4) 1 = 0 := hm.symm.trans (by rw [h]; rfl)
    omega
  show (if CmpOp.apply .eq .W64 (mxSym.eval env) (BitVec.ofNat 64 0) = true then env.regs .r13
    else UnOp.apply .bsr .W64 (mxSym.eval env)).toNat = _
  rw [eq_toNat, ite_eq_right (by simpa [BitVec.toNat_eq] using hne), bsr_toNat hne, hm]
  rfl

omit [Kraken.Labels] in
/-- The climb's height is at most `log2 n`. -/
theorem climbHeight_le (n : Nat) : climbHeight 4 n ≤ Nat.log2 n ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact .inr h
  refine .inl ?_
  unfold climbHeight
  have hm : max (n / 4) 1 ≠ 0 := by omega
  exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le hm) (by omega))

theorem lhSym_eval (h : (env.vars 21).toNat + climbHeight 4 (env.vars 20).toNat < 2 ^ 64) :
    (lhSym.eval env).toNat = (env.vars 21).toNat + climbHeight 4 (env.vars 20).toNat := by
  simp only [lhSym, Sym.eval]
  rw [add_toNat (by rw [hSym_eval]; exact h), hSym_eval]

/-- `2N`. -/
theorem twoNSym_eval {N : Nat} (h42 : env.vars 42 = BitVec.ofNat 64 N) (hN : 2 * N < 2 ^ 64) :
    twoNSym.eval env = BitVec.ofNat 64 (2 * N) := by
  apply BitVec.eq_of_toNat_eq
  simp only [twoNSym, nSym, Sym.eval]
  rw [h42, add_toNat (by simp; omega)]
  simp; omega

omit [Kraken.Labels] in
/-- A `usize`'s low byte, loaded. -/
theorem load_byte {r off : Nat} {b : BitVec 64} {n v : Nat} (hb : env.regions[r]? = some (b, n))
    (h : UsizeAt env.mem0 (b + BitVec.ofNat 64 off) v) : env.load r off 1 = BitVec.ofNat 64 (v % 256) := by
  have hbase : env.base r = b := Env.base_eq hb
  have hby := bytes_of_usizeAt h 0 (by decide)
  have hbs : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off) [byteOf (BitVec.ofNat 64 v) 0] := by
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simpa [hbase] using hby
  rw [Env.load_of_bytesAt (by simp) hbs]
  have := ofBytes_byteOf (BitVec.ofNat 64 v) 0 1
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.range_one, List.map_cons,
    List.map_nil] at this
  rw [this]
  apply BitVec.eq_of_toNat_eq
  have := h.1
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

/-- **`(2N) >> cut`**, the cut's byte loaded from the builder (region 1). -/
theorem aSym_eval {N cut : Nat} (h42 : env.vars 42 = BitVec.ofNat 64 N) (hN : 2 * N < 2 ^ 64)
    (hc : env.load 1 264 1 = BitVec.ofNat 64 cut) (hc64 : cut < 64) :
    (aSym.eval env).toNat = (2 * N) >>> cut := by
  simp only [aSym, Sym.eval]
  rw [twoNSym_eval h42 hN, hc]
  have hz : UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 cut) = BitVec.ofNat 64 cut := by
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  rw [hz, shr_toNat _ (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt (by omega)]

/-- The low six bits of `level + h`, below 64. -/
theorem r10Sym_eval (h : (env.vars 24).toNat < 64) : r10Sym.eval env = env.vars 24 := by
  simp only [r10Sym, Sym.eval]
  exact and63 h

/-- **The width** of level `level + h`: `N >> (level + h)`. -/
theorem wSym_eval {N : Nat} (h42 : env.vars 42 = BitVec.ofNat 64 N) (hN : N < 2 ^ 64)
    (h : (env.vars 24).toNat < 64) : (wSym.eval env).toNat = N >>> (env.vars 24).toNat := by
  simp only [wSym, nSym, Sym.eval]
  rw [r10Sym_eval h, h42, shr_toNat _ h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]

/-- **The unit**: `min(N >> (level + h), 1024)`. -/
theorem unitSym_eval {N : Nat} (h42 : env.vars 42 = BitVec.ofNat 64 N) (hN : N < 2 ^ 64)
    (h : (env.vars 24).toNat < 64) :
    (unitSym.eval env).toNat = min unitNodes (N >>> (env.vars 24).toNat) := by
  have hw := wSym_eval h42 hN h
  show (if CmpOp.apply .ult .W64 (wSym.eval env) (BitVec.ofNat 64 1024) = true then wSym.eval env
    else BitVec.ofNat 64 1024).toNat = min 1024 _
  rw [ult_toNat, hw]
  split <;> simp_all; omega

/-- `log2 n` of a nonzero `n`. -/
theorem logSym_eval (h : env.vars 20 ≠ 0) : (logSym.eval env).toNat = Nat.log2 (env.vars 20).toNat := by
  show (if CmpOp.apply .eq .W64 (env.vars 20) (BitVec.ofNat 64 0) = true then env.regs .r12
    else UnOp.apply .bsr .W64 (env.vars 20)).toNat = _
  rw [eq_toNat, ite_eq_right (by simpa [BitVec.toNat_eq] using h), bsr_toNat h]

end

end

end ProverAsm.Commit.X64.Complete
