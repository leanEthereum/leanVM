module

public import Elf.X64.Sym

namespace NativeRustcVmX64.Transcript.BulkCount

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The byte offset after `i` cubic elements. -/
def offset (i : Nat) : BitVec 64 := BitVec.ofNat 64 (24 * i)

/-- `shl $3` followed by the scaled LEA initializes the byte limit. -/
def initial : Sym :=
  let bytes := Sym.bin .shl .W64 (.reg .rdx) (.lit 3)
  .bin .add .W64 bytes (.bin .mul .W64 bytes (.lit 2))

/-- The next element begins 24 bytes after the current cursor. -/
def next (r : Reg64) : Sym := .bin .add .W64 (.lit 24) (.reg r)

/-- The loop continues if the updated offset differs from the limit. -/
def more (limit cursor : Reg64) : SBool :=
  (SBool.cmp .eq .W64 (.reg limit) (next cursor)).not

end

public section

/-- The prologue's computed limit is the byte size of the output. -/
theorem initial_eval [Kraken.Labels] (e : Env) : initial.eval e = offset (e.regs .rdx).toNat := by
  simp only [initial, offset, Sym.eval, BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl, Nat.shiftLeft_eq, Width.bits]
  omega

/-- One successful round advances the byte cursor. -/
theorem next_eval [Kraken.Labels] {e : Env} {r : Reg64} {i : Nat} (h : e.regs r = offset i) :
    (next r).eval e = offset (i + 1) := by
  simp only [next, Sym.eval, BinOp.apply, low_W64, ext_W64, h, offset, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

/-- The non-wrapping limit makes the branch equivalent to an unfinished iteration. -/
theorem more_eval [Kraken.Labels] {e : Env} {limit cursor : Reg64} {n i : Nat}
    (hl : e.regs limit = offset n) (hc : e.regs cursor = offset i)
    (hi : i < n) (hn : 24 * n ≤ 2 ^ 64) : (more limit cursor).eval e = decide (i + 1 ≠ n) := by
  have hn' : 24 * n < 2 ^ 64 := by omega
  have heq : (offset n == offset (i + 1)) = decide (i + 1 = n) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    simp only [offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn', Nat.mod_eq_of_lt (by omega : 24 * (i + 1) < 2 ^ 64)]
    omega
  simp only [more, SBool.eval, CmpOp.apply, low_W64, next_eval hc, Sym.eval, hl, heq]
  by_cases h : i + 1 = n <;> simp [h]

end

end NativeRustcVmX64.Transcript.BulkCount
