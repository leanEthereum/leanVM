module

public import ProverX64V3Clmul.Shim.Start.Kit

/-!
# `start`'s walk: the values of the checks' conditions

The branch conditions of `start`'s walks, as plain facts on their operands:

- `ev_eq0`: `testq %r, %r; je` (`r = 0`);
- `ev_shr32`: `shrq $32; je` (`r < 2^32`);
- `ev_and7`: `testb $7, %r8b; je` (`r % 8 = 0`);
- the flag bytes `sete`, `setne` merged into a register's low byte and combined by `orb`, `testb`
  (`lo_merge`, `lo_ite`, `lo_or`, `lo_and`, `ev_eq0W8`, `bit_or`, `bit_and`, `bit_eq0`): a
  condition on the bytes `1` or `0` of booleans is that boolean expression;
- `load8`, `natAt_load`: an 8-byte load of a cut's region is the word `wordOf` reads.

`cond_simp` rewrites a leaf's conditions (`CondsOk`) by them.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

section
variable [Kraken.Labels] (env : Env)

theorem ev_eq0 (a : Sym) :
    (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval env = decide (a.eval env = 0#64) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, BitVec.and_self]
  rfl

theorem ev_eqlit0 (a : Sym) :
    (SBool.cmp .eq .W64 a (.lit 0)).eval env = decide (a.eval env = 0#64) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
  rfl

theorem shr32_eq0 (x : BitVec 64) : (x.ushiftRight 32 = 0#64) ↔ x.toNat < 2 ^ 32 := by
  change x >>> 32 = 0#64 ↔ _
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.zero_mod,
    Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  simp

theorem ev_shr32 (a : Sym) :
    (SBool.cmp .eq .W64 (.bin .shr .W64 a (.lit 32)) (.lit 0)).eval env =
      decide ((a.eval env).toNat < 2 ^ 32) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, hs]
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_iff]; exact shr32_eq0 _)

theorem and7_eq0 (y : BitVec 8) : (y &&& 7#8 == 0#8) = decide (y.toNat % 8 = 0) := by
  revert y
  decide

theorem ev_and7 (a : Sym) :
    (SBool.cmp .eq .W8 (.bin .and .W8 a (.lit 7)) (.lit 0)).eval env =
      decide ((a.eval env).toNat % 8 = 0) := by
  have h7 : low .W8 (BitVec.ofNat 64 7) = 7#8 := by decide
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_ext, low_zero, h7]
  rw [and7_eq0, toNat_low]
  show decide ((a.eval env).toNat % 2 ^ 8 % 8 = 0) = _
  rw [Nat.mod_mod_of_dvd _ (by decide)]

theorem lo_merge (a b : Sym) :
    low .W8 ((Sym.bin .merge .W8 a b).eval env) = low .W8 (b.eval env) := by
  simp only [Sym.eval, BinOp.apply]
  generalize a.eval env = x
  generalize low .W8 (b.eval env) = y
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i < 8 := hi
  have e : ∀ n (u : BitVec n) (z : BitVec 8), u.append z = u ++ z := fun _ _ _ ↦ rfl
  simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth, e, BitVec.getLsbD_append]
  simp [show i < 64 by omega, hi8]

theorem lo_ite (c : SBool) :
    low .W8 ((Sym.ite c (.lit 1) (.lit 0)).eval env) = if c.eval env then 1#8 else 0#8 := by
  simp only [Sym.eval]
  split <;> simp

theorem lo_or (a b : Sym) :
    low .W8 ((Sym.bin .or .W8 a b).eval env) = low .W8 (a.eval env) ||| low .W8 (b.eval env) := by
  simp only [Sym.eval, BinOp.apply, low_ext]

theorem lo_and (a b : Sym) :
    low .W8 ((Sym.bin .and .W8 a b).eval env) = low .W8 (a.eval env) &&& low .W8 (b.eval env) := by
  simp only [Sym.eval, BinOp.apply, low_ext]

theorem ev_eq0W8 (a : Sym) :
    (SBool.cmp .eq .W8 a (.lit 0)).eval env = (low .W8 (a.eval env) == 0#8) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_zero]

theorem ev_not (b : SBool) : (SBool.not b).eval env = !b.eval env := rfl

end

theorem bit_or (p q : Bool) :
    ((if p then 1#8 else 0#8) ||| (if q then 1#8 else 0#8)) = if (p || q) then 1#8 else 0#8 := by
  cases p <;> cases q <;> rfl

theorem bit_and (p q : Bool) :
    ((if p then 1#8 else 0#8) &&& (if q then 1#8 else 0#8)) = if (p && q) then 1#8 else 0#8 := by
  cases p <;> cases q <;> rfl

theorem bit_eq0 (p : Bool) : ((if p then 1#8 else 0#8) == 0#8) = !p := by
  cases p <;> rfl

/-- An 8-byte load is the word `wordOf` reads. -/
theorem load8 [Kraken.Labels] (env : Env) (r off : Nat) :
    env.load r off 8 = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 8) := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- A word `NatAt` holds is the word `wordOf` reads. -/
theorem natAt_wordOf {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {v : Nat}
    (h : ProverAsm.Statement.NatAt R d a 8 v) : wordOf d a 8 = v :=
  (wordAt_of_digits h.1 fun i hi ↦ (h.2.1 i (by simpa [ProverAsm.Statement.leBytes] using hi)).trans (by
    simp only [ProverAsm.Statement.leBytes, List.getElem_map, List.getElem_range, Option.some.injEq]
    apply UInt8.toNat.inj
    simp only [UInt8.toNat_ofNat']
    omega)).2

/-- Rewrites a leaf's conditions to facts on their operands. -/
macro "cond_simp" " at " h:ident : tactic =>
  `(tactic| simp only [CondsOk, AllOf, ev_eq0, ev_eqlit0, ev_shr32, ev_and7, ev_eq0W8, ev_not,
    lo_merge, lo_ite, lo_or, lo_and, bit_or, bit_and, bit_eq0] at $h:ident)

end

end ProverX64V3Clmul.Shim.Start
