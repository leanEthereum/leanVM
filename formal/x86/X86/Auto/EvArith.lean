module

public import X86.Auto.Flags
public meta import Lean.Elab.Tactic
public meta import X86.Auto.Tac

/-!
# Values a walk computes, as the model's terms

A compiler computes a callee's arguments and a loop's exit test with `cmov` (`ite` over a compare), `setcc` (a flag
byte merged into a zeroed register), `shlx` (the count's low byte), `neg`/`imul $-1` (an offset counter compared with
`-1`) and saturating adds (`addC`). The lemmas here (the `ev_arith` simp set) turn the executor's terms into BitVec
and `toNat` terms a model states:

- `ap_neg`, `ap_not`, `ofNat_mOne`, `mul_allOnes`: negation, complement, the literal `-1`.
- `neg_add_eq`, `neg_add_eq'` (and `==`): `-x + (y + c) = c` is `y = x` (`i - 1 - n == -1`, an offset exit test).
- `ofNat_inj`: two `ofNat` below `2 ^ 64` equal iff the numbers are.
- `cmp_addC`: the carry of `a + b` as `¬ (a + b < 2 ^ 64)`, so `cmov` on it is `if a + b < 2 ^ 64 then a + b else -1`.
- `setcc_val`: a flag byte merged into zero is the flag as a word.
- `shl_cnt`, `not_shl_allOnes`: `shlx` by a byte count, `~(-1 << k)` as `(1 << k) - 1`.

`reg_of hm r as h`: the value of register `r` at a leaf (`hm : Match env S d`) as the term the walk left in it (the
kernel's normal form of `S.reg r`, checked by the kernel as `auto_ghosts` does), then evaluated by `ev_arith`.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

theorem ev_ldS [Labels] (env : Env) (r o n : Nat) : (Sym.load r o n).eval env = env.load r o n := rfl

theorem ap_neg (x : BitVec 64) : UnOp.apply .neg .W64 x = -x := by simp only [UnOp.apply, low_W64, ext_W64]
theorem ap_not (x : BitVec 64) : UnOp.apply .not .W64 x = ~~~x := by simp only [UnOp.apply, low_W64, ext_W64]

/-- The executor's `-1`. -/
theorem ofNat_mOne : BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 := by decide +kernel

theorem mul_allOnes (x : BitVec 64) : x * BitVec.allOnes 64 = -x := by
  rw [show BitVec.allOnes 64 = -1#64 by decide +kernel, BitVec.mul_neg, BitVec.mul_one]

theorem neg_add_eq (x y c : BitVec 64) : (-x + (y + c) = c) ↔ y = x := by
  constructor
  · intro h
    have h1 : -x + y = 0#64 := (BitVec.add_left_inj c).mp (by rw [BitVec.add_assoc, h, BitVec.zero_add])
    have h2 := congrArg (· + x) h1
    simp only [BitVec.zero_add] at h2
    rwa [BitVec.add_comm (-x) y, BitVec.add_assoc, BitVec.add_left_neg, BitVec.add_zero] at h2
  · rintro rfl; rw [← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add]

/-- **The offset exit test**: `-x + (y + c) == c` is `y == x`. -/
theorem neg_add_beq (x y c : BitVec 64) : (-x + (y + c) == c) = (y == x) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, neg_add_eq]

/-- The same associated to the left (`imul $-1` then two adds). -/
theorem neg_add_eq' (x y c : BitVec 64) : (-x + y + c = c) ↔ y = x := by rw [BitVec.add_assoc, neg_add_eq]

theorem neg_add_beq' (x y c : BitVec 64) : (-x + y + c == c) = (y == x) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, neg_add_eq']

theorem ofNat_inj {i n : Nat} (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 i = BitVec.ofNat 64 n ↔ i = n := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hn] at this

/-- **The carry of a 64-bit add** (`jb`/`cmovb` after `add`). -/
theorem cmp_addC (a b : BitVec 64) : CmpOp.apply .addC .W64 a b = !decide (a.toNat + b.toNat < 2 ^ 64) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [CmpOp.apply, low_W64, BitVec.unsigned, BitVec.toNat_add, Width.bits]
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h, decide_eq_true h]; simp
  · rw [decide_eq_false h, Bool.not_false, bne_iff_ne, ne_eq]
    omega

/-- **`setcc`** into a zeroed register: the flag as a word. -/
theorem setcc_val (p : Prop) [Decidable p] :
    BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if p then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
      if p then 1#64 else 0#64 := by
  by_cases h : p <;> simp only [h, ite_true, ite_false] <;> decide +kernel

/-- The same, the flag negated (`setne` after `ite_not`). -/
theorem setcc_val' (p : Prop) [Decidable p] :
    BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if p then BitVec.ofNat 64 0 else BitVec.ofNat 64 1) =
      if p then 0#64 else 1#64 := by
  by_cases h : p <;> simp only [h, ite_true, ite_false] <;> decide +kernel

/-- **`shlx`** by a byte count (`movl` of the count's byte into the count register's low byte). -/
theorem shl_cnt (x y c : BitVec 64) :
    BinOp.apply .shl .W64 x (BinOp.apply .merge .W8 y (UnOp.apply .trunc .W8 c)) = x <<< (c.toNat % 64) := by
  simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64, shiftCount, Gf2.low8_replaceLow, low8_ext8]
  congr 1
  simp only [low, Width.bits, shiftMask, BitVec.toNat_setWidth]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A shift by a literal count. -/
theorem shl_lit (x : BitVec 64) (c : Nat) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 c) = x <<< (c % 64) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_lit]

/-- **A low mask**: `~(-1 << k)`. -/
theorem not_shl_allOnes : ∀ k < 64, ~~~(BitVec.allOnes 64 <<< k) = (1 <<< k : BitVec 64) - 1 := by decide +kernel

end

/-- `ev_arith (at h)?`: a walk's terms over named values as BitVec terms (`cmov`, `setcc`, `shlx`, `neg`, carries,
`-1`). -/
syntax "ev_arith" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| ev_arith $[$loc]?) => `(tactic| simp only [ev_ite, sev_and, sev_or, ev_var, ev_lit, ev_bin, ev_un,
      sev_not, sev_cmp, ev_ldS, vars_envAt, ap_add, ap_sub, ap_mul, shl_lit, ap_neg, ap_not, cmp_eq, cmp_ult, cmp_addC,
      setcc_val, setcc_val', shl_cnt, ofNat_mOne, mul_allOnes, Nat.reducePow, Nat.reduceMod, neg_add_beq, neg_add_beq',
      neg_add_eq, neg_add_eq', ugt_of, Bool.not_not, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, ite_not, beq_iff_eq, beq_eq_false_iff_ne, ne_eq, BitVec.add_zero, BitVec.toNat_ofNat]
      $[$loc]?)

open Lean Meta Elab Tactic in
/-- `reg_of hm r as h`: `h : d.regs.get64 r = (t).eval env` (`simp only [h]` also rewrites `reg d r`) for the term
`t` the walk left in `r` (`hm : Match env S d`;
the kernel's normal form of `S.reg r`, checked by the kernel), then `ev_arith` on it. -/
elab "reg_of " hm:term:max r:term:max " as " h:ident : tactic => withMainContext do
  let hmE ← elabTerm hm none
  let ty ← whnfR (← instantiateMVars (← inferType hmE))
  unless ty.isAppOfArity ``Match 4 do throwError "reg_of: not a Match{indentExpr ty}"
  let S := ty.getAppArgs[2]!
  let rE ← elabTerm r (mkConst ``Reg64)
  let q := mkApp2 (mkConst ``SState.reg) S rE
  let t ← kernNorm q
  unless t.isAppOf ``Option.some do throwError "reg_of: no term in the register{indentExpr t}"
  let pf := mkAppN (mkConst ``Match.regs) (ty.getAppArgs ++ #[hmE, rE, t.appArg!, ← kernEq q t])
  let pfT ← inferType pf
  let g ← getMainGoal
  let (_, g') ← (← g.assert h.getId pfT pf).intro1P
  replaceMainGoal [g']
  evalTactic (← `(tactic| try ev_arith at $h:ident))

end X86.Auto
