module

public import ProverX64V3Clmul.Shim.DecodeOp.Leaf
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.DecodeOp.Cuts
public meta import ProverX64V3Clmul.Shim.DecodeOp.Leaf

/-!
# `decode_op`'s arms but `KECCAK`

Each arm's walk ends in `ret`s: the error leaves, a record word failing its test, write the niche
tag `0xff` and the status `1`; the one success leaf writes the op. A leaf's conditions are about
the record's words (`toNat_rec`); the arm's `decodeOp_*` lemma splits on the same tests, so `omega`
rules out the other branch.
-/

namespace ProverX64V3Clmul.Shim.DecodeOp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.End
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp (code)
open ProverAsm.Model.Shim (decodeOp badInput)

set_option Elab.async false

/-! The walks this module's leaf checks read: a walk's states are its module's definitions, so
the kernel's checks on them stay here. -/

@[expose] public section

sym_walk wXor := run code (jumpTable code) cuts (arm 14).i (arm 14).S
sym_walk wMul := run code (jumpTable code) cuts (arm 78).i (arm 78).S
sym_walk wSet := run code (jumpTable code) cuts (arm 44).i (arm 44).S
sym_walk wDeref := run code (jumpTable code) cuts (arm 59).i (arm 59).S
sym_walk wJump := run code (jumpTable code) cuts (arm 30).i (arm 30).S

end

public section

theorem zeroFrom4 (w : Nat → Nat) : ZeroFrom w 4 ↔
    w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0 ∧ w 8 = 0 ∧ w 9 = 0 ∧ w 10 = 0 ∧ w 11 = 0 := by
  refine ⟨fun h ↦ ⟨h 4 (by omega) (by omega), h 5 (by omega) (by omega), h 6 (by omega) (by omega),
    h 7 (by omega) (by omega), h 8 (by omega) (by omega), h 9 (by omega) (by omega),
    h 10 (by omega) (by omega), h 11 (by omega) (by omega)⟩, fun h j h1 h2 ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  all_goals assumption

theorem zeroFrom5 (w : Nat → Nat) : ZeroFrom w 5 ↔
    w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0 ∧ w 8 = 0 ∧ w 9 = 0 ∧ w 10 = 0 ∧ w 11 = 0 := by
  refine ⟨fun h ↦ ⟨h 5 (by omega) (by omega), h 6 (by omega) (by omega),
    h 7 (by omega) (by omega), h 8 (by omega) (by omega), h 9 (by omega) (by omega),
    h 10 (by omega) (by omega), h 11 (by omega) (by omega)⟩, fun h j h1 h2 ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  all_goals assumption

set_option hygiene false in
/-- A leaf of an arm: its end, its conditions in the record's words, the `decodeOp` branch the
other cannot be, an error leaf's result. Leaves the success leaf's op. -/
local macro "arm_leaf" dec:term : tactic => `(tactic| (
  rintro s1 ⟨hm, hc, hpc⟩
  refine .done _ (exit_final h rfl rfl hA hm hpc (by heavy_decide) ?_)
  simp (disch := decide) only [CondsOk, AllOf, eval_not, eval_and, eval_eq0, toNat_shr32, eval_or,
    eval_ult _ _ (show 3 < 2 ^ 64 by decide), toNat_rec h rfl rfl hA, or_shr_zero, Nat.reduceDiv,
    Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false, Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not,
    and_true] at hc
  rw [$dec _ h0]
  split_ifs with hg <;> simp only [zeroFrom4, zeroFrom5] at hg
  all_goals first
    | (exfalso; omega)
    | exact err_post hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide) rfl
    | skip))

variable [Host] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {s : MachineState}

/-- The three offsets of `XOR`, `MUL`, `JUMP`, `DEREF`: `o1` the low half of word `1`, `o2` and
`o3` the halves of `trunc32 w2 | w3 << 32`. -/
theorem offs3 {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {b : BitVec 64}
    (hr : env.regions[1]? = some (b, 48))
    (h4 : ∀ i < 4, findWrite 1 (4 + i) S.mem = some (.un .trunc .W32 (.load 2 8 8), 0 + i))
    (h8 : ∀ i < 4, findWrite 1 (8 + i) S.mem =
      some (.bin .or .W64 (.un .trunc .W32 (.load 2 16 8)) (.bin .shl .W64 (.load 2 24 8) (.lit 32)), 0 + i))
    (h12 : ∀ i < 4, findWrite 1 (12 + i) S.mem =
      some (.bin .or .W64 (.un .trunc .W32 (.load 2 16 8)) (.bin .shl .W64 (.load 2 24 8) (.lit 32)), 4 + i))
    {x y z : Nat} (hx : ((Sym.load 2 8 8).eval env).toNat = x) (hy : ((Sym.load 2 16 8).eval env).toNat = y)
    (hz : ((Sym.load 2 24 8).eval env).toNat = z) (hx' : x < 2 ^ 32) (hy' : y < 2 ^ 32)
    (hz' : z < 2 ^ 32) : Offs3 d.dmem b x y z := by
  refine ⟨?_, ?_, ?_⟩
  · rw [u32_find hm hr (by decide) h4]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, toNat_trunc32, hx]
    omega
  · rw [u32_find hm hr (by decide) h8]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, eval_lohi_lo, hy]
    omega
  · rw [u32_find hm hr (by decide) h12]
    simp only [Nat.reduceMul, eval_lohi_hi, hz]
    omega

/-- **The `XOR` arm**: the record's tag `0`. -/
theorem xor_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 0)
    (hA : At2 k m0 frameSize NoOut NoH (arm 14) P g s) : Eventually (step1 Host.exe) (Final m0) s := by
  refine At2.walk hp hA wXor ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals arm_leaf decodeOp_xor
  obtain ⟨h1, h2, h3, -⟩ := hg
  exact ⟨tag_find hm (base1 rfl hA.fixed _ _) (by decide) (by heavy_decide),
    offs3 hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (toNat_rec h rfl rfl hA (o := 8) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 16) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 24) (by decide) (by decide)) h1 h2 h3⟩

/-- **The `MUL` arm**: the record's tag `1`. -/
theorem mul_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 1)
    (hA : At2 k m0 frameSize NoOut NoH (arm 78) P g s) : Eventually (step1 Host.exe) (Final m0) s := by
  refine At2.walk hp hA wMul ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals arm_leaf decodeOp_mul
  obtain ⟨h1, h2, h3, -⟩ := hg
  exact ⟨tag_find hm (base1 rfl hA.fixed _ _) (by decide) (by heavy_decide),
    offs3 hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (toNat_rec h rfl rfl hA (o := 8) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 16) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 24) (by decide) (by decide)) h1 h2 h3⟩

/-- **The `JUMP` arm**: the record's tag `4`. -/
theorem jump_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 4)
    (hA : At2 k m0 frameSize NoOut NoH (arm 30) P g s) : Eventually (step1 Host.exe) (Final m0) s := by
  refine At2.walk hp hA wJump ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals arm_leaf decodeOp_jump
  obtain ⟨h1, h2, h3, -⟩ := hg
  exact ⟨tag_find hm (base1 rfl hA.fixed _ _) (by decide) (by heavy_decide),
    offs3 hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (toNat_rec h rfl rfl hA (o := 8) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 16) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 24) (by decide) (by decide)) h1 h2 h3⟩

omit [Host] in
theorem eOf_c0 (a b c : Nat) (ha : a < 2 ^ 64) : (ProverAsm.Model.Shim.eOf [a, b, c]).c0.lane.toNat = a := by
  simp [ProverAsm.Model.Shim.eOf, ProverAsm.Model.Shim.kOf]
  omega

omit [Host] in
theorem eOf_c1 (a b c : Nat) (hb : b < 2 ^ 64) : (ProverAsm.Model.Shim.eOf [a, b, c]).c1.lane.toNat = b := by
  simp [ProverAsm.Model.Shim.eOf, ProverAsm.Model.Shim.kOf]
  omega

omit [Host] in
theorem eOf_c2 (a b c : Nat) (hc : c < 2 ^ 64) : (ProverAsm.Model.Shim.eOf [a, b, c]).c2.lane.toNat = c := by
  simp [ProverAsm.Model.Shim.eOf, ProverAsm.Model.Shim.kOf]
  omega

/-- **The `SET` arm**: the record's tag `2`; the limbs copied as 64-bit words. -/
theorem set_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 2)
    (hA : At2 k m0 frameSize NoOut NoH (arm 44) P g s) : Eventually (step1 Host.exe) (Final m0) s := by
  refine At2.walk hp hA wSet ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals arm_leaf decodeOp_set
  obtain ⟨h1, -⟩ := hg
  have hb : ((arm 44).envAt k g s.data).regions[1]? = some (out m0, 48) := base1 rfl hA.fixed _ _
  refine ⟨tag_find hm hb (by decide) (by heavy_decide), ?_, ?_, ?_, ?_⟩
  · rw [u32_find hm hb (o := 4) (v := .un .trunc .W32 (.load 2 8 8)) (s := 0) (by decide)
      (by heavy_decide)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, toNat_trunc32,
      toNat_rec h rfl rfl hA (o := 8) (by decide) (by decide), Nat.reduceDiv]
    omega
  · rw [u64_find hm hb (o := 8) (v := .bin .or .W64 (.un .trunc .W32 (.load 2 16 8))
      (.bin .shl .W64 (.bin .shr .W64 (.load 2 16 8) (.lit 32)) (.lit 32))) (by decide) (by heavy_decide),
      eval_split_join, toNat_rec h rfl rfl hA (o := 16) (by decide) (by decide), eOf_c0 _ _ _ (w_lt _ _)]
  · rw [u64_find hm hb (o := 16) (v := .load 2 24 8) (by decide) (by heavy_decide),
      toNat_rec h rfl rfl hA (o := 24) (by decide) (by decide), eOf_c1 _ _ _ (w_lt _ _)]
  · rw [u64_find hm hb (o := 24) (v := .bin .or .W64
      (.bin .shl .W64 (.bin .shr .W64 (.load 2 32 8) (.lit 32)) (.lit 32)) (.un .trunc .W32 (.load 2 32 8)))
      (by decide) (by heavy_decide), eval_split_join', toNat_rec h rfl rfl hA (o := 32) (by decide) (by decide),
      eOf_c2 _ _ _ (w_lt _ _)]

/-- **The `DEREF` arm**: the record's tag `3`, the mode word below `3` its byte `1`. -/
theorem deref_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 3)
    (hA : At2 k m0 frameSize NoOut NoH (arm 59) P g s) : Eventually (step1 Host.exe) (Final m0) s := by
  refine At2.walk hp hA wDeref ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals arm_leaf decodeOp_deref
  obtain ⟨h1, h2, h3, h4, -⟩ := hg
  have hb : ((arm 59).envAt k g s.data).regions[1]? = some (out m0, 48) := base1 rfl hA.fixed _ _
  refine ⟨tag_find hm hb (by decide) (by heavy_decide), ?_,
    offs3 hm hb (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (toNat_rec h rfl rfl hA (o := 8) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 16) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 24) (by decide) (by decide)) h1 h2 h3⟩
  rw [byteAt_find hm hb (o := 1) (v := .un .trunc .W8 (.load 2 32 8)) (t := 0) (by decide)
    (by heavy_decide), byteOf0, toNat_trunc8, toNat_rec h rfl rfl hA (o := 32) (by decide) (by decide)]
  simp only [Nat.reduceDiv]
  rw [derefIdx_modeOf h4]
  omega

end

end ProverX64V3Clmul.Shim.DecodeOp
