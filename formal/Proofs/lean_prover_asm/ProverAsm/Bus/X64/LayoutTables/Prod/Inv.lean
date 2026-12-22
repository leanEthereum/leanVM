module

public import ProverAsm.Bus.X64.LayoutTables.Prod.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Term.Call

/-!
# `prod`: what each cut holds

The key's words are `min(a, b)` and `max(a, b)` (`KeyOk`); the key's buffer is the call's new live
block (`PB`). The loop computes `gpow(n) = powBySquaring n GEN n ONE` (`Spec/Field.lean`'s `E.pow`): at
its head, with the base `b`, the counter `c` and the accumulator `acc`, `powBySquaring f b c acc` is
`gpow(n)` for some fuel `f ≥ c` (`Pow`); a turn takes it to `b * b`, `c / 2` and `acc * b` when `c` is
odd (`Pow.step`); at `c = 0` the accumulator is `gpow(n)` (`Pow.done`). The exponent is not bounded.

The tests of the loop: the counter's low bit (`bit_test`), the counter shifted right (`shr_test`), and
the key's `cmov`s (`min_eval`, `max_eval`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Prod

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-! ## Powers by squaring -/

/-- `gpow(n)` from the base `b`, the counter `c` and the accumulator `acc`: `powBySquaring f b c acc` for
some fuel `f ≥ c`. -/
def Pow (n : Nat) (b : E) (c : Nat) (acc : E) : Prop :=
  ∃ f, c ≤ f ∧ powBySquaring f b c acc = gpowRs n

/-- At the start: the base `E::GEN`, the counter `n`, the accumulator `E::ONE`. -/
theorem Pow.init (n : Nat) : Pow n eGen n (eNew 1 0 0) := ⟨n, Nat.le_refl n, rfl⟩

/-- **A turn of the loop**: the accumulator times the base when the counter is odd, the base squared,
the counter halved. -/
theorem Pow.step {n c : Nat} {b acc : E} (h : Pow n b c acc) (hc : c ≠ 0) :
    Pow n (b * b) (c / 2) (if c % 2 = 1 then acc * b else acc) := by
  obtain ⟨f, hf, h⟩ := h
  match f, hf, h with
  | 0, hf, _ => exact absurd hf (by omega)
  | f + 1, hf, h =>
    simp only [powBySquaring, hc, ↓reduceIte] at h
    exact ⟨f, by omega, h⟩

/-- **The end of the loop**: at the counter `0`, the accumulator is `gpow(n)`. -/
theorem Pow.done {n : Nat} {b acc : E} (h : Pow n b 0 acc) : acc = gpowRs n := by
  obtain ⟨f, -, h⟩ := h
  match f, h with
  | 0, h => exact h
  | _ + 1, h => simpa only [powBySquaring, ↓reduceIte] using h

/-! ## The tests -/

section
variable [Kraken.Labels]

/-- `testb $1, %r15b` with `je`: the branch is taken when the counter is even. -/
theorem bit_test {env : Env} (j : Nat) {b : Bool}
    (h : (SBool.cmp .eq .W8 (.bin .and .W8 (.var j) (.lit 1)) (.lit 0)).eval env = b) :
    b = true ↔ (env.vars j).toNat % 2 = 0 := by
  rw [← h]
  show (low .W8 (ext .W8 (low .W8 (env.vars j) &&& low .W8 (BitVec.ofNat 64 1))) ==
    low .W8 (BitVec.ofNat 64 0)) = true ↔ _
  simp only [low, ext, Width.bits, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod]
  omega

omit [Kraken.Labels] in
/-- The counter shifted right by one. -/
theorem shr_toNat (x : BitVec 64) : (BinOp.apply .shr .W64 x (BitVec.ofNat 64 1)).toNat = x.toNat / 2 := by
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rfl

/-- `shrq %r15` with `je`: the branch is taken when the shifted counter is zero. -/
theorem shr_test {env : Env} (j : Nat) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .shr .W64 (.var j) (.lit 1)) (.lit 0)).eval env = b) :
    b = true ↔ (env.vars j).toNat / 2 = 0 := by
  rw [← h, ← shr_toNat]
  show (low .W64 (BinOp.apply .shr .W64 (env.vars j) (BitVec.ofNat 64 1)) == low .W64 (BitVec.ofNat 64 0)) =
    true ↔ _
  simp only [low, Width.bits, BitVec.setWidth_eq, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]

/-- `cmpq %r12, %r13` with `cmovb`: the smaller of RSI (ghost 4) and RDX (ghost 3). -/
theorem min_eval (env : Env) :
    ((Sym.ite (.cmp .ult .W64 (.var 3) (.var 4)) (.var 3) (.var 4)).eval env).toNat =
      min (env.vars 4).toNat (env.vars 3).toNat := by
  show (if (low .W64 (env.vars 3)).ult (low .W64 (env.vars 4)) then env.vars 3 else env.vars 4).toNat = _
  simp only [low, Width.bits, BitVec.setWidth_eq, BitVec.ult, decide_eq_true_eq]
  split <;> omega

/-- `cmpq %r12, %r13` with `cmova`: the larger of RSI (ghost 4) and RDX (ghost 3). -/
theorem max_eval (env : Env) :
    ((Sym.ite (.and (.not (.cmp .ult .W64 (.var 3) (.var 4))) (.not (.cmp .eq .W64 (.var 3) (.var 4))))
      (.var 3) (.var 4)).eval env).toNat = max (env.vars 4).toNat (env.vars 3).toNat := by
  show (if (!(low .W64 (env.vars 3)).ult (low .W64 (env.vars 4)) &&
      !(low .W64 (env.vars 3) == low .W64 (env.vars 4))) then env.vars 3 else env.vars 4).toNat = _
  simp only [low, Width.bits, BitVec.setWidth_eq, BitVec.ult, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj]
  split <;> omega

end

/-! ## The cuts' facts -/

/-- The accumulator's, the base's and the counter's ghosts. -/
def accOf (g : Nat → BitVec 64) : E := ofWords (g 23) (g 24) (g 25)
def baseOf (g : Nat → BitVec 64) : E := ofWords (g 26) (g 27) (g 28)
def ctr (g : Nat → BitVec 64) : Nat := (g 29).toNat

/-- The key's words: `min(a, b)` and `max(a, b)`, `a` and `b` the entry's RSI and RDX. -/
def KeyOk (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  (g 30).toNat = min (reg m0 .rsi).toNat (reg m0 .rdx).toNat ∧
    (g 31).toNat = max (reg m0 .rsi).toNat (reg m0 .rdx).toNat

section
variable [Kraken.Labels]

/-- After the first `malloc`: the runtime at some `σ1`, and RAX (ghost 21) null with the live blocks as
they were, or the new live block of 16 bytes. -/
def P1 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ ∃ σ1, RtOk rt σ0 m0 σ1 d ∧ ((g 21 = 0 ∧ σ1.live = σ0.live) ∨
    (g 21 ≠ 0 ∧ σ1.live = (g 21, 16) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 21) 16 ∧ (g 21).toNat % 8 = 0))

/-- The key's buffer of 16 bytes at ghost 21, the new live block. -/
def PB (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧ ∃ σ1, RtOk rt σ0 m0 σ1 d ∧
    σ1.live = (g 21, 16) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 21) 16

/-- The exponent, the entry's RCX. -/
abbrev expo (m0 : MachineData) : Nat := (reg m0 .rcx).toNat

/-- At the loop's head: the counter nonzero, `Pow` of the base, the counter and the accumulator. -/
def PH (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => PB rt σ0 m0 g d ∧ KeyOk m0 g ∧ ctr g ≠ 0 ∧ Pow (expo m0) (baseOf g) (ctr g) (accOf g)

/-- Before the square: the accumulator updated, `Pow` of the base squared and the counter halved. -/
def PSqC (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => PB rt σ0 m0 g d ∧ KeyOk m0 g ∧ ctr g ≠ 0 ∧
    Pow (expo m0) (baseOf g * baseOf g) (ctr g / 2) (accOf g)

/-- After the square: its words (ghosts 32, 33, 34) the new base. -/
def PSq (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => PB rt σ0 m0 g d ∧ KeyOk m0 g ∧ ctr g ≠ 0 ∧
    Pow (expo m0) (ofWords (g 32) (g 33) (g 34)) (ctr g / 2) (accOf g)

/-- After the product: its words (ghosts 35, 36, 37) the new accumulator. -/
def PM (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => PB rt σ0 m0 g d ∧ KeyOk m0 g ∧ ctr g ≠ 0 ∧
    Pow (expo m0) (baseOf g * baseOf g) (ctr g / 2) (ofWords (g 35) (g 36) (g 37))

/-- After the second `malloc`: the key's buffer and words, the accumulator `gpow(n)`, and RAX (ghost 22)
null with the live blocks as they were, or the new live block of 544 bytes. -/
def P2 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧ KeyOk m0 g ∧ accOf g = gpowRs (expo m0) ∧
    ∃ σ2, RtOk rt σ0 m0 σ2 d ∧ NewBlk σ0 m0 σ2 d (g 21) 16 ∧
      ((g 22 = 0 ∧ σ2.live = (g 21, 16) :: σ0.live) ∨
        (g 22 ≠ 0 ∧ σ2.live = (g 22, 544) :: (g 21, 16) :: σ0.live ∧ NewBlk σ0 m0 σ2 d (g 22) 544 ∧
          (g 22).toNat % 8 = 0))

/-- At `blk2`: the key's buffer and the leaf, the new live blocks. -/
def PB2 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧ (g 22).toNat % 8 = 0 ∧ KeyOk m0 g ∧
    accOf g = gpowRs (expo m0) ∧
    ∃ σ2, RtOk rt σ0 m0 σ2 d ∧ NewBlk σ0 m0 σ2 d (g 21) 16 ∧ NewBlk σ0 m0 σ2 d (g 22) 544 ∧
      σ2.live = (g 22, 544) :: (g 21, 16) :: σ0.live

end

end

end ProverAsm.Bus.X64.LayoutTables.Prod
