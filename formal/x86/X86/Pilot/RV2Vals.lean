module

public import X86.Pilot.RV2Loop

/-!
# `whir::replay_whir`: a level's values

After a level's rounds the binary computes `mu = log_n - (folded + fold_count)`, `block_length = 1 << (mu + rate)` (a
32-bit add) and the leaf words `(2 - (level < 1)) << fold_count`. Each is a function of the words (`muF`, `blF`,
`lwF`), evaluated by `rfl` from the walks' terms and decided against the model for every admitted shape and level.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym

@[expose] public section

def ltF (l : BitVec 64) : BitVec 64 :=
  if CmpOp.apply .ult .W64 l (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0
def lwF (l fc : BitVec 64) : BitVec 64 := BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 2) (ltF l)) fc
def fdF (fc fb : BitVec 64) : BitVec 64 := BinOp.apply .add .W64 fc fb
def muF (n fc fb : BitVec 64) : BitVec 64 := BinOp.apply .sub .W64 n (fdF fc fb)
def blF (n fc fb rate : BitVec 64) : BitVec 64 :=
  BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .add .W32 (muF n fc fb) rate)

section
variable [Labels]

theorem lwS_eval (E : Env) : (Sym.bin .shl .W64 (.bin .sub .W64 (.lit 2) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 1))
    (.lit 1) (.lit 0))) (.reg .rbx)).eval E = lwF (E.regs .r13) (E.regs .rbx) := rfl
theorem fdS_eval (E : Env) : (Sym.bin .add .W64 (.reg .rbx) (.load 0 56 8)).eval E =
    fdF (E.regs .rbx) ((Sym.load 0 56 8).eval E) := rfl
theorem muS_eval (E : Env) : (Sym.bin .sub .W64 (.load 0 8 8) (.bin .add .W64 (.reg .rbx) (.load 0 56 8))).eval E =
    muF ((Sym.load 0 8 8).eval E) (E.regs .rbx) ((Sym.load 0 56 8).eval E) := rfl
theorem blS_eval (E : Env) : (Sym.bin .shl .W64 (.lit 1) (.bin .add .W32 (.bin .sub .W64 (.load 0 8 8)
    (.bin .add .W64 (.reg .rbx) (.load 0 56 8))) (.reg .rbp))).eval E =
    blF ((Sym.load 0 8 8).eval E) (E.regs .rbx) ((Sym.load 0 56 8).eval E) (E.regs .rbp) := rfl

end

/-- The level's values at a shape and level, as a test. -/
def valsOk (n r l : Nat) : Bool :=
  !(decide (16 ≤ n) && decide (1 ≤ r) && decide (l ≤ (n - 8) / 4)) ||
    (fdF (BitVec.ofNat 64 (WdcModel.foldAt l)) (BitVec.ofNat 64 (fb l)) == BitVec.ofNat 64 (6 + 4 * l) &&
    muF (BitVec.ofNat 64 n) (BitVec.ofNat 64 (WdcModel.foldAt l)) (BitVec.ofNat 64 (fb l)) ==
      BitVec.ofNat 64 (n - (6 + 4 * l)) &&
    blF (BitVec.ofNat 64 n) (BitVec.ofNat 64 (WdcModel.foldAt l)) (BitVec.ofNat 64 (fb l))
      (BitVec.ofNat 64 (WdcModel.rateAt r l)) == BitVec.ofNat 64 (2 ^ (n - (6 + 4 * l) + WdcModel.rateAt r l)) &&
    lwF (BitVec.ofNat 64 l) (BitVec.ofNat 64 (WdcModel.foldAt l)) == BitVec.ofNat 64 (lw l))

theorem vals_all : ∀ n < 31, ∀ r < 5, ∀ l < 6, valsOk n r l = true := by decide +kernel

/-- **The level's values**, for every admitted shape and level. -/
theorem vals_tab {n r l : Nat} (h1 : 16 ≤ n) (h2 : n ≤ 30) (h3 : 1 ≤ r) (h4 : r ≤ 4) (h5 : l ≤ (n - 8) / 4) :
    fdF (BitVec.ofNat 64 (WdcModel.foldAt l)) (BitVec.ofNat 64 (fb l)) = BitVec.ofNat 64 (6 + 4 * l) ∧
    muF (BitVec.ofNat 64 n) (BitVec.ofNat 64 (WdcModel.foldAt l)) (BitVec.ofNat 64 (fb l)) =
      BitVec.ofNat 64 (n - (6 + 4 * l)) ∧
    blF (BitVec.ofNat 64 n) (BitVec.ofNat 64 (WdcModel.foldAt l)) (BitVec.ofNat 64 (fb l))
      (BitVec.ofNat 64 (WdcModel.rateAt r l)) = BitVec.ofNat 64 (2 ^ (n - (6 + 4 * l) + WdcModel.rateAt r l)) ∧
    lwF (BitVec.ofNat 64 l) (BitVec.ofNat 64 (WdcModel.foldAt l)) = BitVec.ofNat 64 (lw l) := by
  have h := vals_all n (by omega) r (by omega) l (by omega)
  simp only [valsOk, decide_eq_true h1, decide_eq_true h3, decide_eq_true h5, Bool.and_self, Bool.not_true,
    Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end

end X86.Pilot.RV2
