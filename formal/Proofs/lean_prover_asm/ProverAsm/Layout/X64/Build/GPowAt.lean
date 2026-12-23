module

public import ProverAsm.Layout.X64.Build.Link4
public import ProverAsm.Layout.X64.Build.D1Drain
public import ProverAsm.Layout.FillJob.Block.Buf
public import ProverX64V3Clmul.Pool.GPowers.SeedModel

/-!
# `g_powers`' buffer as the model's powers (`GPowAt`)

D1 leaves `g_powers`' buffer holding the trampoline's words `gWord j` (`GBuf`). `gWord j` is `g^j`'s lane
(`kOf_gWord`: `mul_by_g` is the product by `g`, `kOf_mulByG`), so the buffer holds `gPowers n` (`gPowAt_of_gBuf`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (gPowers)
open ProverX64V3Clmul.Pool.GPowers (gWord mulByG_eq_fieldE)
open ProverAsm.FieldE (kOf kOf_mulByG)
open LeanVM.Parameters (K g)

@[expose] public section

/-- **`gWord j` is `g^j`.** -/
theorem kOf_gWord : ∀ j, kOf (gWord j) = g ^ j
  | 0 => rfl
  | j + 1 => by
    rw [gWord, mulByG_eq_fieldE, kOf_mulByG, kOf_gWord j, pow_succ]
    rfl

/-- **`g^j`'s word is `gWord j`.** -/
theorem kWord_gPow (j : Nat) : kWord (g ^ j) = gWord j := by
  rw [← kOf_gWord]
  rfl

/-- **`g_powers`' buffer as the model's powers**: its `n` words (ghost 26) `gWord j` (`GBuf`), `n` the span, not
wrapping around. -/
theorem gPowAt_of_gBuf {a : BuildArgs} {gh : Nat → BitVec 64} {d : MachineData}
    (h26 : (gh 26).toNat = a.run.span) (hnw : NoWrap (gh 22) (8 * a.run.span)) (hG : GBuf gh d) :
    GPowAt a gh d := by
  refine ⟨h26, (ProverAsm.Layout.FillJob.Block.ksAt_iff (by simpa [gPowers] using hnw)).mpr fun j hj u hu => ?_⟩
  have hj' : j < a.run.span := by simpa [gPowers] using hj
  have hw := hG j (by rw [h26]; exact hj')
  have e : (gPowers a.run.span).toList[j] = g ^ j := by simp [gPowers]
  rw [e, kWord_gPow, ← add_ofNat_add]
  exact byte_of_word hw rfl hu

end

end ProverAsm.Layout.X64.Build
