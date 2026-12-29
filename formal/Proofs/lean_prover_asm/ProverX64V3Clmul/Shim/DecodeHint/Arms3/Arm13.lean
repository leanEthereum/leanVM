module

public import ProverX64V3Clmul.Shim.DecodeHint.Arms3.Lits.Arith
public meta import ProverX64V3Clmul.Shim.DecodeHint.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# `decode_hint`'s arm `FieldLimbs`

Kind `13`: word `4` from `1` to `3` (`len_check`), words `2` and `3` below `2^32`, to `chk`. The
walk and its leaves' checks in one module (rule 14).
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Start (DecodeHintPre)
open ProverX64V3Clmul.Shim.Callees (NoH objAddrs)
open ProverX64V3Clmul.Shim.DecodeOp (toNat_trunc32 eval_orhl_lo eval_orhl_hi eval_lohi_lo eval_lohi_hi)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

sym_walk wArm13 := run code (jumpTable code) cuts (arm 319).i (arm 319).S

end

public section

/-- The walk's `-1`: `2^64 - 1`, a fact of literals alone. -/
theorem n64 : (18446744073709551615 : Nat) = 2 ^ 64 - 1 := rfl

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **`FieldLimbs`**: word `4` from `1` to `3`, words `2` and `3` below `2^32`. -/
theorem arm13_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hK : w m0 1 = 13)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 319) (ArmP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  have hreg : ((arm 319).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 319).envAt k g st.data)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  refine At2.walk hp hA wArm13 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, trivial⟩
  all_goals
    rintro st' ⟨hm, hc, hpc⟩
    simp only [CondsOk, AllOf, DecodeOp.eval_not, len_check _ _ n64] at hc
    cond_simp hR hc
  -- word `4` not below `2^32`
  · exact .done _ (arm_err hpre hS hA hreg hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by part_simp hK))
  -- else word `4` below `2^32`: the length check of the word itself (no `% 2^32` reaches `omega`)
  all_goals
    have h4 : w m0 4 < 2 ^ 32 := by first | exact hc.2.2 | exact hc.2
    simp only [Nat.mod_eq_of_lt h4] at hc
  -- the length out of range; word `2` or `3` not below `2^32`
  · exact .done _ (arm_err hpre hS hA hreg hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by part_simp hK))
  · exact .done _ (arm_err hpre hS hA hreg hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by by_cases h2 : w m0 2 < 2 ^ 32 <;> part_simp hK))
  have htag : (fldsOf (gOf σ13A ((arm 319).envAt k g st.data))).tag = 13 := rfl
  exact chk_final hp hpre hS hfree hSf _ _ _ rfl (arm_chk hpre hS hA hreg rfl hm hpc (σ := σ13A)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (h := .fieldLimbs (w m0 2) (w m0 3) (w m0 4)) (used := 3) (by part_simp hK) rfl (by decide)
    (htag.trans_lt (by decide)) (by
      show ((Sym.load 3 24 8).eval _).toNat < 2 ^ 32
      rw [hR 24 (by decide) (by decide)]; simp only [Nat.reduceDiv]; omega)
    (fun _ ↦ ⟨htag, wmod hR 2 (hw := by omega), wmod hR 3 (hw := by omega),
      wmod hR 4 (hw := by omega)⟩)
    (blkOf_nil (by rw [htag]; decide) (by rw [htag]; decide) (by rw [htag]; decide)
      (by rw [htag]; decide)))

end

end ProverX64V3Clmul.Shim.DecodeHint
