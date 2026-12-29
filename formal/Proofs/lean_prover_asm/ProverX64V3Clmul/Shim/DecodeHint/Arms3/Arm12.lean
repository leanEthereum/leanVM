module

public import ProverX64V3Clmul.Shim.DecodeHint.Arms3.Leaf12
public meta import ProverX64V3Clmul.Shim.DecodeHint.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# `decode_hint`'s arm `WindowsExp`

Kind `12`: the counts below `2^32`, the windows within `192` bits (`win_eval`), to `chk`
(`arm12_leaf`). The walk and its leaves' checks in one module (rule 14).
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

sym_walk wArm12 := run code (jumpTable code) cuts (arm 101).i (arm 101).S

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **`WindowsExp`**: words `6` to `8` below `2^32`, the windows within `192` bits, word `2`, the
destination (words `3`, `4`), word `5`. -/
theorem arm12_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hK : w m0 1 = 12)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 101) (ArmP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  have hreg : ((arm 101).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 101).envAt k g st.data)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  refine At2.walk hp hA wArm12 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals
    rintro st' ⟨hm, hc, hpc⟩
    cond_simp hR hc
  -- the first three: a count word not below `2^32`
  iterate 3
    · exact .done _ (arm_err hpre hS hA hreg hm hpc (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by part_simp hK))
  -- the rest: the counts below `2^32`, the windows' sum computed
  all_goals
    have hw := win_eval hR (by omega) (by omega) (by omega)
    rw [hw] at hc
  all_goals try exact .done _ (arm_err hpre hS hA hreg hm hpc (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by part_simp hK))
  · exact arm12_leaf hp hpre hS hfree hSf hA hR (bd := .heap (w m0 4)) (by omega) ⟨by omega, rfl⟩
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by part_simp hK) hm hpc
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact arm12_leaf hp hpre hS hfree hSf hA hR (bd := .stack (w m0 4)) (by omega) ⟨by omega, rfl⟩
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by part_simp hK) hm hpc
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end

end ProverX64V3Clmul.Shim.DecodeHint
