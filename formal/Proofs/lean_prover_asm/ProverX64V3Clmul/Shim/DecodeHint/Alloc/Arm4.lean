module

public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.Vw
public import ProverX64V3Clmul.Shim.DecodeHint.Disp
public meta import ProverX64V3Clmul.Shim.DecodeHint.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# `decode_hint`'s arm `AllocArm`

Kind `4`: the count `n` (word `4`) not below `2^32`, or above the sizes left at `arm`, is
`BAD_INPUT`; else `arm` advanced past `n` sizes and the call of `vec_with::<u32>(tmp, n)`
(`vw_call`), then its result (`vw_final`).
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre VwU32Spec)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

sym_walk wArm4 := run code (jumpTable code) cuts (arm 50).i (arm 50).S

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf Sv : Nat}

/-- **`AllocArm`**: the count's checks, the call of `vec_with::<u32>`, its result. -/
theorem arm4_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf + frameSize ≤ S)
    (hvw : VwU32Spec rt Sv) (hSv : Sv + frameSize ≤ S) : ArmFin rt S σ0 names arms m0 k 50 4 := by
  intro g st hK hA
  have hreg : ((arm 50).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 50).envAt k g st.data)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  have hr2 : ((arm 50).envAt k g st.data).regions[2]? = some (reg m0 .r8, 16) := by rw [hreg]; rfl
  -- the sizes left at `arm`: the entry's
  have harm8 : ((Sym.load 2 8 8).eval ((arm 50).envAt k g st.data)).toNat = arms.length := by
    show (((arm 50).envAt k g st.data).load 2 8 8).toNat = _
    rw [Callees.load8, Env.base_eq hr2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _),
      ← hpre.2.2.2.1]
    show wordOf st.data.dmem (reg m0 .r8 + BitVec.ofNat 64 8) 8 =
      wordOf m0.dmem (reg m0 .r8 + BitVec.ofNat 64 8) 8
    exact ProverAsm.Runtime.wordOf_congr fun t ht ↦ by
      rw [addr_add]
      exact arm_kept hpre hS hA hreg rfl (fun _ h ↦ h.elim) (by omega)
  have c1 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 3 32 8) (.lit 32)) (.lit 0)).eval
      ((arm 50).envAt k g st.data) = decide (w m0 4 < 2 ^ 32) := cond_hi (hR 32 rfl (by decide))
  have c2 : (SBool.cmp .ult .W64 (.load 2 8 8) (.load 3 32 8)).eval ((arm 50).envAt k g st.data) =
      decide (arms.length < w m0 4) := by
    rw [eval_ult2, harm8, hR 32 rfl (by decide)]
  refine At2.walk hp hA wArm4 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, DecodeOp.eval_not, c1, c2, Bool.not_eq_true',
    Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, and_true] at hc
  · -- the count not below `2^32`
    exact .done _ (arm_err hpre hS hA hreg hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (alloc_big hK hc))
  · -- fewer sizes left than the count
    obtain ⟨hlt, hn⟩ := hc
    exact .done _ (arm_err hpre hS hA hreg hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (alloc_short hK hn hlt))
  · -- the call of `vec_with::<u32>`, then its result
    obtain ⟨hge, hn⟩ := hc
    exact Eventually.bind (vw_call hpre hS hvw hSv hA hm hpc hK hn (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
      fun st2 h ↦ vw_final hp hpre hS hfree hSf h

end

end ProverX64V3Clmul.Shim.DecodeHint
