module

public import ProverX64V3Clmul.Shim.DecodeHint.Arms3.Lits.Arith

/-!
# `decode_hint`'s `WindowsExp` leaf at `chk`

The windows' sum, and a leaf of the arm at `chk` to `Done`.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Start (DecodeHintPre)
open ProverX64V3Clmul.Shim.Callees (NoH objAddrs)
open ProverX64V3Clmul.Shim.DecodeOp (toNat_trunc32 eval_orhl_lo eval_orhl_hi eval_lohi_lo eval_lohi_hi)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf : Nat} {g : Nat → BitVec 64} {st : MachineState}


/-- `WindowsExp`'s check `192 < start + width · count`, its words below `2^32`. -/
theorem win_eval {E : Env}
    (hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval E).toNat = w m0 (o / 8))
    (h6 : w m0 6 < 2 ^ 32) (h7 : w m0 7 < 2 ^ 32) (h8 : w m0 8 < 2 ^ 32) :
    ((Sym.bin .add .W64 (.load 3 48 8) (.bin .mul .W64 (.load 3 64 8) (.load 3 56 8))).eval E).toNat =
      w m0 6 + w m0 7 * w m0 8 := by
  have e6 : ((Sym.load 3 48 8).eval E).toNat = w m0 6 := hR 48 (by decide) (by decide)
  have e7 : ((Sym.load 3 56 8).eval E).toNat = w m0 7 := hR 56 (by decide) (by decide)
  have e8 : ((Sym.load 3 64 8).eval E).toNat = w m0 8 := hR 64 (by decide) (by decide)
  rw [win_sum _ _ _ _ (by rw [e6]; exact h6) (by rw [e8]; exact h8) (by rw [e7]; exact h7), e6, e7, e8]

/-- **A `WindowsExp` leaf at `chk`**, the destination `bd` of the kind word `3`. -/
theorem arm12_leaf (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 101) (ArmP rt σ0 m0) g st (rtRel σ0.own))
    (hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 101).envAt k g st.data)).toNat =
      w m0 (o / 8))
    {bd : LeanVM.Prover.Exec.BitsDest} (h3 : w m0 3 < 2) (hbd : DestF (w m0 3) (w m0 4) bd)
    (h2 : w m0 2 < 2 ^ 32) (h4 : w m0 4 < 2 ^ 32) (h5 : w m0 5 < 2 ^ 32) (h6 : w m0 6 < 2 ^ 32)
    (h7 : w m0 7 < 2 ^ 32) (h8 : w m0 8 < 2 ^ 32)
    (hpart : armPart (recOf (w m0)) names arms =
      pure (.windowsExp (w m0 2) bd (w m0 5) (w m0 6) (w m0 7) (w m0 8), 7, arms))
    {st' : MachineState} {Sy : SState} (hm : Match ((arm 101).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + chk.i)) (hok : edgeOk2 σ12A (arm 101) chk 8 Sy [] = true)
    (hcv : ((arm 101).dirty ++ []).all (covered σ12A [] (arm 101) chk) = true)
    (hwl : writesWithin Sy [] = true) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st' := by
  have hreg : ((arm 101).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have htag : (fldsOf (gOf σ12A ((arm 101).envAt k g st.data))).tag = 12 := rfl
  have e3 : ((Sym.load 3 24 8).eval ((arm 101).envAt k g st.data)).toNat % 2 ^ 32 = w m0 3 :=
    wmod hR 3 (hw := by omega)
  have e4 : ((Sym.load 3 32 8).eval ((arm 101).envAt k g st.data)).toNat % 2 ^ 32 = w m0 4 :=
    wmod hR 4 (hw := h4)
  exact chk_final hp hpre hS hfree hSf _ _ _ rfl (arm_chk hpre hS hA hreg rfl hm hpc (σ := σ12A)
    hok hcv hwl hpart rfl (by decide) (htag.trans_lt (by decide))
    (by show ((Sym.load 3 40 8).eval _).toNat < 2 ^ 32
        rw [hR 40 (by decide) (by decide)]; exact h5)
    (fun _ ↦ ⟨htag, wmod hR 2 (hw := h2), wmod hR 5 (hw := h5), wmod hR 6 (hw := h6),
      wmod hR 7 (hw := h7), wmod hR 8 (hw := h8), by
        show DestF ((destSym.eval ((arm 101).envAt k g st.data)).toNat % 2 ^ 32)
          ((destSym.eval ((arm 101).envAt k g st.data)).toNat / 2 ^ 32 % 2 ^ 32) bd
        rw [destSym_lo, destSym_hi, e3, e4]
        exact hbd⟩)
    (blkOf_nil (by rw [htag]; decide) (by rw [htag]; decide) (by rw [htag]; decide)
      (by rw [htag]; decide)))

end

end ProverX64V3Clmul.Shim.DecodeHint
