module

public import ProverX64V3Clmul.Shim.DecodeHint.ArmKit
public meta import ProverX64V3Clmul.Shim.DecodeHint.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# `decode_hint`'s arms of one or two `u32`

`FrameAddress` (kind `0`), `Alloc` (`2`), `AllocDyn` (`3`), `CellAddress` (`5`), `Inverse` (`14`):
the words checked below `2^32`, `BAD_INPUT` if one is not (`arm_err`), else the hint in
registers at `chk` (`arm_chk`).
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Start (DecodeHintPre)
open ProverX64V3Clmul.Shim.Callees (NoH)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

sym_walk wArm0 := run code (jumpTable code) cuts (arm 17).i (arm 17).S
sym_walk wArm2 := run code (jumpTable code) cuts (arm 165).i (arm 165).S
sym_walk wArm3 := run code (jumpTable code) cuts (arm 198).i (arm 198).S
sym_walk wArm5 := run code (jumpTable code) cuts (arm 266).i (arm 266).S
sym_walk wArm14 := run code (jumpTable code) cuts (arm 27).i (arm 27).S

/-- The ghosts at `chk` from `FrameAddress`'s block. -/
def σ0A : List (Nat × Sym) :=
  [(22, .lit 0), (23, .load 3 16 8), (24, .lit 0), (25, .reg .rsi), (26, .reg .rdi), (27, .lit 0),
    (28, .lit 24), (29, .lit 0)]

/-- The ghosts at `chk` from a block of two `u32` and the tag `t`. -/
def σ2A (t : Nat) : List (Nat × Sym) :=
  [(22, .lit 0), (23, .load 3 16 8), (24, .load 3 24 8), (25, .reg .rsi), (26, .reg .rdi),
    (27, .lit 0), (28, .lit 32), (29, .lit t)]

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **`FrameAddress`**: word `2` below `2^32`. -/
theorem arm0_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hK : w m0 1 = 0)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 17) (ArmP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  have hreg : ((arm 17).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 17).envAt k g st.data)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  refine At2.walk hp hA wArm0 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · cond_simp hR hc
    exact .done _ (arm_err hpre hS hA hreg hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by part_simp hK))
  · cond_simp hR hc
    exact chk_final hp hpre hS hfree hSf _ _ _ rfl (arm_chk hpre hS hA hreg rfl hm hpc (σ := σ0A)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (h := .frameAddress (w m0 2))
      (used := 1) (by part_simp hK) rfl (by decide) (by exact (show (0 : Nat) < 16 by decide))
      (by exact (show (0 : Nat) < 2 ^ 32 by decide))
      (fun _ ↦ ⟨rfl, by
        show ((Sym.load 3 16 8).eval ((arm 17).envAt k g st.data)).toNat % 2 ^ 32 = _
        rw [hR 16 (by decide) (by decide)]
        exact Nat.mod_eq_of_lt hc⟩) rfl)

/-- **`Alloc`** (kind `2`): words `2` and `3` below `2^32`. -/
theorem arm2_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hK : w m0 1 = 2)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 165) (ArmP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  have hreg : ((arm 165).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 165).envAt k g st.data)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  refine At2.walk hp hA wArm2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · cond_simp hR hc
    exact .done _ (arm_err hpre hS hA hreg hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by by_cases h2 : w m0 2 < 2 ^ 32 <;> part_simp hK))
  · cond_simp hR hc
    have e2 : ((Sym.load 3 16 8).eval ((arm 165).envAt k g st.data)).toNat = w m0 2 :=
      hR 16 (by decide) (by decide)
    have e3 : ((Sym.load 3 24 8).eval ((arm 165).envAt k g st.data)).toNat = w m0 3 :=
      hR 24 (by decide) (by decide)
    exact chk_final hp hpre hS hfree hSf _ _ _ rfl (arm_chk hpre hS hA hreg rfl hm hpc
      (σ := σ2A 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (h := .alloc (w m0 2) (w m0 3)) (used := 2) (by part_simp hK) rfl (by decide)
      (by exact (show (2 : Nat) < 16 by decide))
      (show ((Sym.load 3 24 8).eval ((arm 165).envAt k g st.data)).toNat < 2 ^ 32 by rw [e3]; exact hc.2)
      (fun _ ↦ ⟨rfl, show ((Sym.load 3 16 8).eval ((arm 165).envAt k g st.data)).toNat % 2 ^ 32 = _ by
          rw [e2]; exact Nat.mod_eq_of_lt hc.1,
        show ((Sym.load 3 24 8).eval ((arm 165).envAt k g st.data)).toNat % 2 ^ 32 = _ by
          rw [e3]; exact Nat.mod_eq_of_lt hc.2⟩) rfl)

/-- **`AllocDyn`** (kind `3`): words `2` and `3` below `2^32`. -/
theorem arm3_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hK : w m0 1 = 3)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 198) (ArmP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  have hreg : ((arm 198).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 198).envAt k g st.data)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  refine At2.walk hp hA wArm3 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · cond_simp hR hc
    exact .done _ (arm_err hpre hS hA hreg hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by by_cases h2 : w m0 2 < 2 ^ 32 <;> part_simp hK))
  · cond_simp hR hc
    have e2 : ((Sym.load 3 16 8).eval ((arm 198).envAt k g st.data)).toNat = w m0 2 :=
      hR 16 (by decide) (by decide)
    have e3 : ((Sym.load 3 24 8).eval ((arm 198).envAt k g st.data)).toNat = w m0 3 :=
      hR 24 (by decide) (by decide)
    exact chk_final hp hpre hS hfree hSf _ _ _ rfl (arm_chk hpre hS hA hreg rfl hm hpc
      (σ := σ2A 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (h := .allocDyn (w m0 2) (w m0 3)) (used := 2) (by part_simp hK) rfl (by decide)
      (by exact (show (3 : Nat) < 16 by decide))
      (show ((Sym.load 3 24 8).eval ((arm 198).envAt k g st.data)).toNat < 2 ^ 32 by rw [e3]; exact hc.2)
      (fun _ ↦ ⟨rfl, show ((Sym.load 3 16 8).eval ((arm 198).envAt k g st.data)).toNat % 2 ^ 32 = _ by
          rw [e2]; exact Nat.mod_eq_of_lt hc.1,
        show ((Sym.load 3 24 8).eval ((arm 198).envAt k g st.data)).toNat % 2 ^ 32 = _ by
          rw [e3]; exact Nat.mod_eq_of_lt hc.2⟩) rfl)

/-- **`CellAddress`** (kind `5`): words `2` and `3` below `2^32`. -/
theorem arm5_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hK : w m0 1 = 5)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 266) (ArmP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  have hreg : ((arm 266).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 266).envAt k g st.data)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  refine At2.walk hp hA wArm5 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · cond_simp hR hc
    exact .done _ (arm_err hpre hS hA hreg hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by by_cases h2 : w m0 2 < 2 ^ 32 <;> part_simp hK))
  · cond_simp hR hc
    have e2 : ((Sym.load 3 16 8).eval ((arm 266).envAt k g st.data)).toNat = w m0 2 :=
      hR 16 (by decide) (by decide)
    have e3 : ((Sym.load 3 24 8).eval ((arm 266).envAt k g st.data)).toNat = w m0 3 :=
      hR 24 (by decide) (by decide)
    exact chk_final hp hpre hS hfree hSf _ _ _ rfl (arm_chk hpre hS hA hreg rfl hm hpc
      (σ := σ2A 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (h := .cellAddress (w m0 2) (w m0 3)) (used := 2) (by part_simp hK) rfl (by decide)
      (by exact (show (5 : Nat) < 16 by decide))
      (show ((Sym.load 3 24 8).eval ((arm 266).envAt k g st.data)).toNat < 2 ^ 32 by rw [e3]; exact hc.2)
      (fun _ ↦ ⟨rfl, show ((Sym.load 3 16 8).eval ((arm 266).envAt k g st.data)).toNat % 2 ^ 32 = _ by
          rw [e2]; exact Nat.mod_eq_of_lt hc.1,
        show ((Sym.load 3 24 8).eval ((arm 266).envAt k g st.data)).toNat % 2 ^ 32 = _ by
          rw [e3]; exact Nat.mod_eq_of_lt hc.2⟩) rfl)

/-- **`Inverse`** (kind `14`): words `2` and `3` below `2^32`. -/
theorem arm14_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hK : w m0 1 = 14)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 27) (ArmP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  have hreg : ((arm 27).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 27).envAt k g st.data)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  refine At2.walk hp hA wArm14 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · cond_simp hR hc
    exact .done _ (arm_err hpre hS hA hreg hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by by_cases h2 : w m0 2 < 2 ^ 32 <;> part_simp hK))
  · cond_simp hR hc
    have e2 : ((Sym.load 3 16 8).eval ((arm 27).envAt k g st.data)).toNat = w m0 2 :=
      hR 16 (by decide) (by decide)
    have e3 : ((Sym.load 3 24 8).eval ((arm 27).envAt k g st.data)).toNat = w m0 3 :=
      hR 24 (by decide) (by decide)
    exact chk_final hp hpre hS hfree hSf _ _ _ rfl (arm_chk hpre hS hA hreg rfl hm hpc
      (σ := σ2A 14) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (h := .inverse (w m0 2) (w m0 3)) (used := 2) (by part_simp hK) rfl (by decide)
      (by exact (show (14 : Nat) < 16 by decide))
      (show ((Sym.load 3 24 8).eval ((arm 27).envAt k g st.data)).toNat < 2 ^ 32 by rw [e3]; exact hc.2)
      (fun _ ↦ ⟨rfl, show ((Sym.load 3 16 8).eval ((arm 27).envAt k g st.data)).toNat % 2 ^ 32 = _ by
          rw [e2]; exact Nat.mod_eq_of_lt hc.1,
        show ((Sym.load 3 24 8).eval ((arm 27).envAt k g st.data)).toNat % 2 ^ 32 = _ by
          rw [e3]; exact Nat.mod_eq_of_lt hc.2⟩) rfl)

end

end ProverX64V3Clmul.Shim.DecodeHint
