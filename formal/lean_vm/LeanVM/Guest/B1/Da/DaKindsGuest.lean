/-
  LeanVM.Guest.B1.Da.DaKindsGuest

  LeanDA's token values in the guest, and `da_verify`'s completeness decorated on them.
-/

module

public import LeanVM.Guest.B1.Da.DvK
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs

/-!
# LeanDA's token values, in the guest

`daKinds_guest`: the guest's token values (`guestTk`) are LeanDA's (`DaKinds`), from the generated table, by the
kernel. `dv_completeAtB_zG`: `dv_completeAtB_zK` on them.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

theorem daNoTok_bits : daNoTok.all (fun f => tokBits f == 0) = true := by decide +kernel

theorem dc_bits : tokBits fn_idx% «da_verify_cell» = (2 ^ 15 - 1) <<< 514 := by decide +kernel

/-- **LeanDA's token values in the guest.** -/
theorem daKinds_guest : DaKinds guestTk := by
  refine ⟨fun f hf v => ?_, fun v => ?_⟩
  · have h := List.all_eq_true.mp daNoTok_bits f hf
    simp only [beq_iff_eq] at h
    simp [tkOf, tb, h]
  · simp only [tkOf, tb, dc_bits, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases h1 : 514 ≤ v.idx <;> by_cases h2 : v.idx < 529 <;> simp [h1, h2] <;> omega

open LeanVM.Guest.Value LeanVM.Guest.B1.Fwd LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (CompleteAtDTB Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

/-- **`da_verify` is complete by a tree decorated over every heap** on the guest's token values
(`dv_completeAtB_zK`). -/
theorem dv_completeAtB_zG {fs : FnId → ℕ} {cert : FnId → V → ℕ} (hrf : Lift.RunsFit fs cert) {SB SK : FnId → ℕ}
    (hS : DvStaticB fs SB SK) {r L : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ LeanDa.maxRows) (hL : 2 ^ L = LeanDa.maxRows)
    {syms : ℕ → ℕ → List E} (hsl : ∀ i j, (syms i j).length = 128)
    {z : E} (hdot : ∀ i < r, ∑ h ∈ Finset.range 128, ∑ e ∈ Finset.range 128,
      dualAt z (128 * h + e) * (syms i h).getD e 0 = 0)
    {Lin : Layout} {tb : ℕ} (hbt : ∀ rd, MemL rd Lin → CountWords rd (gen ^ tb))
    (hbr : ∀ v ≤ LeanDa.maxRows, RegionL Lin (tb + v)) :
    CompleteAtDTB fs cert 16 fn_idx% «da_verify» Lin [gen ^ tb]
      (Returns (digestCells (daRoot r L syms) ++ [z]))
      (fun t => dvNHzC r L z (blobLFrom r (fun i => blobNH fs SB SK syms i) r 0) t ∧
        t.KSpecAll coreProgram guestTk)
      (dvB fs SB SK r L) :=
  dv_completeAtB_zK daKinds_guest hrf hS hr1 hr hL hsl hdot hbt hbr

end

end LeanVM.Guest.B1.Da
