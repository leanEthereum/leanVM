/-
  LeanVM.Guest.B1.Da.DaCover

  LeanDA's tree loads no token: it is covered (`Tree.TokCover`), owning no token cell.
-/

module

public import LeanVM.Guest.B1.Common.TokCoverPlain
public import LeanVM.Guest.B1.Da.DaKindsGuest
public import LeanVM.Guest.B1.Digest.ClaimLastTok

/-!
# LeanDA, covered

`daReach`: `da_verify` and every function it reaches (`reachIdx`); none loads a token (`noLoadIn`, by the kernel), so
a valid `da_verify` tree is covered (`dv_tokCover`), and `dv_completeAtB_zGC` adds it to `dv_completeAtB_zG`.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- `da_verify` and the functions it reaches. -/
noncomputable def daReach : List ℕ := idx% «da_verify» :: reachIdx 12 [idx% «da_verify»] 0 []

theorem da_cover : coverIn daReach = true := by decide +kernel

theorem da_noLoad : noLoadIn daReach = true := by decide +kernel

theorem da_inL : InL daReach fn_idx% «da_verify» :=
  ⟨idx% «da_verify», List.mem_cons_self, by rw [coreProgram_length]; decide, rfl⟩

/-- **A valid `da_verify` tree is covered.** -/
theorem dv_tokCover {t : Memory.Tree} {rd : Reader} {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    (hn : t.name = fn_idx% «da_verify») : t.TokCover coreProgram guestTk :=
  Tree.TokCover.of_noLoad da_cover (by decide +kernel) da_noLoad hv (hn ▸ da_inL)

open LeanVM.Guest.Value LeanVM.Guest.B1.Fwd LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (CompleteAtDTB Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

/-- **`dv_completeAtB_zG`, its tree covered besides.** -/
theorem dv_completeAtB_zGC {fs : FnId → ℕ} {cert : FnId → V → ℕ} (hrf : Lift.RunsFit fs cert) {SB SK : FnId → ℕ}
    (hS : DvStaticB fs SB SK) {r L : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ LeanDa.maxRows) (hL : 2 ^ L = LeanDa.maxRows)
    {syms : ℕ → ℕ → List E} (hsl : ∀ i j, (syms i j).length = 128)
    {z : E} (hdot : ∀ i < r, ∑ h ∈ Finset.range 128, ∑ e ∈ Finset.range 128,
      dualAt z (128 * h + e) * (syms i h).getD e 0 = 0)
    {Lin : Layout} {tb : ℕ} (hbt : ∀ rd, MemL rd Lin → CountWords rd (gen ^ tb))
    (hbr : ∀ v ≤ LeanDa.maxRows, RegionL Lin (tb + v)) :
    CompleteAtDTB fs cert 16 fn_idx% «da_verify» Lin [gen ^ tb]
      (Returns (digestCells (daRoot r L syms) ++ [z]))
      (fun t => (dvNHzC r L z (blobLFrom r (fun i => blobNH fs SB SK syms i) r 0) t ∧
        t.KSpecAll coreProgram guestTk) ∧ t.TokCover coreProgram guestTk)
      (dvB fs SB SK r L) :=
  Digest.completeAtDTB_and_valid_out (dv_completeAtB_zG hrf hS hr1 hr hL hsl hdot hbt hbr)
    fun _ _ _ t _ _ _ hv hT => by
      obtain ⟨σ, ks, rfl, -⟩ := hT.1
      exact dv_tokCover hv rfl

end

end LeanVM.Guest.B1.Da
