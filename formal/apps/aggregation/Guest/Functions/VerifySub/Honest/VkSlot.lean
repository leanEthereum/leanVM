/-
  Guest.Functions.VerifySub.Honest.VkSlot

  `verify_sub`'s `verify_keccak` callee on an honest child: its inputs are the honest ones, and it is complete
  within `verify_keccak`'s bound.
-/

module

public import Guest.Functions.VerifySub.Honest.KidsIn
public import Guest.Functions.VerifySub.Honest.TermC
public import Guest.Functions.VerifySub.Honest.Facts
public import Guest.Functions.KeccakGkr.VkCW
import Guest.Functions.VerifySub.Honest.TermCtx
import Guest.Functions.VerifySub.Honest.Vt
import Guest.Functions.VerifySub.Honest.Runs
import Guest.Functions.KeccakClaims.Sound
import Guest.Functions.Tables.VerifyTablesComplete.AHon
import Iop.Verifier.EqKernel

/-!
# The `verify_keccak` callee

`ChildSegs.kPt_length`, `ChildSegs.tau_bounds`: the `KECCAK` claims' point has the table's height `τ`, between `9`
and `24`. `ChildSegs.kc_hon`: `keccak_claims`' results and end sponge are the honest ones (`kcCs`, `kcEs`, `kcSt`).
`ChildSegs.vk_kidOk`: `verify_keccak`'s callee is complete within `Bvk` by a tree exact at every node, from
`VkCompleteAtBKE`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory
open Iop
open Common Common.Parameters

@[expose] public section

theorem kcCs_length (S : KeccakState) : (kcCs S).length = keccakOutputWords := by
  rw [kcCs, List.length_take, eqKernel_length, kcRs, vs_squeezeN_length]
  decide +kernel

theorem kcEs_length (S : KeccakState) : (kcEs S).length = keccakInputWords := by
  rw [kcEs, List.length_take, List.length_drop, eqKernel_length, kcRs, vs_squeezeN_length]
  decide +kernel

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The `KECCAK` claims' point has the table's height of coordinates.** -/
theorem kPt_length (hbl : bytecode.length = 2 ^ 23) : S.kPt.length = S.τ := by
  have h : S.τ ≤ S.H.n := by
    rw [S.τ_eq]; exact Tables.VtHonest.n_ge (H := S.H) S.hrowsL (by norm_num)
  rw [S.kPt_eq hbl, List.length_take, Tables.VtHonest.chiW_length]
  omega

/-- **The `KECCAK` table's height**: `9 ≤ τ ≤ 24`. -/
theorem tau_bounds (hbl : bytecode.length = 2 ^ 23) : 9 ≤ S.τ ∧ S.τ ≤ 24 := by
  refine ⟨?_, by rw [ChildSegs.τ, S.layout_heights]; exact (S.hs_bounds hbl).2⟩
  rw [S.τ_eq]
  have hl : S.rowsN.length = 6 := S.hrowsL
  generalize S.rowsN = l at hl ⊢
  match l, hl with
  | [_, _, _, _, _, _], _ => exact le_max_of_le_right (by decide +kernel)

/-- **`keccak_claims` on the honest child**: its weights and sums the honest ones, its end sponge `kcSt`'s. -/
theorem kc_hon (hbl : bytecode.length = 2 ^ 23) :
    S.kcw = ((keccakOutputWeights (kcCs S.vtSt), dot (kcCs S.vtSt) S.kOuts),
      (kcEs S.vtSt, dot (kcEs S.vtSt) S.kIns)) ∧ S.sKc.Sim ⟨S.kcSt, []⟩ := by
  have h5 : S.s5.Sim ⟨S.vtSt, []⟩ := (S.H_run (S.s4_pend hbl)).2.2.1
  have hr := (runsTo_keccakClaims S.vtSt S.kOuts S.kIns).sim h5 (Fs.Sim.refl _)
  obtain ⟨ea, et, -⟩ := Tables.runsTo_det S.runKc hr S.c5 (r1 := []) (r2 := []) (by rw [S.xsKc_nil])
  exact ⟨ea, et.1, et.2.trans (squeezeN_pend _ _ rfl)⟩

/-- **`verify_keccak`'s callee on an honest child** within `Bvk`, exact at every node. -/
theorem vk_kidOk (hbl : bytecode.length = 2 ^ 23) {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ Bvk : ℕ}
    (hvk : VkCompleteAtBKE fs cert κ Bvk) (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ) (Q : VsKidSlots) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 12 noKid) Bvk ExE := by
  obtain ⟨h9, h24⟩ := S.tau_bounds hbl
  have hkl := S.kPt_length hbl
  obtain ⟨hkw, hsk⟩ := S.kc_hon hbl
  have hrk : RunsTo (verifyKeccak S.τ (S.kPt.take S.τ)
      (keccakOutputWeights (kcCs S.vtSt), dot (kcCs S.vtSt) S.kOuts) (kcEs S.vtSt, dot (kcEs S.vtSt) S.kIns))
      ⟨S.kcSt, []⟩ S.xsKk (S.kc.2.1, S.kc.2.2) S.s6 := by
    rw [List.take_of_length_le hkl.le]
    have h := S.runKk
    rw [hkw] at h
    exact h.sim hsk.symm (Fs.Sim.refl _)
  intro pv
  refine ⟨fun _ fp ↦ ?_, fun h ↦ nomatch h⟩
  obtain ⟨n, Lown, rets, Lout, hn, ⟨q, hq, hL⟩, hw, hd, hR⟩ :=
    hvk S.τ S.kcSt S.kPt (kcCs S.vtSt) (kcEs S.vtSt) S.xsKk S.kc.2.1 S.kc.2.2 (dot (kcCs S.vtSt) S.kOuts)
      (dot (kcEs S.vtSt) S.kIns) (ptr (vb bs 1)) S.s6 (stAt (kcRes pv) 0) (S.cK bs) (vb bs 14) (vb bs 15)
      (vb bs 12) (vb bs 13) (sqE + winTabAt) h9 (by omega) hkl.ge (kcCs_length _) (kcEs_length _)
      ⟨⟨_, _, none⟩, rfl, rfl, rfl⟩ hrk fp
  refine ⟨n, Lown, rets, Lout, hn, ?_, hw, hd, hR⟩
  show StOut S.s6.perm [] [ptr (S.cK bs) * gen ^ S.xsKk.length] rets Lout
  exact ⟨q, S.s6.perm, rfl, by rw [hq]; rfl, by rw [hL]; exact List.mem_singleton_self _⟩

end ChildSegs

end
end LeanVM.Guest.Functions.VerifySub
