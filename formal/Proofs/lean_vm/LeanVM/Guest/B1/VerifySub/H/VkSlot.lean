/-
  LeanVM.Guest.B1.VerifySub.H.VkSlot

  `verify_sub`'s `verify_keccak` callee on an honest child: its inputs are the honest ones, and it is complete
  within `verify_keccak`'s bound.
-/

module

public import LeanVM.Guest.B1.VerifySub.H.KidsIn
public import LeanVM.Guest.B1.VerifySub.H.TermC
public import LeanVM.Guest.B1.VerifySub.H.Facts
public import LeanVM.Guest.B1.KeccakGkr.VkCW
import LeanVM.Guest.B1.VerifySub.H.TermCtx
import LeanVM.Guest.B1.VerifySub.H.Vt
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.KeccakClaims.Sound
import LeanVM.Guest.B1.KeccakClaims.Weights
import LeanVM.Guest.B1.Tables.VtC.AHon
import LeanVM.Protocol.Verifier.EqKernel

/-!
# The `verify_keccak` callee

`ChildSegs.kPt_length`, `ChildSegs.tau_bounds`: the `KECCAK` claims' point has the table's height `τ`, between `9`
and `25`. `ChildSegs.kc_hon`: `keccak_claims`' results and end sponge are the honest ones (`kcCs`, `kcEs`, `kcSt`).
`ChildSegs.vk_kidOk`: `verify_keccak`'s callee is complete within `Bvk` by a tree exact at every node, from
`VkCompleteAtBKE`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

theorem kcCs_length (r : E) : (kcCs r).length = keccakOutputWords := by
  rw [kcCs, List.length_take, kcPowers_length]
  decide +kernel

theorem kcEs_length (r : E) : (kcEs r).length = keccakInputWords := by
  rw [kcEs, List.length_drop, kcPowers_length]
  decide +kernel

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The `KECCAK` claims' point has the table's height of coordinates.** -/
theorem kPt_length (hbl : bytecode.length = 2 ^ 23) : S.kPt.length = S.τ := by
  have h : S.τ ≤ S.H.n := by
    rw [S.τ_eq]; exact Tables.VtHonest.n_ge (H := S.H) S.hrowsL (by norm_num)
  rw [S.kPt_eq hbl, List.length_take, Tables.VtHonest.chiW_length]
  omega

/-- **The `KECCAK` table's height**: `9 ≤ τ ≤ 25`. -/
theorem tau_bounds (hbl : bytecode.length = 2 ^ 23) : 9 ≤ S.τ ∧ S.τ ≤ 25 := by
  refine ⟨?_, by rw [ChildSegs.τ, S.layout_heights]; exact (S.hs_bounds hbl).2⟩
  rw [S.τ_eq]
  have hl : S.rowsN.length = 6 := S.hrowsL
  generalize S.rowsN = l at hl ⊢
  match l, hl with
  | [_, _, _, _, _, _], _ => exact le_max_of_le_right (by decide +kernel)

/-- **`keccak_claims` on the honest child**: its weights and sums the honest ones, its end sponge
`vtSt`'s. -/
theorem kc_hon (hbl : bytecode.length = 2 ^ 23) :
    S.kcw = ((keccakOutputWeights (kcCs S.H.rWord), dot (kcCs S.H.rWord) S.kOuts),
      (kcEs S.H.rWord, dot (kcEs S.H.rWord) S.kIns)) ∧ S.sKc.Sim ⟨S.vtSt, []⟩ := by
  have h5 : S.s5.Sim S.H.s3 := (S.H_run (S.s4_pend hbl)).2.2.1
  have hr := (runsTo_keccakClaims S.H.s3 S.kOuts S.kIns).sim h5 (Fs.Sim.refl _)
  obtain ⟨ea, et, -⟩ := Tables.runsTo_det S.runKc hr S.c5 (r1 := []) (r2 := []) (by rw [S.xsKc_nil])
  have hv : S.vtSt = S.H.s3.squeeze.2.state := S.H_S'
  exact ⟨ea, et.1.trans (by rw [hv]), et.2.trans rfl⟩

/-- **`verify_keccak`'s callee on an honest child** within `Bvk`, exact at every node. -/
theorem vk_kidOk (hbl : bytecode.length = 2 ^ 23) {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ Bvk : ℕ}
    (hvk : VkCompleteAtBKE fs cert κ Bvk) (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ) (Q : VsKidSlots) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 10 noKid) Bvk ExE := by
  obtain ⟨h9, h24⟩ := S.tau_bounds hbl
  have hkl := S.kPt_length hbl
  obtain ⟨hkw, hsk⟩ := S.kc_hon hbl
  have hrk : RunsTo (verifyKeccak S.τ (S.kPt.take S.τ)
      (keccakOutputWeights (kcCs S.H.rWord), dot (kcCs S.H.rWord) S.kOuts) (kcEs S.H.rWord, dot (kcEs S.H.rWord) S.kIns))
      ⟨S.vtSt, []⟩ S.xsKk (S.kc.2.1, S.kc.2.2) S.s6 := by
    rw [List.take_of_length_le hkl.le]
    have h := S.runKk
    rw [hkw] at h
    exact h.sim hsk.symm (Fs.Sim.refl _)
  intro pv
  refine ⟨fun _ fp ↦ ?_, fun h ↦ nomatch h⟩
  obtain ⟨n, Lown, rets, Lout, hn, ⟨q, hq, hL⟩, hw, hd, hR⟩ :=
    hvk S.τ S.vtSt S.kPt (kcCs S.H.rWord) (kcEs S.H.rWord) S.xsKk S.kc.2.1 S.kc.2.2 (dot (kcCs S.H.rWord) S.kOuts)
      (dot (kcEs S.H.rWord) S.kIns) (ptr (vb bs 1)) S.s6 (stAt (vtRes pv) 0) (S.cK bs) (vb bs 13) (vb bs 14)
      (vb bs 11) (vb bs 12) h9 (by omega) hkl.ge (kcCs_length _) (kcEs_length _)
      ⟨⟨_, _, none⟩, rfl, rfl, rfl⟩ hrk fp
  refine ⟨n, Lown, rets, Lout, hn, ?_, hw, hd, hR⟩
  show StOut S.s6.perm [] [ptr (S.cK bs) * gen ^ S.xsKk.length, S.s6.squeeze.1] rets Lout
  exact ⟨q, S.s6.squeeze.2.state, rfl, by rw [hq]; rfl, by rw [hL]; exact List.mem_singleton_self _⟩

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
