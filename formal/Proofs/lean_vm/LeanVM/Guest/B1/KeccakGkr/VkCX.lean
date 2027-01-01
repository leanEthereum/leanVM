/-
  LeanVM.Guest.B1.KeccakGkr.VkCX

  `verify_keccak`'s final check and return, completely, on the honest data.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCL
public import LeanVM.Guest.B1.KeccakGkr.VkCH
import LeanVM.Guest.B1.KeccakGkr.VkOpen
import LeanVM.Guest.B1.KeccakGkr.OpenLoopP
import LeanVM.Guest.B1.KeccakGkr.Lib
import Mathlib.Data.List.GetD
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The final check, on the honest data

`VkData.P_split`: the opening's rounds are the plain rounds over the pack (`P4`), the loop's
(`P13`) and the slot's (`P6`), one after another. `vkFin_complete`: the final section holds on a
valuation satisfying the body's equations whose memory holds the honest words: its value
(`vkFinA_complete`, read back by `vkFinA_holds`) is the specification's weights against the slices
(`vk_check`), the run's last claim (`D.Ok`), the slot rounds' (`P6`), so the check holds and the
section returns the slices' last run's address and the cursor past them.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Fwd

@[expose] public section

namespace VkData

variable {D : VkData}

/-- **The opening's rounds, in three blocks.** -/
theorem P_split : D.P = (D.P4.1 ++ (D.P13.1 ++ D.P6.1), D.P6.2.1, D.P6.2.2) := by
  have hms : D.ms = D.ms4 ++ (D.rounds ++ D.ms6) := by
    rw [ms4, rounds, ms6, show D.ms.drop (4 + D.nm) = (D.ms.drop 4).drop D.nm by simp [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  have e12 : D.P4.2.2 = ⟨D.S13, []⟩ := Fs.eq_of_pend (plainRun_nil_pend _ _ _)
  have e13 : D.P13.2.2 = ⟨D.S14, []⟩ := Fs.eq_of_pend (plainRun_nil_pend _ _ _)
  have hP4 : plainRun D.ms4 (D.L.1.value + D.g.1 * (D.committed + D.g.1 * D.inv)) D.g.2 = D.P4 := rfl
  have hP13 : plainRun D.rounds D.P4.2.1 D.P4.2.2 = D.P13 := by rw [e12]; rfl
  have hP6 : plainRun D.ms6 D.P13.2.1 D.P13.2.2 = D.P6 := by rw [e13]; rfl
  simp only [VkData.P, hms, plainRun_append, hP4, hP13, hP6]

/-- The last claim is the layers' end. -/
theorem chain_12 (h : D.Ok) : D.chain 12 = D.L := by
  simp only [chain, L]
  rw [List.take_of_length_le (by rw [List.length_range]; exact le_of_eq rfl),
    List.take_of_length_le (by rw [ok_Ts h])]

theorem point_length (h : D.Ok) : D.point.length = D.τ + 6 := by
  rw [point, P, plainRun_length, h.2.2.2.2.2.2.1]; rfl

theorem P4_length (h : D.Ok) : D.P4.1.length = 4 := by
  have := h.2.2.2.2.2.2.1; have := h.1
  rw [P4, plainRun_length, ms4, List.length_take]; omega

theorem P13_length (h : D.Ok) : D.P13.1.length = D.nm := by
  have := h.2.2.2.2.2.2.1; have := h.1
  rw [P13, plainRun_length, rounds, List.length_take, List.length_drop]; simp only [nm]; omega

theorem inst_length (h : D.Ok) : D.inst.length = D.τ := by
  have := h.2.2.1
  simp only [inst, List.length_take]; omega

/-- The pack and the loop's coordinates of the opening's point. -/
theorem point_take (h : D.Ok) : D.point.take D.τ = D.P4.1 ++ D.P13.1 := by
  have h4 := P4_length h
  have h12 := P13_length h
  have := h.1
  have hnm : D.nm = D.τ - 4 := rfl
  rw [point, P_split]
  dsimp only
  rw [← List.append_assoc, List.take_append_of_le_length (by simp only [List.length_append]; omega),
    List.take_of_length_le (by simp only [List.length_append]; omega)]

/-- **The loop's last record's first product** is the specification's factor of the last claim. -/
theorem eq_last (h : D.Ok) :
    eqEval (D.L.1.point.take (D.τ - 4)) ((D.point.take D.τ).drop 4) = eqEval (D.lps.take D.nm) D.P13.1 := by
  have hc : D.L.1.point = D.lps := by
    have e := D.layer_succ h (k := 11) (by norm_num)
    rw [← chain_12 h, e]
    rfl
  rw [hc, point_take h, List.drop_left' (P4_length h)]
  rfl

/-- **The loop's last record's second product** is the instance's factor. -/
theorem eq_inst (h : D.Ok) : eqEval D.inst (D.point.take D.τ) = D.e0 * eqEval (D.pts.take D.nm) D.P13.1 := by
  have hi := inst_length h
  have := h.1
  have hpts : D.pts.take D.nm = D.inst.drop 4 := by
    rw [pts, List.drop_append_of_le_length (by omega), List.take_left' (by simp [nm]; omega)]
  rw [point_take h, hpts, e0, ← Protocol.Whir.Complete.eqEval_append (D.inst.take 4) (D.inst.drop 4) D.P4.1 D.P13.1
    (by simp [P4_length h]; omega), List.take_append_drop]

end VkData

variable {rd : Reader} {w : ℕ → E} {σ : Val}

/-- **The final check and the return, completely, on the honest data.** -/
theorem vkFin_complete {D : VkData} (h : D.Ok) (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ vkFinT, GoodS rd vkSt w σ s) (h11 : σ (.n v% "pack_g") = gen ^ (D.τ - 4))
    (h673 : σ (.n v% "gamma") = D.g.1) (h725 : σ (.n v% "final_claim") = D.P6.2.1)
    (h169 : σ (.n v% "seg_w[0]") = 1 + D.q.1.getD 0 0)
    (hsp : ReadsAt rd (σ (.n v% "slot_z")) (D.point.drop D.τ))
    (hcr : ClaimRec rd ((0 : ℕ) = 1) (σ (.n v% "claims") * gen ^ (22 * 12)) (D.chain 12).1 (D.τ - 3))
    (h706 : ReadsAt rd (σ (.n v% "last_point")) (D.chain 12).1.point)
    (hsl : ReadsAt rd (σ (.n v% "slices")) D.slices) (hzA : ReadsAt rd (σ (.n v% "z_vals")) (D.point.take 4))
    (hcs : ReadsAt rd (σ (.n v% "weights")) (D.cs ++ D.es))
    (h718 : LoadHolds rd (σ (.n v% "opened")) 3 (eqEval (D.lps.take D.nm) D.P13.1))
    (h718' : LoadHolds rd (σ (.n v% "opened")) 4 (D.e0 * eqEval (D.pts.take D.nm) D.P13.1))
    (hW : ∀ q ∈ finPs, ∀ off, q.2.1 ≤ off → off < q.2.2 → ∃ v, LoadHolds rd (σ q.1) off v)
    (hA : (Atom.frameAddr (.n (vkE + 6)) (vRun (slP v% "slice" 15) 12)).Holds rd σ) :
    σ (.n (vkE + 7)) = σ (.n (vkE + 6)) ∧ σ (.n (vkE + 10)) = σ (.n v% "slot_cursor") * gen ^ 64 ∧
      σ (.n (vkE + 11)) = σ (.n (slP v% "slice" 15 + 15)) ∧
      ∀ {next : Prop} {kret : List E → Prop},
        kret [σ (.n (vkE + 7)), σ (.n (vkE + 10)), σ (.n (vkE + 11))] →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkFinT next kret := by
  have hτ1 := h.1
  have hτ2 := h.2.1
  rw [D.chain_12 h] at hcr h706
  have gA : ∀ s ∈ vkFinA, GoodS rd vkSt w σ s := fun s hs ↦
    hg s (by rw [vkFinT]; exact List.mem_append_left _ hs)
  have gT : ∀ s ∈ vkFinTail, GoodS rd vkSt w σ s := fun s hs ↦
    hg s (by rw [vkFinT]; exact List.mem_append_right _ hs)
  have HA : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkFinA next kret := fun hn ↦ vkFinA_complete hσ gA hW hn
  -- the section's value, read back
  have hptL := D.point_length h
  have hslL : D.slices.length = 64 := h.2.2.2.2.2.2.2.1
  have hs : ∀ z < 64, LoadHolds rd (σ (.n v% "slices")) z (D.slices.getD z 0) := fun z hz ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hsl z (by omega)
  obtain ⟨hcs1, hes1⟩ := readsAt_append.1 hcs
  rw [h.2.2.2.1] at hes1
  obtain ⟨lanes, loc, -, hlocL, hw, l3007, lE, hE5, -⟩ :=
    vkFinA_holds (C := fun _ _ _ ↦ True) (next := True) (kret := fun _ ↦ True) hτ1 hτ2 h11 (by simp [hptL]) hsp hcr
        h706 hs
      (by rw [List.length_take, hptL]; omega) hzA h169 h.2.2.2.1 hcs1 h.2.2.2.2.1 hes1
          (HA (next := True) (kret := fun _ ↦ True) trivial)
  rw [loadHolds_unique l3007 h718, loadHolds_unique lE h718', h673] at hE5
  -- the specification's value
  have hq : D.q.1 = [D.q.1.getD 0 0] := rfl
  have hvc := vk_check (cs := D.cs) hτ1 (D.inst_length h) D.inputs D.outv D.committed (D.q.1.getD 0 0)
    hcr.2.1 hcr.1 hlocL hw D.g.1 hptL hslL
  rw [D.eq_last h, D.eq_inst h] at hvc
  have hok : dot (vkWeights D.τ D.inst D.inputs D.c0 D.L.1 D.g.1 D.point) D.slices = D.P.2.1 :=
    h.2.2.2.2.2.2.2.2
  have hchk : σ (.n (vkE + 5)) = σ (.n v% "final_claim") := by
    rw [h725, show D.P6.2.1 = D.P.2.1 by rw [VkData.P_split], ← hok, hE5]
    exact hvc.symm
  obtain ⟨p7, e10, p11, HT⟩ := vkFinTail_complete (C := fun _ _ _ ↦ True) gT hchk hA
  refine ⟨p7, e10, p11, fun {next kret} hk ↦ ?_⟩
  rw [vkFinT, holdsList_append]
  exact HA (HT hk)

end
end LeanVM.Guest.B1.VerifySub
