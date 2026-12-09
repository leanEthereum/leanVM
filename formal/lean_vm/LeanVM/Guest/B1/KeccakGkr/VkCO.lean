/-
  LeanVM.Guest.B1.KeccakGkr.VkCO

  `verify_keccak`'s inputs and final check, on its layout.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCQ
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.KeccakGkr.VkCM
import LeanVM.Guest.B1.KeccakGkr.VkCE
import LeanVM.Guest.B1.KeccakGkr.VkCF
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The inputs and the check, on the layout

`last_word`: the last claim's record (`claims·g^528`), as the last layer wrote it. `in_on`: the
inputs hold on the layout (`vkIn_complete`): the pack's and the slot's plain rounds return their
honest words, the slices end the run with a full queue (`D.sF`). `fin_on`: the check holds (by the
honest run's, `VkData.Ok.final`) and the function returns the capacity after the slices and the
cursor past the stream.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

namespace VkData

variable {D : VkData} {rd : Reader} {B curE chiE owE ipE slE tbE stE : ℕ} {ls : ℕ → ℕ}

theorem L_next (h : D.Ok) : D.L.1 = (D.layer 23).next := by
  rw [L_eq h, D.layer_succ h (by norm_num : 23 < 24)]

theorem layer24_c (h : D.Ok) : (D.layer 24).c = D.L.1 := by
  show (D.chain 24).1 = _
  rw [L_eq h]

/-- The last claim's record. -/
theorem outWs_last (h : D.Ok) : D.outWs ls 23 = [D.L.1.value, sumE D.L.1.mu, ptr (ls 23),
    ptr (ls 23 + (D.layer 23).y + 88), ptr (ls 23 + (D.layer 23).y + 77),
    ptr (ls 23 + (D.layer 23).y + 113)] ++ D.L.1.mu := by
  rw [outWs, LayerData.outW, L_next h]

/-- Word `k` of the last claim's record. -/
theorem last_word (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE ls) {p : E} (h201 : p = ptr (B + 6))
    {k : ℕ} (hk : k < 22) : LoadHolds rd p (528 + k) ((D.outWs ls 23).getD k 0) :=
  rec_word h hm h201 (s := 24) le_rfl hk

theorem point_low (h : D.Ok) {t : ℕ} (ht : t < 4) : D.point.getD t 0 = D.I.1.getD t 0 := by
  rw [point_eq, List.append_assoc, List.getD_append _ _ _ _ (by rw [I1_length h]; exact ht)]

theorem sRets_cap (h : D.Ok) :
    (List.range 5).map (fun j ↦ (D.sRets curE).getD j 0) = D.S.2.2.cap := by
  apply List.ext_getElem (by simp [(S_ok h).2])
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range, sRets]
  rw [List.getD_append _ _ _ _ h2, List.getD_eq_getElem _ _ h2]

theorem sRets_cur (h : D.Ok) : (D.sRets curE).getD 5 0 = ptr (curE + D.lcur 24 + 18) := by
  rw [sRets, List.getD_append_right _ _ _ _ (by rw [(S_ok h).2]), (S_ok h).2]
  simp only [Nat.sub_self, List.getD_cons_zero, cL, ptr_mul_gen]

theorem sRets_val (h : D.Ok) : (D.sRets curE).getD 6 0 = D.S.2.1 := by
  rw [sRets, List.getD_append_right _ _ _ _ (by rw [(S_ok h).2]; norm_num), (S_ok h).2]
  rfl

/-- **The inputs, on the layout.** -/
theorem in_on (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) :
    σ (.n (val% «verify_keccak» "s36#7")) = D.L.1.value ∧
      (∀ j < 7, σ (.n (val% «verify_keccak» "fs0@26" + j)) = (D.iRets curE).getD j 0) ∧
      σ (.n (val% «verify_keccak» "mu_at_low@16")) = multilinearEval D.L.1.mu D.I.1 ∧
      σ (.n (val% «verify_keccak» "in_slot")) = ptr ipE * gen ^ D.τ ∧
      (∀ j < 7, σ (.n (val% «verify_keccak» "fs0@27" + j)) = (D.sRets curE).getD j 0) ∧
      D.sF.pend.length = rateScalars ∧ capOf D.sF.perm = (cap5 (val% «verify_keccak» "nxt[8]@22")).map σ ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkInT next kret := by
  obtain ⟨-, p6, -, -, p9, p10, -, -, -, -, -, aC, -, aL, -, -⟩ := head_first h hm hσd
  have hσ : ∀ v, σ v = σ (.n v.idx) := by subst hσd; exact (val_good h).1
  have hg : ∀ st ∈ vkInT, GoodS rd vkSt (D.w B curE) σ st := fun st hst ↦ by
    subst hσd
    exact val_good' h (List.mem_append_left _ (List.mem_append_right _ hst))
  have hrec : ∀ k < 22, LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) (528 + k)
      ((D.outWs ls 23).getD k 0) := fun k hk ↦ last_word h hm aC hk
  rw [outWs_last h] at hrec
  obtain ⟨-, -, -, -, mL⟩ := own_mem hm.own
  have mpt := memL_entry hm.lin (b := ipE) (ws := D.point) (by simp [lin])
  obtain ⟨-, -, -, msl⟩ := xs_reads h (memL_entry hm.lin (b := curE) (ws := D.xs) (by simp [lin]))
  have msl' := memL_entry hm.lin (b := slE) (ws := D.slices) (by simp [lin])
  have hmuL : D.L.1.mu.length = 16 := by rw [L_next h]; exact keccakInstanceWeights_length _
  have hv : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 528 D.L.1.value := by
    simpa using hrec 0 (by norm_num)
  have hmu : ∀ k < 16, LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) (534 + k) (D.L.1.mu.getD k 0) := by
    intro k hk
    have := hrec (6 + k) (by omega)
    rw [List.getD_append_right _ _ _ _ (by simp)] at this
    rw [show 534 + k = 528 + (6 + k) by omega]
    simpa using this
  have hlow : ∀ t < 4, LoadHolds rd (σ (.n (val% «verify_keccak» "in_point"))) t (D.I.1.getD t 0) := by
    intro t ht
    rw [p9, ← point_low h ht]
    exact ClaimLay.getD_load mpt (by rw [point_length h]; omega)
  have hT : ∀ t, 1 ≤ t → t ≤ 4 → ∀ i < 2 ^ t, LoadHolds rd (σ (.n (val% «verify_keccak» "low_tree"))) (2 ^ t - 2 + i)
      ((eqKernel (D.I.1.take t)).getD i 0) := fun t h1 h2 i hi ↦ by
    rw [aL]; exact eqLevels_load (by rw [I1_length h]) mL t h1 h2 i hi
  have hcur : ReadsAt rd (D.w B curE (val% «verify_keccak» "fs0@27" + 5)) D.slices := by
    rw [w_s (by norm_num), sRets_cur h]; exact msl
  obtain ⟨e36, e26, emu, eslot, e27, -, hpl, hcp, H⟩ :=
    vkIn_complete hσ hg hv (I1_length h) hlow hT hmuL hmu h.slices_len hcur (by rw [p10]; exact msl')
  have hw : ∀ j < 7, D.w B curE (val% «verify_keccak» "fs0@27" + j) = (D.sRets curE).getD j 0 :=
    fun j hj ↦ w_s hj
  refine ⟨e36, fun j hj ↦ (e26 j hj).trans (w_i hj), emu, by rw [eslot, p9, p6],
    fun j hj ↦ (e27 j hj).trans (hw j hj), ?_, ?_, H⟩
  all_goals rw [List.map_congr_left (fun j hj ↦ hw j (by have := List.mem_range.1 hj; omega)),
    sRets_cap h] at hpl hcp
  all_goals rw [sF, (S_ok h).1]
  · exact hpl
  · exact hcp

/-- **The check and the return, on the layout.** -/
theorem fin_on (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) :
    σ (.n (val% «verify_keccak» "last_point")) = ptr (ls 23) ∧
      σ (.n (val% «verify_keccak» "s58#1")) = 1 + gen ^ (D.τ - 4) ∧ σ (.n (val% «verify_keccak» "s58#2")) = 1 ∧
      σ (.n (val% «verify_keccak» "s58#4")) = ptr ipE * gen ^ 4 ∧
      ∀ {kret : List E → Prop}, kret ((cap5 (val% «verify_keccak» "nxt[8]@22")).map σ ++
          [ptr (curE + D.lcur 24 + 18) * gen ^ 64]) →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkFinT False kret := by
  obtain ⟨-, -, -, -, p9, p10, -, -, h17, -, -, aC, -, -, -, -⟩ := head_first h hm hσd
  obtain ⟨-, -, emu, eslot, e27, -⟩ := in_on h hm hσd
  have hτ1 := h.τ_ge
  have hσ : ∀ v, σ v = σ (.n v.idx) := by subst hσd; exact (val_good h).1
  have hg : ∀ st ∈ vkFinT, GoodS rd vkSt (D.w B curE) σ st := fun st hst ↦ by
    subst hσd
    exact val_good' h (List.mem_append_right _ hst)
  have hrec : ∀ k < 22, LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) (528 + k)
      ((D.outWs ls 23).getD k 0) := fun k hk ↦ last_word h hm aC hk
  rw [outWs_last h] at hrec
  have hL := hm.lay 23 (by norm_num)
  rw [layerBufs_eq] at hL
  have mpt := memL_entry hm.lin (b := ipE) (ws := D.point) (by simp [lin])
  have msl := memL_entry hm.lin (b := slE) (ws := D.slices) (by simp [lin])
  have hpp : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 530 (ptr (ls 23)) := by
    simpa using hrec 2 (by norm_num)
  have hlc : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 532 (ptr (ls 23 + (D.layer 23).y + 77)) := by
    simpa using hrec 4 (by norm_num)
  have hlp : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 531 (ptr (ls 23 + (D.layer 23).y + 88)) := by
    simpa using hrec 3 (by norm_num)
  have hloc : ReadsAt rd (ptr (ls 23 + (D.layer 23).y + 77)) (D.layer 23).locPt := memL_entry hL (by simp)
  have hlanes : ReadsAt rd (ptr (ls 23 + (D.layer 23).y + 88)) (lanesOut (D.layer 23).locPt (D.layer 23).beta.1) :=
    memL_entry hL (by simp)
  have hslot : ReadsAt rd (σ (.n (val% «verify_keccak» "in_slot"))) D.S.1 := by
    rw [eslot]
    rw [point_eq] at mpt
    have := (readsAt_append.1 mpt).2
    rwa [List.length_append, I1_length h, L_point h, ptr_mul_gen,
      show ipE + (4 + (D.τ - 4)) = ipE + D.τ by omega, ← ptr_mul_gen] at this
  have hlocL : (D.layer 23).locPt.length = keccakLocalBits := locPt_length h (by norm_num)
  -- the last claim's weights
  have hw := (D.CL_ok h B chiE ls (s := 24) le_rfl).2.2.2.2.2.2.2.2
  simp only [show firstOf 24 = 0 from rfl, zero_ne_one, ↓reduceIte, CL] at hw
  rw [layer24_c h] at hw
  have hin : σ (.n (val% «verify_keccak» "in_value")) = D.S.2.1 :=
    (e27 6 (by norm_num)).trans (sRets_val h)
  have hchk : σ (.n (val% «verify_keccak» "mu_at_low@16")) * dot (keccakSlotWeights D.S.1 D.L.1.weights) D.slices =
      σ (.n (val% «verify_keccak» "in_value")) := by
    rw [emu, hin]; exact h.final
  obtain ⟨elp, e1, e2, e4, H⟩ := vkFin_complete hσ hg h17 hpp hlc hloc hlocL hlp hlanes
    (lanesOut_length _ _) hw.2.2.2.2 hslot (S1_length h) (by rw [p10]; exact msl) h.slices_len hchk
  have ecur : σ (.n (val% «verify_keccak» "cursor@27")) = ptr (curE + D.lcur 24 + 18) :=
    (e27 5 (by norm_num)).trans (sRets_cur h)
  refine ⟨elp, by rw [e1, h17], e2, by rw [e4, p9], fun {kret} hk ↦ H ?_⟩
  rwa [ecur]

end VkData

end
end LeanVM.Guest.B1.VerifySub
