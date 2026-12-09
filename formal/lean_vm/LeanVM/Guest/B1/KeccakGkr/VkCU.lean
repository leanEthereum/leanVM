/-
  LeanVM.Guest.B1.KeccakGkr.VkCU

  `verify_keccak`'s frames match its callees as it places them.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCS
public import LeanVM.Guest.B1.KeccakGkr.FlatGI
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.B1.KeccakGkr.VkCM
import LeanVM.Guest.B1.KeccakGkr.VkCO
import LeanVM.Guest.B1.KeccakGkr.VkCT
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Guest.B1.KeccakGkr.PackComplete
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The frames

`vkCalls_eq`: the calls are the twenty-four layers' (`layerCall`), the two plain rounds' and the copy
loop's. `calls_match`: on the layout, the twenty-seven frames the body sets up are the callees
`D.kids` at the frame pointers `fps`: their ids, whether entered, their arguments, and their returns
are what the callees return.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

theorem vkCalls_eq : vkCalls = (List.range 24).map layerCall ++ [plain4Call, plain5Call, copyCall] := by
  rw [vkCalls, show val% «verify_keccak» "claim_flips@1" = vkStepB 1 from rfl, stepsLCalls_eq 23 1 le_rfl,
    List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [List.cons_append]
  congr 2

namespace VkData

variable {D : VkData} {rd : Reader} {B curE chiE owE ipE slE tbE stE : ℕ} {fs : FnId → ℕ}
  {fps : List ℕ}

theorem gen_ne (h : D.Ok) : 1 + gen ^ (D.τ - 4) ≠ 0 :=
  gen_pow_ne_one (by have := h.τ_ge; omega) (by have := h.τ_le; unfold ordG; omega)

theorem mr {σ : Val} {b n : ℕ} {L : List E} (hL : L.length = n) (hj : ∀ j < n, σ (.n (b + j)) = L.getD j 0) :
    ((List.range n).map fun j ↦ V.n (b + j)).map σ = L := by
  apply List.ext_getElem (by simp [hL])
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  rw [hj j h1, List.getD_eq_getElem _ _ h2]

theorem cap5_map {σ : Val} {b : ℕ} {L : List E} (hL : L.length = 5) (hj : ∀ j < 5, σ (.n (b + j)) = L.getD j 0) :
    (cap5 b).map σ = L := by
  obtain ⟨a0, a1, a2, a3, a4, rfl⟩ := five_of_length hL
  simp only [cap5, List.map_cons, List.map_nil]
  have h0 := hj 0 (by norm_num); have h1 := hj 1 (by norm_num); have h2 := hj 2 (by norm_num)
  have h3 := hj 3 (by norm_num); have h4 := hj 4 (by norm_num)
  simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4
  rw [h0, h1, h2, h3, h4]

-- The linter puts each named binder's type in weak head normal form: here the callees' list.
set_option linter.constructorNameAsVariable false in
/-- **The frames match the callees.** -/
theorem calls_match (h : D.Ok) (hm : D.Mem rd B curE chiE owE ipE slE tbE (D.lsOf fs fps))
    {σ : Val} (hσd : σ = D.val rd B curE chiE owE ipE slE tbE stE) (hfl : fps.length = 27)
    {outs : List (List E × Main.Layout)}
    (hout : OutsOk (atAllG [] (D.kids fs B curE chiE owE ipE slE tbE stE) fps) outs) :
    CallsMatch σ (vkCalls.map (Main.mkCall σ))
      (atAllG [] (D.kids fs B curE chiE owE ipE slE tbE stE) fps) outs := by
  have hh := head_first h hm hσd
  have p9 := hh.2.2.2.2.1
  have p11 := hh.2.2.2.2.2.2.1
  have h17 := hh.2.2.2.2.2.2.2.2.1
  have hin := in_on h hm hσd
  have e36 := hin.1
  have eI := hin.2.1
  have eslot := hin.2.2.2.1
  have eS := hin.2.2.2.2.1
  have hfin := fin_on h hm hσd
  have elp := hfin.1
  have e1 := hfin.2.1
  have e2 := hfin.2.2.1
  have e4 := hfin.2.2.2.1
  rw [vkCalls_eq]
  obtain ⟨hol, hoi⟩ := outsOk_getElem hout
  have hk : (D.kids fs B curE chiE owE ipE slE tbE stE).length = 27 := kids_length _ _ _ _ _ _ _ _ _
  have hlen : (atAllG [] (D.kids fs B curE chiE owE ipE slE tbE stE) fps).length = 27 := by
    rw [atAllG_length, hk, hfl]; rfl
  have hoi2 : ∀ i (hi : i < 27) (ho : i < outs.length),
      ((D.kids fs B curE chiE owE ipE slE tbE stE)[i]'(by omega)).taken = true →
      ((D.kids fs B curE chiE owE ipE slE tbE stE)[i]'(by omega)).Out ([] ++ fps.take (i + 1))
        (outs[i]'ho).1 (outs[i]'ho).2 := by
    intro i hi ho ht
    have := hoi i (by rw [atAllG_length, hk, hfl]; omega) ho (by rw [atAllG_getElem]; exact ht)
    rwa [atAllG_getElem] at this
  have hlay : ∀ i (hi : i < 24), (D.kids fs B curE chiE owE ipE slE tbE stE)[i]'(by omega) =
      D.layKid fs B chiE curE tbE stE i := fun i hi ↦ by
    simp [kids, List.getElem_append_left (by simpa using hi : i < ((List.range 24).map _).length)]
  apply callsMatch_ofI (by rw [hlen]; simp) hol (fun i hi hc ho ↦ ?_)
  rw [hlen] at hi
  rw [List.getElem_map, atAllG_getElem]
  rcases Nat.lt_or_ge i 24 with hs | hs
  · -- a layer
    have hci : ((List.range 24).map layerCall ++ [plain4Call, plain5Call, copyCall])[i]'(by simpa using hc) =
        layerCall i := by
      rw [List.getElem_append_left (by simpa using hs)]; simp
    simp only [hci, hlay i hs]
    obtain ⟨hn, hf, ha, hr⟩ := layer_call h hm hσd hs fs ([] ++ fps.take i)
    have hc' : layerCall i = (none, (layerCall i).2.1, (layerCall i).2.2.1, (layerCall i).2.2.2) := by
      rw [← hn]
    rw [hc']
    refine ⟨hf, rfl, fun _ ↦ ⟨ha, ?_⟩⟩
    have ho' := hoi2 i (by omega) ho (by rw [hlay i hs]; rfl)
    rw [hlay i hs] at ho'
    rw [ho'.1]
    exact hr
  · obtain rfl | rfl | rfl : i = 24 ∨ i = 25 ∨ i = 26 := by omega
    · -- the pack's plain rounds
      have hci : ((List.range 24).map layerCall ++ [plain4Call, plain5Call, copyCall])[24]'(by simp) =
          plain4Call := by simp
      simp only [hci]
      refine ⟨rfl, rfl, fun _ ↦ ⟨?_, ?_⟩⟩
      · show (cap5 (val% «verify_keccak» "fs0@25") ++ [V.n (val% «verify_keccak» "cursor@25"), .n (val% «verify_keccak» "s36#7"),
          .n (val% «verify_keccak» "in_point"), .n (val% «verify_keccak» "tabs")]).map σ = D.iArgs curE ipE tbE
        have hcap : (cap5 (val% «verify_keccak» "fs0@25")).map σ = D.L.2.cap := by
          refine cap5_map (L_ok h).2 fun j hj ↦ ?_
          rw [← vk_names, step_rets h hσd (by norm_num) (by omega), rets_cap h (by norm_num) hj, L_eq h]
        have hcur : σ (.n (val% «verify_keccak» "cursor@25")) = D.cL curE := by
          have := step_rets h hσd (s := 23) (by norm_num) (j := 5) (by norm_num)
          rw [rets_cur h (by norm_num), vk_names] at this
          exact this
        rw [List.map_append, hcap, iArgs]
        simp only [List.map_cons, List.map_nil, hcur, e36, p9, p11]
      · rw [(hoi2 24 (by norm_num) ho rfl).1]
        exact mr (by simp [iRets, (I_ok h).2]) eI
    · -- the slot's plain rounds
      have hci : ((List.range 24).map layerCall ++ [plain4Call, plain5Call, copyCall])[25]'(by simp) =
          plain5Call := by simp
      simp only [hci]
      refine ⟨rfl, rfl, fun _ ↦ ⟨?_, ?_⟩⟩
      · show (cap5 (val% «verify_keccak» "fs0@26") ++ [V.n (val% «verify_keccak» "cursor@26"), .n (val% «verify_keccak» "low_value"),
          .n (val% «verify_keccak» "in_slot"), .n (val% «verify_keccak» "tabs")]).map σ = D.sArgs curE ipE tbE
        have hcap : (cap5 (val% «verify_keccak» "fs0@26")).map σ = D.I.2.2.cap := by
          refine cap5_map (I_ok h).2 fun j hj ↦ ?_
          rw [eI j (by omega), iRets, List.getD_append _ _ _ _ (by rw [(I_ok h).2]; exact hj)]
        have e5 := eI 5 (by norm_num)
        have e6 := eI 6 (by norm_num)
        rw [iRets, List.getD_append_right _ _ _ _ (by rw [(I_ok h).2]), (I_ok h).2] at e5
        rw [iRets, List.getD_append_right _ _ _ _ (by rw [(I_ok h).2]; omega), (I_ok h).2] at e6
        rw [List.map_append, hcap, sArgs]
        simp only [List.map_cons, List.map_nil, eslot, p11]
        simp only [Nat.sub_self, List.getD_cons_zero, show 6 - 5 = 1 from rfl, List.getD_cons_succ] at e5 e6
        exact congrArg _ (by rw [show σ (.n (val% «verify_keccak» "cursor@26")) = _ from e5,
          show σ (.n (val% «verify_keccak» "low_value")) = _ from e6])
      · rw [(hoi2 25 (by norm_num) ho rfl).1]
        exact mr (by simp [sRets, (S_ok h).2]) eS
    · -- the copy loop
      have hci : ((List.range 24).map layerCall ++ [plain4Call, plain5Call, copyCall])[26]'(by simp) =
          copyCall := by simp
      simp only [hci]
      refine ⟨rfl, ?_, fun _ ↦ ⟨?_, ?_⟩⟩
      · show decide (σ (.n (val% «verify_keccak» "s58#1")) ≠ 0) = true
        rw [e1]; exact decide_eq_true (gen_ne h)
      · show [σ (.n (val% «verify_keccak» "s58#2")), σ (.n (val% «verify_keccak» "pack_g")),
          σ (.n (val% «verify_keccak» "s58#4")), σ (.n (val% «verify_keccak» "last_point"))] =
          [1, gen ^ (D.τ - 4), ptr ipE * gen ^ 4, ptr (D.lsOf fs ([] ++ fps.take 26) 23)]
        rw [e2, h17, e4, elp, List.nil_append, lsOf_take fs fps (by norm_num)]
      · exact ((hoi2 26 (by norm_num) ho rfl).1).symm

end VkData

end
end LeanVM.Guest.B1.VerifySub
