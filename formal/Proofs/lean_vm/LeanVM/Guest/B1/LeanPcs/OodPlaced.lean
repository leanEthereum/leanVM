/-
  LeanVM.Guest.B1.LeanPcs.OodPlaced

  `lean_pcs_ood_coordinate` complete, placed: a coordinate of a claim's out-of-domain point.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Ood
public import LeanVM.Guest.B1.LeanPcs.AbsorbPlaced
public import LeanVM.Guest.B1.LeanPcs.BytePlaced
public import LeanVM.Guest.B1.LeanPcs.RunLeaf
public import LeanVM.Guest.Exact.Pins
public import LeanVM.Guest.B1.Common.NoWitMute
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Core.Value.Tower
import LeanVM.Core.StmtsAppend
import LeanVM.Core.Lemmas
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_ood_coordinate»
import LeanVM.KernelRfl

/-!
# `lean_pcs_ood_coordinate`, placed

`lean_pcs_ood_coordinate` reads the coordinate's byte off the window table, hashes the out-of-domain
input's four cells with it in one block, splits the digest's two cells into their limbs and
reverses three of them with `lean_pcs_reverse`. It places nothing of its own: its body is a flat run of
atoms and three calls, complete placed at the valuation of its reference's names (`ocRef_sat`),
its two `limbs` hints pinned by the `assert_in_k` after them.

**`lean_pcs_ood_coordinate_complete`**: on the window table among the caller's words and four cells
with zero top limbs that hold the input, at `b = g^i`, `i < 32`, it returns coordinate `i` of the
out-of-domain point, by a tree that pops nothing and is exact.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 LeanVM.Guest.B1.Digest LeanVM.Guest.Budget
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open _root_.LeanPcs (Digest320)

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## The body -/

/-- `lean_pcs_ood_coordinate`'s statements before its `ret`. -/
noncomputable def ocPre : List Stmt := (fn% «lean_pcs_ood_coordinate»).body.dropLast

theorem oc_body : (fn% «lean_pcs_ood_coordinate»).body =
    ocPre ⧺ [.ret [.n (val% «lean_pcs_ood_coordinate» "s4#0")]] := by
  kernel_rfl

theorem oc_not_loop : coreProgram.loop fn_idx% «lean_pcs_ood_coordinate» = false := by decide +kernel

/-- The run is flat: what it places, loads and calls, and its hints, pinned. -/
theorem ocPre_parts : ocPre.all Core.Stmt.flat = true ∧ ocPre.all B1.noLoadIte = true ∧
    ocPre.all notDisp = true ∧ ocPre.filterMap Main.Stmt.addrS = [] ∧
    ocPre.filterMap Main.Stmt.allocSz = [] ∧
    ocPre.filterMap B1.Stmt.loadS = [(.n (val% «lean_pcs_ood_coordinate» "s1#0"), 0)] ∧
    ocPre.filterMap Main.Stmt.callS =
      [(none, fn_idx% «lean_pcs_reverse», [.n (val% «lean_pcs_ood_coordinate» "tabs"),
          .n (val% «lean_pcs_ood_coordinate» "hi@2")], [.n (val% «lean_pcs_ood_coordinate» "s4#1")]),
        (none, fn_idx% «lean_pcs_reverse», [.n (val% «lean_pcs_ood_coordinate» "tabs"),
          .n (val% «lean_pcs_ood_coordinate» "lo[0]@2")], [.n (val% «lean_pcs_ood_coordinate» "s4#3")]),
        (none, fn_idx% «lean_pcs_reverse», [.n (val% «lean_pcs_ood_coordinate» "tabs"),
          .n (val% «lean_pcs_ood_coordinate» "hi@1")], [.n (val% «lean_pcs_ood_coordinate» "s4#7")])] ∧
    Stmt.blockPinOk isComputed pinsAll [] (fn% «lean_pcs_ood_coordinate»).body = true := by
  decide +kernel

/-- **`lean_pcs_ood_coordinate`'s core function is linked to `ocRef`** whatever its callee's
relation. -/
theorem oc_linkedT : ocMap.checkC Fn.«lean_pcs_ood_coordinate».core
    (ocRef fn_idx% «lean_pcs_reverse» fun _ _ _ ↦ True) = true := by
  decide +kernel

/-- **The core values at a valuation of `ocRef`'s names.** -/
theorem ocσ (ρ : OcName → E) :
    ocMap.sig ρ (.n (val% «lean_pcs_ood_coordinate» "tabs")) = ρ .tabs ∧
    ocMap.sig ρ (.n (val% «lean_pcs_ood_coordinate» "s1#0")) = ρ .tabs * ρ .b ∧
    ocMap.sig ρ (.n (val% «lean_pcs_ood_coordinate» "hi@2")) = (ρ .d1 + ρ .lo1) * word 1 0 1 ∧
    ocMap.sig ρ (.n (val% «lean_pcs_ood_coordinate» "lo[0]@2")) = ρ .lo1 ∧
    ocMap.sig ρ (.n (val% «lean_pcs_ood_coordinate» "hi@1")) = (ρ .d0 + ρ .lo0) * word 1 0 1 ∧
    ocMap.sig ρ (.n (val% «lean_pcs_ood_coordinate» "s4#1")) = ρ .r3 ∧
    ocMap.sig ρ (.n (val% «lean_pcs_ood_coordinate» "s4#3")) = ρ .r2 ∧
    ocMap.sig ρ (.n (val% «lean_pcs_ood_coordinate» "s4#7")) = ρ .r1 :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl⟩

/-- `lean_pcs_ood_coordinate` pops nothing. -/
theorem oc_noWit : NoWitG fn_idx% «lean_pcs_ood_coordinate» :=
  noWitG_of_callee (j := idx% «lean_pcs_claim_loop1») (by decide +kernel)

/-! ## Placed -/

/-- **`lean_pcs_ood_coordinate` is complete, placed**, by a tree that pops nothing and is exact: on the
window table among the caller's words and four cells with zero top limbs that hold the
out-of-domain input of `root`, at `b = g^i` with `i < 32`, it returns coordinate `i` of the
out-of-domain point, within its frame and three of `lean_pcs_reverse`. -/
theorem lean_pcs_ood_coordinate_complete {n i : ℕ} {root : Digest320} {c0 c1 c2 rend : E} (hi : i < 32)
    (hbytes : cellsBytes [c0, c1, c2, rend] = oodInput n root ++ List.replicate 11 0)
    (htop : c0.limb 2 = 0 ∧ c1.limb 2 = 0 ∧ c2.limb 2 = 0 ∧ rend.limb 2 = 0) (sqE : ℕ)
    (Lin : Layout) (hsq : (sqE, expTabAllWords) ∈ Lin) :
    CompleteAtDTBR Deployed.fs cert 16 fn_idx% «lean_pcs_ood_coordinate» Lin
      [ptr sqE * gen ^ winTabAt, c0, c1, c2, rend, gen ^ i] (Returns [oodCoordinate n root i])
      (PopsExact [])
      (Deployed.fs fn_idx% «lean_pcs_ood_coordinate» + 3 * Deployed.fs fn_idx% «lean_pcs_reverse») := by
  obtain ⟨hflat, hnl, hnd, haddrs, halloc, hloads, hcalls, hpin⟩ := ocPre_parts
  set T := oodState n root i with hT
  set x3 := (cellN T false 1).limb 1 with hx3
  set x2 := (cellN T false 1).limb 0 with hx2
  set x1 := (cellN T false 0).limb 1 with hx1
  set tabs := ptr sqE * gen ^ winTabAt with htabs
  have hkid : ∀ x : K, CompleteAtFBT Deployed.fs cert 16 fn_idx% «lean_pcs_reverse» (fun _ ↦ Lin)
      [tabs, ofK x] (fun _ ↦ Returns [ofK (reverseK x)]) exT (Deployed.fs fn_idx% «lean_pcs_reverse») :=
    fun x ↦ CompleteAtDTBR.mono (lean_pcs_reverse_complete x sqE Lin hsq) le_rfl fun _ _ h ↦ h.2
  have key := completeAt_flatGRBE (fs := Deployed.fs) (cert := cert) (find% «lean_pcs_ood_coordinate»)
    oc_not_loop 16 (fun _ ↦ Lin) [tabs, c0, c1, c2, rend, gen ^ i] oc_body hflat hnl []
    (fun _ _ ↦ []) (fun _ _ ↦ List.Forall₂.nil) (fun _ _ ↦ []) (fun _ _ ↦ [])
    (fun _ _ q hq ↦ absurd hq List.not_mem_nil) (fun _ _ ↦ List.Pairwise.nil)
    (fun _ _ ↦ [oodCoordinate n root i]) (fun _ ↦ Returns [oodCoordinate n root i])
    (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ ↦ [⟨fn_idx% «lean_pcs_reverse», true, fun _ ↦ [tabs, ofK x3], fun _ ↦ Lin,
        fun _ ↦ Returns [ofK (reverseK x3)]⟩,
      ⟨fn_idx% «lean_pcs_reverse», true, fun _ ↦ [tabs, ofK x2], fun _ ↦ Lin,
        fun _ ↦ Returns [ofK (reverseK x2)]⟩,
      ⟨fn_idx% «lean_pcs_reverse», true, fun _ ↦ [tabs, ofK x1], fun _ ↦ Lin,
        fun _ ↦ Returns [ofK (reverseK x1)]⟩])
    [Deployed.fs fn_idx% «lean_pcs_reverse», Deployed.fs fn_idx% «lean_pcs_reverse», Deployed.fs fn_idx% «lean_pcs_reverse»]
    (3 * Deployed.fs fn_idx% «lean_pcs_reverse»)
    (fun _ ↦ ⟨fun _ _ ↦ hkid x3, fun _ _ ↦ hkid x2, fun _ _ ↦ hkid x1, trivial⟩)
    (fun _ ↦ by simp only [kidsGBound, List.headD_cons, List.tail_cons, ↓reduceIte]; omega) ?_
  · refine CompleteAtDTBR.mono (CompleteAtFBT.noPops oc_noWit
      (by simpa only [List.sum_nil, Nat.add_zero] using key)) le_rfl fun rd t h ↦ ?_
    exact ⟨by rw [h.1]; exact SameStreams.refl _, h.2⟩
  intro fp fps outs hlf _ ho rd hlow _ _ hLin _
  obtain ⟨p1, p2, p3, rfl⟩ : ∃ a b c, fps = [a, b, c] := by
    rcases fps with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlf
    exact ⟨a, b, c, rfl⟩
  obtain ⟨o1, o2, o3, rfl⟩ : ∃ a b c, outs = [a, b, c] := by
    rcases outs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
    all_goals first | exact ⟨a, b, c, rfl⟩ | exact (show False from ho).elim |
      exact (show _ ∧ False from ho).2.elim | exact (show _ ∧ _ ∧ False from ho).2.2.elim |
      exact (show _ ∧ _ ∧ _ ∧ False from ho).2.2.2.elim
  obtain ⟨ho1, ho2, ho3, -⟩ : (true = true → o1.1 = [ofK (reverseK x3)] ∧ o1.2 = []) ∧
      (true = true → o2.1 = [ofK (reverseK x2)] ∧ o2.2 = []) ∧
      (true = true → o3.1 = [ofK (reverseK x1)] ∧ o3.2 = []) ∧ True := ho
  have ht : WinTabs rd tabs := winTabs_of_memL hsq hLin
  obtain ⟨hsat, hret⟩ := ocRef_sat (rd := rd) fn_idx% «lean_pcs_reverse» (fun _ _ _ ↦ True) ht hi hbytes
    htop trivial trivial trivial
  set ρ := ocVal tabs c0 c1 c2 rend (gen ^ i) (Verifier.eOfNat i) (cellN T false 0)
    (cellN T false 1) (ofK (reverseK x3)) (ofK (reverseK x2)) (ofK (reverseK x1)) with hρ
  obtain ⟨hp', -, hh⟩ := Map.checkC_bwd_at (m := ocMap) (pos := []) (C := fun _ _ _ ↦ True)
    (kret := fun r ↦ r = [oodCoordinate n root i]) oc_linkedT rfl hsat hret
    ⟨trivial, trivial, trivial, trivial, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl,
      fun _ _ ↦ Iff.rfl, trivial⟩
  obtain ⟨sTabs, sTb, sHi2, sLo2, sHi1, sR3, sR2, sR1⟩ := ocσ ρ
  have hhi : ∀ c : ℕ, (cellN T false c + ofK ((cellN T false c).limb 0)) * word 1 0 1 =
      ofK ((cellN T false c).limb 1) := fun c ↦ by
    rw [word_y_inv, split_hi (limb2_cellN T false c)]
  simp only [hρ, ocVal] at sTabs sTb sHi2 sLo2 sHi1 sR3 sR2 sR1
  rw [hhi] at sHi2 sHi1
  set σ := ocMap.sig ρ with hσ
  have hdo : ∀ s ∈ ocPre, DispOk σ s := dispOk_of hnd
  have hfc : flatCalls ocPre σ =
      [⟨fn_idx% «lean_pcs_reverse», [.n (val% «lean_pcs_ood_coordinate» "tabs"),
          .n (val% «lean_pcs_ood_coordinate» "hi@2")], [.n (val% «lean_pcs_ood_coordinate» "s4#1")], true⟩,
        ⟨fn_idx% «lean_pcs_reverse», [.n (val% «lean_pcs_ood_coordinate» "tabs"),
          .n (val% «lean_pcs_ood_coordinate» "lo[0]@2")], [.n (val% «lean_pcs_ood_coordinate» "s4#3")],
          true⟩,
        ⟨fn_idx% «lean_pcs_reverse», [.n (val% «lean_pcs_ood_coordinate» "tabs"),
          .n (val% «lean_pcs_ood_coordinate» "hi@1")], [.n (val% «lean_pcs_ood_coordinate» "s4#7")],
          true⟩] := by
    unfold flatCalls
    rw [filterMap_callSF _ hnd, hcalls]
    rfl
  refine ⟨?_, ⟨fun _ j hj ↦ Or.inl (Or.inl hj), fun _ j hj ↦ Or.inl (Or.inl hj),
      fun _ j hj ↦ Or.inl (Or.inl hj), trivial⟩, σ, hp', hdo, hh, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [atAllG, Kid.lins, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append, or_self] at hq
    exact hLin q hq
  · rw [halloc]; rfl
  · rw [halloc]; rfl
  · rw [haddrs]; exact fun q hq ↦ absurd hq List.not_mem_nil
  · rintro j ⟨q, hq, -⟩; exact absurd hq List.not_mem_nil
  · rw [hfc]
    refine ⟨rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, rfl, rfl, fun _ ↦ ⟨?_, ?_⟩,
      trivial⟩
    · simp only [List.map_cons, List.map_nil, sTabs, sHi2]
      rfl
    · rw [(ho1 rfl).1]; simp only [List.map_cons, List.map_nil, sR3]
    · simp only [List.map_cons, List.map_nil, sTabs, sLo2]
      rfl
    · rw [(ho2 rfl).1]; simp only [List.map_cons, List.map_nil, sR2]
    · simp only [List.map_cons, List.map_nil, sTabs, sHi1]
      rfl
    · rw [(ho3 rfl).1]; simp only [List.map_cons, List.map_nil, sR1]
  · -- the load of the coordinate's byte, in the window table
    rw [hloads]
    intro q hq
    rw [List.mem_singleton.mp hq]
    obtain ⟨ha, hr⟩ := tab_region hsq (b := i) (by omega)
    exact ⟨_, by rw [show σ (.n (val% «lean_pcs_ood_coordinate» "s1#0")) = _ from sTb]; exact ha,
      Or.inl hr⟩
  · -- the hints, pinned by the `assert_in_k` after them
    have hw : walk σ (fn% «lean_pcs_ood_coordinate»).body = .ret (ocPre.flatMap (flEvs σ))
        [.n (val% «lean_pcs_ood_coordinate» "s4#0")] := oc_body ▸ walk_flat σ _ ocPre hflat hdo
    have hsat' := walk_sat (P := coreProgram) (fn% «lean_pcs_ood_coordinate»).body
      (coreProgram_wf _ (List.mem_of_find?_eq_some (find% «lean_pcs_ood_coordinate»))) hh
    rw [hw] at hsat'
    exact exact_of_pins hpin hw (fun e he ↦ (hsat'.1 e he).1) rd

end
end LeanVM.Guest.B1.LeanPcs
