/-
  LeanVM.Guest.B1.KeccakGkr.VkCW

  `verify_keccak` complete, placed, within a bound.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCV
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.KeccakGkr.VkKidsB
public import LeanVM.Guest.B1.KeccakGkr.LayerCPlacedB
public import LeanVM.Guest.Count.Words

/-!
# `verify_keccak` within its words

`VkCompleteAtBK fs cert κ Bvk`: `verify_keccak`'s completeness (`VkCV`) by trees of at most `Bvk` words.
At the deployed frame sizes `B2C.fs` the bound is
`vkBound = B2C.fs fn_idx% «verify_keccak» + 440 + 52659`: the frame, the seven buffers (`τ + 412`
words, `τ ≤ 28`) and the callees (`kidsB_fs_le`), by `completeAt_flatGB` on the same
obligations as the unbounded form (`vk_obl`).
-/

/-!
# `verify_keccak`'s callees within their words at `B2C.fs`

The words certificates (`Count.Words`) give, at the deployed frame sizes: the copy loops
`verify_keccak_loop0`, `verify_keccak_loop1`, `verify_keccak_loop2` (frames at most `17`) at most `17` words per iteration and their runs' one phantom frame;
`keccak_plain_rounds__L6_L0` (`plainName 0`) at most `201`, `keccak_plain_rounds__L4_L1`
(`plainName 1`) at most `145`; the layers' eight-round loops `374` per iteration and
remainder loops `77`, and their frames (`LayerCPlacedBW`). So `verify_keccak`'s callees are complete
within `D.kidsB B2C.fs 17 374 77 201 145` (`kids_completeB_fs`), whose sum is at most
`3 * ((τ - 4) * 17) + 51 + 547 + 12 * (2242 + (y + 171) + (374 + y / 8 * 374) + (77 + y % 8 * 77) + 60)`
(`y = τ - 3`), at most `52659` words for `τ ≤ 28` (`kidsB_fs_le`).
-/

/-!
# `keccak_layer` within its words at `B2C.fs`

At the deployed frame sizes the words certificates (`Count.Words`) bound the eight-round pack loops by `374` words per iteration and their frame by as many, the remainder loops by `77` per iteration and their frame by as many, and the layers' frames by `2242`. Thus `layerWords B2C.fs first y 374 77` is at most `2242 + (y + 171) + (374 + ⌊y/8⌋ * 374) + (77 + (y % 8) * 77)` (`layerWords_fs_le_y`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Protocol.KeccakGkr

@[expose] public section

/-- A loop's run's words at `B2C.fs`, from its certificate: `K` per iteration and its one phantom
frame. -/
theorem loop_totalLeOn_at {j K : ℕ} {f : FnId} (h : wOkK j f = true) (he : wSKtJ j ≤ K)
    (hj : (coreProgram[j]?).map Fn.id = some f) :
    TotalLeOn coreProgram LeanVM.Guest.B2C.fs f LoopPre fun a ↦
      logG (a.getD 1 0) * K + LeanVM.Guest.B2C.fs f := by
  have h1 := wSKt_totalLeOn h
  rw [wSKt_idx hj] at h1
  intro rd t args rets hn hp hv hb
  exact (h1 rd t args rets hn hp hv hb).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _)

/-- **The eight-round pack loops' runs' words at `B2C.fs`**: at most `374` per iteration and
their frame. -/
theorem packLoop_totalLeOn_fs {first : ℕ} (hf : first < 2) :
    TotalLeOn coreProgram LeanVM.Guest.B2C.fs (packLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * 374 + LeanVM.Guest.B2C.fs (packLoopName first) := by
  interval_cases first
  · exact loop_totalLeOn_at (j := idx% «keccak_layer__L0_loop0») (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact loop_totalLeOn_at (j := idx% «keccak_layer__L1_loop0») (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- **The remainder loops' runs' words at `B2C.fs`**: at most `77` per iteration and their
frame. -/
theorem remLoop_totalLeOn_fs {first : ℕ} (hf : first < 2) :
    TotalLeOn coreProgram LeanVM.Guest.B2C.fs (remLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * 77 + LeanVM.Guest.B2C.fs (remLoopName first) := by
  interval_cases first
  · exact loop_totalLeOn_at (j := idx% «keccak_layer__L0_loop1») (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact loop_totalLeOn_at (j := idx% «keccak_layer__L1_loop1») (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The pack loops' frame at `B2C.fs`: at most their words per iteration. -/
theorem packLoopName_fs {first : ℕ} (hf : first < 2) :
    LeanVM.Guest.B2C.fs (packLoopName first) ≤ 374 := by
  interval_cases first
  · rw [show packLoopName 0 = fn_idx% «keccak_layer__L0_loop0» from rfl,
      fs_idx (j := idx% «keccak_layer__L0_loop0») (f := fn_idx% «keccak_layer__L0_loop0»)
          (by decide +kernel)]
    decide +kernel
  · rw [show packLoopName 1 = fn_idx% «keccak_layer__L1_loop0» from rfl,
      fs_idx (j := idx% «keccak_layer__L1_loop0») (f := fn_idx% «keccak_layer__L1_loop0»)
          (by decide +kernel)]
    decide +kernel

/-- The remainder loops' frame at `B2C.fs`: at most their words per iteration. -/
theorem remLoopName_fs {first : ℕ} (hf : first < 2) :
    LeanVM.Guest.B2C.fs (remLoopName first) ≤ 77 := by
  interval_cases first
  · rw [show remLoopName 0 = fn_idx% «keccak_layer__L0_loop1» from rfl,
      fs_idx (j := idx% «keccak_layer__L0_loop1») (f := fn_idx% «keccak_layer__L0_loop1»)
          (by decide +kernel)]
    decide +kernel
  · rw [show remLoopName 1 = fn_idx% «keccak_layer__L1_loop1» from rfl,
      fs_idx (j := idx% «keccak_layer__L1_loop1») (f := fn_idx% «keccak_layer__L1_loop1»)
          (by decide +kernel)]
    decide +kernel

/-- The layers' frames at `B2C.fs`: at most `2242`. -/
theorem layerName_fs {first : ℕ} (hf : first < 2) :
    LeanVM.Guest.B2C.fs (layerName first) ≤ 2242 := by
  interval_cases first
  · rw [show layerName 0 = fn_idx% «keccak_layer__L0» from rfl,
      fs_idx (j := idx% «keccak_layer__L0») (f := fn_idx% «keccak_layer__L0») (by decide +kernel)]
    decide +kernel
  · rw [show layerName 1 = fn_idx% «keccak_layer__L1» from rfl,
      fs_idx (j := idx% «keccak_layer__L1») (f := fn_idx% «keccak_layer__L1») (by decide +kernel)]
    decide +kernel

/-- **A layer's words at `B2C.fs`**, its frame at most `2242`. -/
theorem layerWords_fs_le_y {first : ℕ} (hf : first < 2) (y : ℕ) :
    layerWords LeanVM.Guest.B2C.fs first y 374 77 ≤
      2242 + (y + 171) + (374 + y / 8 * 374) + (77 + y % 8 * 77) := by
  have := layerName_fs hf
  have := packLoopName_fs hf
  have := remLoopName_fs hf
  simp only [layerWords]
  omega

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakGkr

@[expose] public section

/-- **The copy loops' runs' words at `B2C.fs`**: at most `17` per iteration and their frame. -/
theorem copyLoop_totalLeOn_fs : ∀ name ∈ [fn_idx% «verify_keccak_loop0», fn_idx% «verify_keccak_loop1»,
    fn_idx% «verify_keccak_loop2»],
    TotalLeOn coreProgram LeanVM.Guest.B2C.fs name LoopPre
      fun a ↦ logG (a.getD 1 0) * 17 + LeanVM.Guest.B2C.fs name := by
  intro name hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact loop_totalLeOn_at (j := idx% «verify_keccak_loop0») (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact loop_totalLeOn_at (j := idx% «verify_keccak_loop1») (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact loop_totalLeOn_at (j := idx% «verify_keccak_loop2») (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- **`keccak_plain_rounds__L6_L0`'s words at `B2C.fs`**: at most `201`. -/
theorem plain0_totalLe_fs :
    TotalLe coreProgram LeanVM.Guest.B2C.fs (plainName 0) fun _ ↦ 201 := by
  have h1 := wSB_totalLe (j := idx% «keccak_plain_rounds__L6_L0») (f :=
      fn_idx% «keccak_plain_rounds__L6_L0») (by decide +kernel)
  rw [wSB_idx (j := idx% «keccak_plain_rounds__L6_L0») (f := fn_idx% «keccak_plain_rounds__L6_L0»)
      (by decide +kernel)] at h1
  exact fun rd t args rets hn hv hb ↦ (h1 rd t args rets hn hv hb).trans
    (show wSBJ (idx% «keccak_plain_rounds__L6_L0») ≤ 201 by decide +kernel)

/-- **`keccak_plain_rounds__L4_L1`'s words at `B2C.fs`**: at most `145`. -/
theorem plain1_totalLe_fs :
    TotalLe coreProgram LeanVM.Guest.B2C.fs (plainName 1) fun _ ↦ 145 := by
  have h1 := wSB_totalLe (j := idx% «keccak_plain_rounds__L4_L1») (f :=
      fn_idx% «keccak_plain_rounds__L4_L1») (by decide +kernel)
  rw [wSB_idx (j := idx% «keccak_plain_rounds__L4_L1») (f := fn_idx% «keccak_plain_rounds__L4_L1»)
      (by decide +kernel)] at h1
  exact fun rd t args rets hn hv hb ↦ (h1 rd t args rets hn hv hb).trans
    (show wSBJ (idx% «keccak_plain_rounds__L4_L1») ≤ 145 by decide +kernel)

namespace VkData

variable {D : VkData} {cert : FnId → V → ℕ}

/-- **`verify_keccak`'s calls, complete where it places them, within their words at `B2C.fs`.** -/
theorem kids_completeB_fs (h : D.Ok) {κ : ℕ} (hκ : 11 ≤ κ) (B curE chiE olE zvE slE tbE stE : ℕ) :
    KidsGB LeanVM.Guest.B2C.fs cert κ (D.kids LeanVM.Guest.B2C.fs B curE chiE olE zvE slE tbE stE)
      (D.kidsB LeanVM.Guest.B2C.fs 17 374 77 201 145) :=
  kids_completeB h hκ B curE chiE olE zvE slE tbE stE copyLoop_totalLeOn_fs
    (fun _ hf ↦ packLoop_totalLeOn_fs hf) (fun _ hf ↦ remLoop_totalLeOn_fs hf)
    plain0_totalLe_fs plain1_totalLe_fs B2C.fs_tailKey_le

/-- **The callees' words at `B2C.fs`, in numbers**: the copy loops `(τ - 4) * 17 + 17` each, the
openings' rounds `201 + 145 + 201`, each layer (`y = τ - 3`) at most
`2242 + (y + 171) + (374 + y / 8 * 374) + (77 + y % 8 * 77) + 60`; at most `52659` for `τ ≤ 28`. -/
theorem kidsB_fs_le (h : D.Ok) :
    (D.kidsB LeanVM.Guest.B2C.fs 17 374 77 201 145).sum ≤
      3 * ((D.τ - 4) * 17) + 51 + 547 + 12 * (2242 + (D.τ - 3 + 171) + (374 + (D.τ - 3) / 8 * 374) +
        (77 + (D.τ - 3) % 8 * 77) + 60) ∧
    (D.kidsB LeanVM.Guest.B2C.fs 17 374 77 201 145).sum ≤ 52659 := by
  have hτ := h.2.1
  have hτ1 := h.1
  have hL : ((List.range 12).map (fun s ↦ layerWords LeanVM.Guest.B2C.fs (firstOf s)
      (D.layer s).y 374 77)).sum ≤
      12 * (2242 + (D.τ - 3 + 171) + (374 + (D.τ - 3) / 8 * 374) + (77 + (D.τ - 3) % 8 * 77) + 60) := by
    have := List.sum_le_length_nsmul ((List.range 12).map (fun s ↦ layerWords
      LeanVM.Guest.B2C.fs (firstOf s) (D.layer s).y 374 77))
      (2242 + (D.τ - 3 + 171) + (374 + (D.τ - 3) / 8 * 374) + (77 + (D.τ - 3) % 8 * 77) + 60)
      (fun x hx ↦ ?_)
    · simpa using this
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    have hs' := List.mem_range.mp hs
    rw [D.layer_y h (by omega)]
    exact (layerWords_fs_le_y (first := firstOf s) (by unfold firstOf; split <;> omega) _).trans
      (Nat.le_add_right _ _)
  have hF : LeanVM.Guest.B2C.fs fn_idx% «verify_keccak_loop0» + LeanVM.Guest.B2C.fs
      fn_idx% «verify_keccak_loop1» +
      LeanVM.Guest.B2C.fs fn_idx% «verify_keccak_loop2» ≤ 51 := by
    rw [fs_idx (j := idx% «verify_keccak_loop0») (f := fn_idx% «verify_keccak_loop0»)
        (by decide +kernel),
      fs_idx (j := idx% «verify_keccak_loop1») (f := fn_idx% «verify_keccak_loop1»)
          (by decide +kernel),
      fs_idx (j := idx% «verify_keccak_loop2») (f := fn_idx% «verify_keccak_loop2»)
          (by decide +kernel)]
    decide +kernel
  rw [kidsB_sum]
  refine ⟨by omega, ?_⟩
  refine le_trans (by omega : _ ≤ 3 * ((D.τ - 4) * 17) + 51 + 547 + 12 * (2242 + (D.τ - 3 + 171) +
    (374 + (D.τ - 3) / 8 * 374) + (77 + (D.τ - 3) % 8 * 77) + 60)) ?_
  generalize hT : D.τ = t at hτ hτ1
  interval_cases t <;> norm_num

end VkData

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public section

/-- **`verify_keccak`, placed, within `Bvk` words.** -/
def VkCompleteAtBK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ Bvk : ℕ) : Prop :=
  ∀ (τ : ℕ) (f chis outs xs op point slices : List E) (word : E) (s' : Fs)
    (curE chiE olE zvE slE tbE stE : ℕ), 9 ≤ τ → τ ≤ 28 → τ ≤ chis.length → outs.length = 25 →
    f.length = 5 → (∃ sp, (⟨f, []⟩ : Fs).Carries sp) →
    RunsTo (verifyKeccak τ (chis.take τ) outs) ⟨f, []⟩ xs ([⟨qkeccak, op, word⟩], point, slices) s' →
    CompleteAtB fs cert κ fn_idx% «verify_keccak»
      [(curE, xs), (chiE, chis), (olE, outs), (zvE, op), (zvE + qkeccakVarsCap, point),
        (slE, slices), (tbE, winTabWords)]
      (f ++ [ofK (Parameters.addressOfIndex curE), gen ^ τ, ofK (Parameters.addressOfIndex chiE),
        ofK (Parameters.addressOfIndex olE), ofK (Parameters.addressOfIndex zvE),
        ofK (Parameters.addressOfIndex slE), ofK (Parameters.addressOfIndex tbE),
        ofK (Parameters.addressOfIndex stE)])
      (Returns (capOf s'.perm ++ [ofK (Parameters.addressOfIndex curE) * gen ^ xs.length, word]))
      Bvk

/-- `verify_keccak`'s words at `B2C.fs`. -/
noncomputable def vkBound : ℕ := LeanVM.Guest.B2C.fs fn_idx% «verify_keccak» + 440 + 52659

theorem VkData.sizes_sum {D : VkData} (h : D.Ok) : D.sizes.sum = D.τ + 412 := by
  have := h.1
  simp [VkData.sizes]
  omega

variable {cert : FnId → V → ℕ}

open VkData in

end
end LeanVM.Guest.B1.VerifySub
