/-
  Guest.Functions.KeccakGkr.VkKidsBW

  `kids_completeB` at the deployed frame sizes (`BytecodeLevel.fs`): the callees' words from their words
  certificates, the bound in numbers.
-/

module

public import Guest.Functions.KeccakGkr.VkKidsB
public import Guest.Functions.KeccakGkr.LayerCPlacedBW
public import Guest.Data.NameStrings

/-!
# `verify_keccak`'s callees within their words at `BytecodeLevel.fs`

The words certificates (`Count.Words`) give, at the deployed frame sizes: the copy loops
`verify_keccak_loop0`, `verify_keccak_loop1`, `verify_keccak_loop2` (frames at most `17`) at most `17` words per iteration and their runs' one phantom frame;
`keccak_plain_rounds__L6_L0` (`plainName 0`) at most `201`, `keccak_plain_rounds__L4_L1`
(`plainName 1`) at most `145`; the layers' eight-round loops `374` per iteration and
remainder loops `77`, and their frames (`LayerCPlacedBW`). So `verify_keccak`'s callees are complete
within `D.kidsB BytecodeLevel.fs 17 374 77 201 145` (`kids_completeB_fs`), whose sum is at most
`3 * ((τ - 4) * 17) + 51 + 547 + 12 * (2242 + (y + 171) + (374 + y / 8 * 374) + (77 + y % 8 * 77) + 60)`
(`y = τ - 3`), at most `52659` words for `τ ≤ 28` (`kidsB_fs_le`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakGkr

@[expose] public section

/-- **The copy loops' runs' words at `BytecodeLevel.fs`**: at most `17` per iteration and their frame. -/
theorem copyLoop_totalLeOn_fs : ∀ name ∈ [fn_idx% «verify_keccak_loop0», fn_idx% «verify_keccak_loop1»,
    fn_idx% «verify_keccak_loop2»],
    TotalLeOn coreProgram LeanVM.Guest.BytecodeLevel.fs name LoopPre
      fun a ↦ logG (a.getD 1 0) * 17 + LeanVM.Guest.BytecodeLevel.fs name := by
  intro name hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact loop_totalLeOn_at (j := idx% «verify_keccak_loop0») (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact loop_totalLeOn_at (j := idx% «verify_keccak_loop1») (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact loop_totalLeOn_at (j := idx% «verify_keccak_loop2») (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- **`keccak_plain_rounds__L6_L0`'s words at `BytecodeLevel.fs`**: at most `201`. -/
theorem plain0_totalLe_fs :
    TotalLe coreProgram LeanVM.Guest.BytecodeLevel.fs (plainName 0) fun _ ↦ 201 := by
  have h1 := wSB_totalLe (j := idx% «keccak_plain_rounds__L6_L0») (f :=
      fn_idx% «keccak_plain_rounds__L6_L0») (by decide +kernel)
  rw [wSB_idx (j := idx% «keccak_plain_rounds__L6_L0») (f := fn_idx% «keccak_plain_rounds__L6_L0»)
      (by decide +kernel)] at h1
  exact fun rd t args rets hn hv hb ↦ (h1 rd t args rets hn hv hb).trans
    (show wSBJ (idx% «keccak_plain_rounds__L6_L0») ≤ 201 by decide +kernel)

/-- **`keccak_plain_rounds__L4_L1`'s words at `BytecodeLevel.fs`**: at most `145`. -/
theorem plain1_totalLe_fs :
    TotalLe coreProgram LeanVM.Guest.BytecodeLevel.fs (plainName 1) fun _ ↦ 145 := by
  have h1 := wSB_totalLe (j := idx% «keccak_plain_rounds__L4_L1») (f :=
      fn_idx% «keccak_plain_rounds__L4_L1») (by decide +kernel)
  rw [wSB_idx (j := idx% «keccak_plain_rounds__L4_L1») (f := fn_idx% «keccak_plain_rounds__L4_L1»)
      (by decide +kernel)] at h1
  exact fun rd t args rets hn hv hb ↦ (h1 rd t args rets hn hv hb).trans
    (show wSBJ (idx% «keccak_plain_rounds__L4_L1») ≤ 145 by decide +kernel)

namespace VkData

variable {D : VkData} {cert : FnId → V → ℕ}

/-- **`verify_keccak`'s calls, complete where it places them, within their words at `BytecodeLevel.fs`.** -/
theorem kids_completeB_fs (h : D.Ok) {κ : ℕ} (hκ : 11 ≤ κ) (B curE chiE olE zvE slE tbE stE : ℕ) :
    KidsGB LeanVM.Guest.BytecodeLevel.fs cert κ (D.kids LeanVM.Guest.BytecodeLevel.fs B curE chiE olE zvE slE tbE stE)
      (D.kidsB LeanVM.Guest.BytecodeLevel.fs 17 374 77 201 145) :=
  kids_completeB h hκ B curE chiE olE zvE slE tbE stE copyLoop_totalLeOn_fs
    (fun _ hf ↦ packLoop_totalLeOn_fs hf) (fun _ hf ↦ remLoop_totalLeOn_fs hf)
    plain0_totalLe_fs plain1_totalLe_fs BytecodeLevel.fs_tailKey_le

/-- **The callees' words at `BytecodeLevel.fs`, in numbers**: the copy loops `(τ - 4) * 17 + 17` each, the
openings' rounds `201 + 145 + 201`, each layer (`y = τ - 3`) at most
`2242 + (y + 171) + (374 + y / 8 * 374) + (77 + y % 8 * 77) + 60`; at most `52659` for `τ ≤ 28`. -/
theorem kidsB_fs_le (h : D.Ok) :
    (D.kidsB LeanVM.Guest.BytecodeLevel.fs 17 374 77 201 145).sum ≤
      3 * ((D.τ - 4) * 17) + 51 + 547 + 12 * (2242 + (D.τ - 3 + 171) + (374 + (D.τ - 3) / 8 * 374) +
        (77 + (D.τ - 3) % 8 * 77) + 60) ∧
    (D.kidsB LeanVM.Guest.BytecodeLevel.fs 17 374 77 201 145).sum ≤ 52659 := by
  have hτ := h.2.1
  have hτ1 := h.1
  have hL : ((List.range 12).map (fun s ↦ layerWords LeanVM.Guest.BytecodeLevel.fs (firstOf s)
      (D.layer s).y 374 77)).sum ≤
      12 * (2242 + (D.τ - 3 + 171) + (374 + (D.τ - 3) / 8 * 374) + (77 + (D.τ - 3) % 8 * 77) + 60) := by
    have := List.sum_le_length_nsmul ((List.range 12).map (fun s ↦ layerWords
      LeanVM.Guest.BytecodeLevel.fs (firstOf s) (D.layer s).y 374 77))
      (2242 + (D.τ - 3 + 171) + (374 + (D.τ - 3) / 8 * 374) + (77 + (D.τ - 3) % 8 * 77) + 60)
      (fun x hx ↦ ?_)
    · simpa using this
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    have hs' := List.mem_range.mp hs
    rw [D.layer_y h (by omega)]
    exact (layerWords_fs_le_y (first := firstOf s) (by unfold firstOf; split <;> omega) _).trans
      (Nat.le_add_right _ _)
  have hF : LeanVM.Guest.BytecodeLevel.fs fn_idx% «verify_keccak_loop0» + LeanVM.Guest.BytecodeLevel.fs
      fn_idx% «verify_keccak_loop1» +
      LeanVM.Guest.BytecodeLevel.fs fn_idx% «verify_keccak_loop2» ≤ 51 := by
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
end LeanVM.Guest.Functions.VerifySub
