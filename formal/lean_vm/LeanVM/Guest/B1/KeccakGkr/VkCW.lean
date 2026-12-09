/-
  LeanVM.Guest.B1.KeccakGkr.VkCW

  `verify_keccak` complete, placed, within a bound: the statement, the bound and its callees' words.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Count.Words
public import LeanVM.Guest.B1.KeccakGkr.WinTab
public import LeanVM.Guest.B1.Common.Sponge
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Exact.Every
import Mathlib.Tactic.IntervalCases

/-!
# `verify_keccak` within its words

`VkCompleteAtBK fs cert κ Bvk`: on an accepting run of `verifyKeccak` from the sponge `in_value`
waits in, `verify_keccak` is complete, placed, by trees of at most `Bvk` words; `VkCompleteAtBKE`:
by trees exact at every node. The caller's words
are the stream at `curE`, the instance coordinates at `rhoE` (with room for the segment the
function stores after them), the output and input words' weights at `wtsE`, the opening's point at
`zvE`, the slices at `slE` and the window tables at `tbE`; it returns any token and the cursor past
the words read.

At the deployed frame sizes the bound is `vkBound = B2C.fs fn_idx% «verify_keccak» + 433 + 33318`:
the frame, the buffers (`vkBufW τ`: the claims' records, the instance's and the segment's equality
tables, the opening's records) and the callees (`vkKidsW τ`), together at most `433 + 33318` for
`9 ≤ τ ≤ 28` (`vkWords_le`, the most at `τ = 26`, where the buffers take `433`). A layer's words
are its frame, its buffers, its pack loop's run and its remainder loop's run. The words
certificates (`Count.Words`) give the frames, the plain rounds' words and the loops' words per
iteration.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The statement -/

/-- **`verify_keccak`, placed, within `Bvk` words.** -/
def VkCompleteAtBK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ Bvk : ℕ) : Prop :=
  ∀ (τ : ℕ) (S : KeccakState) (chis cs es xs pt slices : List E) (outv inv fs0 tok stream : E)
    (s' : Fs) (curE rhoE wtsE zvE slE tbE : ℕ), 9 ≤ τ → τ ≤ 28 → τ ≤ chis.length →
    cs.length = keccakOutputWords → es.length = keccakInputWords →
    (∃ sp, (⟨S, [(inv, dsObserve)]⟩ : Fs).Carries sp) →
    RunsTo (verifyKeccak τ (chis.take τ) (keccakOutputWeights cs, outv) (es, inv))
      ⟨S, [(inv, dsObserve)]⟩ xs (pt, slices) s' →
    CompleteAtB fs cert κ fn_idx% «verify_keccak»
      [(curE, xs), (rhoE, chis.take τ ++ ((⟨S, [(inv, dsObserve)]⟩ : Fs).squeezeN 1).1),
        (wtsE, cs ++ es), (zvE, pt), (slE, slices), (tbE, winTabWords)]
      [fs0, ptr curE, gen ^ τ, ptr rhoE, ptr wtsE, inv, outv, ptr zvE, ptr slE, ptr tbE, stream]
      (Returns [tok, ptr curE * gen ^ xs.length]) Bvk

/-- **`verify_keccak`, placed, within `Bvk` words, by a tree exact at every node.** -/
def VkCompleteAtBKE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ Bvk : ℕ) : Prop :=
  ∀ (τ : ℕ) (S : KeccakState) (chis cs es xs pt slices : List E) (outv inv fs0 tok stream : E)
    (s' : Fs) (curE rhoE wtsE zvE slE tbE : ℕ), 9 ≤ τ → τ ≤ 28 → τ ≤ chis.length →
    cs.length = keccakOutputWords → es.length = keccakInputWords →
    (∃ sp, (⟨S, [(inv, dsObserve)]⟩ : Fs).Carries sp) →
    RunsTo (verifyKeccak τ (chis.take τ) (keccakOutputWeights cs, outv) (es, inv))
      ⟨S, [(inv, dsObserve)]⟩ xs (pt, slices) s' →
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak»
      [(curE, xs), (rhoE, chis.take τ ++ ((⟨S, [(inv, dsObserve)]⟩ : Fs).squeezeN 1).1),
        (wtsE, cs ++ es), (zvE, pt), (slE, slices), (tbE, winTabWords)]
      [fs0, ptr curE, gen ^ τ, ptr rhoE, ptr wtsE, inv, outv, ptr zvE, ptr slE, ptr tbE, stream]
      (Returns [tok, ptr curE * gen ^ xs.length]) (fun rd t => t.Every (ExactAt coreProgram rd)) Bvk

/-! ## The bound -/

/-- `verify_keccak`'s buffers' words at `τ`: the claims' records (`286`), the instance's and the
segment's equality tables (`30`, `2`), the opening's records (`5` per coordinate past the pack's
first four, `y = τ - 3`). -/
def vkBufW (τ : ℕ) : ℕ := 286 + 30 + 2 + 5 * (τ - 3)

/-- A layer's words but its frame's, at `y = τ - 3` coordinates: its buffers (`264 + y`), its pack
loop's run (`148` per iteration, `y / 8` of them, and its frame) and its remainder loop's (`40`
per iteration, `y % 8` of them, and its frame). -/
def layerW (y : ℕ) : ℕ := (264 + y) + (148 * (y / 8) + 148) + (40 * (y % 8) + 40)

/-- `verify_keccak`'s callees' words at `τ`: the opening's loop (`50` per pack coordinate past
the first four and its frame), the two plain rounds (`62`, `86`), the first layer (frame `1390`)
and the eleven others (frame `1638`). -/
def vkKidsW (τ : ℕ) : ℕ :=
  ((τ - 4) * 50 + 50) + 62 + 86 + (1390 + layerW (τ - 3)) + 11 * (1638 + layerW (τ - 3))

/-- **The buffers and the callees within `433 + 33318` words** for `9 ≤ τ ≤ 28` (the most at `τ = 26`). -/
theorem vkWords_le {τ : ℕ} (h1 : 9 ≤ τ) (h2 : τ ≤ 28) : vkBufW τ + vkKidsW τ ≤ 433 + 33318 := by
  unfold vkBufW vkKidsW layerW
  interval_cases τ <;> norm_num

/-- `verify_keccak`'s words at `B2C.fs`, for `9 ≤ τ ≤ 28`. -/
noncomputable def vkBound : ℕ := LeanVM.Guest.B2C.fs fn_idx% «verify_keccak» + 433 + 33318

/-! ## The callees' words at `B2C.fs` -/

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

/-- A function's words at `B2C.fs` from its constant certificate. -/
theorem totalLe_at {j B : ℕ} {f : FnId} (h : wOkB j f = true) (he : wSBJ j ≤ B)
    (hj : (coreProgram[j]?).map Fn.id = some f) :
    TotalLe coreProgram LeanVM.Guest.B2C.fs f fun _ ↦ B := by
  have h1 := wSB_totalLe h
  rw [wSB_idx hj] at h1
  exact fun rd t args rets hn hv hb ↦ (h1 rd t args rets hn hv hb).trans he

/-- **`verify_keccak_loop0`**: `50` words per iteration and its frame, at most `50`. -/
theorem vkLoop_totalLeOn_fs :
    TotalLeOn coreProgram LeanVM.Guest.B2C.fs fn_idx% «verify_keccak_loop0» LoopPre fun a ↦
      logG (a.getD 1 0) * 50 + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak_loop0» :=
  loop_totalLeOn_at (j := idx% «verify_keccak_loop0») (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem vkLoop_fs : LeanVM.Guest.B2C.fs fn_idx% «verify_keccak_loop0» ≤ 50 := by
  rw [fs_idx (j := idx% «verify_keccak_loop0») (by decide +kernel)]; decide +kernel

/-- **`keccak_plain_rounds__L4`** within `62` words. -/
theorem plain4_totalLe_fs :
    TotalLe coreProgram LeanVM.Guest.B2C.fs fn_idx% «keccak_plain_rounds__L4» fun _ ↦ 62 :=
  totalLe_at (j := idx% «keccak_plain_rounds__L4») (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **`keccak_plain_rounds__L6`** within `86` words. -/
theorem plain6_totalLe_fs :
    TotalLe coreProgram LeanVM.Guest.B2C.fs fn_idx% «keccak_plain_rounds__L6» fun _ ↦ 86 :=
  totalLe_at (j := idx% «keccak_plain_rounds__L6») (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **The layers' pack loops**: `148` words per iteration and their frame, at most `148`. -/
theorem packLoop_totalLeOn_fs : ∀ f ∈ [fn_idx% «keccak_layer__L0_loop0», fn_idx% «keccak_layer__L1_loop0»],
    TotalLeOn coreProgram LeanVM.Guest.B2C.fs f LoopPre
      (fun a ↦ logG (a.getD 1 0) * 148 + LeanVM.Guest.B2C.fs f) ∧ LeanVM.Guest.B2C.fs f ≤ 148 := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L0_loop0») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L0_loop0») (by decide +kernel)]; decide +kernel⟩
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L1_loop0») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L1_loop0») (by decide +kernel)]; decide +kernel⟩

/-- **The layers' remainder loops**: `40` words per iteration and their frame, at most `40`. -/
theorem remLoop_totalLeOn_fs : ∀ f ∈ [fn_idx% «keccak_layer__L0_loop1», fn_idx% «keccak_layer__L1_loop1»],
    TotalLeOn coreProgram LeanVM.Guest.B2C.fs f LoopPre
      (fun a ↦ logG (a.getD 1 0) * 40 + LeanVM.Guest.B2C.fs f) ∧ LeanVM.Guest.B2C.fs f ≤ 40 := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L0_loop1») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L0_loop1») (by decide +kernel)]; decide +kernel⟩
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L1_loop1») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L1_loop1») (by decide +kernel)]; decide +kernel⟩

/-- The layers' frames: `keccak_layer__L1` (the first) at most `1390`, `keccak_layer__L0` at most
`1638`. -/
theorem layer_fs : LeanVM.Guest.B2C.fs fn_idx% «keccak_layer__L1» ≤ 1390 ∧
    LeanVM.Guest.B2C.fs fn_idx% «keccak_layer__L0» ≤ 1638 := by
  rw [fs_idx (j := idx% «keccak_layer__L1») (by decide +kernel),
    fs_idx (j := idx% «keccak_layer__L0») (by decide +kernel)]
  decide +kernel

end
end LeanVM.Guest.B1.VerifySub
