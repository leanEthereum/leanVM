/-
  Guest.Functions.KeccakGkr.VkCW

  `verify_keccak` complete, placed, within a bound: the statement, the bound and its callees' words.
-/

module

public import Guest.Data.NameStrings
public import Guest.Count.Words
public import Guest.Functions.KeccakGkr.WinTab
public import Guest.Functions.Common.Sponge
public import Guest.Functions.FiatShamir.Templates
public import Guest.CompletenessBounds.Bounded
public import Guest.Exact.Every
import Mathlib.Tactic.IntervalCases

/-!
# `verify_keccak` within its words

`VkCompleteAtBK fs cert κ Bvk`: on an accepting run of `verifyKeccak` from the sponge whose state
`S` the pointer `fs0` names (nothing waiting), `verify_keccak` is complete, placed, by trees of at
most `Bvk` words; `VkCompleteAtBKE`: by trees exact at every node. The caller's words are the run
of `S`'s thirteen cells at `fsE` (a permutation's output run), the stream at `curE`, the instance
coordinates at `rhoE` (with the segment the function stores after them), the output and input
words' weights at `wtsE`, the opening's point at `zvE`, the slices at `slE` and the window tables at
`tbE`. It returns a pointer to the run of the state the slices' full queue is permuted to, a run in
its own words (`Lout`), and the cursor past the words read.

At the deployed frame sizes the bound is `vkBound = BytecodeLevel.fs fn_idx% «verify_keccak» + 431 + 45321`:
the frame, the buffers (`vkBufW τ`: the claims' records, the instance's equality table, the
opening's records) and the callees (`vkKidsW τ`), together at most `431 + 45321` for `9 ≤ τ ≤ 28`
(`vkWords_le`, the most at `τ = 26`, where the buffers take `431`). A layer's words
are its frame, its buffers, its pack loop's run and its remainder loop's run. The words
certificates (`Count.Words`) give the frames, the plain rounds' words and the loops' words per
iteration.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Guest.Count LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Memory
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open Common

@[expose] public section

/-! ## The statement -/

/-- What `verify_keccak` returns: a pointer to a run of `S'`'s cells it places, and the cursor
`cur'`. -/
def VkOut (S' : KeccakState) (cur' : E) : List E → Main.Layout → Prop := fun rets L ↦
  ∃ q, rets = [ptr q, cur'] ∧ L = [(q, cellsList S')]

/-- The caller's words of `verify_keccak`. -/
def vkLin (τ : ℕ) (S : KeccakState) (chis cs es xs pt slices : List E)
    (fsE curE rhoE wtsE zvE slE tbE : ℕ) : Main.Layout :=
  [(fsE, cellsList S), (curE, xs), (rhoE, chis.take τ ++ ((⟨S, []⟩ : Fs).squeezeN 1).1),
    (wtsE, cs ++ es), (zvE, pt), (slE, slices), (tbE, winTabWords)]

/-- The arguments of `verify_keccak`. -/
noncomputable def vkArgs (τ : ℕ) (outv inv stream : E) (fsE curE rhoE wtsE zvE slE tbE : ℕ) : List E :=
  [ptr fsE, ptr curE, gen ^ τ, ptr rhoE, ptr wtsE, inv, outv, ptr zvE, ptr slE, ptr tbE, stream]

/-- **`verify_keccak`, placed, within `Bvk` words.** -/
def VkCompleteAtBK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ Bvk : ℕ) : Prop :=
  ∀ (τ : ℕ) (S : KeccakState) (chis cs es xs pt slices : List E) (outv inv stream : E)
    (s' : Fs) (fsE curE rhoE wtsE zvE slE tbE : ℕ), 9 ≤ τ → τ ≤ 28 → τ ≤ chis.length →
    cs.length = keccakOutputWords → es.length = keccakInputWords →
    (∃ sp, (⟨S, []⟩ : Fs).Carries sp) →
    RunsTo (verifyKeccak τ (chis.take τ) (keccakOutputWeights cs, outv) (es, inv))
      ⟨S, []⟩ xs (pt, slices) s' →
    CompleteAtB fs cert κ fn_idx% «verify_keccak»
      (vkLin τ S chis cs es xs pt slices fsE curE rhoE wtsE zvE slE tbE)
      (vkArgs τ outv inv stream fsE curE rhoE wtsE zvE slE tbE)
      (VkOut s'.perm (ptr curE * gen ^ xs.length)) Bvk

/-- **`verify_keccak`, placed, within `Bvk` words, by a tree exact at every node.** -/
def VkCompleteAtBKE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ Bvk : ℕ) : Prop :=
  ∀ (τ : ℕ) (S : KeccakState) (chis cs es xs pt slices : List E) (outv inv stream : E)
    (s' : Fs) (fsE curE rhoE wtsE zvE slE tbE : ℕ), 9 ≤ τ → τ ≤ 28 → τ ≤ chis.length →
    cs.length = keccakOutputWords → es.length = keccakInputWords →
    (∃ sp, (⟨S, []⟩ : Fs).Carries sp) →
    RunsTo (verifyKeccak τ (chis.take τ) (keccakOutputWeights cs, outv) (es, inv))
      ⟨S, []⟩ xs (pt, slices) s' →
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak»
      (vkLin τ S chis cs es xs pt slices fsE curE rhoE wtsE zvE slE tbE)
      (vkArgs τ outv inv stream fsE curE rhoE wtsE zvE slE tbE)
      (VkOut s'.perm (ptr curE * gen ^ xs.length)) (fun rd t => t.Every (ExactAt coreProgram rd)) Bvk

/-! ## The bound -/

/-- `verify_keccak`'s buffers' words at `τ`: the claims' records (`286`), the instance's equality
table (`30`), the opening's records (`5` per coordinate past the pack's first three,
`y = τ - 3` of them). -/
def vkBufW (τ : ℕ) : ℕ := 286 + 30 + 5 * (τ - 3)

/-- A layer's words but its frame's, at `y = τ - 3` coordinates: its buffers (`y + 76`), its pack
loop's run (`287` per iteration, `y / 8` of them, and its frame) and its remainder loop's (`67`
per iteration, `y % 8` of them, and its frame). -/
def vkLayerW (y : ℕ) : ℕ := (y + 76) + (287 * (y / 8) + 287) + (67 * (y % 8) + 67)

/-- `verify_keccak`'s callees' words at `τ`: the opening's loop (`77` per pack coordinate past
the first four and its frame), the two plain rounds (`139`, `195`), the first layer (frame `1845`)
and the eleven others (frame `2129`). -/
def vkKidsW (τ : ℕ) : ℕ :=
  ((τ - 4) * 77 + 77) + 139 + 195 + (1845 + vkLayerW (τ - 3)) + 11 * (2129 + vkLayerW (τ - 3))

/-- **The buffers and the callees within `431 + 45321` words** for `9 ≤ τ ≤ 28` (the most at `τ = 26`). -/
theorem vkWords_le {τ : ℕ} (h1 : 9 ≤ τ) (h2 : τ ≤ 28) : vkBufW τ + vkKidsW τ ≤ 431 + 45321 := by
  unfold vkBufW vkKidsW vkLayerW
  interval_cases τ <;> norm_num

/-- `verify_keccak`'s words at `BytecodeLevel.fs`, for `9 ≤ τ ≤ 28`. -/
noncomputable def vkBound : ℕ := LeanVM.Guest.BytecodeLevel.fs fn_idx% «verify_keccak» + 431 + 45321

/-! ## The callees' words at `BytecodeLevel.fs` -/

/-- A loop's run's words at `BytecodeLevel.fs`, from its certificate: `K` per iteration and its one phantom
frame. -/
theorem loop_totalLeOn_at {j K : ℕ} {f : FnId} (h : wOkK j f = true) (he : wSKtJ j ≤ K)
    (hj : (coreProgram[j]?).map Fn.id = some f) :
    TotalLeOn coreProgram LeanVM.Guest.BytecodeLevel.fs f LoopPre fun a ↦
      logG (a.getD 1 0) * K + LeanVM.Guest.BytecodeLevel.fs f := by
  have h1 := wSKt_totalLeOn h
  rw [wSKt_idx hj] at h1
  intro rd t args rets hn hp hv hb
  exact (h1 rd t args rets hn hp hv hb).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _)

/-- A function's words at `BytecodeLevel.fs` from its constant certificate. -/
theorem totalLe_at {j B : ℕ} {f : FnId} (h : wOkB j f = true) (he : wSBJ j ≤ B)
    (hj : (coreProgram[j]?).map Fn.id = some f) :
    TotalLe coreProgram LeanVM.Guest.BytecodeLevel.fs f fun _ ↦ B := by
  have h1 := wSB_totalLe h
  rw [wSB_idx hj] at h1
  exact fun rd t args rets hn hv hb ↦ (h1 rd t args rets hn hv hb).trans he

/-- **`verify_keccak_loop0`**: `77` words per iteration and its frame, at most `77`. -/
theorem vkLoop_totalLeOn_fs :
    TotalLeOn coreProgram LeanVM.Guest.BytecodeLevel.fs fn_idx% «verify_keccak_loop0» LoopPre fun a ↦
      logG (a.getD 1 0) * 77 + LeanVM.Guest.BytecodeLevel.fs fn_idx% «verify_keccak_loop0» :=
  loop_totalLeOn_at (j := idx% «verify_keccak_loop0») (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem vkLoop_fs : LeanVM.Guest.BytecodeLevel.fs fn_idx% «verify_keccak_loop0» ≤ 77 := by
  rw [fs_idx (j := idx% «verify_keccak_loop0») (by decide +kernel)]; decide +kernel

/-- **`keccak_plain_rounds__L4`** within `139` words. -/
theorem plain4_totalLe_fs :
    TotalLe coreProgram LeanVM.Guest.BytecodeLevel.fs fn_idx% «keccak_plain_rounds__L4» fun _ ↦ 139 :=
  totalLe_at (j := idx% «keccak_plain_rounds__L4») (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **`keccak_plain_rounds__L6`** within `195` words. -/
theorem plain6_totalLe_fs :
    TotalLe coreProgram LeanVM.Guest.BytecodeLevel.fs fn_idx% «keccak_plain_rounds__L6» fun _ ↦ 195 :=
  totalLe_at (j := idx% «keccak_plain_rounds__L6») (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **The layers' pack loops**: `287` words per iteration and their frame, at most `287`. -/
theorem packLoop_totalLeOn_fs : ∀ f ∈ [fn_idx% «keccak_layer__L0_loop0», fn_idx% «keccak_layer__L1_loop0»],
    TotalLeOn coreProgram LeanVM.Guest.BytecodeLevel.fs f LoopPre
      (fun a ↦ logG (a.getD 1 0) * 287 + LeanVM.Guest.BytecodeLevel.fs f) ∧ LeanVM.Guest.BytecodeLevel.fs f ≤ 287 := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L0_loop0») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L0_loop0») (by decide +kernel)]; decide +kernel⟩
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L1_loop0») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L1_loop0») (by decide +kernel)]; decide +kernel⟩

/-- **The layers' remainder loops**: `67` words per iteration and their frame, at most `67`. -/
theorem remLoop_totalLeOn_fs : ∀ f ∈ [fn_idx% «keccak_layer__L0_loop1», fn_idx% «keccak_layer__L1_loop1»],
    TotalLeOn coreProgram LeanVM.Guest.BytecodeLevel.fs f LoopPre
      (fun a ↦ logG (a.getD 1 0) * 67 + LeanVM.Guest.BytecodeLevel.fs f) ∧ LeanVM.Guest.BytecodeLevel.fs f ≤ 67 := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L0_loop1») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L0_loop1») (by decide +kernel)]; decide +kernel⟩
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L1_loop1») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L1_loop1») (by decide +kernel)]; decide +kernel⟩

/-- The layers' frames: `keccak_layer__L1` (the first) at most `1845`, `keccak_layer__L0` at most
`2129`. -/
theorem layer_fs : LeanVM.Guest.BytecodeLevel.fs fn_idx% «keccak_layer__L1» ≤ 1845 ∧
    LeanVM.Guest.BytecodeLevel.fs fn_idx% «keccak_layer__L0» ≤ 2129 := by
  rw [fs_idx (j := idx% «keccak_layer__L1») (by decide +kernel),
    fs_idx (j := idx% «keccak_layer__L0») (by decide +kernel)]
  decide +kernel

end
end LeanVM.Guest.Functions.VerifySub
