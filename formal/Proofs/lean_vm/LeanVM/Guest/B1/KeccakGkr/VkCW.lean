/-
  LeanVM.Guest.B1.KeccakGkr.VkCW

  `verify_keccak` complete, placed, within a bound: the statement, the bound and its callees' words.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Count.Words
public import LeanVM.Guest.B1.KeccakGkr.WinTab
public import LeanVM.Guest.B1.Common.Sponge
public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Exact.Every
import Mathlib.Tactic.IntervalCases
public import LeanVM.Guest.KernelLit
import LeanVM.Guest.LitRef

/-!
# `verify_keccak` within its words

`VkCompleteAtBKE`: by trees exact at every node. The caller's words are the run of `S`'s thirteen
cells at `fsE` (a permutation's output run), the stream at `curE`, the instance coordinates at
`rhoE` (with the segment the function stores after them), the output and input words' weights at
`wtsE`, the opening's point at `zvE` and the slices at `slE`. It returns a pointer to the run of the
state the slices' full queue is permuted to, a run in its own words (`Lout`), the cursor past the
words read and that permutation's challenge, the ring map's first.

At the deployed frame sizes the bound is `vkBound = Deployed.fs fn_idx% «verify_keccak» + vkRestBound`:
the frame, the buffers (`vkBufW τ`: the claims' records, the instance's equality table, the
opening's records) and the callees (`vkKidsW τ`), together at most `vkRestBound` for `9 ≤ τ ≤ 28`
(`vkWords_le`). A layer's words
are its frame, its buffers, its pack loop's run and its remainder loop's run. The words
certificates (`Count.Words`) give the frames, the plain rounds' words and the loops' words per
iteration.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The statement -/

/-- What `verify_keccak` returns: a pointer to a run of `S'`'s cells it places, the cursor `cur'`
and the ring map's first challenge `mf`. -/
def VkOut (S' : KeccakState) (cur' mf : E) : List E → Main.Layout → Prop := fun rets L ↦
  ∃ q, rets = [ptr q, cur', mf] ∧ L = [(q, cellsList S')]

/-- The caller's words of `verify_keccak`. -/
def vkLin (τ : ℕ) (S : KeccakState) (chis cs es xs pt slices : List E)
    (fsE curE rhoE wtsE zvE slE : ℕ) : Main.Layout :=
  [(fsE, cellsList S), (curE, xs), (rhoE, chis.take τ ++ ((⟨S, []⟩ : Fs).squeezeN 1).1),
    (wtsE, cs ++ es), (zvE, pt), (slE, slices)]

/-- The arguments of `verify_keccak`. -/
noncomputable def vkArgs (τ : ℕ) (outv inv stream : E) (fsE curE rhoE wtsE zvE slE : ℕ) : List E :=
  [ptr fsE, ptr curE, gen ^ τ, ptr rhoE, ptr wtsE, inv, outv, ptr zvE, ptr slE, stream]

/-- **`verify_keccak`, placed, within `Bvk` words, by a tree exact at every node.** -/
def VkCompleteAtBKE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ Bvk : ℕ) : Prop :=
  ∀ (τ : ℕ) (S : KeccakState) (chis cs es xs pt slices : List E) (outv inv stream : E)
    (s' : Fs) (fsE curE rhoE wtsE zvE slE : ℕ), 9 ≤ τ → τ ≤ 28 → τ ≤ chis.length →
    cs.length = keccakOutputWords → es.length = keccakInputWords →
    (∃ sp, (⟨S, []⟩ : Fs).Carries sp) →
    RunsTo (verifyKeccak τ (chis.take τ) (keccakOutputWeights cs, outv) (es, inv))
      ⟨S, []⟩ xs (pt, slices) s' →
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak»
      (vkLin τ S chis cs es xs pt slices fsE curE rhoE wtsE zvE slE)
      (vkArgs τ outv inv stream fsE curE rhoE wtsE zvE slE)
      (VkOut s'.squeeze.2.state (ptr curE * gen ^ xs.length) s'.squeeze.1) (fun rd t => t.Every (ExactAt coreProgram rd)) Bvk

/-! ## The bound -/

/-- `verify_keccak`'s buffers' words at `τ`: the claims' records (`286`), the instance's equality
table (`30`), the opening's records (`5` per coordinate past the pack's first three,
`y = τ - 3` of them). -/
def vkBufW (τ : ℕ) : ℕ := 286 + 30 + 5 * (τ - 3)

/-- The frame of `verify_keccak`'s loop. -/
kernel_lit vkLoopW : ℕ := wfsJ idx% «verify_keccak_loop0»
/-- The frame of the plain rounds over the pack. -/
kernel_lit vkPlain4W : ℕ := wfsJ idx% «keccak_plain_rounds__L4»
/-- The frame of the plain rounds over the slot. -/
kernel_lit vkPlain6W : ℕ := wfsJ idx% «keccak_plain_rounds__L6»
/-- The first layer's frame. -/
kernel_lit vkLayer1W : ℕ := wfsJ idx% «keccak_layer__L1»
/-- A later layer's frame. -/
kernel_lit vkLayer0W : ℕ := wfsJ idx% «keccak_layer__L0»

/-- The words of an iteration of a layer's pack loop, at least its frame, over both specializations. -/
kernel_lit vkPackW : ℕ := max (max (wSKtJ idx% «keccak_layer__L0_loop0») (wSKtJ idx% «keccak_layer__L1_loop0»))
  (max (wfsJ idx% «keccak_layer__L0_loop0») (wfsJ idx% «keccak_layer__L1_loop0»))

/-- The words of an iteration of a layer's remainder loop, likewise. -/
kernel_lit vkRemW : ℕ := max (max (wSKtJ idx% «keccak_layer__L0_loop1») (wSKtJ idx% «keccak_layer__L1_loop1»))
  (max (wfsJ idx% «keccak_layer__L0_loop1») (wfsJ idx% «keccak_layer__L1_loop1»))

/-- A layer's words but its frame's, at `y = τ - 3` coordinates: its buffers (`y + 504`), its pack
loop's run (`y / 8` iterations and its frame) and its remainder loop's (`y % 8` iterations and its frame). -/
def vkLayerW (y : ℕ) : ℕ :=
  (y + 504) + (lit% vkPackW * (y / 8) + lit% vkPackW) + (lit% vkRemW * (y % 8) + lit% vkRemW)

/-- `verify_keccak`'s callees' words at `τ`: the opening's loop (an iteration per pack coordinate past
the first four and its frame), the two plain rounds, the first layer and the eleven others. -/
def vkKidsW (τ : ℕ) : ℕ :=
  ((τ - 4) * lit% vkLoopW + lit% vkLoopW) + lit% vkPlain4W + lit% vkPlain6W +
    (lit% vkLayer1W + vkLayerW (τ - 3)) + 11 * (lit% vkLayer0W + vkLayerW (τ - 3))

/-- The most words of the buffers and the callees, over `9 ≤ τ ≤ 28`. -/
kernel_lit vkRestBound : ℕ := ((List.range' 9 20).map fun τ ↦ vkBufW τ + vkKidsW τ).foldl max 0

/-- **The buffers and the callees within `vkRestBound` words** for `9 ≤ τ ≤ 28`. -/
theorem vkWords_le {τ : ℕ} (h1 : 9 ≤ τ) (h2 : τ ≤ 28) : vkBufW τ + vkKidsW τ ≤ vkRestBound := by
  unfold vkBufW vkKidsW vkLayerW vkRestBound
  interval_cases τ <;> norm_num

/-- `verify_keccak`'s words at `Deployed.fs`, for `9 ≤ τ ≤ 28`. -/
noncomputable def vkBound : ℕ := LeanVM.Guest.Deployed.fs fn_idx% «verify_keccak» + vkRestBound

/-! ## The callees' words at `Deployed.fs` -/

/-- A loop's run's words at `Deployed.fs`, from its certificate: `K` per iteration and its one phantom
frame. -/
theorem loop_totalLeOn_at {j K : ℕ} {f : FnId} (h : wOkK j f = true) (he : wSKtJ j ≤ K)
    (hj : (coreProgram[j]?).map Fn.id = some f) :
    TotalLeOn coreProgram LeanVM.Guest.Deployed.fs f LoopPre fun a ↦
      logG (a.getD 1 0) * K + LeanVM.Guest.Deployed.fs f := by
  have h1 := wSKt_totalLeOn h
  rw [wSKt_idx hj] at h1
  intro rd t args rets hn hp hv hb
  exact (h1 rd t args rets hn hp hv hb).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _)

theorem vkLoop_fs : LeanVM.Guest.Deployed.fs fn_idx% «verify_keccak_loop0» ≤ lit% vkLoopW := by
  rw [fs_idx (j := idx% «verify_keccak_loop0») (by decide +kernel)]; decide +kernel

/-- **The layers' pack loops**: `vkPackW` words per iteration and their frame, at most `vkPackW`. -/
theorem packLoop_totalLeOn_fs : ∀ f ∈ [fn_idx% «keccak_layer__L0_loop0», fn_idx% «keccak_layer__L1_loop0»],
    TotalLeOn coreProgram LeanVM.Guest.Deployed.fs f LoopPre
      (fun a ↦ logG (a.getD 1 0) * lit% vkPackW + LeanVM.Guest.Deployed.fs f) ∧
      LeanVM.Guest.Deployed.fs f ≤ lit% vkPackW := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L0_loop0») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L0_loop0») (by decide +kernel)]; decide +kernel⟩
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L1_loop0») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L1_loop0») (by decide +kernel)]; decide +kernel⟩

/-- **The layers' remainder loops**: `vkRemW` words per iteration and their frame, at most `vkRemW`. -/
theorem remLoop_totalLeOn_fs : ∀ f ∈ [fn_idx% «keccak_layer__L0_loop1», fn_idx% «keccak_layer__L1_loop1»],
    TotalLeOn coreProgram LeanVM.Guest.Deployed.fs f LoopPre
      (fun a ↦ logG (a.getD 1 0) * lit% vkRemW + LeanVM.Guest.Deployed.fs f) ∧
      LeanVM.Guest.Deployed.fs f ≤ lit% vkRemW := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L0_loop1») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L0_loop1») (by decide +kernel)]; decide +kernel⟩
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L1_loop1») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L1_loop1») (by decide +kernel)]; decide +kernel⟩

/-- The layers' frames: `keccak_layer__L1` (the first) and `keccak_layer__L0`. -/
theorem layer_fs : LeanVM.Guest.Deployed.fs fn_idx% «keccak_layer__L1» ≤ lit% vkLayer1W ∧
    LeanVM.Guest.Deployed.fs fn_idx% «keccak_layer__L0» ≤ lit% vkLayer0W := by
  rw [fs_idx (j := idx% «keccak_layer__L1») (by decide +kernel),
    fs_idx (j := idx% «keccak_layer__L0») (by decide +kernel)]
  decide +kernel

end
end LeanVM.Guest.B1.VerifySub
