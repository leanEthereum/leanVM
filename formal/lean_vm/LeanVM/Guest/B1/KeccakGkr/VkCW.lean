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

/-!
# `verify_keccak` within its words

`VkCompleteAtBK fs cert κ Bvk`: on an accepting run of `verifyKeccak` from the sponge whose state
`S` the pointer `fs0` names (nothing waiting), `verify_keccak` is complete, placed, by trees of at
most `Bvk` words; `VkCompleteAtBKE`: by trees exact at every node. The caller's words are the run
of `S`'s thirteen cells at `fsE` (a permutation's output run), the stream at `curE`, the instance
coordinates at `rhoE` (with the segment the function stores after them), the output and input
words' weights at `wtsE`, the opening's point at `zvE` and the slices at `slE`. It returns a pointer
to the run of the state the slices' full queue is permuted to, a run in its own words (`Lout`), the
cursor past the words read and that permutation's challenge, the ring map's first.

At the deployed frame sizes the bound is `vkBound = B2C.fs fn_idx% «verify_keccak» + 431 + 56627`:
the frame, the buffers (`vkBufW τ`: the claims' records, the instance's equality table, the
opening's records) and the callees (`vkKidsW τ`), together at most `431 + 56627` for `9 ≤ τ ≤ 28`
(`vkWords_le`, the most at `τ = 26`, where the buffers take `431`). A layer's words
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

/-- **`verify_keccak`, placed, within `Bvk` words.** -/
def VkCompleteAtBK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ Bvk : ℕ) : Prop :=
  ∀ (τ : ℕ) (S : KeccakState) (chis cs es xs pt slices : List E) (outv inv stream : E)
    (s' : Fs) (fsE curE rhoE wtsE zvE slE : ℕ), 9 ≤ τ → τ ≤ 28 → τ ≤ chis.length →
    cs.length = keccakOutputWords → es.length = keccakInputWords →
    (∃ sp, (⟨S, []⟩ : Fs).Carries sp) →
    RunsTo (verifyKeccak τ (chis.take τ) (keccakOutputWeights cs, outv) (es, inv))
      ⟨S, []⟩ xs (pt, slices) s' →
    CompleteAtB fs cert κ fn_idx% «verify_keccak»
      (vkLin τ S chis cs es xs pt slices fsE curE rhoE wtsE zvE slE)
      (vkArgs τ outv inv stream fsE curE rhoE wtsE zvE slE)
      (VkOut s'.squeeze.2.state (ptr curE * gen ^ xs.length) s'.squeeze.1) Bvk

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

/-- A layer's words but its frame's, at `y = τ - 3` coordinates: its buffers (`y + 504`), its pack
loop's run (`352` per iteration, `y / 8` of them, and its frame) and its remainder loop's (`76`
per iteration, `y % 8` of them, and its frame). -/
def vkLayerW (y : ℕ) : ℕ := (y + 504) + (352 * (y / 8) + 352) + (76 * (y % 8) + 76)

/-- `verify_keccak`'s callees' words at `τ`: the opening's loop (`86` per pack coordinate past
the first four and its frame), the two plain rounds (`172`, `244`), the first layer (frame `2047`)
and the eleven others (frame `2354`). -/
def vkKidsW (τ : ℕ) : ℕ :=
  ((τ - 4) * 86 + 86) + 172 + 244 + (2047 + vkLayerW (τ - 3)) + 11 * (2354 + vkLayerW (τ - 3))

/-- **The buffers and the callees within `431 + 56627` words** for `9 ≤ τ ≤ 28` (the most at `τ = 26`). -/
theorem vkWords_le {τ : ℕ} (h1 : 9 ≤ τ) (h2 : τ ≤ 28) : vkBufW τ + vkKidsW τ ≤ 431 + 56627 := by
  unfold vkBufW vkKidsW vkLayerW
  interval_cases τ <;> norm_num

/-- `verify_keccak`'s words at `B2C.fs`, for `9 ≤ τ ≤ 28`. -/
noncomputable def vkBound : ℕ := LeanVM.Guest.B2C.fs fn_idx% «verify_keccak» + 431 + 56627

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

/-- **`verify_keccak_loop0`**: `86` words per iteration and its frame, at most `86`. -/
theorem vkLoop_totalLeOn_fs :
    TotalLeOn coreProgram LeanVM.Guest.B2C.fs fn_idx% «verify_keccak_loop0» LoopPre fun a ↦
      logG (a.getD 1 0) * 86 + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak_loop0» :=
  loop_totalLeOn_at (j := idx% «verify_keccak_loop0») (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem vkLoop_fs : LeanVM.Guest.B2C.fs fn_idx% «verify_keccak_loop0» ≤ 86 := by
  rw [fs_idx (j := idx% «verify_keccak_loop0») (by decide +kernel)]; decide +kernel

/-- **`keccak_plain_rounds__L4`** within `172` words. -/
theorem plain4_totalLe_fs :
    TotalLe coreProgram LeanVM.Guest.B2C.fs fn_idx% «keccak_plain_rounds__L4» fun _ ↦ 172 :=
  totalLe_at (j := idx% «keccak_plain_rounds__L4») (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **`keccak_plain_rounds__L6`** within `244` words. -/
theorem plain6_totalLe_fs :
    TotalLe coreProgram LeanVM.Guest.B2C.fs fn_idx% «keccak_plain_rounds__L6» fun _ ↦ 244 :=
  totalLe_at (j := idx% «keccak_plain_rounds__L6») (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **The layers' pack loops**: `352` words per iteration and their frame, at most `352`. -/
theorem packLoop_totalLeOn_fs : ∀ f ∈ [fn_idx% «keccak_layer__L0_loop0», fn_idx% «keccak_layer__L1_loop0»],
    TotalLeOn coreProgram LeanVM.Guest.B2C.fs f LoopPre
      (fun a ↦ logG (a.getD 1 0) * 352 + LeanVM.Guest.B2C.fs f) ∧ LeanVM.Guest.B2C.fs f ≤ 352 := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L0_loop0») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L0_loop0») (by decide +kernel)]; decide +kernel⟩
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L1_loop0») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L1_loop0») (by decide +kernel)]; decide +kernel⟩

/-- **The layers' remainder loops**: `76` words per iteration and their frame, at most `76`. -/
theorem remLoop_totalLeOn_fs : ∀ f ∈ [fn_idx% «keccak_layer__L0_loop1», fn_idx% «keccak_layer__L1_loop1»],
    TotalLeOn coreProgram LeanVM.Guest.B2C.fs f LoopPre
      (fun a ↦ logG (a.getD 1 0) * 76 + LeanVM.Guest.B2C.fs f) ∧ LeanVM.Guest.B2C.fs f ≤ 76 := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L0_loop1») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L0_loop1») (by decide +kernel)]; decide +kernel⟩
  · exact ⟨loop_totalLeOn_at (j := idx% «keccak_layer__L1_loop1») (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
      by rw [fs_idx (j := idx% «keccak_layer__L1_loop1») (by decide +kernel)]; decide +kernel⟩

/-- The layers' frames: `keccak_layer__L1` (the first) at most `2047`, `keccak_layer__L0` at most
`2354`. -/
theorem layer_fs : LeanVM.Guest.B2C.fs fn_idx% «keccak_layer__L1» ≤ 2047 ∧
    LeanVM.Guest.B2C.fs fn_idx% «keccak_layer__L0» ≤ 2354 := by
  rw [fs_idx (j := idx% «keccak_layer__L1») (by decide +kernel),
    fs_idx (j := idx% «keccak_layer__L0») (by decide +kernel)]
  decide +kernel

end
end LeanVM.Guest.B1.VerifySub
