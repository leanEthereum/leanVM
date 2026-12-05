/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinBase

  **What parts B24 and B25 of `verify_bus_balance` keep from `Mem`** (wave B2): the state at `Mem` (label 2121) as a
  ghost (`Gh`), the frame words and blocks the parts read still those of the ghost's memory, so that each later cut
  is rebuilt from `Mem`'s fields at the end (`Vx.gh_fin`, `Vx.gh_ez`). Every write of these parts is below the
  function's `sp`, at or above `sp + 0x2f0`, or off the ghost's blocks (`Off24`), which keeps `Gh` (`Vx.gh_keep`).

  ## Main definitions

  * `s24`, `Off24`, `own24`, `Gh`

  ## Main results

  * `evec_eq`: a `Vec<E>`'s blocks from its header
  * `Vx.gh_keep`, `Vx.gh_point`, `Vx.gh_fin`, `Vx.gh_ez`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.TailModel
import Rv64mcFaithful.ProofF.Shared.Lemmas.Move

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **A `Vec<E>`'s blocks** are its buffer, from its capacity and pointer words. -/
theorem evec_eq {M : MachineState} {a : Word} {xs : List (Word × Word)} {bs : List Hole} (h : EVecAtH M a xs bs) :
    bs = eBuf (M.getMem (a + 8#64)) (M.getMem a).toNat := by
  obtain ⟨cap, ptr, buf, ebs, h0, h1, -, hl, hc, hp, hB, he, hE, rfl⟩ := h
  have hnil : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hl
    exact (hE k (by omega) hk).2
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, BitVec.add_zero] at h0 h1
  simp only [GenF.Layouts.E.byteSize] at hp hB
  rw [hnil, List.append_nil, h1, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  simp only [eBuf, vBuf]
  rcases hB with ⟨h0', hb⟩ | ⟨hpos, b, rfl, hba, hbs⟩
  · rw [hb]; split <;> first | rfl | omega
  · split
    · omega
    rcases b with ⟨ba, bsz⟩
    simp only at hba hbs
    rw [hba, hbs]

/-- The frame words of `Mem` that parts B24 and B25 read, all below `sp + 0x2f0`. -/
abbrev s24 : List Nat := [0x2d8, 0x2e0, 0x2e8, 0x108, 0xd0, 0x120, 0x160, 0x150, 0x130, 0x128, 0xf8, 0x100]

/-- **A word the parts may write**: below the function's `sp` or at or above `sp + 0x2f0`, off the blocks `own`. -/
def Off24 (R0 : Reg → Word) (own : List Hole) (x : Word) : Prop :=
  (x.toNat < (spOf R0).toNat ∨ (spOf R0).toNat + 0x2f0 ≤ x.toNat) ∧
    ∀ e ∈ own, ¬ (e.addr ≤ x.toNat ∧ x.toNat < e.addr + e.size)

/-- `Mem`'s blocks: the layouts, the weights, the point, the tree values. -/
abbrev own24 (bL wb bp : List Hole) (regsV : Reg → Word) : List Hole :=
  bL ++ wb ++ bp ++ eBuf (regsV .x23) (regsV .x18).toNat

/-- **The ghost of `Mem`**: `Mem` at `regsV`, `mV`, `liveV`; the frame words `s24`, the layouts' and the weights'
headers and `Mem`'s blocks still those of `mV`; the tree values' pointer at `sp + 0x140` and their length `3` at
`sp + 0xf0` (labels 2124, 2125). -/
structure Gh (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (bc : Model.BytecodeRust) (bL wb bp : List Hole) (w : List E) (b ct : E)
    (pt tv : List E) (tm : Model.TState) (liveV : List Hole) (regsV : Reg → Word) (mV : MachineState)
    (m : MachineState) : Prop where
  mem : Mem env l t bs live0 R0 m0 τ0 liveV regsV mV bc bL wb bp w b ct pt tv tm
  ks : ∀ c ∈ s24, m.getMem (spOf R0 + BitVec.ofNat 64 c) = mV.getMem (spOf R0 + BitVec.ofNat 64 c)
  kr : ∀ x : Word, (spOf R0).toNat + 0x218 ≤ x.toNat → x.toNat < (spOf R0).toNat + 0x2d8 → m.getMem x = mV.getMem x
  kb : ∀ e ∈ own24 bL wb bp regsV, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size →
    m.getMem y = mV.getMem y
  v140 : m.getMem (spOf R0 + 0x140#64) = regsV .x23
  vf0 : m.getMem (spOf R0 + 0xf0#64) = 3#64

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`Gh` across writes the parts may make** (`Off24`). -/
theorem gh_keep {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {liveV : List Hole} {regsV : Reg → Word} {mV M M' : MachineState} {W : Word → Prop}
    (h : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV M) (hf : FrameW W M M')
    (hW : ∀ x, W x → Off24 R0 (own24 bL wb bp regsV) x) :
    Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV M' := by
  have hk : ∀ c, c + 8 ≤ 0x2f0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => hf _ fun hw => by
      have := V.frame_toNat (R0 := R0) (c := c) (by omega)
      have := (hW _ hw).1
      omega
  refine ⟨h.mem, fun c hc => (hk c ?_).trans (h.ks c hc), fun x h1 h2 => ?_, fun e he y h1 h2 => ?_,
    (hk 0x140 (by decide)).trans h.v140, (hk 0xf0 (by decide)).trans h.vf0⟩
  · simp only [s24, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact (hf x fun hw => by have := (hW _ hw).1; omega).trans (h.kr x h1 h2)
  · exact (hf y fun hw => (hW _ hw).2 e he ⟨h1, h2⟩).trans (h.kb e he y h1 h2)

omit V in
/-- **`Mem`'s point at a memory keeping the ghost's.** -/
theorem gh_point {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {liveV : List Hole} {regsV : Reg → Word} {mV M : MachineState}
    (h : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV M) :
    EVecAtH M (spOf R0 + 0x2d8#64) (pt.map Model.limbs) bp ∧
      M.getMem (spOf R0 + 0x2d8#64) = BitVec.ofNat 64 pt.length := by
  refine ⟨EVecAtH.move h.mem.point.1 (fun o ho => ?_) fun e he y h1 h2 =>
    h.kb e (by simp only [own24, List.mem_append]; exact .inl (.inr he)) y h1 h2, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] at ho
    rcases ho with rfl | rfl | rfl
    · simpa using h.ks 0x2d8 (by decide)
    · rw [add_fold rfl]; exact h.ks 0x2e0 (by decide)
    · rw [add_fold rfl]; exact h.ks 0x2e8 (by decide)
  · exact (h.ks 0x2d8 (by decide)).trans h.mem.point.2

/-- **The layouts and the weights at a memory keeping the ghost's.** -/
theorem gh_lw {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {liveV : List Hole} {regsV : Reg → Word} {mV M : MachineState}
    (h : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV M) :
    LayoutsAt l (spOf R0) M bL ∧ WeightsAt R0 M w wb :=
  V.lw_keep h.kr (fun e he y h1 h2 => h.kb e (by
    simp only [own24, List.mem_append] at he ⊢; rcases he with he | he <;> simp [he]) y h1 h2)
    h.mem.layouts h.mem.weights

omit V in
/-- **`PostHd` at a memory keeping the ghost's**, with the registers of `Mem`. -/
theorem gh_hd {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {liveV : List Hole} {regsV : Reg → Word} {mV M : MachineState} {regs : Reg → Word}
    (h : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV M) (r25 : regs .x25 = regsV .x25)
    (r26 : regs .x26 = regsV .x26) (r27 : regs .x27 = regsV .x27) :
    PostHd env l R0 regs M b (regs .x25) (regs .x27) := by
  have hd := h.mem.hd
  refine ⟨(h.ks 0x160 (by decide)).trans hd.ta, r25.trans hd.res, r27.trans hd.la,
    ⟨r26.trans hd.alloc.1, (h.ks 0x150 (by decide)).trans hd.alloc.2⟩, (h.ks 0x130 (by decide)).trans hd.lm,
    (h.ks 0x128 (by decide)).trans hd.lb, ?_⟩
  rw [show (0xf8#64 : Word) = BitVec.ofNat 64 0xf8 from rfl, show (0x100#64 : Word) = BitVec.ofNat 64 0x100 from rfl,
    h.ks 0xf8 (by decide), h.ks 0x100 (by decide)]
  exact hd.beta

omit V in
/-- **The tree values at a memory keeping the ghost's**, at `sp + 0x140`, in use in `live`. -/
theorem gh_values {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {liveV : List Hole} {regsV : Reg → Word} {mV M : MachineState}
    (h : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV M)
    (hin : ∀ e ∈ eBuf (regsV .x23) (regsV .x18).toNat, e ∈ live) :
    BufLive live (M.getMem (spOf R0 + 0x140#64)) 3 (regsV .x18).toNat ∧
      EsAt M (M.getMem (spOf R0 + 0x140#64)) tv := by
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.mem.heap.budget
  have hv := h.mem.values
  rw [h.v140]
  refine ⟨bufLive_of hv.2.1 hin, ?_⟩
  have hl3 := mem_tvlen h.mem.model
  rw [← hl3] at hv
  exact Vx.esAt_kb hA hv.2.1 hv.2.2 (fun e he => by simp only [own24, List.mem_append]; exact .inr he)
    fun e he y h1 h2 => h.kb e he y h1 h2

end Vx

end Rv64mc.ProofF.Bus.VerifyBusBalance
