/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.HeadKeep

  **What the pass head's writes keep.** The head writes the stack below the frame, the frame's words `0x40 .. 0x170`
  (the pass's `k`, its cursor, the tag's copy) and `0x1a0 .. 0x1b8` (the `Scaler`), the allocator's static and the heap
  outside the blocks `bO :: live` (`HdW`, `Scaler::new`'s write set included). Such a frame keeps the saves, the point,
  the prologue's words, the result's header and its buffer, and composes with the frame since the entry (`hd_keep`).

  ## Main results

  * `HdW`, `hdW_mw`, `hdW_fr`, `hdW_blk`, `hd_keep`, `elistAtH_frame`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Common
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Keep

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH eqKernelD)

/-- **The pass head's write set**: the stack below the frame, the frame's words `0x40 .. 0x170` and `0x1a0 .. 0x1b8`,
the allocator's static, the heap outside `bO :: live`. -/
def HdW (X : Ctx) (bO : Hole) (x : Word) : Prop :=
  (X.env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < X.sp.toNat) ∨
    (X.sp.toNat + 0x40 ≤ x.toNat ∧ x.toNat < X.sp.toNat + 0x170) ∨
    (X.sp.toNat + 0x1a0 ≤ x.toNat ∧ x.toNat < X.sp.toNat + 0x1b8) ∨
    (X.env.alloc.heap ≤ x.toNat ∧ x.toNat < X.env.alloc.heap + X.env.alloc.statSize) ∨
    (X.env.alloc.bottom ≤ x.toNat ∧ x.toNat < X.env.alloc.top ∧ ¬ Prot (bO :: X.live) [] x.toNat)

variable {X : Ctx} {bO : Hole}

/-- **The head's writes are the entry's**, at any `out`. -/
theorem hdW_mw (hsl : X.env.stackLimit.toNat + 0x220 ≤ X.top.toNat) {out : Word → Prop} {x : Word}
    (h : HdW X bO x) :
    MayWriteH X.env.stackLimit X.env.alloc X.live [] X.top out x := by
  have hs := sp_toNat (X := X) (by omega)
  rcases h with h | h | h | h | ⟨h1, h2, hp⟩
  · exact .inl ⟨h.1, by omega⟩
  · exact .inl ⟨by omega, by omega⟩
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, ho, hm⟩ => hp ⟨b, List.mem_cons_of_mem _ hb, ho, hm⟩⟩))

/-- **The frame's kept words** (the prologue's and the saves) are not written. -/
theorem hdW_fr (hW : WindowsH X.env X.top X.m) (hsl : X.env.stackLimit.toNat + 0x220 ≤ X.top.toNat) (o : Nat)
    (ho : o < 0x40 ∨ (0x170 ≤ o ∧ o < 0x1a0) ∨ (0x1b8 ≤ o ∧ o < 0x220)) : ¬ HdW X bO (X.at_ o) := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  have hs := sp_toNat (X := X) (by omega)
  have e : (X.at_ o).toNat = X.top.toNat - 0x220 + o := fr_toNat (X := X) (by omega) (by omega)
  unfold HdW
  rw [e, hs]
  omega

/-- **A word inside a block in use** is not written. -/
theorem hdW_blk {M : MachineState} {g : LHeap} (hW : WindowsH X.env X.top X.m)
    (hsl : X.env.stackLimit.toNat + 0x220 ≤ X.top.toNat) (hA : AllocAt X.env.alloc M g (bO :: X.live)) {b : Hole}
    (hb : b ∈ bO :: X.live) {x : Word} (hm : b.Mem x.toNat) : ¬ HdW X bO x := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  obtain ⟨b1, b2, -⟩ := allocAt_block hA hb
  have hs := sp_toNat (X := X) (by omega)
  have hm' := hm
  simp only [Hole.Mem, Hole.stop] at hm'
  rintro (h | h | h | h | ⟨-, -, h⟩)
  · omega
  · omega
  · omega
  · omega
  · exact h ⟨b, hb, List.not_mem_nil, hm⟩

/-- **A word at or above the entry's `sp`** is not written. -/
theorem hdW_above (hW : WindowsH X.env X.top X.m) (hsl : X.env.stackLimit.toNat + 0x220 ≤ X.top.toNat) {x : Word}
    (hx : X.top.toNat ≤ x.toNat) : ¬ HdW X bO x := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  have hs := sp_toNat (X := X) (by omega)
  unfold HdW
  omega

/-- **An `EListAtH` kept** by a frame missing its bytes. -/
theorem elistAtH_frame {W : Word → Prop} {M M' : MachineState} {p : Word} {xs : List (Word × Word)}
    (h : EListAtH M p xs) (hf : FrameW W M M')
    (hw : ∀ a : Word, p.toNat ≤ a.toNat → a.toNat < p.toNat + 16 * xs.length → ¬ W a) : EListAtH M' p xs := by
  have h1 := h.1
  simp only [GenF.Layouts.E.byteSize] at h1
  refine ⟨h.1, fun k hk => ?_⟩
  obtain ⟨e0, e1⟩ := h.2 k hk
  simp only [GenF.Layouts.E.byteSize] at e0 e1 ⊢
  refine ⟨(hf _ (hw _ ?_ ?_)).trans e0, (hf _ (hw _ ?_ ?_)).trans e1⟩ <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c0, GenF.Layouts.E.c1] <;> omega

/-- **The result's buffer's bytes are inside `bO`.** -/
theorem ob_mem {M : MachineState} (hW : WindowsH X.env X.top X.m) (hOb : Ob X bO M) {a : Word}
    (h1 : (pw bO).toNat ≤ a.toNat)
    (h2 : a.toNat < (pw bO).toNat + 16 * X.N) : bO.Mem a.toNat := by
  obtain ⟨hs, -, -, -, -, ht, -⟩ := hOb
  have ha : (pw bO).toNat = bO.addr := by
    obtain ⟨-, -, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
    have := X.env.stackLimit.isLt
    unfold pw; rw [BitVec.toNat_ofNat]; omega
  have := le_alignSize (GenF.Layouts.E.byteSize * 2 ^ X.n)
  simp only [Ctx.D, eqKernelD, Ctx.N, GenF.Layouts.E.byteSize] at hs this ht h2
  simp only [Hole.Mem, Hole.stop]
  omega

/-- **The head's frame keeps the cut's words**: the saves, the point, the prologue's words, the result's header and
buffer; with the frame since the entry. -/
theorem hd_keep {need : Nat} {ret : Word} {r r' : Reg → Word} {M M' : MachineState} {g : LHeap}
    {xs : List (Word × Word)} (hE : Entry X need ret) (hW : WindowsH X.env X.top X.m)
    (hsl : X.env.stackLimit.toNat + 0x220 ≤ X.top.toNat) (hFr : Fr X r M) (hIn : In X M) (hFix : Fix X bO M)
    (hOb : Ob X bO M) (hel : EListAtH M (pw bO) xs) (hxs : xs.length = X.N)
    (hA : AllocAt X.env.alloc M g (bO :: X.live)) (hf : FrameW (HdW X bO) M M') (h2 : r' .x2 = X.sp)
    (hst : X.env.Static M') (hcd : M'.code = X.m.code) :
    Fr X r' M' ∧ In X M' ∧ Fix X bO M' ∧ Ob X bO M' ∧ EListAtH M' (pw bO) xs := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  have hk : ∀ o, (o < 0x40 ∨ (0x170 ≤ o ∧ o < 0x1a0) ∨ (0x1b8 ≤ o ∧ o < 0x220)) →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hf _ (hdW_fr hW hsl o ho)
  have hP := hE.pre
  obtain ⟨-, hS, -, hK, -⟩ := hP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFW, -, -⟩ := hFr
    refine ⟨h2, (hk 0x218 (by omega)).trans s1, (hk 0x210 (by omega)).trans s2, (hk 0x208 (by omega)).trans s3,
      (hk 0x200 (by omega)).trans s4, (hk 0x1f8 (by omega)).trans s5, (hk 0x1f0 (by omega)).trans s6,
      (hk 0x1e8 (by omega)).trans s7, (hk 0x1e0 (by omega)).trans s8, (hk 0x1d8 (by omega)).trans s9,
      (hk 0x1d0 (by omega)).trans s10, (hk 0x1c8 (by omega)).trans s11, (hk 0x1c0 (by omega)).trans s12,
      (hk 0x1b8 (by omega)).trans s13, FrameW.trans hFW hf fun a h => ?_, hst, hcd⟩
    unfold Ctx.Wr HeapW
    rw [hE.x2]
    exact hdW_mw hsl h
  · refine ExtendClaims.eslice_congr hIn fun y h1 h3 => hf y fun hw => hK y h1 ?_ (by
      rw [hE.x2]; exact hdW_mw hsl hw)
    simpa only [GenF.Layouts.E.byteSize] using h3
  · obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := hFix
    exact ⟨(hk 0x0 (by omega)).trans w1, (hk 0x8 (by omega)).trans w2, (hk 0x10 (by omega)).trans w3,
      (hk 0x18 (by omega)).trans w4, (hk 0x20 (by omega)).trans w5, (hk 0x28 (by omega)).trans w6,
      (hk 0x30 (by omega)).trans w7, (hk 0x38 (by omega)).trans w8, (hk 0x170 (by omega)).trans w9,
      (hk 0x178 (by omega)).trans w10, (hk 0x180 (by omega)).trans w11, (hk 0x188 (by omega)).trans w12,
      (hk 0x190 (by omega)).trans w13, (hk 0x198 (by omega)).trans w14⟩
  · obtain ⟨o1, o2, o3, o4, o5, o6, c1, c2, c3⟩ := hOb
    obtain ⟨-, -, hS⟩ := hS
    have hlo : (X.regs .x10).toNat + 24 ≤ 0xc0000000 ∧
        ∀ y : Word, (X.regs .x10).toNat ≤ y.toNat → y.toNat < (X.regs .x10).toNat + 24 → ¬ HdW X bO y := by
      rcases hS with ⟨h1, h3⟩ | ⟨b, hb, -, h1, h3⟩
      · rw [hE.x2] at h1
        exact ⟨h3, fun y hy _ => hdW_above hW hsl (by omega)⟩
      · obtain ⟨-, b2, -⟩ := allocAt_block hA (List.mem_cons_of_mem _ hb)
        simp only [Hole.stop] at h3
        refine ⟨by omega, fun y hy1 hy2 => hdW_blk hW hsl hA (List.mem_cons_of_mem _ hb) ?_⟩
        simp only [Hole.Mem, Hole.stop]
        simp only [GenF.Layouts.Vec.byteSize] at h3
        omega
    have hv : ∀ c, c < 24 →
        M'.getMem (X.regs .x10 + BitVec.ofNat 64 c) = M.getMem (X.regs .x10 + BitVec.ofNat 64 c) :=
      fun c hc => hf _ (hlo.2 _ (by rw [toNat_add_ofNat (by omega)]; omega)
        (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ⟨o1, o2, o3, o4, o5, o6, ?_, ?_, ?_⟩
    · rw [hv _ (by decide)]; exact c1
    · rw [hv _ (by decide)]; exact c2
    · rw [hv _ (by decide)]; exact c3
  · exact elistAtH_frame hel hf fun a h1 h3 =>
      hdW_blk hW hsl hA List.mem_cons_self (ob_mem hW hOb h1 (by rw [← hxs]; exact h3))

end Rv64mc.ProofF.Multilinear.EqKernel
