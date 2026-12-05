/-
  Rv64mcFaithful.ProofF.Walk.P3Common

  **What parts P3 and P4 share** (labels 215 to 431): a call that writes only the stack below the entry's top
  (its own stack and a frame range) keeps `walk`'s write set, the saves, the heap at a cut and every block the cut
  holds; the frame at a cut re-established after such a call.

  ## Main results

  * `Ok.frame_stk`, `Ok.saved_stk`, `heapAt_stk`, `bk_stk`, `Ok.fr_stk`
  * `Ok.tr_keep`, `Ok.words_keep`, `Ok.out_keep2`, `Ok.out_keep3`, `heapAt_lt_top`, `heapAt_call`, `heapAt_err`
  * `heapAt_sub`, `Ok.mw_frame`, `Ok.mw_blk`, `Ok.fr_call`
  * `heapAt_bnd`
-/

import Rv64mcFaithful.ProofF.Walk.P3Keep
import Rv64mcFaithful.ProofF.Walk.P2Err
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes
import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A write set inside the stack below the entry's top keeps `walk`'s.** -/
theorem Ok.frame_stk (hO : Ok V L need) {M M' : MachineState} {W : Word → Prop}
    (h : FrameW (HeapW V.env V.live [] WalkOut V.R0 V.m0) V.m0 M) (hc : FrameW W M M')
    (hW : ∀ a, W a → V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) :
    FrameW (HeapW V.env V.live [] WalkOut V.R0 V.m0) V.m0 M' :=
  h.trans hc fun a ha => .inl ⟨(hW a ha).1, by rw [hO.fx.r0sp]; exact (hW a ha).2⟩

/-- **The saves kept** by a write set below `sp + 0x5b8`. -/
theorem Ok.saved_stk (hO : Ok V L need) {M M' : MachineState} {W : Word → Prop} (hc : FrameW W M M')
    (hW : ∀ a, W a → a.toNat < V.sp.toNat + 0x5b8) (hs : Cut.Saved V.R0 M) : Cut.Saved V.R0 M' :=
  hO.saved_keep hc hW hs

/-- **The heap at a cut kept** by a write set at or above the stack's limit. -/
theorem heapAt_stk {M M' : MachineState} {W : Word → Prop} {lv own : List Hole} {j oc : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hc : FrameW W M M')
    (hW : ∀ a, W a → V.env.stackLimit.toNat ≤ a.toNat) :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M' own j oc := by
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  obtain ⟨hp, hf, hn, ⟨τ, ⟨g, hA, hown, hτ⟩, hbu⟩, hch⟩ := h
  refine ⟨hp, hf, hn, ⟨τ, ⟨g, allocAt_keep hA hc fun a ha => ?_, hown, hτ⟩, hbu⟩, hch⟩
  have := hW a ha
  unfold AllocEnv.Ok at hao
  omega

/-- **The blocks a cut holds kept** by a write set at or above the stack's limit. -/
theorem bk_stk {M M' : MachineState} {W : Word → Prop} {lv own : List Hole} {j oc : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hc : FrameW W M M')
    (hW : ∀ a, W a → V.env.stackLimit.toNat ≤ a.toNat) : BK M M' own := fun y ⟨b, hb, hm⟩ => by
  have hly := V.env.layout
  have hi := (h.fresh b hb).2
  unfold InHeapB at hi
  simp only [Hole.Mem, Hole.stop] at hm
  exact hc y fun hw => by have := hW y hw; omega

/-- A block a cut holds ends below `2^64`. -/
theorem heapAt_bnd {M : MachineState} {lv own : List Hole} {j oc : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) : ∀ b ∈ own, b.addr + b.size ≤ 2 ^ 64 :=
  fun b hb => by
    have hly := V.env.layout
    have hi := (h.fresh b hb).2
    have := V.env.staticLo.isLt
    unfold InHeapB at hi
    omega

/-- **The frame at a cut after a call** writing the stack below `sp + 0x5b8`, whose post keeps the static data and
the code. -/
theorem Ok.fr_stk (hO : Ok V L need) {regs regs' : Reg → Word} {M M' : MachineState} {W : Word → Prop}
    (h : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ regs M) (hc : FrameW W M M')
    (hW : ∀ a, W a → V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8)
    (h2 : regs' .x2 = V.sp) (hst : V.env.Static M') (hcd : M'.code = M.code) :
    Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ regs' M' := by
  have hfrn := hO.frn
  have hf := hO.frame_stk h.frame hc fun a ha => ⟨(hW a ha).1, by have := (hW a ha).2; omega⟩
  exact ⟨h.pre, h2.trans hO.sp_eq.symm, hf, hst, hcd.trans h.code, hO.saved_stk hc (fun a ha => (hW a ha).2) h.saved,
    hO.bytecode_of hf⟩

/-- **The transcript at a cut kept** by a write set in the stack below the entry's top that misses the transcript's
words (`sp + 0xf8` to `0x260`). -/
theorem Ok.tr_keep (hO : Ok V L need) {M M' : MachineState} {W : Word → Prop} {t : Model.TState}
    (h : Cut.Tr V.env V.pbs V.R0 M t) (hf : FrameW W M M')
    (hW : ∀ a, W a → V.env.stackLimit.toNat ≤ a.toNat ∧
      (a.toNat < V.sp.toNat + 0xf8 ∨ V.sp.toNat + 0x260 ≤ a.toNat) ∧ a.toNat < V.top.toNat) :
    Cut.Tr V.env V.pbs V.R0 M' t := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hpre := hO.fx.pre
  have hq13 := hpre.2.2.2.2.2.1
  rw [hO.fx.r0sp] at hq13
  unfold OnCallerStack at hq13
  have hblk : ∀ b ∈ V.pbs, InHeapB V.env b := fun b hb =>
    (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 b (List.mem_append_right _ hb)).2
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have e248 := hO.sl_toNat (o := 248) (by decide)
  obtain ⟨hat, hpa⟩ := h
  rw [etA] at hat hpa
  have hpa' : proofAddr M' (V.sp + 248#64) = V.R0 .x13 := by
    unfold proofAddr at hpa ⊢
    rw [addK_addK] at hpa ⊢
    rw [hf _ fun hw => by
      have := hW _ hw; rw [hO.sl_toNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] at this
      simp only [GenF.Layouts.Transcript.proof] at this; omega]
    exact hpa
  have hat' : TranscriptAtH V.env M' (V.sp + 248#64) t V.pbs :=
    hat.keep hf (fun x h1 h2 hw => ?_) (fun x h1 h2 hw => ?_) (fun b hb x h1 h2 hw => ?_)
  · exact ⟨etA ▸ hat', etA ▸ hpa'⟩
  · have := hW x hw; simp only [GenF.Layouts.Transcript.byteSize] at h2; omega
  · rw [hpa] at h1 h2; have := hW x hw; simp only [GenF.Layouts.Proof.byteSize] at h2 hq13; omega
  · have := hW x hw; have := hblk b hb; unfold InHeapB at this; omega

/-- **The public input's words kept** by a write set missing `sp + 0xc8` to `0xe8`. -/
theorem Ok.words_keep (hO : Ok V L need) {M M' : MachineState} {W : Word → Prop} (h : Cut.PubWords V.pi V.R0 M)
    (hf : FrameW W M M') (hW : ∀ a, W a → a.toNat < V.sp.toNat + 0xc8 ∨ V.sp.toNat + 0xe8 ≤ a.toNat) :
    Cut.PubWords V.pi V.R0 M' := by
  have k : ∀ o, 0xc8 ≤ o → o + 8 ≤ 0xe8 → M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o h1 h2 =>
    hf _ fun hw => by have := hW _ hw; rw [hO.sl_eq, hO.sl_toNat (by omega)] at this; omega
  obtain ⟨w3, w2, w1, w0⟩ := h
  exact ⟨(k 0xc8 (by omega) (by omega)).trans w3, (k 0xd0 (by omega) (by omega)).trans w2,
    (k 0xd8 (by omega) (by omega)).trans w1, (k 0xe0 (by omega) (by omega)).trans w0⟩

/-- **The slot's two words stored keep every word below the entry's top.** -/
theorem Ok.out_keep2 (hO : Ok V L need) {M : MachineState} (v0 v8 : Word) {y : Word}
    (hy : y.toNat < V.top.toNat) :
    ((M.setMem (V.R0 .x10) v0).setMem (V.R0 .x10 + 8#64) v8).getMem y = M.getMem y := by
  obtain ⟨e8, ht, -⟩ := hO.out_toNat (o := 8) (by decide)
  rw [MachineState.getMem_setMem_ne fun he => by subst he; rw [e8] at hy; omega,
    MachineState.getMem_setMem_ne fun he => by subst he; omega]

/-- **The slot's three words stored keep every word below the entry's top.** -/
theorem Ok.out_keep3 (hO : Ok V L need) {M : MachineState} (v0 v8 v16 : Word) {y : Word}
    (hy : y.toNat < V.top.toNat) :
    (((M.setMem (V.R0 .x10) v0).setMem (V.R0 .x10 + 8#64) v8).setMem (V.R0 .x10 + 16#64) v16).getMem y =
      M.getMem y := by
  obtain ⟨e16, ht, -⟩ := hO.out_toNat (o := 16) (by decide)
  rw [MachineState.getMem_setMem_ne fun he => by subst he; rw [e16] at hy; omega, hO.out_keep2 v0 v8 hy]

/-- A word inside a block a cut holds lies below the entry's top. -/
theorem heapAt_lt_top (hO : Ok V L need) {M : MachineState} {lv own : List Hole} {j oc : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) {bs : List Hole} (hs : ∀ b ∈ bs, b ∈ own)
    (y : Word) (hy : Rv64mc.ProofF.Layout.InBlocks bs y) : y.toNat < V.top.toNat := by
  obtain ⟨b, hb, hm⟩ := hy
  have hi := (h.fresh b (hs b hb)).2
  unfold InHeapB at hi
  have hly := V.env.layout
  have hfrn := hO.frn
  simp only [Hole.Mem, Hole.stop] at hm
  omega

/-- **The heap at a cut after a call** that returns the new blocks `bufs` (its post's allocator and `PostRel`), the
budget past the call's drift `D`. -/
theorem heapAt_call {M M' : MachineState} {lv lv' own bufs : List Hole} {j j' oc τ D : Nat} {g' : LHeap}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hτ : HeapPre V.env.alloc lv [] τ M)
    (hb : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc)
    (hA' : AllocAt V.env.alloc M' g' lv') (hr : PostRel lv [] τ D lv') (hperm : lv'.Perm (bufs ++ lv))
    (hnew : ∀ b ∈ bufs, b ∉ lv) (hsp : Cut.spentTo V.bc V.pi V.pf j' = Cut.spentTo V.bc V.pi V.pf j + D) :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' M' (own ++ bufs) j' oc := by
  obtain ⟨g, hA, -, hgτ⟩ := hτ
  have hhi := post_hi hA.1 hgτ hA'.1 hr V.env.alloc_ok.2.1
  have hp : lv'.Perm ((own ++ bufs) ++ V.live) := hperm.trans ((h.perm.append_left bufs).trans (by
    rw [← List.append_assoc]; exact List.perm_append_comm.append_right _))
  refine ⟨hp, fun b hb => ?_, (List.nodup_append.1 (hp.nodup_iff.1 (canon_nodup hA'.1.2.2.1))).1,
    ⟨g'.list.hi, ⟨g', hA', by simp, le_refl _⟩, by omega⟩, h.charged⟩
  rcases List.mem_append.1 hb with hb | hb
  · exact h.fresh b hb
  · refine ⟨fun hl => hnew b hb (h.perm.symm.subset (List.mem_append_right _ hl)), ?_⟩
    have := hA'.1.2.2.1.block b (hperm.symm.subset (List.mem_append_left _ hb))
    rw [hA'.1.1, hA'.1.2.1] at this
    unfold InHeapB; simp only [Hole.stop] at this; omega

/-- **The heap at a cut after a call** that returns no new block. -/
theorem heapAt_err {M M' : MachineState} {lv lv' own : List Hole} {j j' oc τ D : Nat} {g' : LHeap}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hτ : HeapPre V.env.alloc lv [] τ M)
    (hb : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc)
    (hA' : AllocAt V.env.alloc M' g' lv') (hr : PostRel lv [] τ D lv') (hperm : lv'.Perm lv)
    (hsp : Cut.spentTo V.bc V.pi V.pf j' = Cut.spentTo V.bc V.pi V.pf j + D) :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' M' own j' oc := by
  simpa using heapAt_call (bufs := []) h hτ hb hA' hr (by simpa using hperm) (by simp) hsp

/-- The entry's blocks are among a cut's. -/
theorem heapAt_sub {M : MachineState} {lv own : List Hole} {j oc : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) : ∀ b ∈ V.live, b ∈ lv :=
  fun _ hb => h.perm.symm.subset (List.mem_append_right _ hb)

/-- **A frame word outside a callee's `out` is outside its write set.** -/
theorem Ok.mw_frame (hO : Ok V L need) {lv own : List Hole} {out : Word → Prop} {y : Word}
    (h1 : V.sp.toNat ≤ y.toNat) (h3 : ¬ out y) : ¬ MayWriteH V.env.stackLimit V.env.alloc lv own V.sp out y := by
  have hly := V.env.layout
  have hst := V.env.stat_le_stack
  have hfrn := hO.frn
  rintro (h | h | h | ⟨-, h5, -⟩)
  · omega
  · exact h3 h
  · omega
  · omega

/-- **A word of a block a cut holds is outside a callee's write set**, its `out` in the frame. -/
theorem Ok.mw_blk (hO : Ok V L need) {M : MachineState} {lv own : List Hole} {j oc : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) {out : Word → Prop}
    (hout : ∀ a, out a → V.sp.toNat ≤ a.toNat) {y : Word} (hy : Rv64mc.ProofF.Layout.InBlocks own y) :
    ¬ MayWriteH V.env.stackLimit V.env.alloc lv [] V.sp out y := by
  obtain ⟨b, hb, hm⟩ := hy
  have hi := (h.fresh b hb).2
  unfold InHeapB at hi
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hfrn := hO.frn
  simp only [Hole.Mem, Hole.stop] at hm
  rintro (h1 | h1 | h1 | ⟨-, -, h3⟩)
  · omega
  · have := hout y h1; omega
  · omega
  · exact h3 ⟨b, h.perm.symm.subset (List.mem_append_left _ hb), by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The frame at a cut after a heap-using call** entered with `walk`'s `sp`, its `out` in the frame below the
saves, the entry's blocks among those it protects. -/
theorem Ok.fr_call (hO : Ok V L need) {regs regs' : Reg → Word} {M M' : MachineState} {lv : List Hole}
    {out : Word → Prop} (h : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ regs M)
    (hc : FrameW (MayWriteH V.env.stackLimit V.env.alloc lv [] V.sp out) M M')
    (hout : ∀ a, out a → V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8) (hsub : ∀ b ∈ V.live, b ∈ lv)
    (h2 : regs' .x2 = V.sp) (hst : V.env.Static M') (hcd : M'.code = M.code) :
    Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ regs' M' := by
  have hfrn := hO.frn
  have hf := hO.hw_call h.frame hc (by omega) (fun a ha => ⟨by have := (hout a ha).1; omega,
    by have := (hout a ha).2; omega⟩) fun b hb => ⟨hsub b hb, by simp⟩
  exact ⟨h.pre, h2.trans hO.sp_eq.symm, hf, hst, hcd.trans h.code,
    hO.saved_call hc (le_refl _) (fun a ha => (hout a ha).2) h.saved, hO.bytecode_of hf⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.Ok.frame_stk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.frame_stk

/-- info: 'Rv64mc.ProofF.Walk.Ok.saved_stk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.saved_stk

/-- info: 'Rv64mc.ProofF.Walk.heapAt_stk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_stk

/-- info: 'Rv64mc.ProofF.Walk.bk_stk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.bk_stk

/-- info: 'Rv64mc.ProofF.Walk.heapAt_bnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_bnd

/-- info: 'Rv64mc.ProofF.Walk.Ok.fr_stk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.fr_stk

/-- info: 'Rv64mc.ProofF.Walk.Ok.tr_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.tr_keep

/-- info: 'Rv64mc.ProofF.Walk.Ok.words_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.words_keep

/-- info: 'Rv64mc.ProofF.Walk.Ok.out_keep2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.out_keep2

/-- info: 'Rv64mc.ProofF.Walk.Ok.out_keep3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.out_keep3

/-- info: 'Rv64mc.ProofF.Walk.heapAt_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_lt_top

/-- info: 'Rv64mc.ProofF.Walk.heapAt_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_call

/-- info: 'Rv64mc.ProofF.Walk.heapAt_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_err

/-- info: 'Rv64mc.ProofF.Walk.heapAt_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapAt_sub

/-- info: 'Rv64mc.ProofF.Walk.Ok.mw_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.mw_frame

/-- info: 'Rv64mc.ProofF.Walk.Ok.mw_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.mw_blk

/-- info: 'Rv64mc.ProofF.Walk.Ok.fr_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.fr_call

end Rv64mc.ProofF.Walk
