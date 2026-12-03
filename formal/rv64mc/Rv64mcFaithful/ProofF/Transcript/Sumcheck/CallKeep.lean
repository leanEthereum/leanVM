/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.CallKeep

  **What a call that writes only its stack and the transcript keeps** (`grind_check`, `duplex`, `poly_eval`): the
  write set `WT` (the callee's stack below `sp`, the transcript's 360 bytes) misses the frame's words, the
  allocator's state, and every block in use that is not one of the entry's (the point's, the polynomial's): the
  transcript is outside the heap or inside one of the entry's blocks (`Cx.uT`).

  ## Main definitions

  * `WT`: a transcript method's write set at `sp`

  ## Main results

  * `wT_wrT`, `wT_s`, `slot_wT`, `keepA_wT`, `blk_wT`
  * `Loop.callT`, `HpP.callT`, `Hp.callT`, `Poly.callT`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Frame

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.ProofF.Runtime.FromElemOpt (keepA_of_unw Unwritten)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-- **A transcript method's write set** at `sp`: its stack, and the transcript's 360 bytes. -/
def WT (X : Ctx) (y : Word) : Prop :=
  (X.env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < X.sp.toNat) ∨
    ((X.regs .x11).toNat ≤ y.toNat ∧ y.toNat < (X.regs .x11).toNat + 360)

theorem wT_wrT (O : X.Ok need) {r : Reg → Word} {M : MachineState} (F : Fr X r M) {y : Word} (h : WT X y) :
    WrT X y := by
  rcases h with ⟨h1, h2⟩ | h
  · have := O.sp_toNat
    exact .inl (HeapW.stack h1 (by rw [F.2.1]; omega))
  · exact .inr h

theorem wT_s (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {y : Word} (h : WT X y) :
    y.toNat < X.top.toNat - 0x68 ∨ X.top.toNat ≤ y.toNat := by
  have := O.sp_toNat; have := O.room'; have := C.ast
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem slot_wT (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {o : Nat} (ho : o < 0x150) :
    ¬ WT X (X.at_ o) := by
  have := O.at_toNat ho; have := O.sp_toNat; have := O.room'; have := C.ast
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega

/-- `WT` keeps the allocator's state: its stack is outside the heap, the transcript off the free holes. -/
theorem keepA_wT (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {g : LHeap} {lv : List Hole}
    (hg : GhostOk X.env.alloc g lv) (hl : ∀ b ∈ X.live, b ∈ lv) {y : Word} (h : WT X y) : Auto.KeepA X.env g y := by
  rcases h with ⟨h1, h2⟩ | h
  · obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
    exact Auto.keepA_out hg (by omega)
  · exact keepA_of_unw hg hl (C.uT y h.1 h.2)

/-- **A byte of a block in use not among the entry's is free at the entry**, so neither stack nor transcript. -/
theorem heapW_of_mem {env : EnvH} {live lv : List Hole} {g : LHeap} (hg : GhostOk env.alloc g lv)
    {b : Hole} (hb : b ∈ lv) (hbl : b ∉ live) (hl : ∀ c ∈ live, c ∈ lv)
    {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word} {m : MachineState} {y : Word}
    (h1 : b.addr ≤ y.toNat) (h2 : y.toNat < b.addr + b.size) : HeapW env live [] Out regs m y := by
  have hk := hg.2.2.1.block b hb
  rw [hg.1, hg.2.1] at hk
  simp only [Hole.stop] at hk
  exact HeapW.free (by omega) (by omega) fun c hc hm => hbl (by
    have := hg.2.2.1.eq_of_mem (List.mem_append_right _ (hl c hc)) (List.mem_append_right _ hb) hm
      (by simp only [Hole.Mem, Hole.stop]; omega)
    exact this ▸ hc)

theorem blk_wT (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {g : LHeap} {lv : List Hole}
    (hg : GhostOk X.env.alloc g lv) (hl : ∀ b ∈ X.live, b ∈ lv) {b : Hole} (hb : b ∈ lv) (hbl : b ∉ X.live)
    {y : Word} (h1 : b.addr ≤ y.toNat) (h2 : y.toNat < b.addr + b.size) : ¬ WT X y := by
  have hW := heapW_of_mem hg hb hbl hl (Out := fun _ _ _ => False) (regs := X.regs) (m := X.m) h1 h2
  rintro (⟨h3, h4⟩ | h)
  · have hk := hg.2.2.1.block b hb
    rw [hg.1, hg.2.1] at hk
    simp only [Hole.stop] at hk
    obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
    omega
  · exact C.uT y h.1 h.2 hW

/-! ## The cuts' parts through such a call -/

section
variable (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {M M' : MachineState}
  (hf : FrameW (WT X) M M')
include O C hf

theorem slot_callT {o : Nat} (ho : o < 0x150) : M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
  hf _ (slot_wT O C ho)

theorem allocAt_callT {g : LHeap} {lv : List Hole} (hA : AllocAt X.env.alloc M g lv) (hl : ∀ b ∈ X.live, b ∈ lv) :
    AllocAt X.env.alloc M' g lv :=
  Auto.allocAt_frame hA hf fun _ h => keepA_wT O C hA.1 hl h

theorem blk_callT {g : LHeap} {lv : List Hole} (hA : AllocAt X.env.alloc M g lv) (hl : ∀ b ∈ X.live, b ∈ lv)
    {b : Hole} (hb : b ∈ lv) (hbl : b ∉ X.live) {y : Word} (h1 : b.addr ≤ y.toNat) (h2 : y.toNat < b.addr + b.size) :
    M'.getMem y = M.getMem y :=
  hf _ (blk_wT O C hA.1 hl hb hbl h1 h2)

theorem Hp.callT {Q : Word} (h : Hp X Q M) : Hp X Q M' := by
  obtain ⟨g, hA, hhi⟩ := h
  exact ⟨g, allocAt_callT O C hf hA fun b hb => List.mem_cons_of_mem _ hb, hhi⟩

theorem HpP.callT {Q : Word} {bp : List Hole} (h : HpP X Q bp M) : HpP X Q bp M' := by
  obtain ⟨g, hA, hfr, hst⟩ := h
  exact ⟨g, allocAt_callT O C hf hA fun b hb => List.mem_append_right _ (List.mem_cons_of_mem _ hb), hfr, hst⟩

theorem Poly.callT {Q : Word} {bp : List Hole} (hH : HpP X Q bp M) {poly : List E} (h : Poly X poly bp M) :
    Poly X poly bp M' := by
  obtain ⟨g, hA, hfr, -⟩ := hH
  have hl : ∀ b ∈ X.live, b ∈ bp ++ X.pb Q :: X.live := fun b hb =>
    List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  refine EVecAtH.keep h hf ?_ fun b hb x h1 h2 => blk_wT O C hA.1 hl (List.mem_append_left _ hb)
    (fun h => hfr b hb (List.mem_cons_of_mem _ h)) h1 h2
  have e : ∀ o, o < 24 → X.at_ 0xa0 + BitVec.ofNat 64 o = X.at_ (0xa0 + o) := fun o ho => by
    unfold Ctx.at_; rw [BitVec.add_assoc, BitVec.ofNat_add]
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]
  rw [e _ (by decide), e _ (by decide), e _ (by decide)]
  exact ⟨slot_wT O C (by decide), slot_wT O C (by decide), slot_wT O C (by decide)⟩

theorem Pt.callT {k : Nat} {pt : List E} {Q : Word} {g : LHeap} {lv : List Hole} (hA : AllocAt X.env.alloc M g lv)
    (hl : ∀ b ∈ X.live, b ∈ lv) (hQ : X.pb Q ∈ lv) (hk : k ≤ X.n) (h : Pt X k pt Q M) : Pt X k pt Q M' := by
  obtain ⟨h60, h90, h88, hlen, hel, hin, hnl⟩ := h
  refine ⟨(slot_callT O C hf (by decide)).trans h60, (slot_callT O C hf (by decide)).trans h90,
    (slot_callT O C hf (by decide)).trans h88, hlen, fun i hi => ?_, hin, hnl⟩
  have hbk := hA.1.2.2.1.block _ hQ
  rw [hA.1.1, hA.1.2.1] at hbk
  simp only [Ctx.pb, Hole.stop] at hbk
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hal := le_alignSize (GenF.Layouts.E.byteSize * X.n)
  simp only [GenF.Layouts.E.byteSize] at hal hbk
  have hx : (Q + BitVec.ofNat 64 (16 * i)).toNat = Q.toNat + 16 * i := toNat_add_ofNat (by omega)
  refine EAtH.keep (fun y h1 h2 => blk_callT O C hf hA hl hQ hnl ?_ ?_) (hel i hi) (by omega)
  · simp only [Ctx.pb]; omega
  · simp only [Ctx.pb, GenF.Layouts.E.byteSize]; omega

omit C in
theorem Eqs.callT {r : Reg → Word} {M₀ : MachineState} (F : Fr X r M₀) (hE : Eqs X M) : Eqs X M' := by
  have hx2 := F.2.1
  have := O.sp_toNat; have := O.room'
  obtain ⟨-, -, -, -, -, -, ⟨hR, -, hap⟩, -⟩ := F.1
  refine eqs_keep F.1 (fun y h1 h2 => hf y ?_) hE
  unfold Ctx.n at h2
  simp only [GenF.Layouts.OptionE.byteSize] at hR hap
  rw [hx2] at hR
  rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
  · rcases hR with h | ⟨-, h | h⟩ <;> omega
  · rcases hap with h | h
    · omega
    · unfold Rv64mc.Spec.Transcript.Apart at h; simp only [GenF.Layouts.Transcript.byteSize] at h; omega

theorem Fx.callT (h : Fx X M) : Fx X M' := by
  obtain ⟨h0, h8, h10, h18, h20, h28, h30, h38, h58, h68⟩ := h
  exact ⟨(slot_callT O C hf (by decide)).trans h0, (slot_callT O C hf (by decide)).trans h8,
    (slot_callT O C hf (by decide)).trans h10, (slot_callT O C hf (by decide)).trans h18,
    (slot_callT O C hf (by decide)).trans h20, (slot_callT O C hf (by decide)).trans h28,
    (slot_callT O C hf (by decide)).trans h30, (slot_callT O C hf (by decide)).trans h38,
    (slot_callT O C hf (by decide)).trans h58, (slot_callT O C hf (by decide)).trans h68⟩

theorem Loop.callT {k : Nat} {pt : List E} {c : E} {tk : Model.TState} {Q : Word} {r r' : Reg → Word}
    {g : LHeap} {lv : List Hole} (hA : AllocAt X.env.alloc M g lv) (hl : ∀ b ∈ X.live, b ∈ lv) (hQ : X.pb Q ∈ lv)
    (h : Loop X k pt c tk Q r M) (hst : X.env.Static M') (hc : M'.code = M.code) (hR : Rg X k r')
    (r2 : r' .x2 = X.sp) : Loop X k pt c tk Q r' M' := by
  obtain ⟨F, hE, hX, -, hk, hAc, hP⟩ := h
  exact ⟨Fr.keepT O F hf (fun _ h => wT_wrT O F h) (fun _ h => wT_s O C h) hst hc r2, Eqs.callT O hf F hE,
    Fx.callT O C hf hX, hR, hk, hAc, Pt.callT O C hf hA hl hQ (by omega) hP⟩

/-- **A round's cut through such a call**: the loop's words, the heap with the polynomial, the polynomial. -/
theorem cut_callT {k : Nat} {pt : List E} {c : E} {tk : Model.TState} {Q : Word} {bp : List Hole} {poly : List E}
    {r r' : Reg → Word} (hLp : Loop X k pt c tk Q r M) (hH : HpP X Q bp M) (hPo : Poly X poly bp M)
    (hst : X.env.Static M') (hc : M'.code = M.code) (hR : Rg X k r') (r2 : r' .x2 = X.sp) :
    Loop X k pt c tk Q r' M' ∧ HpP X Q bp M' ∧ Poly X poly bp M' := by
  obtain ⟨g, hA, -, -⟩ := id hH
  exact ⟨Loop.callT O C hf hA (fun b hb => List.mem_append_right _ (List.mem_cons_of_mem _ hb))
    (List.mem_append_right _ (List.mem_cons_self ..)) hLp hst hc hR r2, HpP.callT O C hf hH, Poly.callT O C hf hH hPo⟩

end

/-- **A callee's frame at `sp`** whose region is the transcript's (`grind_check`'s form) is within `WT`. -/
theorem frame_wT (O : X.Ok need) {M m1 : MachineState} {a1 : Word} (ha1 : a1 = X.regs .x11) {n : Nat} (hn : n ≤ 360)
    (h : ∀ a, ¬ StackW X.env (X.top + 0xfffffffffffffeb0#64)
      (fun a => a1.toNat ≤ a.toNat ∧ a.toNat < a1.toNat + n) a → m1.getMem a = M.getMem a) :
    FrameW (WT X) M m1 := fun a ha => h a fun hw => ha (by
  subst ha1
  have := O.sp_toNat
  rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, by unfold Ctx.sp at this ⊢; omega⟩
  · exact .inr ⟨h1, by omega⟩)

end Rv64mc.ProofF.Transcript.Sumcheck
