/-
  Rv64mcFaithful.ProofF.Walk.POkCommon

  **What the `Ok` return's parts share** (labels 1197 to 1264): the `Summary` in the result's slot kept by a step
  that keeps every word at or above `sp` and its blocks (`pok_sum`), and the stages of the path. `StageOk` is a stage:
  the frame, the summary written (`SumOk`), the allocator's slots, a predicate `F` of memory (the buffers still to
  free) and the heap at the cut holding the summary's blocks `bS` and the buffers' `bs`. A free or a drop moves from
  one stage to the next (`pokS_free`, `pokS_drop`). The buffers left at each stage are `QOk` (from label 1209),
  `FmOk` (1221), `TotOk` (1224), `HvOk` (1236), `LayOk` (1249) and `AnnOk` (1252), each the next with one more
  buffer, kept by a step that keeps the frame and their blocks (`qOk_move` to `annOk_move`).

  ## Main definitions

  * `SumOk`, `StageOk`, `AnnOk`, `LayOk`, `HvOk`, `TotOk`, `FmOk`, `QOk`
  * the stages' heads `pokK522`, `pokK1252`, `pokK1249`, `pokK1236`, `pokK1224`, `pokK1221`, `pokK1209`

  ## Main results

  * `pok_sum`, `pok_after`, `pok_slot`
  * `pokS_step`, `pokS_regs`, `pokS_mono`, `pokS_free`, `pokS_drop`
  * `annOk_move`, `layOk_move`, `hvOk_move`, `totOk_move`, `fmOk_move`, `qOk_move`
-/

import Rv64mcFaithful.ProofF.Walk.PECommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK layout_move evec_move formVecs_move)
open Rv64mc.ProofF.Layout (addN InBlocks)

variable {V : Ent} {L : Link} {need : Nat}

/-! ## The summary -/

/-- **The summary written**: `verifyExecutionRust`'s `some s`, `walkFail` not holding, `s` in the result's slot
owning `bS`. -/
def SumOk (V : Ent) (bS : List Hole) (M : MachineState) : Prop :=
  ∃ s, Model.verifyExecutionRust V.bc V.pi V.pf = some s ∧ ¬ walkFail V.bc V.pi V.pf ∧
    SummaryAtH M (V.R0 .x10) s bS

/-- **The summary kept** by a step that keeps every word at or above `sp` and its blocks. -/
theorem pok_sum (hO : Ok V L need) {M M' : MachineState} {s : Model.SummaryRust} {bS : List Hole}
    (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) (hb : BK M M' bS)
    (h : SummaryAtH M (V.R0 .x10) s bS) : SummaryAtH M' (V.R0 .x10) s bS := by
  have hfrn := hO.frn
  have kk : ∀ o, o < 80 →
      M'.getMem (V.R0 .x10 + BitVec.ofNat 64 o) = M.getMem (V.R0 .x10 + BitVec.ofNat 64 o) := fun o ho => by
    obtain ⟨e, ht, -⟩ := hO.out_toNat ho
    exact hk _ (by rw [e]; omega)
  have k0 : M'.getMem (V.R0 .x10) = M.getMem (V.R0 .x10) := by
    have := (hO.out_toNat (o := 0) (by decide)).2.1
    exact hk _ (by omega)
  have hh : ∀ c, c + 24 ≤ 80 → ∀ o ∈ [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len],
      M'.getMem (V.R0 .x10 + BitVec.ofNat 64 c + BitVec.ofNat 64 o) =
        M.getMem (V.R0 .x10 + BitVec.ofNat 64 c + BitVec.ofNat 64 o) := fun c hc o ho => by
    rw [addN]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    exact kk _ (by rcases ho with rfl | rfl | rfl <;> simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] <;> omega)
  obtain ⟨htag, b1, b2, hu, he, h48, h56, h64, h72, rfl⟩ := h
  refine ⟨by rw [k0]; exact htag, b1, b2, PVecAtH.move hu (hh _ (by decide)) (fun x v _ hk' he' => ?_)
    (BK.left hb).stop, EVecAtH.move he (hh _ (by decide)) (BK.right hb).stop, by rw [kk _ (by decide)]; exact h48,
    by rw [kk _ (by decide)]; exact h56, by rw [kk _ (by decide)]; exact h64, by rw [kk _ (by decide)]; exact h72,
    rfl⟩
  show M'.getMem x = v
  rw [hk' x (le_refl _) (by simp only [GenF.Layouts.K.byteSize]; omega)]
  exact he'

/-- **After a step within `StepW`**: `Fr` at any register file with `walk`'s `sp`, every word at or above `sp`
kept, every word of the blocks the cut still holds kept. -/
theorem pok_after (hO : Ok V L need) {lv' own : List Hole} {r : Reg → Word} {M M2 : MachineState} {j oc : Nat}
    (hfr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M)
    (hf : FrameW (StepW V.env lv' V.sp) M M2)
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' M2 own j oc) (hS : V.env.Static M2)
    (hc : M2.code = M.code) :
    (∀ r' : Reg → Word, r' .x2 = V.sp → Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M2) ∧
      (∀ y : Word, V.sp.toNat ≤ y.toNat → M2.getMem y = M.getMem y) ∧ BK M M2 own :=
  ⟨fun _ h2 => hO.fr_ws (out := fun _ => False) (fun _ ha => ha.elim) hfr hf (heapAt_sub hh) h2 hS hc,
    fun y h1 => hf y (hO.mw_frame (lv := lv') (own := []) (out := fun _ => False) h1 id),
    fun y hy => hf y (hO.mw_blk hh (fun _ ha => ha.elim) hy)⟩

/-! ## The stages -/

/-- **A stage of the `Ok` return**: the frame, the summary written, the allocator's slots, the buffers still to
free (`F`), the heap at the cut holding the summary's blocks `bS` and the buffers' `bs`. -/
structure StageOk (V : Ent) (bS bs : List Hole) (F : MachineState → Prop) (lv : List Hole) (r : Reg → Word)
    (M : MachineState) : Prop where
  fr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M
  sum : SumOk V bS M
  alloc : M.getMem (Cut.sl V.R0 0xe8) = Cut.allocW V.env ∧ M.getMem (Cut.sl V.R0 0xf0) = Cut.allocW V.env + 8#64
  f : F M
  heap : ∃ j oc, Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (bS ++ bs) j oc

/-- **A stage after a step within `StepW`** to a heap at the cut holding `bS ++ bs`: the next stage, its buffers
`F'` holding where the frame and the blocks still held are kept. -/
theorem pokS_step (hO : Ok V L need) {bS bs bs' lv lv' : List Hole} {F F' : MachineState → Prop}
    {r r' : Reg → Word} {M M2 : MachineState} {j oc : Nat} (h : StageOk V bS bs' F lv r M)
    (hf : FrameW (StepW V.env lv' V.sp) M M2)
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' M2 (bS ++ bs) j oc) (hS : V.env.Static M2)
    (hc : M2.code = M.code)
    (hF : ∀ M' : MachineState, (∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) → BK M M' bs →
      F' M')
    (r2 : r' .x2 = V.sp) : StageOk V bS bs F' lv' r' M2 := by
  obtain ⟨f1, hk, hb⟩ := pok_after hO h.fr hf hh hS hc
  obtain ⟨s, hs, hw, hsum⟩ := h.sum
  exact ⟨f1 r' r2, ⟨s, hs, hw, pok_sum hO hk (BK.left hb) hsum⟩,
    ⟨(pe_sl hO hk (by decide)).trans h.alloc.1, (pe_sl hO hk (by decide)).trans h.alloc.2⟩, hF _ hk (BK.right hb),
    j, oc, hh⟩

/-- **A stage at another register file** with `walk`'s `sp`. -/
theorem pokS_regs (hO : Ok V L need) {bS bs lv : List Hole} {F : MachineState → Prop} {r r' : Reg → Word}
    {M : MachineState} (h : StageOk V bS bs F lv r M) (r2 : r' .x2 = V.sp) : StageOk V bS bs F lv r' M :=
  ⟨{ h.fr with sp := r2.trans hO.sp_eq.symm }, h.sum, h.alloc, h.f, h.heap⟩

/-- **A stage with fewer blocks or weaker buffers.** -/
theorem pokS_mono {bS bs bs' lv : List Hole} {F F' : MachineState → Prop} {r : Reg → Word} {M : MachineState}
    (h : StageOk V bS bs F lv r M) (hb : bs.Perm bs') (hF : F M → F' M) : StageOk V bS bs' F' lv r M :=
  ⟨h.fr, h.sum, h.alloc, hF h.f, by
    obtain ⟨j, oc, hh⟩ := h.heap
    exact ⟨j, oc, heapAt_perm6 hh (hb.append_left _)⟩⟩

/-- **A stage after a `deallocate` of a buffer's block `b`** (and the `used` update): the next stage. -/
theorem pokS_free (hO : Ok V L need) {bS bs bs' lv : List Hole} {F F' : MachineState → Prop}
    {b : Hole} {r regs r1 r' : Reg → Word} {M m1 : MachineState} {j oc τ : Nat} {g : LHeap}
    (h : StageOk V bS bs' F lv r M)
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (bS ++ bs') j oc)
    (hbs : bs'.Perm (bs ++ [b])) (hA : AllocAt V.env.alloc M g lv) (hτ : g.list.hi ≤ τ)
    (hbu : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc)
    (h2 : regs .x2 = V.sp) (h10 : regs .x10 = 0xa0002010#64) (h11 : (regs .x11).toNat = b.addr)
    (h13 : alignSize (regs .x13).toNat = b.size)
    (hf : FrameW (Alloc.Hyps.DeallocW V.env g.list regs M) M m1)
    (hpost : Alloc.Hyps.DeallocPost g.list regs M r1 m1) (hS : V.env.Static m1) (hc : m1.code = M.code)
    (hF : ∀ M' : MachineState, (∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) → BK M M' bs →
      F' M')
    (r2 : r' .x2 = V.sp) :
    ∃ lv', StageOk V bS bs F' lv' r' (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
  have hae := hO.fx.ctx.hae
  have hp : (bS ++ bs').Perm ((bS ++ bs) ++ [b]) :=
    pe_perm fun a => by have := hbs.count_eq a; simp only [List.count_append] at this ⊢; omega
  have hh' := heapAt_perm6 hh hp
  have hbl : b ∈ lv := pe_mem hh' (List.mem_append_right _ (List.mem_singleton_self b))
  obtain ⟨l', hdl, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hae) hA hbl
    (by rw [h10, hae]; rfl) h11 h13 hf hpost (a := 2684362760#64) (by rw [hae]; rfl) rfl
  rw [h2] at hF4
  have hst : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
    have hlay := V.env.layout
    have hok := V.env.alloc_ok
    unfold AllocEnv.Ok at hok
    rw [hae] at hlay hok
    simp only [AllocEnv.image] at hlay hok
    refine V.env.static_setMem hS ?_
    show 2684362760 < _ ∨ _ ≤ 2684362760
    omega
  exact ⟨_, pokS_step hO h hF4 (heapAt_free6 hh' hA hτ hbu hdl hA4) hst (by rw [MachineState.code_setMem, hc]) hF
    r2⟩

/-- **A stage after a drop of a buffer whose blocks `B` are a permutation of `bv`**: the next stage. -/
theorem pokS_drop (hO : Ok V L need) {bS bs bs' bv B lv live' : List Hole} {F F' : MachineState → Prop}
    {r rr r' : Reg → Word} {M m1 : MachineState} {j oc τ : Nat} {g g' : LHeap}
    (h : StageOk V bS bs' F lv r M)
    (hh : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (bS ++ bs') j oc)
    (hbs : bs'.Perm (bs ++ bv)) (hB : B.Perm bv) (hA : AllocAt V.env.alloc M g lv) (hτ : g.list.hi ≤ τ)
    (hbu : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf j + oc) (hrr : rr .x2 = V.sp)
    (hf : ∀ a, ¬ HeapW V.env lv B (fun _ _ _ => False) rr M a → m1.getMem a = M.getMem a)
    (hA1 : AllocAt V.env.alloc m1 g' live') (hrel : PostRel lv B τ 0 live')
    (hD : Drop.VecVecForm.DropPost lv B live') (hS : V.env.Static m1) (hc : m1.code = M.code)
    (hF : ∀ M' : MachineState, (∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y) → BK M M' bs →
      F' M')
    (r2 : r' .x2 = V.sp) :
    ∃ lv', StageOk V bS bs F' lv' r' m1 := by
  have hp : (bS ++ bs').Perm ((bS ++ bs) ++ bv) :=
    pe_perm fun a => by have := hbs.count_eq a; simp only [List.count_append] at this ⊢; omega
  have hh' := heapAt_perm6 hh hp
  have hF1 : FrameW (StepW V.env live' V.sp) M m1 := fun a ha => hf a fun hw => ha (by
    rw [← hrr]
    rcases hw with h | h | h | ⟨h1, h2, hpr⟩
    · exact .inl h
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · refine .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => hpr ⟨b, ?_, fun hbB => hD.2 b hbB hb, hm⟩⟩))
      rw [hD.1] at hb
      exact List.diff_subset _ _ hb)
  have hg : g'.list.hi ≤ τ := by
    have := post_hi hA.1 hτ hA1.1 hrel V.env.alloc_ok.2.1
    omega
  have hperm : live'.Perm ((bS ++ bs) ++ V.live) := by
    rw [hD.1, List.Perm.diff_left lv hB]
    refine (hh'.perm.diff_right bv).trans ?_
    refine (List.Perm.diff_right bv (l₁ := (bS ++ bs) ++ bv ++ V.live) (l₂ := bv ++ ((bS ++ bs) ++ V.live))
      (pe_perm fun a => by simp only [List.count_append]; omega)).trans ?_
    rw [pe_diff_app]
  have hh1 : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ live' m1 (bS ++ bs) j oc :=
    ⟨hperm, fun b hb => hh'.fresh b (List.mem_append_left _ hb),
      hh'.nodup.sublist (List.sublist_append_left _ _), ⟨τ, ⟨g', hA1, by simp, hg⟩, hbu⟩, hh'.charged⟩
  exact ⟨_, pokS_step hO h hF1 hh1 hS hc hF r2⟩

/-! ## The buffers left -/

/-- The announced buffer (pointer at `0x50`, capacity at `0x48`), freed at 1259. -/
def AnnOk (V : Ent) (bA : List Hole) (m : MachineState) : Prop :=
  Cut.AnnBuf (m.getMem (Cut.sl V.R0 0x50)) (m.getMem (Cut.sl V.R0 0x48)) bA

/-- The layout at `0x4f0`, dropped at 1251, and the announced buffer. -/
def LayOk (V : Ent) (bL bA : List Hole) (m : MachineState) : Prop :=
  (∃ l, Cut.LayAt V.R0 m l bL) ∧ AnnOk V bA m

/-- The halves' buffer (pointer at `0x58`, capacity at `0xa8`), freed at 1244, and `LayOk`. -/
def HvOk (V : Ent) (bH bL bA : List Hole) (m : MachineState) : Prop :=
  Cut.HalvesBuf (m.getMem (Cut.sl V.R0 0x58)) (m.getMem (Cut.sl V.R0 0xa8)) bH ∧ LayOk V bL bA m

/-- The totals at `0x2e0` (pointer's copy at `0x40`), freed at 1231, and `HvOk`. -/
def TotOk (V : Ent) (bT bH bL bA : List Hole) (m : MachineState) : Prop :=
  (∃ xs, EVecAtH m (Cut.sl V.R0 0x2e0) xs bT ∧ m.getMem (Cut.sl V.R0 0x40) = m.getMem (Cut.sl V.R0 0x2e8)) ∧
    HvOk V bH bL bA m

/-- The forms at `0x2c8`, dropped at 1223, and `TotOk`. -/
def FmOk (V : Ent) (bF bT bH bL bA : List Hole) (m : MachineState) : Prop :=
  (∃ fs, FormVecsAtH m (Cut.sl V.R0 0x2c8) fs bF) ∧ TotOk V bT bH bL bA m

/-- The bus point at `0x2b0` (pointer's copy at `0x60`), freed at 1216, and `FmOk`. -/
def QOk (V : Ent) (bQ bF bT bH bL bA : List Hole) (m : MachineState) : Prop :=
  (∃ xs, EVecAtH m (Cut.sl V.R0 0x2b0) xs bQ ∧ m.getMem (Cut.sl V.R0 0x60) = m.getMem (Cut.sl V.R0 0x2b8)) ∧
    FmOk V bF bT bH bL bA m

section Moves

variable {M M' : MachineState} (hO : Ok V L need)
  (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y)
include hO hk

theorem annOk_move {bA : List Hole} (h : AnnOk V bA M) : AnnOk V bA M' := by
  unfold AnnOk
  rw [pe_sl hO hk (by decide), pe_sl hO hk (by decide)]
  exact h

theorem layOk_move {bL bA : List Hole} (hb : BK M M' (bL ++ bA)) (h : LayOk V bL bA M) : LayOk V bL bA M' :=
  ⟨let ⟨l, hl⟩ := h.1; ⟨l, layout_move hl (pe_wk hO hk (by decide)) (BK.left hb)⟩, annOk_move hO hk h.2⟩

theorem hvOk_move {bH bL bA : List Hole} (hb : BK M M' (bH ++ (bL ++ bA))) (h : HvOk V bH bL bA M) :
    HvOk V bH bL bA M' := by
  refine ⟨?_, layOk_move hO hk (BK.right hb) h.2⟩
  rw [pe_sl hO hk (by decide), pe_sl hO hk (by decide)]
  exact h.1

theorem totOk_move {bT bH bL bA : List Hole} (hb : BK M M' (bT ++ (bH ++ (bL ++ bA))))
    (h : TotOk V bT bH bL bA M) : TotOk V bT bH bL bA M' := by
  obtain ⟨⟨xs, hx, hp⟩, hr⟩ := h
  refine ⟨⟨xs, evec_move hx (pe_wk hO hk (by decide)) (BK.left hb), ?_⟩, hvOk_move hO hk (BK.right hb) hr⟩
  rw [pe_sl hO hk (by decide), pe_sl hO hk (by decide)]
  exact hp

theorem fmOk_move {bF bT bH bL bA : List Hole} (hb : BK M M' (bF ++ (bT ++ (bH ++ (bL ++ bA)))))
    (h : FmOk V bF bT bH bL bA M) : FmOk V bF bT bH bL bA M' := by
  obtain ⟨⟨fs, hf⟩, hr⟩ := h
  exact ⟨⟨fs, formVecs_move hf (pe_wk hO hk (by decide)) (BK.left hb)⟩, totOk_move hO hk (BK.right hb) hr⟩

theorem qOk_move {bQ bF bT bH bL bA : List Hole} (hb : BK M M' (bQ ++ (bF ++ (bT ++ (bH ++ (bL ++ bA))))))
    (h : QOk V bQ bF bT bH bL bA M) : QOk V bQ bF bT bH bL bA M' := by
  obtain ⟨⟨xs, hx, hp⟩, hr⟩ := h
  refine ⟨⟨xs, evec_move hx (pe_wk hO hk (by decide)) (BK.left hb), ?_⟩, fmOk_move hO hk (BK.right hb) hr⟩
  rw [pe_sl hO hk (by decide), pe_sl hO hk (by decide)]
  exact hp

end Moves

/-- **A word at or above `sp` kept by `deallocate`** of a block in use, called with `walk`'s `sp`: the used update
that follows reads the allocator's slot at `sp + 0xe8` from the callee's memory. -/
theorem pok_slot (hO : Ok V L need) {g : LHeap} {lv : List Hole} {b : Hole} {regs r1 : Reg → Word}
    {M m1 : MachineState} (hA : AllocAt V.env.alloc M g lv) (hbl : b ∈ lv) (h2 : regs .x2 = V.sp)
    (h10 : regs .x10 = 0xa0002010#64) (h11 : (regs .x11).toNat = b.addr)
    (h13 : alignSize (regs .x13).toNat = b.size) (hf : FrameW (Alloc.Hyps.DeallocW V.env g.list regs M) M m1)
    (hpost : Alloc.Hyps.DeallocPost g.list regs M r1 m1) {y : Word} (hy : V.sp.toNat ≤ y.toNat) :
    m1.getMem y = M.getMem y := by
  have hae := hO.fx.ctx.hae
  obtain ⟨-, -, -, -, -, hF4⟩ := dealloc_site (offs_of_image hae) hA hbl
    (by rw [h10, hae]; rfl) h11 h13 hf hpost (a := 2684362760#64) (v := m1.getMem 2684362760#64 - r1 .x11)
    (by rw [hae]; rfl) rfl
  rw [h2] at hF4
  have hne : y ≠ 2684362760#64 := by
    rintro rfl
    have hfrn := hO.frn
    have hok := V.env.alloc_ok
    unfold AllocEnv.Ok at hok
    rw [hae] at hok
    simp only [AllocEnv.image] at hok
    simp only [BitVec.toNat_ofNat] at hy
    omega
  have := hF4 y (hO.mw_frame (lv := lv.erase b) (own := []) (out := fun _ => False) hy id)
  rwa [MachineState.getMem_setMem_ne hne] at this

/-! ## The stages' heads (`pc = 2 label`) -/

/-- Label 522 on the `Ok` path: nothing left to free. -/
def pokK522 (V : Ent) : Prop := ∀ bS, From V (fun lv r M => StageOk V bS [] (fun _ => True) lv r M) 1044

/-- Label 1252: the announced buffer left. -/
def pokK1252 (V : Ent) : Prop := ∀ bS bA, From V (fun lv r M => StageOk V bS bA (AnnOk V bA) lv r M) 2504

/-- Label 1249: the layout and the announced buffer left. -/
def pokK1249 (V : Ent) : Prop :=
  ∀ bS bL bA, From V (fun lv r M => StageOk V bS (bL ++ bA) (LayOk V bL bA) lv r M) 2498

/-- Label 1236: the halves, the layout and the announced buffer left. -/
def pokK1236 (V : Ent) : Prop :=
  ∀ bS bH bL bA, From V (fun lv r M => StageOk V bS (bH ++ (bL ++ bA)) (HvOk V bH bL bA) lv r M) 2472

/-- Label 1224: the totals and `HvOk`'s buffers left. -/
def pokK1224 (V : Ent) : Prop :=
  ∀ bS bT bH bL bA, From V (fun lv r M =>
    StageOk V bS (bT ++ (bH ++ (bL ++ bA))) (TotOk V bT bH bL bA) lv r M) 2448

/-- Label 1221: the forms and `TotOk`'s buffers left. -/
def pokK1221 (V : Ent) : Prop :=
  ∀ bS bF bT bH bL bA, From V (fun lv r M =>
    StageOk V bS (bF ++ (bT ++ (bH ++ (bL ++ bA)))) (FmOk V bF bT bH bL bA) lv r M) 2442

/-- Label 1209: the bus point and `FmOk`'s buffers left. -/
def pokK1209 (V : Ent) : Prop :=
  ∀ bS bQ bF bT bH bL bA, From V (fun lv r M =>
    StageOk V bS (bQ ++ (bF ++ (bT ++ (bH ++ (bL ++ bA))))) (QOk V bQ bF bT bH bL bA) lv r M) 2418

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.pok_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pok_sum

/-- info: 'Rv64mc.ProofF.Walk.pok_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pok_after

/-- info: 'Rv64mc.ProofF.Walk.pok_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pok_slot

/-- info: 'Rv64mc.ProofF.Walk.pokS_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pokS_step

/-- info: 'Rv64mc.ProofF.Walk.pokS_regs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pokS_regs

/-- info: 'Rv64mc.ProofF.Walk.pokS_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pokS_mono

/-- info: 'Rv64mc.ProofF.Walk.pokS_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pokS_free

/-- info: 'Rv64mc.ProofF.Walk.pokS_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pokS_drop

/-- info: 'Rv64mc.ProofF.Walk.annOk_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms annOk_move

/-- info: 'Rv64mc.ProofF.Walk.layOk_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layOk_move

/-- info: 'Rv64mc.ProofF.Walk.hvOk_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hvOk_move

/-- info: 'Rv64mc.ProofF.Walk.totOk_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms totOk_move

/-- info: 'Rv64mc.ProofF.Walk.fmOk_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fmOk_move

/-- info: 'Rv64mc.ProofF.Walk.qOk_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qOk_move

end Rv64mc.ProofF.Walk
