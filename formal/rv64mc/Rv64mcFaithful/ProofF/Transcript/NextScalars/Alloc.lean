/-
  Rv64mcFaithful.ProofF.Transcript.NextScalars.Alloc

  `next_scalars`' allocation (labels 50 to 76): from the cut `Fst`, the inlined `GlobalAlloc::alloc` of the buffer of
  four scalars (`allocate_first_fit` into `sp + 32` through its site contract `AffSpecT.site`, `halt` on `Err`,
  where there is no `Room` for the read's peak, `used` raised), the first scalar's limbs at the block, the header
  (capacity `4`, the pointer, length `1`) on the stack; for `count = 1` the `Ok` header (`ok_exit`), else the loop's
  head `Hd` at `j = 1`. The run writes its frame, the allocator's static and the new block only, all in the entry's
  write set, so the transcript, the `Proof`, the blocks in use and the saves stay (`post_mem`).

  ## Main definitions

  * `allocMem`: the memory at label 72

  ## Main results

  * `noRoom`: the `Err` branch's stop
  * `post_mem`: what the memory at label 72 holds
  * `alloc_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.NextScalars.Entry

namespace Rv64mc.ProofF.Transcript.NextScalars

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr)
open Rv64mc.GenF.Verifier.Transcript.Transcript.NextScalars (Link tmpl)
open Rv64mc.ProofF.Runtime.FromElemOpt (heapW_of_blk)

/-- **No `Room` for the read's peak** where the allocator has no block of `64` bytes: the first buffer's charge is
the peak's first term (`collectP_mono`). -/
theorem noRoom {ae : AllocEnv} {g : LHeap} {live : List Hole} {τ n : Nat} (hg : GhostOk ae g live)
    (hτ : g.list.hi ≤ τ) (hn : galloc g 64 8 = none) (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    ¬ Room ae τ (collectP n) := fun hr => by
  refine galloc_none_not_room hg hτ ⟨1, rfl⟩ hn ?_
  have := collectP_mono h1 hlt
  rw [collectP_one] at this
  unfold Room at hr ⊢
  omega

/-- **The stores from label 67 to 71** over `M1`: the first scalar's limbs at `Qw`, the header's capacity `4`,
pointer `Qw` and length `1` at `sp + 8`, `sp + 16`, `sp + 24`. -/
abbrev stMem (M1 : MachineState) (Qw top : Word) (v : E) : MachineState :=
  ((((M1.setMem Qw (Model.limbs v).1).setMem (Qw + 8#64) (Model.limbs v).2).setMem
    (top + 18446744073709551464#64) 4#64).setMem (top + 18446744073709551472#64) Qw).setMem
    (top + 18446744073709551480#64) 1#64

/-- **The memory at label 72**: `used` raised at `A` by the slot's size word, then `stMem` at the slot's pointer. -/
abbrev allocMem (m1 : MachineState) (A top : Word) (v : E) : MachineState :=
  stMem (m1.setMem A (m1.getMem A + m1.getMem (top + 18446744073709551504#64)))
    (m1.getMem (top + 18446744073709551488#64)) top v

/-- **What the memory at label 72 holds**, from `Fst`'s memory `M`, the allocation's frame and `AllocNew`: the saves,
the transcript and its `Proof` kept, the buffer of the first scalar, the frame, the header's capacity and pointer. -/
theorem post_mem {env : EnvH} {live bs : List Hole} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (h2 : regs .x2 = top) {g : LHeap} {τ : Nat} (hτ : g.list.hi ≤ τ) {A : Word}
    (hAd : A.toNat = env.alloc.heap) {t1 : Model.TState} {v : E} {ret : Word} {M m1 : MachineState}
    (hS : Saves ret top regs M) (hT : TranscriptAtH env M (regs .x11) t1 bs)
    (h328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64)) (hFr : Frame env live top regs m M)
    (hf : ∀ a, ¬ (StepW env live (top + 18446744073709551456#64) a ∨ a = top + 18446744073709551488#64 ∨
      a = top + 18446744073709551488#64 + 8 ∨ a = top + 18446744073709551488#64 + 16) → m1.getMem a = M.getMem a)
    (hcd : m1.code = M.code) {q : Nat} {g' : LHeap}
    (hD : AllocNew env g live g.list.hi 64 8 q g'
      (m1.setMem A (m1.getMem A + m1.getMem (top + 18446744073709551504#64))))
    (hq : (m1.getMem (top + 18446744073709551488#64)).toNat = q) :
    Saves ret top regs (allocMem m1 A top v) ∧ TranscriptAtH env (allocMem m1 A top v) (regs .x11) t1 bs ∧
      (allocMem m1 A top v).getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧
      Buf env live τ 1 g' (m1.getMem (top + 18446744073709551488#64)) [v] (allocMem m1 A top v) ∧
      Frame env live top regs m (allocMem m1 A top v) ∧
      (allocMem m1 A top v).getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 (collectCap 1) ∧
      (allocMem m1 A top v).getMem (top + 18446744073709551472#64) = m1.getMem (top + 18446744073709551488#64) := by
  have hwf := C.win.winFacts
  unfold WinFacts at hwf
  have hroom := C.room
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env C.win
  have hss := (env.alloc_fields.2.2.1 env.alloc.firstNextOff (by simp)).2
  have hly := env.layout
  have hao := env.alloc_ok.2.2.2.2
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hal := le_alignSize 64
  have hlo := hD.lo
  have hhi := hD.hi
  have h8 := hD.al8
  have hA1 := hD.mem
  dsimp only [allocMem]
  generalize m1.getMem A + m1.getMem (top + 18446744073709551504#64) = u at hA1 ⊢
  generalize hQ : m1.getMem (top + 18446744073709551488#64) = Qw at hq ⊢
  have e152 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  have e144 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have e120 : (top + 18446744073709551488#64 + 8).toNat = top.toNat - 120 := by
    rw [BitVec.toNat_add, e128]; simp; omega
  have e112 : (top + 18446744073709551488#64 + 16).toNat = top.toNat - 112 := by
    rw [BitVec.toNat_add, e128]; simp; omega
  have eQ8 : (Qw + 8#64).toNat = q + 8 := by rw [toNat_add_lt (by omega), hq]
  -- every word outside the stores and the call's write set is `M`'s
  have hK : ∀ y : Word, (y.toNat < top.toNat - 152 ∨ top.toNat - 104 ≤ y.toNat) →
      ¬ (q ≤ y.toNat ∧ y.toNat < q + alignSize 64) → y.toNat ≠ env.alloc.heap →
      ¬ StepW env live (top + 18446744073709551456#64) y →
      (stMem (m1.setMem A u) Qw top v).getMem y = M.getMem y := fun y hy hb ha hs => by
    dsimp only [stMem]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    refine hf y ?_
    rintro (h | rfl | rfl | rfl)
    · exact hs h
    · omega
    · omega
    · omega
  -- the entry's write set covers the run's
  have hFW : FrameW (HeapW env live [] (fun _ _ _ => False) regs m) M (stMem (m1.setMem A u) Qw top v) :=
      fun y hy => by
    have hy1 : ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat) := fun h =>
      hy (HeapW.stack h.1 (by rw [h2]; exact h.2))
    have hy3 : ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) := fun h =>
      hy (HeapW.static h.1 h.2)
    refine hK y (by omega) (fun h => hy (heapW_of_blk hA1.1 h.1 h.2)) (by omega) fun h => hy ?_
    exact h.heapW (fun b hb _ => hb) (by rw [h2, e160]; omega)
  have hcode : (stMem (m1.setMem A u) Qw top v).code = m.code := by
    simp only [stMem, MachineState.code_setMem, hcd, hFr.2.2.2]
  refine ⟨saves_keep hS fun c hc => ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, fun k hk => ?_⟩, ⟨fun y hy => ?_, ?_,
    C.win.after hcode, hcode⟩, ?_, ?_⟩
  -- the saves
  · have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    refine hK _ (by omega) (by omega) (by omega) ?_
    rintro (h | h | h | h)
    · simp only [e160] at h; omega
    · exact h
    · omega
    · omega
  -- the transcript and its `Proof`
  · refine hT.keep hFW (fun x h1 h2 => C.uT x h1 (by simpa using h2)) (fun x h1 h2 => ?_) fun b hb x h1 h2 hx => ?_
    · have := C.q8
      simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Proof.byteSize] at h1 h2
      rw [show (BitVec.ofNat 64 328 : Word) = 328#64 from rfl, h328] at h1 h2
      exact C.uQ x (by omega) h2
    · obtain ⟨hb1, hb2, hb3⟩ := hT.proof.heap b hb
      rcases hx with h | h | h | ⟨h1', h2', hp⟩
      · omega
      · exact h
      · omega
      · exact hp ⟨b, C.bl b hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
  · exact (hFW _ (C.uT _ (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega))).trans h328
  -- the buffer
  · rw [collectCap_one, hq]
    have hkb : ∀ y : Word, q ≤ y.toNat → y.toNat < q + 16 → Auto.KeepA env g' y := fun y h1 h2 =>
      Auto.keepA_live hA1.1 (by omega) (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega)
    have hks : ∀ y : Word, top.toNat - 152 ≤ y.toNat → y.toNat < top.toNat → Auto.KeepA env g' y := fun y h1 h2 =>
      Auto.keepA_out hA1.1 ⟨by omega, by omega⟩
    exact Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem hA1
      (hkb _ (by omega) (by omega))) (hkb _ (by omega) (by omega))) (hks _ (by omega) (by omega)))
      (hks _ (by omega) (by omega))) (hks _ (by omega) (by omega))
  · rw [collectP_one]; have := hD.top; omega
  · rw [collectCap_one, hq]; exact hD.fresh
  · omega
  · omega
  · rw [collectCap_one, hq]; exact hhi
  · obtain rfl : k = 0 := by simpa using hk
    have a0 : Qw + BitVec.ofNat 64 (16 * 0) + BitVec.ofNat 64 GenF.Layouts.E.c0 = Qw := by simp [GenF.Layouts.E.c0]
    have a1 : Qw + BitVec.ofNat 64 (16 * 0) + BitVec.ofNat 64 GenF.Layouts.E.c1 = Qw + 8#64 := by
      simp [GenF.Layouts.E.c1]
    simp only [EAtH, List.getElem_cons_zero, a0, a1, stMem]
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  -- the frame
  · refine (hFW y fun h => hy ?_).trans (hFr.1 y hy)
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact h.elim
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · exact env.static_frameW hFr.2.1 hFW fun a ha => by
      rcases ha with h | h | h | h
      · omega
      · exact h.elim
      · omega
      · omega
  · dsimp only [stMem]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq, collectCap_one]
  · dsimp only [stMem]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

set_option maxHeartbeats 4000000 in
set_option rv_sym.heap true in
/-- **The allocation** (labels 50 to 76): from `Fst`, the stop where the buffer finds no room, the `Ok` header for
`count = 1`, else the loop's head `Hd` at `j = 1`. -/
theorem alloc_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx)
    {A : Word} (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = A) (hAd : A.toNat = env.alloc.heap)
    {g : LHeap} {live bs : List Hole} {τ : Nat} (hτ : g.list.hi ≤ τ) {t : Model.TState} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Lprog.Frame} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (h2 : regs .x2 = top)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ (collectP (regs .x12).toNat) ∨
        nextScalarsFail (regs .x12).toNat t) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m _ m' => Post env t bs live τ regs m m')
      (HeapW env live [] Out) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hhd : ∀ R M, Hd env live bs τ A ret top regs m t 1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hR : Fst env live bs g ret top regs m t R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨v, t1, hRr, hS, hn1, hrun, hT, h328, hAM, hFr⟩ := hR
  have hW := C.win
  have hroom := C.room
  subst hA
  have hs := hF.site hae (g := g) (lv := live) (τ := g.list.hi) le_rfl hAd
  have hAS : AllocAtS env M g live := ⟨hAM⟩
  have hstM : env.Static M := hFr.2.1
  have hWM : WindowsH env top M := hFr.2.2.1
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal := le_alignSize 64
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e120 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  have e112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  rv_introT hRr
  rv_symTH hp stop [154, 254] with [hL] using [hs, hH]
  -- `Err`: no room
  · exact .inl (noRoom hAM.1 hτ (AffErr.of_eq hret1_16 (w := top + 18446744073709551496#64) (by omega) hc) hn1
      (regs .x12).isLt)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551496#64) (by omega) (by assumption)
    have hq := hN.ptr (top + 18446744073709551488#64) (by omega)
    have hD : AllocNew env g live g.list.hi 64 8 q g' _ := hN.done (top + 18446744073709551504#64) (by omega)
    have hlo := hD.lo
    have hhi := hD.hi
    have h8 := hD.al8
    have hW1 : WindowsH env top (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (top + 18446744073709551504#64))) :=
      hW.after (by simp only [MachineState.code_setMem, hret1_17, hFr.2.2.2])
    have eQ8 : (m1.getMem (top + 18446744073709551488#64) + 8#64).toNat = q + 8 := by
      rw [toNat_add_lt (by omega), hq]
  -- the first scalar's stores: in the new block
  · exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
  · omega
  · exact hW1.noCodeAt (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  · exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
  · omega
  · exact hW1.noCodeAt (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  -- `count = 1`: the `Ok` header
  · obtain ⟨hS', hT', h328', hB, hF', -, -⟩ := post_mem (v := v) C h2 hτ hAd hS hT h328 hFr hret1_14 hret1_17 hD hq
    exact ok_exit hp h2 C hk (n := 1) (by rw [hc]; rfl) le_rfl (nextScalars_one hrun)
      ⟨rfl, rfl, rfl, by rw [Tactic.rf_get_x10, collectCap_one], rfl⟩ hS' hT' h328' hB hF'
  -- else the loop's head
  · obtain ⟨hS', hT', h328', hB, hF', h464, h472⟩ :=
      post_mem (v := v) C h2 hτ hAd hS hT h328 hFr hret1_14 hret1_17 hD hq
    have hlt : 1 < (regs .x12).toNat := by
      have : (regs .x12).toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h)
      omega
    exact hhd _ _ ⟨[v], t1, g', _, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hS', h464, h472, le_rfl,
      hlt, nextScalars_one hrun, hT', h328', hB, hF'⟩

end Rv64mc.ProofF.Transcript.NextScalars
