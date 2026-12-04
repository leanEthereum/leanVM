/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.PB4

  **`B4Goal`** (labels 158 to 189, 1432 to 1436): query `k`'s weight and query, `Subspace::at(qs[k])` and the zip's
  length, from the cut G4 to G5 at the first coordinate, or with an empty zip to G7 or G8. The write set of the
  stretch (its frame stores and `Subspace::at`'s call) keeps the query loop's frame.

  ## Main results

  * `B4.R4`, `B4.Q4`, `B4.step_in`, `B4.qf_keepW`, `B4.frame_out`, `B4.blk_out`
  * `B4.T4`, `B4.b4_post`, `B4.b4_g5`, `B4.b4_z`, `B4.b4_tail`, `B4.g4_loads`, `B4.t4_of`, `b4_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.PB3

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Heap (StepW allocAt_keep)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat} {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word}

namespace B4

/-- **The frame's scratch words B4 writes** (`0x60 .. 0x80`, `0x88 .. 0xd0`) and `what`'s slot (`0x140 .. 0x158`). -/
def R4 (X : Ctx) (a : Word) : Prop :=
  (X.sp.toNat + 0x60 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x80) ∨
    (X.sp.toNat + 0x88 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0xd0) ∨
    (X.sp.toNat + 0x140 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x158)

/-- **B4's write set**: a step's at the frame's base with the blocks `lv` in use, and `R4`. -/
def Q4 (X : Ctx) (lv : List Hole) : Word → Prop := MayWriteH X.env.stackLimit X.env.alloc lv [] X.sp (R4 X)

/-- **B4's write set within the entry's step**, the caller's blocks among `lv`. -/
theorem step_in (hH : Hyp env p i L n need X Q ret top) {lv : List Hole} (hl : ∀ b ∈ X.live, b ∈ lv) {a : Word}
    (h : Q4 X lv a) : StepW X.env X.live (X.regs .x2) a := by
  have := hH.sp_toNat
  have := hH.room
  rw [hH.x2]
  rcases h with h | h | h | ⟨h1, h2, hp⟩
  · exact .inl ⟨h.1, by omega⟩
  · unfold R4 at h
    exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => hp ⟨b, hl b hb, by simp, hm⟩⟩))

/-- **The query loop's frame, kept** by a frame whose writes lie in the entry's step, miss the frame's words but
`R4`'s, and miss the subspace's blocks. -/
theorem qf_keepW (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {bR bI : List Hole} {W : Word → Prop} {r R : Reg → Word} {M M' : MachineState}
    (hQ : QF X ml qs qw s bR bI r M) (hF : FrameW W M M') (hW : ∀ a, W a → StepW X.env X.live (X.regs .x2) a)
    (hfr : ∀ o, o < 0x1c0 → ¬ (0x60 ≤ o ∧ o < 0x80) → ¬ (0x88 ≤ o ∧ o < 0xd0) → ¬ (0x140 ≤ o ∧ o < 0x158) →
      ¬ W (X.at_ o))
    (hbs : ∀ b ∈ bR ++ bI, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x)
    (hc : M'.code = M.code) (h2 : R .x2 = X.sp) : QF X ml qs qw s bR bI R M' := by
  have hx2 := hH.x2
  obtain ⟨⟨hFr, hWt, hg, hml, hnew, hSl, hSub, h128, h8⟩, hMks⟩ := hQ
  have hgb := hH.gb_heap hFr hWt hg
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hSt, hcode⟩ := hFr
  have hwr : ∀ a, W a → X.Wr a := fun a ha => StepW.heapW (hW a ha) (fun b hb _ => hb) le_rfl
  have kA : ∀ o, o < 0x1c0 → ¬ (0x60 ≤ o ∧ o < 0x80) → ¬ (0x88 ≤ o ∧ o < 0xd0) → ¬ (0x140 ≤ o ∧ o < 0x158) →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho h1 h2 h3 => hF _ (hfr o ho h1 h2 h3)
  have kW : ∀ c, c < 56 → M'.getMem (X.regs .x11 + BitVec.ofNat 64 c) =
      M.getMem (X.regs .x11 + BitVec.ofNat 64 c) := fun c hc => hF _ fun h => (hH.hdr_out hc).2.1 (hwr _ h)
  have kH : ∀ o c, o + c < 0x1c0 → ¬ (0x60 ≤ o + c ∧ o + c < 0x80) → ¬ (0x88 ≤ o + c ∧ o + c < 0xd0) →
      ¬ (0x140 ≤ o + c ∧ o + c < 0x158) → ¬ W (X.at_ o + BitVec.ofNat 64 c) := fun o c ho h1 h2 h3 => by
    rw [at_add]; exact hfr _ ho h1 h2 h3
  refine ⟨⟨⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hg, hml, hnew, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact f1
  · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact f2
  · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact f3
  · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact f4
  · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact f5
  · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact f6
  · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact f7
  · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact f8
  · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact f9
  · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact f10
  · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact f11
  · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact f12
  · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact f13
  · exact FrameW.trans hFW hF hwr
  · exact EnvH.static_frameW hSt hF fun a ha => StepW.static_apart (hW a ha)
  · exact hc.trans hcode
  · obtain ⟨hWg, hX⟩ := hWt
    show GluedWeightAtH M' (X.regs .x11) X.g X.gb ∧ EListAtH M' (X.regs .x12) (X.x.map Model.limbs)
    obtain ⟨-, -, -, -, ⟨gb', hgw, hgb'⟩, -⟩ := hH.pre
    rw [hg] at hWg hgw ⊢
    have egb := gw_blocks_eq hgw hWg fun c hc => hFW _ (hH.hdr_out hc).2.1
    refine ⟨gw_keep hWg hF (fun c hc hw => (hH.hdr_out hc).2.1 (hwr _ hw)) fun b hb x h1 h2' hw => ?_, ?_⟩
    · have hbl : b ∈ X.live := (hgb' b (egb ▸ hb)).1
      have hbh := hgb b hb
      unfold InHeapB at hbh
      have hwf := hH.wf
      unfold WinFacts at hwf
      rcases hW x hw with h | h | h | ⟨-, -, h3⟩
      · omega
      · exact h
      · omega
      · exact h3 ⟨b, hbl, List.not_mem_nil, h1, h2'⟩
    · obtain ⟨-, -, -, -, -, -, hK, -, -⟩ := hH.pre
      refine elist_keep hX fun a h1 h2' => hF a fun hw => ?_
      simp only [List.length_map] at h2'
      exact hK a h1 (by simpa [GenF.Layouts.E.byteSize] using h2') (hW a hw)
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hSl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact s1
    · rw [kA _ (by decide) (by decide) (by decide) (by decide), kW _ (by decide)]; exact s2
    · rw [kA _ (by decide) (by decide) (by decide) (by decide), kW _ (by decide)]; exact s3
    · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact s4
    · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact s5
    · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact s6
  · obtain ⟨b1, b2, hr, hi, he⟩ := hSub
    refine ⟨b1, b2, KVecAtH.keep hr hF ⟨?_, ?_, ?_⟩ (fun b hb => hbs b (by simp [he, hb])),
      KVecAtH.keep hi hF ⟨?_, ?_, ?_⟩ (fun b hb => hbs b (by simp [he, hb])), he⟩ <;>
    · simp only [GenF.Layouts.Subspace.roots, GenF.Layouts.Subspace.inverses, GenF.Layouts.Vec.cap,
        GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_assoc]
      exact kH _ _ (by decide) (by decide) (by decide) (by decide)
  · rw [kA _ (by decide) (by decide) (by decide) (by decide)]; exact h128
  · rw [kA _ (by decide) (by decide) (by decide) (by decide), kA _ (by decide) (by decide) (by decide) (by decide)]
    exact h8
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13⟩ := hMks
    exact ⟨(kA _ (by decide) (by decide) (by decide) (by decide)).trans m1,
      (kA _ (by decide) (by decide) (by decide) (by decide)).trans m2,
      (kA _ (by decide) (by decide) (by decide) (by decide)).trans m3,
      (kA _ (by decide) (by decide) (by decide) (by decide)).trans m4,
      (kA _ (by decide) (by decide) (by decide) (by decide)).trans m5,
      (kA _ (by decide) (by decide) (by decide) (by decide)).trans m6,
      (kA _ (by decide) (by decide) (by decide) (by decide)).trans m7,
      (kA _ (by decide) (by decide) (by decide) (by decide)).trans m8,
      (kA _ (by decide) (by decide) (by decide) (by decide)).trans m9,
      (kA _ (by decide) (by decide) (by decide) (by decide)).trans m10,
      (kA _ (by decide) (by decide) (by decide) (by decide)).trans m11,
      (kA _ (by decide) (by decide) (by decide) (by decide)).trans m12,
      (kA _ (by decide) (by decide) (by decide) (by decide)).trans m13⟩

/-- **`Q4` misses a frame word outside `R4`.** -/
theorem fr_out (hH : Hyp env p i L n need X Q ret top) {lv : List Hole} {o : Nat} (ho : o < 0x1c0)
    (h1 : ¬ (0x60 ≤ o ∧ o < 0x80)) (h2 : ¬ (0x88 ≤ o ∧ o < 0xd0)) (h3 : ¬ (0x140 ≤ o ∧ o < 0x158)) :
    ¬ Q4 X lv (X.at_ o) := fun h => by
  have e := hH.at_toNat ho
  rcases h with h | h | h | h
  · exact step_at (lv := lv) hH ho (.inl h)
  · unfold R4 at h; omega
  · exact step_at (lv := lv) hH ho (.inr (.inr (.inl h)))
  · exact step_at (lv := lv) hH ho (.inr (.inr (.inr ⟨h.1, h.2.1, fun hp => h.2.2 (by
      obtain ⟨b, hb, -, hm⟩ := hp; exact ⟨b, hb, by simp, hm⟩)⟩)))

/-- **`Q4` misses a block of the heap in use.** -/
theorem blk_out {lv : List Hole} {b : Hole} (hb : b ∈ lv) (hbh : InHeapB X.env b)
    (hst : X.env.alloc.top ≤ X.env.stackLimit.toNat) (hsl : X.env.stackLimit.toNat ≤ X.sp.toNat) {x : Word}
    (h1 : b.addr ≤ x.toNat)
    (h2 : x.toNat < b.addr + b.size) : ¬ Q4 X lv x := by
  unfold InHeapB at hbh
  have := X.env.stat_le_stack
  have hao := X.env.alloc_ok.2.2.1
  rintro (h | h | h | ⟨-, -, h3⟩)
  · omega
  · unfold R4 at h; omega
  · omega
  · exact h3 ⟨b, hb, List.not_mem_nil, h1, h2⟩

/-- **`Subspace::at`'s write set within B4's**: its stack below the frame's base and its `Vec` slot at `0x140`. -/
theorem call_in (hH : Hyp env p i L n need X Q ret top) {lv : List Hole} {regs : Reg → Word} {m : MachineState}
    {a : Word} (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x140)
    (h : HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs m a) : Q4 X lv a := by
  have e := hH.at_toNat (o := 0x140) (by decide)
  unfold HeapW MayWriteH at h
  rw [h2] at h
  rcases h with h | h | h | h
  · exact .inl h
  · unfold SretOut at h
    rw [h10, e] at h
    exact .inr (.inl (.inr (.inr ⟨h.1, by simp only [GenF.Layouts.Vec.byteSize] at h; omega⟩)))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **A frame word outside `Subspace::at`'s slot is outside its write set.** -/
theorem call_out (hH : Hyp env p i L n need X Q ret top) {lv : List Hole} {regs : Reg → Word} {m : MachineState}
    {o : Nat} (ho : o < 0x1c0) (hs : ¬ (0x140 ≤ o ∧ o < 0x158)) (h2 : regs .x2 = X.sp)
    (h10 : regs .x10 = X.at_ 0x140) : ¬ HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs m (X.at_ o) :=
  fun h => by
    unfold HeapW MayWriteH at h
    rw [h2] at h
    rcases h with h | h | h | h
    · exact step_at (lv := lv) hH ho (.inl h)
    · have e := hH.at_toNat ho
      have e1 := hH.at_toNat (o := 0x140) (by decide)
      unfold SretOut at h
      rw [h10, e, e1] at h
      simp only [GenF.Layouts.Vec.byteSize] at h
      omega
    · exact step_at (lv := lv) hH ho (.inr (.inr (.inl h)))
    · exact step_at (lv := lv) hH ho (.inr (.inr (.inr ⟨h.1, h.2.1, fun hp => h.2.2 (by
        obtain ⟨b, hb, -, hm⟩ := hp; exact ⟨b, hb, by simp, hm⟩)⟩)))

/-- **The stores at `0x60` and `0x88`** miss every other frame word. -/
theorem st_out (hH : Hyp env p i L n need X Q ret top) {o : Nat} (ho : o < 0x1c0) (h1 : o ≠ 0x60) (h2 : o ≠ 0x88) :
    ¬ (X.at_ o = X.at_ 0x60 ∨ X.at_ o = X.at_ 0x88) := by
  have e := hH.at_toNat ho
  have e1 := hH.at_toNat (o := 0x60) (by decide)
  have e2 := hH.at_toNat (o := 0x88) (by decide)
  rintro (h | h) <;> have := congrArg BitVec.toNat h <;> omega

/-- **One more query's bound**: `Subspace::at`'s buffer on top of query `k`'s. -/
theorem qδ_succ (ml c k : Nat) : qδ ml c k + allocP (GenF.Layouts.K.byteSize * c) = qδ ml c (k + 1) := by
  unfold qδ; rw [Nat.add_mul, Nat.one_mul]; omega

/-- **`Subspace::at` stopped: no room for `gluedP`**, query `k` below the last. -/
theorem at_stop {ml : Nat} {qs : List Word} {qw : List E} {s : Model.SubspaceRust} {bR bI : List Hole}
    {r : Reg → Word} {M : MachineState} {k : Nat} (hQ : QF0 X ml qs qw s bR bI r M) (hk : k < min qw.length qs.length)
    (h : ¬ Room X.env.alloc (X.τ + qδ ml s.roots.length k) (allocP (GenF.Layouts.K.byteSize * s.roots.length))) :
    ¬ Room X.env.alloc X.τ (gluedP X.g X.x) := fun hR => h (by
  rw [← (eval_eq hQ).2] at hR
  have hm := Nat.mul_le_mul_right (allocP (GenF.Layouts.K.byteSize * s.roots.length)) (Nat.succ_le_of_lt hk)
  rw [Nat.succ_mul] at hm
  unfold Room qδ at *
  omega)

/-- **A `Vec<K>` of capacity zero** owns no block. -/
theorem kvec_cap0 {M : MachineState} {a : Word} {ks : List Word} {bs : List Hole} (h : KVecAtH M a ks bs)
    (h0 : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 0#64) : bs = [] := by
  obtain ⟨cap, ptr, buf, ebs, hc, -, -, -, hlt, -, hbuf, hel, he, rfl⟩ := h
  have e0 : cap = 0 := by
    have := congrArg BitVec.toNat (hc.symm.trans h0)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    exact this
  subst e0
  rcases hbuf with ⟨-, rfl⟩ | ⟨h1, -⟩
  · simp only [List.nil_append]
    refine List.flatten_eq_nil_iff.2 fun l hl => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact (he j (by omega) hj).2
  · simp at h1

/-- **After `Subspace::at` and the stores at `0x60`, `0x88`**: the query loop's frame, `what` at `0x140` owning
`bW`, the allocator after `k + 1` queries begun, the frame words outside the slot and the stores as before the call,
the others outside the stores as after it. -/
theorem b4_post (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {k : Nat} {bR bI lv : List Hole} {h : LHeap} {r regs r1 R : Reg → Word}
    {M m1 M' : MachineState} (hQF : QF X ml qs qw s bR bI r M) (hA : AllocAt X.env.alloc M h lv)
    (hperm : lv.Perm (bR ++ bI ++ X.live)) (hfr : ∀ b ∈ bR ++ bI, b ∉ X.live)
    (hhi : h.list.hi ≤ X.τ + qδ ml s.roots.length k) (r2 : regs .x2 = X.sp) (r10 : regs .x10 = X.at_ 0x140)
    (r12 : regs .x12 = qs.getD k 0)
    (hF1 : ∀ a, ¬ HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs M a → m1.getMem a = M.getMem a)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + qδ ml s.roots.length k) (atP s regs M) live' ∧
      AtPost s lv [] (X.τ + qδ ml s.roots.length k) regs M r1 m1 live')
    (hc1 : m1.code = M.code) (hF2 : FrameW (fun a => a = X.at_ 0x60 ∨ a = X.at_ 0x88) m1 M')
    (hc2 : M'.code = m1.code) (R2 : R .x2 = X.sp) :
    ∃ bW, QF X ml qs qw s bR bI R M' ∧ KVecAtH M' (X.at_ 0x140) ((whatK s qs k).map BF64.toBitVec) bW ∧
      Hp X M' (bR ++ bI ++ bW) (qδ ml s.roots.length (k + 1)) ∧
      (∀ o, o < 0x1c0 → ¬ (0x140 ≤ o ∧ o < 0x158) → o ≠ 0x60 → o ≠ 0x88 →
        M'.getMem (X.at_ o) = M.getMem (X.at_ o)) ∧
      (∀ o, o < 0x1c0 → o ≠ 0x60 → o ≠ 0x88 → M'.getMem (X.at_ o) = m1.getMem (X.at_ o)) := by
  obtain ⟨h', live', hA1, hpr, bufs, hKV, hfresh⟩ := hpost
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have e60 := hH.at_toNat (o := 0x60) (by decide)
  have e88 := hH.at_toNat (o := 0x88) (by decide)
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have kS : ∀ o, o < 0x1c0 → o ≠ 0x60 → o ≠ 0x88 → M'.getMem (X.at_ o) = m1.getMem (X.at_ o) :=
    fun o ho h1 h2 => hF2 _ (st_out hH ho h1 h2)
  have hst : ∀ a : Word, (a = X.at_ 0x60 ∨ a = X.at_ 0x88) → X.env.stackLimit.toNat ≤ a.toNat := by
    rintro a (rfl | rfl) <;> omega
  have hF : FrameW (Q4 X lv) M M' := fun a ha => by
    rw [hF2 a ?_, hF1 a fun hw => ha (call_in hH r2 r10 hw)]
    rintro (rfl | rfl)
    · exact ha (.inr (.inl (.inl ⟨by omega, by omega⟩)))
    · exact ha (.inr (.inl (.inr (.inl ⟨by omega, by omega⟩))))
  refine ⟨bufs, qf_keepW hH hQF hF (fun a ha => step_in hH hlv ha) (fun o ho h1 h2 h3 => fr_out hH ho h1 h2 h3)
    (fun b hb x h1 h2 => blk_out (hperm.symm.subset (List.mem_append_left _ hb))
      (allocAt_block hA (hperm.symm.subset (List.mem_append_left _ hb))) (by omega) (by omega) h1 h2)
    (hc2.trans hc1) R2, ?_, ?_, fun o ho hs h1 h2 => (kS o ho h1 h2).trans (hF1 _ (call_out hH ho hs r2 r10)), kS⟩
  · rw [r12, r10] at hKV
    refine KVecAtH.keep hKV hF2 ⟨?_, ?_, ?_⟩ fun b hb x h1 h2 hx => ?_
    · simp only [GenF.Layouts.Vec.cap, at_add]; exact st_out hH (by decide) (by decide) (by decide)
    · simp only [GenF.Layouts.Vec.ptr, at_add]; exact st_out hH (by decide) (by decide) (by decide)
    · simp only [GenF.Layouts.Vec.len, at_add]; exact st_out hH (by decide) (by decide) (by decide)
    · have := allocAt_block hA1 (hfresh.1.symm.subset (List.mem_append_left _ hb))
      have := hst x hx
      omega
  · refine ⟨h', live', allocAt_keep hA1 hF2 fun a ha => ?_, ?_, ?_, ?_⟩
    · have := hst a ha; constructor <;> omega
    · exact hfresh.1.trans ((hperm.append_left bufs).trans (List.perm_iff_count.2 fun a => by
        simp only [List.count_append]; omega))
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact hfr b hb
      · exact fun hl => hfresh.2 b hb (hlv b hl)
    · rw [← qδ_succ, ← Nat.add_assoc]
      exact hi_post (by omega) hA.1 hhi hA1.1 hpr

/-- **B4's stretch from label 172**: query `k`'s weight at `0xc0`, `0xb0`, its query in `a2`, `|x|` in `x27`, the
sum before it and `k` stored. -/
def T4 (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k : Nat)
    (bR bI : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  QF X ml qs qw s bR bI r M ∧ Mk r ∧ k < min qw.length qs.length ∧ M.getMem (X.at_ 0x68) = BitVec.ofNat 64 k ∧
    M.getMem (X.at_ 0x70) = (Model.limbs (tot s X.x qw qs k)).1 ∧
    M.getMem (X.at_ 0x78) = (Model.limbs (tot s X.x qw qs k)).2 ∧
    M.getMem (X.at_ 0xc0) = (Model.limbs (qw.getD k 0)).1 ∧ M.getMem (X.at_ 0xb0) = (Model.limbs (qw.getD k 0)).2 ∧
    r .x12 = qs.getD k 0 ∧ r .x27 = X.regs .x13 ∧ Hp X M (bR ++ bI) (qδ ml s.roots.length k)

/-- **The zip's length** `min |x| |what|` is below `2^64`. -/
theorem kvec_len {M : MachineState} {a : Word} {ks : List Word} {bs : List Hole} (h : KVecAtH M a ks bs) :
    ks.length < 2 ^ 64 ∧ M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 ks.length := by
  obtain ⟨cap, ptr, buf, ebs, -, -, hl, hle, hlt, -⟩ := h
  exact ⟨by omega, hl⟩

/-- **The first coordinate** (labels 176 to 189 with a nonempty zip), to G5. -/
theorem b4_g5 (hH : Hyp env p i L n need X Q ret top) {rest : List Frame} {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {k : Nat} {bR bI lv : List Hole} {h : LHeap} {r regs r1 R : Reg → Word}
    {M m1 M' : MachineState} {w : Word}
    (k5 : ∀ bW r M, G5At X ml qs qw s k 0 bR bI bW r M → AtV p i Q ret top rest 380 r M)
    (hT : T4 X ml qs qw s k bR bI r M) (hA : AllocAt X.env.alloc M h lv)
    (hperm : lv.Perm (bR ++ bI ++ X.live)) (hfr : ∀ b ∈ bR ++ bI, b ∉ X.live)
    (hhi : h.list.hi ≤ X.τ + qδ ml s.roots.length k) (r2 : regs .x2 = X.sp) (r10 : regs .x10 = X.at_ 0x140)
    (r12 : regs .x12 = qs.getD k 0)
    (hF1 : ∀ a, ¬ HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs M a → m1.getMem a = M.getMem a)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + qδ ml s.roots.length k) (atP s regs M) live' ∧
      AtPost s lv [] (X.τ + qδ ml s.roots.length k) regs M r1 m1 live')
    (hc1 : m1.code = M.code) (hF2 : FrameW (fun a => a = X.at_ 0x60 ∨ a = X.at_ 0x88) m1 M')
    (hc2 : M'.code = m1.code) (R2 : R .x2 = X.sp) (hMk : Mk R) (R11 : R .x11 = m1.getMem (X.at_ 0x148))
    (R12 : R .x12 = m1.getMem (X.at_ 0x30)) (R23 : R .x23 = m1.getMem (X.at_ 0xc0))
    (R26 : R .x26 = m1.getMem (X.at_ 0xb0)) (e60 : M'.getMem (X.at_ 0x60) = m1.getMem (X.at_ 0x148))
    (e88 : M'.getMem (X.at_ 0x88) = m1.getMem (X.at_ 0x148) + w <<< 3)
    (hw : w = BitVec.ofNat 64 (min X.x.length (whatK s qs k).length)) (hw0 : w ≠ 0#64) :
    AtV p i Q ret top rest 380 R M' := by
  obtain ⟨hQF, -, hkq, h68, h70, h78, hc0, hb0, -, -, -⟩ := hT
  obtain ⟨bW, hQ', hKV', hHp', kM, kM1⟩ :=
    b4_post hH hQF hA hperm hfr hhi r2 r10 r12 hF1 hpost hc1 hF2 hc2 R2
  have hl := (kvec_len hKV').1
  rw [List.length_map] at hl
  have hm : 0 < min X.x.length (whatK s qs k).length := by
    rcases Nat.eq_zero_or_pos (min X.x.length (whatK s qs k).length) with h0 | h0
    · exact absurd (by rw [hw, h0]) hw0
    · exact h0
  have e148 := kM1 0x148 (by decide) (by decide) (by decide)
  refine k5 bW R M' ⟨⟨hQ', hkq, hm, ?_, ?_, ?_, hKV', e60.trans e148.symm, ?_, hHp'⟩, hMk, ?_, ?_, ?_, ?_⟩
  · rw [kM 0x68 (by decide) (by decide) (by decide) (by decide)]; exact h68
  · rw [kM 0x70 (by decide) (by decide) (by decide) (by decide)]; exact h70
  · rw [kM 0x78 (by decide) (by decide) (by decide) (by decide)]; exact h78
  · rw [e88, e148, hw, shl3]
  · rw [R11, e60]; simp
  · rw [R12, ← kM1 0x30 (by decide) (by decide) (by decide), hQ'.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
  · rw [R23, ← kM1 0xc0 (by decide) (by decide) (by decide), kM 0xc0 (by decide) (by decide) (by decide)
      (by decide), hc0]
    simp [prodJ]
  · rw [R26, ← kM1 0xb0 (by decide) (by decide) (by decide), kM 0xb0 (by decide) (by decide) (by decide)
      (by decide), hb0]
    simp [prodJ]

/-- **An empty zip's query term** is its weight. -/
theorem qTerm_nil {s : Model.SubspaceRust} {x qw : List E} {qs : List Word} {k : Nat}
    (hm : min x.length (whatK s qs k).length = 0) : qTerm s x (qw.getD k 0, qs.getD k 0) = qw.getD k 0 := by
  have hz : x.zip (whatK s qs k) = [] := List.length_eq_zero_iff.1 (by rw [List.length_zip]; exact hm)
  unfold whatK at hz
  simp only [qTerm, hz, List.foldl_nil]

/-- **An empty zip** (labels 176 to 183, 1432 to 1436): `what`'s free next where it has a buffer, else the next
query. -/
theorem b4_z (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {k : Nat} {bR bI lv : List Hole} {h : LHeap} {r regs r1 R : Reg → Word}
    {M m1 M' : MachineState} (hT : T4 X ml qs qw s k bR bI r M) (hA : AllocAt X.env.alloc M h lv)
    (hperm : lv.Perm (bR ++ bI ++ X.live)) (hfr : ∀ b ∈ bR ++ bI, b ∉ X.live)
    (hhi : h.list.hi ≤ X.τ + qδ ml s.roots.length k) (r2 : regs .x2 = X.sp) (r10 : regs .x10 = X.at_ 0x140)
    (r12 : regs .x12 = qs.getD k 0)
    (hF1 : ∀ a, ¬ HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs M a → m1.getMem a = M.getMem a)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + qδ ml s.roots.length k) (atP s regs M) live' ∧
      AtPost s lv [] (X.τ + qδ ml s.roots.length k) regs M r1 m1 live')
    (hc1 : m1.code = M.code) (hF2 : FrameW (fun a => a = X.at_ 0x60 ∨ a = X.at_ 0x88) m1 M')
    (hc2 : M'.code = m1.code) (R2 : R .x2 = X.sp) (hMk : Mk R) (R13 : R .x13 = m1.getMem (X.at_ 0x140))
    (R23 : R .x23 = m1.getMem (X.at_ 0xc0)) (R26 : R .x26 = m1.getMem (X.at_ 0xb0))
    (e60 : M'.getMem (X.at_ 0x60) = m1.getMem (X.at_ 0x148))
    (hm : min X.x.length (whatK s qs k).length = 0) :
    ∃ bW, (R .x13 ≠ 0#64 → G7At X ml qs qw s k bR bI bW R M') ∧ (R .x13 = 0#64 → G8At X ml qs qw s k bR bI R M') := by
  obtain ⟨hQF, -, hkq, h68, h70, h78, hc0, hb0, -, -, -⟩ := hT
  obtain ⟨bW, hQ', hKV', hHp', kM, kM1⟩ :=
    b4_post hH hQF hA hperm hfr hhi r2 r10 r12 hF1 hpost hc1 hF2 hc2 R2
  have e148 := kM1 0x148 (by decide) (by decide) (by decide)
  have e140 := kM1 0x140 (by decide) (by decide) (by decide)
  have k68 : M'.getMem (X.at_ 0x68) = BitVec.ofNat 64 k := by
    rw [kM 0x68 (by decide) (by decide) (by decide) (by decide)]; exact h68
  have k70 : M'.getMem (X.at_ 0x70) = (Model.limbs (tot s X.x qw qs k)).1 := by
    rw [kM 0x70 (by decide) (by decide) (by decide) (by decide)]; exact h70
  have k78 : M'.getMem (X.at_ 0x78) = (Model.limbs (tot s X.x qw qs k)).2 := by
    rw [kM 0x78 (by decide) (by decide) (by decide) (by decide)]; exact h78
  have x23 : R .x23 = (Model.limbs (qTerm s X.x (qw.getD k 0, qs.getD k 0))).1 := by
    rw [R23, ← kM1 0xc0 (by decide) (by decide) (by decide), kM 0xc0 (by decide) (by decide) (by decide)
      (by decide), hc0, qTerm_nil hm]
  have x26 : R .x26 = (Model.limbs (qTerm s X.x (qw.getD k 0, qs.getD k 0))).2 := by
    rw [R26, ← kM1 0xb0 (by decide) (by decide) (by decide), kM 0xb0 (by decide) (by decide) (by decide)
      (by decide), hb0, qTerm_nil hm]
  refine ⟨bW, fun hne => ⟨hQ', hMk, hkq, k68, k70, k78, hKV', e60.trans e148.symm, R13.trans e140.symm, hne, x23,
    x26, hHp'⟩, fun h0 => ⟨hQ', hMk, hkq, k68, k70, k78, x23, x26, ?_⟩⟩
  have hb : bW = [] := kvec_cap0 hKV' (by rw [at_add, GenF.Layouts.Vec.cap, Nat.add_zero, e140, ← R13, h0])
  rw [hb, List.append_nil] at hHp'
  exact hHp'

/-- **`what`'s free next** (an empty zip, a buffer), to G7. -/
theorem b4_g7 {rest : List Frame} (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {k : Nat} {bR bI lv : List Hole} {h : LHeap} {r regs r1 R : Reg → Word}
    {M m1 M' : MachineState} (hT : T4 X ml qs qw s k bR bI r M) (hA : AllocAt X.env.alloc M h lv)
    (hperm : lv.Perm (bR ++ bI ++ X.live)) (hfr : ∀ b ∈ bR ++ bI, b ∉ X.live)
    (hhi : h.list.hi ≤ X.τ + qδ ml s.roots.length k) (r2 : regs .x2 = X.sp) (r10 : regs .x10 = X.at_ 0x140)
    (r12 : regs .x12 = qs.getD k 0)
    (hF1 : ∀ a, ¬ HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs M a → m1.getMem a = M.getMem a)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + qδ ml s.roots.length k) (atP s regs M) live' ∧
      AtPost s lv [] (X.τ + qδ ml s.roots.length k) regs M r1 m1 live')
    (hc1 : m1.code = M.code) (hF2 : FrameW (fun a => a = X.at_ 0x60 ∨ a = X.at_ 0x88) m1 M')
    (hc2 : M'.code = m1.code) (R2 : R .x2 = X.sp) (hMk : Mk R) (R13 : R .x13 = m1.getMem (X.at_ 0x140))
    (R23 : R .x23 = m1.getMem (X.at_ 0xc0)) (R26 : R .x26 = m1.getMem (X.at_ 0xb0))
    (e60 : M'.getMem (X.at_ 0x60) = m1.getMem (X.at_ 0x148))
    (hm : min X.x.length (whatK s qs k).length = 0)
    (k7 : ∀ bW r M, G7At X ml qs qw s k bR bI bW r M → AtV p i Q ret top rest 2874 r M) (hne : R .x13 ≠ 0#64) :
    AtV p i Q ret top rest 2874 R M' := by
  obtain ⟨bW, h7, -⟩ := b4_z hH hT hA hperm hfr hhi r2 r10 r12 hF1 hpost hc1 hF2 hc2 R2 hMk R13 R23 R26 e60 hm
  exact k7 bW R M' (h7 hne)

/-- **The next query** (an empty zip, no buffer), to G8. -/
theorem b4_g8 {rest : List Frame} (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {k : Nat} {bR bI lv : List Hole} {h : LHeap} {r regs r1 R : Reg → Word}
    {M m1 M' : MachineState} (hT : T4 X ml qs qw s k bR bI r M) (hA : AllocAt X.env.alloc M h lv)
    (hperm : lv.Perm (bR ++ bI ++ X.live)) (hfr : ∀ b ∈ bR ++ bI, b ∉ X.live)
    (hhi : h.list.hi ≤ X.τ + qδ ml s.roots.length k) (r2 : regs .x2 = X.sp) (r10 : regs .x10 = X.at_ 0x140)
    (r12 : regs .x12 = qs.getD k 0)
    (hF1 : ∀ a, ¬ HeapW X.env lv [] (SretOut GenF.Layouts.Vec.byteSize) regs M a → m1.getMem a = M.getMem a)
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧
      PostRel lv [] (X.τ + qδ ml s.roots.length k) (atP s regs M) live' ∧
      AtPost s lv [] (X.τ + qδ ml s.roots.length k) regs M r1 m1 live')
    (hc1 : m1.code = M.code) (hF2 : FrameW (fun a => a = X.at_ 0x60 ∨ a = X.at_ 0x88) m1 M')
    (hc2 : M'.code = m1.code) (R2 : R .x2 = X.sp) (hMk : Mk R) (R13 : R .x13 = m1.getMem (X.at_ 0x140))
    (R23 : R .x23 = m1.getMem (X.at_ 0xc0)) (R26 : R .x26 = m1.getMem (X.at_ 0xb0))
    (e60 : M'.getMem (X.at_ 0x60) = m1.getMem (X.at_ 0x148))
    (hm : min X.x.length (whatK s qs k).length = 0)
    (k8 : ∀ r M, G8At X ml qs qw s k bR bI r M → AtV p i Q ret top rest 296 r M) (h0 : R .x13 = 0#64) :
    AtV p i Q ret top rest 296 R M' := by
  obtain ⟨bW, -, h8⟩ := b4_z hH hT hA hperm hfr hhi r2 r10 r12 hF1 hpost hc1 hF2 hc2 R2 hMk R13 R23 R26 e60 hm
  exact k8 R M' (h8 h0)

/-- **`what`'s length** after `Subspace::at(qs[k])`: below `2^64`, at `0x150`. -/
theorem what_len {qs : List Word} {s : Model.SubspaceRust} {k : Nat} {lv : List Hole} {τ D : Nat}
    {regs r1 : Reg → Word} {M m1 : MachineState}
    (hpost : ∃ h' live', AllocAt X.env.alloc m1 h' live' ∧ PostRel lv [] τ D live' ∧
      AtPost s lv [] τ regs M r1 m1 live')
    (r10 : regs .x10 = X.at_ 0x140) (r12 : regs .x12 = qs.getD k 0) :
    (whatK s qs k).length < 2 ^ 64 ∧ m1.getMem (X.at_ 0x150) = BitVec.ofNat 64 (whatK s qs k).length := by
  obtain ⟨-, -, -, -, bufs, hKV, -⟩ := hpost
  rw [r10, r12] at hKV
  have := kvec_len hKV
  rw [List.length_map, at_add] at this
  exact this

/-- **`|x|`** is below `2^64`: the weight's `message_log`. -/
theorem _root_.Rv64mc.ProofF.Whir.GluedEval.QF0.x_lt {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {bR bI : List Hole} {r : Reg → Word} {M : MachineState}
    (h : QF0 X ml qs qw s bR bI r M) : X.x.length < 2 ^ 64 := by
  obtain ⟨-, ⟨hgw, -⟩, hg, hml, -⟩ := h
  rw [hg] at hgw
  exact hml ▸ hgw.1

/-- **The zip's length** where `|x|` is below `what`'s (label 178 taken). -/
theorem zip_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a < BitVec.ofNat 64 b) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 (min a b) := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  rw [Nat.min_eq_left h.le]

/-- **The zip's length** where `what`'s is at most `|x|` (label 179). -/
theorem zip_ge {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a) :
    BitVec.ofNat 64 b = BitVec.ofNat 64 (min a b) := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  rw [Nat.min_eq_right h]

/-- **An empty zip** where one of its lengths is zero. -/
theorem zip_z {a b : Nat} (ha : a < 2 ^ 64) (h : BitVec.ofNat 64 a = 0#64) : min a b = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
  simp [this]

/-- **The subspace's header at `0x110` is readable** by a callee at the frame's base. -/
theorem read_sub (hH : Hyp env p i L n need X Q ret top) :
    ReadOk X.env X.sp (X.at_ 0x110) GenF.Layouts.Subspace.byteSize := by
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have hal := hH.2.1.al
  have e := hH.at_toNat (o := 0x110) (by decide)
  refine .inr ⟨?_, .inr ?_⟩
  · rw [inWindow_iff, e, BitVec.toNat_ofNat]
    simp only [GenF.Layouts.Subspace.byteSize]
    omega
  · rw [e]; omega

set_option rv_sym.heap true in
/-- **B4 from label 172**: `Subspace::at(qs[k])`, then the zip's length; to G5, G7 or G8. -/
theorem b4_tail (hH : Hyp env p i L n need X Q ret top) {rest : List Frame} {ml : Nat} {qs : List Word}
    {qw : List E} {s : Model.SubspaceRust} {k : Nat} {bR bI : List Hole}
    (k5 : ∀ bW r M, G5At X ml qs qw s k 0 bR bI bW r M → AtV p i Q ret top rest 380 r M)
    (k7 : ∀ bW r M, G7At X ml qs qw s k bR bI bW r M → AtV p i Q ret top rest 2874 r M)
    (k8 : ∀ r M, G8At X ml qs qw s k bR bI r M → AtV p i Q ret top rest 296 r M)
    (r : Reg → Word) (M : MachineState) (hT : T4 X ml qs qw s k bR bI r M) :
    AtV p i Q ret top rest 344 r M := by
  obtain ⟨hQF, hMk, hkq, -, -, -, -, -, h12, h27, h, lv, hA, hperm, hfr, hhi⟩ := id hT
  have hp := hH.2.1.hp
  have hL := hH.2.1.hL
  have hAtC : SubspaceAtC X.env p L.«at».idx n := hH.1 ▸ hH.2.1.hAt
  have hS := hAtC s lv [] (X.τ + qδ ml s.roots.length k)
  have h2 : r .x2 = X.sp := hQF.1.1.1
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have hSt : X.env.Static M := hQF.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcode : M.code = X.m.code := hQF.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨m8, m18, m19, m20, m21, m22, m25⟩ := hMk
  have hR := And.intro h2 (And.intro h12 (And.intro h27 (And.intro m8 (And.intro m18 (And.intro m19 (And.intro m20
    (And.intro m21 (And.intro m22 m25))))))))
  unfold AtV at k5 k7 k8 ⊢
  rv_introT hR
  rv_symTH hp stop [380, 2874, 296] with [hL] using [hS]
  · exact read_sub hH
  · exact ⟨bR ++ bI, hQF.1.2.2.2.2.2.2.1, fun b hb => hperm.symm.subset (List.mem_append_left _ hb)⟩
  · exact ⟨h, hA, by simp, hhi⟩
  · intro fr st r' m' ⟨h10, hr⟩ ha
    exact hH.2.2.2 fr st r' m' ⟨h10, .inl (at_stop hQF.1 hkq hr)⟩ ha
  all_goals
    obtain ⟨hlw, e150⟩ := what_len hret1_16 rfl rfl
    have hxl := hQF.1.x_lt
    have hx13 : X.regs .x13 = BitVec.ofNat 64 X.x.length := hH.pre.2.2.2.2.2.1.1
    have e150' : MachineState.getMem _ (X.sp + 336#64) = _ := e150
  · rw [hx13, e150'] at hc_1
    refine b4_g5 hH k5 hT hA hperm hfr hhi rfl rfl rfl hret1_14 hret1_16 hret1_17 ?_ ?_ (Tactic.rf_get_x2 ..)
      ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..,
        Tactic.rf_get_x22 .., Tactic.rf_get_x25 ..⟩ (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x26 ..) ?_ ?_ (by rw [hx13]; exact zip_lt hxl hlw hc_1) hc
    · exact ((FrameW.refl _ _).setMem (.inl rfl)).setMem (.inr rfl)
    · simp only [MachineState.code_setMem]
    · simp only [Ctx.at_]; rv_mem; rfl
    · simp only [Ctx.at_]; rv_mem; rfl
  · refine b4_g7 hH hT hA hperm hfr hhi rfl rfl rfl hret1_14 hret1_16 hret1_17 ((FrameW.refl _ _).setMem (.inl rfl))
      (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
      ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..,
        Tactic.rf_get_x22 .., Tactic.rf_get_x25 ..⟩ (Tactic.rf_get_x13 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x26 ..)
      (by simp only [Ctx.at_]; rv_mem; rfl) (zip_z hxl (hx13 ▸ hc_2)) k7 (by rw [Tactic.rf_get_x13]; exact hc)
  · refine b4_g8 hH hT hA hperm hfr hhi rfl rfl rfl hret1_14 hret1_16 hret1_17 ((FrameW.refl _ _).setMem (.inl rfl))
      (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
      ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..,
        Tactic.rf_get_x22 .., Tactic.rf_get_x25 ..⟩ (Tactic.rf_get_x13 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x26 ..)
      (by simp only [Ctx.at_]; rv_mem; rfl) (zip_z hxl (hx13 ▸ hc_2)) k8 (by rw [Tactic.rf_get_x13]; exact hc)
  · rw [hx13, e150'] at hc_1
    refine b4_g5 hH k5 hT hA hperm hfr hhi rfl rfl rfl hret1_14 hret1_16 hret1_17 ?_ ?_ (Tactic.rf_get_x2 ..)
      ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..,
        Tactic.rf_get_x22 .., Tactic.rf_get_x25 ..⟩ (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x26 ..) ?_ ?_ (by rw [e150']; exact zip_ge hxl hlw hc_1) hc
    · exact ((FrameW.refl _ _).setMem (.inl rfl)).setMem (.inr rfl)
    · simp only [MachineState.code_setMem]
    · simp only [Ctx.at_]; rv_mem; rfl
    · simp only [Ctx.at_]; rv_mem; rfl
  · refine b4_g7 hH hT hA hperm hfr hhi rfl rfl rfl hret1_14 hret1_16 hret1_17 ((FrameW.refl _ _).setMem (.inl rfl))
      (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
      ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..,
        Tactic.rf_get_x22 .., Tactic.rf_get_x25 ..⟩ (Tactic.rf_get_x13 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x26 ..)
      (by simp only [Ctx.at_]; rv_mem; rfl) (by rw [Nat.min_comm]; exact zip_z hlw (e150' ▸ hc_2)) k7
      (by rw [Tactic.rf_get_x13]; exact hc)
  · refine b4_g8 hH hT hA hperm hfr hhi rfl rfl rfl hret1_14 hret1_16 hret1_17 ((FrameW.refl _ _).setMem (.inl rfl))
      (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
      ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..,
        Tactic.rf_get_x22 .., Tactic.rf_get_x25 ..⟩ (Tactic.rf_get_x13 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x26 ..)
      (by simp only [Ctx.at_]; rv_mem; rfl) (by rw [Nat.min_comm]; exact zip_z hlw (e150' ▸ hc_2)) k8
      (by rw [Tactic.rf_get_x13]; exact hc)

/-- **Element `k` of a plain `Vec` in the heap**: its buffer's pointer, aligned, in the heap, and the element. -/
theorem pvec_elem {α : Type} {sz : Nat} {El : MachineState → Word → α → Prop} {M : MachineState} {a : Word}
    {xs : List α} {bs : List Hole} (h : PVecAtH sz El M a xs bs) (hbs : ∀ b ∈ bs, InHeapB X.env b) {k : Nat}
    (hk : k < xs.length) (hsz : 0 < sz) :
    ∃ ptr : Word, M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr ∧ X.env.alloc.bottom ≤ ptr.toNat ∧
      ptr.toNat + sz * (k + 1) ≤ X.env.alloc.top ∧ ptr.toNat % 8 = 0 ∧
      El M (ptr + BitVec.ofNat 64 (sz * k)) xs[k] := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, -, hle, -, -, hbuf, hel, he, rfl⟩ := h
  refine ⟨ptr, hp, ?_⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbsz⟩
  · have : 0 < sz * cap := Nat.mul_pos hsz (by omega)
    omega
  have hb := hbs b (by simp)
  unfold InHeapB at hb
  have hal := le_alignSize (sz * cap)
  have hm := Nat.mul_le_mul_left sz (show k + 1 ≤ cap by omega)
  exact ⟨by omega, by omega, by omega, (he k hk (by omega)).1⟩

/-- `c <<< 4` is `16 c` modulo `2^64`. -/
theorem shl4_ofNat (c : Nat) : BitVec.ofNat 64 c <<< 4 = BitVec.ofNat 64 (GenF.Layouts.E.byteSize * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [GenF.Layouts.E.byteSize, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  omega

/-- **Query `k`'s words at G4**: its weight's limbs and its query, each 8-aligned and in a window. -/
theorem g4_loads (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {bR bI : List Hole} {r : Reg → Word} {M : MachineState} {k : Nat}
    (hQ : QF0 X ml qs qw s bR bI r M) (hk : k < min qw.length qs.length) :
    let A := M.getMem (X.sp + 80#64) + BitVec.ofNat 64 k <<< 4
    let B := M.getMem (X.sp + 88#64) + BitVec.ofNat 64 k <<< 3
    inWindow A 8 = true ∧ A.toNat % 8 = 0 ∧ 0x10000000 ≤ A.toNat ∧ A.toNat + 16 ≤ X.env.alloc.top ∧
      inWindow (A + 8#64) 8 = true ∧ (A + 8#64).toNat % 8 = 0 ∧ 0x10000000 ≤ (A + 8#64).toNat ∧
      (A + 8#64).toNat + 8 ≤ X.env.alloc.top ∧
      inWindow B 8 = true ∧ B.toNat % 8 = 0 ∧ 0x10000000 ≤ B.toNat ∧ B.toNat + 8 ≤ X.env.alloc.top ∧
      M.getMem A = (Model.limbs (qw.getD k 0)).1 ∧ M.getMem (A + 8#64) = (Model.limbs (qw.getD k 0)).2 ∧
      M.getMem B = qs.getD k 0 := by
  intro A B
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have hwf := hH.wf
  unfold WinFacts at hwf
  obtain ⟨hFr, hWt, hg, -, -, hSl, -⟩ := hQ
  have hgb := hH.gb_heap hFr hWt hg
  obtain ⟨hgw, -⟩ := hWt
  rw [hg] at hgw
  obtain ⟨-, bq, bw, hbe, hq, hw, -⟩ := hgw
  obtain ⟨-, s58, s50, -⟩ := hSl
  have hk1 : k < qw.length := by omega
  have hk2 : k < qs.length := by omega
  obtain ⟨pq, hpq, q1, q2, q3, qe⟩ := pvec_elem hq (fun b hb => hgb b (by rw [hbe]; simp [hb])) hk2 (by decide)
  obtain ⟨pw, hpw, w1, w2, w3, we⟩ := pvec_elem hw (fun b hb => hgb b (by rw [hbe]; simp [hb]))
    (by rw [List.length_map]; exact hk1) (by decide)
  have e58 : M.getMem (X.sp + 88#64) = pq := by
    rw [show X.sp + 88#64 = X.at_ 0x58 from rfl, s58, ← hpq, BitVec.add_assoc]; rfl
  have e50 : M.getMem (X.sp + 80#64) = pw := by
    rw [show X.sp + 80#64 = X.at_ 0x50 from rfl, s50, ← hpw, BitVec.add_assoc]; rfl
  have hA : A = pw + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) := by simp only [A, e50, shl4_ofNat]
  have hB : B = pq + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k) := by simp only [B, e58, shl3]
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.K.byteSize] at hA hB w2 q2 we qe
  have hAn : A.toNat = pw.toNat + 16 * k := by
    rw [hA, BitVec.toNat_add, BitVec.toNat_ofNat, h64]; omega
  have hA8 : (A + 8#64).toNat = pw.toNat + 16 * k + 8 := by
    rw [BitVec.toNat_add, hAn, h64]; simp only [BitVec.toNat_ofNat]; omega
  have hBn : B.toNat = pq.toNat + 8 * k := by
    rw [hB, BitVec.toNat_add, BitVec.toNat_ofNat, h64]; omega
  refine ⟨by rw [inWindow_iff, hAn]; omega, by omega, by omega, by omega, by rw [inWindow_iff, hA8]; omega,
    by omega, by omega, by omega, by rw [inWindow_iff, hBn]; omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have := we.1
    simp only [List.getElem_map, GenF.Layouts.E.c0] at this
    rw [hA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some, ← this]; simp
  · have := we.2
    simp only [List.getElem_map, GenF.Layouts.E.c1] at this
    rw [hA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some, ← this]
  · rw [hB, qe, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]

/-- **Label 172 from G4** by stores into `R4`. -/
theorem t4_of (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E}
    {s : Model.SubspaceRust} {k : Nat} {bR bI lv : List Hole} {h : LHeap} {r R : Reg → Word} {M M' : MachineState}
    (hQF : QF X ml qs qw s bR bI r M) (hkq : k < min qw.length qs.length) (hA : AllocAt X.env.alloc M h lv)
    (hperm : lv.Perm (bR ++ bI ++ X.live)) (hfr : ∀ b ∈ bR ++ bI, b ∉ X.live)
    (hhi : h.list.hi ≤ X.τ + qδ ml s.roots.length k) (hF : FrameW (R4 X) M M') (hc : M'.code = M.code)
    (R2 : R .x2 = X.sp) (hMk : Mk R) (e68 : M'.getMem (X.at_ 0x68) = BitVec.ofNat 64 k)
    (e70 : M'.getMem (X.at_ 0x70) = (Model.limbs (tot s X.x qw qs k)).1)
    (e78 : M'.getMem (X.at_ 0x78) = (Model.limbs (tot s X.x qw qs k)).2)
    (ec0 : M'.getMem (X.at_ 0xc0) = (Model.limbs (qw.getD k 0)).1)
    (eb0 : M'.getMem (X.at_ 0xb0) = (Model.limbs (qw.getD k 0)).2) (R12 : R .x12 = qs.getD k 0)
    (R27 : R .x27 = X.regs .x13) : T4 X ml qs qw s k bR bI R M' := by
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have hx2 := hH.x2
  have hR4 : ∀ a, R4 X a → X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat := fun a ha => by
    unfold R4 at ha; omega
  refine ⟨qf_keepW hH hQF hF (fun a ha => .inl (by rw [hx2]; exact hR4 a ha)) (fun o ho h1 h2 h3 hr => ?_)
    (fun b hb x h1 h2 hr => ?_) hc R2, hMk, hkq, e68, e70, e78, ec0, eb0, R12, R27,
    ⟨h, lv, allocAt_keep hA hF fun a ha => ?_, hperm, hfr, hhi⟩⟩
  · have e := hH.at_toNat ho
    unfold R4 at hr
    omega
  · have := allocAt_block hA (hperm.symm.subset (List.mem_append_left _ hb))
    have := hR4 x hr
    omega
  · have := hR4 a ha
    constructor <;> omega

end B4

open B4

set_option rv_sym.heap true in
/-- **B4** (labels 158 to 189, 1432 to 1436): query `k`'s weight and query loaded, then `b4_tail`. -/
theorem b4_proof : B4Goal env p i L n need := by
  intro X Q ret top rest ml qs qw s k bR bI hH k5 k7 k8 r M hG
  obtain ⟨hQF, hMk, hkq, h13, h15, h14, h27, hHp⟩ := id hG
  obtain ⟨hAw, hA8, hAlo, hAhi, hBw', hB8', hBlo', hBhi', hBw, hB8, hBlo, hBhi, hq0, hq1, hqs⟩ := g4_loads hH hQF.1 hkq
  have hp := hH.2.1.hp
  have h2 : r .x2 = X.sp := hQF.1.1.1
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have hSt : X.env.Static M := hQF.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcode : M.code = X.m.code := hQF.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨h, lv, hA, hperm, hfr, hhi⟩ := hHp
  obtain ⟨m8, m18, m19, m20, m21, m22, m25⟩ := hMk
  have hR := And.intro h2 (And.intro h13 (And.intro h15 (And.intro h14 (And.intro h27 (And.intro m8 (And.intro m18
    (And.intro m19 (And.intro m20 (And.intro m21 (And.intro m22 m25))))))))))
  have kT := b4_tail hH k5 k7 k8
  unfold AtV at kT ⊢
  rv_introT hR
  rv_symTH hp stop [344]
  refine kT _ _ (t4_of hH hQF hkq hA hperm hfr hhi ?_ (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..,
      Tactic.rf_get_x22 .., Tactic.rf_get_x25 ..⟩ ?_ ?_ ?_ ?_ ?_ ?_ (Tactic.rf_get_x27 ..))
  · repeat (first | refine FrameW.setMem ?_ ?_ | exact FrameW.refl _ _)
    all_goals unfold R4; rw [hH.sp_add_toNat (by decide)]; omega
  iterate 3 · simp only [Ctx.at_]; rv_mem; rfl
  · simp only [Ctx.at_]; rv_mem; exact hq0
  · simp only [Ctx.at_]; rv_mem; exact hq1
  · rw [Tactic.rf_get_x12]; exact hqs

end Rv64mc.ProofF.Whir.GluedEval

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.b4_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.b4_proof
