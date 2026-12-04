/-
  Rv64mcFaithful.ProofF.RingSwitch2.Samp

  **What the sampling parts of `ring_switch` share** (C to F, `Defs.lean`'s map): their writes (`LowW`: the stack
  below the saved registers, the allocator's static, the heap outside the entry's blocks in use, the transcript) keep
  `Fr` and `Inp`; a block the call allocated is `Fresh`; the challenges' buffer read after its stores.

  ## Main definitions

  * `LowW`

  ## Main results

  * `at_toNat`, `not_lowW_save`, `Fr.keepL`, `Inp.keepL`, `fresh_of`, `Tr.keepCb`, `Hp.keepL`, `elist_snoc`
  * `pre_zero`, `pre_succ`, `pre_ground`, `sampAt_of`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.Parts

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Auto (AllocNew KeepA keepA_out keepA_live allocAt_setMem)

/-- **The writes of the sampling parts**: the stack below the saved registers (`top - 104`), the allocator's static,
the heap outside the entry's blocks in use, and the transcript. -/
def LowW (X : Ctx) (a : Word) : Prop :=
  StepW X.env X.live (X.at_ 0x228) a ∨
    ((X.regs .x14).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x14).toNat + GenF.Layouts.Transcript.byteSize)

section

variable {X : Ctx} {need : Nat}

/-- A frame slot's address. -/
theorem at_toNat (hX : X.Ok need) {o : Nat} (ho : o ≤ 0x290) : (X.at_ o).toNat = X.top.toNat - 0x290 + o := by
  have hr := hX.room
  have hn := hX.need_ge
  have ht := hX.win.top_le
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  simp only [Ctx.at_, Ctx.sp]
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The transcript, away from the low writes, and writable at the entry. -/
theorem tr_away (hX : X.Ok need) {r : Reg → Word} {M : MachineState} (hF : Fr X r M) :
    ((X.regs .x14).toNat + GenF.Layouts.Transcript.byteSize ≤ X.env.stackLimit.toNat ∨
      X.top.toNat ≤ (X.regs .x14).toNat) ∧
    ((X.regs .x14).toNat + GenF.Layouts.Transcript.byteSize ≤ X.env.alloc.top ∨
      X.top.toNat ≤ (X.regs .x14).toNat) ∧ (X.regs .x14).toNat + GenF.Layouts.Transcript.byteSize ≤ 0xc0000000 := by
  obtain ⟨⟨-, -, -, ⟨-, ⟨hT0, hd, -, -⟩, hot, -, -⟩, -⟩, hsp, -⟩ := hF
  have aT := away_dst hX hsp (by decide) hd hot hT0.aligned
  have h8 := hT0.aligned
  rw [hsp] at hd
  unfold DstOk at hd
  simp only [GenF.Layouts.Transcript.byteSize] at aT hd ⊢
  refine ⟨aT.1, ?_, aT.2.1⟩
  rcases hd with h | h | h <;> omega

/-- **The transcript's words as numbers**, for the executor: 8-aligned, in the stack above the top or in the heap,
and away from the stack below the top. -/
theorem tr_win {r : Reg → Word} {M : MachineState} (hF : Fr X r M) :
    (X.regs .x14).toNat % 8 = 0 ∧
    ((X.top.toNat ≤ (X.regs .x14).toNat ∧ (X.regs .x14).toNat + 360 ≤ 0xc0000000) ∨
      (X.env.alloc.bottom ≤ (X.regs .x14).toNat ∧ (X.regs .x14).toNat + 360 ≤ X.env.alloc.top)) ∧
    ((X.regs .x14).toNat + 360 ≤ X.env.stackLimit.toNat ∨ X.top.toNat ≤ (X.regs .x14).toNat) := by
  obtain ⟨⟨-, -, -, ⟨-, ⟨hT0, hd, -, -⟩, -, -⟩, -⟩, hsp, -⟩ := hF
  have h8 := hT0.aligned
  have hl := X.env.layout
  have hs := X.env.stat_le_stack
  have ho := X.env.alloc_ok.2.2.1
  rw [hsp] at hd
  unfold DstOk at hd
  simp only [GenF.Layouts.Transcript.byteSize] at hd
  refine ⟨h8, ?_, ?_⟩ <;> rcases hd with h | h | h <;> omega

/-- **A saved register's slot is no low write.** -/
theorem not_lowW_save (hX : X.Ok need) {r : Reg → Word} {M : MachineState} (hF : Fr X r M) {o : Nat}
    (h1 : 0x228 ≤ o) (h2 : o < 0x290) : ¬ LowW X (X.at_ o) := by
  have e := at_toNat hX (o := o) (by omega)
  have e2 := at_toNat hX (o := 0x228) (by omega)
  have hT := tr_away hX hF
  have hl := X.env.layout
  have hs := X.env.stat_le_stack
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  simp only [GenF.Layouts.Transcript.byteSize] at hT
  rintro (h | h)
  · exact not_stepW_hi (by omega) (by omega) h
  · simp only [GenF.Layouts.Transcript.byteSize] at h; omega

/-- **A low write misses the static data.** -/
theorem lowW_static (hX : X.Ok need) {r : Reg → Word} {M : MachineState} (hF : Fr X r M) {a : Word}
    (h : LowW X a) : a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat := by
  rcases h with h | h
  · exact h.static_apart
  · have hT := tr_away hX hF
    have hl := X.env.layout
    have ht := hX.win.top_le
    have := X.env.stackLimit.isLt
    have hr := hX.room
    simp only [GenF.Layouts.Transcript.byteSize] at hT h
    omega

/-- **A low write is in the entry's write set.** -/
theorem lowW_wr (hX : X.Ok need) {r : Reg → Word} {M : MachineState} (hF : Fr X r M) {a : Word}
    (h : LowW X a) : X.Wr a := by
  rcases h with h | h
  · have hr := hX.room
    have hn := hX.need_ge
    simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
    refine h.heapW (fun b hb _ => hb) ?_
    rw [hF.2.1, at_toNat hX (by omega)]; omega
  · exact HeapW.out (.inr h)

/-- **`Fr` through low writes.** -/
theorem Fr.keepL (hX : X.Ok need) {r R : Reg → Word} {M M' : MachineState} (hF : Fr X r M) (h2 : R .x2 = X.sp)
    (hf : FrameW (LowW X) M M') (hc : M'.code = M.code) : Fr X R M' := by
  have k := fun o (h1 : 0x228 ≤ o) (h2 : o < 0x290) => hf _ (not_lowW_save hX hF h1 h2)
  have hw := fun a (ha : LowW X a) => lowW_wr hX hF ha
  have hs := fun a (ha : LowW X a) => lowW_static hX hF ha
  obtain ⟨hP, hsp, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFM, hst, hcM⟩ := hF
  exact ⟨hP, hsp, h2, (k _ (by decide) (by decide)).trans s1, (k _ (by decide) (by decide)).trans s2,
    (k _ (by decide) (by decide)).trans s3, (k _ (by decide) (by decide)).trans s4,
    (k _ (by decide) (by decide)).trans s5, (k _ (by decide) (by decide)).trans s6,
    (k _ (by decide) (by decide)).trans s7, (k _ (by decide) (by decide)).trans s8,
    (k _ (by decide) (by decide)).trans s9, (k _ (by decide) (by decide)).trans s10,
    (k _ (by decide) (by decide)).trans s11, (k _ (by decide) (by decide)).trans s12,
    (k _ (by decide) (by decide)).trans s13, hFM.trans hf hw, X.env.static_frameW hst hf hs, hc.trans hcM⟩

/-- **`Inp` through low writes.** -/
theorem Inp.keepL (hX : X.Ok need) {r : Reg → Word} {M M' : MachineState} (hF : Fr X r M) (hI : Inp X M)
    (hin : ∀ b ∈ X.live, InHeapB X.env b) (hf : FrameW (LowW X) M M') : Inp X M' :=
  Inp.keep hX hF.1 hF.2.1 hin hI hf fun a h => h.imp (fun h => h.mono (fun b hb => hb)
    (by have := hX.room; have hn := hX.need_ge; simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
        rw [at_toNat hX (by omega)]; omega)) id

/-- **A low write keeps a ghost allocator** holding the entry's blocks in use, unless it is in the static or in a
hole: the transcript lies outside the heap or inside a block in use. -/
theorem tr_keepA {r : Reg → Word} {M : MachineState} (hF : Fr X r M) {g : LHeap}
    {lv : List Hole} (hg : GhostOk X.env.alloc g lv) (hl : ∀ b ∈ X.live, b ∈ lv) {a : Word}
    (h1 : (X.regs .x14).toNat ≤ a.toNat) (h2 : a.toNat < (X.regs .x14).toNat + GenF.Layouts.Transcript.byteSize) :
    KeepA X.env g a := by
  obtain ⟨⟨-, -, -, ⟨-, -, hot, -, -⟩, -⟩, -⟩ := hF
  simp only [GenF.Layouts.Transcript.byteSize] at hot h2
  rcases hot with h0 | ⟨h3, h4⟩ | ⟨b, hb, hb1, hb2⟩
  · omega
  · exact keepA_out hg ⟨by omega, by omega⟩
  · have hs := X.env.alloc_ok.2.2.1
    have hib : X.env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ X.env.alloc.top := by
      have := (hg.2.2.1.block b (hl b hb))
      rw [hg.1, hg.2.1] at this
      simp only [Hole.stop] at this
      exact ⟨this.2.2.2.1, this.2.2.2.2⟩
    exact keepA_live hg (by omega) (hl b hb) (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **A block the call allocated is `Fresh`**: from `AllocNew` at the entry's blocks in use, apart from the slot, the
transcript and its `Proof`, which lie outside the free heap at the entry. -/
theorem fresh_of {r : Reg → Word} {M : MachineState} (hF : Fr X r M) {g g' : LHeap}
    {τ s al q : Nat} {m : MachineState} (hN : AllocNew X.env g X.live τ s al q g' m) {n : Nat}
    (hn : alignSize s = alignSize n) (hns : n ≤ alignSize s) : Fresh X ⟨q, alignSize s⟩ n := by
  obtain ⟨⟨-, -, -, ⟨-, -, hot, hoq, -, -, hos, -⟩, -⟩, -⟩ := hF
  have hc := hN.mem.1.2.2.1
  have hlo := hN.lo
  have hhi := hN.hi
  have hs := X.env.alloc_ok.2.2.1
  have hq : (BitVec.ofNat 64 q).toNat = q := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := X.env.layout; have := X.env.staticLo.isLt; omega)]
  have ap : ∀ {x : Word} {k : Nat}, 0 < k → OffFree X.env X.live x k → Apart (BitVec.ofNat 64 q) (alignSize s) x k :=
      fun {x k} hk ho => by
    unfold Apart
    rw [hq]
    rcases ho with h0 | ⟨h3, -⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · have hd := (List.pairwise_cons.1 (List.pairwise_append.1 hc.disj).2.1).1 b hb
      unfold Disj Hole.stop at hd
      simp only at hd
      omega
  exact ⟨hN.fresh, hn, hN.al8, hlo, show q + n ≤ _ by omega, ap (by decide) hos, ap (by decide) hot, ap (by decide) hoq⟩

/-- **A word of a block the call allocated is a low write**: the block is in use beside the entry's, so apart from
them. -/
theorem cb_stepW {M : MachineState} {g : LHeap} {cb : Hole} (hA : AllocAt X.env.alloc M g (cb :: X.live))
    {sp a : Word} (h1 : cb.addr ≤ a.toNat) (h2 : a.toNat < cb.addr + cb.size) : StepW X.env X.live sp a := by
  have hc := hA.1.2.2.1
  have hb := hc.block cb (List.mem_cons_self ..)
  rw [hA.1.1, hA.1.2.1] at hb
  simp only [Hole.stop] at hb
  refine StepW.free (by omega) (by omega) fun b hbl hm => ?_
  have hd := (List.pairwise_cons.1 (List.pairwise_append.1 hc.disj).2.1).1 b hbl
  unfold Disj Hole.stop at hd
  simp only [Hole.Mem, Hole.stop] at hm
  omega

/-- **The transcript at a cut kept** by writes on the stack below the top and in a block the call allocated. -/
theorem Tr.keepCb (hX : X.Ok need) {r : Reg → Word} {M M' : MachineState} (hF : Fr X r M) {g : LHeap}
    {cb : Hole} (hA : AllocAt X.env.alloc M g (cb :: X.live)) {t' : Model.TState} (hT : Tr X t' M) {W : Word → Prop}
    (hf : FrameW W M M') (hW : ∀ a, W a → (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) ∨
      (cb.addr ≤ a.toNat ∧ a.toNat < cb.addr + cb.size)) : Tr X t' M' :=
  Tr.keep hX hF.1 hF.2.1 (live_in hA fun b hb => List.mem_cons_of_mem _ hb) hT hf fun a ha => by
    rcases hW a ha with h | h
    · exact StepW.stack h.1 h.2
    · exact cb_stepW hA h.1 h.2

/-- **The ghost allocator at a cut kept** by writes on the stack below the top, in the transcript, or in a block in
use. -/
theorem Hp.keepL {r : Reg → Word} {M M' : MachineState} (hF : Fr X r M) {lv : List Hole} {δ : Nat}
    (hH : Hp X M lv δ) (hl : ∀ b ∈ X.live, b ∈ lv) {W : Word → Prop} (hf : FrameW W M M')
    (hW : ∀ a, W a → (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) ∨
      ((X.regs .x14).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x14).toNat + GenF.Layouts.Transcript.byteSize) ∨
      ∃ b ∈ lv, b.addr ≤ a.toNat ∧ a.toNat < b.addr + b.size) : Hp X M' lv δ := by
  obtain ⟨h, hA, hhi⟩ := hH
  have hs := X.env.stat_le_stack
  have hl2 := X.env.layout
  have hok := X.env.alloc_ok.2.2.1
  refine ⟨h, Rv64mc.ProofF.Auto.allocAt_frame hA hf fun a ha => ?_, hhi⟩
  rcases hW a ha with h1 | h1 | ⟨b, hb, hb1, hb2⟩
  · exact keepA_out hA.1 ⟨by omega, by omega⟩
  · exact tr_keepA hF hA.1 hl h1.1 h1.2
  · have hib := InHeapB.of_canon hA hb
    unfold InHeapB at hib
    exact keepA_live hA.1 (by omega) hb (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **Two stores past a list of `E`s** extend it by one, the stores' addresses given as numbers. -/
theorem elist_snoc {M : MachineState} {p a0 a1 : Word} {xs : List (Word × Word)} {x : Word × Word}
    (h : EListAtH M p xs) (hn : p.toNat + 16 * (xs.length + 1) < 2 ^ 64)
    (ha0 : a0.toNat = p.toNat + 16 * xs.length) (ha1 : a1.toNat = p.toNat + 16 * xs.length + 8) :
    EListAtH ((M.setMem a0 x.1).setMem a1 x.2) p (xs ++ [x]) := by
  refine ⟨by simp only [GenF.Layouts.E.byteSize, List.length_append, List.length_singleton]; omega,
    fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  have e : ∀ c : Nat, c < 16 → (p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 c).toNat = p.toNat + 16 * k + c :=
    fun c hc => by rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1]
  rcases Nat.lt_or_ge k xs.length with hk' | hk'
  · rw [List.getElem_append_left hk']
    obtain ⟨h0, h1⟩ := h.2 k hk'
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at h0 h1
    have e0 := e 0 (by decide)
    have e1 := e 8 (by decide)
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), h0]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), h1]
  · obtain rfl : k = xs.length := by omega
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    have g0 : ∀ y : Word, y.toNat = a0.toNat → ((M.setMem a0 x.1).setMem a1 x.2).getMem y = x.1 := fun y hy => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), BitVec.eq_of_toNat_eq hy,
        MachineState.getMem_setMem_eq]
    have g1 : ∀ y : Word, y.toNat = a1.toNat → ((M.setMem a0 x.1).setMem a1 x.2).getMem y = x.2 := fun y hy => by
      rw [BitVec.eq_of_toNat_eq hy, MachineState.getMem_setMem_eq]
    exact ⟨g0 _ (by rw [e 0 (by decide), ha0]; rfl), g1 _ (by rw [e 8 (by decide), ha1])⟩

/-- **The Model's prefix before any sample**: `grind_check`'s state. -/
theorem pre_zero {X : Ctx} {t1 : Model.TState} (h : (Model.TM.grindCheck 13).run X.t = some ((), t1)) :
    pre X 0 = some ([], t1) := by
  simp [pre, h, Model.TM.samples]

/-- **One more sample**: `Model.samples_snoc` after `grind_check`. -/
theorem pre_succ {X : Ctx} {k : Nat} {chs : List LeanVM.Parameters.E} {t' : Model.TState}
    (h : pre X k = some (chs, t')) :
    pre X (k + 1) = some (chs ++ [t'.sponge.sample.1], { t' with sponge := t'.sponge.sample.2 }) := by
  unfold pre at h ⊢
  simp only [StateT.run_bind] at h ⊢
  rcases hg : (Model.TM.grindCheck 13).run X.t with _ | ⟨⟨⟩, t1⟩
  · simp [hg] at h
  · simp only [hg] at h ⊢
    exact Model.samples_snoc k h

/-- **No challenge waits after a sample.** -/
theorem sample_ground (r : Model.SpongeRust) : r.sample.2.ground = none := by
  rcases h : r.ground with _ | c
  · rw [Proof.Transcript.Sample.sample_none h]; simp only [Model.SpongeRust.duplex]; exact h
  · rw [Proof.Transcript.Sample.sample_some h]

/-- **No challenge waits after the first sample.** -/
theorem pre_ground {X : Ctx} {j : Nat} {chs : List LeanVM.Parameters.E} {t' : Model.TState}
    (h : pre X (j + 1) = some (chs, t')) : t'.sponge.ground = none := by
  rcases hg : (Model.TM.grindCheck 13).run X.t with _ | ⟨⟨⟩, t1⟩
  · simp [pre, hg] at h
  obtain ⟨xs, tj, hj, -⟩ := Model.samples_some j t1
  have hp : pre X j = some (xs, tj) := by simp [pre, hg, hj]
  rw [pre_succ hp, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact sample_ground _

/-- **`SampAt k` from its parts.** -/
theorem sampAt_of (hX : X.Ok need) {k : Nat} {r R : Reg → Word} {M M' : MachineState} (hF : Fr X r M)
    (hI : Inp X M) (hin : ∀ b ∈ X.live, InHeapB X.env b) (hf : FrameW (LowW X) M M') (hc : M'.code = M.code)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 15) {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb : Hole}
    (hR : R .x2 = X.sp ∧ R .x18 = X.regs .x10 ∧ R .x20 = X.regs .x11 ∧ R .x21 = X.regs .x13 ∧
      R .x22 = X.regs .x14 ∧ R .x23 = X.regs .x12 ∧ R .x9 = 0xa0002008#64 ∧ R .x19 = 0xa0002010#64 ∧
      R .x26 = BitVec.ofNat 64 cb.addr ∧ (9 ≤ k → R .x8 = R .x26 + 0x80#64))
    (hC : Ch X M' k chs t' cb) (hH : Hp X M' (cb :: X.live) (alignSize 256)) : SampAt X k R M' := by
  obtain ⟨h2, h18, h20, h21, h22, h23, h9, h19, h26, h8⟩ := hR
  exact ⟨Fr.keepL hX hF h2 hf hc, Inp.keepL hX hF hI hin hf, ⟨h18, h20, h21, h22, h23⟩, hk1, hk2, h9, h19,
    chs, t', cb, hC, h26, h8, hH⟩

end

end Rv64mc.ProofF.RingSwitch2
