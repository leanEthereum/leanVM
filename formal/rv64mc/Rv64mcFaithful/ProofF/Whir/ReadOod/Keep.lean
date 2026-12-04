/-
  Rv64mcFaithful.ProofF.Whir.ReadOod.Keep

  **Where `read_ood`'s data lie, and what its writes keep**, for R0 and R1: the frame below the entry's `sp`, the
  transcript on the caller's stack or in the heap (`tr_place`), the samples' buffer in a block the function owns, in
  no block in use at entry (`own_byte`, `off_own`). From them: the frame `Fr` kept by a write set inside the entry's
  and outside the frame (`fr_keepT`), the buffer's elements kept or one more appended (`elist_keepT`, `elist_snoc`).

  ## Main definitions

  * `StashR`, `TW`

  ## Main results

  * `tslot`, `sp_toNat`, `at_toNat`, `tr_place`, `tr_win`, `tr_al`, `own_byte`, `off_own`
  * `fr_keepT`, `elist_keepT`, `elist_snoc`
  * `tr_bs`, `proofAddr_set`, `tr_take`, `tr_clear`, `tr_duplex`: the inlined sample's transcript steps
  * `tw_keep`: what a write in the callee's stack and the transcript keeps
-/

import Rv64mcFaithful.ProofF.Whir.ReadOod.Lemmas
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block

namespace Rv64mc.ProofF.Whir.ReadOod

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open Rv64mc.GenF.Verifier.ReadOod (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat} {X : Ctx}
  {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}

/-- Facts a run does not read, kept out of the executor's closers. -/
@[irreducible] def StashR (q : Prop) : Prop := q

theorem StashR.mk {q : Prop} (h : q) : StashR q := by unfold StashR; exact h

theorem StashR.out {q : Prop} (h : StashR q) : q := by unfold StashR at h; exact h

/-! ## Where things lie -/

/-- The contract's `Pre` at the entry. -/
theorem tslot (hE : Entry X need ret top) :
    TranscSlotPre X.env X.live X.bs (X.regs .x2) (X.regs .x11) (X.regs .x10) GenF.Layouts.ResultVecEE.byteSize X.t
      X.m :=
  hE.1.2.2.2.1.1.2

theorem sp_toNat (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) :
    X.sp.toNat = (X.regs .x2).toNat - 96 ∧ X.env.stackLimit.toNat + 96 ≤ (X.regs .x2).toNat ∧
      (X.regs .x2).toNat ≤ 0xc0000000 := by
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hroom := F.room
  have htl := F.win.top_le
  rw [hx2]
  refine ⟨?_, by omega, htl⟩
  unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 96) rfl (by omega)

theorem at_toNat (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {o : Nat} (ho : o < 96) :
    (X.at_ o).toNat = X.sp.toNat + o := by
  obtain ⟨h1, h2, h3⟩ := sp_toNat F hE
  unfold Ctx.at_
  rw [toNat_add_ofNat (by omega)]

/-- **The transcript's 360 bytes** lie on the caller's stack, at or above the entry's `sp`, or in the heap. -/
theorem tr_place (hE : Entry X need ret top) :
    ((X.regs .x2).toNat ≤ (X.regs .x11).toNat ∧ (X.regs .x11).toNat + 360 ≤ 0xc0000000) ∨
      (X.env.alloc.bottom ≤ (X.regs .x11).toNat ∧ (X.regs .x11).toNat + 360 ≤ X.env.alloc.top) := by
  have hd := (tslot hE).2.1.2.1
  unfold DstOk at hd
  simp only [GenF.Layouts.Transcript.byteSize] at hd
  omega

/-- **A word of the transcript** is in a window. -/
theorem tr_win (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {c : Nat} (hc : c + 8 ≤ 360) :
    inWindow (X.regs .x11 + BitVec.ofNat 64 c) 8 = true ∧
      (X.regs .x11 + BitVec.ofNat 64 c).toNat = (X.regs .x11).toNat + c := by
  have hpl := tr_place hE
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  obtain ⟨hs1, hs2, hs3⟩ := sp_toNat F hE
  have e : (X.regs .x11 + BitVec.ofNat 64 c).toNat = (X.regs .x11).toNat + c := toNat_add_ofNat (by omega)
  refine ⟨inWindow_iff.2 ?_, e⟩
  rw [e]
  omega

/-- The transcript is 8-aligned. -/
theorem tr_al {M : MachineState} {t : Model.TState} (hT : Tr X M t) : (X.regs .x11).toNat % 8 = 0 := by
  have := (TranscriptStep.sponge0 hT.1).aligned
  simpa [Layouts.Sponge.byteAlign] using this

/-- **A byte of a block the function owns** is in the heap and in no block in use at entry. -/
theorem own_byte {M : MachineState} {g : LHeap} {lv own : List Hole} (hA : AllocAt X.env.alloc M g lv)
    (hp : lv.Perm (own ++ X.live)) (hfr : ∀ b ∈ own, b ∉ X.live) {b : Hole} (hb : b ∈ own) {x : Nat}
    (hm : b.Mem x) : X.env.alloc.bottom ≤ x ∧ x < X.env.alloc.top ∧ ∀ b0 ∈ X.live, ¬ b0.Mem x := by
  have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ hb)
  obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl
  simp only [Hole.Mem, Hole.stop] at hm
  refine ⟨by omega, by omega, fun b0 hb0 hm0 => ?_⟩
  have hb0l : b0 ∈ lv := hp.symm.subset (List.mem_append_right _ hb0)
  have he : b = b0 := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hbl) (List.mem_append_right _ hb0l)
    (x := x) (by simp only [Hole.Mem, Hole.stop]; omega) hm0
  exact hfr b hb (he ▸ hb0)

/-- **A region off the free heap** (`OffFree`) meets no block the function owns. -/
theorem off_own {M : MachineState} {g : LHeap} {lv own : List Hole} (hA : AllocAt X.env.alloc M g lv)
    (hp : lv.Perm (own ++ X.live)) (hfr : ∀ b ∈ own, b ∉ X.live) {a : Word} {k : Nat}
    (hO : OffFree X.env X.live a k) {b : Hole} (hb : b ∈ own) {x : Nat} (h1 : a.toNat ≤ x) (h2 : x < a.toNat + k)
    (hm : b.Mem x) : False := by
  obtain ⟨c1, c2, c3⟩ := own_byte hA hp hfr hb hm
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  rcases hO with h | ⟨h, -⟩ | ⟨b', hb', h5, h6⟩
  · omega
  · omega
  · exact c3 b' hb' ⟨by omega, by simp only [Hole.stop]; omega⟩

/-! ## The frame kept -/

/-- **`Fr` kept** by a change inside the entry's write set and outside the frame (`[sp, sp + 0x60)`), with `sp`,
`s8` to `s11`, the static data and the code as stated. -/
theorem fr_keepT (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {r r' : Reg → Word}
    {M M' : MachineState} {W : Word → Prop} (hFr : Fr X r M) (hf : FrameW W M M')
    (hW : ∀ a, W a → X.Wr a ∧ (a.toNat < X.sp.toNat ∨ (X.regs .x2).toNat ≤ a.toNat))
    (h2 : r' .x2 = X.sp) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26)
    (h27 : r' .x27 = r .x27) (hst : X.env.Static M') (hc : M'.code = M.code) : Fr X r' M' := by
  obtain ⟨hs1, hs2, hs3⟩ := sp_toNat F hE
  have sl : ∀ o, o < 96 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hf.getMem fun hw => by
    have := (hW _ hw).2
    rw [at_toNat F hE ho] at this
    omega
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, g24, g25, g26, g27, hFW, -, hC⟩ := hFr
  exact ⟨h2, (sl _ (by decide)).trans f1, (sl _ (by decide)).trans f2, (sl _ (by decide)).trans f3,
    (sl _ (by decide)).trans f4, (sl _ (by decide)).trans f5, (sl _ (by decide)).trans f6,
    (sl _ (by decide)).trans f7, (sl _ (by decide)).trans f8, (sl _ (by decide)).trans f9, h24.trans g24,
    h25.trans g25, h26.trans g26, h27.trans g27, hFW.trans hf fun a ha => (hW a ha).1, hst, hc.trans hC⟩

/-! ## The buffer's elements -/

/-- **Elements kept** by a memory that keeps their words. -/
theorem elist_keepT {M M' : MachineState} {a : Word} {es : List (Word × Word)} (h : EListAtH M a es)
    (hk : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 16 * es.length → M'.getMem x = M.getMem x) :
    EListAtH M' a es := by
  obtain ⟨hb, he⟩ := h
  simp only [GenF.Layouts.E.byteSize] at hb
  refine ⟨hb, fun j hj => ?_⟩
  obtain ⟨h0, h1⟩ := he j hj
  have e0 : (a + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) + BitVec.ofNat 64 GenF.Layouts.E.c0).toNat =
      a.toNat + 16 * j := by
    simp only [GenF.Layouts.E.c0, GenF.Layouts.E.byteSize, BitVec.add_zero]; exact toNat_add_ofNat (by omega)
  have e1 : (a + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) + BitVec.ofNat 64 GenF.Layouts.E.c1).toNat =
      a.toNat + 16 * j + 8 := by
    simp only [GenF.Layouts.E.c1, GenF.Layouts.E.byteSize]
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  exact ⟨(hk _ (by omega) (by omega)).trans h0, (hk _ (by omega) (by omega)).trans h1⟩

/-- **One more element stored** after `es`: its two limbs at `a + 16 |es|` and `+ 8`. -/
theorem elist_snoc {M : MachineState} {a : Word} {es : List (Word × Word)}
    (ha : a.toNat + 16 * (es.length + 1) < 2 ^ 64) (h : EListAtH M a es) (e : Word × Word) :
    EListAtH ((M.setMem (a + BitVec.ofNat 64 (16 * es.length)) e.1).setMem
      (a + BitVec.ofNat 64 (16 * es.length + 8)) e.2) a (es ++ [e]) := by
  have et : ∀ c, c < 16 * (es.length + 1) → (a + BitVec.ofNat 64 c).toNat = a.toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  have ec0 : ∀ j, a + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) + BitVec.ofNat 64 GenF.Layouts.E.c0 =
      a + BitVec.ofNat 64 (16 * j) := fun j => by
    simp only [GenF.Layouts.E.c0, GenF.Layouts.E.byteSize, BitVec.add_zero]
  have ec1 : ∀ j, a + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) + BitVec.ofNat 64 GenF.Layouts.E.c1 =
      a + BitVec.ofNat 64 (16 * j + 8) := fun j => by
    simp only [GenF.Layouts.E.c1, GenF.Layouts.E.byteSize]; rw [BitVec.add_assoc, BitVec.ofNat_add]
  have nt : ∀ x y : Word, x.toNat ≠ y.toNat → x ≠ y := fun x y h he => h (he ▸ rfl)
  refine ⟨by simp only [GenF.Layouts.E.byteSize, List.length_append, List.length_singleton]; omega,
    fun j hj => ?_⟩
  simp only [List.length_append, List.length_singleton] at hj
  simp only [EAtH, ec0, ec1]
  rcases Nat.lt_or_ge j es.length with hj' | hj'
  · obtain ⟨h0, h1⟩ := h.2 j hj'
    simp only [ec0, ec1] at h0 h1
    rw [List.getElem_append_left hj']
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (nt _ _ (by rw [et _ (by omega), et _ (by omega)]; omega)),
        MachineState.getMem_setMem_ne (nt _ _ (by rw [et _ (by omega), et _ (by omega)]; omega))]
      exact h0
    · rw [MachineState.getMem_setMem_ne (nt _ _ (by rw [et _ (by omega), et _ (by omega)]; omega)),
        MachineState.getMem_setMem_ne (nt _ _ (by rw [et _ (by omega), et _ (by omega)]; omega))]
      exact h1
  · have hje : j = es.length := by omega
    subst hje
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine ⟨?_, MachineState.getMem_setMem_eq⟩
    rw [MachineState.getMem_setMem_ne (nt _ _ (by rw [et _ (by omega), et _ (by omega)]; omega)),
      MachineState.getMem_setMem_eq]

/-! ## The transcript's steps (as `StackedOpening/PA1.lean`'s, at the transcript in `a1`) -/

open Rv64mc.Spec.Transcript (SpongeAt Apart) in
/-- The proof's blocks lie apart from the transcript. -/
theorem tr_bs (hE : Entry X need ret top) {M : MachineState} {t : Model.TState} (hT : Tr X M t) :
    ∀ b ∈ X.bs, b.addr + b.size ≤ (X.regs .x11).toNat ∨
      (X.regs .x11).toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr := fun b hb => by
  have h1 := (tslot hE).2.1.2.2.2 b hb
  have := hT.1.proof.heap b hb
  unfold InHeapB at this
  unfold Apart at h1
  have hl := X.env.layout
  have := X.env.stackLimit.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-- `proofAddr` kept by a store at the transcript's first word. -/
theorem proofAddr_set {M : MachineState} {t : Model.TState} (hT : Tr X M t) (v : Word) :
    proofAddr (M.setMem (X.regs .x11) v) (X.regs .x11) = proofAddr M (X.regs .x11) := by
  have hn := hT.1.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  unfold proofAddr
  rw [MachineState.getMem_setMem_ne fun e => by
    have := congrArg BitVec.toNat e
    rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] at this
    simp only [GenF.Layouts.Transcript.proof] at this
    omega]

/-- **The waiting challenge taken**: its limbs at `0x8`, `0x10`, the transcript at the Model's next state after the
tag's store. -/
theorem tr_take (hE : Entry X need ret top) {M : MachineState} {t : Model.TState} {e : E} (hT : Tr X M t)
    (hg : t.sponge.ground = some e) :
    M.getMem (X.regs .x11 + 8#64) = (Model.limbs t.sponge.sample.1).1 ∧
    M.getMem (X.regs .x11 + 16#64) = (Model.limbs t.sponge.sample.1).2 ∧
    Tr X (M.setMem (X.regs .x11) 0#64) { t with sponge := t.sponge.sample.2 } := by
  obtain ⟨-, h8, h16, hT'⟩ := hT.1.sample_take (tr_bs hE hT) hg
  exact ⟨h8, h16, hT', (proofAddr_set hT _).trans hT.2⟩

/-- **The tag cleared where no challenge waits** keeps `Tr`. -/
theorem tr_clear (hE : Entry X need ret top) {M : MachineState} {t : Model.TState} (hT : Tr X M t)
    (hg : t.sponge.ground = none) : Tr X (M.setMem (X.regs .x11) 0#64) t :=
  ⟨hT.1.take_none (tr_bs hE hT) hg, (proofAddr_set hT _).trans hT.2⟩

open Rv64mc.Spec.Transcript (SpongeAt) in
/-- **`duplex` from the frame on the caller's transcript** where no challenge waits: the challenge in lanes `0`, `1`
and the transcript at the Model's next state. -/
theorem tr_duplex (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {M m1 : MachineState}
    {t : Model.TState} (hT : Tr X M t) (hg : t.sponge.ground = none)
    (hs : SpongeAt m1 (X.regs .x11) t.sponge.duplex)
    (hf : FrameW (StackW X.env X.sp fun a => (X.regs .x11).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x11).toNat + GenF.Layouts.Sponge.byteSize) M m1) :
    m1.getMem (X.regs .x11 + 24#64) = (Model.limbs t.sponge.sample.1).1 ∧
    m1.getMem (X.regs .x11 + 32#64) = (Model.limbs t.sponge.sample.1).2 ∧
    Tr X m1 { t with sponge := t.sponge.sample.2 } := by
  obtain ⟨hs1, hs2, hs3⟩ := sp_toNat F hE
  have hpl := tr_place hE
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  have hn := hT.1.nowrap
  have hR := (tslot hE).2.1.2.2.1
  rw [← hT.2] at hR
  unfold ReadOk at hR
  have hl := X.env.layout
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Proof.byteSize] at hn hR ⊢
  have e328 : (X.regs .x11 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = (X.regs .x11).toNat + 328 :=
    toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)
  have hpa : proofAddr m1 (X.regs .x11) = proofAddr M (X.regs .x11) := hf _ fun h => by
    simp only [StackW, GenF.Layouts.Sponge.byteSize] at h
    rw [e328] at h
    omega
  have hT1 := hT.1.of_duplex (tr_bs hE hT) hs hf (by simp only [GenF.Layouts.Transcript.byteSize]; omega) (by
    rcases hR with h | ⟨-, h | h⟩
    · simp at h
    · exact .inl (by simp only [GenF.Layouts.Proof.byteSize]; omega)
    · exact .inr (by omega))
  obtain ⟨h24, h32, hT2⟩ := hT1.sample_squeeze hg
  exact ⟨h24, h32, hT2, hpa.trans hT.2⟩

/-- **`duplex`'s write set at the frame's `sp`** (its stack and the transcript) as `fr_keepT` and the allocator
need it. -/
def TW (X : Ctx) (a : Word) : Prop :=
  (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
    ((X.regs .x11).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x11).toNat + GenF.Layouts.Transcript.byteSize)

/-- **What a write inside the frame's callee stack and the transcript keeps**: the frame, the ghost allocator with
the function's blocks, the buffer's elements. -/
theorem tw_keep (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) {r r' : Reg → Word}
    {M M' : MachineState} {bP : List Hole} {δ : Nat} (hFr : Fr X r M) (hHp : Hp X M bP δ) (hf : FrameW (TW X) M M')
    (h2 : r' .x2 = X.sp) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26)
    (h27 : r' .x27 = r .x27) (hst : X.env.Static M') (hc : M'.code = M.code) :
    Fr X r' M' ∧ Hp X M' bP δ ∧ ∀ {cap : Nat} {ptr : Word} {zs : List E}, BodyE M cap ptr zs bP →
      BodyE M' cap ptr zs bP := by
  obtain ⟨hs1, hs2, hs3⟩ := sp_toNat F hE
  have hpl := tr_place hE
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hOT := (tslot hE).2.2.1
  obtain ⟨g, lv, hA, hp, hfr, hhi⟩ := hHp
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  refine ⟨fr_keepT F hE hFr hf (fun a ha => ?_) h2 h24 h25 h26 h27 hst hc, ⟨g, lv, ?_, hp, hfr, hhi⟩, ?_⟩
  · rcases ha with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
    · exact ⟨HeapW.stack h1 (by omega), .inl h1'⟩
    · simp only [GenF.Layouts.Transcript.byteSize] at h1'
      exact ⟨HeapW.out (.inr ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩), by omega⟩
  · refine Auto.allocAt_frame hA hf fun a ha => ?_
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Auto.keepA_out hA.1 ⟨by omega, by omega⟩
    · simp only [GenF.Layouts.Transcript.byteSize] at h2 hOT
      rcases hOT with h | ⟨h3, h4⟩ | ⟨b, hb, h3, h4⟩
      · omega
      · exact Auto.keepA_out hA.1 ⟨by omega, by omega⟩
      · have hm := hA.1.2.2.1.mem (List.mem_append_right _ (hlv b hb))
        have e1 := hA.1.1
        have e2 := hA.1.2.1
        simp only [Hole.stop] at hm
        exact Auto.keepA_live hA.1 (by omega) (hlv b hb) (by simp only [Hole.Mem, Hole.stop]; omega)
  · intro cap ptr zs hB
    obtain ⟨hlen, hbd, hBf, hEl⟩ := hB
    refine ⟨hlen, hbd, hBf, elist_keepT hEl fun x h1 h2 => hf.getMem fun hw => ?_⟩
    simp only [List.length_map] at h2
    simp only [GenF.Layouts.E.byteSize] at hBf
    rcases hBf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · have : zs.length = 0 := by omega
      omega
    have hsz := le_alignSize (16 * cap)
    have hbm : b.Mem x.toNat := ⟨by omega, by simp only [Hole.stop]; omega⟩
    obtain ⟨c1, c2, c3⟩ := own_byte hA hp hfr (List.mem_singleton_self _) hbm
    rcases hw with ⟨h3, -⟩ | ⟨h3, h4⟩
    · omega
    · exact off_own hA hp hfr hOT (List.mem_singleton_self _) h3 h4 hbm

end Rv64mc.ProofF.Whir.ReadOod
