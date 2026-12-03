/-
  Rv64mcFaithful.ProofF.Transcript.Merkle.Entry

  **`merkle`'s entry** (part 1, labels 0 to 82, 319 to 324, 340 to 344, 370 to 373): the prologue's thirteen saves
  (`Pro` at label 14), `log2_strict` (`Err` code `1`), the phase (`Err` code `4` where it is missing; the opening
  offset stored at label 33), the tree's height by the de Bruijn table, the shape loop (`Err` code `5`), the count
  and the position loop (`Err` code `6`), then the unchecked branch to `Coll`, the checked empty phase's header to
  the epilogue, or the frame's fixed words to `PathAt 0`. Every `Err` exit stores at the slot (labels 322 to 324)
  and reaches the epilogue with `RetS` (`err_exit`); its `ErrSlot` is a lemma of its own (`errSlot1` .. `errSlot6`,
  WFcommon rule 18).

  ## Main definitions

  * `Pro`, `Mid`, `Sh`, `Shp`, `Pos`, `Acc`: the internal cuts at labels 14, 36, 55, 48, 60 and 69
  * `Stk`: the frame's words below the saves, with its keep lemmas

  ## Main results

  * `pro_ok`, `err_exit`, `phase_ok`, `height_ok`, `shape_step`, `shape_ok`, `count_ok`, `pos_step`, `pos_ok`,
    `acc_ok`, `entry_ok`
  * the Model's `none` and `errCode` at each exit: `run_none1` .. `run_none6`, `errCode1` .. `errCode6`,
    `errSlot1` .. `errSlot6`
-/

import Rv64mcFaithful.ProofF.Transcript.Merkle.Collect
import Rv64mc.Proof.Transcript.MerkleP.Entry
import Rv64mc.Proof.Transcript.MerkleP.Loops

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Transcript.NextScalars (Cx savesMem savesMem_saves savesMem_frame)
open Rv64mc.GenF.Verifier.Transcript.Transcript.Merkle (Link tmpl)

variable {X : Ctx} {need : Nat}

/-! ## The prologue -/

/-- **After the prologue** (label 14): the arguments, the frame, the heap, the transcript at the entry's state, the
root and the queries in memory. -/
def Pro (X : Ctx) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x10 = X.regs .x10 ∧ R .x11 = X.regs .x11 ∧ R .x12 = X.regs .x12 ∧ R .x13 = X.regs .x13 ∧
    R .x14 = X.regs .x14 ∧ R .x15 = X.regs .x15 ∧ R .x16 = X.regs .x16 ∧ Fr X R M ∧ Hp X M ∧
    TranscriptAtH X.env M (X.regs .x11) X.t X.bs ∧ proofAddr M (X.regs .x11) = X.q ∧
    DigestAtH M (X.regs .x12) X.root ∧ WordsAt M (X.regs .x14) X.qs

/-- **What the saves keep**: the frame, the heap, the transcript, the root and the queries. -/
theorem pro_of (O : X.Ok need) (hP : Pre X.env X.t X.bs X.root X.qs X.live [] X.τ X.regs X.m) (H : Hp X X.m)
    (h2 : X.regs .x2 = X.top) (hst : X.env.Static X.m) {R : Reg → Word} (r2 : R .x2 = X.sp) :
    Fr X R (savesMem X.m (X.regs .x1) X.top X.regs) ∧ Hp X (savesMem X.m (X.regs .x1) X.top X.regs) ∧
      TranscriptAtH X.env (savesMem X.m (X.regs .x1) X.top X.regs) (X.regs .x11) X.t X.bs ∧
      proofAddr (savesMem X.m (X.regs .x1) X.top X.regs) (X.regs .x11) = X.q ∧
      DigestAtH (savesMem X.m (X.regs .x1) X.top X.regs) (X.regs .x12) X.root ∧
      WordsAt (savesMem X.m (X.regs .x1) X.top X.regs) (X.regs .x14) X.qs := by
  have hroom := O.room'
  have hk : FrameW (StackW X.env X.top fun _ => False) X.m (savesMem X.m (X.regs .x1) X.top X.regs) :=
    savesMem_frame (by omega)
  have hw := O.win.winFacts
  unfold WinFacts at hw
  obtain ⟨h, hA, hhi⟩ := H
  have C := NextScalars.cx_of O.win (by omega) O.align h2 hA.1 hP.2.1
  have hT := hP.2.1.2.1.1
  have hAst := C.ast
  have hQs := C.qs
  have hQ8 := C.q8
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ :=
    savesMem_saves (m := X.m) (ret := X.regs .x1) (top := X.top) (regs := X.regs)
  have hFW : FrameW X.Wr X.m (savesMem X.m (X.regs .x1) X.top X.regs) := hk.mono fun a ha => by
    rcases ha with ⟨h1, h2'⟩ | h
    · exact HeapW.stack h1 (by rw [h2]; exact h2')
    · exact h.elim
  have hcode : (savesMem X.m (X.regs .x1) X.top X.regs).code = X.m.code := by
    simp only [savesMem, MachineState.code_setMem]
  have hpa : proofAddr (savesMem X.m (X.regs .x1) X.top X.regs) (X.regs .x11) = X.q := hk _ fun h => by
    rcases h with ⟨h1, h2'⟩ | h
    · have hAn := hT.nowrap
      simp only [GenF.Layouts.Transcript.byteSize] at hAn
      simp only [GenF.Layouts.Transcript.proof] at h1 h2'
      rw [toNat_add_ofNat (by omega)] at h1 h2'
      omega
    · exact h
  have hRd : ReadOk X.env X.top (X.regs .x12) 32 := h2 ▸ hP.2.2.2.1.1
  have hQd : ReadOk X.env X.top (X.regs .x14) (GenF.Layouts.K.byteSize * X.qs.length) := h2 ▸ hP.2.2.2.2.2.2.2.1.1
  refine ⟨⟨hP, h2, r2, by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s1,
    by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s2, by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s3,
    by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s4, by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s5,
    by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s6, by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s7,
    by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s8, by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s9,
    by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s10, by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s11,
    by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s12, by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s13,
    hFW, X.env.static_frameW hst hk fun a ha => ha.elim (fun h => by have := h.1; omega) fun h => h.elim, hcode⟩,
    ⟨h, Auto.allocAt_frame hA hk fun a ha => by
      rcases ha with ⟨h1, h2'⟩ | h
      · exact Auto.keepA_out hA.1 (by omega)
      · exact h.elim, hhi⟩, ?_, hpa, ?_, ?_⟩
  · refine hT.keep hk (fun x h1 h2' h => ?_) (fun x h1 h2' h => ?_) fun b hb x h1 h2' h => ?_
    · rcases h with ⟨h3, h4⟩ | h
      · simp only [GenF.Layouts.Transcript.byteSize] at h2'; omega
      · exact h
    · rcases h with ⟨h3, h4⟩ | h
      · rw [show proofAddr X.m (X.regs .x11) = X.m.getMem (X.regs .x11 + 328#64) from rfl] at h1 h2'
        simp only [GenF.Layouts.Proof.byteSize] at h2'
        omega
      · exact h
    · rcases h with ⟨h3, h4⟩ | h
      · have := hT.proof.heap b hb; unfold InHeapB at this; omega
      · exact h
  · obtain ⟨hl, hb⟩ := hP.2.2.1
    have hb1 := hb.1
    rw [hl] at hb1
    change _ + 32 < _ at hb1
    refine ⟨hl, hb.keep fun j hj => getByte_congr (hk _ fun h => ?_)⟩
    rw [hl] at hj
    change j < 32 at hj
    rcases h with ⟨h3, h4⟩ | h
    · rw [toNat_alignToDword, toNat_add_ofNat (by omega)] at h3 h4
      rcases hRd with h0 | ⟨-, h0 | h0⟩
      · omega
      · omega
      · omega
    · exact h
  · refine hP.2.2.2.2.2.1.keep fun y hy => hk _ fun h => ?_
    unfold InRange at hy
    rcases h with ⟨h3, h4⟩ | h
    · rcases hQd with h0 | ⟨-, h0 | h0⟩
      · simp only [GenF.Layouts.K.byteSize] at h0; omega
      · simp only [GenF.Layouts.K.byteSize] at h0; omega
      · omega
    · exact h

set_option rv_sym.heap true in
/-- **The prologue** (labels 0 to 13): the thirteen saves, to `Pro`. -/
theorem pro_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    (hP : Pre X.env X.t X.bs X.root X.qs X.live [] X.τ X.regs X.m) (H : Hp X X.m) (h2 : X.regs .x2 = X.top)
    (hst : X.env.Static X.m) {Q : State rvIsa → Prop} {rest : List Frame}
    (hpro : ∀ R M, Pro X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, X.regs .x1, X.top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, X.regs .x1, X.top⟩ :: rest, X.regs, X.m⟩ := by
  have hW := O.win
  have hroom := O.room'
  have hal := O.align
  have h2' := h2
  rv_introT h2
  rv_symTH hp stop [28]
  obtain ⟨F, H', T, hq, hR, hQ⟩ := pro_of O hP H h2' hst (R := Tactic.rf (X.regs .x0) (X.regs .x1)
    (X.top + 18446744073709551232#64) (X.regs .x3) (X.regs .x4) (X.regs .x5) (X.regs .x6) (X.regs .x7) (X.regs .x8)
    (X.regs .x9) (X.regs .x10) (X.regs .x11) (X.regs .x12) (X.regs .x13) (X.regs .x14) (X.regs .x15) (X.regs .x16)
    (X.regs .x17) (X.regs .x18) (X.regs .x19) (X.regs .x20) (X.regs .x21) (X.regs .x22) (X.regs .x23) (X.regs .x24)
    (X.regs .x25) (X.regs .x26) (X.regs .x27) (X.regs .x28) (X.regs .x29) (X.regs .x30) (X.regs .x31)) rfl
  exact hpro _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, F, H', T, hq, hR, hQ⟩

set_option rv_sym.heap true in
/-- **An `Err` exit's stores** (labels 322 to 324): the niche and the code `c` in `a1` at the slot, to the
epilogue. -/
theorem err_exit {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hRet : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {c : Nat} (hc : c < errVariants) {R : Reg → Word} {M : MachineState} (F : Fr X R M) (H : Hp X M)
    (hn : (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = none) (r10 : R .x10 = X.regs .x10)
    (r11 : R .x11 = BitVec.ofNat 64 c) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 644, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  have C := Ctx.cx O F H
  have hW := O.win.after F.code
  have hroom := O.room'
  have hal := O.align
  have hSw := C.sw
  have hS8 := C.s8
  have hSs := C.sst
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  rw [← r10] at hSw hS8 hSs
  rv_introT hx2
  rv_symTH hp stop [650]
  rw [r10, r11]
  exact hRet _ _ (err_retS O F H hn hc rfl).1

/-! ## The Model at the `Err` exits -/

theorem run_none1 (h : Model.log2StrictRust (X.regs .x13) = none) :
    (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = none := by
  simp only [StateT.run, Model.TM.merkle, h]

theorem run_none4 (hl : Model.log2StrictRust (X.regs .x13) = some X.height)
    (h : X.t.proof.openings[X.t.openingOffset]? = none) :
    (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = none := by
  simp only [StateT.run, Model.TM.merkle, hl, h]

theorem run_none5 (hl : Model.log2StrictRust (X.regs .x13) = some X.height)
    (hph : X.t.proof.openings[X.t.openingOffset]? = some X.phase)
    (h : X.paths.all (fun p ↦ p.leaf.length == X.w && p.siblings.length == X.height) = false) :
    (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = none := by
  simp only [Ctx.paths] at h
  simp only [StateT.run, Model.TM.merkle, hl, hph, h]
  rfl

theorem run_none6 (hl : Model.log2StrictRust (X.regs .x13) = some X.height)
    (hph : X.t.proof.openings[X.t.openingOffset]? = some X.phase)
    (hs : X.paths.all (fun p ↦ p.leaf.length == X.w && p.siblings.length == X.height) = true)
    (h : X.paths.map (·.leafIndex) ≠ X.qs) :
    (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = none := by
  simp only [Ctx.paths] at h hs
  simp only [StateT.run, Model.TM.merkle, hl, hph, hs, h, ↓reduceIte]

theorem errCode1 (h : Model.log2StrictRust (X.regs .x13) = none) : errCode X = 1 := by
  unfold errCode; simp [h]

theorem errCode4 (hl : Model.log2StrictRust (X.regs .x13) = some X.height)
    (h : X.t.proof.openings[X.t.openingOffset]? = none) : errCode X = 4 := by
  unfold errCode; simp [hl, h]

theorem errCode5 (hl : Model.log2StrictRust (X.regs .x13) = some X.height)
    (hph : X.t.proof.openings[X.t.openingOffset]? = some X.phase)
    (h : X.paths.all (fun p ↦ p.leaf.length == X.w && p.siblings.length == X.height) = false) : errCode X = 5 := by
  unfold errCode; simp only [hl, hph, h]; simp

theorem errCode6 (hl : Model.log2StrictRust (X.regs .x13) = some X.height)
    (hph : X.t.proof.openings[X.t.openingOffset]? = some X.phase)
    (hs : X.paths.all (fun p ↦ p.leaf.length == X.w && p.siblings.length == X.height) = true)
    (h : X.paths.map (·.leafIndex) ≠ X.qs) : errCode X = 6 := by
  unfold errCode; simp only [hl, hph, hs]; simpa using h

/-- **The `Err` exits' `ErrSlot`s** (rule 18): each exit's stores and its branch's code. -/
theorem errSlot1 (h : Model.log2StrictRust (X.regs .x13) = none) {M : MachineState} (hE : ErrAt X 1 M) :
    ErrSlot X M := errSlot_of_errAt hE (errCode1 h)

theorem errSlot4 (hl : Model.log2StrictRust (X.regs .x13) = some X.height)
    (h : X.t.proof.openings[X.t.openingOffset]? = none) {M : MachineState} (hE : ErrAt X 4 M) : ErrSlot X M :=
  errSlot_of_errAt hE (errCode4 hl h)

theorem errSlot5 (hl : Model.log2StrictRust (X.regs .x13) = some X.height)
    (hph : X.t.proof.openings[X.t.openingOffset]? = some X.phase)
    (h : X.paths.all (fun p ↦ p.leaf.length == X.w && p.siblings.length == X.height) = false) {M : MachineState}
    (hE : ErrAt X 5 M) : ErrSlot X M :=
  errSlot_of_errAt hE (errCode5 hl hph h)

theorem errSlot6 (hl : Model.log2StrictRust (X.regs .x13) = some X.height)
    (hph : X.t.proof.openings[X.t.openingOffset]? = some X.phase)
    (hs : X.paths.all (fun p ↦ p.leaf.length == X.w && p.siblings.length == X.height) = true)
    (h : X.paths.map (·.leafIndex) ≠ X.qs) {M : MachineState} (hE : ErrAt X 6 M) : ErrSlot X M :=
  errSlot_of_errAt hE (errCode6 hl hph hs h)

/-! ## The phase and the opening offset -/

/-- **The opening offset's store** (label 33): the transcript at `t1`, its proof kept. -/
theorem tr_bump (C : Cx X.env X.live X.bs X.top X.regs X.m) {M : MachineState}
    (hT : TranscriptAtH X.env M (X.regs .x11) X.t X.bs) (hq : proofAddr M (X.regs .x11) = X.q)
    (hlt : X.t.openingOffset < X.t.proof.openings.length) :
    Tr X (M.setMem (X.regs .x11 + 344#64) (BitVec.ofNat 64 X.t.openingOffset + 1#64)) := by
  have ha := hT.aligned
  have hn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have hk : FrameW (· = X.regs .x11 + 344#64) M (M.setMem (X.regs .x11 + 344#64)
      (BitVec.ofNat 64 X.t.openingOffset + 1#64)) := (FrameW.refl _ M).setMem rfl
  have e344 : (X.regs .x11 + 344#64).toNat = (X.regs .x11).toNat + 344 := toNat_add_lt (by omega)
  have hne : ∀ y : Word, y.toNat ≠ (X.regs .x11).toNat + 344 → y ≠ X.regs .x11 + 344#64 := fun y h e => h (by
    rw [e, e344])
  have hpa : proofAddr (M.setMem (X.regs .x11 + 344#64) (BitVec.ofNat 64 X.t.openingOffset + 1#64)) (X.regs .x11) =
      proofAddr M (X.regs .x11) := hk _ (hne _ (by
        simp only [GenF.Layouts.Transcript.proof]; rw [toNat_add_ofNat (by omega)]; omega))
  have hpap := hT.proof_apart
  simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize] at hpap
  have h0 : X.regs .x11 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge = X.regs .x11 := by
    simp [GenF.Layouts.Transcript.sponge]
  have hs := hT.sponge
  rw [h0] at hs
  have hck : (X.regs .x11 + BitVec.ofNat 64 GenF.Layouts.Transcript.checked).toNat = (X.regs .x11).toNat + 352 :=
    toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.checked]; omega)
  have hle : X.t.openingOffset + 1 ≤ X.t.proof.openings.length := by omega
  refine ⟨{ aligned := ha, nowrap := hT.nowrap, stream_le := hT.stream_le, opening_le := hle,
            sponge := ?_, proof := ?_, proof_apart := ?_, streamOffset := ?_, openingOffset := ?_,
            checked := ?_ }, hpa.trans hq⟩
  · rw [h0]
    exact hs.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun x hx => hk x (hne x (by
      have := hx.2; simp only [Layouts.Sponge.byteSize] at this; omega))
  · rw [hpa]
    refine hT.proof.keep hk (fun x h1 h2 => hne x (by simp only [GenF.Layouts.Proof.byteSize] at h2; omega))
      fun b hb x h1 h2 => hne x ?_
    have := (C.bsa b hb).1
    omega
  · rw [hpa]; exact hT.proof_apart
  · have e : (X.regs .x11 + BitVec.ofNat 64 GenF.Layouts.Transcript.stream_offset).toNat =
        (X.regs .x11).toNat + 336 := toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.stream_offset]; omega)
    exact (hk _ (hne _ (by rw [e]; omega))).trans hT.streamOffset
  · show _ = BitVec.ofNat 64 (X.t.openingOffset + 1)
    rw [show X.regs .x11 + BitVec.ofNat 64 GenF.Layouts.Transcript.opening_offset = X.regs .x11 + 344#64 from rfl,
      MachineState.getMem_setMem_eq]
    exact (BitVec.ofNat_add _ 1).symm
  · rw [getByte_congr (hk _ (hne _ (by rw [toNat_alignToDword, hck]; omega)))]
    exact hT.checked

/-- **The `Proof`'s 48 bytes are the entry's** at every cut (outside the entry's write set). -/
theorem q_keep (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word} {M : MachineState} (F : Fr X r M)
    {y : Word} (h1 : X.q.toNat ≤ y.toNat) (h2 : y.toNat < X.q.toNat + 48) : M.getMem y = X.m.getMem y := by
  refine F.frame y fun hw => ?_
  have hQsa := C.qsa
  have hQa := C.qa
  have e : proofAddr X.m (X.regs .x11) = X.m.getMem (X.regs .x11 + 328#64) := rfl
  unfold Ctx.q at h1 h2
  rw [e] at h1 h2
  rcases hw with hw | hw | hw | hw
  · exact C.uQ y h1 h2 (.inl hw)
  · rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · simp only [GenF.Layouts.ResultVecE.byteSize] at h4; omega
    · simp only [GenF.Layouts.Transcript.byteSize] at h4; omega
  · exact C.uQ y h1 h2 (.inr (.inr (.inl hw)))
  · exact C.uQ y h1 h2 (.inr (.inr (.inr hw)))

/-- **After the phase's header** (label 36, some path): the arguments, `a5` the count, `s2` the paths' buffer, `a7`
`56 n`, `t4` the header; the frame, the heap, the transcript at `t1`, the root and the queries; the block length
`2 ^ height`, the phase. -/
def Mid (X : Ctx) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x10 = X.regs .x10 ∧ R .x11 = X.regs .x11 ∧ R .x12 = X.regs .x12 ∧ R .x13 = X.regs .x13 ∧
    R .x14 = X.regs .x14 ∧ R .x15 = X.regs .x15 ∧ R .x16 = X.regs .x16 ∧ R .x5 = BitVec.ofNat 64 X.n ∧
    R .x18 = X.pp ∧ R .x17 = BitVec.ofNat 64 (56 * X.n) ∧ R .x29 = X.hdr ∧ Fr X R M ∧ Hp X M ∧ Tr X M ∧
    DigestAtH M (X.regs .x12) X.root ∧ WordsAt M (X.regs .x14) X.qs ∧
    Model.log2StrictRust (X.regs .x13) = some X.height ∧ X.t.proof.openings[X.t.openingOffset]? = some X.phase ∧
    X.height < 64 ∧ X.regs .x13 = BitVec.ofNat 64 (2 ^ X.height) ∧ 0 < X.n

/-- **The shape accepted** (label 55): `Mid`'s words but the block length, and every path's shape. -/
def Sh (X : Ctx) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x10 = X.regs .x10 ∧ R .x11 = X.regs .x11 ∧ R .x12 = X.regs .x12 ∧ R .x14 = X.regs .x14 ∧
    R .x15 = X.regs .x15 ∧ R .x5 = BitVec.ofNat 64 X.n ∧ R .x18 = X.pp ∧ R .x17 = BitVec.ofNat 64 (56 * X.n) ∧
    R .x29 = X.hdr ∧ Fr X R M ∧ Hp X M ∧ Tr X M ∧ DigestAtH M (X.regs .x12) X.root ∧
    WordsAt M (X.regs .x14) X.qs ∧ Model.log2StrictRust (X.regs .x13) = some X.height ∧
    X.t.proof.openings[X.t.openingOffset]? = some X.phase ∧
    X.paths.all (fun p ↦ p.leaf.length == X.w && p.siblings.length == X.height) = true

theorem sh24 (a : Nat) : BitVec.ofNat 64 a <<< 4 + BitVec.ofNat 64 a <<< 3 = BitVec.ofNat 64 (24 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem sh56 (a : Nat) : BitVec.ofNat 64 a <<< 6 - BitVec.ofNat 64 a <<< 3 = BitVec.ofNat 64 (56 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **The `Proof`'s openings at a cut**: their length at `q + 40`, their buffer at `q + 32` the entry's. -/
theorem q_words (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word} {M : MachineState} (F : Fr X r M)
    (hT : TranscriptAtH X.env M (X.regs .x11) X.t X.bs) (hq : proofAddr M (X.regs .x11) = X.q) :
    M.getMem (X.q + 40#64) = BitVec.ofNat 64 X.t.proof.openings.length ∧
      M.getMem (X.q + 32#64) = X.m.getMem (X.q + 32#64) ∧ X.t.proof.openings.length < 2 ^ 64 := by
  obtain ⟨bst, bop, -, hop, -⟩ := hT.proof.parts
  have hn := hT.proof.nowrap
  rw [hq] at hn hop
  simp only [GenF.Layouts.Proof.byteSize] at hn
  obtain ⟨cap, -, -, hle, hcap, -⟩ := hop.header
  refine ⟨by have := hop.len_eq; rw [BitVec.add_assoc] at this; exact this,
    q_keep C F (by rw [toNat_add_lt (by omega)]; omega)
    (by rw [toNat_add_lt (by omega)]; omega), by omega⟩

/-- **The opening offset's store keeps the rest** (label 33): the frame, the heap, the root and the queries. -/
theorem bump_keep (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r r' : Reg → Word}
    {M : MachineState} (F : Fr X r M) (H : Hp X M) (hR : DigestAtH M (X.regs .x12) X.root)
    (hQ : WordsAt M (X.regs .x14) X.qs) (h2 : r' .x2 = X.sp) (v : Word) :
    Fr X r' (M.setMem (X.regs .x11 + 344#64) v) ∧ Hp X (M.setMem (X.regs .x11 + 344#64) v) ∧
      DigestAtH (M.setMem (X.regs .x11 + 344#64) v) (X.regs .x12) X.root ∧
      WordsAt (M.setMem (X.regs .x11 + 344#64) v) (X.regs .x14) X.qs := by
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hroom := O.room'
  have hAw := C.aw
  have hAs := C.ast
  have hA8 := C.a8
  have hT := F.1.2.1.2.1.1
  have hn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  set a := X.regs .x11 + 344#64 with ha
  have e : a.toNat = (X.regs .x11).toNat + 344 := toNat_add_lt (by omega)
  have hk : FrameW (· = a) M (M.setMem a v) := (FrameW.refl _ M).setMem rfl
  have hcode : (M.setMem a v).code = M.code := by simp only [MachineState.code_setMem]
  have F' := F
  obtain ⟨hP, hx2, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFr, hSt, hcd⟩ := F
  have hs : ∀ o, 0x118 ≤ o → o < 0x180 → (M.setMem a v).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 =>
    hk _ fun h => by have := O.at_toNat (o := o) (by omega); rw [h, e] at this; omega
  obtain ⟨g, hA, hhi⟩ := H
  refine ⟨⟨hP, hx2, h2, (hs _ (by omega) (by omega)).trans s1, (hs _ (by omega) (by omega)).trans s2,
    (hs _ (by omega) (by omega)).trans s3, (hs _ (by omega) (by omega)).trans s4,
    (hs _ (by omega) (by omega)).trans s5, (hs _ (by omega) (by omega)).trans s6,
    (hs _ (by omega) (by omega)).trans s7, (hs _ (by omega) (by omega)).trans s8,
    (hs _ (by omega) (by omega)).trans s9, (hs _ (by omega) (by omega)).trans s10,
    (hs _ (by omega) (by omega)).trans s11, (hs _ (by omega) (by omega)).trans s12,
    (hs _ (by omega) (by omega)).trans s13, fun y hy => (hk y fun h => hy ?_).trans (hFr y hy),
    X.env.static_frameW hSt hk fun y hy => ?_, hcode.trans hcd⟩,
    ⟨g, Auto.allocAt_setMem hA (Runtime.FromElemOpt.keepA_of_unw hA.1 (fun b hb => hb)
      (C.uT a (by omega) (by omega))), hhi⟩, ?_, hQ.keep fun y hy => hk _ fun h => ?_⟩
  · subst h
    exact HeapW.out (.inr ⟨by omega, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
  · subst hy; omega
  · obtain ⟨hl, hb⟩ := hR
    have hRa := hP.2.2.2.1.2.2
    have hb1 := hb.1
    rw [hl] at hb1
    change _ + 32 < _ at hb1
    refine ⟨hl, hb.keep fun j hj => getByte_congr (hk _ fun h => ?_)⟩
    rw [hl] at hj
    change j < 32 at hj
    have := congrArg BitVec.toNat h
    rw [toNat_alignToDword, toNat_add_ofNat (by omega), e] at this
    rcases hRa with h0 | h0
    · exact absurd h0 (by decide)
    · unfold Spec.Transcript.Apart at h0; simp only [GenF.Layouts.Transcript.byteSize] at h0; omega
  · have hQa := hP.2.2.2.2.2.2.2.1.2.2
    have hQal := hP.2.2.2.2.2.2.1
    unfold InRange at hy
    subst h
    rcases hQa with h0 | h0
    · simp only [GenF.Layouts.K.byteSize] at h0
      rcases Nat.mul_eq_zero.1 h0 with h0 | h0
      · exact absurd h0 (by decide)
      · rw [h0] at hy; omega
    · unfold Spec.Transcript.Apart at h0
      simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.K.byteSize] at h0
      omega

/-- **`log2_strict` succeeds** where `bl & (bl - 1) = 0` (label 16; `bl ≠ 0` by `Pre`). -/
theorem log2_some (h0 : X.regs .x13 ≠ 0#64) (hc : X.regs .x13 &&& X.regs .x13 + 18446744073709551615#64 = 0#64) :
    Model.log2StrictRust (X.regs .x13) = some X.height ∧ X.height < 64 ∧
      X.regs .x13 = BitVec.ofNat 64 (2 ^ X.height) := by
  obtain ⟨h, hh, he⟩ := Rv64mc.Proof.Transcript.MerkleP.pow2_of h0 hc
  have hl := Model.log2StrictRust_two_pow hh
  rw [← he] at hl
  have e : X.height = h := by unfold Ctx.height; rw [hl]; rfl
  rw [e]
  exact ⟨hl, hh, he⟩

theorem phase_of (h : X.t.openingOffset < X.t.proof.openings.length) :
    X.t.proof.openings[X.t.openingOffset]? = some X.phase := by
  unfold Ctx.phase; rw [List.getElem?_eq_getElem h]; rfl

theorem ofNat_le_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b ↔ a ≤ b := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a < BitVec.ofNat 64 b ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

set_option rv_sym.heap true in
/-- **The block length and the phase** (labels 14 to 35, 17, 81): `Err` code `1` or `4`, else `Mid` or (no path)
`Sh`. -/
theorem phase_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hRet : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hMid : ∀ R M, Mid X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 72, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hSh : ∀ R M, Sh X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 110, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hP : Pro X R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨r10, r11, r12, r13, r14, r15, r16, F, H, hT, hq, hR, hQ⟩ := hP
  have C := Ctx.cx O F H
  have hW := O.win.after F.code
  have hroom := O.room'
  have hal := O.align
  have hA8 := C.a8
  have hAw := C.aw
  have hAs := C.ast
  rw [← r11] at hA8 hAw hAs
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  rv_introT hx2
  rv_symTH hp stop [644, 72, 110]
  all_goals
    have hq' : M.getMem (R .x11 + 328#64) = X.q := by rw [r11]; exact hq
    have hoff : M.getMem (R .x11 + 344#64) = BitVec.ofNat 64 X.t.openingOffset := by
      rw [r11]; exact hT.openingOffset
    obtain ⟨hlen, hptr, hlt⟩ := q_words C F hT hq
    have hole := hT.opening_le
    have hQ8 : X.q.toNat % 8 = 0 := C.q8
    have hQw : (0x10000000 ≤ X.q.toNat ∧ X.q.toNat + 48 ≤ 0x78000000) ∨
      (0xa0000000 ≤ X.q.toNat ∧ X.q.toNat + 48 ≤ 0xc0000000) := C.qw
    have hw := O.win.winFacts
    unfold WinFacts at hw
    have hdr : X.m.getMem (X.q + 32#64) + BitVec.ofNat 64 (24 * X.t.openingOffset) = X.hdr := rfl
    have h13 : X.regs .x13 ≠ 0#64 := F.1.2.2.2.2.2.2.2.2
  -- the openings' length and buffer
  any_goals rw [hq', inWindow_iff, toNat_add_lt (by omega)]; omega
  any_goals rw [hq', toNat_add_lt (by omega)]; omega
  -- the phase missing: code `4`
  · rw [hq', hlen, hoff, ofNat_le_iff hlt (by omega)] at hc
    exact err_exit hp O hRet (c := 4) (by decide) (F.scr O (FrameW.refl _ M) rfl rfl) H
      (Rv64mc.Proof.Transcript.MerkleP.run_none_off hc) r10 rfl
  -- the header's words
  iterate 4
    · rw [hq', hlen, hoff, ofNat_lt_iff (by omega) hlt] at hc
      obtain ⟨-, -, -, h8, hb, ht⟩ := hdr_keep O C F (phase_of hc)
      rw [hq', hptr, hoff, sh24, hdr]
      first
      | rw [inWindow_iff, toNat_add_lt (by omega)]; omega
      | rw [toNat_add_lt (by omega)]; omega
  -- no path
  · rw [hq', hlen, hoff, ofNat_lt_iff (by omega) hlt] at hc_2
    have hph := phase_of hc_2
    obtain ⟨hpp, hn16, hnw, -, -, -⟩ := hdr_keep O C F hph
    rw [r13] at hc_1
    obtain ⟨hl, -, -⟩ := log2_some h13 hc_1
    rw [hq', hoff, hptr, sh24, hdr, hn16] at hc
    have hn0 : X.n = 0 := by
      have := congrArg BitVec.toNat hc; simp only [BitVec.toNat_ofNat] at this; omega
    rw [hq', hoff, r11, hptr, sh24, hdr, hn16, hpp, sh56]
    refine hSh _ _ ?_
    obtain ⟨F', H', hR', hQ'⟩ := bump_keep O C F H hR hQ (r' := Tactic.rf (R .x0) (R .x1)
      (X.top + 18446744073709551232#64) (R .x3) (R .x4) (BitVec.ofNat 64 X.n) (BitVec.ofNat 64 X.n <<< 3)
      (BitVec.ofNat 64 X.n <<< 6) (R .x8) (R .x9) (R .x10) (X.regs .x11) (R .x12) (R .x13) (R .x14) (R .x15)
      (R .x16) (BitVec.ofNat 64 (56 * X.n)) X.pp (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25)
      (R .x26) (R .x27) (R .x28) X.hdr (R .x30) (R .x31)) rfl (BitVec.ofNat 64 X.t.openingOffset + 1#64)
    have hnil : X.paths = [] := List.length_eq_zero_iff.1 hn0
    exact ⟨r10, rfl, r12, r14, r15, rfl, rfl, rfl, rfl, F', H', tr_bump C hT hq hc_2, hR', hQ', hl, hph,
      by rw [hnil]; rfl⟩
  -- some path
  · rw [hq', hlen, hoff, ofNat_lt_iff (by omega) hlt] at hc_2
    have hph := phase_of hc_2
    obtain ⟨hpp, hn16, hnw, -, -, -⟩ := hdr_keep O C F hph
    rw [r13] at hc_1
    obtain ⟨hl, hh, he⟩ := log2_some h13 hc_1
    rw [hq', hoff, hptr, sh24, hdr, hn16] at hc
    have hn0 : 0 < X.n := by
      rcases Nat.eq_zero_or_pos X.n with h0 | h0
      · exact absurd (by rw [h0]) hc
      · exact h0
    rw [hq', hoff, r11, hptr, sh24, hdr, hn16, hpp, sh56]
    refine hMid _ _ ?_
    obtain ⟨F', H', hR', hQ'⟩ := bump_keep O C F H hR hQ (r' := Tactic.rf (R .x0) (R .x1)
      (X.top + 18446744073709551232#64) (R .x3) (R .x4) (BitVec.ofNat 64 X.n) (BitVec.ofNat 64 X.n <<< 3)
      (BitVec.ofNat 64 X.n <<< 6) (R .x8) (R .x9) (R .x10) (X.regs .x11) (R .x12) (R .x13) (R .x14) (R .x15)
      (R .x16) (BitVec.ofNat 64 (56 * X.n)) X.pp (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25)
      (R .x26) (R .x27) (R .x28) X.hdr (R .x30) (R .x31)) rfl (BitVec.ofNat 64 X.t.openingOffset + 1#64)
    exact ⟨r10, rfl, r12, r13, r14, r15, r16, rfl, rfl, rfl, rfl, F', H', tr_bump C hT hq hc_2, hR', hQ', hl, hph,
      hh, he, hn0⟩
  -- not a power of two: code `1`
  · rw [r13] at hc
    exact err_exit hp O hRet (c := 1) (by decide) (F.scr O (FrameW.refl _ M) rfl rfl) H
      (run_none1 (Rv64mc.Proof.Transcript.MerkleP.log2_none hc)) r10 rfl

/-! ## The height and the shape loop -/

/-- **Path `k`'s words at the entry**: the leaf's length, the siblings' count, the position; its block. -/
theorem path_words (hT : TranscriptAtH X.env X.m (X.regs .x11) X.t X.bs)
    (hph : X.t.proof.openings[X.t.openingOffset]? = some X.phase) {k : Nat} (hk : k < X.n) :
    X.m.getMem (X.path k + 16#64) = BitVec.ofNat 64 (X.P k).leaf.length ∧
      X.m.getMem (X.path k + 40#64) = BitVec.ofNat 64 (X.P k).siblings.length ∧
      X.m.getMem (X.path k + 48#64) = (X.P k).leafIndex ∧
      (∃ b ∈ X.bs, b.addr ≤ (X.path k).toNat ∧ (X.path k).toNat + 56 ≤ b.addr + b.size) ∧
      (X.path k).toNat = X.pp.toNat + 56 * k ∧ (X.P k).leaf.length < 2 ^ 64 ∧
      (X.P k).siblings.length < 2 ^ 64 := by
  obtain ⟨-, -, hpf⟩ := path_facts hT hph
  obtain ⟨hb, he, pb, -, bl, bsib, hK, hS, hI, -⟩ := hpf k hk
  have hkp : k < X.phase.length := by simpa [Ctx.n, Ctx.paths] using hk
  have eP : X.P k = Model.MerklePathRust.ofOpening (X.phase[k]'hkp) := by
    unfold Ctx.P Ctx.paths
    rw [List.getD_eq_getElem _ _ (by simpa using hkp), List.getElem_map]
  rw [eP]
  unfold KVecAtH PVecAtH at hK
  unfold PVecAtH at hS
  obtain ⟨c1, -, -, l1, u1, -⟩ := hK.header
  obtain ⟨c2, -, -, l2, u2, -⟩ := hS.header
  refine ⟨?_, ?_, hI, hb, he, by omega, by omega⟩
  · have := hK.len_eq; rw [BitVec.add_assoc] at this; exact this
  · have := hS.len_eq; rw [BitVec.add_assoc] at this; exact this

/-- **The depth the code reads** for `bl = 2^d` (labels 36 to 45), from memories holding the static data. -/
theorem depth (O : X.Ok need) {M M' : MachineState} (hst : X.env.Static M) (hst' : X.env.Static M') {bl : Word}
    {d : Nat} (hd : d < 64) (hbl : bl = BitVec.ofNat 64 (2 ^ d)) :
    BitVec.zeroExtend 64 (M.getByte (0xa0000603#64 + ((bl &&& 0#64 - bl) * M'.getMem 0xa00003d0#64) >>> 58)) =
      BitVec.ofNat 64 d := by
  rw [X.env.static_data M' hst' _ O.dmul, hbl]
  obtain ⟨k, hk, ha, hb⟩ := debruijn_table ⟨d, hd⟩
  simp only [MachineState.getByte]
  rw [ha, X.env.static_data M hst _ (O.dtab k hk)]
  exact hb

/-- **The shape loop's head** (label 48), the first `j` paths' shapes checked: `a6` the path's siblings' count's
address, `a7` `56` per path left, `a3` the height. -/
def Shp (X : Ctx) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x10 = X.regs .x10 ∧ R .x11 = X.regs .x11 ∧ R .x12 = X.regs .x12 ∧ R .x14 = X.regs .x14 ∧
    R .x15 = X.regs .x15 ∧ R .x16 = X.regs .x16 ∧ R .x5 = BitVec.ofNat 64 X.n ∧ R .x18 = X.pp ∧
    R .x17 = BitVec.ofNat 64 (56 * X.n) ∧ R .x29 = X.hdr ∧ R .x13 = BitVec.ofNat 64 X.height ∧
    R .x6 = X.path j + 40#64 ∧ R .x7 = BitVec.ofNat 64 (56 * (X.n - j)) ∧ Fr X R M ∧ Hp X M ∧ Tr X M ∧
    DigestAtH M (X.regs .x12) X.root ∧ WordsAt M (X.regs .x14) X.qs ∧
    Model.log2StrictRust (X.regs .x13) = some X.height ∧ X.t.proof.openings[X.t.openingOffset]? = some X.phase ∧
    X.height < 64 ∧ j < X.n ∧ ∀ k < j, (X.P k).leaf.length = X.w ∧ (X.P k).siblings.length = X.height

set_option rv_sym.heap true in
/-- **The height** (labels 36 to 47): the de Bruijn table's entry, to `Shp 0`. -/
theorem height_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hLk : LinkOk L) (O : X.Ok need) {Q : State rvIsa → Prop} {rest : List Frame}
    (hShp : ∀ R M, Shp X 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hM : Mid X R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 72, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨r10, r11, r12, r13, r14, r15, r16, r5, r18, r17, r29, F, H, T, hR, hQ, hl, hph, hh, he, hn⟩ := hM
  have hW := O.win.after F.code
  have hroom := O.room'
  have hal := O.align
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  rv_introT hx2
  rv_symTH hp stop [96] with [hL]
  all_goals
    have hdA : L.d_c8_14ca7de5.hi + L.d_c8_14ca7de5.lo = 0xa00003d0#64 := hL.d_c8_14ca7de5.trans hLk.2.1
    have hdB : L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo = 0xa0000603#64 := hL.d_c64_b1d69b10.trans hLk.2.2
    rw [hdA, hdB, r13, he]
  · have h58 : (((BitVec.ofNat 64 (2 ^ X.height) &&& 0#64 - BitVec.ofNat 64 (2 ^ X.height)) *
        M.getMem 0xa00003d0#64) >>> 58).toNat < 64 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := BitVec.isLt (((BitVec.ofNat 64 (2 ^ X.height) &&& 0#64 - BitVec.ofNat 64 (2 ^ X.height)) *
        M.getMem 0xa00003d0#64))
      omega
    rw [inWindow_iff, BitVec.toNat_add, Nat.mod_eq_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [depth O F.static F.static hh rfl]
    refine hShp _ _ ⟨r10, r11, r12, r14, r15, r16, r5, r18, r17, r29, rfl, ?_, ?_, F.scr O (FrameW.refl _ M) rfl rfl,
      H, T, hR, hQ, hl, hph, hh, hn, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    · show R .x18 + 40#64 = _
      rw [r18]; unfold Ctx.path; simp
    · show R .x17 = _
      rw [r17]; simp

/-- **Path `k`'s words at a cut**: as at the entry (its block is the proof's), and where it lies. -/
theorem path_at (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word} {M : MachineState}
    (F : Fr X r M) (hph : X.t.proof.openings[X.t.openingOffset]? = some X.phase) {k : Nat} (hk : k < X.n) :
    M.getMem (X.path k + 16#64) = BitVec.ofNat 64 (X.P k).leaf.length ∧
      M.getMem (X.path k + 40#64) = BitVec.ofNat 64 (X.P k).siblings.length ∧
      M.getMem (X.path k + 48#64) = (X.P k).leafIndex ∧ (X.path k).toNat = X.pp.toNat + 56 * k ∧
      (X.path k).toNat % 8 = 0 ∧ X.env.alloc.bottom ≤ (X.path k).toNat ∧
      (X.path k).toNat + 56 ≤ X.env.alloc.top ∧ (X.P k).leaf.length < 2 ^ 64 ∧
      (X.P k).siblings.length < 2 ^ 64 := by
  have hT := F.1.2.1.2.1.1
  have hw := O.win.winFacts
  unfold WinFacts at hw
  obtain ⟨h16, h40, h48, ⟨b, hb, hb1, hb2⟩, he, hl1, hl2⟩ := path_words hT hph hk
  obtain ⟨hh1, hh2, -⟩ := hT.proof.heap b hb
  have hp8 : X.pp.toNat % 8 = 0 := by
    obtain ⟨-, eb, heb, hP⟩ := hdr_facts hT hph
    have hn' : 0 < X.phase.length := by simpa [Ctx.n, Ctx.paths] using (show 0 < X.n by omega)
    obtain ⟨b, hb, -, -, -, hba, -, -⟩ := VecAtH.elemBlk hP hn' (by decide)
    have := (hT.proof.heap b (heb b hb)).2.2
    rw [hba] at this
    exact this
  have e : ∀ o, o < 56 → (X.path k + BitVec.ofNat 64 o).toNat = (X.path k).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  refine ⟨(blk_keep O C F hb (by rw [e 16 (by omega)]; omega) (by rw [e 16 (by omega)]; omega)).trans h16,
    (blk_keep O C F hb (by rw [e 40 (by omega)]; omega) (by rw [e 40 (by omega)]; omega)).trans h40,
    (blk_keep O C F hb (by rw [e 48 (by omega)]; omega) (by rw [e 48 (by omega)]; omega)).trans h48, he,
    by omega, by omega, by omega, hl1, hl2⟩

/-- **A path off the shape** fails the shape's test. -/
theorem shape_false {j : Nat} (hj : j < X.n)
    (h : ¬ ((X.P j).leaf.length = X.w ∧ (X.P j).siblings.length = X.height)) :
    X.paths.all (fun p ↦ p.leaf.length == X.w && p.siblings.length == X.height) = false := by
  have hj' : j < X.paths.length := hj
  refine Rv64mc.Proof.Transcript.MerkleP.all_false hj' ?_
  have e : X.paths[j] = X.P j := by unfold Ctx.P; rw [List.getD_eq_getElem]
  rw [e]
  simpa using h

/-- **Every path on the shape** passes the shape's test. -/
theorem shape_true (h : ∀ k < X.n, (X.P k).leaf.length = X.w ∧ (X.P k).siblings.length = X.height) :
    X.paths.all (fun p ↦ p.leaf.length == X.w && p.siblings.length == X.height) = true :=
  Rv64mc.Proof.Transcript.MerkleP.all_true fun k hk => by
    have e : X.paths[k] = X.P k := by unfold Ctx.P; rw [List.getD_eq_getElem]
    rw [e]
    obtain ⟨h1, h2⟩ := h k hk
    simp [h1, h2]

set_option rv_sym.heap true in
/-- **One turn of the shape loop** (labels 48 to 54): `Err` code `5` (to the epilogue), `Shp (j + 1)`, or `Sh`. -/
theorem shape_step {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hRet : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hSh : ∀ R M, Sh X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 110, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {j : Nat}
    (hNx : ∀ R M, Shp X (j + 1) R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hS : Shp X j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨r10, r11, r12, r14, r15, r16, r5, r18, r17, r29, r13, r6, r7, F, H, T, hR, hQ, hl, hph, hh, hj, hk⟩ := hS
  have C := Ctx.cx O F H
  have hW := O.win.after F.code
  have hroom := O.room'
  have hal := O.align
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  rv_introT hx2
  rv_symTH hp stop [644, 96, 110]
  all_goals
    obtain ⟨h16, h40, -, he, h8, hb, ht, hl1, hl2⟩ := path_at O C F hph hj
    obtain ⟨-, -, hnw, -, -, -⟩ := hdr_keep O C F hph
    have hw := O.win.winFacts
    unfold WinFacts at hw
    have e16 : X.path j + 40#64 + 18446744073709551592#64 = X.path j + 16#64 := by rw [BitVec.add_assoc]; rfl
  · rw [r6, e16, inWindow_iff, toNat_add_ofNat (by omega)]; omega
  · rw [r6, e16, toNat_add_ofNat (by omega)]; omega
  · rw [r6, e16, h16, r16] at hc
    refine err_exit hp O hRet (c := 5) (by decide) (F.scr O (FrameW.refl _ M) rfl rfl) H
      (run_none5 hl hph (shape_false hj fun ⟨h1, _⟩ => hc ?_)) r10 rfl
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, h1]; exact Nat.mod_eq_of_lt (X.regs .x16).isLt
  · rw [r6, inWindow_iff, toNat_add_ofNat (by omega)]; omega
  · rw [r6, toNat_add_ofNat (by omega)]; omega
  · rw [r6, h40, r13] at hc
    exact err_exit hp O hRet (c := 5) (by decide) (F.scr O (FrameW.refl _ M) rfl rfl) H
      (run_none5 hl hph (shape_false hj fun ⟨_, h2⟩ => hc (by rw [h2]))) r10 rfl
  all_goals
    rw [r6, e16, h16, r16] at hc_1
    rw [r6, h40, r13] at hc_2
    have s1 : (X.P j).leaf.length = X.w := by
      have := congrArg BitVec.toNat hc_1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl1] at this
      exact this
    have s2 : (X.P j).siblings.length = X.height := by
      have := congrArg BitVec.toNat hc_2
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl2, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have hk' : ∀ k < j + 1, (X.P k).leaf.length = X.w ∧ (X.P k).siblings.length = X.height := fun k hk1 => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk1 with h | h
      · exact hk k h
      · subst h; exact ⟨s1, s2⟩
    rw [r7] at hc
    have e7 : (BitVec.ofNat 64 (56 * (X.n - j)) + 18446744073709551560#64).toNat = 56 * (X.n - j) - 56 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  -- another path
  · have hj1 : j + 1 < X.n := by
      by_contra hc'
      apply hc
      apply BitVec.eq_of_toNat_eq
      rw [e7]
      simp only [BitVec.toNat_ofNat]
      omega
    refine hNx _ _ ⟨r10, r11, r12, r14, r15, r16, r5, r18, r17, r29, r13, ?_, ?_, F.scr O (FrameW.refl _ M) rfl rfl,
      H, T, hR, hQ, hl, hph, hh, hj1, hk'⟩
    · show R .x6 + 56#64 = _
      rw [r6]; apply BitVec.eq_of_toNat_eq; simp only [Ctx.path, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · show R .x7 + 18446744073709551560#64 = _
      rw [r7]; apply BitVec.eq_of_toNat_eq; rw [e7, BitVec.toNat_ofNat]; omega
  -- the last path
  · have hj1 : X.n = j + 1 := by
      have := congrArg BitVec.toNat hc
      rw [e7] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    exact hSh _ _ ⟨r10, r11, r12, r14, r15, r5, r18, r17, r29, F.scr O (FrameW.refl _ M) rfl rfl, H, T, hR, hQ, hl,
      hph, shape_true fun k hk1 => hk' k (by omega)⟩

/-- **The shape loop** (labels 48 to 54) from `Shp j`, by induction on the paths left. -/
theorem shape_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hRet : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hSh : ∀ R M, Sh X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 110, X.regs .x1, X.top⟩ :: rest, R, M⟩) :
    ∀ d j, X.n - j = d → ∀ R M, Shp X j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  intro d
  induction d with
  | zero =>
    intro j hd R M hS
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hj, -⟩ := hS
    omega
  | succ d ih =>
    intro j hd R M hS
    exact shape_step hp O hRet hSh (fun R' M' h => ih (j + 1) (by omega) R' M' h) hS

/-! ## The positions -/

/-- **The position loop's head** (label 60), the first `j` positions checked: `a3` `8` per path left, `a6` path
`j`'s position's address, `t0` `56` per path left, `a4` query `j`'s address. -/
def Pos (X : Ctx) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x10 = X.regs .x10 ∧ R .x11 = X.regs .x11 ∧ R .x12 = X.regs .x12 ∧ R .x15 = X.regs .x15 ∧ R .x18 = X.pp ∧
    R .x17 = BitVec.ofNat 64 (56 * X.n) ∧ R .x29 = X.hdr ∧ R .x13 = BitVec.ofNat 64 (8 * (X.n - j)) ∧
    R .x16 = X.path j + 48#64 ∧ R .x5 = BitVec.ofNat 64 (56 * (X.n - j)) ∧
    R .x14 = X.regs .x14 + BitVec.ofNat 64 (8 * j) ∧ Fr X R M ∧ Hp X M ∧ Tr X M ∧
    DigestAtH M (X.regs .x12) X.root ∧ WordsAt M (X.regs .x14) X.qs ∧
    Model.log2StrictRust (X.regs .x13) = some X.height ∧ X.t.proof.openings[X.t.openingOffset]? = some X.phase ∧
    X.paths.all (fun p ↦ p.leaf.length == X.w && p.siblings.length == X.height) = true ∧ X.n = X.qs.length ∧
    j < X.n ∧ ∀ k < j, (X.P k).leafIndex = X.qs.getD k 0

/-- **The positions accepted** (label 69): the arguments the rest reads, the paths' buffer and end, the header; the
frame, the heap, the transcript, the root; the phase accepted, as many paths as queries. -/
def Acc (X : Ctx) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x10 = X.regs .x10 ∧ R .x11 = X.regs .x11 ∧ R .x12 = X.regs .x12 ∧ R .x15 = X.regs .x15 ∧ R .x18 = X.pp ∧
    R .x17 = BitVec.ofNat 64 (56 * X.n) ∧ R .x29 = X.hdr ∧ Fr X R M ∧ Hp X M ∧ Tr X M ∧
    DigestAtH M (X.regs .x12) X.root ∧ Ph X ∧ X.n = X.qs.length

/-- **A position off its query** fails the positions' test. -/
theorem pos_false {j : Nat} (hj : j < X.n) (h : (X.P j).leafIndex ≠ X.qs.getD j 0) :
    X.paths.map (·.leafIndex) ≠ X.qs := fun he => h (by
  rw [← he, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map]
  unfold Ctx.P; rw [List.getD_eq_getElem])

/-- **Every position on its query** passes the positions' test. -/
theorem pos_true (hn : X.n = X.qs.length) (h : ∀ k < X.n, (X.P k).leafIndex = X.qs.getD k 0) :
    X.paths.map (·.leafIndex) = X.qs :=
  List.ext_getElem (by rw [List.length_map]; exact hn) fun k h1 h2 => by
    have hk : k < X.n := by rw [List.length_map] at h1; exact h1
    have := h k hk
    rw [List.getD_eq_getElem _ _ h2] at this
    rw [List.getElem_map, ← this]
    unfold Ctx.P; rw [List.getD_eq_getElem]

set_option rv_sym.heap true in
/-- **The count** (labels 55 to 59): `Err` code `6` where it is not the queries', `Acc` (no path), or `Pos 0`. -/
theorem count_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hRet : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hAcc : ∀ R M, Acc X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hPos : ∀ R M, Pos X 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hS : Sh X R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 110, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨r10, r11, r12, r14, r15, r5, r18, r17, r29, F, H, T, hR, hQ, hl, hph, hs⟩ := hS
  have hW := O.win.after F.code
  have hroom := O.room'
  have hal := O.align
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  rv_introT hx2
  rv_symTH hp stop [644, 138, 120]
  all_goals
    have C := Ctx.cx O F H
    have hx15 : X.regs .x15 = BitVec.ofNat 64 X.qs.length := F.1.2.2.2.2.1
    obtain ⟨-, -, hnw, -, -, -⟩ := hdr_keep O C F hph
    have hql := hQ.1
    rw [r5] at hc
    try rw [r15, hx15] at hc
  -- not as many paths as queries
  · have hne : X.n ≠ X.qs.length := fun h => hc (by rw [h])
    exact err_exit hp O hRet (c := 6) (by decide) (F.scr O (FrameW.refl _ M) rfl rfl) H
      (run_none6 hl hph hs fun he => hne (by have := congrArg List.length he; rw [List.length_map] at this; exact this))
      r10 rfl
  all_goals
    rw [r5, r15, hx15] at hc_1
    have hnq : X.n = X.qs.length := by
      have := congrArg BitVec.toNat hc_1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
  -- no path
  · have hn0 : X.n = 0 := by
      have := congrArg BitVec.toNat hc; simp only [BitVec.toNat_ofNat] at this; omega
    exact hAcc _ _ ⟨r10, r11, r12, r15, r18, r17, r29, F.scr O (FrameW.refl _ M) rfl rfl, H, T, hR,
      ⟨hl, hph, hs, pos_true hnq fun k hk => absurd hk (by omega)⟩, hnq⟩
  -- some path
  · have hn0 : 0 < X.n := by
      rcases Nat.eq_zero_or_pos X.n with h0 | h0
      · exact absurd (by rw [h0]) hc
      · exact h0
    refine hPos _ _ ⟨r10, r11, r12, r15, r18, r17, r29, ?_, ?_, ?_, ?_, F.scr O (FrameW.refl _ M) rfl rfl, H, T,
      hR, hQ, hl, hph, hs, hnq, hn0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    · show R .x15 <<< 3 = _
      rw [r15, hx15, ← hnq]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    · show R .x18 + 48#64 = _
      rw [r18]; unfold Ctx.path; simp
    · show R .x17 = _
      rw [r17]; simp
    · show R .x14 = _
      rw [r14]; simp

set_option rv_sym.heap true in
/-- **One turn of the position loop** (labels 60 to 68): `Err` code `6`, `Pos (j + 1)`, or `Acc`. -/
theorem pos_step {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hRet : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hAcc : ∀ R M, Acc X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {j : Nat}
    (hNx : ∀ R M, Pos X (j + 1) R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hS : Pos X j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨r10, r11, r12, r15, r18, r17, r29, r13, r16, r5, r14, F, H, T, hR, hQ, hl, hph, hs, hnq, hj, hk⟩ := hS
  have hW := O.win.after F.code
  have hroom := O.room'
  have hal := O.align
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  rv_introT hx2
  rv_symTH hp stop [644, 120, 138]
  all_goals
    have C := Ctx.cx O F H
    obtain ⟨-, -, h48, he, h8, hb, ht, -, -⟩ := path_at O C F hph hj
    obtain ⟨-, -, hnw, -, -, -⟩ := hdr_keep O C F hph
    have hw := O.win.winFacts
    unfold WinFacts at hw
    have hql := hQ.1
    have hjq : j < X.qs.length := by omega
    have hqj := hQ.2 j hjq
    have hq8 : (X.regs .x14).toNat % 8 = 0 := by
      rcases F.1.2.2.2.2.2.2.1 with h | h
      · rw [h] at hjq; simp at hjq
      · exact h
    have e14 : (X.regs .x14 + BitVec.ofNat 64 (8 * j)).toNat = (X.regs .x14).toNat + 8 * j :=
      toNat_add_ofNat (by omega)
  -- the count's guard never fails
  · exfalso
    rw [r13] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rw [r16, inWindow_iff, toNat_add_ofNat (by omega)]; omega
  · rw [r16, toNat_add_ofNat (by omega)]; omega
  · have hRd := F.1.2.2.2.2.2.2.2.1.1
    rcases hRd with h0 | ⟨hwin, -⟩
    · simp only [GenF.Layouts.K.byteSize] at h0; omega
    · rw [inWindow_iff] at hwin
      have e0 : (BitVec.ofNat 64 ((X.regs .x14).toNat / 8 * 8)).toNat = (X.regs .x14).toNat := by
        rw [BitVec.toNat_ofNat]; omega
      rw [e0] at hwin
      simp only [GenF.Layouts.K.byteSize] at hwin
      rw [r14, inWindow_iff, e14]; omega
  · rw [r14, e14]; omega
  -- a position off its query
  · rw [r16, r14, h48, hqj] at hc
    exact err_exit hp O hRet (c := 6) (by decide) (F.scr O (FrameW.refl _ M) rfl rfl) H
      (run_none6 hl hph hs (pos_false hj (by rw [List.getD_eq_getElem _ _ hjq]; exact hc))) r10 rfl
  all_goals
    rw [r16, r14, h48, hqj] at hc_2
    have hk' : ∀ k < j + 1, (X.P k).leafIndex = X.qs.getD k 0 := fun k hk1 => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk1 with h | h
      · exact hk k h
      · subst h; rw [List.getD_eq_getElem _ _ hjq]; exact hc_2
    rw [r5] at hc
    have e5 : (BitVec.ofNat 64 (56 * (X.n - j)) + 18446744073709551560#64).toNat = 56 * (X.n - j) - 56 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  -- another path
  · have hj1 : j + 1 < X.n := by
      by_contra hc'
      apply hc
      apply BitVec.eq_of_toNat_eq
      rw [e5]
      simp only [BitVec.toNat_ofNat]
      omega
    refine hNx _ _ ⟨r10, r11, r12, r15, r18, r17, r29, ?_, ?_, ?_, ?_, F.scr O (FrameW.refl _ M) rfl rfl, H, T,
      hR, hQ, hl, hph, hs, hnq, hj1, hk'⟩
    · show R .x13 + 18446744073709551608#64 = _
      rw [r13]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · show R .x16 + 56#64 = _
      rw [r16]; apply BitVec.eq_of_toNat_eq; simp only [Ctx.path, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · show R .x5 + 18446744073709551560#64 = _
      rw [r5]; apply BitVec.eq_of_toNat_eq; rw [e5, BitVec.toNat_ofNat]; omega
    · show R .x14 + 8#64 = _
      rw [r14]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- the last path
  · have hj1 : X.n = j + 1 := by
      have := congrArg BitVec.toNat hc
      rw [e5] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    exact hAcc _ _ ⟨r10, r11, r12, r15, r18, r17, r29, F.scr O (FrameW.refl _ M) rfl rfl, H, T, hR,
      ⟨hl, hph, hs, pos_true hnq fun k hk1 => hk' k (by omega)⟩, hnq⟩

/-- **The position loop** (labels 60 to 68) from `Pos j`, by induction on the paths left. -/
theorem pos_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hRet : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hAcc : ∀ R M, Acc X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, X.regs .x1, X.top⟩ :: rest, R, M⟩) :
    ∀ d j, X.n - j = d → ∀ R M, Pos X j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  intro d
  induction d with
  | zero =>
    intro j hd R M hS
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hj, -⟩ := hS
    omega
  | succ d ih =>
    intro j hd R M hS
    exact pos_step hp O hRet hAcc (fun R' M' h => ih (j + 1) (by omega) R' M' h) hS

/-! ## The frame's words -/

/-- **The frame's words below the saves**, from the stack limit. -/
def Stk (X : Ctx) (y : Word) : Prop := X.env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < X.top.toNat - 0x68

theorem Fr.stk (O : X.Ok need) {r r' : Reg → Word} {M M' : MachineState} (F : Fr X r M)
    (hk : FrameW (Stk X) M M') (hcode : M'.code = M.code) (h2 : r' .x2 = X.sp) : Fr X r' M' := by
  obtain ⟨hP, hx2, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFr, hSt, hcd⟩ := F
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hs : ∀ o, 0x118 ≤ o → o < 0x180 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 => by
    refine hk _ fun h => ?_
    have := h.2
    rw [O.at_toNat (by omega)] at this
    omega
  refine ⟨hP, hx2, h2, (hs _ (by omega) (by omega)).trans s1, (hs _ (by omega) (by omega)).trans s2,
    (hs _ (by omega) (by omega)).trans s3, (hs _ (by omega) (by omega)).trans s4,
    (hs _ (by omega) (by omega)).trans s5, (hs _ (by omega) (by omega)).trans s6,
    (hs _ (by omega) (by omega)).trans s7, (hs _ (by omega) (by omega)).trans s8,
    (hs _ (by omega) (by omega)).trans s9, (hs _ (by omega) (by omega)).trans s10,
    (hs _ (by omega) (by omega)).trans s11, (hs _ (by omega) (by omega)).trans s12,
    (hs _ (by omega) (by omega)).trans s13, fun y hy => (hk y fun h => hy ?_).trans (hFr y hy),
    X.env.static_frameW hSt hk fun a ha => ?_, hcode.trans hcd⟩
  · exact HeapW.stack h.1 (by rw [hx2]; have := h.2; omega)
  · have := ha.1
    omega

theorem Hp.stk (O : X.Ok need) {M M' : MachineState} (H : Hp X M) (hk : FrameW (Stk X) M M') : Hp X M' := by
  obtain ⟨h, hA, hhi⟩ := H
  have hw := O.win.winFacts
  unfold WinFacts at hw
  exact ⟨h, Auto.allocAt_frame hA hk fun a ha => Auto.keepA_out hA.1 (by have := ha.1; omega), hhi⟩

theorem Tr.stk (C : Cx X.env X.live X.bs X.top X.regs X.m) {M M' : MachineState} (T : Tr X M)
    (hk : FrameW (Stk X) M M') : Tr X M' := by
  obtain ⟨hT, hq⟩ := T
  have hAs := C.ast
  have hQs := C.qs
  have hQ8 := C.q8
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hq' : proofAddr M (X.regs .x11) = X.m.getMem (X.regs .x11 + 328#64) := hq
  have hpa : proofAddr M' (X.regs .x11) = proofAddr M (X.regs .x11) := hk _ fun h => by
    have := h
    unfold Stk at this
    simp only [GenF.Layouts.Transcript.proof] at this
    rw [toNat_add_ofNat (by omega)] at this
    omega
  refine ⟨hT.keep hk (fun x h1 h2 h => ?_) (fun x h1 h2 h => ?_) fun b hb x h1 h2 h => ?_, hpa.trans hq⟩
  · unfold Stk at h; simp only [GenF.Layouts.Transcript.byteSize] at h2; omega
  · unfold Stk at h
    rw [hq'] at h1 h2
    simp only [GenF.Layouts.Proof.byteSize] at h2
    omega
  · unfold Stk at h
    obtain ⟨hb1, hb2, hb3⟩ := hT.proof.heap b hb
    have hw := C.win.winFacts
    unfold WinFacts at hw
    omega

theorem root_stk {r : Reg → Word} {M M' : MachineState} (F : Fr X r M)
    (hR : DigestAtH M (X.regs .x12) X.root) (hk : FrameW (Stk X) M M') : DigestAtH M' (X.regs .x12) X.root := by
  obtain ⟨hl, hb⟩ := hR
  have hRd : ReadOk X.env X.top (X.regs .x12) 32 := F.2.1 ▸ F.1.2.2.2.1.1
  have hb1 := hb.1
  rw [hl] at hb1
  change _ + 32 < _ at hb1
  refine ⟨hl, hb.keep fun j hj => getByte_congr (hk _ fun h => ?_)⟩
  unfold Stk at h
  rw [hl] at hj
  change j < 32 at hj
  rw [toNat_alignToDword, toNat_add_ofNat (by omega)] at h
  rcases hRd with h0 | ⟨-, h0 | h0⟩
  · omega
  · omega
  · omega

/-- A frame word below the saves is `Stk`. -/
theorem stk_at (O : X.Ok need) {o : Nat} (ho : o < 0x118) : Stk X (X.at_ o) := by
  have := O.at_toNat (o := o) (by omega)
  have := O.room'
  unfold Stk; omega

theorem at_ne (O : X.Ok need) {o o' : Nat} (ho : o < 0x180) (ho' : o' < 0x180) (h : o ≠ o') :
    X.at_ o ≠ X.at_ o' := fun e => h (by
  have h1 := O.at_toNat ho
  have h2 := O.at_toNat ho'
  rw [e] at h1
  omega)

/-! ## The mode -/

set_option rv_sym.heap true in
/-- **The mode** (labels 69 to 80, 340 to 344, 370 to 373): unchecked, the slot at `0x8` and `Coll`; checked with
no query, the empty header and the epilogue; else the frame's fixed words and `PathAt 0`. -/
theorem acc_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hRet : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hCo : ∀ R M, Coll X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hPa : ∀ R M, PathAt X 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 196, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hA : Acc X R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨r10, r11, r12, r15, r18, r17, r29, F, H, T, hR, hPh, hnq⟩ := hA
  have C := Ctx.cx O F H
  have hW := O.win.after F.code
  have hroom := O.room'
  have hal := O.align
  have hA8 := C.a8
  have hAw := C.aw
  have hAs := C.ast
  have hSw := C.sw
  have hS8 := C.s8
  have hSs := C.sst
  rw [← r11] at hA8 hAw hAs
  rw [← r10] at hSw hS8 hSs
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  rv_introT hx2
  rv_symTH hp stop [696, 650, 196]
  all_goals
    have hcb : M.getByte (R .x11 + 352#64) = Spec.Transcript.boolByte X.t.checked := by
      rw [r11]; exact T.1.checked
    have hx15 : X.regs .x15 = BitVec.ofNat 64 X.qs.length := F.1.2.2.2.2.1
    have a0 : X.at_ 0 = X.top + 18446744073709551232#64 := by rw [Ctx.at_eq]; rfl
    have a8 : X.at_ 8 = X.top + 18446744073709551240#64 := by rw [Ctx.at_eq]; rfl
    have a10 : X.at_ 0x10 = X.top + 18446744073709551248#64 := by rw [Ctx.at_eq]; rfl
    have a18 : X.at_ 0x18 = X.top + 18446744073709551256#64 := by rw [Ctx.at_eq]; rfl
    have a28 : X.at_ 0x28 = X.top + 18446744073709551272#64 := by rw [Ctx.at_eq]; rfl
    have hsp0 : X.at_ 0 = X.sp := by unfold Ctx.at_; simp
    have hql := (F.1.2.2.2.2.2.1).1
  -- unchecked: the slot at `0x8`, to `Coll`
  · have hck : X.t.checked = false := by
      cases h : X.t.checked
      · rfl
      · rw [hcb, h] at hc; exact absurd hc (by decide)
    rw [← a0, ← a8, r10]
    have hk : FrameW (Stk X) M (M.setMem (X.at_ 8) (X.regs .x10)) :=
      (FrameW.refl _ M).setMem (stk_at O (by decide))
    exact hCo _ _ ⟨Fr.stk O F hk (by simp only [MachineState.code_setMem]) hsp0, Hp.stk O H hk, Tr.stk C T hk,
      MachineState.getMem_setMem_eq, r18, r15.trans (hx15.trans (by rw [hnq])), hnq,
      run_some hPh fun h => absurd h (by rw [hck]; decide)⟩
  all_goals
    have hck : X.t.checked = true := by
      cases h : X.t.checked
      · rw [hcb, h] at hc_1; exact absurd rfl hc_1
      · rfl
    rw [r15, hx15] at hc
  -- checked, no query: the empty header, to the epilogue
  · have hn0 : X.n = 0 := by
      have h0 : X.qs.length = 0 := by
        have := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact this
      omega
    have hnil : X.paths = [] := List.length_eq_zero_iff.1 hn0
    rw [r10]
    exact hRet _ _ (ret_none O C F T H (run_some hPh fun _ => by rw [hnil]; rfl) hn0 rfl 8#64)
  -- checked, some query: the frame's fixed words, to `PathAt 0`
  · have hn0 : 0 < X.n := by
      rcases Nat.eq_zero_or_pos X.n with h0 | h0
      · exact absurd (by rw [← hnq, h0]) hc
      · exact h0
    rw [← a0, ← a8, ← a10, ← a18, ← a28, r10, r12, r18, r17, r29]
    have hk : FrameW (Stk X) M (((((M.setMem (X.at_ 0) X.hdr).setMem (X.at_ 0x18) (X.regs .x12)).setMem (X.at_ 0x10)
        (X.pp + BitVec.ofNat 64 (56 * X.n))).setMem (X.at_ 0x28) 9223372036854775808#64).setMem (X.at_ 8)
        (X.regs .x10)) :=
      (((((FrameW.refl _ M).setMem (stk_at O (by decide))).setMem (stk_at O (by decide))).setMem
        (stk_at O (by decide))).setMem (stk_at O (by decide))).setMem (stk_at O (by decide))
    have n : ∀ o o', o < 0x180 → o' < 0x180 → o ≠ o' → X.at_ o ≠ X.at_ o' := fun o o' h1 h2 h3 => at_ne O h1 h2 h3
    refine hPa _ _ ⟨⟨Fr.stk O F hk (by simp only [MachineState.code_setMem]) hsp0, Hp.stk O H hk, Tr.stk C T hk, hPh,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨hck, hn0, by simp⟩, root_stk F hR hk⟩,
      by show X.pp = X.path 0; unfold Ctx.path; simp⟩
    · rw [MachineState.getMem_setMem_ne (n _ _ (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (n _ _ (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (n _ _ (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (n _ _ (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (n _ _ (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (n _ _ (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (n _ _ (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (n _ _ (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (n _ _ (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (n _ _ (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]

/-! ## Part 1 -/

/-- **Part 1** (labels 0 to 82, 319 to 324, 340 to 344, 370 to 373): from the entry, to `PathAt 0`, `Coll`, or the
epilogue (`RetS`: an `Err` exit, or the checked empty phase's header). -/
theorem entry_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hLk : LinkOk L) (O : X.Ok need) (hP : Pre X.env X.t X.bs X.root X.qs X.live [] X.τ X.regs X.m)
    (H : Hp X X.m) (h2 : X.regs .x2 = X.top) (hst : X.env.Static X.m) {Q : State rvIsa → Prop} {rest : List Frame}
    (hRet : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hCo : ∀ R M, Coll X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hPa : ∀ R M, PathAt X 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 196, X.regs .x1, X.top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, X.regs .x1, X.top⟩ :: rest, X.regs, X.m⟩ := by
  have hAcc : ∀ R M, Acc X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, X.regs .x1, X.top⟩ :: rest, R, M⟩ :=
    fun _ _ h => acc_ok hp O hRet hCo hPa h
  have hSh : ∀ R M, Sh X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 110, X.regs .x1, X.top⟩ :: rest, R, M⟩ :=
    fun _ _ h => count_ok hp O hRet hAcc (fun R M h => pos_ok hp O hRet hAcc _ 0 rfl R M h) h
  exact pro_ok hp O hP H h2 hst fun _ _ h => phase_ok hp O hRet
    (fun _ _ h => height_ok hp hL hLk O (fun R M h => shape_ok hp O hRet hSh _ 0 rfl R M h) h) hSh h

end Rv64mc.ProofF.Transcript.Merkle
