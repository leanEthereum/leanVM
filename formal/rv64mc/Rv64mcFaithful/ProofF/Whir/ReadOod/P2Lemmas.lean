/-
  Rv64mcFaithful.ProofF.Whir.ReadOod.P2Lemmas

  **What R2 (`R2Goal`, `P2.lean`) needs beside its executor runs**: the entry's facts as numbers (`Nums`), the cuts
  at labels 98 (`S98`, the value's scalar read, the cursor stored past it) and 123 (`S123`, the stream exhausted),
  the region the inlined `next_scalar` and the result's stores write (`Rg`: the transcript and the slot), and the
  frame, the buffer and the heap kept across those stores.

  ## Main definitions

  * `Nums`, `Rg`, `S98`, `S123`

  ## Main results

  * `nums_of`, `at_toNat`, `rg_wr`, `rg_fr`, `rg_static`, `off_block`
  * `fr_keep`: the frame kept by a change inside the entry's write set and off the saved registers' slots
  * `hp_keep`, `body_keep'`, `body_keep`, `s98_of`, `s123_of`, `fail_of`
-/

import Rv64mcFaithful.ProofF.Whir.ReadOod.Lemmas
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Whir.ReadOod

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.TranscriptStep (sponge0 ground_word elem stream_none nextScalar_cursor)
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open Rv64mc.GenF.Verifier.ReadOod (Link tmpl)

/-! ## The entry's facts as numbers -/

/-- **The entry's facts as numbers**: the stack top and the frame, the windows, the transcript at `a1` and the slot
at `a0` (8-aligned, in the heap or the caller's stack, apart, off the free heap), the proof at the transcript's
reference (8-aligned, in a window, apart from the slot), the proof's blocks apart from both. -/
structure Nums (X : Ctx) (top : Word) : Prop where
  x2 : X.regs .x2 = top
  sp : X.sp.toNat = top.toNat - 96
  wf : WinFacts X.env top
  room : X.env.stackLimit.toNat + 96 ≤ top.toNat
  a8 : (X.regs .x11).toNat % 8 = 0
  aw : (top.toNat ≤ (X.regs .x11).toNat ∧ (X.regs .x11).toNat + 360 ≤ 0xc0000000) ∨
    (X.env.alloc.bottom ≤ (X.regs .x11).toNat ∧ (X.regs .x11).toNat + 360 ≤ X.env.alloc.top)
  s8 : (X.regs .x10).toNat % 8 = 0
  sw : (top.toNat ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 40 ≤ 0xc0000000) ∨
    (X.env.alloc.bottom ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 40 ≤ X.env.alloc.top)
  sa : (X.regs .x10).toNat + 40 ≤ (X.regs .x11).toNat ∨ (X.regs .x11).toNat + 360 ≤ (X.regs .x10).toNat
  q8 : (proofAddr X.m (X.regs .x11)).toNat % 8 = 0
  qw : (0x10000000 ≤ (proofAddr X.m (X.regs .x11)).toNat ∧
      (proofAddr X.m (X.regs .x11)).toNat + 48 ≤ 0x78000000) ∨
    (0xa0000000 ≤ (proofAddr X.m (X.regs .x11)).toNat ∧ (proofAddr X.m (X.regs .x11)).toNat + 48 ≤ 0xc0000000)
  qsa : (proofAddr X.m (X.regs .x11)).toNat + 48 ≤ (X.regs .x10).toNat ∨
    (X.regs .x10).toNat + 40 ≤ (proofAddr X.m (X.regs .x11)).toNat
  bsa : ∀ b ∈ X.bs, b.addr % 8 = 0 ∧ (b.addr + b.size ≤ (X.regs .x11).toNat ∨ (X.regs .x11).toNat + 360 ≤ b.addr) ∧
    (b.addr + b.size ≤ (X.regs .x10).toNat ∨ (X.regs .x10).toNat + 40 ≤ b.addr)
  oT : OffFree X.env X.live (X.regs .x11) 360
  oS : OffFree X.env X.live (X.regs .x10) 40

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

theorem nums_of {X : Ctx} {ret top : Word} (F : Fx X.env p i L n top X.m) (hE : Entry X need ret top) :
    Nums X top := by
  have hW := F.win
  have hroom := F.room
  have hwf := hW.winFacts
  have hwf' := hwf
  unfold WinFacts at hwf'
  have hx2 : X.regs .x2 = top := hE.1.1.2
  obtain ⟨-, ⟨hT, hdA, hrQ, hbA⟩, hoT, -, hdS, hs8, hoS, hapA, hapQ, hapB⟩ := hE.1.2.2.2.1.1.2
  have ha8 := hT.aligned
  have hq8 := hT.proof.aligned
  have hqn := hT.proof.nowrap
  rw [hx2] at hdA hrQ hdS
  unfold DstOk at hdA hdS
  unfold Rv64mc.Spec.Transcript.Apart at hapA hapQ
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Proof.byteSize, GenF.Layouts.ResultVecEE.byteSize]
    at hdA hdS hqn hapA hapQ hoT hoS
  rcases hrQ with h0 | ⟨hqw, -⟩
  · simp at h0
  rw [inWindow_iff, BitVec.toNat_ofNat] at hqw
  simp only [GenF.Layouts.Proof.byteSize] at hqw
  rw [Nat.mod_eq_of_lt (by omega)] at hqw
  have hbs : ∀ b ∈ X.bs, InHeapB X.env b := fun b hb => hT.proof.heap b hb
  refine ⟨hx2, ?_, hwf, by omega, ha8, by omega, hs8, by omega, by omega, hq8, by omega, by omega,
    fun b hb => ?_, hoT, hoS⟩
  · unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 96) rfl (by omega)
  · have h1 := hbA b hb
    have h2 := hapB b hb
    have h3 := hbs b hb
    unfold InHeapB at h3
    unfold Rv64mc.Spec.Transcript.Apart at h1 h2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1 h2
    simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.ResultVecEE.byteSize] at h1 h2
    exact ⟨h3.2.2, h1, h2⟩

/-- A frame slot's address as a number. -/
theorem at_toNat {X : Ctx} {top : Word} (N : Nums X top) {o : Nat} (ho : o < 96) :
    (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := by
  have := N.sp; have := N.room; have := N.wf; unfold WinFacts at this
  exact toNat_add_ofNat (by omega)

/-! ## The region the stores write -/

/-- **The transcript's 360 bytes and the slot's 40**, the words the inlined `next_scalar` and the result's stores
write. -/
def Rg (X : Ctx) (y : Word) : Prop :=
  ((X.regs .x11).toNat ≤ y.toNat ∧ y.toNat < (X.regs .x11).toNat + 360) ∨
    ((X.regs .x10).toNat ≤ y.toNat ∧ y.toNat < (X.regs .x10).toNat + 40)

theorem rg_wr {X : Ctx} {y : Word} (h : Rg X y) : X.Wr y := by
  refine .inr (.inl ?_)
  unfold roOut
  simp only [GenF.Layouts.ResultVecEE.byteSize, GenF.Layouts.Transcript.byteSize]
  unfold Rg at h
  omega

theorem rg_tr {X : Ctx} {top : Word} (N : Nums X top) {k : Nat} (hk : k < 360) :
    Rg X (X.regs .x11 + BitVec.ofNat 64 k) := by
  have := N.aw; have := N.wf; unfold WinFacts at this
  unfold Rg; rw [toNat_add_ofNat (by omega)]; omega

theorem rg_slot {X : Ctx} {top : Word} (N : Nums X top) {k : Nat} (hk : k < 40) :
    Rg X (X.regs .x10 + BitVec.ofNat 64 k) := by
  have := N.sw; have := N.wf; unfold WinFacts at this
  unfold Rg; rw [toNat_add_ofNat (by omega)]; omega

/-- The region lies in the heap or at or above the stack top. -/
theorem rg_num {X : Ctx} {top : Word} (N : Nums X top) {y : Word} (h : Rg X y) :
    (X.env.alloc.bottom ≤ y.toNat ∧ y.toNat < X.env.alloc.top) ∨ top.toNat ≤ y.toNat := by
  have := N.aw; have := N.sw; unfold Rg at h; omega

/-- The region lies in the entry's write set, at or above the stack top. -/
theorem rg_fr {X : Ctx} {top : Word} (N : Nums X top) (y : Word) (h : Rg X y) :
    X.Wr y ∧ (y.toNat < X.sp.toNat + 24 ∨ (X.regs .x2).toNat ≤ y.toNat) := by
  have := N.sp; have := N.room; have := N.wf; unfold WinFacts at this
  have := rg_num N h
  exact ⟨rg_wr h, by rw [N.x2]; omega⟩

/-- The static data kept by the region's stores. -/
theorem rg_static {X : Ctx} {top : Word} (N : Nums X top) {r : Reg → Word} {M M' : MachineState} (h : Fr X r M)
    (hf : FrameW (Rg X) M M') : X.env.Static M' :=
  EnvH.static_frameW h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hf fun y hy => by
    have := N.sp; have := N.room; have := N.wf; unfold WinFacts at this
    have := rg_num N hy
    omega

/-- **A block in use but not the caller's** misses every word of a region off the free heap. -/
theorem off_block {ae : AllocEnv} {env : EnvH} (he : env.alloc = ae) {g : LHeap} {live lv : List Hole}
    (hg : GhostOk ae g lv) (hl : ∀ c ∈ live, c ∈ lv) {b : Hole} (hb : b ∈ lv) (hbl : b ∉ live) {x : Word}
    {k : Nat} (ho : OffFree env live x k) {y : Nat} (hy1 : x.toNat ≤ y) (hy2 : y < x.toNat + k) : ¬ b.Mem y := by
  subst he
  intro hm
  have hk := hg.2.2.1.block b hb
  rw [hg.1, hg.2.1] at hk
  simp only [Hole.Mem, Hole.stop] at hm hk
  rcases ho with h0 | ⟨h1, -⟩ | ⟨c, hc, hc1, hc2⟩
  · omega
  · omega
  · have := hg.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ (hl c hc))
      (x := y) (by simp only [Hole.Mem, Hole.stop]; omega) (by simp only [Hole.Mem, Hole.stop]; omega)
    exact hbl (this ▸ hc)

/-- **A word of a region off the free heap is in no hole**, and outside the allocator's static. -/
theorem off_keep {env : EnvH} {g : LHeap} {live lv : List Hole} (hg : GhostOk env.alloc g lv)
    (hl : ∀ c ∈ live, c ∈ lv) (hwf : env.alloc.top ≤ 0x78000000 ∧ 0xa0000000 ≤ env.alloc.heap)
    {x : Word} {k : Nat} (ho : OffFree env live x k) {y : Word} (hy1 : x.toNat ≤ y.toNat)
    (hy2 : y.toNat < x.toNat + k) :
    ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      ∀ h ∈ g.list.holes, ¬ h.Mem y.toNat := by
  rcases ho with h0 | ⟨h1, h2⟩ | ⟨c, hc, hc1, hc2⟩
  · omega
  · exact ⟨by omega, fun h hh hm => by have := hole_free hg hh hm; omega⟩
  · have hk := hg.2.2.1.block c (hl c hc)
    rw [hg.2.1] at hk
    refine ⟨by simp only [Hole.stop] at hk; omega, fun h hh hm => (hole_free hg hh hm).2.2 c (hl c hc) ?_⟩
    simp only [Hole.Mem, Hole.stop]; omega

/-! ## Kept across the region's stores -/

variable {X : Ctx} {top : Word}

/-- **`Fr` kept** by a change inside the entry's write set, below the saved registers' slots or at or above the
stack top, with `sp`, `s8` to `s11`, the static data and the code as stated. -/
theorem fr_keep (N : Nums X top) {r r' : Reg → Word} {M M' : MachineState} {W : Word → Prop} (h : Fr X r M)
    (hf : FrameW W M M') (hW : ∀ a, W a → X.Wr a ∧ (a.toNat < X.sp.toNat + 24 ∨ (X.regs .x2).toNat ≤ a.toNat))
    (hst : X.env.Static M') (hc : M'.code = M.code) (e2 : r' .x2 = X.sp) (e24 : r' .x24 = r .x24)
    (e25 : r' .x25 = r .x25) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) : Fr X r' M' := by
  obtain ⟨-, s1, s8, s9, s18, s19, s20, s21, s22, s23, h24, h25, h26, h27, hFW, -, hcode⟩ := h
  have hx2 := congrArg BitVec.toNat N.x2
  have hsp := N.sp
  have hroom := N.room
  have hs : ∀ o, 24 ≤ o → o < 96 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 ho => hf _ fun hw => by
    have e : (X.at_ o).toNat = X.sp.toNat + o := at_toNat N ho
    have := (hW _ hw).2
    omega
  exact ⟨e2, (hs _ (by decide) (by decide)).trans s1, (hs _ (by decide) (by decide)).trans s8,
    (hs _ (by decide) (by decide)).trans s9, (hs _ (by decide) (by decide)).trans s18,
    (hs _ (by decide) (by decide)).trans s19, (hs _ (by decide) (by decide)).trans s20,
    (hs _ (by decide) (by decide)).trans s21, (hs _ (by decide) (by decide)).trans s22,
    (hs _ (by decide) (by decide)).trans s23, e24.trans h24, e25.trans h25, e26.trans h26, e27.trans h27,
    fun y hy => (hf y fun hw => hy (hW y hw).1).trans (hFW y hy), hst, hc.trans hcode⟩

theorem hp_keep (N : Nums X top) {M M' : MachineState} {bP : List Hole} {δ : Nat} (h : Hp X M bP δ)
    (hf : FrameW (Rg X) M M') : Hp X M' bP δ := by
  obtain ⟨g, lv, hA, hperm, hfr, hhi⟩ := h
  have hl : ∀ c ∈ X.live, c ∈ lv := fun c hc => hperm.symm.subset (List.mem_append_right _ hc)
  have hwf := N.wf
  unfold WinFacts at hwf
  refine ⟨g, lv, allocAt_keep' hA hf fun y hy => ?_, hperm, hfr, hhi⟩
  rcases hy with hy | hy
  · exact off_keep hA.1 hl ⟨by omega, by omega⟩ N.oT hy.1 hy.2
  · exact off_keep hA.1 hl ⟨by omega, by omega⟩ N.oS hy.1 hy.2

/-- **The buffer's words are kept** by any frame missing its block's bytes. -/
theorem body_keep' {M M' : MachineState} {cap : Nat} {ptr : Word} {zs : List E} {bP : List Hole}
    (h : BodyE M cap ptr zs bP) (hk : ∀ b ∈ bP, ∀ y : Word, b.Mem y.toNat → M'.getMem y = M.getMem y) :
    BodyE M' cap ptr zs bP := by
  obtain ⟨hl, hw, hB, hE⟩ := h
  refine ⟨hl, hw, hB, elist_keep hE fun y h1 h2 => ?_⟩
  simp only [List.length_map] at h2
  rcases hB with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  · refine hk b (List.mem_singleton_self b) y ?_
    have := le_alignSize (GenF.Layouts.E.byteSize * cap)
    simp only [GenF.Layouts.E.byteSize] at this hbs
    simp only [Hole.Mem, Hole.stop]; omega

theorem body_keep (N : Nums X top) {M M' : MachineState} {cap : Nat} {ptr : Word} {zs : List E}
    {bP : List Hole} {δ : Nat} (h : BodyE M cap ptr zs bP) (hH : Hp X M bP δ) (hf : FrameW (Rg X) M M') :
    BodyE M' cap ptr zs bP := by
  obtain ⟨g, lv, hA, hperm, hfr, -⟩ := hH
  have hl : ∀ c ∈ X.live, c ∈ lv := fun c hc => hperm.symm.subset (List.mem_append_right _ hc)
  refine body_keep' h fun b hb y hm => hf y fun hr => ?_
  have hbl : b ∈ lv := hperm.symm.subset (List.mem_append_left _ hb)
  rcases hr with hr | hr
  · exact off_block rfl hA.1 hl hbl (hfr b hb) N.oT hr.1 hr.2 hm
  · exact off_block rfl hA.1 hl hbl (hfr b hb) N.oS hr.1 hr.2 hm

/-! ## The cuts at labels 98 and 123 -/

/-- **At label 98** (pc 196): the value's scalar `v` read into `s5`, `s6`, the cursor stored past it, no ground
challenge waiting, the queue empty; the buffer, the heap, the transcript at `t'` with the cursor advanced, the
rest. -/
def S98 (X : Ctx) (zs : List E) (t' : Model.TState) (v : E) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X r ∧ zs.length = X.vars ∧ r .x21 = (Model.limbs v).1 ∧ r .x22 = (Model.limbs v).2 ∧
    t'.proof.stream[t'.streamOffset]? = some v ∧ t'.sponge.ground = none ∧ t'.sponge.nPending = 0 ∧
    ∃ bP, Buf X r M bP zs ∧ Hp X M bP (readOodP X.vars) ∧
      Tr X M { t' with streamOffset := t'.streamOffset + 1 } ∧ Rest X (restK 0 zs) t'

/-- **At label 123** (pc 246): the stream exhausted; the buffer, the heap, the rest and the panic. -/
def S123 (X : Ctx) (zs : List E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X r ∧ zs.length = X.vars ∧ t'.proof.stream[t'.streamOffset]? = none ∧
    ∃ bP, Buf X r M bP zs ∧ Hp X M bP (readOodP X.vars) ∧ Rest X (restK 0 zs) t' ∧ PRest X (restFail 0) t'

/-- **Labels 85 to 97, a scalar left and no ground challenge**: to `S98`. -/
theorem s98_of (N : Nums X top) {zs : List E} {t' : Model.TState} {r r' : Reg → Word} {M : MachineState}
    (h : R2At X zs t' r M)
    (hc : M.getMem (X.regs .x11 + 336#64) < M.getMem (M.getMem (X.regs .x11 + 328#64) + 16#64))
    (hg : M.getMem (X.regs .x11) = 0#64)
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = X.regs .x10) (e9 : r' .x9 = r .x9) (e18 : r' .x18 = X.regs .x11)
    (e19 : r' .x19 = r .x19) (e20 : r' .x20 = r .x20) (e24 : r' .x24 = r .x24) (e25 : r' .x25 = r .x25)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27)
    (e21 : r' .x21 = M.getMem (M.getMem (M.getMem (X.regs .x11 + 328#64) + 8#64) +
      M.getMem (X.regs .x11 + 336#64) <<< 4))
    (e22 : r' .x22 = M.getMem (M.getMem (M.getMem (X.regs .x11 + 328#64) + 8#64) +
      M.getMem (X.regs .x11 + 336#64) <<< 4 + 8#64)) :
    ∃ v, S98 X zs t' v r' (M.setMem (X.regs .x11 + 336#64) (M.getMem (X.regs .x11 + 336#64) + 1#64)) := by
  obtain ⟨hFr, ⟨-, k9, -⟩, hlen, bP, ⟨b20, hB⟩, hHp, ⟨hT, hpa⟩, hnp, hRest, -⟩ := h
  obtain ⟨v, hv, -, -, -, -, hv0, hv1⟩ := elem hT hc
  have hg' : t'.sponge.ground = none := by
    rcases ground_word (sponge0 hT) with h | h
    · exact h.1
    · exact absurd (hg.symm.trans h.2) (by decide)
  have hbs : ∀ b ∈ X.bs, b.addr + b.size ≤ (X.regs .x11).toNat ∨
      (X.regs .x11).toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr := fun b hb => (N.bsa b hb).2.1
  have hoff := hT.streamOffset
  simp only [GenF.Layouts.Transcript.stream_offset] at hoff
  have hT' := nextScalar_cursor hT hbs hv
  rw [← hoff] at hT'
  have hn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have hf : FrameW (Rg X) M (M.setMem (X.regs .x11 + 336#64) (M.getMem (X.regs .x11 + 336#64) + 1#64)) :=
    (FrameW.refl _ M).setMem (rg_tr N (k := 336) (by decide))
  refine ⟨v, fr_keep N hFr hf (rg_fr N) (rg_static N hFr hf) MachineState.code_setMem e2 e24 e25 e26 e27,
    ⟨e8, e9.trans k9, e18⟩, hlen, e21.trans hv0, e22.trans hv1, hv, hg', hnp, bP, ⟨e20.trans b20, ?_⟩,
    hp_keep N hHp hf, ⟨hT', ?_⟩, hRest⟩
  · rw [e19]; exact body_keep N hB hHp hf
  · unfold proofAddr at hpa ⊢
    simp only [GenF.Layouts.Transcript.proof] at hpa ⊢
    rw [MachineState.getMem_setMem_ne (Proof.Transcript.add_ne_add (n := 360) hn (by decide) (by decide)
      (by decide))]
    exact hpa

/-- **Labels 85 to 88, the stream exhausted**: to `S123`. -/
theorem s123_of (N : Nums X top) {zs : List E} {t' : Model.TState} {r r' : Reg → Word} {M : MachineState}
    (h : R2At X zs t' r M)
    (hc : M.getMem (M.getMem (X.regs .x11 + 328#64) + 16#64) ≤ M.getMem (X.regs .x11 + 336#64))
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = X.regs .x10) (e9 : r' .x9 = r .x9) (e18 : r' .x18 = X.regs .x11)
    (e19 : r' .x19 = r .x19) (e20 : r' .x20 = r .x20) (e24 : r' .x24 = r .x24) (e25 : r' .x25 = r .x25)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) : S123 X zs t' r' M := by
  obtain ⟨hFr, ⟨-, k9, -⟩, hlen, bP, ⟨b20, hB⟩, hHp, ⟨hT, -⟩, -, hRest, hPR⟩ := h
  exact ⟨fr_keep N hFr (FrameW.refl _ M) (rg_fr N) (rg_static N hFr (FrameW.refl _ M)) rfl e2 e24 e25 e26 e27,
    ⟨e8, e9.trans k9, e18⟩, hlen, stream_none hT hc, bP, ⟨e20.trans b20, by rw [e19]; exact hB⟩, hHp, hRest, hPR⟩

/-- **`absorb`'s assertion at label 97**, a scalar left and a ground challenge waiting: the call panics. -/
theorem fail_of {zs : List E} {t' : Model.TState} {r : Reg → Word} {M : MachineState} (h : R2At X zs t' r M)
    (hc : M.getMem (X.regs .x11 + 336#64) < M.getMem (M.getMem (X.regs .x11 + 328#64) + 16#64))
    (hg : M.getMem (X.regs .x11) ≠ 0#64) : readOodFail X.vars X.t := by
  obtain ⟨-, -, -, -, -, -, ⟨hT, -⟩, -, -, hPR⟩ := h
  obtain ⟨v, hv, -⟩ := elem hT hc
  refine hPR.2 ⟨[], t', rfl, by rw [hv]; rfl, ?_⟩
  rcases ground_word (sponge0 hT) with h | h
  · exact absurd h.2 hg
  · exact Option.isSome_iff_ne_none.2 h.1

end Rv64mc.ProofF.Whir.ReadOod
