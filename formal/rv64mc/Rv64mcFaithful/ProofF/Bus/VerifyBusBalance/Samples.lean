/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Samples

  **Parts B5 to B7 of `verify_bus_balance`** (wave B2), labels 269 to 533: the weights' sixteen samples and
  `beta`, unrolled. Each block (`Smp k` at label `269` for `k = 0`, `284 + 16 (k - 1)` for `1 ≤ k ≤ 15`) calls
  `duplex`, stores the challenge in lanes `0`, `1` as sample `k`, and clears the ground challenge's tag; it then tests
  the tag it read after `duplex` for a challenge cached for sample `k + 1`. No challenge is ever cached there:
  `duplex` keeps the sponge's ground challenge, and `Smp k` has none (`smp_tag`), so each block goes to the next
  with `Smp (k + 1)`. The last block (512) also writes the weights' `Vec` header; `beta` is one more `duplex`
  (529) to `Wts` (534).

  ## Main results

  * `own_byte`, `Vx.blk_keep`, `Vx.tr_blk`, `esAt_keep`, `esAt_snoc`: writes into a block the cut owns
  * `smp_snoc`: one more sample in `Smp`'s Model
  * `Vx.smp_tag`, `Vx.smp_step`: a block's `duplex` and stores, from `Smp k` to `Smp (k + 1)`
  * `Vx.smp_wts`, `hdr_win`: `Wts` from the weights' header and `beta`; a frame word's window
  * `blk0` to `blk16`: the blocks' runs (`blk15` writes the header, `blk16` is `beta`)
  * `smp_b5_0`, `smp_b5_1`, `smp_b6`, `smp_b7`: parts B5 (from 269 or 284 to 380), B6 (to 476), B7 (to 534)
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Common
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep
import Rv64mcFaithful.ProofF.Layout.FormLemmas

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Shared.TranscriptStep (ground_word)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-! ## Writes into a block the cut owns -/

/-- **A byte of a block the cut owns** is in the heap, in no entry block and in no hole. -/
theorem own_byte {lv own : List Hole} {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hp : lv.Perm (own ++ live0))
    (hA : AllocAt env.alloc M g lv) {b : Hole} (hb : b ∈ own) {x : Word} (h1 : b.addr ≤ x.toNat)
    (h2 : x.toNat < b.addr + b.size) :
    env.alloc.bottom ≤ x.toNat ∧ x.toNat < env.alloc.top ∧ ∀ b0 ∈ live0, ¬ b0.Mem x.toNat := by
  have hc := hA.1.2.2.1
  have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ hb)
  obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl
  refine ⟨by omega, by omega, fun b0 hb0 hm => ?_⟩
  have hb0l : b0 ∈ lv := hp.symm.subset (List.mem_append_right _ hb0)
  have he : b = b0 := hc.eq_of_mem (List.mem_append_right _ hbl) (List.mem_append_right _ hb0l)
    (x := x.toNat) (by simp only [Hole.Mem, Hole.stop]; omega) hm
  subst he
  exact (List.disjoint_of_nodup_append (hp.nodup_iff.1 (canon_nodup hc))) hb hb0

/-- **`es` kept** by a memory that keeps their bytes. -/
theorem esAt_keep {M M' : MachineState} {a : Word} {es : List E} (ha : a.toNat + 16 * es.length < 2 ^ 64)
    (h : EsAt M a es)
    (hk : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 16 * es.length → M'.getMem x = M.getMem x) :
    EsAt M' a es := fun j hj => by
  obtain ⟨h0, h1⟩ := h j hj
  have e0 : (a + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 GenF.Layouts.E.c0).toNat = a.toNat + 16 * j := by
    simp only [GenF.Layouts.E.c0, BitVec.add_zero]; exact toNat_add_ofNat (by omega)
  have e1 : (a + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 GenF.Layouts.E.c1).toNat = a.toNat + 16 * j + 8 := by
    simp only [GenF.Layouts.E.c1]
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  exact ⟨(hk _ (by omega) (by omega)).trans h0, (hk _ (by omega) (by omega)).trans h1⟩

/-- **One more `E` stored** after `es`: its two limbs at `a + 16 |es|` and `+ 8`. -/
theorem esAt_snoc {M : MachineState} {a : Word} {es : List E} (ha : a.toNat + 16 * (es.length + 1) < 2 ^ 64)
    (h : EsAt M a es) (e : E) :
    EsAt ((M.setMem (a + BitVec.ofNat 64 (16 * es.length)) (Model.limbs e).1).setMem
      (a + BitVec.ofNat 64 (16 * es.length + 8)) (Model.limbs e).2) a (es ++ [e]) := fun j hj => by
  have nt : ∀ x y : Word, x.toNat ≠ y.toNat → x ≠ y := fun x y h he => h (he ▸ rfl)
  have ec0 : ∀ j, (a + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 GenF.Layouts.E.c0) = a + BitVec.ofNat 64 (16 * j) :=
    fun j => by simp only [GenF.Layouts.E.c0, BitVec.add_zero]
  have ec1 : ∀ j, (a + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 GenF.Layouts.E.c1) =
      a + BitVec.ofNat 64 (16 * j + 8) := fun j => by
    simp only [GenF.Layouts.E.c1]; rw [BitVec.add_assoc, BitVec.ofNat_add]
  have et : ∀ c, c < 16 * (es.length + 1) → (a + BitVec.ofNat 64 c).toNat = a.toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  simp only [List.length_append, List.length_singleton] at hj
  unfold EAtH
  rw [ec0, ec1]
  have ne : ∀ c d, c < 16 * (es.length + 1) → d < 16 * (es.length + 1) → c ≠ d →
      a + BitVec.ofNat 64 c ≠ a + BitVec.ofNat 64 d := fun c d hc hd h =>
    nt _ _ (by rw [et _ hc, et _ hd]; omega)
  rcases Nat.lt_or_ge j es.length with hj' | hj'
  · obtain ⟨h0, h1⟩ := h j hj'
    rw [ec0] at h0
    rw [ec1] at h1
    rw [List.getElem_append_left hj', MachineState.getMem_setMem_ne (ne _ _ (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega) (by omega) (by omega)), h0,
      MachineState.getMem_setMem_ne (ne _ _ (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega) (by omega) (by omega)), h1]
    exact ⟨rfl, rfl⟩
  · obtain rfl : j = es.length := by omega
    rw [List.getElem_append_right (Nat.le_refl _), MachineState.getMem_setMem_ne
      (ne _ _ (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
    simp

/-- **One more sample in `Smp`'s Model.** -/
theorem smp_snoc {k : Nat} {ws : List E} {tk : Model.TState}
    (h : (do grdRun l; Model.TM.samples k).run t = some (ws, tk)) :
    (do grdRun l; Model.TM.samples (k + 1)).run t =
      some (ws ++ [tk.sponge.sample.1], { tk with sponge := tk.sponge.sample.2 }) := by
  rw [StateT.run_bind] at h ⊢
  rcases hg : (grdRun l).run t with _ | ⟨⟨⟩, tg⟩ <;> rw [hg] at h
  · cases h
  · exact Model.samples_snoc k h

/-- **`wtsRun` from the sixteen samples**, then `beta`. -/
theorem wts_model {ws : List E} {tk : Model.TState}
    (h : (do grdRun l; Model.TM.samples 16).run t = some (ws, tk)) :
    (wtsRun l).run t = some ((ws, tk.sponge.sample.1), { tk with sponge := tk.sponge.sample.2 }) := by
  rw [StateT.run_bind] at h
  unfold wtsRun
  rw [StateT.run_bind, show (1 <<< 4 : Nat) = 16 from rfl]
  revert h
  rcases (grdRun l).run t with _ | ⟨⟨⟩, tg⟩ <;> intro h
  · cases h
  · simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
    rw [StateT.run_bind, h]
    rfl

/-- **The weights' header** at `sp + 0x2c0` (labels 508 to 510, 524 to 526): capacity 16, the buffer `x8`, length
16. -/
def Hdr (R0 regs : Reg → Word) (m : MachineState) : Prop :=
  m.getMem (spOf R0 + 0x2c0#64) = 16#64 ∧ m.getMem (spOf R0 + 0x2c8#64) = regs .x8 ∧
    m.getMem (spOf R0 + 0x2d0#64) = 16#64

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **Writes into one of the cut's blocks `b` and the squeeze cache's tag** keep `Fr`, the heap, the layouts (`b`
not theirs) and the frame. -/
theorem blk_keep {live own bL : List Hole} {spent : Nat} {regs' : Reg → Word} {M M' : MachineState}
    (h : Fr env live0 R0 m0 regs M) (hh : HeapAt env live0 τ0 live M own spent) (hL : LayoutsAt l (spOf R0) M bL)
    (hbL : ∀ c ∈ bL, c ∈ own) {b : Hole} (hb : b ∈ own) (hbn : b ∉ bL)
    (hf : FrameW (fun x => x = R0 .x12 ∨ (b.addr ≤ x.toNat ∧ x.toNat < b.addr + b.size)) M M')
    (hx2 : regs' .x2 = spOf R0) :
    Fr env live0 R0 m0 regs' M' ∧ HeapAt env live0 τ0 live M' own spent ∧ LayoutsAt l (spOf R0) M' bL ∧
      ∀ x : Word, (spOf R0).toNat ≤ x.toNat → x.toNat < top.toNat → M'.getMem x = M.getMem x := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hn := (V.pre.2.1.2.1.1).nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => hh.perm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := hh.budget
  have hbl : b ∈ live := hh.perm.symm.subset (List.mem_append_left _ hb)
  obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl
  have hoT := V.pre.2.1.2.2.1
  have t0 := V.ta_off (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  -- the frame's words are kept
  have hfr : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → x.toNat < top.toNat → M'.getMem x = M.getMem x :=
    fun x h1 h2 => hf x fun hw => by
      rcases hw with rfl | ⟨h3, h4⟩
      · omega
      · omega
  -- every write is outside a step's write set
  have hW : ∀ x, (x = R0 .x12 ∨ (b.addr ≤ x.toNat ∧ x.toNat < b.addr + b.size)) →
      ¬ StepW env live env.stackLimit x := fun x hx => by
    rcases hx with rfl | ⟨h3, h4⟩
    · exact V.notStep_ta hl (by omega) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
    · exact notStep_block hA hbl h3 h4
  have hA' := allocAt_frameW hA hf hW
  refine ⟨⟨hx2, h.frame.trans hf fun a ha => ?_, Saved.keep' h.saved (by omega) fun a h1 h2 => hfr a (by omega)
    (by omega), ?_⟩, ⟨hh.perm, ⟨τ, g, hA', ho, hhi⟩, ⟨τ, ⟨g, hA', ho, hhi⟩, hτ⟩⟩, ?_, hfr⟩
  · rcases ha with rfl | ⟨h3, h4⟩
    · exact .inr (.inr (.inr (.inr ⟨Nat.le_refl _, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)))
    · obtain ⟨d1, d2, d3⟩ := own_byte hh.perm hA hb h3 h4
      exact .inr (.inr (.inl ⟨d1, d2, d3⟩))
  · have e : (R0 .x12 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat =
        (R0 .x12).toNat + GenF.Layouts.Transcript.proof :=
      toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)
    unfold proofAddr
    rw [hf _ fun hw => ?_]
    · exact h.proof
    rcases hw with he | ⟨h3, h4⟩
    · have := congrArg BitVec.toNat he
      simp only [e, GenF.Layouts.Transcript.proof] at this; omega
    · exact off_own hh.perm hA hoT (by simp only [e, GenF.Layouts.Transcript.proof]; omega)
        (by simp only [e, GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize]; omega) b hb ⟨h3, h4⟩
  · refine LayoutsAt.keep hL (by omega) fun x hx => hf x fun hw => ?_
    rcases hx with ⟨h1, h2⟩ | ⟨c, hc, h1, h2⟩
    · rcases hw with rfl | ⟨h3, h4⟩
      · omega
      · omega
    · rcases hw with rfl | ⟨h3, h4⟩
      · exact off_own hh.perm hA hoT (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega) c
          (hbL c hc) ⟨h1, h2⟩
      · have hcl : c ∈ live := hh.perm.symm.subset (List.mem_append_left _ (hbL c hc))
        have he : b = c := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hbl) (List.mem_append_right _ hcl)
          (x := x.toNat) (by simp only [Hole.Mem, Hole.stop]; omega) (by simp only [Hole.Mem, Hole.stop]; omega)
        exact hbn (he ▸ hc)

/-- **The transcript across writes into one of the cut's blocks.** -/
theorem tr_blk {live own : List Hole} {spent : Nat} {M M' : MachineState} {t' : Model.TState}
    (hh : HeapAt env live0 τ0 live M own spent) (htr : TranscriptAtH env M (R0 .x12) t' bs)
    (hpa : proofAddr M (R0 .x12) = proofAddr m0 (R0 .x12)) {b : Hole} (hb : b ∈ own)
    (hf : FrameW (fun x => b.addr ≤ x.toNat ∧ x.toNat < b.addr + b.size) M M') :
    TranscriptAtH env M' (R0 .x12) t' bs := by
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hh.budget
  have hbl : b ∈ live := hh.perm.symm.subset (List.mem_append_left _ hb)
  obtain ⟨c1, c2, c3⟩ := allocAt_block hA hbl
  refine htr.keep hf (fun x h1 h2 hw => ?_) (fun x h1 h2 hw => ?_) (fun b0 hb0 x h1 h2 hw => ?_)
  · exact off_own hh.perm hA V.pre.2.1.2.2.1 h1 h2 b hb hw
  · have hal := htr.proof.aligned
    rw [hpa] at h1 h2 hal
    have h1' : (proofAddr m0 (R0 .x12)).toNat ≤ x.toNat := by omega
    exact off_own hh.perm hA V.pre.2.1.2.2.2.1 h1' h2 b hb hw
  · have hb0l : b0 ∈ live0 := V.pre.2.1.1 b0 hb0
    obtain ⟨d1, d2, d3⟩ := allocAt_block hA (hh.perm.symm.subset (List.mem_append_right _ hb0l))
    exact (own_byte hh.perm hA hb hw.1 hw.2).2.2 b0 hb0l ⟨by omega, by simp only [Hole.stop]; omega⟩

omit V in
/-- **No challenge waits at `Smp`**: the tag word is `None`'s. -/
theorem smp_ground {bL : List Hole} {k : Nat} {ws : List E} {tk : Model.TState}
    (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL k ws tk) : tk.sponge.ground = none := by
  rcases h.transcript.ground_cases with ⟨hg, -⟩ | ⟨e, -, h1, -⟩
  · exact hg
  · have := h.empty
    rw [show R0 .x12 + BitVec.ofNat 64 GenF.Layouts.OptionE.tagOffset = R0 .x12 from BitVec.add_zero _, h1] at this
    exact absurd this (by simp [GenF.Layouts.OptionE.None.tag])

omit V in
/-- **No challenge is cached after a block's `duplex`**: `duplex` keeps the ground challenge, and `Smp` has none. -/
theorem smp_tag {bL : List Hole} {k : Nat} {ws : List E} {tk : Model.TState}
    (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL k ws tk) {m1 : MachineState}
    (hs : Spec.Transcript.SpongeAt m1 (R0 .x12) tk.sponge.duplex) : m1.getMem (R0 .x12) = 0#64 := by
  rcases ground_word hs with ⟨-, h0⟩ | ⟨hne, -⟩
  · exact h0
  · have e : tk.sponge.duplex.ground = tk.sponge.ground := by simp only [Model.SpongeRust.duplex]
    exact absurd (e.trans (smp_ground h)) hne

/-- **Where the transcript and its proof lie**, for a callee at the function's `sp`. -/
theorem ta_place {M : MachineState} (hpa : proofAddr M (R0 .x12) = proofAddr m0 (R0 .x12)) :
    ((R0 .x12).toNat + GenF.Layouts.Transcript.byteSize ≤ env.stackLimit.toNat ∨
      (spOf R0).toNat ≤ (R0 .x12).toNat) ∧
    ((proofAddr M (R0 .x12)).toNat + GenF.Layouts.Proof.byteSize ≤ env.stackLimit.toNat ∨
      (spOf R0).toNat ≤ (proofAddr M (R0 .x12)).toNat) := by
  have hs := V.sp_toNat
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hd := V.pre.2.1.2.1.2.1
  have hr := V.pre.2.1.2.1.2.2.1
  have hal := (V.pre.2.1.2.1.1).proof.aligned
  rw [V.x2] at hd hr
  rw [hpa]
  unfold DstOk at hd
  unfold ReadOk at hr
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Proof.byteSize] at hd hr ⊢
  omega

/-- **A weights block's `duplex`** from `Smp k` (its frame `hf`, its post `hs`): the frame, heap, layouts, frame words
and samples kept, the challenge in lanes `0`, `1`, the transcript at the Model's next state. -/
theorem smp_dup {bL : List Hole} {k : Nat} {ws : List E} {tk : Model.TState}
    (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL k ws tk) (hk : k ≤ 16) {m1 : MachineState}
    (hf : FrameW (StackW env (top + 18446744073709550128#64) fun a =>
      (R0 .x12).toNat ≤ a.toNat ∧ a.toNat < (R0 .x12).toNat + GenF.Layouts.Sponge.byteSize) m m1)
    (hs : Spec.Transcript.SpongeAt m1 (R0 .x12) tk.sponge.duplex) :
    Fr env live0 R0 m0 regs m1 ∧
      HeapAt env live0 τ0 live m1 (bL ++ eBuf (regs .x8) 16)
        (layoutsP l + alignSize (16 * GenF.Layouts.E.byteSize)) ∧
      LayoutsAt l (spOf R0) m1 bL ∧
      (∀ c : Nat, c < 0x5d0 → m1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c)) ∧
      EsAt m1 (regs .x8) ws ∧ m1.getMem (R0 .x12 + 24#64) = (Model.limbs tk.sponge.sample.1).1 ∧
      m1.getMem (R0 .x12 + 32#64) = (Model.limbs tk.sponge.sample.1).2 ∧
      TranscriptAtH env m1 (R0 .x12) { tk with sponge := tk.sponge.sample.2 } bs ∧
      proofAddr m1 (R0 .x12) = proofAddr m0 (R0 .x12) := by
  have hs' := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  rw [← V.sp_eq] at hf
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hbs := V.bs_apart hA hl
  have hn := h.transcript.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have hfT : FrameW (TrW env R0 (spOf R0)) m m1 := hf.mono fun a ha => by
    rcases ha with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · exact .inr ⟨h1, by
        simp only [GenF.Layouts.Sponge.byteSize, GenF.Layouts.Transcript.byteSize] at h2 ⊢; omega⟩
  have hpa1 : proofAddr m1 (R0 .x12) = proofAddr m (R0 .x12) := by
    have e : (R0 .x12 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = (R0 .x12).toNat + 328 :=
      toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)
    unfold proofAddr
    refine hf _ fun hw => ?_
    rcases hw with hw | ⟨h1, h2⟩
    · exact V.notStep_ta hl (sp' := spOf R0) (by omega) (by rw [e]; omega)
        (by rw [e]; simp only [GenF.Layouts.Transcript.byteSize]; omega) (.inl hw)
    · simp only [GenF.Layouts.Sponge.byteSize, e] at h2; omega
  have hpl := V.ta_place (h.fr.proof)
  have hfr1 := V.fr_call h.fr hfT (Nat.le_refl _) h.fr.sp hpa1
  have hh1 := V.heap_call h.heap hfT
  have hL1 : LayoutsAt l (spOf R0) m1 bL := by
    obtain ⟨τ', ⟨g', hA', -, -⟩, -⟩ := h.heap.budget
    refine LayoutsAt.keep h.layouts (by omega) fun x hx => hf x fun hw => ?_
    rcases hx with ⟨h1, h2⟩ | ⟨c, hc, h1, h2⟩
    · rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · omega
      · have h4' : x.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize := by
          simp only [GenF.Layouts.Sponge.byteSize, GenF.Layouts.Transcript.byteSize] at h4 ⊢; omega
        have := V.ta_off h3 h4'
        omega
    · have hcl : c ∈ live := h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ hc))
      obtain ⟨d1, d2, -⟩ := allocAt_block hA' hcl
      rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · omega
      · have h4' : x.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize := by
          simp only [GenF.Layouts.Sponge.byteSize, GenF.Layouts.Transcript.byteSize] at h4 ⊢; omega
        exact off_own h.heap.perm hA' V.pre.2.1.2.2.1 h3 h4' c (List.mem_append_left _ hc) ⟨h1, h2⟩
  have hg := smp_ground h
  have htr1 := h.transcript.of_duplex hbs hs hf hpl.1 hpl.2
  obtain ⟨l0, l1, htr2⟩ := TranscriptAtH.sample_squeeze hg htr1
  have hbo : (⟨(regs .x8).toNat, alignSize 256⟩ : Hole) ∈ bL ++ eBuf (regs .x8) 16 := by simp [eBuf, vBuf]
  have hal256 : alignSize 256 = 256 := by decide
  have hbl : (⟨(regs .x8).toNat, alignSize 256⟩ : Hole) ∈ live :=
    h.heap.perm.symm.subset (List.mem_append_left _ hbo)
  obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl
  dsimp only at c1 c2
  simp only [hal256] at c2
  have hwl := h.weights.2
  have hes1 : EsAt m1 (regs .x8) ws := esAt_keep (by omega) h.weights.1 fun x h1 h2 => hf x fun hw => by
    rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · omega
    · have h4' : x.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize := by
        simp only [GenF.Layouts.Sponge.byteSize, GenF.Layouts.Transcript.byteSize] at h4 ⊢; omega
      exact off_own h.heap.perm hA V.pre.2.1.2.2.1 h3 h4' _ hbo ⟨by omega, by simp only [hal256]; omega⟩
  exact ⟨hfr1, hh1, hL1, fun c hc => V.call_frame hfT (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega)
    (by rw [V.frame_toNat hc]; omega), hes1, l0, l1, htr2, hpa1.trans h.fr.proof⟩

/-- **A weights block** (labels `269 + 16 k`, roughly): from `Smp k`, after `duplex`'s call (its frame `hf`, its post
`hs`), sample `k` from lanes `0`, `1` stored at `x8 + 16 k`, the tag cleared: `Smp (k + 1)`. -/
theorem smp_step {bL : List Hole} {k : Nat} {ws : List E} {tk : Model.TState}
    (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL k ws tk) (hk : k < 16) {m1 : MachineState}
    (hf : FrameW (StackW env (top + 18446744073709550128#64) fun a =>
      (R0 .x12).toNat ≤ a.toNat ∧ a.toNat < (R0 .x12).toNat + GenF.Layouts.Sponge.byteSize) m m1)
    (hs : Spec.Transcript.SpongeAt m1 (R0 .x12) tk.sponge.duplex)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r8 : regs' .x8 = regs .x8) (r9 : regs' .x9 = R0 .x12)
    (r25 : regs' .x25 = R0 .x10) (r27 : regs' .x27 = R0 .x11) (r26 : regs' .x26 = allocW env)
    (rw : LayoutRegs l R0 m0 regs') {a0 a1 : Word} (ha0 : a0 = regs .x8 + BitVec.ofNat 64 (16 * k))
    (ha1 : a1 = regs .x8 + BitVec.ofNat 64 (16 * k + 8)) :
    Smp env l t bs live0 R0 m0 τ0 live regs'
      (((m1.setMem a0 (m1.getMem (R0 .x12 + 24#64))).setMem a1 (m1.getMem (R0 .x12 + 32#64))).setMem (R0 .x12) 0#64)
      bL (k + 1) (ws ++ [tk.sponge.sample.1]) { tk with sponge := tk.sponge.sample.2 } := by
  subst ha0 ha1
  have hs' := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hbs := V.bs_apart hA hl
  have hn := h.transcript.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have hg := smp_ground h
  obtain ⟨hfr1, hh1, hL1, hk1, hes1, l0, l1, htr2, hpa1⟩ := V.smp_dup h hk.le hf hs
  -- the weights' block
  obtain ⟨τ1, ⟨g1, hA1, -, -⟩, -⟩ := hh1.budget
  have heb : eBuf (regs .x8) 16 = [⟨(regs .x8).toNat, alignSize 256⟩] := by simp [eBuf, vBuf]
  have hbo : (⟨(regs .x8).toNat, alignSize 256⟩ : Hole) ∈ bL ++ eBuf (regs .x8) 16 := by rw [heb]; simp
  have hnd := hh1.perm.nodup_iff.1 (canon_nodup hA1.1.2.2.1)
  rw [heb] at hnd
  have hbn : (⟨(regs .x8).toNat, alignSize 256⟩ : Hole) ∉ bL := fun hm =>
    (List.disjoint_of_nodup_append (List.Nodup.of_append_left hnd)) hm (List.mem_singleton_self _)
  have hbl : (⟨(regs .x8).toNat, alignSize 256⟩ : Hole) ∈ live :=
    hh1.perm.symm.subset (List.mem_append_left _ hbo)
  obtain ⟨c1, c2, -⟩ := allocAt_block hA1 hbl
  have hal256 : alignSize 256 = 256 := by decide
  dsimp only at c1 c2
  simp only [hal256] at c2
  have e0 : (regs .x8 + BitVec.ofNat 64 (16 * k)).toNat = (regs .x8).toNat + 16 * k := toNat_add_ofNat (by omega)
  have e1 : (regs .x8 + BitVec.ofNat 64 (16 * k + 8)).toNat = (regs .x8).toNat + 16 * k + 8 :=
    toNat_add_ofNat (by omega)
  have hf2 : FrameW (fun x => (⟨(regs .x8).toNat, alignSize 256⟩ : Hole).addr ≤ x.toNat ∧
      x.toNat < (⟨(regs .x8).toNat, alignSize 256⟩ : Hole).addr +
        (⟨(regs .x8).toNat, alignSize 256⟩ : Hole).size) m1
      ((m1.setMem (regs .x8 + BitVec.ofNat 64 (16 * k)) (m1.getMem (R0 .x12 + 24#64))).setMem
        (regs .x8 + BitVec.ofNat 64 (16 * k + 8)) (m1.getMem (R0 .x12 + 32#64))) :=
    ((FrameW.refl _ _).setMem ⟨by simp only [e0]; omega, by simp only [e0, hal256]; omega⟩).setMem
      ⟨by simp only [e1]; omega, by simp only [e1, hal256]; omega⟩
  have htr3 := (V.tr_blk hh1 htr2 hpa1 hbo hf2).take_none hbs
    (by simp [Model.SpongeRust.sample, hg, Model.SpongeRust.duplex])
  obtain ⟨hfr3, hh3, hL3, hk3⟩ := V.blk_keep hfr1 hh1 hL1 (fun c hc => List.mem_append_left _ hc) hbo hbn
    ((hf2.mono fun _ h => .inr h).setMem (v := 0#64) (.inl rfl)) r2
  have hkw : ∀ c : Nat, c < 0x5d0 → _ := fun c hc =>
    (hk3 (spOf R0 + BitVec.ofNat 64 c) (by rw [V.frame_toNat hc]; omega) (by rw [V.frame_toNat hc]; omega)).trans
      (hk1 c hc)
  have hwl := h.weights.2
  have hes2 := esAt_snoc (e := tk.sponge.sample.1) (by omega) hes1
  rw [hwl, ← l0, ← l1] at hes2
  have hes3 : EsAt (((m1.setMem (regs .x8 + BitVec.ofNat 64 (16 * k)) (m1.getMem (R0 .x12 + 24#64))).setMem
      (regs .x8 + BitVec.ofNat 64 (16 * k + 8)) (m1.getMem (R0 .x12 + 32#64))).setMem (R0 .x12) 0#64) (regs .x8)
      (ws ++ [tk.sponge.sample.1]) :=
    esAt_keep (by simp; omega) hes2 fun x h1 h2 => MachineState.getMem_setMem_ne fun he => by
      subst he
      exact off_own h.heap.perm hA V.pre.2.1.2.2.1 (Nat.le_refl _)
        (by simp only [GenF.Layouts.Transcript.byteSize]; omega) _ hbo ⟨by omega, by
          simp only [List.length_append, List.length_singleton] at h2; simp only [hal256]; omega⟩
  refine ⟨hfr3, r9, r25, r27, (hkw 0x130 (by decide)).trans h.lm, (hkw 0x128 (by decide)).trans h.lb,
    ⟨r26, (hkw 0x150 (by decide)).trans h.alloc.2⟩, rw, (hkw 0x158 (by decide)).trans h.depth,
    .inl (Nat.succ_ne_zero _), by rw [r8]; exact h.buf, ⟨by rw [r8]; exact hes3, by simp [hwl]⟩, hL3,
    by rw [r8]; exact hh3, htr3, ?_, smp_snoc h.model⟩
  rw [show R0 .x12 + BitVec.ofNat 64 GenF.Layouts.OptionE.tagOffset = R0 .x12 from BitVec.add_zero _,
    MachineState.getMem_setMem_eq]

/-- **What a block's `duplex` call and stores ask** at `Smp k`: the callee's stack, the static data, the sponge, its
place, the windows of the transcript's words and of the weights' buffer. -/
theorem smp_side {bL : List Hole} {k : Nat} {ws : List E} {tk : Model.TState} {nD : Nat} (hnD : 0x5d0 + nD ≤ need)
    (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL k ws tk) (hcd : m.code = m0.code) :
    env.stackLimit.toNat + nD ≤ (top + 18446744073709550128#64).toNat ∧ env.Static m ∧
      Spec.Transcript.SpongeAt m (R0 .x12) tk.sponge ∧
      DstOk env (top + 18446744073709550128#64) (R0 .x12) GenF.Layouts.Sponge.byteSize ∧
      (top + 18446744073709550128#64).toNat % 16 = 0 ∧ WindowsH env (top + 18446744073709550128#64) m ∧
      WindowsH env top m ∧ inWindow (R0 .x12) 8 = true ∧
      (∀ c : Nat, c + 8 ≤ 360 → inWindow (R0 .x12 + BitVec.ofNat 64 c) 8 = true) ∧
      (∀ c : Nat, c + 8 ≤ 256 → inWindow (regs .x8 + BitVec.ofNat 64 c) 8 = true) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hstk := V.stk
  have hw : WindowsH env top m := V.win.after hcd
  have hwt := hw.top_le
  have hn := h.transcript.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have e : (top + 18446744073709550128#64).toNat = top.toNat - 1488 := toNat_neg (k := 1488) rfl (by omega)
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hbl : (⟨(regs .x8).toNat, alignSize 256⟩ : Hole) ∈ live :=
    h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (by simp [eBuf, vBuf])))
  obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl
  have hal256 : alignSize 256 = 256 := by decide
  dsimp only at c1 c2
  simp only [hal256] at c2
  have hbot : env.alloc.bottom = 0x20000000 := by rw [V.hae]; rfl
  have htop : env.alloc.top = 0x78000000 := by rw [V.hae]; rfl
  have hd := V.pre.2.1.2.1.2.1
  rw [V.x2] at hd
  have hTw : ∀ c : Nat, c + 8 ≤ 360 → inWindow (R0 .x12 + BitVec.ofNat 64 c) 8 = true := fun c hc => by
    have e' : (R0 .x12 + BitVec.ofNat 64 c).toNat = (R0 .x12).toNat + c := toNat_add_ofNat (by omega)
    exact V.ta_win (by rw [e']; omega) (by rw [e']; simp only [GenF.Layouts.Transcript.byteSize]; omega)
  refine ⟨by rw [e]; omega, V.static h.fr.frame, TranscriptStep.sponge0 h.transcript, ?_,
    by rw [e]; have := V.al; omega,
    hw.callee (by rw [e]; omega), hw, V.ta_win (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega),
    hTw, fun c hc => inWindow_iff.2 (.inl ?_)⟩
  · unfold DstOk at hd ⊢
    simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Sponge.byteSize] at hd ⊢
    rw [e]
    omega
  · rw [toNat_add_ofNat (by omega)]; omega

/-- **`Smp` across a store into the frame** from `0x2c0` on (the weights' header). -/
theorem smp_store {bL : List Hole} {k : Nat} {ws : List E} {tk : Model.TState} {M : MachineState}
    (h : Smp env l t bs live0 R0 m0 τ0 live regs M bL k ws tk) (hk : k ≤ 16) {c : Nat} (hc1 : 0x2c0 ≤ c)
    (hc2 : c + 8 ≤ 0x568) (v : Word) {a : Word} (ha : a = spOf R0 + BitVec.ofNat 64 c) :
    Smp env l t bs live0 R0 m0 τ0 live regs (M.setMem a v) bL k ws tk := by
  subst ha
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have ec := V.frame_toNat (c := c) (by omega)
  have hne : ∀ d, d < 0x2c0 → (M.setMem (spOf R0 + BitVec.ofNat 64 c) v).getMem (spOf R0 + BitVec.ofNat 64 d) =
      M.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [V.frame_toNat (c := d) (by omega), ec]; omega))
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hbo : (⟨(regs .x8).toNat, alignSize 256⟩ : Hole) ∈ bL ++ eBuf (regs .x8) 16 := by simp [eBuf, vBuf]
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (h.heap.perm.symm.subset (List.mem_append_left _ hbo))
  have hal256 : alignSize 256 = 256 := by decide
  dsimp only at c1 c2
  simp only [hal256] at c2
  have hwl := h.weights.2
  have hn := h.transcript.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have t0 := V.ta_off (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  refine ⟨V.fr_store hc2 v h.fr h.fr.sp, h.ta, h.res, h.la, (hne 0x130 (by decide)).trans h.lm,
    (hne 0x128 (by decide)).trans h.lb, ⟨h.alloc.1, (hne 0x150 (by decide)).trans h.alloc.2⟩, h.words,
    (hne 0x158 (by decide)).trans h.depth, h.one, h.buf, ⟨esAt_keep (by omega) h.weights.1 fun x h1 h2 =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ec]; omega)), hwl⟩,
    V.layouts_store (.inr ⟨hc1, by omega⟩) v h.heap (fun b hb => List.mem_append_left _ hb) h.layouts,
    V.heap_store (by omega) v h.heap, V.tr_store hc2 v h.heap h.transcript h.fr.proof, ?_, h.model⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
    rw [show R0 .x12 + BitVec.ofNat 64 GenF.Layouts.OptionE.tagOffset = R0 .x12 from BitVec.add_zero _, ec]
    omega))]
  exact h.empty

/-- **`beta`** (labels 529 to 533): from `Smp 16` with the weights' header, `duplex`'s call (frame `hf`, post `hs`),
the challenge in `x14`, `x15`: `Wts`. -/
theorem smp_wts {bL : List Hole} {ws : List E} {tk : Model.TState}
    (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 16 ws tk) (hH : Hdr R0 regs m) {m1 : MachineState}
    (hf : FrameW (StackW env (top + 18446744073709550128#64) fun a =>
      (R0 .x12).toNat ≤ a.toNat ∧ a.toNat < (R0 .x12).toNat + GenF.Layouts.Sponge.byteSize) m m1)
    (hs : Spec.Transcript.SpongeAt m1 (R0 .x12) tk.sponge.duplex)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r9 : regs' .x9 = R0 .x12)
    (r25 : regs' .x25 = R0 .x10) (r27 : regs' .x27 = R0 .x11) (r26 : regs' .x26 = allocW env)
    (rw : LayoutRegs l R0 m0 regs') (r14 : regs' .x14 = m1.getMem (R0 .x12 + 24#64))
    (r15 : regs' .x15 = m1.getMem (R0 .x12 + 32#64)) :
    Wts env l t bs live0 R0 m0 τ0 live regs' m1 bL (eBuf (regs .x8) 16) ws tk.sponge.sample.1
      { tk with sponge := tk.sponge.sample.2 } := by
  have hs' := V.sp_toNat
  have hwt := V.win.top_le
  obtain ⟨hfr1, hh1, hL1, hk1, hes1, l0, l1, htr2, hpa1⟩ := V.smp_dup h (Nat.le_refl _) hf hs
  have htop : env.alloc.top = 0x78000000 := by rw [V.hae]; rfl
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hh1.budget
  have hbo : (⟨(regs .x8).toNat, alignSize 256⟩ : Hole) ∈ bL ++ eBuf (regs .x8) 16 := by simp [eBuf, vBuf]
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hh1.perm.symm.subset (List.mem_append_left _ hbo))
  have hal256 : alignSize 256 = 256 := by decide
  dsimp only at c1 c2
  simp only [hal256] at c2
  have hwl := h.weights.2
  obtain ⟨h0, h8, h16⟩ := hH
  have w0 : m1.getMem (spOf R0 + 0x2c0#64) = 16#64 := (hk1 0x2c0 (by decide)).trans h0
  have w8 : m1.getMem (spOf R0 + 0x2c8#64) = regs .x8 := (hk1 0x2c8 (by decide)).trans h8
  have w16 : m1.getMem (spOf R0 + 0x2d0#64) = 16#64 := (hk1 0x2d0 (by decide)).trans h16
  have hW : WeightsAt R0 m1 ws (eBuf (regs .x8) 16) := by
    refine ⟨⟨16, regs .x8, [⟨(regs .x8).toNat, alignSize 256⟩], List.replicate 16 [], ?_, ?_, ?_, by simp [hwl],
      by decide, by simp only [GenF.Layouts.E.byteSize]; omega, .inr ⟨by decide, _, rfl, rfl, rfl⟩, by simp [hwl],
      fun j hj hj' => ⟨?_, List.getElem_replicate ..⟩,
      by simp [eBuf, vBuf]⟩, w0, by rw [w8]; exact h.buf⟩
    · rw [show spOf R0 + 0x2c0#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = spOf R0 + 0x2c0#64 from
        BitVec.add_zero _]
      exact w0
    · rw [show spOf R0 + 0x2c0#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = spOf R0 + 0x2c8#64 by
        rw [BitVec.add_assoc]; rfl]
      exact w8
    · rw [show spOf R0 + 0x2c0#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = spOf R0 + 0x2d0#64 by
        rw [BitVec.add_assoc]; rfl, List.length_map, hwl]
      exact w16
    · simp only [List.length_map] at hj
      rw [List.getElem_map]
      exact hes1 j hj
  refine ⟨{ hfr1 with sp := r2 }, r9, r25, r27, (hk1 0x130 (by decide)).trans h.lm,
    (hk1 0x128 (by decide)).trans h.lb,
    ⟨r26, (hk1 0x150 (by decide)).trans h.alloc.2⟩, rw, (hk1 0x158 (by decide)).trans h.depth, ?_, hW, hL1, hh1,
    htr2, wts_model h.model⟩
  rw [r14, r15, l0, l1]

end Vx

set_option maxHeartbeats 400000 in
/-- **Block 0** (label 269). -/
theorem blk0 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 0 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 1 ws' tk' →
      Run p i Q ret top rest m0 568 regs' m') :
    Run p i Q ret top rest m0 538 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have s0 : inWindow (regs .x8) 8 = true := by simpa using s10 0 (by decide)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [568, 600] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s0
    | exact (hw.after (by simp only [hret1_17])).noCodeAt s0 (by decide)
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩
      (BitVec.add_zero _).symm rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · have h23 : regs .x23 = 1#64 := h.one.resolve_left (by decide)
    rw [Vx.smp_tag h hret1_16, h23] at hc
    exact absurd hc (by decide)

set_option maxHeartbeats 400000 in
/-- **Block 1** (label 284). -/
theorem blk1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 1 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 2 ws' tk' →
      Run p i Q ret top rest m0 600 regs' m') :
    Run p i Q ret top rest m0 568 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [600, 632] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)

set_option maxHeartbeats 400000 in
/-- **Block 2** (label 300). -/
theorem blk2 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 2 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 3 ws' tk' →
      Run p i Q ret top rest m0 632 regs' m') :
    Run p i Q ret top rest m0 600 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [632, 664] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)

set_option maxHeartbeats 400000 in
/-- **Block 3** (label 316). -/
theorem blk3 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 3 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 4 ws' tk' →
      Run p i Q ret top rest m0 664 regs' m') :
    Run p i Q ret top rest m0 632 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [664, 696] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)

set_option maxHeartbeats 400000 in
/-- **Block 4** (label 332). -/
theorem blk4 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 4 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 5 ws' tk' →
      Run p i Q ret top rest m0 696 regs' m') :
    Run p i Q ret top rest m0 664 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [696, 728] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)

set_option maxHeartbeats 400000 in
/-- **Block 5** (label 348). -/
theorem blk5 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 5 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 6 ws' tk' →
      Run p i Q ret top rest m0 728 regs' m') :
    Run p i Q ret top rest m0 696 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [728, 760] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)

set_option maxHeartbeats 400000 in
/-- **Block 6** (label 364). -/
theorem blk6 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 6 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 7 ws' tk' →
      Run p i Q ret top rest m0 760 regs' m') :
    Run p i Q ret top rest m0 728 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [760, 792] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)

set_option maxHeartbeats 400000 in
/-- **Block 7** (label 380). -/
theorem blk7 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 7 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 8 ws' tk' →
      Run p i Q ret top rest m0 792 regs' m') :
    Run p i Q ret top rest m0 760 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [792, 824] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)

set_option maxHeartbeats 400000 in
/-- **Block 8** (label 396). -/
theorem blk8 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 8 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 9 ws' tk' →
      Run p i Q ret top rest m0 824 regs' m') :
    Run p i Q ret top rest m0 792 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [824, 856] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)

set_option maxHeartbeats 400000 in
/-- **Block 9** (label 412). -/
theorem blk9 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 9 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 10 ws' tk' →
      Run p i Q ret top rest m0 856 regs' m') :
    Run p i Q ret top rest m0 824 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [856, 888] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)

set_option maxHeartbeats 400000 in
/-- **Block 10** (label 428). -/
theorem blk10 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 10 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 11 ws' tk' →
      Run p i Q ret top rest m0 888 regs' m') :
    Run p i Q ret top rest m0 856 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [888, 920] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)

set_option maxHeartbeats 400000 in
/-- **Block 11** (label 444). -/
theorem blk11 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 11 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 12 ws' tk' →
      Run p i Q ret top rest m0 920 regs' m') :
    Run p i Q ret top rest m0 888 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [920, 952] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)

set_option maxHeartbeats 400000 in
/-- **Block 12** (label 460). -/
theorem blk12 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 12 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 13 ws' tk' →
      Run p i Q ret top rest m0 952 regs' m') :
    Run p i Q ret top rest m0 920 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [952, 984] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)

set_option maxHeartbeats 400000 in
/-- **Block 13** (label 476). -/
theorem blk13 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 13 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 14 ws' tk' →
      Run p i Q ret top rest m0 984 regs' m') :
    Run p i Q ret top rest m0 952 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [984, 1024] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)

set_option maxHeartbeats 400000 in
/-- **Block 14** (label 492). -/
theorem blk14 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 14 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 15 ws' tk' →
      Run p i Q ret top rest m0 1024 regs' m') :
    Run p i Q ret top rest m0 984 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [1024, 1010] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | exact s10 _ (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt (s10 _ (by decide)) (by decide)
  all_goals subst hP
  · exact hk _ _ _ _ (V.smp_step h (by decide) hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)


/-- A frame word at `sp + c` is in the stack window and aligned. -/
theorem hdr_win (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD c : Nat}
    (hnD : 0x5d0 + nD ≤ need) {M : MachineState} (hw : WindowsH env top M) (hc : c + 8 ≤ 0x5d0) (h8 : c % 8 = 0) :
    inWindow (spOf R0 + BitVec.ofNat 64 c) 8 = true ∧ (spOf R0 + BitVec.ofNat 64 c).toNat % 8 = 0 := by
  have t := V.frame_toNat (show c < 0x5d0 by omega)
  have hsp := V.sp_toNat
  have hstk := V.stk
  have hal := V.al
  exact ⟨hw.stack (by rw [t]; omega) (by rw [t]; omega), by rw [t]; omega⟩

set_option maxHeartbeats 400000 in
/-- **Block 15** (label 512): the last sample and the weights' header, to label 529. -/
theorem blk15 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 15 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 16 ws' tk' → Hdr R0 regs' m' →
      Run p i Q ret top rest m0 1058 regs' m') :
    Run p i Q ret top rest m0 1024 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  obtain ⟨g0, a0⟩ := hdr_win V (c := 0x2c0) hnD hw (by decide) (by decide)
  obtain ⟨g1, a1⟩ := hdr_win V (c := 0x2c8) hnD hw (by decide) (by decide)
  obtain ⟨g2, a2⟩ := hdr_win V (c := 0x2d0) hnD hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g0 a0 g1 a1 g2 a2
  have w0 := s10 240 (by decide)
  have w1 := s10 248 (by decide)
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [1058, 1068] with [hL, hnD] using [hD tk.sponge]
  all_goals try first
    | with_reducible exact g0 | with_reducible exact g1 | with_reducible exact g2
    | with_reducible exact w0 | with_reducible exact w1
  all_goals try first
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt g0 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt g1 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt g2 (by decide)
    | with_reducible exact (hw.after (by simp only [hret1_17])).noCodeAt w0 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem, hret1_17])).noCodeAt w1 (by decide)
  all_goals subst hP
  · exact absurd hc (by rw [Vx.smp_tag h hret1_16]; decide)
  · have hs' := V.sp_toNat
    have nf : ∀ c d : Nat, c < 0x5d0 → d < 0x5d0 → c ≠ d →
        spOf R0 + BitVec.ofNat 64 c ≠ spOf R0 + BitVec.ofNat 64 d := fun c d hc hd hcd =>
      Tactic.ne_of_toNat (by rw [V.frame_toNat hc, V.frame_toNat hd]; omega)
    have t0 := V.ta_off (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
    have nt : ∀ c : Nat, c < 0x5d0 → spOf R0 + BitVec.ofNat 64 c ≠ R0 .x12 := fun c hc =>
      Tactic.ne_of_toNat (by rw [V.frame_toNat hc]; omega)
    have e0 : top + 18446744073709550832#64 = spOf R0 + BitVec.ofNat 64 0x2c0 := by
      rw [V.sp_eq, BitVec.add_assoc]; rfl
    have e1 : top + 18446744073709550840#64 = spOf R0 + BitVec.ofNat 64 0x2c8 := by
      rw [V.sp_eq, BitVec.add_assoc]; rfl
    have e2 : top + 18446744073709550848#64 = spOf R0 + BitVec.ofNat 64 0x2d0 := by
      rw [V.sp_eq, BitVec.add_assoc]; rfl
    rw [e0, e1, e2, Layout.setMem_comm (nt 0x2d0 (by decide)), Layout.setMem_comm (nt 0x2c8 (by decide)),
      Layout.setMem_comm (nt 0x2c0 (by decide))]
    refine hk _ _ _ _ (V.smp_store (V.smp_store (V.smp_store (V.smp_step h (by decide) hret1_14 hret1_16
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
      ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
      ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩ rfl rfl)
      (by decide) (by decide) (by decide) _ rfl) (by decide) (by decide) (by decide) _ rfl)
      (by decide) (by decide) (by decide) _ rfl) ⟨?_, ?_, ?_⟩
      (by simp only [MachineState.code_setMem]; exact hret1_17.trans hcd)
    · rw [MachineState.getMem_setMem_ne (nf _ _ (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (nf _ _ (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (nf _ _ (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
      exact (Tactic.rf_get_x8 ..).symm
    · rw [MachineState.getMem_setMem_eq]

set_option maxHeartbeats 400000 in
/-- **`beta`'s block** (labels 529 to 533): from `Smp 16` with the weights' header, `duplex`, to `Wts`. -/
theorem blk16 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E}
    {tk : Model.TState} (h : Smp env l t bs live0 R0 m0 τ0 live regs m bL 16 ws tk) (hH : Hdr R0 regs m)
    (hk : ∀ regs' m' wb w b tw, Wts env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b tw →
      Run p i Q ret top rest m0 1068 regs' m') :
    Run p i Q ret top rest m0 1058 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  obtain ⟨s1, s2, s3, s4, s5, s6, hw, s8, s9, s10⟩ := V.smp_side hnD h hcd
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.ta⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [1068] with [hL, hnD] using [hD tk.sponge]
  subst hP
  exact hk _ _ _ _ _ _ (V.smp_wts h hH hret1_14 hret1_16 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
    (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x25 ..).trans h.res)
    ((Tactic.rf_get_x27 ..).trans h.la) ((Tactic.rf_get_x26 ..).trans h.alloc.1)
    ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr, (Tactic.rf_get_x19 ..).trans h.words.pushLen,
      (Tactic.rf_get_x20 ..).trans h.words.pullPtr, (Tactic.rf_get_x18 ..).trans h.words.pullLen,
      (Tactic.rf_get_x24 ..).trans h.words.countPtr, (Tactic.rf_get_x22 ..).trans h.words.countLen⟩
    (Tactic.rf_get_x14 ..) (Tactic.rf_get_x15 ..)) (hret1_17.trans hcd)


/-! ## The parts -/

/-- **Part B5 from label 269**: `Smp 0` to `Smp 7` at label 380. -/
theorem smp_b5_0 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E} {tk : Model.TState}
    (h0 : Smp env l t bs live0 R0 m0 τ0 live regs m bL 0 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 7 ws' tk' →
      Run p i Q ret top rest m0 760 regs' m') :
    Run p i Q ret top rest m0 538 regs m :=
  blk0 V hD hnD h0 fun _ _ _ _ h1 => blk1 V hD hnD h1 fun _ _ _ _ h2 => blk2 V hD hnD h2 fun _ _ _ _ h3 =>
    blk3 V hD hnD h3 fun _ _ _ _ h4 => blk4 V hD hnD h4 fun _ _ _ _ h5 => blk5 V hD hnD h5 fun _ _ _ _ h6 =>
    blk6 V hD hnD h6 hk

/-- **Part B5 from label 284**: `Smp 1` to `Smp 7` at label 380. -/
theorem smp_b5_1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E} {tk : Model.TState}
    (h1 : Smp env l t bs live0 R0 m0 τ0 live regs m bL 1 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 7 ws' tk' →
      Run p i Q ret top rest m0 760 regs' m') :
    Run p i Q ret top rest m0 568 regs m :=
  blk1 V hD hnD h1 fun _ _ _ _ h2 => blk2 V hD hnD h2 fun _ _ _ _ h3 =>
    blk3 V hD hnD h3 fun _ _ _ _ h4 => blk4 V hD hnD h4 fun _ _ _ _ h5 => blk5 V hD hnD h5 fun _ _ _ _ h6 =>
    blk6 V hD hnD h6 hk

/-- **Part B6**: `Smp 7` at label 380 to `Smp 13` at label 476. -/
theorem smp_b6 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E} {tk : Model.TState}
    (h7 : Smp env l t bs live0 R0 m0 τ0 live regs m bL 7 ws tk)
    (hk : ∀ regs' m' ws' tk', Smp env l t bs live0 R0 m0 τ0 live regs' m' bL 13 ws' tk' →
      Run p i Q ret top rest m0 952 regs' m') :
    Run p i Q ret top rest m0 760 regs m :=
  blk7 V hD hnD h7 fun _ _ _ _ h8 => blk8 V hD hnD h8 fun _ _ _ _ h9 => blk9 V hD hnD h9 fun _ _ _ _ h10 =>
    blk10 V hD hnD h10 fun _ _ _ _ h11 => blk11 V hD hnD h11 fun _ _ _ _ h12 => blk12 V hD hnD h12 hk

/-- **Part B7**: `Smp 13` at label 476 to `Wts` at label 534. -/
theorem smp_b7 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL : List Hole} {ws : List E} {tk : Model.TState}
    (h13 : Smp env l t bs live0 R0 m0 τ0 live regs m bL 13 ws tk)
    (hk : ∀ regs' m' wb w b tw, Wts env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b tw →
      Run p i Q ret top rest m0 1068 regs' m') :
    Run p i Q ret top rest m0 952 regs m :=
  blk13 V hD hnD h13 fun _ _ _ _ h14 => blk14 V hD hnD h14 fun _ _ _ _ h15 =>
    blk15 V hD hnD h15 fun _ _ _ _ h16 hH => blk16 V hD hnD h16 hH hk

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.smp_b5_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms smp_b5_0
/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.smp_b5_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms smp_b5_1
/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.smp_b6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms smp_b6
/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.smp_b7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms smp_b7

end Rv64mc.ProofF.Bus.VerifyBusBalance
