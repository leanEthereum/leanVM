/-
  Rv64mcFaithful.ProofF.RingSwitch2.C

  **Part C of `ring_switch`** (labels 23 to 76, `Defs.lean`'s map): `grind_check` returned `Ok`; the challenges'
  buffer allocated (`allocate_first_fit` at 43 through `AffSpecT.site`, the halt at 2479 where it fails), `used`
  raised, and the first sample into the buffer: the ground challenge taken (labels 58 to 61) or `duplex` called (62
  to 76), to `SampAt 1` at label 77.

  ## Main definitions

  * `CRegs`

  ## Main results

  * `tr_bs`, `Tr.tag0`, `Tr.take`, `samp_store` (sample `k` stored: `SampAt (k + 1)`, for the later parts too)
  * `c_alloc`, `dup_post`, `c_dup`, `c_ground`
  * `partC`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.Samp

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr AllocNew allocFacts)
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)

section

variable {X : Ctx} {need : Nat}

/-- The proof's blocks lie apart from the transcript. -/
theorem tr_bs (hX : X.Ok need) {r : Reg → Word} {M : MachineState} (hF : Fr X r M)
    (hin : ∀ b ∈ X.live, InHeapB X.env b) :
    ∀ b ∈ X.bs, b.addr + b.size ≤ (X.regs .x14).toNat ∨
      (X.regs .x14).toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr := by
  obtain ⟨⟨-, -, -, ⟨hbl, ⟨-, -, -, hba⟩, -⟩, -⟩, -⟩ := hF
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  intro b hb
  have hi := hin b (hbl b hb)
  unfold InHeapB at hi
  have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat]; omega
  rcases hba b hb with h | h <;> rw [e] at h <;> omega

/-- A store to the transcript's first word keeps its proof's reference. -/
theorem proofAddr_tag {M : MachineState} {a v : Word} (hn : a.toNat + 360 < 2 ^ 64) :
    proofAddr (M.setMem a v) a = proofAddr M a := by
  unfold proofAddr
  refine MachineState.getMem_setMem_ne fun h => ?_
  have := congrArg BitVec.toNat h
  simp only [GenF.Layouts.Transcript.proof] at this
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have := hn
  omega

/-- **The ground tag cleared** where no challenge waits. -/
theorem Tr.tag0 (hX : X.Ok need) {r : Reg → Word} {M M' : MachineState} (hF : Fr X r M)
    (hin : ∀ b ∈ X.live, InHeapB X.env b) {t : Model.TState} (hT : Tr X t M') (hg : t.sponge.ground = none) :
    Tr X t (M'.setMem (X.regs .x14) 0#64) :=
  ⟨hT.1.take_none (tr_bs hX hF hin) hg, (proofAddr_tag (by
    have := hT.1.nowrap; simp only [GenF.Layouts.Transcript.byteSize] at this; omega)).trans hT.2⟩

/-- **The ground challenge taken** (`sample`'s first arm): its limbs at `8` and `16`, the transcript at the sample
once the tag is cleared. -/
theorem Tr.take (hX : X.Ok need) {r : Reg → Word} {M M' : MachineState} (hF : Fr X r M)
    (hin : ∀ b ∈ X.live, InHeapB X.env b) {t : Model.TState} (hT : Tr X t M') {e : LeanVM.Parameters.E}
    (hg : t.sponge.ground = some e) :
    M'.getMem (X.regs .x14 + 8#64) = (Model.limbs t.sponge.sample.1).1 ∧
      M'.getMem (X.regs .x14 + 16#64) = (Model.limbs t.sponge.sample.1).2 ∧
      Tr X { t with sponge := t.sponge.sample.2 } (M'.setMem (X.regs .x14) 0#64) := by
  obtain ⟨-, h8, h16, hT'⟩ := hT.1.sample_take (tr_bs hX hF hin) hg
  exact ⟨h8, h16, hT', (proofAddr_tag (by
    have := hT.1.nowrap; simp only [GenF.Layouts.Transcript.byteSize] at this; omega)).trans hT.2⟩

/-- **Sample `k` stored** (`k ≤ 14`): its limbs at `cb + 16 k` and `cb + 16 k + 8`, then the ground tag cleared, from
the transcript at the sample; this is `SampAt (k + 1)`. -/
theorem samp_store (hX : X.Ok need) {r R : Reg → Word} {M Mt : MachineState} (hF : Fr X r M) (hI : Inp X M)
    (hin : ∀ b ∈ X.live, InHeapB X.env b) (hf : FrameW (LowW X) M Mt) (hc : Mt.code = M.code) {k : Nat}
    (hk : k ≤ 14) {chs : List LeanVM.Parameters.E} {tk : Model.TState} {cb : Hole}
    (hpre : pre X k = some (chs, tk)) (hlen : chs.length = k)
    (hT : Tr X { tk with sponge := tk.sponge.sample.2 } Mt) (hFr : Fresh X cb 256)
    (hE : EListAtH Mt (BitVec.ofNat 64 cb.addr) (chs.map Model.limbs))
    (hH : Hp X Mt (cb :: X.live) (alignSize 256)) {a0 a1 : Word}
    (ha0 : a0.toNat = cb.addr + 16 * k) (ha1 : a1.toNat = cb.addr + 16 * k + 8)
    (hR : R .x2 = X.sp ∧ R .x18 = X.regs .x10 ∧ R .x20 = X.regs .x11 ∧ R .x21 = X.regs .x13 ∧
      R .x22 = X.regs .x14 ∧ R .x23 = X.regs .x12 ∧ R .x9 = 0xa0002008#64 ∧ R .x19 = 0xa0002010#64 ∧
      R .x26 = BitVec.ofNat 64 cb.addr ∧ (9 ≤ k + 1 → R .x8 = R .x26 + 0x80#64)) :
    SampAt X (k + 1) R (((Mt.setMem a0 (Model.limbs tk.sponge.sample.1).1).setMem a1
      (Model.limbs tk.sponge.sample.1).2).setMem (X.regs .x14) 0#64) := by
  obtain ⟨-, hsz, -, hlo, hhi, -, hAT, -⟩ := id hFr
  have h256 : alignSize 256 = 256 := alignSize_eq ⟨32, rfl⟩ (by decide)
  rw [h256] at hsz
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have hTa : cb.addr + 256 ≤ (X.regs .x14).toNat ∨ (X.regs .x14).toNat + 360 ≤ cb.addr := by
    rcases hAT with h | h <;> simp only [hcb, hsz, GenF.Layouts.Transcript.byteSize] at h <;> omega
  obtain ⟨g, hA, hgh⟩ := hH
  have hW : ∀ a : Word, (a = a0 ∨ a = a1) → cb.addr ≤ a.toNat ∧ a.toNat < cb.addr + cb.size := by
    rintro a (h | h) <;> subst h <;> omega
  set x := Model.limbs tk.sponge.sample.1 with hx
  have hf1 : FrameW (fun a => a = a0 ∨ a = a1) Mt ((Mt.setMem a0 x.1).setMem a1 x.2) :=
    ((FrameW.refl _ Mt).setMem (.inl rfl)).setMem (.inr rfl)
  have hTr := Tr.tag0 hX hF hin (Tr.keep hX hF.1 hF.2.1 hin hT hf1 fun a ha => cb_stepW hA (hW a ha).1 (hW a ha).2)
    (sample_ground tk.sponge)
  have hE1 := elist_snoc (x := x) hE (by rw [hcb, List.length_map, hlen]; omega)
    (by rw [ha0, hcb, List.length_map, hlen]) (by rw [ha1, hcb, List.length_map, hlen])
  have hE2 : EListAtH (((Mt.setMem a0 x.1).setMem a1 x.2).setMem (X.regs .x14) 0#64) (BitVec.ofNat 64 cb.addr)
      ((chs ++ [tk.sponge.sample.1]).map Model.limbs) := by
    rw [List.map_append, List.map_singleton]
    refine elistAtH_keep hE1 ((FrameW.refl _ _).setMem (W := fun a => a = X.regs .x14) rfl) fun a h1 h2 h => ?_
    subst h
    rw [hcb] at h1 h2
    simp only [List.length_append, List.length_map, List.length_singleton, hlen] at h2
    omega
  have hf2 : FrameW (LowW X) M (((Mt.setMem a0 x.1).setMem a1 x.2).setMem (X.regs .x14) 0#64) :=
    ((hf.setMem (.inl (cb_stepW hA (hW a0 (.inl rfl)).1 (hW a0 (.inl rfl)).2))).setMem
      (.inl (cb_stepW hA (hW a1 (.inr rfl)).1 (hW a1 (.inr rfl)).2))).setMem
      (.inr ⟨le_refl _, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
  have hH2 : Hp X (((Mt.setMem a0 x.1).setMem a1 x.2).setMem (X.regs .x14) 0#64) (cb :: X.live)
      (alignSize 256) :=
    Hp.keepL (Fr.keepL hX hF hF.2.2.1 hf hc) ⟨g, hA, hgh⟩ (fun b hb => List.mem_cons_of_mem _ hb)
      ((((FrameW.refl _ Mt).setMem (W := fun a => a = a0 ∨ a = a1 ∨ a = X.regs .x14) (.inl rfl)).setMem
        (.inr (.inl rfl))).setMem (.inr (.inr rfl))) fun a ha => by
      rcases ha with h | h | h
      · exact .inr (.inr ⟨cb, List.mem_cons_self .., hW _ (.inl h)⟩)
      · exact .inr (.inr ⟨cb, List.mem_cons_self .., hW _ (.inr h)⟩)
      · subst h; exact .inr (.inl ⟨le_refl _, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
  exact sampAt_of hX hF hI hin hf2 (by simp only [MachineState.code_setMem]; exact hc) (by omega) (by omega) hR
    ⟨pre_succ hpre, hTr, hFr, hE2⟩ hH2

/-- **The challenges' buffer allocated** (labels 43 to 55): `allocate_first_fit` returned `Ok` (the slot's alignment
word nonzero) and `used` raised at `A`; the buffer `cb` fresh and in use, the writes low, the transcript kept. -/
theorem c_alloc (hX : X.Ok need) {r : Reg → Word} {M m1 : MachineState} (hF : Fr X r M)
    (hin : ∀ b ∈ X.live, InHeapB X.env b) {t1 : Model.TState} (hT : Tr X t1 M) {g : LHeap} {A : Word}
    (hA : A.toNat = X.env.alloc.heap)
    (h14 : ∀ a : Word, ¬(StepW X.env X.live X.sp a ∨ a = X.sp + 528#64 ∨ a = X.sp + 528#64 + 8 ∨
      a = X.sp + 528#64 + 16) → m1.getMem a = M.getMem a)
    (h16 : (∃ q g', AffNew X.env g X.live X.τ (256#64).toNat (8#64).toNat q g' (X.sp + 528#64).toNat A m1) ∨
      AffErr g (256#64).toNat (8#64).toNat (X.sp + 528#64).toNat m1)
    (h15 : X.env.Static m1) (h17 : m1.code = M.code) (hc : ¬ m1.getMem (X.sp + 536#64) = 0#64) :
    ∃ cb : Hole, m1.getMem (X.sp + 528#64) = BitVec.ofNat 64 cb.addr ∧ Fresh X cb 256 ∧
      Hp X ((m1.setMem A (m1.getMem A + m1.getMem (X.sp + 544#64))).setMem (X.regs .x14) 0#64) (cb :: X.live)
        (alignSize 256) ∧
      FrameW (LowW X) M ((m1.setMem A (m1.getMem A + m1.getMem (X.sp + 544#64))).setMem (X.regs .x14) 0#64) ∧
      ((m1.setMem A (m1.getMem A + m1.getMem (X.sp + 544#64))).setMem (X.regs .x14) 0#64).code = M.code ∧
      X.env.Static ((m1.setMem A (m1.getMem A + m1.getMem (X.sp + 544#64))).setMem (X.regs .x14) 0#64) ∧
      Tr X t1 m1 ∧ Tr X t1 (m1.setMem A (m1.getMem A + m1.getMem (X.sp + 544#64))) := by
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have ht := hX.win.top_le
  have e228 := at_toNat hX (o := 0x228) (by omega)
  have e528 : (X.sp + 528#64).toNat = X.sp.toNat + 528 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e536 : (X.sp + 536#64).toNat = (X.sp + 528#64).toNat + 8 := by
    rw [e528, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e544 : (X.sp + 544#64).toNat = (X.sp + 528#64).toNat + 16 := by
    rw [e528, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨q, g', hN⟩ := AffNew.of_ne h16 e536 hc
  have hq := hN.ptr _ rfl
  have hD := hN.done _ e544
  have h256 : alignSize 256 = 256 := alignSize_eq ⟨32, rfl⟩ (by decide)
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hlo : X.env.alloc.bottom ≤ q := hD.lo
  have hhi : q + alignSize 256 ≤ X.env.alloc.top := hD.hi
  have hal : q % 8 = 0 := hD.al8
  rw [h256] at hhi
  have hu8 := X.env.alloc_fields.2.2.1 X.env.alloc.usedOff (by simp)
  have hW0 : ∀ a : Word, (StepW X.env X.live X.sp a ∨ a = X.sp + 528#64 ∨ a = X.sp + 528#64 + 8 ∨
      a = X.sp + 528#64 + 16) → StepW X.env X.live (X.at_ 0x228) a := by
    rintro a (h | h | h | h)
    · exact h.mono (fun b hb => hb) (by rw [e228]; omega)
    · subst h; exact StepW.stack (by rw [e528]; omega) (by rw [e528, e228]; omega)
    · subst h; exact StepW.stack (by rw [BitVec.toNat_add, e528]; simp; omega)
        (by rw [BitVec.toNat_add, e528, e228]; simp; omega)
    · subst h; exact StepW.stack (by rw [BitVec.toNat_add, e528]; simp; omega)
        (by rw [BitVec.toNat_add, e528, e228]; simp; omega)
  have hT1 : Tr X t1 m1 := Tr.keep hX hF.1 hF.2.1 hin hT h14 fun a ha =>
    (hW0 a ha).mono (fun b hb => hb) (by rw [e228]; omega)
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hTw : ∀ a : Word, a = X.regs .x14 → LowW X a := fun a h => by
    subst h; exact .inr ⟨le_refl _, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩
  have hAw : LowW X A := .inl (StepW.static (by omega) (by omega))
  have hf1 : FrameW (LowW X) M (m1.setMem A (m1.getMem A + m1.getMem (X.sp + 544#64))) :=
    ((show FrameW _ M m1 from h14).mono fun a ha => .inl (hW0 a ha)).setMem hAw
  have hc1 : (m1.setMem A (m1.getMem A + m1.getMem (X.sp + 544#64))).code = M.code := by
    simp only [MachineState.code_setMem]; exact h17
  have hFt := Fr.keepL hX hF hF.2.2.1 hf1 hc1
  refine ⟨⟨q, alignSize 256⟩, BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat]; dsimp only; omega),
    fresh_of hF hD rfl (by rw [show (256#64 : Word).toNat = 256 from rfl]; exact le_alignSize 256),
    Hp.keepL hFt ⟨g', hD.mem, hD.top⟩ (fun b hb => List.mem_cons_of_mem _ hb)
      ((FrameW.refl _ _).setMem (W := fun a => a = X.regs .x14) rfl) fun a h => by
        subst h; exact .inr (.inl ⟨le_refl _, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩),
    hf1.setMem (hTw _ rfl), by simp only [MachineState.code_setMem]; exact h17,
    X.env.static_setMem (X.env.static_setMem h15 (lowW_static hX hF hAw)) (lowW_static hX hF (hTw _ rfl)),
    hT1, Tr.keep hX hF.1 hF.2.1 hin hT1 ((FrameW.refl _ m1).setMem (W := fun a => a = A) rfl) fun a ha => ?_⟩
  subst ha
  exact StepW.static (by omega) (by omega)

/-- **After `duplex`** (label 65): the challenge in lanes `0` and `1`, the transcript at the sample, the writes low. -/
theorem dup_post (hX : X.Ok need) {r : Reg → Word} {M Mt m1 : MachineState} (hF : Fr X r M)
    (hin : ∀ b ∈ X.live, InHeapB X.env b) {t : Model.TState} (hT : Tr X t Mt) (hg : t.sponge.ground = none)
    (h14 : ∀ a : Word, ¬StackW X.env X.sp (fun a => (X.regs .x14).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x14).toNat + GenF.Layouts.Sponge.byteSize) a → m1.getMem a = Mt.getMem a)
    (h16 : Spec.Transcript.SpongeAt m1 (X.regs .x14) t.sponge.duplex) :
    m1.getMem (X.regs .x14 + 24#64) = (Model.limbs t.sponge.sample.1).1 ∧
      m1.getMem (X.regs .x14 + 32#64) = (Model.limbs t.sponge.sample.1).2 ∧
      Tr X { t with sponge := t.sponge.sample.2 } m1 ∧ FrameW (LowW X) Mt m1 := by
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have e228 := at_toNat hX (o := 0x228) (by omega)
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  obtain ⟨⟨-, -, -, ⟨-, ⟨-, -, hrq, -⟩, -, hoq, -⟩, -⟩, hsp, -⟩ := id hF
  have hqa := hT.1.proof.aligned
  rw [hT.2] at hqa
  have aQ := away_read hsp (by decide) hrq hoq hqa
  have hn' := hT.1.nowrap
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Proof.byteSize] at hn' aQ
  have hT2 := hT.1.of_duplex (tr_bs hX hF hin) h16 h14 (by
    simp only [GenF.Layouts.Transcript.byteSize]; omega) (by
    rw [hT.2]; simp only [GenF.Layouts.Proof.byteSize]; rcases aQ.1 with h | h <;> omega)
  obtain ⟨h24, h32, hT3⟩ := TranscriptAtH.sample_squeeze hg hT2
  have e : (X.regs .x14 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = (X.regs .x14).toNat + 328 := by
    simp only [GenF.Layouts.Transcript.proof]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hq1 : proofAddr m1 (X.regs .x14) = proofAddr Mt (X.regs .x14) := h14 _ fun hw => by
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [e] at h1 h2 <;>
      (try simp only [GenF.Layouts.Sponge.byteSize] at h2) <;> omega
  refine ⟨h24, h32, ⟨hT3, hq1.trans hT.2⟩, fun a ha => h14 a fun hw => ha ?_⟩
  rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl (StepW.stack h1 (by rw [e228]; omega))
  · simp only [GenF.Layouts.Sponge.byteSize] at h2
    exact .inr ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩

end

/-- The registers at the first sample's two arms (labels 58 and 62). -/
def CRegs (X : Ctx) (L : Link) (cb : Hole) (R : Reg → Word) : Prop :=
  R .x2 = X.sp ∧ R .x8 = 1#64 ∧ R .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo ∧
    R .x19 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 ∧ R .x18 = X.regs .x10 ∧ R .x20 = X.regs .x11 ∧
    R .x21 = X.regs .x13 ∧ R .x22 = X.regs .x14 ∧ R .x23 = X.regs .x12 ∧ R .x26 = BitVec.ofNat 64 cb.addr

-- One executor run through `duplex`'s call, the loads and the two stores' windows on both arms.
set_option maxHeartbeats 430000 in
set_option rv_sym.heap true in
/-- **The first sample by `duplex`** (labels 62 to 76): no ground challenge waits; `duplex`, its lanes `0` and `1`
into `cb`, to `SampAt 1` at label 77 (label 93 is dead: `duplex` leaves no ground challenge). -/
theorem c_dup {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hLk : LinkOk L) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 1 r M → At X p i Q rest 154 r M)
    {r : Reg → Word} {M : MachineState} (hF : Fr X r M) (hI : Inp X M) (hin : ∀ b ∈ X.live, InHeapB X.env b)
    {t1 : Model.TState} (hgc : (Model.TM.grindCheck 13).run X.t = some ((), t1)) {cb : Hole} (hFr : Fresh X cb 256)
    {Mt : MachineState} (hf : FrameW (LowW X) M Mt) (hcode : Mt.code = M.code) (hs : X.env.Static Mt)
    (hT : Tr X t1 Mt) (hg : t1.sponge.ground = none) (hH : Hp X Mt (cb :: X.live) (alignSize 256))
    {R : Reg → Word} (hR : CRegs X L cb R) :
    At X p i Q rest 124 R Mt := by
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top Mt := hW.after (hcode.trans hcM)
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hW
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨-, hsz, c8, clo, chi, -⟩ := id hFr
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have e8 : (BitVec.ofNat 64 cb.addr + 8#64).toNat = cb.addr + 8 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e16 : (BitVec.ofNat 64 cb.addr + 16#64).toNat = cb.addr + 16 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e24 : (BitVec.ofNat 64 cb.addr + 24#64).toNat = cb.addr + 24 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hA9 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hLk.1
  have hE0 : EListAtH Mt (BitVec.ofNat 64 cb.addr) (([] : List LeanVM.Parameters.E).map Model.limbs) :=
    ⟨by simp only [List.map_nil, List.length_nil, hcb]; omega, fun k hk => absurd hk (by simp)⟩
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold CRegs at hR
  unfold At
  rv_introT hR
  rv_symTH hp stop [154, 186] with [hL, hn] using [hDup t1.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [hcb, e8, e16, e24]; omega) (by simp only [hcb, e8, e16, e24]; omega))
    | (simp only [hcb, e8, e16, e24]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [hcb, e8, e16, e24]; omega)
          (by simp only [hcb, e8, e16, e24]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact (hret1_17.trans hcode).trans hcM)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    have hc3 : m1.code = M.code := hret1_17.trans hcode
    have hH3 := Hp.keepL (Fr.keepL hX hF hF.2.2.1 hf hcode) hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14
      fun a ha => by
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨h1, by omega⟩
        · exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Sponge.byteSize] at h2
                                   simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    have hE3 : EListAtH m1 (BitVec.ofNat 64 cb.addr) (([] : List LeanVM.Parameters.E).map Model.limbs) :=
      ⟨hE0.1, fun k hk => absurd hk (by simp)⟩
    refine hk _ _ (samp_store hX hF hI hin (hf.trans hf3 fun a h => h) hc3 (k := 0) (by omega) (pre_zero hgc) rfl
      hT3 hFr hE3 hH3 (by simp only [hcb, Nat.mul_zero, Nat.add_zero]) (by rw [e8]) ?_)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hA9, by show L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 = _; rw [hA9]; rfl,
      rfl, fun h => absurd h (by omega)⟩
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact absurd hc (by decide)
    · exact absurd ((sample_ground t1.sponge).symm.trans he) (by simp)

set_option rv_sym.heap true in
/-- **The first sample taken from the ground** (labels 58 to 61): its limbs (in `a0`, `a1`) into `cb`, to
`SampAt 1` at label 77. -/
theorem c_ground {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hLk : LinkOk L) (hX : X.Ok need)
    (hk : ∀ r M, SampAt X 1 r M → At X p i Q rest 154 r M)
    {r : Reg → Word} {M : MachineState} (hF : Fr X r M) (hI : Inp X M) (hin : ∀ b ∈ X.live, InHeapB X.env b)
    {t1 : Model.TState} (hgc : (Model.TM.grindCheck 13).run X.t = some ((), t1)) {cb : Hole} (hFr : Fresh X cb 256)
    {Mt : MachineState} (hf : FrameW (LowW X) M Mt) (hcode : Mt.code = M.code)
    (hT : Tr X { t1 with sponge := t1.sponge.sample.2 } Mt) (hH : Hp X Mt (cb :: X.live) (alignSize 256))
    {R : Reg → Word} (hR : CRegs X L cb R) (h10 : R .x10 = (Model.limbs t1.sponge.sample.1).1)
    (h11 : R .x11 = (Model.limbs t1.sponge.sample.1).2) :
    At X p i Q rest 116 R Mt := by
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top Mt := hW.after (hcode.trans hcM)
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hW
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨-, hsz, c8, clo, chi, -⟩ := id hFr
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have e8 : (BitVec.ofNat 64 cb.addr + 8#64).toNat = cb.addr + 8 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hA9 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hLk.1
  have hE0 : EListAtH Mt (BitVec.ofNat 64 cb.addr) (([] : List LeanVM.Parameters.E).map Model.limbs) :=
    ⟨by simp only [List.map_nil, List.length_nil, hcb]; omega, fun k hk => absurd hk (by simp)⟩
  unfold CRegs at hR
  obtain ⟨r2, r8, r9, r19, r18, r20, r21, r22, r23, r26⟩ := hR
  have hR' := And.intro r2 (And.intro r9 (And.intro r19 (And.intro r18 (And.intro r20 (And.intro r21
    (And.intro r22 (And.intro r23 (And.intro r26 (And.intro h10 h11)))))))))
  unfold At
  rv_introT hR'
  rv_symTH hp stop [154] with [hL, hn]
  all_goals try first
    | (exact hWM.heap (by simp only [hcb, e8]; omega) (by simp only [hcb, e8]; omega))
    | (simp only [hcb, e8]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [hcb, e8]; omega)
          (by simp only [hcb, e8]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hcode.trans hcM)
  refine hk _ _ (samp_store hX hF hI hin hf hcode (k := 0) (by omega) (pre_zero hgc) rfl hT hFr hE0 hH
    (by simp only [hcb, Nat.mul_zero, Nat.add_zero]) (by rw [e8]) ?_)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hA9, by show L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 = _; rw [hA9]; rfl,
    rfl, fun h => absurd h (by omega)⟩

set_option rv_sym.heap true in
/-- **Part C**: from `GrindAt` at label 23 with `grind_check`'s `Ok`, to `SampAt 1` at label 77, or the halt with
`a0 = 2` where the challenges' buffer finds no room. -/
theorem partC {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hLk : LinkOk L) (hX : X.Ok need)
    (hAff : Alloc.AllocateFirstFit.AffSpecT X.env p L.allocateFirstFit.idx)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hHalt : HaltH X.env p L.halt.idx)
    (hstop : Stp X p Q) (hk : ∀ r M, SampAt X 1 r M → At X p i Q rest 154 r M)
    {r : Reg → Word} {M : MachineState} (hG : GrindAt X r M)
    (heq : r .x10 = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag) :
    At X p i Q rest 46 r M := by
  obtain ⟨hF, hI, hA, hH, hm⟩ := hG
  obtain ⟨ha18, ha20, ha21, ha22, ha23⟩ := hA
  have hR : r .x2 = X.sp ∧ r .x10 = 18446744073709551615#64 ∧ r .x18 = X.regs .x10 ∧ r .x20 = X.regs .x11 ∧
      r .x21 = X.regs .x13 ∧ r .x22 = X.regs .x14 ∧ r .x23 = X.regs .x12 :=
    ⟨hF.2.2.1, heq, ha18, ha20, ha21, ha22, ha23⟩
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hsp := hF.2.1
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := hW.after hcM
  have hae := hX.alloc
  have hheap : X.env.alloc.heap = 0xa0002008 := by rw [hae]; rfl
  have hA9 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hLk.1
  have hAd : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = X.env.alloc.heap := by rw [hA9, hheap]; rfl
  rcases hgc : (Model.TM.grindCheck 13).run X.t with _ | ⟨⟨⟩, t1⟩
  · rw [hgc] at hm; exact absurd heq hm.1
  rw [hgc] at hm
  obtain ⟨-, hT⟩ := hm
  obtain ⟨g, hAg, hhi⟩ := hH
  have hin := live_in hAg fun b hb => hb
  have hAS : AllocAtS X.env M g X.live := ⟨hAg⟩
  have hs := hAff.site hae (g := g) (lv := X.live) (τ := X.τ) (by omega) hAd
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hW
  have hstM : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  unfold At
  rv_introT hR
  rv_symTH hp stop [116, 124, 92] with [hL, hn] using [hs]
  · -- `duplex` (label 62)
    obtain ⟨cb, hq, hFr, hHt, hft, hct, hst, hTm, hT1⟩ :=
      c_alloc hX hF hin hT hAd hret1_14 hret1_16 hret1_15 hret1_17 hc_2
    have hg0 : t1.sponge.ground = none := by
      rcases hTm.1.ground_cases with ⟨hg, -⟩ | ⟨e, -, h1, -, -⟩
      · exact hg
      · exact absurd h1 hc
    rw [hq]
    exact c_dup hp hL hLk hX hDup hk hF hI hin hgc hFr hft hct hst (Tr.tag0 hX hF hin hT1 hg0) hg0 hHt
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- the ground challenge (label 58)
    obtain ⟨cb, hq, hFr, hHt, hft, hct, -, hTm, hT1⟩ :=
      c_alloc hX hF hin hT hAd hret1_14 hret1_16 hret1_15 hret1_17 hc_2
    obtain ⟨e, hge⟩ : ∃ e, t1.sponge.ground = some e := by
      rcases hTm.1.ground_cases with ⟨-, h0⟩ | ⟨e, hg, -, -, -⟩
      · rw [h0] at hc; exact absurd hc (by decide)
      · exact ⟨e, hg⟩
    obtain ⟨h8, h16, -⟩ := Tr.take hX hF hin hTm hge
    obtain ⟨-, -, hTt⟩ := Tr.take hX hF hin hT1 hge
    rw [hq]
    exact c_ground hp hL hLk hX hk hF hI hin hgc hFr hft hct hTt hHt
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h8 h16
  · -- `Err`: the halt (label 2479)
    have e528 : (X.sp + 528#64).toNat = X.sp.toNat + 528 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e536 : (X.sp + 536#64).toNat = (X.sp + 528#64).toNat + 8 := by
      rw [e528, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hnr : ¬ Room X.env.alloc X.τ (ringSwitchP (X.regs .x13).toNat) := fun hr =>
      galloc_none_not_room hAg.1 (by omega) ⟨1, rfl⟩ (AffErr.of_eq hret1_16 e536 hc) (by
        unfold Room at hr ⊢
        have : alignSize (256#64 : Word).toNat ≤ ringSwitchP (X.regs .x13).toNat := by
          show alignSize 256 ≤ _
          unfold ringSwitchP; simp only [GenF.Layouts.E.byteSize, Nat.reduceMul]; omega
        omega)
    rv_symTH hp stop [] with [hL, hn] using [hHalt]
    intro fr st r' m' h2
    exact hstop fr st r' m' ⟨h2, .inl hnr⟩

end Rv64mc.ProofF.RingSwitch2
