/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinDup

  **Part B24 of `verify_bus_balance`, its third run** (wave B2), labels 2156 to 2170: from `N2`, the inlined
  `next_scalar`'s `duplex` where four scalars wait (`DuplexC`), to `N3` at 2171.

  ## Main definitions

  * `N3`: the cut at label 2171

  ## Main results

  * `Vx.memAt_keep`, `Vx.heap_far`, `Vx.keep4`: what writes of the stack, the result slot or the transcript keep
  * `q3`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinRead

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`N3`, label 2171**: as `N2`, the sponge reset where four scalars waited (`TranscriptStep.base`), its count in
`x10`, `4` in `x9`. -/
structure N3 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp : List Hole) (w : List E) (b ct : E) (pt tv : List E) (tm : Model.TState)
    (liveV : List Hole) (regsV : Reg → Word) (mV : MachineState) (bm : List Hole) (mem : List E)
    (t1 : Model.TState) (v : E) : Prop where
  gh : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV m
  fr : Fr env live0 R0 m0 regs m
  rg : RgK regs regsV
  x9 : regs .x9 = 4#64
  x10 : regs .x10 = m.getMem (R0 .x12 + 320#64)
  memory : MemAt R0 m mem bm
  heap : HeapAt env live0 τ0 live m (own24 bL wb bp regsV ++ bm) (spentTo l bc 5)
  mv : (regs .x23, regs .x8) = Model.limbs v
  transcript : TranscriptAtH env m (R0 .x12)
    { t1 with streamOffset := t1.streamOffset + 1, sponge := TranscriptStep.base t1.sponge } bs
  model : (Model.TM.nextScalars 2).run tm = some (mem, t1)
  elem : t1.proof.stream[t1.streamOffset]? = some v

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`memory` kept** by writes off the frame and off its blocks. -/
theorem memAt_keep {mem : List E} {bm : List Hole} {M M' : MachineState} {W : Word → Prop}
    (h : MemAt R0 M mem bm) (hf : FrameW W M M')
    (hW : ∀ x, W x → (x.toNat < (spOf R0).toNat ∨ (spOf R0).toNat + 0x308 ≤ x.toNat) ∧
      ∀ e ∈ bm, ¬ (e.addr ≤ x.toNat ∧ x.toNat < e.addr + e.size)) : MemAt R0 M' mem bm := by
  have hs := V.sp_toNat
  have hn : ∀ c, c + 8 ≤ 0x308 → ¬ W (spOf R0 + BitVec.ofNat 64 c) := fun c hc hw => by
    have := (hW _ hw).1
    rw [V.frame_toNat (by omega)] at this
    omega
  have e0 : ∀ d, d < 0x18 → spOf R0 + 0x2f0#64 + BitVec.ofNat 64 d = spOf R0 + BitVec.ofNat 64 (0x2f0 + d) :=
    fun d _ => by rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨EVecAtH.keep h.1 hf ⟨?_, ?_, ?_⟩ fun e he x h1 h2 hw => (hW x hw).2 e he ⟨h1, h2⟩,
    (hf _ (hn 0x2f0 (by decide))).trans h.2⟩
  · rw [e0 _ (by decide)]; exact hn _ (by decide)
  · rw [e0 _ (by decide)]; exact hn _ (by decide)
  · rw [e0 _ (by decide)]; exact hn _ (by decide)

/-- **`HeapAt` across writes** of the stack, the frame or the transcript. -/
theorem heap_far {live own : List Hole} {spent : Nat} {M M' : MachineState} {W : Word → Prop}
    (h : HeapAt env live0 τ0 live M own spent) (hf : FrameW W M M')
    (hW : ∀ x, W x → env.stackLimit.toNat ≤ x.toNat ∨
      ((R0 .x12).toNat ≤ x.toNat ∧ x.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize)) :
    HeapAt env live0 τ0 live M' own spent := by
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.perm.symm.subset (List.mem_append_right _ hb)
  have hlim := V.lim
  have hW' : ∀ x, W x → ¬ StepW env live env.stackLimit x := fun x hx => by
    rcases hW x hx with h1 | ⟨h1, h2⟩
    · exact notStep_frame (Nat.le_refl _) (Nat.le_refl _) h1
    · exact V.notStep_ta hl (by omega) h1 h2
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := h.budget
  exact ⟨h.perm, ⟨τ, g, allocAt_frameW hA hf hW', ho, hhi⟩, ⟨τ, ⟨g, allocAt_frameW hA hf hW', ho, hhi⟩, hτ⟩⟩

/-- **The ghost, `memory` and the heap kept** by writes of the stack below `sp`, of the result slot at `sp + 0x3c0`
or of the transcript. -/
theorem keep4 {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {liveV : List Hole} {regsV : Reg → Word} {mV : MachineState} {bm : List Hole} {mem : List E} {s : Nat}
    {M M' : MachineState} {W : Word → Prop}
    (hG : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV M) (hM : MemAt R0 M mem bm)
    (H : HeapAt env live0 τ0 live M (own24 bL wb bp regsV ++ bm) s) (hf : FrameW W M M')
    (hW : ∀ x, W x → (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨
      ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3d8) ∨
      ((R0 .x12).toNat ≤ x.toNat ∧ x.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize)) :
    Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV M' ∧ MemAt R0 M' mem bm ∧
      HeapAt env live0 τ0 live M' (own24 bL wb bp regsV ++ bm) s := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := H.budget
  have far : ∀ x, W x → (x.toNat < (spOf R0).toNat ∨ (spOf R0).toNat + 0x308 ≤ x.toNat) ∧
      ∀ e ∈ own24 bL wb bp regsV ++ bm, ¬ (e.addr ≤ x.toNat ∧ x.toNat < e.addr + e.size) := fun x hx => by
    rcases hW x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨.inl h2, fun e he hm => ?_⟩
      obtain ⟨-, c2, -⟩ := allocAt_block hA (H.perm.symm.subset (List.mem_append_left _ he))
      omega
    · refine ⟨.inr (by omega), fun e he hm => ?_⟩
      obtain ⟨-, c2, -⟩ := allocAt_block hA (H.perm.symm.subset (List.mem_append_left _ he))
      omega
    · have := V.ta_off h1 h2
      exact ⟨by omega, off_own H.perm hA V.pre.2.1.2.2.1 h1 h2⟩
  refine ⟨V.gh_keep hG hf fun x hx => ⟨?_, fun e he => (far x hx).2 e (List.mem_append_left _ he)⟩,
    V.memAt_keep hM hf fun x hx => ⟨(far x hx).1, fun e he => (far x hx).2 e (List.mem_append_right _ he)⟩,
    V.heap_far H hf fun x hx => ?_⟩
  · rcases hW x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl h2
    · exact .inr (by omega)
    · have := V.ta_off h1 h2; omega
  · rcases hW x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
    · exact .inl h1
    · exact .inl (by omega)
    · exact .inr h3

end Vx

set_option linter.unusedTactic false in
/-- **Labels 2156 to 2170**: from `N2`, `duplex` where four scalars wait; to `N3` at 2171. -/
theorem q3 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL wb bp : List Hole}
    {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV : MachineState} {bm : List Hole} {mem : List E} {t1 : Model.TState} {v : E}
    (h : N2 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp w b ct pt tv tm liveV regsV mV bm mem t1 v)
    (hk : ∀ regs' m', N3 env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp w b ct pt tv tm liveV regsV mV bm mem
      t1 v → Run p i Q ret top rest m0 4342 regs' m') :
    Run p i Q ret top rest m0 4312 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hs := V.sp_toNat
  have hlim := V.lim
  have hT := h.transcript
  have hn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  obtain ⟨s1, s2, s3, s4, s5, s6, -, s8⟩ := V.tr_side hnD h.fr hT hcd
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hperm := h.heap.perm
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hbs := V.bs_apart hA hl
  have hcnt : m.getMem (R0 .x12 + 320#64) = BitVec.ofNat 64 t1.sponge.nPending := hT.count.1
  have e160 : top + 18446744073709550480#64 = spOf R0 + 0x160#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have h160 : m.getMem (top + 18446744073709550480#64) = R0 .x12 := by
    rw [e160, show (0x160#64 : Word) = BitVec.ofNat 64 0x160 from rfl, h.gh.ks 0x160 (by decide)]
    exact h.gh.mem.hd.ta
  have ed0 : top + 18446744073709550336#64 = spOf R0 + 0xd0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have w320 := s8 320 (by decide)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 := ⟨h.fr.sp.trans V.sp_eq, h.x9⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4342] with [hL, hnD, h160] using [hD t1.sponge]
  all_goals try first
    | with_reducible exact w320
  all_goals subst hP
  · -- room in the queue
    have h4 : t1.sponge.nPending ≠ 4 := fun e => hc (by rw [hcnt, e])
    refine hk _ _ ⟨h.gh, ⟨(Tactic.rf_get_x2 ..).trans V.sp_eq.symm, h.fr.frame, h.fr.saved, h.fr.proof⟩,
      ⟨(Tactic.rf_get_x18 ..).trans h.rg.x18, (Tactic.rf_get_x19 ..).trans h.rg.x19,
        (Tactic.rf_get_x20 ..).trans h.rg.x20, (Tactic.rf_get_x21 ..).trans h.rg.x21,
        (Tactic.rf_get_x22 ..).trans h.rg.x22, (Tactic.rf_get_x24 ..).trans h.rg.x24,
        (Tactic.rf_get_x25 ..).trans h.rg.x25, (Tactic.rf_get_x26 ..).trans h.rg.x26,
        (Tactic.rf_get_x27 ..).trans h.rg.x27⟩, Tactic.rf_get_x9 .., Tactic.rf_get_x10 .., h.memory, h.heap,
      by rw [Tactic.rf_get_x23, Tactic.rf_get_x8]; exact h.mv, TranscriptStep.nextScalar_noDuplex hT h4, h.model,
      h.elem⟩ hcd
  · rw [h160]; exact s3
  · -- four scalars waited: `duplex`
    simp only [h160] at hret1_14 hret1_16 ⊢
    have h4 : t1.sponge.nPending = 4 := by
      have e := congrArg BitVec.toNat (hcnt.symm.trans hc)
      have : t1.sponge.nPending ≤ 4 := hT.count.2
      simp only [BitVec.toNat_ofNat] at e
      rw [Nat.mod_eq_of_lt (by omega)] at e
      exact e
    have hfs : FrameW (StackW env (spOf R0) fun a => (R0 .x12).toNat ≤ a.toNat ∧
        a.toNat < (R0 .x12).toNat + GenF.Layouts.Sponge.byteSize) m m1 := by
      rw [← V.sp_eq] at hret1_14; exact hret1_14
    have hf : FrameW (Vx.TrW env R0 (spOf R0)) m m1 := hfs.mono fun x hx => by
      rcases hx with h1 | ⟨h1, h2⟩
      · exact .inl h1
      · exact .inr ⟨h1, by simp only [GenF.Layouts.Sponge.byteSize] at h2
                           simp only [GenF.Layouts.Transcript.byteSize]; omega⟩
    have hpl := V.ta_place h.fr.proof
    have hpr : proofAddr m1 (R0 .x12) = proofAddr m (R0 .x12) := by
      have e : (R0 .x12 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = (R0 .x12).toNat + 328 :=
        toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)
      refine hfs _ fun hw => ?_
      rcases hw with ⟨h1, h2⟩ | ⟨-, h2⟩
      · rw [e] at h1 h2
        simp only [GenF.Layouts.Transcript.byteSize] at hpl
        omega
      · rw [e] at h2; simp only [GenF.Layouts.Sponge.byteSize] at h2; omega
    obtain ⟨G2, M2, H2⟩ := V.keep4 h.gh h.memory h.heap hf fun x hx => by
      rcases hx with h1 | h3
      · exact .inl h1
      · exact .inr (.inr h3)
    have k0 : m1.getMem (spOf R0 + 0xd0#64) = regsV .x22 := by
      rw [V.call_frame hf (Nat.le_refl _) (by rw [V.frame_toNat (c := 0xd0) (by decide)]; omega)
        (by rw [V.frame_toNat (c := 0xd0) (by decide)]; omega)]
      rw [show (0xd0#64 : Word) = BitVec.ofNat 64 0xd0 from rfl, h.gh.ks 0xd0 (by decide)]
      exact h.gh.mem.count_len.trans h.gh.mem.blocks.2.2.2.2.2.symm
    rw [ed0]
    refine hk _ _ ⟨G2,
      V.fr_call h.fr hf (Nat.le_refl _) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) hpr,
      ⟨(Tactic.rf_get_x18 ..).trans h.rg.x18, (Tactic.rf_get_x19 ..).trans h.rg.x19,
        (Tactic.rf_get_x20 ..).trans h.rg.x20, (Tactic.rf_get_x21 ..).trans h.rg.x21,
        (Tactic.rf_get_x22 ..).trans k0, (Tactic.rf_get_x24 ..).trans h.rg.x24,
        (Tactic.rf_get_x25 ..).trans h.rg.x25, (Tactic.rf_get_x26 ..).trans h.rg.x26,
        (Tactic.rf_get_x27 ..).trans h.rg.x27⟩, Tactic.rf_get_x9 .., Tactic.rf_get_x10 ..,
      M2, H2, by rw [Tactic.rf_get_x23, Tactic.rf_get_x8]; exact h.mv,
      TranscriptStep.nextScalar_duplex hT hbs h4 hret1_16 hfs hpl.1 hpl.2, h.model, h.elem⟩ (hret1_17.trans hcd)

end Rv64mc.ProofF.Bus.VerifyBusBalance
