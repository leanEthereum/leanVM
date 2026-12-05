/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinPush

  **Part B24 of `verify_bus_balance`, its last run** (wave B2), labels 2171 to 2196 with 2206, 2207: from `N3`,
  `memory_final` pushed into the sponge's queue (never full after the reset, so the edge to 3590 is refuted), and
  `bytecode_final = next_scalar()` (`NextScalarC`): to `Fin` at 2208, or its `Err` copied into the slot and to `E66`
  at 2366.

  ## Main results

  * `fin_model`, `Vx.fin_mk`, `Vx.e66n_mk`
  * `q4a`, `q4b`: the runs
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinDup

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`N4`, label 2185**: as `N3`, `memory_final` (`v`) pushed (`t2`), the transcript in `x11`. -/
structure N4 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp : List Hole) (w : List E) (b ct : E) (pt tv : List E) (tm : Model.TState)
    (liveV : List Hole) (regsV : Reg → Word) (mV : MachineState) (bm : List Hole) (mem : List E)
    (t1 : Model.TState) (v : E) (t2 : Model.TState) : Prop where
  gh : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV m
  fr : Fr env live0 R0 m0 regs m
  rg : RgK regs regsV
  x11 : regs .x11 = R0 .x12
  memory : MemAt R0 m mem bm
  heap : HeapAt env live0 τ0 live m (own24 bL wb bp regsV ++ bm) (spentTo l bc 5)
  mv : (regs .x23, regs .x8) = Model.limbs v
  transcript : TranscriptAtH env m (R0 .x12) t2 bs
  model : (Model.TM.nextScalars 2).run tm = some (mem, t1)
  step : Model.TM.nextScalar.run t1 = some (v, t2)

/-- **`finRun`** from its four steps. -/
theorem fin_model {w : List E} {b ct : E} {pt tv : List E} {tm t1 t2 t3 : Model.TState} {mem : List E} {mf bf : E}
    (hM : (memRun l).run t = some ((w, b, ct, pt, tv), tm)) (h0 : (Model.TM.nextScalars 2).run tm = some (mem, t1))
    (h1 : Model.TM.nextScalar.run t1 = some (mf, t2)) (h2 : Model.TM.nextScalar.run t2 = some (bf, t3)) :
    (finRun l).run t = some (⟨w, b, ct, pt, tv, mem, mf, bf⟩, t3) := by
  simp [finRun, StateT.run_bind, hM, h0, h1, h2]

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`Fin` from its parts** at the final memory. -/
theorem fin_mk {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {liveV : List Hole} {regsV : Reg → Word} {mV : MachineState} {bm : List Hole} {mem : List E}
    {t1 t2 t3 : Model.TState} {mf bf : E} {regs' : Reg → Word} {M : MachineState}
    (hG : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV M)
    (F : Fr env live0 R0 m0 regs' M) (hM : MemAt R0 M mem bm)
    (H : HeapAt env live0 τ0 live M (own24 bL wb bp regsV ++ bm) (spentTo l bc 5))
    (htr : TranscriptAtH env M (R0 .x12) t3 bs) (h0 : (Model.TM.nextScalars 2).run tm = some (mem, t1))
    (h1 : Model.TM.nextScalar.run t1 = some (mf, t2)) (h2 : Model.TM.nextScalar.run t2 = some (bf, t3))
    (rk : RgK regs' regsV) (hmf : (regs' .x23, regs' .x8) = Model.limbs mf)
    (hbf : (regs' .x12, regs' .x11) = Model.limbs bf) :
    Fin env l t bs live0 R0 m0 τ0 live regs' M bc bL wb bp bm ⟨w, b, ct, pt, tv, mem, mf, bf⟩ t3 := by
  have hin : ∀ e ∈ eBuf (regsV .x23) (regsV .x18).toNat, e ∈ live := fun e he =>
    H.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
  obtain ⟨hLa, hWt⟩ := V.gh_lw hG
  have hMm := hG.mem.model
  obtain ⟨hpl, -⟩ := mem_ptlen hMm
  have hlm : l.logMemory ≤ busDepth l := V.pre.2.2.2.2.2.2.1
  have hlb : l.logBytecode ≤ busDepth l := V.pre.2.2.2.2.2.2.2.1
  have hbk := hG.mem.blocks
  have k108 : M.getMem (spOf R0 + 0x108#64) = mV.getMem (spOf R0 + 0x108#64) := hG.ks 0x108 (by decide)
  refine ⟨F, Vx.gh_hd hG rk.x25 rk.x26 rk.x27, ⟨hWt, Vx.gh_point hG, by rw [rk.x18]; exact Vx.gh_values hG hin⟩, hM,
    hmf, hbf, ?_, hG.vf0, ?_, hLa, ?_, htr, fin_model hMm h0 h1 h2, by dsimp only; omega, by dsimp only; omega⟩
  · rw [rk.x21, rk.x19, rk.x20, k108, rk.x24, rk.x22]; exact hbk
  · rw [show (0x120#64 : Word) = BitVec.ofNat 64 0x120 from rfl,
      show (0x2e0#64 : Word) = BitVec.ofNat 64 0x2e0 from rfl,
      hG.ks 0x120 (by decide), hG.ks 0x2e0 (by decide)]
    exact hG.mem.point_ptr
  · rw [hG.v140, rk.x18]; exact H

end Vx

set_option linter.unusedTactic false in
/-- **Labels 2171 to 2184**: from `N3`, `memory_final`'s push; to `N4` at 2185. -/
theorem q4a (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {bL wb bp : List Hole}
    {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV : MachineState} {bm : List Hole} {mem : List E} {t1 : Model.TState} {v : E}
    (h : N3 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp w b ct pt tv tm liveV regsV mV bm mem t1 v)
    (hk : ∀ regs' m' t2, N4 env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp w b ct pt tv tm liveV regsV mV bm
      mem t1 v t2 → Run p i Q ret top rest m0 4370 regs' m') :
    Run p i Q ret top rest m0 4342 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hs := V.sp_toNat
  have hlim := V.lim
  have hT := h.transcript
  have hn := hT.nowrap
  have hal := hT.aligned
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hperm := h.heap.perm
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hbs := V.bs_apart hA hl
  have hg : Ground0 t1 := nextScalars_ground0 (mem_ground0 h.gh.mem.model) h.model
  have hn4 : (TranscriptStep.base t1.sponge).nPending < 4 :=
    TranscriptStep.base_lt' (TranscriptStep.sponge0 hT).inv
  have hcnt : m.getMem (R0 .x12 + 320#64) = BitVec.ofNat 64 (TranscriptStep.base t1.sponge).nPending := hT.count.1
  have e160 : top + 18446744073709550480#64 = spOf R0 + 0x160#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have h160 : m.getMem (top + 18446744073709550480#64) = R0 .x12 := by
    rw [e160, show (0x160#64 : Word) = BitVec.ofNat 64 0x160 from rfl, h.gh.ks 0x160 (by decide)]
    exact h.gh.mem.hd.ta
  have tw' : ∀ c : Nat, c + 8 ≤ 360 → inWindow (R0 .x12 + BitVec.ofNat 64 c) 8 = true := fun c hc => by
    have e' : (R0 .x12 + BitVec.ofNat 64 c).toNat = (R0 .x12).toNat + c := toNat_add_ofNat (by omega)
    exact V.ta_win (by rw [e']; omega) (by rw [e']; simp only [GenF.Layouts.Transcript.byteSize]; omega)
  have w320 := tw' 320 (by decide)
  have ws : ∀ c, c + 8 ≤ 264 → inWindow (R0 .x12 + ((BitVec.ofNat 64 (TranscriptStep.base t1.sponge).nPending <<< 4) +
      (BitVec.ofNat 64 (TranscriptStep.base t1.sponge).nPending <<< 3)) + BitVec.ofNat 64 c) 8 = true :=
    fun c hc => by rw [TranscriptStep.slot_addr]; exact tw' _ (by omega)
  have ha8 : ∀ c, c + 8 ≤ 264 → c % 8 = 0 → (R0 .x12 + ((BitVec.ofNat 64 (TranscriptStep.base t1.sponge).nPending <<<
      4) + (BitVec.ofNat 64 (TranscriptStep.base t1.sponge).nPending <<< 3)) + BitVec.ofNat 64 c).toNat % 8 = 0 :=
    fun c hc h8 => by rw [TranscriptStep.slot_addr, toNat_add_ofNat (by omega)]; omega
  have ws0 := ws 224 (by omega)
  have ws1 := ws 232 (by omega)
  have ws2 := ws 240 (by omega)
  have as0 := ha8 224 (by omega) (by decide)
  have as1 := ha8 232 (by omega) (by decide)
  have as2 := ha8 240 (by omega) (by decide)
  have hnd : 0x5d0 + 0 ≤ need := V.need
  obtain ⟨g160, a160⟩ := hdr_win V (c := 0x160) hnd hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g160 a160
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = 4#64 ∧
      regs .x10 = BitVec.ofNat 64 (TranscriptStep.base t1.sponge).nPending :=
    ⟨h.fr.sp.trans V.sp_eq, h.x9, h.x10.trans hcnt⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4370, 7180] with [hL, h160]
  all_goals try rw [h160]
  all_goals try first
    | with_reducible exact g160 | with_reducible exact a160
    | with_reducible exact w320 | with_reducible exact ws0 | with_reducible exact ws1 | with_reducible exact ws2
    | with_reducible exact as0 | with_reducible exact as1 | with_reducible exact as2
    | with_reducible exact hw.noCodeAt ws0 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt ws1 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt ws2 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt w320 (by decide)
  all_goals subst hP
  · simp only [TranscriptStep.slot_addr]
    have et : ∀ c, c < 360 → (R0 .x12 + BitVec.ofNat 64 c).toNat = (R0 .x12).toNat + c := fun c hc =>
      toNat_add_ofNat (by omega)
    have nt : ∀ j k, j < 360 → k < 360 → j ≠ k → R0 .x12 + BitVec.ofNat 64 j ≠ R0 .x12 + BitVec.ofNat 64 k :=
      fun j k hj hk hjk => Proof.Transcript.add_ne_add hn hj hk hjk
    have r0 : (m.setMem (R0 .x12 + BitVec.ofNat 64 (24 * (TranscriptStep.base t1.sponge).nPending + 224))
        (regs .x23)).getMem (R0 .x12 + 320#64) = BitVec.ofNat 64 (TranscriptStep.base t1.sponge).nPending := by
      rw [MachineState.getMem_setMem_ne (nt 320 _ (by decide) (by omega) (by omega)), hcnt]
    rw [r0, show regs .x23 = (Model.limbs v).1 from congrArg Prod.fst h.mv,
      show regs .x8 = (Model.limbs v).2 from congrArg Prod.snd h.mv]
    obtain ⟨hrun, hT2⟩ := TranscriptStep.nextScalar_push hT hbs h.elem hg
    have tw : ∀ c, c + 8 ≤ 328 → Vx.TrW env R0 (spOf R0) (R0 .x12 + BitVec.ofNat 64 c) := fun c hc =>
      .inr ⟨by rw [et c (by omega)]; omega,
        by rw [et c (by omega)]; simp only [GenF.Layouts.Transcript.byteSize]; omega⟩
    have hf : FrameW (Vx.TrW env R0 (spOf R0)) m (Proof.Transcript.pushMem m (R0 .x12)
        (TranscriptStep.base t1.sponge).nPending (Model.limbs v).1 (Model.limbs v).2 1#64) :=
      ((((FrameW.refl _ m).setMem (tw _ (by omega))).setMem (tw _ (by omega))).setMem (tw _ (by omega))).setMem
        (tw 320 (by decide))
    have hpr : proofAddr (Proof.Transcript.pushMem m (R0 .x12) (TranscriptStep.base t1.sponge).nPending
        (Model.limbs v).1 (Model.limbs v).2 1#64) (R0 .x12) = proofAddr m (R0 .x12) := by
      simp only [proofAddr, Proof.Transcript.pushMem, GenF.Layouts.Transcript.proof]
      rw [MachineState.getMem_setMem_ne (nt 328 320 (by decide) (by decide) (by decide)),
        MachineState.getMem_setMem_ne (nt 328 _ (by decide) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nt 328 _ (by decide) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nt 328 _ (by decide) (by omega) (by omega))]
    obtain ⟨G2, M2, H2⟩ := V.keep4 h.gh h.memory h.heap hf fun x hx => by
      rcases hx with h1 | h3
      · exact .inl h1
      · exact .inr (.inr h3)
    refine hk _ _ _ ⟨G2, V.fr_call h.fr hf (Nat.le_refl _) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) hpr,
      ⟨(Tactic.rf_get_x18 ..).trans h.rg.x18, (Tactic.rf_get_x19 ..).trans h.rg.x19,
        (Tactic.rf_get_x20 ..).trans h.rg.x20, (Tactic.rf_get_x21 ..).trans h.rg.x21,
        (Tactic.rf_get_x22 ..).trans h.rg.x22, (Tactic.rf_get_x24 ..).trans h.rg.x24,
        (Tactic.rf_get_x25 ..).trans h.rg.x25, (Tactic.rf_get_x26 ..).trans h.rg.x26,
        (Tactic.rf_get_x27 ..).trans h.rg.x27⟩, Tactic.rf_get_x11 .., M2, H2,
      by rw [Tactic.rf_get_x23, Tactic.rf_get_x8], hT2, h.model, hrun⟩ ?_
    simp only [MachineState.code_setMem]
    exact hcd
  · exfalso
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    omega

end Rv64mc.ProofF.Bus.VerifyBusBalance
