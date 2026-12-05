/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinRead

  **Part B24 of `verify_bus_balance`, its second run** (wave B2), labels 2139 to 2155 with the `Err` tail 2202 to
  2207: from `N1`, `memory`'s header copied to `sp + 0x2f0`, `memory_final` read from the stream (the inlined
  `next_scalar`), the cursor stored past it; to `N2` at 2156, or, the stream exhausted, `StreamExhausted` into the slot
  and to `E66` at 2366. The ground tag's test (edge to 3549) is refuted: no ground challenge waits after the GKR.

  ## Main definitions

  * `N2`: the cut at label 2156
  * `E66`: the `Err` cut at label 2366 (`EZ` owning `memory`, the tree values and the point)

  ## Main results

  * `q2`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinCall

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`N2`, label 2156**: `memory` at `sp + 0x2f0` (owning `bm`), `memory_final` (`v`) read into `x23`, `x8` and the
cursor past it (at `t1` advanced by one); `Mem` the ghost. -/
structure N2 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp : List Hole) (w : List E) (b ct : E) (pt tv : List E) (tm : Model.TState)
    (liveV : List Hole) (regsV : Reg → Word) (mV : MachineState) (bm : List Hole) (mem : List E)
    (t1 : Model.TState) (v : E) : Prop where
  gh : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV m
  fr : Fr env live0 R0 m0 regs m
  rg : RgK regs regsV
  x9 : regs .x9 = R0 .x12
  memory : MemAt R0 m mem bm
  heap : HeapAt env live0 τ0 live m (own24 bL wb bp regsV ++ bm) (spentTo l bc 5)
  mv : (regs .x23, regs .x8) = Model.limbs v
  transcript : TranscriptAtH env m (R0 .x12) { t1 with streamOffset := t1.streamOffset + 1 } bs
  model : (Model.TM.nextScalars 2).run tm = some (mem, t1)
  elem : t1.proof.stream[t1.streamOffset]? = some v

/-- **`E66`, label 2366**: an `Err` in the slot, `memory` (`sp + 0x2f0`), the tree values and the point to free. -/
abbrev E66 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb : List Hole) (w : List E) : Prop :=
  EZ env l t live0 R0 m0 τ0 live regs m bc bL wb w
    (eBuf (m.getMem (spOf R0 + 0x2f8#64)) (m.getMem (spOf R0 + 0x2f0#64)).toNat ++
      eBuf (m.getMem (spOf R0 + 0x140#64)) (regs .x18).toNat ++
      eBuf (m.getMem (spOf R0 + 0x2e0#64)) (m.getMem (spOf R0 + 0x2d8#64)).toNat)

/-- **`memory_final`'s `none` is the rest's.** -/
theorem rest_n1 {w : List E} {b : E} {pt tv : List E} {tm t1 : Model.TState} {mem : List E}
    (h1 : (Model.TM.nextScalars 2).run tm = some (mem, t1)) (h2 : Model.TM.nextScalar.run t1 = none) :
    (vbbRest l bc w b pt tv).run tm = none := by
  dsimp only [vbbRest]
  exact bind_some h1 (bind_none h2)

/-- **`bytecode_final`'s `none` is the rest's.** -/
theorem rest_n2 {w : List E} {b : E} {pt tv : List E} {tm t1 t2 : Model.TState} {mem : List E} {mf : E}
    (h1 : (Model.TM.nextScalars 2).run tm = some (mem, t1)) (h2 : Model.TM.nextScalar.run t1 = some (mf, t2))
    (h3 : Model.TM.nextScalar.run t2 = none) : (vbbRest l bc w b pt tv).run tm = none := by
  dsimp only [vbbRest]
  exact bind_some h1 (bind_some h2 (bind_none h3))

/-- **No panic where `memory_final` is `none`.** -/
theorem tail_n1 {w : List E} {b : E} {pt tv : List E} {tm t1 : Model.TState} {mem : List E}
    (h : vbbTail l bc w b (tv, pt) tm) (hg : Ground0 tm) (hm : l.logMemory ≤ pt.length)
    (hb : l.logBytecode ≤ pt.length) (h1 : (Model.TM.nextScalars 2).run tm = some (mem, t1))
    (h2 : Model.TM.nextScalar.run t1 = none) : False := by
  dsimp only [vbbTail] at h
  rcases h with h | h | h | ⟨mem', t', h3, h4⟩
  · omega
  · omega
  · exact not_nextScalarsFail hg h
  rw [h1] at h3
  obtain ⟨rfl, rfl⟩ : mem = mem' ∧ t1 = t' := by simpa using h3
  rcases h4 with h4 | ⟨_, _, h5, -⟩
  · exact not_nextScalarFail (nextScalars_ground0 hg h1) h4
  · rw [h2] at h5; cases h5

/-- **No panic where `bytecode_final` is `none`.** -/
theorem tail_n2 {w : List E} {b : E} {pt tv : List E} {tm t1 t2 : Model.TState} {mem : List E} {mf : E}
    (h : vbbTail l bc w b (tv, pt) tm) (hg : Ground0 tm) (hm : l.logMemory ≤ pt.length)
    (hb : l.logBytecode ≤ pt.length) (h1 : (Model.TM.nextScalars 2).run tm = some (mem, t1))
    (h2 : Model.TM.nextScalar.run t1 = some (mf, t2)) (h3 : Model.TM.nextScalar.run t2 = none) : False := by
  dsimp only [vbbTail] at h
  rcases h with h | h | h | ⟨mem', t', h4, h5⟩
  · omega
  · omega
  · exact not_nextScalarsFail hg h
  rw [h1] at h4
  obtain ⟨rfl, rfl⟩ : mem = mem' ∧ t1 = t' := by simpa using h4
  rcases h5 with h5 | ⟨mf', t'', h6, h7⟩
  · exact not_nextScalarFail (nextScalars_ground0 hg h1) h5
  rw [h2] at h6
  obtain ⟨rfl, rfl⟩ : mf = mf' ∧ t2 = t'' := by simpa using h6
  rcases h7 with h7 | ⟨_, _, h8, -⟩
  · exact not_nextScalarFail (nextScalar_ground0 h2) h7
  · rw [h3] at h8; cases h8

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`N2` from `N1`** across labels 2139 to 2155's stores: `memory`'s header to `sp + 0x2f0`, the cursor past
`memory_final`. -/
theorem n2_mk {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {liveV : List Hole} {regsV : Reg → Word} {mV : MachineState} {bm : List Hole} {mem : List E}
    {t1 : Model.TState} {v : E} {regs' : Reg → Word}
    (h : N1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp w b ct pt tv tm liveV regsV mV bm mem t1)
    (hv : t1.proof.stream[t1.streamOffset]? = some v) (r2 : regs' .x2 = spOf R0) (rk : RgK regs' regs)
    (r9 : regs' .x9 = R0 .x12) (r23 : regs' .x23 = (Model.limbs v).1) (r8 : regs' .x8 = (Model.limbs v).2) :
    N2 env l t bs live0 R0 m0 τ0 live regs' ((((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem
      (spOf R0 + 0x2f0#64) (regs .x12)).setMem (spOf R0 + 0x2f8#64) (regs .x10)).setMem (R0 .x12 + 336#64)
      (m.getMem (R0 .x12 + 336#64) + 1#64)) bc bL wb bp w b ct pt tv tm liveV regsV mV bm mem t1 v := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := V.win.top_le
  have hn := h.transcript.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have f300 := V.frame_toNat (R0 := R0) (c := 0x300) (by decide)
  have f2f0 := V.frame_toNat (R0 := R0) (c := 0x2f0) (by decide)
  have f2f8 := V.frame_toNat (R0 := R0) (c := 0x2f8) (by decide)
  have e336 : (R0 .x12 + 336#64).toNat = (R0 .x12).toNat + 336 := toNat_add_ofNat (by omega)
  have o336 := V.ta_off (x := R0 .x12 + 336#64) (by omega) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hperm := h.heap.perm
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  -- the frame's stores
  have F1 := V.fr_store (c := 0x2f8) (by decide) (regs .x10) (V.fr_store (c := 0x2f0) (by decide) (regs .x12)
    (V.fr_store (c := 0x300) (by decide) (regs .x11) h.fr h.fr.sp) h.fr.sp) h.fr.sp
  have H1 := V.heap_store (c := 0x2f8) (by decide) (regs .x10) (V.heap_store (c := 0x2f0) (by decide) (regs .x12)
    (V.heap_store (c := 0x300) (by decide) (regs .x11) h.heap))
  have T1 := V.tr_store (c := 0x2f8) (by decide) (regs .x10) (V.heap_store (c := 0x2f0) (by decide) (regs .x12)
    (V.heap_store (c := 0x300) (by decide) (regs .x11) h.heap)) (V.tr_store (c := 0x2f0) (by decide) (regs .x12)
    (V.heap_store (c := 0x300) (by decide) (regs .x11) h.heap) (V.tr_store (c := 0x300) (by decide) (regs .x11)
    h.heap h.transcript h.fr.proof) (V.fr_store (c := 0x300) (by decide) (regs .x11) h.fr h.fr.sp).proof)
    (V.fr_store (c := 0x2f0) (by decide) (regs .x12) (V.fr_store (c := 0x300) (by decide) (regs .x11) h.fr
      h.fr.sp) h.fr.sp).proof
  have hso : m.getMem (R0 .x12 + 336#64) = BitVec.ofNat 64 t1.streamOffset := h.transcript.streamOffset
  generalize hM1 : ((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64) (regs .x12)).setMem
    (spOf R0 + 0x2f8#64) (regs .x10) = M1 at F1 H1 T1
  have T2 := TranscriptStep.nextScalar_cursor T1 (V.bs_apart hA hl0) hv
  rw [← hso] at T2
  have hfT : FrameW (TrW env R0 (spOf R0)) M1 (M1.setMem (R0 .x12 + 336#64) (m.getMem (R0 .x12 + 336#64) + 1#64)) :=
    (FrameW.refl _ _).setMem (.inr ⟨by omega, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
  have hpa : proofAddr (M1.setMem (R0 .x12 + 336#64) (m.getMem (R0 .x12 + 336#64) + 1#64)) (R0 .x12) =
      proofAddr M1 (R0 .x12) := by
    unfold proofAddr
    refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
    rw [e336, toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)]
    simp only [GenF.Layouts.Transcript.proof]; omega
  have F2 := V.fr_call F1 hfT (Nat.le_refl _) r2 hpa
  have H2 := V.heap_call H1 hfT
  subst hM1
  -- what the stores keep
  have kfr : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < (spOf R0).toNat + 0x2f0 →
      ((((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64) (regs .x12)).setMem
        (spOf R0 + 0x2f8#64) (regs .x10)).setMem (R0 .x12 + 336#64) (m.getMem (R0 .x12 + 336#64) + 1#64)).getMem y =
        m.getMem y := fun y k1 k2 => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f0]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f300]; omega))]
  have kbl : ∀ e ∈ own24 bL wb bp regsV ++ bm, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size →
      ((((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64) (regs .x12)).setMem
        (spOf R0 + 0x2f8#64) (regs .x10)).setMem (R0 .x12 + 336#64) (m.getMem (R0 .x12 + 336#64) + 1#64)).getMem y =
        m.getMem y := fun e he y k1 k2 => by
    obtain ⟨-, c2, -⟩ := allocAt_block hA (hperm.symm.subset (List.mem_append_left _ he))
    rw [MachineState.getMem_setMem_ne fun (hy : y = R0 .x12 + 336#64) => off_own hperm hA V.pre.2.1.2.2.1
        (x := R0 .x12 + 336#64) (by omega) (by simp only [GenF.Layouts.Transcript.byteSize]; omega) e he
        ⟨by rw [← hy]; exact k1, by rw [← hy]; exact k2⟩,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f0]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f300]; omega))]
  have g2f0 : ((((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64) (regs .x12)).setMem
      (spOf R0 + 0x2f8#64) (regs .x10)).setMem (R0 .x12 + 336#64) (m.getMem (R0 .x12 + 336#64) + 1#64)).getMem
      (spOf R0 + 0x2f0#64) = regs .x12 := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f0]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f0, f2f8]; omega)),
      MachineState.getMem_setMem_eq]
  refine ⟨V.gh_eq h.gh kfr fun e he => kbl e (List.mem_append_left _ he), F2, ⟨rk.x18.trans h.rg.x18,
    rk.x19.trans h.rg.x19, rk.x20.trans h.rg.x20, rk.x21.trans h.rg.x21, rk.x22.trans h.rg.x22,
    rk.x24.trans h.rg.x24, rk.x25.trans h.rg.x25, rk.x26.trans h.rg.x26, rk.x27.trans h.rg.x27⟩, r9,
    ⟨EVecAtH.move h.res.1 (fun o ho => ?_) fun e he y k1 k2 => kbl e (List.mem_append_right _ he) y k1 k2,
      g2f0.trans (h.words.1.trans h.res.2)⟩, H2, by rw [r23, r8], T2, h.model, hv⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
    GenF.Layouts.Vec.len] at ho
  rcases ho with rfl | rfl | rfl
  · simpa using g2f0.trans h.words.1
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
      show spOf R0 + 0x2f0#64 + BitVec.ofNat 64 8 = spOf R0 + 0x2f8#64 by rw [BitVec.add_assoc]; rfl,
      MachineState.getMem_setMem_eq, h.words.2.1, show spOf R0 + 0x3c0#64 + BitVec.ofNat 64 8 = spOf R0 + 0x3c8#64 by
        rw [BitVec.add_assoc]; rfl]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
      show spOf R0 + 0x2f0#64 + BitVec.ofNat 64 16 = spOf R0 + 0x300#64 by rw [BitVec.add_assoc]; rfl,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f8, f300]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f0, f300]; omega)),
      MachineState.getMem_setMem_eq, h.words.2.2, show spOf R0 + 0x3c0#64 + BitVec.ofNat 64 16 = spOf R0 + 0x3d0#64 by
        rw [BitVec.add_assoc]; rfl]

/-- **`E66` from its parts**: the ghost and `memory` at the final memory, the `Err` in the slot, the heap owning
`Mem`'s blocks and `memory`'s. -/
theorem e66_of {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {liveV : List Hole} {regsV : Reg → Word} {mV : MachineState} {bm : List Hole} {mem : List E} {lv : List Hole}
    {regs' : Reg → Word} {M : MachineState}
    (hG : Gh env l t bs live0 R0 m0 τ0 bc bL wb bp w b ct pt tv tm liveV regsV mV M)
    (F : FrE env live0 R0 m0 regs' M) (hM : MemAt R0 M mem bm)
    (H : HeapAt env live0 τ0 lv M (own24 bL wb bp regsV ++ bm) (spentTo l bc 5))
    (hwr : M.getMem (R0 .x10) = 18446744073709551615#64) (hwd : (M.getMem (R0 .x10 + 8#64)).toNat < errVariants)
    (r10 : regs' .x10 = allocW env + 8#64) (r18 : regs' .x18 = regsV .x18) (r26 : regs' .x26 = regsV .x26)
    (hm : (vbbRest l bc w b pt tv).run tm = none) (hnf : ¬ VerifyBusBalanceFail l bc t) :
    E66 env l t live0 R0 m0 τ0 lv regs' M bc bL wb w := by
  obtain ⟨hLa, hWt⟩ := V.gh_lw hG
  obtain ⟨hpt, -⟩ := Vx.gh_point hG
  have hbp := evec_eq hpt
  rw [show spOf R0 + 0x2d8#64 + 8#64 = spOf R0 + 0x2e0#64 by rw [BitVec.add_assoc]; rfl] at hbp
  have hbm := evec_eq hM.1
  rw [show spOf R0 + 0x2f0#64 + 8#64 = spOf R0 + 0x2f8#64 by rw [BitVec.add_assoc]; rfl] at hbm
  have hsp := spentTo_le l bc (k := 5) (by decide)
  obtain ⟨τ', hτa, hτ'⟩ := H.budget
  refine ⟨⟨F, ⟨rest_none hG.mem.model hm, hnf⟩, r26.trans hG.mem.hd.alloc.1, hLa⟩, ?_, ?_, r10, hWt, ?_⟩
  · rw [show (BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset : Word) = 0#64 from rfl, BitVec.add_zero, hwr]
  · unfold ErrWordOk
    rw [show (BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0 : Word) = 8#64 from rfl]
    exact hwd
  · rw [hG.v140, ← hbp, ← hbm, r18]
    have hp : (own24 bL wb bp regsV ++ bm).Perm
        (bL ++ wb ++ (bm ++ eBuf (regsV .x23) (regsV .x18).toNat ++ bp)) :=
      List.perm_iff_count.2 fun a => by simp only [own24, List.count_append]; omega
    exact ⟨H.perm.trans (List.Perm.append_right _ hp), H.allocator, ⟨τ', hτa, by omega⟩⟩

/-- **`E66` with the stream exhausted at `memory_final`** (labels 2202 to 2207, from `N1`). -/
theorem e66x_mk {bL wb bp : List Hole} {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState}
    {liveV : List Hole} {regsV : Reg → Word} {mV : MachineState} {bm : List Hole} {mem : List E}
    {t1 : Model.TState} {regs' : Reg → Word}
    (h : N1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp w b ct pt tv tm liveV regsV mV bm mem t1)
    (hn1 : Model.TM.nextScalar.run t1 = none) (r2 : regs' .x2 = spOf R0)
    (r10 : regs' .x10 = (((((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64)
      (regs .x12)).setMem (spOf R0 + 0x2f8#64) (regs .x10)).setMem (R0 .x10) 18446744073709551615#64).setMem
      (R0 .x10 + 8#64) 2#64).getMem (spOf R0 + 0x150#64))
    (r18 : regs' .x18 = regs .x18) (r26 : regs' .x26 = regs .x26) :
    E66 env l t live0 R0 m0 τ0 live regs' (((((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem
      (spOf R0 + 0x2f0#64) (regs .x12)).setMem (spOf R0 + 0x2f8#64) (regs .x10)).setMem (R0 .x10)
      18446744073709551615#64).setMem (R0 .x10 + 8#64) 2#64) bc bL wb w := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := V.win.top_le
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have b120 : GenF.Layouts.ResultBusResult.byteSize = 120 := rfl
  have f300 := V.frame_toNat (R0 := R0) (c := 0x300) (by decide)
  have f2f0 := V.frame_toNat (R0 := R0) (c := 0x2f0) (by decide)
  have f2f8 := V.frame_toNat (R0 := R0) (c := 0x2f8) (by decide)
  have f150 := V.frame_toNat (R0 := R0) (c := 0x150) (by decide)
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have n8 : R0 .x10 ≠ R0 .x10 + 8#64 := Tactic.ne_of_toNat (by omega)
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hperm := h.heap.perm
  have F1 := V.fr_store (c := 0x2f8) (by decide) (regs .x10) (V.fr_store (c := 0x2f0) (by decide) (regs .x12)
    (V.fr_store (c := 0x300) (by decide) (regs .x11) h.fr h.fr.sp) h.fr.sp) h.fr.sp
  have H1 := V.heap_store (c := 0x2f8) (by decide) (regs .x10) (V.heap_store (c := 0x2f0) (by decide) (regs .x12)
    (V.heap_store (c := 0x300) (by decide) (regs .x11) h.heap))
  obtain ⟨h4, b4, f4⟩ := V.res_set (x := R0 .x10) (Nat.le_refl _) (by omega) 18446744073709551615#64 H1
  obtain ⟨h5, b5, f5⟩ := V.res_set (x := R0 .x10 + 8#64) (by omega) (by omega) 2#64 h4
  have F2 := V.frE_res (x := R0 .x10 + 8#64) (by omega) (by omega) 2#64
    (V.frE_res (Nat.le_refl _) (by omega) 18446744073709551615#64 F1.toFrE r2) r2
  have kf3 : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < (spOf R0).toNat + 0x2f0 →
      (((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64) (regs .x12)).setMem
        (spOf R0 + 0x2f8#64) (regs .x10)).getMem y = m.getMem y := fun y k1 k2 => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f0]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f300]; omega))]
  have kb3 : ∀ e ∈ own24 bL wb bp regsV ++ bm, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size →
      (((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64) (regs .x12)).setMem
        (spOf R0 + 0x2f8#64) (regs .x10)).getMem y = m.getMem y := fun e he y k1 k2 => by
    obtain ⟨-, c2, -⟩ := allocAt_block hA (hperm.symm.subset (List.mem_append_left _ he))
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f0]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f300]; omega))]
  have hwd : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < (spOf R0).toNat + 0x2f0 →
      (((((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64) (regs .x12)).setMem
        (spOf R0 + 0x2f8#64) (regs .x10)).setMem (R0 .x10) 18446744073709551615#64).setMem
        (R0 .x10 + 8#64) 2#64).getMem y = m.getMem y := fun y k1 k2 =>
    (f5 y k1 (by omega)).trans ((f4 y k1 (by omega)).trans (kf3 y k1 k2))
  have hbd : ∀ e ∈ own24 bL wb bp regsV ++ bm, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size →
      (((((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64) (regs .x12)).setMem
        (spOf R0 + 0x2f8#64) (regs .x10)).setMem (R0 .x10) 18446744073709551615#64).setMem
        (R0 .x10 + 8#64) 2#64).getMem y = m.getMem y := fun e he y k1 k2 =>
    (b5 e he y k1 k2).trans ((b4 e he y k1 k2).trans (kb3 e he y k1 k2))
  have hfw : ∀ c, 0x2f0 ≤ c → c + 8 ≤ 0x5d0 →
      (((((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64) (regs .x12)).setMem
        (spOf R0 + 0x2f8#64) (regs .x10)).setMem (R0 .x10) 18446744073709551615#64).setMem
        (R0 .x10 + 8#64) 2#64).getMem (spOf R0 + BitVec.ofNat 64 c) =
      (((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64) (regs .x12)).setMem
        (spOf R0 + 0x2f8#64) (regs .x10)).getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 h2 => by
    have := V.frame_toNat (R0 := R0) (c := c) (by omega)
    exact (f5 _ (by omega) (by omega)).trans (f4 _ (by omega) (by omega))
  have hG := V.gh_eq h.gh hwd fun e he => hbd e (List.mem_append_left _ he)
  have hM : MemAt R0 (((((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64)
      (regs .x12)).setMem (spOf R0 + 0x2f8#64) (regs .x10)).setMem (R0 .x10) 18446744073709551615#64).setMem
      (R0 .x10 + 8#64) 2#64) mem bm := by
    have g0 := (hfw 0x2f0 (by decide) (by decide)).trans (show (((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem
      (spOf R0 + 0x2f0#64) (regs .x12)).setMem (spOf R0 + 0x2f8#64) (regs .x10)).getMem
      (spOf R0 + BitVec.ofNat 64 0x2f0) = regs .x12 by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f0, f2f8]; omega)),
        MachineState.getMem_setMem_eq])
    refine ⟨EVecAtH.move h.res.1 (fun o ho => ?_) fun e he y k1 k2 => hbd e (List.mem_append_right _ he) y k1 k2,
      g0.trans (h.words.1.trans h.res.2)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] at ho
    rcases ho with rfl | rfl | rfl
    · simpa using g0.trans h.words.1
    · have g8 := (hfw 0x2f8 (by decide) (by decide)).trans (MachineState.getMem_setMem_eq (a := spOf R0 + 0x2f8#64))
      rw [show spOf R0 + 0x2f0#64 + BitVec.ofNat 64 8 = spOf R0 + BitVec.ofNat 64 0x2f8 by rw [BitVec.add_assoc]; rfl,
        g8, h.words.2.1, show spOf R0 + 0x3c0#64 + BitVec.ofNat 64 8 = spOf R0 + 0x3c8#64 by
          rw [BitVec.add_assoc]; rfl]
    · have g16 := (hfw 0x300 (by decide) (by decide)).trans (show (((m.setMem (spOf R0 + 0x300#64)
        (regs .x11)).setMem (spOf R0 + 0x2f0#64) (regs .x12)).setMem (spOf R0 + 0x2f8#64) (regs .x10)).getMem
        (spOf R0 + BitVec.ofNat 64 0x300) = regs .x11 by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f8, f300]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f0, f300]; omega)),
          MachineState.getMem_setMem_eq])
      rw [show spOf R0 + 0x2f0#64 + BitVec.ofNat 64 16 = spOf R0 + BitVec.ofNat 64 0x300 by
          rw [BitVec.add_assoc]; rfl, g16, h.words.2.2, show spOf R0 + 0x3c0#64 + BitVec.ofNat 64 16 =
          spOf R0 + 0x3d0#64 by rw [BitVec.add_assoc]; rfl]
  have hMm := h.gh.mem.model
  obtain ⟨hpl, -⟩ := mem_ptlen hMm
  have hlm : l.logMemory ≤ busDepth l := V.pre.2.2.2.2.2.2.1
  have hlb : l.logBytecode ≤ busDepth l := V.pre.2.2.2.2.2.2.2.1
  refine V.e66_of hG F2 hM h5 ?_ ?_ ?_ (r18.trans h.rg.x18) (r26.trans h.rg.x26) (rest_n1 h.model hn1)
    fun hF => tail_n1 (vbb_tail hMm hF) (mem_ground0 hMm) (by omega) (by omega) h.model hn1
  · rw [MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]; decide
  · rw [r10, hwd _ (by rw [f150]; omega) (by rw [f150]; omega), h.gh.ks 0x150 (by decide)]
    exact h.gh.mem.hd.alloc.2

end Vx

set_option linter.unusedTactic false in
set_option maxHeartbeats 750000 in -- one executor run: the stores and the exhausted stream's `Err` tail
/-- **Labels 2139 to 2155**, with the `Err` tail 2202 to 2207: from `N1`, to `N2` at 2156, or to `E66` at 2366. -/
theorem q2 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {bL wb bp : List Hole}
    {w : List E} {b ct : E} {pt tv : List E} {tm : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV : MachineState} {bm : List Hole} {mem : List E} {t1 : Model.TState}
    (h : N1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp w b ct pt tv tm liveV regsV mV bm mem t1)
    (hk : ∀ regs' m' v, N2 env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp w b ct pt tv tm liveV regsV mV bm mem
      t1 v → Run p i Q ret top rest m0 4312 regs' m')
    (hx : ∀ regs' m', E66 env l t live0 R0 m0 τ0 live regs' m' bc bL wb w → Run p i Q ret top rest m0 4732 regs' m') :
    Run p i Q ret top rest m0 4278 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hT := h.transcript
  have hn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have tw' : ∀ c : Nat, c + 8 ≤ 360 → inWindow (R0 .x12 + BitVec.ofNat 64 c) 8 = true := fun c hc => by
    have e' : (R0 .x12 + BitVec.ofNat 64 c).toNat = (R0 .x12).toNat + c := toNat_add_ofNat (by omega)
    exact V.ta_win (by rw [e']; omega) (by rw [e']; simp only [GenF.Layouts.Transcript.byteSize]; omega)
  have w328 := tw' 328 (by decide)
  have w336 := tw' 336 (by decide)
  have w00 := V.ta_win (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  obtain ⟨p16, a16⟩ := V.proof_win h.fr.proof (c := 16) (by decide) (by decide)
  obtain ⟨p8, -⟩ := V.proof_win h.fr.proof (c := 8) (by decide) (by decide)
  have hnd : 0x5d0 + 0 ≤ need := V.need
  obtain ⟨g300, a300⟩ := hdr_win V (c := 0x300) hnd hw (by decide) (by decide)
  obtain ⟨g2f0, a2f0⟩ := hdr_win V (c := 0x2f0) hnd hw (by decide) (by decide)
  obtain ⟨g2f8, a2f8⟩ := hdr_win V (c := 0x2f8) hnd hw (by decide) (by decide)
  obtain ⟨g150, a150⟩ := hdr_win V (c := 0x150) hnd hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g300 a300 g2f0 a2f0 g2f8 a2f8 g150 a150
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have w0 := V.res_win (x := R0 .x10) (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w8 := V.res_win (x := R0 .x10 + 8#64) (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have hal : (R0 .x10).toNat % 8 = 0 := V.pre.2.1.2.2.2.2.2.1
  have hal8 : (R0 .x10 + 8#64).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; omega
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = R0 .x12 ∧ regs .x25 = R0 .x10 :=
    ⟨h.fr.sp.trans V.sp_eq, h.x9, h.rg.x25.trans h.gh.mem.hd.res⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  generalize hsr : R0 .x10 = sr at hR
  rv_introT hR
  rv_symTH hp stop [4292, 4732] with [hL]
  all_goals subst hP hsr
  all_goals try first
    | with_reducible exact w328 | with_reducible exact w336 | with_reducible exact p16 | with_reducible exact p8
    | with_reducible exact w00 | with_reducible exact g300 | with_reducible exact a300
    | with_reducible exact g2f0 | with_reducible exact a2f0 | with_reducible exact g2f8
    | with_reducible exact a2f8 | with_reducible exact g150 | with_reducible exact a150
    | with_reducible exact w0 | with_reducible exact w8 | with_reducible exact hal | with_reducible exact hal8
    | exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt w0 (by decide)
    | exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
  rotate_left
  · -- label 2146: the element's read and the cursor's store
    have f300 := V.frame_toNat (R0 := R0) (c := 0x300) (by decide)
    have f2f0 := V.frame_toNat (R0 := R0) (c := 0x2f0) (by decide)
    have f2f8 := V.frame_toNat (R0 := R0) (c := 0x2f8) (by decide)
    have e300 : top + 18446744073709550896#64 = spOf R0 + 0x300#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    have e2f0 : top + 18446744073709550880#64 = spOf R0 + 0x2f0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    have e2f8 : top + 18446744073709550888#64 = spOf R0 + 0x2f8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    simp only [e300, e2f0, e2f8] at hc ⊢
    have hwt := hw.top_le
    have kf : ∀ x : Word, x.toNat < (spOf R0).toNat ∨ (spOf R0).toNat + 0x5d0 ≤ x.toNat →
        (((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64) (regs .x12)).setMem
          (spOf R0 + 0x2f8#64) (regs .x10)).getMem x = m.getMem x := fun x hx => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f8]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f2f0]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f300]; omega))]
    have k1 : ∀ x : Word, x.toNat < (spOf R0).toNat ∨ (spOf R0).toNat + 0x5d0 ≤ x.toNat →
        (m.setMem (spOf R0 + 0x300#64) (regs .x11)).getMem x = m.getMem x := fun x hx =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f300]; omega))
    have e336 : (R0 .x12 + 336#64).toNat = (R0 .x12).toNat + 336 := toNat_add_ofNat (by omega)
    have o336 := V.ta_off (x := R0 .x12 + 336#64) (by omega)
      (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
    have o0 := V.ta_off (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
    have o16 := V.proof_off h.fr.proof (c := 16) (by decide)
    have o8 := V.proof_off h.fr.proof (c := 8) (by decide)
    rw [k1 _ (by omega), k1 _ o16] at hc ⊢
    obtain ⟨v, hv, hE, hp8, hpb, hpt, hv0, hv1⟩ := TranscriptStep.elem hT hc
    have htop : env.alloc.top = 0x78000000 := by rw [V.hae]; rfl
    have hbot : env.alloc.bottom = 0x20000000 := by rw [V.hae]; rfl
    have hsl' := hw.stackLimit_ge
    have hlt := (List.getElem?_eq_some_iff.1 hv).1
    have hE8 : (m.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4 +
        8#64).toNat = (m.getMem (m.getMem (R0 .x12 + 328#64) + 8#64)).toNat + 16 * t1.streamOffset + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), hE]
    have k8 := kf (m.getMem (R0 .x12 + 328#64) + 8#64) o8
    have kE := kf _ (.inl (by rw [hE]; omega))
    have kE8 := kf _ (.inl (by rw [hE8]; omega))
    have k0 := kf (R0 .x12) (by omega)
    have hc1 : (((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64) (regs .x12)).setMem
        (spOf R0 + 0x2f8#64) (regs .x10)).code = m.code := by simp only [MachineState.code_setMem]
    generalize hM1 : (((m.setMem (spOf R0 + 0x300#64) (regs .x11)).setMem (spOf R0 + 0x2f0#64) (regs .x12)).setMem
      (spOf R0 + 0x2f8#64) (regs .x10)) = M1 at kf k8 kE kE8 k0 hc1 ⊢
    have we : inWindow (M1.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4) 8 :=
      by rw [k8, inWindow_iff, hE]; omega
    have ae : (M1.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4).toNat % 8 = 0 :=
      by rw [k8, hE]; omega
    have we8 : inWindow (M1.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4 +
      8#64) 8 := by rw [k8, inWindow_iff, hE8]; omega
    have ae8 : (M1.getMem (m.getMem (R0 .x12 + 328#64) + 8#64) + m.getMem (R0 .x12 + 336#64) <<< 4 +
      8#64).toNat % 8 = 0 := by rw [k8, hE8]; omega
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_symTH hp stop [4312, 7098] with [hL]
    all_goals try first
      | with_reducible exact p8 | with_reducible exact w00 | with_reducible exact we | with_reducible exact we8
      | with_reducible exact w336 | with_reducible exact ae | with_reducible exact ae8
      | with_reducible exact (hw.after hc1).noCodeAt w336 (by decide)
    all_goals subst hP
    · subst hM1
      refine hk _ _ v (V.n2_mk h hv ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ⟨Tactic.rf_get_x18 ..,
        Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x24 ..,
        (Tactic.rf_get_x25 ..).trans (h.rg.x25.trans h.gh.mem.hd.res).symm, Tactic.rf_get_x26 ..,
        Tactic.rf_get_x27 ..⟩ (Tactic.rf_get_x9 ..) ((Tactic.rf_get_x23 ..).trans (by rw [k8]; exact kE.trans hv0))
        ((Tactic.rf_get_x8 ..).trans (by rw [k8]; exact kE8.trans hv1))) ?_
      simp only [MachineState.code_setMem]
      exact hcd
    · exfalso
      have hg : Ground0 t1 := nextScalars_ground0 (mem_ground0 h.gh.mem.model) h.model
      rw [k0] at hc
      exact hc ((TranscriptStep.ground_word (TranscriptStep.sponge0 hT)).elim (fun h => h.2)
        fun h => absurd hg h.1)
  · have f300 := V.frame_toNat (R0 := R0) (c := 0x300) (by decide)
    have e300 : top + 18446744073709550896#64 = spOf R0 + 0x300#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    have e2f0 : top + 18446744073709550880#64 = spOf R0 + 0x2f0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    have e2f8 : top + 18446744073709550888#64 = spOf R0 + 0x2f8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    simp only [e300, e2f0, e2f8, e150] at hc ⊢
    have hwt := hw.top_le
    have k1 : ∀ x : Word, x.toNat < (spOf R0).toNat ∨ (spOf R0).toNat + 0x5d0 ≤ x.toNat →
        (m.setMem (spOf R0 + 0x300#64) (regs .x11)).getMem x = m.getMem x := fun x hx =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f300]; omega))
    have e336 : (R0 .x12 + 336#64).toNat = (R0 .x12).toNat + 336 := toNat_add_ofNat (by omega)
    have o336 := V.ta_off (x := R0 .x12 + 336#64) (by omega)
      (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
    rw [k1 (R0 .x12 + 336#64) (by omega),
      k1 (m.getMem (R0 .x12 + 328#64) + 16#64) (V.proof_off h.fr.proof (c := 16) (by decide))] at hc
    exact hx _ _ (V.e66x_mk h (TranscriptStep.nextScalar_exhausted hT hc)
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x26 ..)) (by simp only [MachineState.code_setMem]; exact hcd)

end Rv64mc.ProofF.Bus.VerifyBusBalance
