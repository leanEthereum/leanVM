/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartS

  **Part B26 of `verify_bus_balance`, its first run** (wave B2), labels 2293 to 2318: from `Cl`, `memory_index` and
  `bytecode_index` (`IndexMleC`, stored at `sp + 0x320` and `sp + 0x330`), then `bytecode_share = next_scalar()`
  (`NextScalarC`): to `Sh` at 2319, or its `Err` written into the slot and to `E60` at 2360.

  ## Main definitions

  * `Sh`: the state at label 2319, `bytecode_share` in `x12`, `x13`

  ## Main results

  * `Vx.agr_far`: what a callee's writes of the stack, the frame from `sp + 0x320` and the transcript keep
  * `Vx.pt_slice`: the point's prefix as a callee's slice
  * `Vx.cl_keep`, `Vx.err3`: `Cl` across writes of the frame, an `Err` written into the slot
  * `s1a`, `s1b`: labels 2293 to 2304
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartK
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BpKeep

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`Sh`, label 2319**: `memory_index` and `bytecode_index` at `sp + 0x320` and `sp + 0x330`, `bytecode_share`
in `x12`, `x13`, at `ts`; the transcript in `x20`, `Cl`'s other facts. -/
structure Sh (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm bk : List Hole) (M : Mid) (tf : Model.TState) (sh : E)
    (ts : Model.TState) : Prop where
  fr : Fr env live0 R0 m0 regs m
  k : Clk env l R0 m0 live m bL wb bp bm bk M (regs .x21) (regs .x22)
  res : regs .x25 = R0 .x10
  la : regs .x27 = R0 .x11
  alloc : regs .x26 = allocW env
  mf : regs .x23 = (Model.limbs M.mf).1
  point_ptr : regs .x8 = m.getMem (spOf R0 + 0x2e0#64)
  tr : regs .x20 = R0 .x12
  mi : (m.getMem (spOf R0 + 0x320#64), m.getMem (spOf R0 + 0x328#64)) = Model.limbs (M.mi l)
  bi : (m.getMem (spOf R0 + 0x330#64), m.getMem (spOf R0 + 0x338#64)) = Model.limbs (M.bi l)
  share : (regs .x12, regs .x13) = Model.limbs sh
  heap : HeapAt env live0 τ0 live m (clOwn bL wb bp bm bk R0 m) (spentTo l bc 10)
  transcript : TranscriptAtH env m (R0 .x12) ts bs
  model : (finRun l).run t = some (M, tf)
  step : Model.TM.nextScalar.run tf = some (sh, ts)

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The agreement and the heap across writes** of the stack below `sp`, of the frame from `sp + 0x320` or of the
transcript. -/
theorem agr_far {own : List Hole} {s : Nat} {M M' : MachineState} {W : Word → Prop}
    (H : HeapAt env live0 τ0 live M own s) (hf : FrameW W M M')
    (hW : ∀ x, W x → (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨
      ((spOf R0).toNat + 0x320 ≤ x.toNat ∧ x.toNat < top.toNat) ∨
      ((R0 .x12).toNat ≤ x.toNat ∧ x.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize)) :
    Agr R0 own ClW M M' ∧ HeapAt env live0 τ0 live M' own s := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := H.budget
  refine ⟨⟨fun c hc hn => hf _ fun hw => ?_, fun b hb y h1 h2 => hf _ fun hw => ?_⟩, V.heap_far H hf fun x hx => ?_⟩
  · have e := V.frame_toNat hc
    have hc' : c < 0x320 := by unfold ClW at hn; omega
    rcases hW _ hw with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩
    · omega
    · omega
    · have := V.ta_off h1 h2; omega
  · obtain ⟨-, c2, -⟩ := allocAt_block hA (H.perm.symm.subset (List.mem_append_left _ hb))
    simp only [Hole.stop] at h2
    rcases hW _ hw with ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨k1, k2⟩
    · omega
    · omega
    · exact off_own H.perm hA V.pre.2.1.2.2.1 k1 k2 b hb ⟨h1, h2⟩
  · rcases hW x hx with ⟨h1, -⟩ | ⟨h1, -⟩ | h3
    · exact .inl h1
    · exact .inl (by omega)
    · exact .inr h3

/-- **The point's first `n` as a callee's slice**, its buffer in use. -/
theorem pt_slice {bL wb bp bm bk : List Hole} {M : Mid} {pP cL : Word} {g : Rv64mc.Heap.Llff.LHeap}
    (hK : Clk env l R0 m0 live m bL wb bp bm bk M pP cL) (hA : AllocAt env.alloc m g live)
    (hb : ∀ b ∈ clOwn bL wb bp bm bk R0 m, b ∈ live) (hw : WindowsH env top m) {n : Nat} (hn : n ≤ M.pt.length)
    (sp : Word) :
    Contracts.ESliceH env sp (m.getMem (spOf R0 + 0x2e0#64)) (BitVec.ofNat 64 n) (M.pt.take n) m := by
  have hs := V.sp_toNat
  have hlim := V.lim
  obtain ⟨cap, ptr, -, hptr, -, hle', -, hbp, hE0⟩ := evec_point hK.kept.point.1
  have hx : m.getMem (spOf R0 + 0x2e0#64) = ptr := by
    rw [show spOf R0 + 0x2e0#64 = spOf R0 + 0x2d8#64 + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hptr
  have hB0 : BufLive live ptr M.pt.length cap := by
    rcases Nat.eq_zero_or_pos cap with h0 | h0
    · exact .inl ⟨h0, by omega⟩
    have hc0 : cap ≠ 0 := by omega
    have hmem : (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole) ∈ eBuf ptr cap := by simp [eBuf, vBuf, hc0]
    have hin : ∀ b ∈ eBuf ptr cap, b ∈ live := fun b hb' => hb b (by unfold clOwn; rw [hbp]; simp [hb'])
    exact .inr ⟨hin, hle', (allocAt_block hA (hin _ hmem)).2.2⟩
  rw [hx]
  exact (slice_buf hA hB0 (by simp) (esAt_take hE0 _) (by rw [List.length_take, Nat.min_eq_left hn])
    hw.heap_ge hw.heapEnd_le (s := spOf R0) (by omega) (sp := sp)).1

/-- **`Cl` across writes** of the stack below `sp` or of the frame from `sp + 0x320` below the saves, at registers
keeping the ones it names. -/
theorem cl_keep {bL wb bp bm bk : List Hole} {M : Mid} {tf : Model.TState} {M' : MachineState} {W : Word → Prop}
    {regs' : Reg → Word} (h : Cl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf)
    (hf : FrameW W m M')
    (hW : ∀ x, W x → (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨
      ((spOf R0).toNat + 0x320 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568))
    (r2 : regs' .x2 = spOf R0) (r8 : regs' .x8 = regs .x8) (r21 : regs' .x21 = regs .x21)
    (r22 : regs' .x22 = regs .x22) (r23 : regs' .x23 = regs .x23) (r24 : regs' .x24 = regs .x24)
    (r25 : regs' .x25 = regs .x25) (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    Cl env l t bs live0 R0 m0 τ0 live regs' M' bc bL wb bp bm bk M tf := by
  have hs := V.sp_toNat
  have hlim := V.lim
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  obtain ⟨hag, H'⟩ := V.agr_far h.heap hf fun x hx => by
    rcases hW x hx with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · exact .inr (.inl ⟨h1, by omega⟩)
  obtain ⟨K', ecl⟩ := V.clk_move h.clk hA hag fun b hb => h.heap.perm.symm.subset (List.mem_append_left _ hb)
  have k2e0 : M'.getMem (spOf R0 + 0x2e0#64) = m.getMem (spOf R0 + 0x2e0#64) :=
    hag.word (c := 0x2e0) (by decide) (by unfold ClW; decide)
  have hW' : ∀ x, W x → StepW env live (spOf R0) x ∨
      ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) := fun x hx => by
    rcases hW x hx with h1 | ⟨h1, h2⟩
    · exact .inl (.inl h1)
    · exact .inr ⟨by omega, h2⟩
  rw [← r21, ← r22] at K'
  exact ⟨V.fr_keep h.fr hf (fun x hx => (hW' x hx).elim .inl fun h' => .inr (.inl h')) hl0 (Nat.le_refl _) r2,
    ⟨K'.ta, r25.trans h.hd.res, r27.trans h.hd.la, ⟨r26.trans h.hd.alloc.1, K'.alloc8⟩, K'.lm, K'.lb, K'.beta⟩,
    K'.kept, K'.memory, K'.claims, ⟨Prod.ext (r23.trans (congrArg Prod.fst h.fin.mf)) K'.mf, K'.bf⟩,
    r8.trans (h.point_ptr.trans k2e0.symm), r24.trans h.lb, K'.blocks, K'.values_len, K'.layouts,
    by rw [ecl]; exact H', V.tr_keep h.transcript h.fr.proof hA hf hW' hl0 (Nat.le_refl _), h.model, h.pt_mem,
    h.pt_bc, h.mem_len⟩

/-- **An `Err` written into the slot** (its tag, a discriminant `v1` and a word `v2`): the heap, `FrE`, the frame's
words and the blocks `own` kept. -/
theorem err3 {own : List Hole} {s : Nat} {M : MachineState} {regs' : Reg → Word}
    (H : HeapAt env live0 τ0 live M own s) (F : FrE env live0 R0 m0 regs M) (r2 : regs' .x2 = spOf R0)
    {v1 v2 : Word} (hv : v1.toNat < errVariants) :
    HeapAt env live0 τ0 live (((M.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64) v1).setMem
      (R0 .x10 + 16#64) v2) own s ∧
    Agr R0 own (fun _ => False) M (((M.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64) v1).setMem
      (R0 .x10 + 16#64) v2) ∧
    FrE env live0 R0 m0 regs' (((M.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64) v1).setMem
      (R0 .x10 + 16#64) v2) ∧
    (((M.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64) v1).setMem (R0 .x10 + 16#64) v2).getMem
      (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag ∧
    ErrWordOk (((M.setMem (R0 .x10) 18446744073709551615#64).setMem (R0 .x10 + 8#64) v1).setMem (R0 .x10 + 16#64) v2)
      (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0) := by
  have hs := V.sp_toNat
  have htop := top.isLt
  have hwt := V.win.top_le
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have n8 : R0 .x10 ≠ R0 .x10 + 8#64 := Tactic.ne_of_toNat (by omega)
  have n16 : R0 .x10 ≠ R0 .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
  have n816 : R0 .x10 + 8#64 ≠ R0 .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
  obtain ⟨h1, b1, f1⟩ := V.res_set (x := R0 .x10) (Nat.le_refl _)
    (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega) 18446744073709551615#64 H
  obtain ⟨h2, b2, f2⟩ := V.res_set (x := R0 .x10 + 8#64) (by omega)
    (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega) v1 h1
  obtain ⟨h3, b3, f3⟩ := V.res_set (x := R0 .x10 + 16#64) (by omega)
    (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega) v2 h2
  refine ⟨h3, ⟨fun c hc _ => ?_, fun b hb y k1 k2 => ((b3 b hb y k1 k2).trans (b2 b hb y k1 k2)).trans
    (b1 b hb y k1 k2)⟩, V.frE_res (by omega) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega) _
      (V.frE_res (by omega) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega) _
        (V.frE_res (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega) _ F r2) r2) r2,
    ?_, ?_⟩
  · have e := V.frame_toNat (R0 := R0) hc
    exact ((f3 _ (by omega) (by omega)).trans (f2 _ (by omega) (by omega))).trans (f1 _ (by omega) (by omega))
  · rw [show (BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset : Word) = 0#64 from rfl, BitVec.add_zero,
      MachineState.getMem_setMem_ne n16, MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_eq]
  · unfold ErrWordOk
    rw [show (BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0 : Word) = 8#64 from rfl,
      MachineState.getMem_setMem_ne n816, MachineState.getMem_setMem_eq]
    exact hv

end Vx

/-- **Label 2299**: `Cl`, `memory_index` at `sp + 0x320`. -/
structure I1 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm bk : List Hole) (M : Mid) (tf : Model.TState) : Prop where
  cl : Cl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf
  mi : (m.getMem (spOf R0 + 0x320#64), m.getMem (spOf R0 + 0x328#64)) = Model.limbs (M.mi l)

set_option linter.unusedTactic false in
set_option maxRecDepth 8000 in
/-- **Labels 2293 to 2298**: from `Cl`, `memory_index` into `sp + 0x320`; to `I1` at 2299. -/
theorem s1a (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nI : Nat}
    (hI : Contracts.IndexMleC env p L.indexMle.idx nI) (hnI : 0x5d0 + nI ≤ need)
    {bL wb bp bm bk : List Hole} {M : Mid} {tf : Model.TState}
    (h : Cl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf)
    (hk : ∀ regs' m', I1 env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk M tf →
      Run p i Q ret top rest m0 4598 regs' m') :
    Run p i Q ret top rest m0 4586 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hs := V.sp_toNat
  have hlim := V.lim
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hown : ∀ b ∈ clOwn bL wb bp bm bk R0 m, b ∈ live :=
    fun b hb => h.heap.perm.symm.subset (List.mem_append_left _ hb)
  have hlm : l.logMemory ≤ M.pt.length := by have := h.pt_mem; omega
  have S1 := V.pt_slice h.clk hA hown hw hlm (top + 18446744073709550128#64)
  have hnd : 0x5d0 + 0 ≤ need := V.need
  obtain ⟨g130, a130⟩ := hdr_win V (c := 0x130) hnd hw (by decide) (by decide)
  obtain ⟨g320, a320⟩ := hdr_win V (c := 0x320) hnd hw (by decide) (by decide)
  obtain ⟨g328, a328⟩ := hdr_win V (c := 0x328) hnd hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g130 a130 g320 a320 g328 a328
  have e2e0 : top + 18446744073709550864#64 = spOf R0 + 0x2e0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e130 : top + 18446744073709550432#64 = spOf R0 + 0x130#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e320 : top + 18446744073709550928#64 = spOf R0 + 0x320#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e328 : top + 18446744073709550936#64 = spOf R0 + 0x328#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x8 = m.getMem (top + 18446744073709550864#64) :=
    ⟨h.fr.sp.trans V.sp_eq, h.point_ptr.trans (by rw [e2e0])⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4598] with [hL, hnI] using [hI (M.pt.take l.logMemory)]
  all_goals subst hP
  all_goals try first
    | with_reducible exact g130 | with_reducible exact a130 | with_reducible exact g320
    | with_reducible exact a320 | with_reducible exact g328 | with_reducible exact a328
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega
  · exact V.static h.fr.frame
  · rw [e130, h.hd.lm, List.length_take, Nat.min_eq_left hlm]
  · rw [e2e0]; exact S1.2.1.2
  · rw [e2e0]; exact S1.2.2
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.al; omega
  have t320 := V.frame_toNat (R0 := R0) (c := 0x320) (by decide)
  have t328 := V.frame_toNat (R0 := R0) (c := 0x328) (by decide)
  have n01 : spOf R0 + 0x320#64 ≠ spOf R0 + 0x328#64 := Tactic.ne_of_toNat (by
    rw [show (0x320#64 : Word) = BitVec.ofNat 64 0x320 from rfl,
        show (0x328#64 : Word) = BitVec.ofNat 64 0x328 from rfl,
      t320, t328]; omega)
  have hf1 : FrameW (fun x => (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨
      ((spOf R0).toNat + 0x320 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568)) m m1 := by
    rw [V.sp_eq]
    exact fun x hx => hret1_14 x fun hw => hx (hw.elim .inl False.elim)
  refine hk _ _ ⟨?_, ?_⟩ ?_
  · simp only [e320, e328]
    refine V.cl_keep h (FrameW.setMem (FrameW.setMem hf1 (.inr ?_)) (.inr ?_)) (fun x hx => hx)
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (by simp only [Tactic.rf_get_x8, hR_2])
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..)
    · rw [show (0x320#64 : Word) = BitVec.ofNat 64 0x320 from rfl, t320]; omega
    · rw [show (0x328#64 : Word) = BitVec.ofNat 64 0x328 from rfl, t328]; omega
  · simp only [e320, e328]
    rw [MachineState.getMem_setMem_ne n01, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
    rfl
  · simp only [MachineState.code_setMem]; exact hret1_18.trans hcd

/-- **Label 2305**: `I1`, `bytecode_index` at `sp + 0x330`. -/
structure I2 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm bk : List Hole) (M : Mid) (tf : Model.TState) : Prop where
  i1 : I1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf
  bi : (m.getMem (spOf R0 + 0x330#64), m.getMem (spOf R0 + 0x338#64)) = Model.limbs (M.bi l)

set_option linter.unusedTactic false in
set_option maxRecDepth 8000 in
/-- **Labels 2299 to 2304**: from `I1`, `bytecode_index` into `sp + 0x330`; to `I2` at 2305. -/
theorem s1b (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nI : Nat}
    (hI : Contracts.IndexMleC env p L.indexMle.idx nI) (hnI : 0x5d0 + nI ≤ need)
    {bL wb bp bm bk : List Hole} {M : Mid} {tf : Model.TState}
    (h : I1 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf)
    (hk : ∀ regs' m', I2 env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk M tf →
      Run p i Q ret top rest m0 4610 regs' m') :
    Run p i Q ret top rest m0 4598 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hs := V.sp_toNat
  have hlim := V.lim
  have C := h.cl
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := C.heap.budget
  have hown : ∀ b ∈ clOwn bL wb bp bm bk R0 m, b ∈ live :=
    fun b hb => C.heap.perm.symm.subset (List.mem_append_left _ hb)
  have hlb : l.logBytecode ≤ M.pt.length := by have := C.pt_bc; omega
  have S2 := V.pt_slice C.clk hA hown hw hlb (top + 18446744073709550128#64)
  have hnd : 0x5d0 + 0 ≤ need := V.need
  obtain ⟨g330, a330⟩ := hdr_win V (c := 0x330) hnd hw (by decide) (by decide)
  obtain ⟨g338, a338⟩ := hdr_win V (c := 0x338) hnd hw (by decide) (by decide)
  simp only [V.sp_eq, BitVec.add_assoc, BitVec.reduceAdd] at g330 a330 g338 a338
  have e2e0 : top + 18446744073709550864#64 = spOf R0 + 0x2e0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e330 : top + 18446744073709550944#64 = spOf R0 + 0x330#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e338 : top + 18446744073709550952#64 = spOf R0 + 0x338#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x8 = m.getMem (top + 18446744073709550864#64) ∧
      regs .x24 = BitVec.ofNat 64 l.logBytecode :=
    ⟨C.fr.sp.trans V.sp_eq, C.point_ptr.trans (by rw [e2e0]), C.lb⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4610] with [hL, hnI] using [hI (M.pt.take l.logBytecode)]
  all_goals subst hP
  all_goals try first
    | with_reducible exact g330 | with_reducible exact a330 | with_reducible exact g338
    | with_reducible exact a338
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega
  · exact V.static C.fr.frame
  · rw [List.length_take, Nat.min_eq_left hlb]
  · rw [e2e0]; exact S2.2.1.2
  · rw [e2e0]; exact S2.2.2
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.al; omega
  have t320 := V.frame_toNat (R0 := R0) (c := 0x320) (by decide)
  have t328 := V.frame_toNat (R0 := R0) (c := 0x328) (by decide)
  have t330 := V.frame_toNat (R0 := R0) (c := 0x330) (by decide)
  have t338 := V.frame_toNat (R0 := R0) (c := 0x338) (by decide)
  have n01 : spOf R0 + 0x330#64 ≠ spOf R0 + 0x338#64 := Tactic.ne_of_toNat (by
    rw [show (0x330#64 : Word) = BitVec.ofNat 64 0x330 from rfl,
        show (0x338#64 : Word) = BitVec.ofNat 64 0x338 from rfl,
      t330, t338]; omega)
  have hf1 : FrameW (fun x => (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨
      ((spOf R0).toNat + 0x330 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568)) m m1 := by
    rw [V.sp_eq]
    exact fun x hx => hret1_14 x fun hw => hx (hw.elim .inl False.elim)
  have hfS := FrameW.setMem (FrameW.setMem hf1 (a := spOf R0 + 0x330#64)
    (v := (Model.limbs (Model.indexMleRust (List.take l.logBytecode M.pt))).1) (.inr (by
      rw [show (0x330#64 : Word) = BitVec.ofNat 64 0x330 from rfl, t330]; omega)))
    (a := spOf R0 + 0x338#64) (v := (Model.limbs (Model.indexMleRust (List.take l.logBytecode M.pt))).2) (.inr (by
      rw [show (0x338#64 : Word) = BitVec.ofNat 64 0x338 from rfl, t338]; omega))
  have k : ∀ c, c = 0x320 ∨ c = 0x328 → ((m1.setMem (spOf R0 + 0x330#64)
      (Model.limbs (Model.indexMleRust (List.take l.logBytecode M.pt))).1).setMem (spOf R0 + 0x338#64)
      (Model.limbs (Model.indexMleRust (List.take l.logBytecode M.pt))).2).getMem
      (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := by
    rintro c hc
    have tc := V.frame_toNat (R0 := R0) (c := c) (by omega)
    exact hfS _ fun hw => by rcases hw with ⟨-, h2⟩ | ⟨h1, -⟩ <;> omega
  refine hk _ _ ⟨⟨?_, ?_⟩, ?_⟩ ?_
  · simp only [e330, e338]
    exact V.cl_keep C hfS (fun x hx => hx.elim .inl fun h' => .inr ⟨by omega, h'.2⟩)
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (by simp only [Tactic.rf_get_x8, hR_2])
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) ((Tactic.rf_get_x24 ..).trans hR_3.symm)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
  · simp only [e330, e338]
    rw [k 0x320 (.inl rfl), k 0x328 (.inr rfl)]
    exact h.mi
  · simp only [e330, e338]
    rw [MachineState.getMem_setMem_ne n01, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
    rfl
  · simp only [MachineState.code_setMem]; exact hret1_18.trans hcd

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.s1a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.s1a

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.s1b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.s1b

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.err3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.err3

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.cl_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.cl_keep
