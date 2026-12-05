/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartBase

  **What part B28 of `verify_bus_balance` carries between its runs** (wave B2), labels 2415 to 2668: from `Bp`, the
  bytecode checks write only the callees' slot at `sp + 0x3c0` (24 bytes) of the frame, so each state of the part is
  `Bp`'s at the part's entry (`Kb.h`, at `mC`) and a memory agreeing with it off that slot (`KW`) on the blocks `ag`.

  ## Main definitions

  * `KW`: the frame words the part writes
  * `Kb`: what every state of the part keeps

  ## Main results

  * `Vx.tr_keep_at`: the transcript across a run, the blocks' bounds from an allocator in any memory
  * `kb_init`, `Vx.kb_run`, `Kb.rg`: `Kb` at the entry, across a run, at other registers
  * `HeapAt.mono`: a heap within a budget is within a larger one
  * `kb_rest`: `Bp`'s rest at a `Kb` state
  * `Vx.kb_chkd`: `Chkd` from `Kb`, the checks passed or skipped
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideKeep
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinCall
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BpKeep
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartModel

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateFail)

/-- **The frame words part B28 writes**: the callees' slot at `sp + 0x3c0`. -/
abbrev KW (c : Nat) : Prop := 0x3c0 ≤ c ∧ c < 0x3d8

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **What every state of part B28 keeps**: `Bp` at the entry (`liveC`, `regsC`, `mC`), the frame, the memory agreeing
with `mC` off `KW` and on the blocks `ag`, the heap owning `own` within `spent`, the transcript, the callee-saved
registers `x21` to `x24`. -/
structure Kb (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (V : Bcv) (tb : Model.TState)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) (ag own : List Hole) (spent : Nat) : Prop where
  h : Bp env l t bs live0 R0 m0 τ0 liveC regsC mC bc bL wb bp bm bk bb V tb
  fr : Fr env live0 R0 m0 regs m
  agr : Agr R0 ag KW mC m
  heap : HeapAt env live0 τ0 live m own spent
  tr : TranscriptAtH env m (R0 .x12) tb bs
  x21 : regs .x21 = regsC .x21
  x22 : regs .x22 = regsC .x22
  x23 : regs .x23 = regsC .x23
  x24 : regs .x24 = regsC .x24

variable {env l t bs live0 R0 m0 τ0 live regs m}
variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bc : Model.BytecodeRust} {bl bbs : List Hole}

/-- **A heap within a budget is within a larger one.** -/
theorem HeapAt.mono {own : List Hole} {s s' : Nat} (h : HeapAt env live0 τ0 live m own s) (hs : s ≤ s') :
    HeapAt env live0 τ0 live m own s' := by
  obtain ⟨τ, hH, hτ⟩ := h.budget
  exact ⟨h.perm, h.allocator, τ, hH, by omega⟩

/-- **`Kb` at other registers** keeping `x2` and `x21` to `x24`. -/
theorem Kb.rg {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {ag own : List Hole} {spent : Nat}
    (G : Kb env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC ag own spent)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r21 : regs' .x21 = regs .x21) (r22 : regs' .x22 = regs .x22)
    (r23 : regs' .x23 = regs .x23) (r24 : regs' .x24 = regs .x24) :
    Kb env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb B tb liveC regsC mC ag own spent :=
  ⟨G.h, { G.fr with sp := r2 }, G.agr, G.heap, G.tr, r21.trans G.x21, r22.trans G.x22, r23.trans G.x23,
    r24.trans G.x24⟩

/-- **`Kb` at the entry**: `Bp` itself, over its blocks. -/
theorem kb_init {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState}
    (h : Bp env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb) :
    Kb env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb live regs m
      (bpOwn bL wb bp bm bk bb R0 m) (bpOwn bL wb bp bm bk bb R0 m) (spentTo l bc 12) :=
  ⟨h, h.fr, Agr.refl, h.heap, h.transcript, rfl, rfl, rfl, rfl⟩

/-- **`Bp`'s blocks are in use** at the entry. -/
theorem Bp.own {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState}
    (h : Bp env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb) :
    ∀ b ∈ bpOwn bL wb bp bm bk bb R0 m, b ∈ live :=
  fun _ hb => h.heap.perm.symm.subset (List.mem_append_left _ hb)

/-- **`Bp`'s blocks depend on memory only through four frame words.** -/
theorem bpOwn_congr {bL wb bp bm bk bb : List Hole} {M M' : MachineState} (h : ∀ c ∈ [0x140, 0xc0, 0xb8, 0xb0],
    M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M.getMem (spOf R0 + BitVec.ofNat 64 c)) :
    bpOwn bL wb bp bm bk bb R0 M' = bpOwn bL wb bp bm bk bb R0 M := by
  have h1 := h 0x140 (by simp)
  have h2 := h 0xc0 (by simp)
  have h3 := h 0xb8 (by simp)
  have h4 := h 0xb0 (by simp)
  unfold bpOwn clOwn vcapOf
  rw [h1, h2, h3, h4]

/-- **`bpOwn` from `restOwn`**: the layouts' blocks and the rest's. -/
theorem restOwn_bp {bL wb bp bm bk bb : List Hole} {M : MachineState} :
    ∀ b ∈ restOwn wb bp bm bk bb R0 M, b ∈ bpOwn bL wb bp bm bk bb R0 M := by
  intro b hb
  simp only [restOwn, List.mem_append] at hb
  simp only [bpOwn, clOwn, List.mem_append]
  rcases hb with (((((h | h) | h) | h) | h) | h) | h
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr h))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr h)))))
  · exact .inl (.inl (.inl (.inl (.inr h))))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h

/-- **`Rest` over a larger live set.** -/
theorem rest_mono {lv lv' : List Hole} {M : MachineState} {wb bp bm bk bb : List Hole} {B : Bcv}
    (h : Rest l R0 lv M wb bp bm bk bb B) (hs : ∀ b ∈ lv, b ∈ lv') : Rest l R0 lv' M wb bp bm bk bb B := by
  have bl : ∀ {p : Word} {n c : Nat}, BufLive lv p n c → BufLive lv' p n c := fun h =>
    h.imp id fun ⟨a, b, c⟩ => ⟨fun x hx => hs x (a x hx), b, c⟩
  obtain ⟨⟨hw, hp, hv1, hv2⟩, hm, ⟨hc1, hc2, hc3⟩, ⟨hs1, hs2, hs3⟩, hb, hvl⟩ := h
  exact ⟨⟨hw, hp, bl hv1, hv2⟩, hm, ⟨hc1, hc2, fun b hb => hs b (hc3 b hb)⟩, ⟨hs1, bl hs2, hs3⟩, hb, hvl⟩

/-- **`Bp`'s rest at a `Kb` state** agreeing with the entry on `Bp`'s blocks, which it owns. -/
theorem kb_rest {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {own : List Hole} {spent : Nat}
    (G : Kb env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC
      (bpOwn bL wb bp bm bk bb R0 mC) own spent)
    (hown : ∀ b ∈ bpOwn bL wb bp bm bk bb R0 mC, b ∈ own) : Rest l R0 live m wb bp bm bk bb B := by
  have h := G.h
  obtain ⟨τC, ⟨gC, hAC, -, -⟩, -⟩ := h.heap.budget
  obtain ⟨htv, hsl, -, -⟩ := bv_lens h.model
  exact rest_mono (Rest.keep ⟨h.kept, h.memory, h.claims, h.slot_point, h.bpoint, h.values_len⟩ hAC
    (by omega) (by omega) G.agr
    (fun c hc => by simp only [restOffs, List.mem_cons, List.not_mem_nil, or_false] at hc; omega)
    (fun b hb => restOwn_bp b hb)).1 fun b hb => G.heap.perm.symm.subset (List.mem_append_left _ (hown b hb))

/-- **What part B28's runs write**: a step's words below the function's `sp` (over `lv`), or the callees' slot. -/
def KS (env : EnvH) (lv : List Hole) (R0 : Reg → Word) (x : Word) : Prop :=
  StepW env lv (spOf R0) x ∨ ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3d8)

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The transcript across a run** whose writes are a step's over `lv` (holding the entry's blocks) or the frame's,
the blocks' bounds from an allocator over `lv` in any memory. -/
theorem tr_keep_at {lv : List Hole} {W : Word → Prop} {M M' Ma : MachineState} {g : Rv64mc.Heap.Llff.LHeap}
    {t' : Model.TState} (htr : TranscriptAtH env M (R0 .x12) t' bs)
    (hpa : proofAddr M (R0 .x12) = proofAddr m0 (R0 .x12)) (hA : AllocAt env.alloc Ma g lv) (hf : FrameW W M M')
    (hW : ∀ x, W x → StepW env lv (spOf R0) x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568))
    (hl : ∀ b ∈ live0, b ∈ lv) : TranscriptAtH env M' (R0 .x12) t' bs := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  refine htr.keep hf (fun x h1 h2 hw => ?_) (fun x h1 h2 hw => ?_) (fun b hb x h1 h2 hw => ?_)
  · rcases hW x hw with hs' | ⟨h3, h4⟩
    · exact V.notStep_ta hl (by omega) h1 h2 hs'
    · have := V.ta_off h1 h2; omega
  · have hal := htr.proof.aligned
    rw [hpa] at h1 h2 hal
    have ho := V.pre.2.1.2.2.2.1
    have hr := V.pre.2.1.2.1.2.2.1
    simp only [GenF.Layouts.Proof.byteSize] at h2 ho hr
    have hs2 : x.toNat < env.stackLimit.toNat ∨ top.toNat ≤ x.toNat := by
      rw [V.x2] at hr; unfold ReadOk at hr; omega
    rcases hW x hw with hs' | ⟨h3, h4⟩
    · exact notStep_off hA (sp := top) hs2 ho hl (by omega) (by omega) (by omega) hs'
    · omega
  · have hbl := hl b (V.pre.2.1.1 b hb)
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA hbl
    rcases hW x hw with (⟨h5, h6⟩ | h | h | ⟨-, -, hp⟩) | ⟨h3, h4⟩
    · omega
    · exact h
    · omega
    · exact hp ⟨b, hbl, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · omega

/-- **`Kb` across a run** whose writes are `KS`'s (a step's over the blocks in use `lv`, holding `ag` and the
entry's, the blocks' bounds from an allocator over `lv` in any memory), at the new heap `hH`. -/
theorem kb_run {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {ag own : List Hole} {spent : Nat}
    (G : Kb env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC ag own spent)
    {lv : List Hole} {g : Rv64mc.Heap.Llff.LHeap} {Ma : MachineState} (hA : AllocAt env.alloc Ma g lv)
    (hag : ∀ b ∈ ag, b ∈ lv) (h0 : ∀ b ∈ live0, b ∈ lv) {M' : MachineState} (hf : FrameW (KS env lv R0) m M')
    {live' : List Hole} {regs' : Reg → Word} {own' : List Hole} {spent' : Nat}
    (hH : HeapAt env live0 τ0 live' M' own' spent') (r2 : regs' .x2 = spOf R0) (r21 : regs' .x21 = regs .x21)
    (r22 : regs' .x22 = regs .x22) (r23 : regs' .x23 = regs .x23) (r24 : regs' .x24 = regs .x24) :
    Kb env l t bs live0 R0 m0 τ0 live' regs' M' bc bL wb bp bm bk bb B tb liveC regsC mC ag own' spent' := by
  have hs := V.sp_toNat
  have ht := V.win.top_le
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hW : ∀ x, KS env lv R0 x → StepW env lv (spOf R0) x ∨
      ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) := fun x hx => by
    rcases hx with hx | ⟨h1, h2⟩
    · exact .inl hx
    · exact .inr ⟨by omega, by omega⟩
  have ag' : Agr R0 ag KW m M' := by
    refine ⟨fun c hc hw => hf _ fun hx => ?_, fun b hb y h1 h2 => hf _ fun hx => ?_⟩
    · have e := frame_ofNat hs ht hc
      rcases hx with hx | ⟨h1, h2⟩
      · exact notStep_frame (by omega) (Nat.le_refl _) (by omega) hx
      · exact hw ⟨by omega, by omega⟩
    · obtain ⟨c1, c2, -⟩ := allocAt_block hA (hag b hb)
      simp only [Hole.stop] at h2
      rcases hx with hx | ⟨h3, h4⟩
      · exact notStep_block hA (hag b hb) h1 h2 hx
      · omega
  refine ⟨G.h, V.fr_keep G.fr hf (fun x hx => (hW x hx).imp_right .inl) h0 (Nat.le_refl _) r2,
    (G.agr.trans ag' fun b hb => hb).mono (fun c hc => hc.elim id id) (fun b hb => hb), hH,
    V.tr_keep_at G.tr G.fr.proof hA hf hW h0, r21.trans G.x21, r22.trans G.x22, r23.trans G.x23,
    r24.trans G.x24⟩

/-- **`Chkd` from `Kb`** where the checks passed or were skipped (`hm`, `he`), the part's blocks back to `Bp`'s
(`hag`, `hown`), within `Chkd`'s budget, `x26` the allocator. -/
theorem kb_chkd {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {spent : Nat}
    (G : Kb env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC
      (bpOwn bL wb bp bm bk bb R0 mC) (bpOwn bL wb bp bm bk bb R0 mC) spent)
    (hs : spent ≤ spentTo l bc 14) (hm : (chkdRun l bc).run t = some (B, tb))
    (he : ¬ (tb.checked = true ∧ EvaluateFail bc (B.bpoint l))) (r26 : regs .x26 = allocW env) :
    Chkd env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb := by
  have h := G.h
  have hs0 := V.sp_toNat
  have hwt := V.win.top_le
  have hlim := V.lim
  have nK : ∀ c, (c < 0x3c0 ∨ 0x3d8 ≤ c) → ¬ KW c := fun c hc hw => by unfold KW at hw; omega
  have w : ∀ c, c < 0x5d0 → (c < 0x3c0 ∨ 0x3d8 ≤ c) → m.getMem (spOf R0 + BitVec.ofNat 64 c) =
      mC.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc h' => G.agr.word hc (nK c h')
  have hRest := kb_rest G fun b hb => hb
  have eO : bpOwn bL wb bp bm bk bb R0 m = bpOwn bL wb bp bm bk bb R0 mC :=
    bpOwn_congr fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> exact w _ (by decide) (by decide)
  have hd := h.hd
  have hf := h.fin
  have hsh := h.share
  have hbl := h.blocks
  refine ⟨G.fr, ⟨?_, ?_, G.x21.trans hd.la, ⟨r26, ?_⟩, ?_, ?_, ?_⟩, hRest.kept, hRest.memory,
    hRest.claims, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, hRest.slot_point, hRest.bpoint,
    G.x24.trans (h.mf_lo.trans G.x23.symm), ?_, hRest.values_len,
    LayoutsAt.keep h.layouts (by omega) fun x hx => ?_, ?_, G.tr, hm, h.pt_mem, h.pt_bc, h.mem_len, he⟩
  · rw [w 0x160 (by decide) (by decide)]; exact hd.ta
  · rw [w 0x10 (by decide) (by decide)]; exact hd.res
  · rw [w 0x150 (by decide) (by decide)]; exact hd.alloc.2
  · rw [w 0x130 (by decide) (by decide)]; exact hd.lm
  · rw [w 0x128 (by decide) (by decide)]; exact hd.lb
  · rw [w 0xf8 (by decide) (by decide), w 0x100 (by decide) (by decide)]; exact hd.beta
  · rw [G.x23, w 0x1e8 (by decide) (by decide)]; exact hf.mf
  · rw [w 0x1f0 (by decide) (by decide), w 0x1f8 (by decide) (by decide)]; exact hf.bf
  · rw [w 0x320 (by decide) (by decide), w 0x328 (by decide) (by decide)]; exact hsh.mi
  · rw [w 0x330 (by decide) (by decide), w 0x338 (by decide) (by decide)]; exact hsh.bi
  · rw [w 0x340 (by decide) (by decide), w 0x348 (by decide) (by decide)]; exact hsh.share
  · rw [w 0x18 (by decide) (by decide), w 0x38 (by decide) (by decide), w 0x98 (by decide) (by decide),
      w 0x108 (by decide) (by decide), w 0x90 (by decide) (by decide), G.x22]
    exact hbl
  · rcases hx with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
    · have e : x = spOf R0 + BitVec.ofNat 64 (x.toNat - (spOf R0).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [frame_ofNat hs0 hwt (by omega)]; omega
      rw [e]; exact w _ (by omega) (by omega)
    · exact G.agr.2 b (by simp [bpOwn, clOwn, hb]) x h1 h2
  · rw [eO]; exact G.heap.mono hs

end Vx

end Rv64mc.ProofF.Bus.VerifyBusBalance
