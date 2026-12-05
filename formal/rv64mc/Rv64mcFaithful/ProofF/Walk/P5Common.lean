/-
  Rv64mcFaithful.ProofF.Walk.P5Common

  **What part P5 shares between its segments** (labels 432 to 586): the frame words `Hd` reads (`HdW`: the OOD
  sample, `table_rows`' pointer, the rate, the halves' capacity, the public input's words, `ALLOC + 8`, the root, the
  bus result and the layout), the frame slots P5 writes (`Out5`: the rest of the frame below the saves), and `Hd`
  kept by a run within `WS` over `Out5` (`Ok.hd_ws5`).

  ## Main definitions

  * `HdW`, `Out5`

  ## Main results

  * `Cut.Hd.keep5`, `Ok.hd_ws5`, `Out5.of`, `ws5_mw`, `ws5_stk`, `ws5_set`, `alloc_stk5`, `Ok.tr_sponge5`
-/

import Rv64mcFaithful.ProofF.Walk.P3Common
import Rv64mcFaithful.ProofF.Walk.P3Keep

namespace Rv64mc.ProofF.Walk.Cut

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
  LeanVM.Protocol.Compile
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK layout_move)
open Rv64mc.ProofF.Layout (InBlocks addN)

variable {M M' : MachineState} {R0 : Reg → Word} {env : EnvH} {bc : Model.BytecodeRust} {pi : List (BitVec 8)}
  {pf : Proof} {bbs pbs live0 : List Hole} {m0 : MachineState} {τ0 : Nat}

/-- **`Hd` kept** by a memory that agrees on the frame words `Hd` reads (`sp + 0x70` to `0xe8`, `0xf0`, the root
and the bus result from `0x260` to `0x2f8`, the layout from `0x4f0` to the saves) and on the blocks held. -/
theorem Hd.keep5 {regs regs' : Reg → Word} {v : V} {k : Bk}
    (h : Hd env bc pi pf bbs pbs live0 R0 m0 τ0 regs M v k)
    (hfr : Fr env bc pi pf bbs pbs live0 R0 m0 τ0 regs' M')
    (hr : regs' .x23 = regs .x23 ∧ regs' .x26 = regs .x26 ∧ regs' .x27 = regs .x27)
    (hsp : (spOf R0).toNat + 0x620 ≤ 2 ^ 64) (hal : (spOf R0).toNat % 8 = 0)
    (hbR : ∀ b ∈ k.bR, b.addr + b.size ≤ 2 ^ 64)
    (hK : ∀ y : Word, ((spOf R0).toNat + 0x70 ≤ y.toNat ∧ y.toNat < (spOf R0).toNat + 0xe8) ∨
      ((spOf R0).toNat + 0xf0 ≤ y.toNat ∧ y.toNat < (spOf R0).toNat + 0xf8) ∨
      ((spOf R0).toNat + 0x260 ≤ y.toNat ∧ y.toNat < (spOf R0).toNat + 0x2f8) ∨
      ((spOf R0).toNat + 0x4f0 ≤ y.toNat ∧ y.toNat < (spOf R0).toNat + 0x5b8) → M'.getMem y = M.getMem y)
    (hB : BK M M' k.toB) :
    Hd env bc pi pf bbs pbs live0 R0 m0 τ0 regs' M' v k := by
  obtain ⟨-, hslot, ha8, hann, hrows, hrate, hhc, hroot, hood, ⟨hbus, hbc⟩, hlay, hwd⟩ := h
  obtain ⟨r23, r26, r27⟩ := hr
  have kw : ∀ o, ((0x70 ≤ o ∧ o + 8 ≤ 0xe8) ∨ o = 0xf0 ∨ (0x260 ≤ o ∧ o + 8 ≤ 0x2f8) ∨
      (0x4f0 ≤ o ∧ o + 8 ≤ 0x5b8)) → M'.getMem (sl R0 o) = M.getMem (sl R0 o) :=
    fun o ho => hK _ (by rw [sl_toNat' hsp (by omega)]; omega)
  have wk : ∀ o n, ((0x260 ≤ o ∧ o + n ≤ 0x2f8) ∨ (0x4f0 ≤ o ∧ o + n ≤ 0x5b8)) → n % 8 = 0 →
      WK M M' (sl R0 o) (sl R0 o) n :=
    fun o n h1 h8 o' h3 h4 => by rw [sl, addN]; exact kw _ (by omega)
  have hBR : BK M M' k.bR := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toB, hb], hm⟩
  have hBL : BK M M' k.bL := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toB, hb], hm⟩
  have hBO : BK M M' k.bO := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toB, hb], hm⟩
  have hBB : BK M M' k.bB := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toB, hb], hm⟩
  refine ⟨hfr, r23.trans hslot, (kw 0xf0 (by omega)).trans ha8, by rw [r26, r27]; exact hann, ?_,
    (kw 0x90 (by omega)).trans hrate, (kw 0xa8 (by omega)).trans hhc, ?_,
    hood.keep (fun o ho => kw o (by simp at ho; omega)) hBO,
    ⟨busResult_move hbus (wk _ _ (by omega) (by omega)) hBB, (kw 0x280 (by omega)).trans hbc⟩,
    layout_move hlay (wk _ _ (by omega) (by omega)) hBL, ?_⟩
  · rw [kw 0x88 (by omega)]
    refine hrows.keep hBR ?_
    obtain ⟨-, hbuf, -⟩ := hrows
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
    · omega
    · have := hbR b (by rw [hbe]; exact List.mem_singleton_self _)
      have := le_alignSize 48
      omega
  · exact Rv64mc.Proof.Transcript.digest_keep hroot fun y h1 h2 => hK y (.inr (.inr (.inl (by
      rw [toNat_alignToDword, sl_toNat' hsp (by omega)] at h1
      rw [sl_toNat' hsp (by omega)] at h2
      omega))))
  · obtain ⟨w3, w2, w1, w0⟩ := hwd
    exact ⟨(kw 0xc8 (by omega)).trans w3, (kw 0xd0 (by omega)).trans w2, (kw 0xd8 (by omega)).trans w1,
      (kw 0xe0 (by omega)).trans w0⟩

end Rv64mc.ProofF.Walk.Cut

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The frame words `Hd` reads**, as offsets from `walk`'s `sp`. -/
def HdW (V : Ent) (y : Word) : Prop :=
  (V.sp.toNat + 0x70 ≤ y.toNat ∧ y.toNat < V.sp.toNat + 0xe8) ∨
    (V.sp.toNat + 0xf0 ≤ y.toNat ∧ y.toNat < V.sp.toNat + 0xf8) ∨
    (V.sp.toNat + 0x260 ≤ y.toNat ∧ y.toNat < V.sp.toNat + 0x2f8) ∨
    (V.sp.toNat + 0x4f0 ≤ y.toNat ∧ y.toNat < V.sp.toNat + 0x5b8)

/-- **The frame slots P5 may write**: the frame below the saves but the words `Hd` reads. -/
def Out5 (V : Ent) (a : Word) : Prop :=
  V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 ∧ ¬ HdW V a

/-- A frame range missing `Hd`'s words is in `Out5`. -/
theorem Out5.of {a : Word} {lo hi : Nat} (h1 : V.sp.toNat + lo ≤ a.toNat) (h2 : a.toNat < V.sp.toNat + hi)
    (hlh : hi ≤ 0x70 ∨ (0xe8 ≤ lo ∧ hi ≤ 0xf0) ∨ (0xf8 ≤ lo ∧ hi ≤ 0x260) ∨ (0x2f8 ≤ lo ∧ hi ≤ 0x4f0)) :
    Out5 V a := by
  unfold Out5 HdW; omega

/-- **`Hd` kept by a run within `WS` over `Out5`** from a cut holding `Hd`'s blocks: the frame, the registers it
names and the static data re-established. -/
theorem Ok.hd_ws5 (hO : Ok V L need) {lv own : List Hole} {j oc : Nat} {regs regs' : Reg → Word}
    {M M' : MachineState} {v : Cut.V} {k : Cut.Bk}
    (h : Cut.Hd V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ regs M v k)
    (hheap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hown : ∀ b ∈ k.toB, b ∈ own)
    (hf : FrameW (WS V lv (Out5 V)) M M') (h2 : regs' .x2 = V.sp) (hst : V.env.Static M')
    (hcd : M'.code = M.code)
    (hr : regs' .x23 = regs .x23 ∧ regs' .x26 = regs .x26 ∧ regs' .x27 = regs .x27) :
    Cut.Hd V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ regs' M' v k := by
  have hfrn := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have hfr' := hO.fr_ws (fun a ha => ⟨ha.1, ha.2.1⟩) h.fr hf (heapAt_sub hheap) h2 hst hcd
  have hsp : (Cut.spOf V.R0).toNat + 0x620 ≤ 2 ^ 64 := by rw [hO.sp_eq]; omega
  have hal8 : (Cut.spOf V.R0).toNat % 8 = 0 := by rw [hO.sp_eq]; omega
  refine h.keep5 hfr' hr hsp hal8 (fun b hb => heapAt_bnd hheap b (hown b (by simp [Cut.Bk.toB, hb]))) ?_ ?_
  · intro y hy
    rw [hO.sp_eq] at hy
    exact hf y (hO.mw_frame (by omega) fun ho => ho.2.2 hy)
  · intro y ⟨b, hb, hm⟩
    exact hf y (hO.mw_blk hheap (fun a ha => ha.1) ⟨b, hown b hb, hm⟩)

/-- **A heap-using call inside P5's write set**: entered at or below `sp`, its `out` in `Out5`, the blocks it protects
including the cut's. -/
theorem ws5_mw {lv lv' : List Hole} {sp' : Word} {out : Word → Prop} {M M1 M2 : MachineState}
    (h : FrameW (WS V lv (Out5 V)) M M1)
    (h2 : FrameW (MayWriteH V.env.stackLimit V.env.alloc lv' [] sp' out) M1 M2) (hsp : sp'.toNat ≤ V.sp.toNat)
    (hout : ∀ a, out a → Out5 V a) (hlv : ∀ b ∈ lv, b ∈ lv') : FrameW (WS V lv (Out5 V)) M M2 :=
  h.trans h2 fun a ha => by
    rcases ha with ha | ha | ha | ⟨h1, h2, h3⟩
    · exact .inl ⟨ha.1, by omega⟩
    · exact .inr (.inl (hout a ha))
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, hlv b hb, by simp, hm⟩⟩))

/-- **A stack-only call inside P5's write set**: its stack below `sp`, its `out` in `Out5`. -/
theorem ws5_stk {lv : List Hole} {sp' : Word} {out : Word → Prop} {M M1 M2 : MachineState}
    (h : FrameW (WS V lv (Out5 V)) M M1) (h2 : FrameW (StackW V.env sp' out) M1 M2)
    (hsp : sp'.toNat ≤ V.sp.toNat) (hout : ∀ a, out a → Out5 V a) : FrameW (WS V lv (Out5 V)) M M2 :=
  h.trans h2 fun a ha => by
    rcases ha with ha | ha
    · exact .inl ⟨ha.1, by omega⟩
    · exact .inr (.inl (hout a ha))

/-- **A store of P5 inside its write set.** -/
theorem ws5_set {lv : List Hole} {M M1 : MachineState} (h : FrameW (WS V lv (Out5 V)) M M1) {a : Word}
    (ha : Out5 V a) (w : Word) : FrameW (WS V lv (Out5 V)) M (M1.setMem a w) :=
  h.setMem (.inr (.inl ha))

/-- **The allocator kept** by writes at or above the stack's limit. -/
theorem alloc_stk5 {M M' : MachineState} {g : LHeap} {lv : List Hole} {W : Word → Prop}
    (hA : AllocAt V.env.alloc M g lv) (hf : FrameW W M M') (hW : ∀ a, W a → V.env.stackLimit.toNat ≤ a.toNat) :
    AllocAt V.env.alloc M' g lv := by
  have hly := V.env.layout
  have hst := V.env.stat_le_stack
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  exact allocAt_keep hA hf fun a ha => by have := hW a ha; omega

/-- **The transcript at a cut with its sponge replaced** by a write set in the stack below the entry's top that misses
the transcript's words past its sponge (`sp + 0x240` to `0x260`), the new sponge at `sp + 0xf8`. -/
theorem Ok.tr_sponge5 (hO : Ok V L need) {M M' : MachineState} {W : Word → Prop} {t : Model.TState}
    {s : Model.SpongeRust} (h : Cut.Tr V.env V.pbs V.R0 M t) (hf : FrameW W M M')
    (hW : ∀ a, W a → V.env.stackLimit.toNat ≤ a.toNat ∧
      (a.toNat < V.sp.toNat + 0x240 ∨ V.sp.toNat + 0x260 ≤ a.toNat) ∧ a.toNat < V.top.toNat)
    (hs : Spec.Transcript.SpongeAt M' (V.sp + 248#64) s) :
    Cut.Tr V.env V.pbs V.R0 M' { t with sponge := s } := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hpre := hO.fx.pre
  have hq13 := hpre.2.2.2.2.2.1
  rw [hO.fx.r0sp] at hq13
  unfold OnCallerStack at hq13
  have hblk : ∀ b ∈ V.pbs, InHeapB V.env b := fun b hb =>
    (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 b (List.mem_append_right _ hb)).2
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have e248 := hO.sl_toNat (o := 248) (by decide)
  obtain ⟨hat, hpa⟩ := h
  rw [etA] at hat hpa
  have keepw : ∀ k, 328 ≤ k → k + 8 ≤ 360 → M'.getMem (V.sp + 248#64 + BitVec.ofNat 64 k) =
      M.getMem (V.sp + 248#64 + BitVec.ofNat 64 k) := fun k h1 h2 => by
    rw [addK_addK]
    exact hf _ fun hw => by have := hW _ hw; rw [hO.sl_toNat (by omega)] at this; omega
  have hpa' : proofAddr M' (V.sp + 248#64) = V.R0 .x13 := by
    unfold proofAddr at hpa ⊢
    exact (keepw _ (by decide) (by decide)).trans hpa
  have hat' : TranscriptAtH V.env M' (V.sp + 248#64) { t with sponge := s, streamOffset := t.streamOffset } V.pbs :=
    hat.of_sponge (by simpa using hs) ((keepw _ (by decide) (by decide)).trans hat.streamOffset) hf
      (fun x h1 h2 hw => ?_) (fun x h1 h2 hw => ?_) (fun b hb x h1 h2 hw => ?_) hat.stream_le
  · exact ⟨etA ▸ hat', etA ▸ hpa'⟩
  · have := hW x hw; simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Transcript.proof] at h1 h2; omega
  · rw [hpa] at h1 h2; have := hW x hw; simp only [GenF.Layouts.Proof.byteSize] at h2 hq13; omega
  · have := hW x hw; have := hblk b hb; unfold InHeapB at this; omega

end Rv64mc.ProofF.Walk

/-- info: 'Rv64mc.ProofF.Walk.Ok.tr_sponge5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.tr_sponge5

/-- info: 'Rv64mc.ProofF.Walk.Cut.Hd.keep5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.Hd.keep5

/-- info: 'Rv64mc.ProofF.Walk.Out5.of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Out5.of

/-- info: 'Rv64mc.ProofF.Walk.Ok.hd_ws5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.hd_ws5

/-- info: 'Rv64mc.ProofF.Walk.ws5_mw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ws5_mw

/-- info: 'Rv64mc.ProofF.Walk.ws5_stk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ws5_stk

/-- info: 'Rv64mc.ProofF.Walk.ws5_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ws5_set

/-- info: 'Rv64mc.ProofF.Walk.alloc_stk5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.alloc_stk5
