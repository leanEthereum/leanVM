/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfShareK

  **The block loop's shared state across a heap call** (wave B2, parts B33 and B34): `Core`'s pieces that a call
  under `ContractTH` keeps (`add_scaled` at 3003 and 3015), from its writes as a step's over the blocks in use it
  neither owns nor writes its `Out` into (`call_frame`), and the frame words of `wr ⊆ Wb`. The pieces that the call
  changes (the forms it writes into, the live set, the allocator, the top) are the caller's.

  ## Main results

  * `loopAt_keepA`: `loopAt_keep` with the allocator over a larger live set
  * `loopOwn_nil`: the loop's own blocks but the forms'
  * `CoreK`, `Vx.core_call`: `Core`'s frame, words, records, layouts, `Rest`, totals, transcript and own blocks, kept
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfPad
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Base

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Bf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

section

variable {R0 : Reg → Word} {lv : List Hole} {wr : Nat → Prop} {m M' : MachineState}

/-- **The block loop's words**, kept by a memory agreeing off `Wb` on the blocks `lv` among those in use `lvA`. -/
theorem loopAt_keepA {env : EnvH} {l : Model.LayoutRust} {m0 : MachineState} {k n : Nat} {S : SideVals}
    {sw : List E} {sb : E} {g : Rv64mc.Heap.Llff.LHeap} {lvA : List Hole} (h : LoopAt env R0 m0 m l k n S sw sb)
    (hA : AllocAt env.alloc m g lvA) (hsub : ∀ b ∈ lv, b ∈ lvA)
    (ag : Agr R0 lv wr m M') (hw : ∀ c, wr c → Wb c) (hk : k < 3)
    (hf : ∀ x ∈ eBuf (m.getMem (spOf R0 + 0xf8#64)) (m.getMem (spOf R0 + 0x4d8#64)).toNat, x ∈ lv)
    (ht : ∀ x ∈ eBuf (m.getMem (spOf R0 + 0x178#64)) (m.getMem (spOf R0 + 0x4f0#64)).toNat, x ∈ lv)
    (hsw : EsAt M' (m.getMem (spOf R0 + 0x118#64) - 8#64) sw) : LoopAt env R0 m0 M' l k n S sw sb := by
  have hw' : ∀ c, wr c → Wk c := fun c h => (hw c h).wk
  have w : ∀ c, c < 0x5d0 → ¬ Wb c → M'.getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 h2 => ag.word h1 fun h => h2 (hw c h)
  have r0 : M'.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k)) =
      m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k)) := w _ (by omega) (by unfold Wb; omega)
  have r8 : M'.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) =
      m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofNat_add2]; exact w _ (by omega) (by unfold Wb; omega)
  obtain ⟨⟨f1, f2⟩, ⟨t1, t2⟩, fc, tc, kn, sbt, ⟨sl1, sl2⟩, ⟨s1, -⟩, ⟨w1, w2, w3, w4, w5, w6⟩, ⟨p1, p2⟩, se⟩ := h
  have e118 := w 0x118 (by decide) (by decide)
  refine ⟨⟨(w 0xe8 (by decide) (by decide)).trans f1, f2.imp_right fun he => ?_⟩,
    ⟨(w 0xc8 (by decide) (by decide)).trans t1, t2.imp_right fun he => ?_⟩, ?_, ?_, ?_, ?_, ⟨fun hk2 => ?_,
      fun hk2 => ?_⟩, ⟨(w 0x120 (by decide) (by decide)).trans s1, ?_⟩, ⟨(w 0x148 (by decide) (by decide)).trans w1,
      (w 0x138 (by decide) (by decide)).trans w2, ?_, (w 0x160 (by decide) (by decide)).trans w4,
      (w 0x168 (by decide) (by decide)).trans w5, (w 0x170 (by decide) (by decide)).trans w6⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [w 0xf8 (by decide) (by decide)]; exact esAt_blk hA (fun x hx => hsub x (hf x hx)) fc he (ag.blk hf)
  · rw [w 0x178 (by decide) (by decide)]; exact esAt_blk hA (fun x hx => hsub x (ht x hx)) tc he (ag.blk ht)
  · rw [w 0x4d8 (by decide) (by decide)]; exact fc
  · rw [w 0x4f0 (by decide) (by decide)]; exact tc
  · rw [w 0x108 (by decide) (by decide), w 0x100 (by decide) (by decide)]; exact kn
  · rw [w 0x4c8 (by decide) (by decide), w 0x4d0 (by decide) (by decide)]; exact sbt
  · rw [e118, w 0x2c8 (by decide) (by decide)]; exact sl1 hk2
  · rw [e118]; exact sl2 hk2
  · rw [e118]; exact hsw
  · rw [w 0x158 (by decide) (by decide), w 0x3b0 (by decide) (by decide)]; exact w3
  · rw [w 0xd8 (by decide) (by decide), r8]; exact p1
  · rw [w 0xe0 (by decide) (by decide), r0]; exact p2
  · rw [w 0x110 (by decide) (by decide), w 0x120 (by decide) (by decide)]; exact se

end

/-- **The loop's own blocks but the forms'** hold none of the forms' blocks, the loop's own blocks without repeats. -/
theorem loopOwn_nil {bL wb bp bm bk bb bfm bt : List Hole} {bfs : List (List Hole)} {k : Nat} {R0 : Reg → Word}
    {m : MachineState} (hnd : (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m).Nodup) {x : Hole}
    (hx : x ∈ loopOwn bL wb bp bm bk bb bfs [] bt k R0 m) :
    x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m ∧ x ∉ bfm := by
  have e : ∀ F : List Hole, loopOwn bL wb bp bm bk bb bfs F bt k R0 m =
      (bpOwn bL wb bp bm bk bb R0 m ++ bfs.flatten) ++ F ++ (bt ++
        (eBuf (m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64))
          (m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k))).toNat ++
        eBuf (m.getMem (spOf R0 + 0xf8#64)) (m.getMem (spOf R0 + 0x4d8#64)).toNat ++
        eBuf (m.getMem (spOf R0 + 0x178#64)) (m.getMem (spOf R0 + 0x4f0#64)).toNat ++
        eBuf (m.getMem (spOf R0 + 0xd0#64)) (m.getMem (spOf R0 + 0x508#64)).toNat)) := fun F => by
    simp only [loopOwn, sideOwn, List.append_assoc]
  have key : ∀ (A F C : List Hole), (A ++ F ++ C).Nodup → x ∈ A ++ C → x ∈ A ++ F ++ C ∧ x ∉ F := by
    intro A F C h hx
    refine ⟨?_, fun hb => ?_⟩
    · rcases List.mem_append.1 hx with h1 | h1
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h1
    · rcases List.mem_append.1 hx with h1 | h1
      · exact List.disjoint_of_nodup_append h.of_append_left h1 hb
      · exact List.disjoint_of_nodup_append h (List.mem_append_right _ hb) h1
  rw [e] at hnd ⊢
  rw [e, List.append_nil] at hx
  exact key _ _ _ hnd hx

section

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`Core`'s pieces a heap call keeps**: all but the forms, the blocks in use, the allocator and the top. -/
structure CoreK (env : EnvH) (l : Model.LayoutRust) (bs live0 : List Hole) (R0 : Reg → Word) (m0 : MachineState)
    (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb bp bm bk bb : List Hole)
    (bfs : List (List Hole)) (bt : List Hole) (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat)
    (ts : List E) (S : SideVals) : Prop where
  fr : Fr env live0 R0 m0 regs m
  sd : SideHd env R0 m0 regs m l
  loop : LoopAt env R0 m0 m l k (min S.tsel.length (sideBlocks l k).length) S
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2
  records : RecordsAt env l R0 m0 m V.mid.w V.mid.b fp0 fp1 (k + 1) bfs
  layouts : LayoutsAt l (spOf R0) m bL
  rest : Rest l R0 live m wb bp bm bk bb V
  totals : TotalsAt R0 m ts bt
  transcript : TranscriptAtH env m (R0 .x12) tb bs

/-- **`Core`'s pieces across a heap call**: a step's writes over the blocks `lv` it keeps, which hold the loop's own
blocks but the forms' (`bfm := []`) and the caller's, and frame words of `wr ⊆ Wb`, the blocks in use after the call
`live'` holding `lv`. The loop's own blocks read the same words. -/
theorem Vx.core_call (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt bfb : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {ts : List E} {S : SideVals} {fj : List (List Form)} {caps : List (List Nat)}
    {X : Nat} (h : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k ts S fj
      caps X)
    {lv live' : List Hole} {M' : MachineState} {wr : Nat → Prop} {sp' : Word} (hsp : sp'.toNat ≤ (spOf R0).toNat)
    (hf : FrameW (fun x => StepW env lv sp' x ∨ FSb R0 wr x) m M') (hw : ∀ c, wr c → Wb c)
    (hk3 : k < 3) (htv : B.mid.tv.length ≤ 3) (hsl : B.slot.length ≤ 4) (hlv : ∀ b ∈ lv, b ∈ live)
    (hown : ∀ x ∈ loopOwn bL wb bp bm bk bb bfs [] bt k R0 m, x ∈ lv) (h0 : ∀ b ∈ live0, b ∈ lv)
    (hlv' : ∀ b ∈ lv, b ∈ live')
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    CoreK env l bs live0 R0 m0 live' regs' M' bL wb bp bm bk bb bfs bt B tb fp0 fp1 k ts S ∧
      ∀ bfm', loopOwn bL wb bp bm bk bb bfs bfm' bt k R0 M' = loopOwn bL wb bp bm bk bb bfs bfm' bt k R0 m := by
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.budget
  have hW : ∀ c, wr c → Wk c := fun c hc => (hw c hc).wk
  have ag : Agr R0 lv wr m M' := Vx.blk_agr V hA hlv hsp hf
  have w : ∀ c, c < 0x5d0 → ¬ Wb c → M'.getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 h2 => ag.word h1 fun h => h2 (hw c h)
  have hS : ∀ x ∈ sideOwn bL wb bp bm bk bb bfs [] bt R0 m, x ∈ lv := fun x hx => hown x (sideOwn_sub_loopOwn x hx)
  have hP := sideOwn_parts (bL := bL) (wb := wb) (bp := bp) (bm := bm) (bk := bk) (bb := bb) (bfs := bfs) (bfm := [])
    (bt := bt) (R0 := R0) (m := m)
  have hB := loopOwn_bufs (bL := bL) (wb := wb) (bp := bp) (bm := bm) (bk := bk) (bb := bb) (bfs := bfs) (bfm := [])
    (bt := bt) (R0 := R0) (m := m) (k := k)
  have hfW : ∀ x, FSb R0 wr x → (spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568 :=
    fun x hx => by obtain ⟨c, -, hc, he⟩ := hx; exact ⟨by omega, by omega⟩
  have fr' := V.fr_keep h.fr hf (fun x hx => hx.elim .inl fun h => .inr (.inl (hfW x h))) h0 hsp r2
  have hst := V.static fr'.frame
  have hR := h.rest.keep hA htv hsl ag (fun c hc hwc => by
    have := hw c hwc; simp [restOffs] at hc; unfold Wb at this; omega) (fun b hb => hS b (hP.1 b hb))
  have hsw : EsAt M' (m.getMem (spOf R0 + 0x118#64) - 8#64) (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1 :=
    wts_keep hR.1 (fun h2 => (h.loop.sw_loc.1 h2).trans (w 0x2c8 (by decide) (by decide)).symm)
      (fun h2 => (h.loop.sw_loc.2 h2).2.2) hst hk3
  refine ⟨⟨fr', sd_keep h.sd ag hW r26 r27, loopAt_keepA h.loop hA hlv ag hw hk3 (fun x hx => hown x (hB.2.1 x hx))
    (fun x hx => hown x (hB.2.2.1 x hx)) hsw, recs_keep3 h.records ag hW (fun x hx => hS x (hP.2.2.1 x hx)) hR.1 hst,
    Vx.layouts_keep2 V h.layouts ag hW (fun x hx => hS x (hP.2.1 x hx)), Blk.rest_mono hR.1 hlv',
    TotalsAt.keep h.totals ag ⟨fun h => (by decide : ¬ Wb 0x390) (hw _ h), fun h => (by decide : ¬ Wb 0x398) (hw _ h),
      fun h => (by decide : ¬ Wb 0x3a0) (hw _ h)⟩ (fun x hx => hS x (hP.2.2.2.2 x hx)),
    B31.Vx.b31_tr V h.transcript h.fr.proof hA hlv hf (fun x hx => hx.elim .inl fun h => .inr (hfW x h)) h0 hsp⟩,
    fun bfm' => loopOwn_congr fun c hc => w c (by simp at hc; omega) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; unfold Wb; omega)⟩

end

end Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
