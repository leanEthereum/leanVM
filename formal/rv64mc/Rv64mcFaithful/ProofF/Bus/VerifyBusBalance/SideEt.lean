/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideEt

  **Part B36's state** (wave B2), labels 3255 to 2929: after `Form::evaluate`, the block's form's blocks are freed
  one by one; the state between is `Bf.Core` over the blocks `X` still to free, with `EvCall`'s Model facts and the
  form's value not failing. `Vx.core_free` keeps `Core` across one free; `binv_of_core` and `bout_of_core` close
  the part at `BInv (j + 1)` and `BOut` once nothing is left to free.

  ## Main results

  * `ev_fail`: `Form::evaluate`'s failure on block `j` is the contract's panic
  * `Vx.core_free`: `Core` after one of its form's blocks is freed
  * `binv_of_core`, `bout_of_core`: the exits
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideFree
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfPad

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Bus.VerifyBusBalance.Bf (Core)
open Rv64mc.ProofF.Layout.FormEval (FormFail)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`Form::evaluate`'s failure on block `j` of side `k`** is the contract's panic: side `k` fails at that block
(`sideFail_iff`, the block among the first `|tables|`). -/
theorem ev_fail {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E}
    {S : SideVals} {j : Nat} {fj : List (List Form)} {pr : E} {b : BusBlock}
    (hm : BlocksModel l bc t B tb fp0 fp1 k fs ts S j fj pr) (hb : (sideBlocks l k)[j]? = some b)
    (hj : j < min S.tsel.length (sideBlocks l k).length)
    (hf : FormFail (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b.owner default).padding) :
    VerifyBusBalanceFail l bc t := by
  have hv : sideVals B.mid.pt (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.1 (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 = some S := hm.2.2.1
  obtain ⟨⟨hc, h0, h1, hs⟩, hk, -, -⟩ := hm
  rw [vbbFail_split hc h0 h1]
  refine .inr ⟨k, List.mem_range.2 hk, fs, ts, hs, ?_⟩
  rw [sideFail_iff]
  refine .inr (.inl ⟨b, ?_, .inr (.inr (.inr (.inr (.inr hf))))⟩)
  rw [sideArgs_blocks, ← (sideVals_lens hv).2]
  exact List.mem_of_getElem? (by rw [List.getElem?_take_of_lt (show j < S.tsel.length by omega)]; exact hb)

/-- **`Core` from `EvCall`**, over the form's blocks. -/
theorem core_of_ev {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt bfb : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat}
    {b : BusBlock} {fj : List (List Form)} {pr : E}
    (h : EvCall env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j b
      fj pr) :
    Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k ts S
      (blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1 (capsTo l k (j + 1))
      (blocksP k ((sideBlocks l k).take (j + 1) |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop (j + 1)) +
        alignSize (4 * GenF.Layouts.E.byteSize)) :=
  ⟨h.fr, h.sd, h.loop, h.records, h.layouts, h.rest, h.forms, h.totals, h.perm, h.allocator,
    h.budget.imp fun _ hτ => ⟨hτ.1, by omega⟩, h.transcript⟩

/-- **`loopAt_keep` with the agreement over fewer blocks** than the allocator's (a free's frame). -/
theorem loopAt_keep' {env : EnvH} {l : Model.LayoutRust} {m0 : MachineState} {k n : Nat} {S : SideVals}
    {sw : List E} {sb : E} {g : Rv64mc.Heap.Llff.LHeap} {lv lvA : List Hole} {wr : Nat → Prop} {M' : MachineState}
    (h : LoopAt env R0 m0 m l k n S sw sb) (hA : AllocAt env.alloc m g lvA) (ag : Agr R0 lv wr m M')
    (hw : ∀ c, wr c → Wb c) (hk : k < 3)
    (hfA : ∀ x ∈ eBuf (m.getMem (spOf R0 + 0xf8#64)) (m.getMem (spOf R0 + 0x4d8#64)).toNat, x ∈ lvA)
    (htA : ∀ x ∈ eBuf (m.getMem (spOf R0 + 0x178#64)) (m.getMem (spOf R0 + 0x4f0#64)).toNat, x ∈ lvA)
    (hf : ∀ x ∈ eBuf (m.getMem (spOf R0 + 0xf8#64)) (m.getMem (spOf R0 + 0x4d8#64)).toNat, x ∈ lv)
    (ht : ∀ x ∈ eBuf (m.getMem (spOf R0 + 0x178#64)) (m.getMem (spOf R0 + 0x4f0#64)).toNat, x ∈ lv)
    (hsw : EsAt M' (m.getMem (spOf R0 + 0x118#64) - 8#64) sw) : LoopAt env R0 m0 M' l k n S sw sb := by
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
  · rw [w 0xf8 (by decide) (by decide)]; exact esAt_blk hA hfA fc he (ag.blk hf)
  · rw [w 0x178 (by decide) (by decide)]; exact esAt_blk hA htA tc he (ag.blk ht)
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

/-- **`Core` after one of its form's blocks `b` is freed**: `deallocate`'s frame over the rest, then `used`
lowered; the top no higher. -/
theorem Vx.core_free (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt X : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {ts : List E} {S : SideVals} {fj : List (List Form)} {caps : List (List Nat)}
    {Xb : Nat} {b : Hole}
    (h : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt (b :: X) B tb fp0 fp1 k ts S fj
      caps Xb) {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ + Xb ≤ τ0 + spentTo l bc (18 + k)) {l' : HoleList} (hdl : g.list.deallocate b.addr b.size = some l')
    {M : MachineState} {A v : Word} (hf : FrameW (StepW env (live.erase b) (spOf R0)) m M) (hAd : A = allocW env)
    (hA' : AllocAtS env (M.setMem A v) ⟨l', g.used - b.size⟩ (live.erase b))
    (hk3 : k < 3) (htv : B.mid.tv.length ≤ 3) (hsl : B.slot.length ≤ 4) (hc1 : caps.length ≤ fj.length)
    (hc2 : ∀ i (hi : i < caps.length) (hi' : i < fj.length), caps[i].length ≤ fj[i].length)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    Core env l bs live0 R0 m0 τ0 (live.erase b) regs' (M.setMem A v) bc bL wb bp bm bk bb bfs bfm bt X B tb fp0 fp1 k
      ts S fj caps Xb := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hlim := V.lim
  have hst0 := env.stat_le_stack
  obtain ⟨i1, -⟩ := imgFacts V.hae
  have hfA : FrameW (StepW env (live.erase b) (spOf R0)) m (M.setMem A v) :=
    hf.setMem (by rw [hAd]; exact StepW.static (by simp [allocW, i1]) (by
      have : 0 < env.alloc.statSize := by
        have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
      simp [allocW, i1]; omega))
  have hf' : FrameW (fun x => StepW env (live.erase b) (spOf R0) x ∨ FSb R0 (fun _ => False) x) m (M.setMem A v) :=
    hfA.mono fun x hx => .inl hx
  have ag : Agr R0 (live.erase b) (fun _ => False) m (M.setMem A v) :=
    Vx.blk_agr V hA (fun _ hx => List.erase_subset hx) (Nat.le_refl _) hf'
  have w : ∀ c, c < 0x5d0 → (M.setMem A v).getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 => ag.word h1 id
  have hP0 : live.Perm (b :: (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m ++ X ++ live0)) :=
    h.perm.trans (by simpa only [List.append_assoc, List.cons_append] using
      (List.perm_middle (l₁ := loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m) (l₂ := X ++ live0) (a := b)))
  have hE : (live.erase b).Perm (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m ++ X ++ live0) := by
    simpa using hP0.erase b
  have hb : b ∈ live := hP0.symm.subset (List.mem_cons_self ..)
  have hown : ∀ x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m, x ∈ live.erase b := fun x hx =>
    hE.symm.subset (List.mem_append_left _ (List.mem_append_left _ hx))
  have hS : ∀ x ∈ sideOwn bL wb bp bm bk bb bfs bfm bt R0 m, x ∈ live.erase b :=
    fun x hx => hown x (sideOwn_sub_loopOwn x hx)
  have h0 : ∀ x ∈ live0, x ∈ live.erase b := fun x hx => hE.symm.subset (List.mem_append_right _ hx)
  have hP := sideOwn_parts (bL := bL) (wb := wb) (bp := bp) (bm := bm) (bk := bk) (bb := bb) (bfs := bfs) (bfm := bfm)
    (bt := bt) (R0 := R0) (m := m)
  have hB := loopOwn_bufs (bL := bL) (wb := wb) (bp := bp) (bm := bm) (bk := bk) (bb := bb) (bfs := bfs) (bfm := bfm)
    (bt := bt) (R0 := R0) (m := m) (k := k)
  have hW : ∀ c, (fun _ => False) c → Wk c := fun _ h => h.elim
  have hWb : ∀ c, (fun _ => False) c → Wb c := fun _ h => h.elim
  have fr' := V.fr_keep h.fr hf' (fun x hx => hx.elim .inl fun ⟨_, h, _⟩ => h.elim) h0 (Nat.le_refl _) r2
  have hst := V.static fr'.frame
  have hR := h.rest.keep hA htv hsl ag (fun _ _ h => h) (fun x hx => hS x (hP.1 x hx))
  have hsw : EsAt (M.setMem A v) (m.getMem (spOf R0 + 0x118#64) - 8#64)
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1 :=
    wts_keep hR.1 (fun h2 => (h.loop.sw_loc.1 h2).trans (w 0x2c8 (by decide)).symm)
      (fun h2 => (h.loop.sw_loc.2 h2).2.2) hst hk3
  have hpre : HeapPre env.alloc (live.erase b) [] τ (M.setMem A v) :=
    ⟨_, hA'.get, by simp, (free_hi hA.1 hb hdl).trans hτg⟩
  refine ⟨fr', sd_keep h.sd ag hW r26 r27, loopAt_keep' h.loop hA ag hWb hk3 (fun x hx => List.erase_subset (hown x
    (hB.2.1 x hx))) (fun x hx => List.erase_subset (hown x (hB.2.2.1 x hx))) (fun x hx => hown x (hB.2.1 x hx))
    (fun x hx => hown x (hB.2.2.1 x hx)) hsw, recs_keep3 h.records ag hW (fun x hx => hS x (hP.2.2.1 x hx)) hR.1 hst,
    Vx.layouts_keep2 V h.layouts ag hW (fun x hx => hS x (hP.2.1 x hx)), hR.1,
    forms_keep2 h.forms ag hW (fun x hx => hS x (hP.2.2.2.1 x hx)) hc1 hc2,
    TotalsAt.keep h.totals ag ⟨id, id, id⟩ (fun x hx => hS x (hP.2.2.2.2 x hx)), ?_, ⟨τ, hpre⟩, ⟨τ, hpre, hτ⟩,
    Vx.tr_keep' V h.transcript h.fr.proof hA hfA (fun x hx => .inl (stepW_sub h0 hx))
      (fun x hx => List.erase_subset (h0 x hx)) (Nat.le_refl _)⟩
  rw [loopOwn_congr (M' := M.setMem A v) (m := m) fun c hc => w c (by simp at hc; omega)]
  exact hE

/-- **The partial total after block `j`**: the block's selector times its padding weight times its form's value
plus one, added. -/
abbrev prNext (l : Model.LayoutRust) (B : Bcv) (fp0 fp1 : List E) (k : Nat) (S : SideVals) (j : Nat) (b : BusBlock)
    (pr : E) : E :=
  pr + S.tsel.getD j 0 * Model.paddingWeightRust (B.mid.pt.take b.logRows) (BitVec.ofNat 64 b.rows) *
    (Model.formEvaluateRust (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b.owner default).padding + 1)

/-- **The Model after block `j`**, and the checks through it. -/
theorem model_next {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)}
    {ts : List E} {S : SideVals} {j : Nat} {fj : List (List Form)} {pr : E} {b : BusBlock}
    (hm : BlocksModel l bc t B tb fp0 fp1 k fs ts S j fj pr) (hb : (sideBlocks l k)[j]? = some b)
    (hj : j < min S.tsel.length (sideBlocks l k).length) :
    BlocksModel l bc t B tb fp0 fp1 k fs ts S (j + 1)
      (blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1
      (prNext l B fp0 fp1 k S j b pr) := by
  obtain ⟨h1, h2, h3, h4⟩ := hm
  have h4' : blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs j = (fj, pr) := by
    rw [← sideArgs_blocks l B.mid.w B.mid.b fp0 fp1 k]; exact h4
  refine ⟨h1, h2, h3, ?_⟩
  show blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideArgs l B.mid.w B.mid.b fp0 fp1 k).1 fs (j + 1) = _
  rw [sideArgs_blocks]
  refine Prod.ext rfl ?_
  rw [blocksTo_succ hb (by omega), h4']
  rfl

/-- **The checks through block `j`**: those before, and block `j`'s five and its form's value. -/
theorem blocks_ok_next {B : Bcv} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {j : Nat} {b : BusBlock}
    (hb : (sideBlocks l k)[j]? = some b)
    (hok : ∀ b' ∈ (sideBlocks l k).take j, ¬ (fs.length ≤ b'.owner ∨ (fs.getD b'.owner []).length ≤ k ∨
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1.length < b'.coordinates.length ∨ l.tables.length ≤ b'.owner ∨
      B.mid.pt.length < b'.logRows ∨ FormFail (Model.blockFormRust b' (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b'.owner default).padding))
    (h1 : ¬ fs.length ≤ b.owner) (h2 : ¬ (fs.getD b.owner []).length ≤ k)
    (h3 : ¬ (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1.length < b.coordinates.length)
    (h4 : ¬ l.tables.length ≤ b.owner) (h5 : ¬ B.mid.pt.length < b.logRows)
    (h6 : ¬ FormFail (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b.owner default).padding) :
    ∀ b' ∈ (sideBlocks l k).take (j + 1), ¬ (fs.length ≤ b'.owner ∨ (fs.getD b'.owner []).length ≤ k ∨
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1.length < b'.coordinates.length ∨ l.tables.length ≤ b'.owner ∨
      B.mid.pt.length < b'.logRows ∨ FormFail (Model.blockFormRust b' (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b'.owner default).padding) := by
  rw [take_succ_of hb]
  intro b' hb'
  rcases List.mem_append.1 hb' with hb' | hb'
  · exact hok b' hb'
  · rw [List.mem_singleton] at hb'
    subst hb'
    rintro (h | h | h | h | h | h)
    exacts [h1 h, h2 h, h3 h, h4 h, h5 h, h6 h]

/-- **`BInv (j + 1)` at label 2930** from `EvCall`'s Model and checks, `Core` with nothing left to free, and the
loop's registers: the side, the next block, the count, the new partial total. -/
theorem binv_of_core {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt bfb : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat}
    {b : BusBlock} {fj : List (List Form)} {pr : E} {liveE : List Hole} {regsE : Reg → Word} {mE : MachineState}
    (hE : EvCall env l t bs live0 R0 m0 τ0 liveE regsE mE bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j
      b fj pr)
    (hnf : ¬ FormFail (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b.owner default).padding)
    (h : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt [] B tb fp0 fp1 k ts S
      (blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1 (capsTo l k (j + 1))
      (blocksP k ((sideBlocks l k).take (j + 1) |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop (j + 1)) +
        alignSize (4 * GenF.Layouts.E.byteSize)))
    (r24 : regs .x24 = BitVec.ofNat 64 k) (r23 : regs .x23 = BitVec.ofNat 64 (j + 1))
    (r22 : regs .x22 = BitVec.ofNat 64 (min S.tsel.length (sideBlocks l k).length))
    (hlt : j + 1 < min S.tsel.length (sideBlocks l k).length)
    (part : (regs .x13, regs .x25) = Model.limbs (prNext l B fp0 fp1 k S j b pr)) :
    BInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts S (j + 1)
      (blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1
      (prNext l B fp0 fp1 k S j b pr) :=
  ⟨h.fr, h.sd, r24, r23, ⟨r22, hlt⟩, part, h.loop, h.records, h.layouts, h.rest, h.forms, h.totals,
    by simpa using h.perm, h.allocator, h.budget.imp fun _ hτ => ⟨hτ.1, by omega⟩, h.transcript,
    model_next hE.model hE.block hE.blk.2, hE.early, hE.sides_ok,
    blocks_ok_next hE.block hE.blocks_ok hE.blk_owner hE.blk_side hE.blk_coords hE.blk_table hE.blk_rows hnf⟩

/-- **`BOut` at label 3313** after the side's last block: as `binv_of_core`, the forms' capacities the next side's
(`capsTo_all`) and the budget's blocks done. -/
theorem bout_of_core {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt bfb : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat}
    {b : BusBlock} {fj : List (List Form)} {pr : E} {liveE : List Hole} {regsE : Reg → Word} {mE : MachineState}
    (hE : EvCall env l t bs live0 R0 m0 τ0 liveE regsE mE bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j
      b fj pr)
    (hnf : ¬ FormFail (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b.owner default).padding)
    (h : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt [] B tb fp0 fp1 k ts S
      (blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1 (capsTo l k (j + 1))
      (blocksP k ((sideBlocks l k).take (j + 1) |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop (j + 1)) +
        alignSize (4 * GenF.Layouts.E.byteSize)))
    (r24 : regs .x24 = BitVec.ofNat 64 k) (r23 : regs .x23 = BitVec.ofNat 64 (j + 1))
    (hn : j + 1 = min S.tsel.length (sideBlocks l k).length)
    (part : (regs .x13, regs .x25) = Model.limbs (prNext l B fp0 fp1 k S j b pr)) :
    BOut env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts S
      (blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1
      (prNext l B fp0 fp1 k S j b pr) := by
  have hm := model_next hE.model hE.block hE.blk.2
  have hok := blocks_ok_next hE.block hE.blocks_ok hE.blk_owner hE.blk_side hE.blk_coords hE.blk_table hE.blk_rows hnf
  have hts := tsel_len hE.model.2.2.1
  have hall : j + 1 = (sideBlocks l k).length := by omega
  have hc : capsTo l k (j + 1) = (fcAt l (k + 1)).2 := by rw [hall, capsTo_all]
  have hd : (sideBlocks l k).drop (j + 1) = [] := by rw [hall, List.drop_length]
  have hF := h.forms
  rw [hc] at hF
  obtain ⟨τ, hτ1, hτ2⟩ := h.budget
  rw [hd] at hτ2
  simp only [blocksP] at hτ2
  exact ⟨h.fr, h.sd, r24, by rw [← hn]; exact r23, part, h.loop, h.records, h.layouts, h.rest, hF, h.totals,
    ⟨by simpa using h.perm, h.allocator, ⟨τ, hτ1, by omega⟩⟩, h.transcript, by rw [← hn]; exact hm, hE.early,
    hE.sides_ok, by rw [← hn]; exact hok⟩

/-- `Core` over a permutation of the blocks still to free. -/
theorem core_perm {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt X X' : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {ts : List E} {S : SideVals} {fj : List (List Form)}
    {caps : List (List Nat)} {Xb : Nat}
    (h : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt X B tb fp0 fp1 k ts S fj caps Xb)
    (hX : X.Perm X') :
    Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt X' B tb fp0 fp1 k ts S fj caps Xb :=
  ⟨h.fr, h.sd, h.loop, h.records, h.layouts, h.rest, h.forms, h.totals,
    h.perm.trans ((hX.append_left _).append_right _), h.allocator, h.budget, h.transcript⟩

/-- `Core` at registers that agree on the stack pointer. -/
theorem core_regs {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt X : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {ts : List E} {S : SideVals} {fj : List (List Form)}
    {caps : List (List Nat)} {Xb : Nat}
    (h : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt X B tb fp0 fp1 k ts S fj caps Xb)
    {regs' : Reg → Word} (r2 : regs' .x2 = regs .x2) (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    Core env l bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb bfs bfm bt X B tb fp0 fp1 k ts S fj caps Xb :=
  ⟨⟨r2.trans h.fr.sp, h.fr.frame, h.fr.saved, h.fr.proof⟩, ⟨h.sd.res, ⟨r26.trans h.sd.alloc.1, r27.trans h.sd.alloc.2⟩,
    h.sd.tables, h.sd.alloc_slots⟩, h.loop, h.records, h.layouts, h.rest, h.forms, h.totals, h.perm, h.allocator,
    h.budget, h.transcript⟩

/-- **A term's monomial header**: its capacity and buffer, the buffer the term's only block. -/
theorem term_hdr {M : MachineState} {a : Word} {tm : List Nat × E} {bs : List Hole} (h : TermAtH M a tm bs) :
    ∃ c q, M.getMem a = BitVec.ofNat 64 c ∧ M.getMem (a + 8#64) = q ∧ c < 2 ^ 64 ∧ q.toNat + 8 * c < 2 ^ 64 ∧
      BufH q (8 * c) bs := by
  obtain ⟨⟨c, q, buf, ebs, h0, h8, -, -, hc, hq, hB, hl, hE, rfl⟩, -⟩ := h
  have hf : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun e he => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    exact (hE k (by omega) hk).2
  refine ⟨c, q, ?_, ?_, hc, by simpa [usizeBytes, GenF.Layouts.RawVecInner.ptr] using hq,
    by rw [hf, List.append_nil]; simpa [usizeBytes, GenF.Layouts.RawVecInner.ptr] using hB⟩
  · simpa [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap] using h0
  · simpa [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.ptr] using h8

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
