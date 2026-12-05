/-
  Rv64mcFaithful.ProofF.Walk.P3VbbL

  **P3's bus balance, the steps**: `S285` (label 285), `verify_bus_balance`'s write set at label 277, what it keeps,
  its post read by cases on the Model, and the states after its `Err` (`E477`) and its `Ok` (`S285`).

  ## Main definitions

  * `S285`, `W277`
  * `vBus`

  ## Main results

  * `vbb_keep`, `vbb_err`, `vbb_ok`
  * `w277_out`, `w277_kw`, `busResult_ne_err`, `vbb_none`, `vbb_some`
-/

import Rv64mcFaithful.ProofF.Walk.P3Ood
import Rv64mcFaithful.ProofF.Walk.Obligations.SafeShapes

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Walk.Cut (E477 Bk)
open Rv64mc.ProofF.Layout.Tables (getMem_sl_ne)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Label 285**: past `verify_bus_balance` (`RunB` at `v`), its `BusResult` in the slot at `sp + 0x418` (its
first three words in `s2`, `s1`, `s0`), the OOD sample, `table_rows`' pointer at `sp + 0x88` and `ALLOC + 8` at
`0xf0` stored; the halves' buffer in `s5`, the slot in `s7`, the announced buffer in `s10`, `s11`. -/
structure S285 (V : Ent) (v : Cut.V) (k : Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop where
  fr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M
  run : Cut.RunB V.bc V.pi V.pf v
  slot : r .x23 = V.R0 .x10
  alloc : r .x25 = Cut.allocW V.env
  alloc8 : M.getMem (Cut.sl V.R0 0xf0) = Cut.allocW V.env + 8#64
  ann : Cut.AnnBuf (r .x26) (r .x27) k.bA
  rows : Cut.RowsBuf M (M.getMem (Cut.sl V.R0 0x88)) (Cut.rowsOf v.ann) k.bR
  rate : M.getMem (Cut.sl V.R0 0x90) = BitVec.ofNat 64 v.rate
  halvesCap : M.getMem (Cut.sl V.R0 0xa8) = 4#64
  root : DigestAtH M (Cut.sl V.R0 0x260) v.root
  ood : Cut.OodAt V.R0 M v.ood k.bO
  bus : BusResultAtH M (Cut.sl V.R0 0x418) v.bus k.bB ∧
    M.getMem (Cut.sl V.R0 0x418 + BitVec.ofNat 64 GenF.Layouts.BusResult.claims +
      BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 4#64
  head : r .x18 = M.getMem (Cut.sl V.R0 0x418) ∧ r .x9 = M.getMem (Cut.sl V.R0 0x420) ∧
    r .x8 = M.getMem (Cut.sl V.R0 0x428)
  layout : Cut.LayAt V.R0 M v.l k.bL
  words : Cut.PubWords V.pi V.R0 M
  halves : Cut.HalvesBuf (r .x21) 4#64 k.bH
  transcript : Cut.Tr V.env V.pbs V.R0 M v.t4
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M k.toB 6 (alignSize 48)

/-- **`verify_bus_balance`'s write set** at the call of label 277: its stack, the slot at `sp + 0x418`, the
transcript, the allocator's static and the free heap. -/
abbrev W277 (V : Ent) (lv : List Hole) : Word → Prop :=
  MayWriteH V.env.stackLimit V.env.alloc lv [] V.sp (fun a =>
    (V.sp + 1048#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 1048#64).toNat + GenF.Layouts.ResultBusResult.byteSize ∨
      (V.sp + 248#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 248#64).toNat + GenF.Layouts.Transcript.byteSize)

theorem w277_out (hO : Ok V L need) : ∀ a : Word, (V.sp + 1048#64).toNat ≤ a.toNat ∧
    a.toNat < (V.sp + 1048#64).toNat + GenF.Layouts.ResultBusResult.byteSize ∨ (V.sp + 248#64).toNat ≤ a.toNat ∧
    a.toNat < (V.sp + 248#64).toNat + GenF.Layouts.Transcript.byteSize →
    V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := fun a ha => by
  have hfrn := hO.frn
  rw [hO.sl_toNat (o := 248) (by decide), hO.sl_toNat (o := 1048) (by decide)] at ha
  simp only [GenF.Layouts.ResultBusResult.byteSize, GenF.Layouts.Transcript.byteSize] at ha
  omega

/-- **A frame slot outside the transcript and the slot is kept** by `verify_bus_balance`. -/
theorem w277_kw (hO : Ok V L need) {lv : List Hole} {M m1 : MachineState} (hc : FrameW (W277 V lv) M m1) {o : Nat}
    (ho : o + 8 ≤ 248 ∨ 608 ≤ o ∧ o + 8 ≤ 1048 ∨ 1168 ≤ o ∧ o + 8 ≤ 0x5b8) :
    m1.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := by
  have hfrn := hO.frn
  rw [hO.sl_eq]
  refine hc _ (hO.mw_frame (by rw [hO.sl_toNat (by omega)]; omega) fun h => ?_)
  rw [hO.sl_toNat (o := 248) (by decide), hO.sl_toNat (o := 1048) (by decide), hO.sl_toNat (by omega)] at h
  simp only [GenF.Layouts.ResultBusResult.byteSize, GenF.Layouts.Transcript.byteSize] at h
  omega

/-- **What `S273` keeps across `verify_bus_balance`.** -/
theorem vbb_keep (hO : Ok V L need) {v : Cut.V} {k : Bk} {lv : List Hole} {r : Reg → Word} {M m1 : MachineState}
    (hheap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO) 5 (alignSize 48))
    (hlay : Cut.LayAt V.R0 M v.l k.bL) (hrows : Cut.RowsBuf M (r .x24) (Cut.rowsOf v.ann) k.bR)
    (hwords : Cut.PubWords V.pi V.R0 M) (hroot : DigestAtH M (Cut.sl V.R0 0x260) v.root)
    (hoodW : M.getMem (Cut.sl V.R0 0xa0) = BitVec.ofNat 64 v.ood.1.length ∧ v.ood.1.length < 2 ^ 32 ∧
      EListAtH M (M.getMem (Cut.sl V.R0 0x98)) (v.ood.1.map Model.limbs) ∧
      BufH (M.getMem (Cut.sl V.R0 0x98)) (16 * v.ood.1.length) k.bO ∧
      M.getMem (Cut.sl V.R0 0x80) = (Model.limbs v.ood.2).1 ∧ M.getMem (Cut.sl V.R0 0x78) = (Model.limbs v.ood.2).2)
    (hc : FrameW (W277 V lv) M m1) :
    Cut.LayAt V.R0 m1 v.l k.bL ∧ Cut.RowsBuf m1 (r .x24) (Cut.rowsOf v.ann) k.bR ∧ Cut.PubWords V.pi V.R0 m1 ∧
      DigestAtH m1 (Cut.sl V.R0 0x260) v.root ∧
      (m1.getMem (Cut.sl V.R0 0xa0) = BitVec.ofNat 64 v.ood.1.length ∧ v.ood.1.length < 2 ^ 32 ∧
      EListAtH m1 (m1.getMem (Cut.sl V.R0 0x98)) (v.ood.1.map Model.limbs) ∧
      BufH (m1.getMem (Cut.sl V.R0 0x98)) (16 * v.ood.1.length) k.bO ∧
      m1.getMem (Cut.sl V.R0 0x80) = (Model.limbs v.ood.2).1 ∧
      m1.getMem (Cut.sl V.R0 0x78) = (Model.limbs v.ood.2).2) ∧
      Multilinear.ExtendClaims.BK M m1 (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO) := by
  have hfrn := hO.frn
  have hal16 : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have hB : Multilinear.ExtendClaims.BK M m1 (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO) :=
    fun y hy => hc y (hO.mw_blk hheap (fun a ha => (w277_out hO a ha).1) hy)
  have kw : ∀ y : Word, V.sp.toNat ≤ y.toNat → (y.toNat < V.sp.toNat + 248 ∨ V.sp.toNat + 608 ≤ y.toNat) →
      (y.toNat < V.sp.toNat + 1048 ∨ V.sp.toNat + 1168 ≤ y.toNat) → m1.getMem y = M.getMem y :=
    fun y h1 h2 h3 => hc y (hO.mw_frame h1 fun h => by
      rw [hO.sl_toNat (o := 248) (by decide), hO.sl_toNat (o := 1048) (by decide)] at h
      simp only [GenF.Layouts.ResultBusResult.byteSize, GenF.Layouts.Transcript.byteSize] at h
      omega)
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hoodW
  have k98 := w277_kw hO hc (o := 0x98) (by omega)
  refine ⟨?_, ?_, hO.words_keep hwords hc fun a ha => ?_, ?_,
    ⟨(w277_kw hO hc (by omega)).trans o1, o2, by rw [k98]; exact Cut.elist_keep o3 (by simpa using o4) hB.right,
      by rw [k98]; exact o4, (w277_kw hO hc (by omega)).trans o5, (w277_kw hO hc (by omega)).trans o6⟩, hB⟩
  · unfold Cut.LayAt at hlay ⊢
    rw [hO.sl_eq] at hlay ⊢
    refine Multilinear.ExtendClaims.layout_move hlay (fun o ho _ => kw _ ?_ ?_ ?_) hB.left.left.right
    all_goals rw [addK_addK, hO.sl_toNat (o := 1264 + o) (by omega)]; omega
  · refine hrows.keep hB.left.left.left.right ?_
    obtain ⟨-, hbuf, -⟩ := hrows
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
    · omega
    · have := heapAt_bnd hheap b (by simp [hbe])
      have := le_alignSize 48
      omega
  · have hly := V.env.layout
    have hst := V.env.stat_le_stack
    rcases ha with ha | ha | ha | ha
    · omega
    · have := w277_out hO a ha
      rw [hO.sl_toNat (o := 248) (by decide), hO.sl_toNat (o := 1048) (by decide)] at ha
      simp only [GenF.Layouts.ResultBusResult.byteSize, GenF.Layouts.Transcript.byteSize] at ha
      omega
    · omega
    · omega
  · rw [hO.sl_eq] at hroot ⊢
    exact Rv64mc.Proof.Transcript.digest_keep hroot fun y h1 h2 => kw y (by
      rw [toNat_alignToDword, hO.sl_toNat (by decide)] at h1; omega) (by
      rw [toNat_alignToDword, hO.sl_toNat (by decide)] at h1; omega) (by
      rw [hO.sl_toNat (by decide)] at h2; omega)

/-- **A `BusResult`'s first word is not the `Err` niche**: its claims' capacity, below `2^64 / 48`. -/
theorem busResult_ne_err {m : MachineState} {a : Word} {bus : Model.BusResultRust} {bs : List Hole}
    (h : BusResultAtH m a bus bs) : m.getMem a ≠ 18446744073709551615#64 := fun hc => by
  obtain ⟨b1, b2, b3, b4, b5, hb1, -⟩ := h
  obtain ⟨cap, ptr, buf, ebs, hc', -, -, -, -, hp64, -⟩ := hb1
  simp only [GenF.Layouts.BusResult.claims, GenF.Layouts.Vec.cap, BitVec.add_zero] at hc'
  rw [hc] at hc'
  have h1 := congrArg BitVec.toNat hc'
  simp only [BitVec.toNat_ofNat, GenF.Layouts.ColumnClaim.byteSize] at h1 hp64
  omega

/-- `verify_bus_balance`'s post at the call of label 277, its `Err`. -/
theorem vbb_none {l : Model.LayoutRust} {t : Model.TState} {lv own lv' : List Hole} {τ' : Nat}
    {regs r' : Reg → Word} {M m1 : MachineState} (h10 : regs .x10 = V.sp + 1048#64)
    (hnone : (Model.verifyBusBalanceRust l V.bc).run t = none)
    (h : VerifyBusBalancePost V.env l V.bc t V.pbs lv own τ' regs M r' m1 lv') :
    ¬ VerifyBusBalanceFail l V.bc t ∧ lv'.Perm lv ∧ m1.getMem (V.sp + 1048#64) = 18446744073709551615#64 := by
  obtain ⟨hf, h⟩ := h
  rw [hnone] at h
  obtain ⟨hp, ht, -⟩ := h
  rw [h10] at ht
  exact ⟨hf, hp, by simpa using ht⟩

/-- `verify_bus_balance`'s post at the call of label 277, its `Ok`. -/
theorem vbb_some {l : Model.LayoutRust} {t t4 : Model.TState} {bus : Model.BusResultRust}
    {lv own lv' : List Hole} {τ' : Nat} {regs r' : Reg → Word} {M m1 : MachineState}
    (h10 : regs .x10 = V.sp + 1048#64) (h12 : regs .x12 = V.sp + 248#64)
    (hsome : (Model.verifyBusBalanceRust l V.bc).run t = some (bus, t4))
    (h : VerifyBusBalancePost V.env l V.bc t V.pbs lv own τ' regs M r' m1 lv') :
    ¬ VerifyBusBalanceFail l V.bc t ∧ ∃ bufs, lv'.Perm (bufs ++ lv) ∧ (∀ b ∈ bufs, b ∉ lv) ∧
      BusResultAtH m1 (V.sp + 1048#64) bus bufs ∧
      m1.getMem (V.sp + 1048#64 + BitVec.ofNat 64 GenF.Layouts.BusResult.claims +
        BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 4#64 ∧
      TranscriptAtH V.env m1 (V.sp + 248#64) t4 V.pbs ∧
      proofAddr m1 (V.sp + 248#64) = proofAddr M (V.sp + 248#64) := by
  obtain ⟨hf, h⟩ := h
  rw [hsome] at h
  obtain ⟨bufs, hp, hn, hb, hc, ht, hq⟩ := h
  rw [h10] at hb hc
  rw [h12] at ht hq
  exact ⟨hf, bufs, hp, hn, hb, hc, ht, hq⟩

/-- **`E477` after `verify_bus_balance`'s `Err`** (labels 281, 340 to 345): the callee's result forwarded into the
slot, the halves' capacity reloaded. -/
theorem vbb_err (hO : Ok V L need) {v : Cut.V} {k : Bk} {lv lv' : List Hole} {r regs : Reg → Word}
    {M m1 : MachineState} {τ : Nat} {g' : LHeap}
    (hfr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M)
    (hc : FrameW (W277 V lv) M m1) (hst : V.env.Static m1) (hcd : m1.code = M.code)
    (hheap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO) 5 (alignSize 48))
    (hτ : HeapPre V.env.alloc lv [] τ M)
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 5 + alignSize 48)
    (hrun : Cut.RunA V.bc V.pi V.pf v)
    (hcm : (Model.TM.commit (Model.stackShape v.l.stackLog v.rate).1 (Model.stackShape v.l.stackLog v.rate).2).run
      v.t1 = some (v.root, v.t2)) (hn2F : ¬ nextScalarsFail 2 v.t1)
    (hro : (Model.readOodRust v.l.stackLog 15).run v.t2 = some (v.ood, v.t3))
    (hl3 : Cut.LayAt V.R0 m1 v.l k.bL)
    (hrows : Cut.RowsBuf M (r .x24) (Cut.rowsOf v.ann) k.bR) (hann : Cut.AnnBuf (r .x26) (r .x27) k.bA)
    (hhv : Cut.HalvesBuf (r .x21) 4#64 k.bH) (hhc : M.getMem (Cut.sl V.R0 0xa8) = 4#64)
    (ho1 : m1.getMem (Cut.sl V.R0 0xa0) = BitVec.ofNat 64 v.ood.1.length) (ho2 : v.ood.1.length < 2 ^ 32)
    (ho4 : BufH (m1.getMem (Cut.sl V.R0 0x98)) (16 * v.ood.1.length) k.bO)
    (h25 : r .x25 = Cut.allocW V.env) (h20 : r .x20 = Cut.allocW V.env + 8#64)
    (hA' : AllocAt V.env.alloc m1 g' lv') (hP' : PostRel lv [] τ (vbbP v.l V.bc) lv') (hperm : lv'.Perm lv)
    (hnone : (Model.verifyBusBalanceRust v.l V.bc).run v.t3 = none) (hnf : ¬ VerifyBusBalanceFail v.l V.bc v.t3)
    (h2 : regs .x2 = V.sp) (h25' : regs .x25 = r .x25) (h20' : regs .x20 = r .x20)
    (h26 : regs .x26 = r .x26) (h27 : regs .x27 = r .x27) (h24 : regs .x24 = r .x24) (h21 : regs .x21 = r .x21)
    (h8 : regs .x8 = m1.getMem (V.sp + 168#64)) (v8 v16 : Word) :
    V.on E477 lv' regs (((m1.setMem (V.R0 .x10) 18446744073709551615#64).setMem (V.R0 .x10 + 8#64) v8).setMem
      (V.R0 .x10 + 16#64) v16) k.bA k.bR k.bL k.bH k.bO := by
  have hfrn := hO.frn
  have hfr1 := hO.fr_call hfr hc (w277_out hO) (heapAt_sub hheap) h2 hst hcd
  have hH := heapAt_err (j' := 6) hheap hτ hbud hA' hP' hperm (Cut.spentTo_succ (Cut.RunA.walkCosts_get5 hrun))
  obtain ⟨f, h, t⟩ := hO.err3 hfr1 hH rfl 18446744073709551615#64 v8 v16
  have kt : ∀ o, o + 8 ≤ 0x620 → (((m1.setMem (V.R0 .x10) 18446744073709551615#64).setMem (V.R0 .x10 + 8#64)
      v8).setMem (V.R0 .x10 + 16#64) v16).getMem (Cut.sl V.R0 o) = m1.getMem (Cut.sl V.R0 o) := fun o ho =>
    hO.out_keep3 _ _ _ (by rw [hO.sl_eq, hO.sl_toNat (by omega)]; omega)
  have h168 : m1.getMem (V.sp + 168#64) = 4#64 := by
    rw [← hO.sl_eq, w277_kw hO hc (by omega)]; exact hhc
  refine ⟨⟨⟨f, t.trans rfl, Cut.errFin_vbb hrun hcm hro hnone hnf hn2F⟩, by rw [h26, h27]; exact hann, ⟨v.l, ?_⟩,
    by rw [h21, h8, h168]; exact hhv, ⟨h25'.trans h25, h20'.trans h20⟩,
    ⟨v.ood.1.length, by rw [kt _ (by decide)]; exact ho1, by omega, by rw [kt _ (by decide)]; exact ho4⟩⟩,
    by rw [h24]; exact hrows.2.1, ⟨6, alignSize 48, h⟩⟩
  unfold Cut.LayAt at hl3 ⊢
  refine Multilinear.ExtendClaims.layout_move hl3 (fun o ho _ => hO.out_keep3 _ _ _ ?_)
    (fun y hy => hO.out_keep3 _ _ _ ?_)
  · rw [hO.sl_eq, addK_addK, hO.sl_toNat (by omega)]; omega
  · exact heapAt_lt_top hO hH (fun b hb => by simp [hb]) y hy

/-- **The Model's values past `verify_bus_balance`.** -/
def vBus (v : Cut.V) (bus : Model.BusResultRust) (t4 : Model.TState) : Cut.V := { v with bus := bus, t4 := t4 }

/-- **`S285` after `verify_bus_balance`'s `Ok`** (labels 278 to 284): the point's length, `table_rows`' pointer and
`ALLOC + 8` stored in the frame, from the call's post at `m1`. -/
theorem vbb_ok (hO : Ok V L need) {v : Cut.V} {k : Bk} {lv lv' bufs : List Hole} {r regs : Reg → Word}
    {M m1 : MachineState} {bus : Model.BusResultRust} {t4 : Model.TState} {τ : Nat} {g' : LHeap}
    (hfr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M)
    (hc : FrameW (W277 V lv) M m1) (hst : V.env.Static m1) (hcd : m1.code = M.code)
    (hheap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO) 5 (alignSize 48))
    (hτ : HeapPre V.env.alloc lv [] τ M)
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 5 + alignSize 48)
    (hrun : Cut.RunA V.bc V.pi V.pf v)
    (hcm : (Model.TM.commit (Model.stackShape v.l.stackLog v.rate).1 (Model.stackShape v.l.stackLog v.rate).2).run
      v.t1 = some (v.root, v.t2)) (hn2F : ¬ nextScalarsFail 2 v.t1)
    (hro : (Model.readOodRust v.l.stackLog 15).run v.t2 = some (v.ood, v.t3))
    (hvb : (Model.verifyBusBalanceRust v.l V.bc).run v.t3 = some (bus, t4))
    (hnf : ¬ VerifyBusBalanceFail v.l V.bc v.t3)
    (hann : Cut.AnnBuf (r .x26) (r .x27) k.bA)
    (hhv : Cut.HalvesBuf (r .x21) 4#64 k.bH) (hhc : M.getMem (Cut.sl V.R0 0xa8) = 4#64)
    (h90 : M.getMem (Cut.sl V.R0 0x90) = BitVec.ofNat 64 v.rate)
    (h25 : r .x25 = Cut.allocW V.env) (h20 : r .x20 = Cut.allocW V.env + 8#64)
    (h22 : r .x22 = BitVec.ofNat 64 v.ood.1.length)
    (hl3 : Cut.LayAt V.R0 m1 v.l k.bL) (hr3 : Cut.RowsBuf m1 (r .x24) (Cut.rowsOf v.ann) k.bR)
    (hw3 : Cut.PubWords V.pi V.R0 m1) (hd3 : DigestAtH m1 (Cut.sl V.R0 0x260) v.root)
    (ho3 : m1.getMem (Cut.sl V.R0 0xa0) = BitVec.ofNat 64 v.ood.1.length ∧ v.ood.1.length < 2 ^ 32 ∧
      EListAtH m1 (m1.getMem (Cut.sl V.R0 0x98)) (v.ood.1.map Model.limbs) ∧
      BufH (m1.getMem (Cut.sl V.R0 0x98)) (16 * v.ood.1.length) k.bO ∧
      m1.getMem (Cut.sl V.R0 0x80) = (Model.limbs v.ood.2).1 ∧
      m1.getMem (Cut.sl V.R0 0x78) = (Model.limbs v.ood.2).2)
    (hA' : AllocAt V.env.alloc m1 g' lv') (hP' : PostRel lv [] τ (vbbP v.l V.bc) lv')
    (hperm : lv'.Perm (bufs ++ lv)) (hnew : ∀ b ∈ bufs, b ∉ lv)
    (hbus : BusResultAtH m1 (V.sp + 1048#64) bus bufs)
    (hcap : m1.getMem (V.sp + 1048#64 + BitVec.ofNat 64 GenF.Layouts.BusResult.claims +
      BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 4#64)
    (htr : TranscriptAtH V.env m1 (V.sp + 248#64) t4 V.pbs)
    (hpa : proofAddr m1 (V.sp + 248#64) = V.R0 .x13)
    (h2 : regs .x2 = V.sp) (h23' : regs .x23 = V.R0 .x10) (h25' : regs .x25 = r .x25)
    (h26 : regs .x26 = r .x26) (h27 : regs .x27 = r .x27) (h21 : regs .x21 = r .x21)
    (h18 : regs .x18 = m1.getMem (V.sp + 1048#64)) (h9 : regs .x9 = m1.getMem (V.sp + 1056#64))
    (h8 : regs .x8 = m1.getMem (V.sp + 1064#64)) :
    S285 V (vBus v bus t4) { k with bB := bufs } lv' regs
      (((m1.setMem (V.sp + 112#64) (r .x22)).setMem (V.sp + 136#64) (r .x24)).setMem (V.sp + 240#64) (r .x20)) := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hH := heapAt_call (j' := 6) hheap hτ hbud hA' hP' hperm hnew
    (Cut.spentTo_succ (Cut.RunA.walkCosts_get5 hrun))
  have W3 : FrameW (fun a => (V.sp.toNat + 112 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 120) ∨
      (V.sp.toNat + 136 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 144) ∨
      (V.sp.toNat + 240 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 248)) m1
      (((m1.setMem (V.sp + 112#64) (r .x22)).setMem (V.sp + 136#64) (r .x24)).setMem (V.sp + 240#64) (r .x20)) := by
    refine (((FrameW.refl _ _).setMem ?_).setMem ?_).setMem ?_ <;> (rw [hO.sl_toNat (by decide)]; omega)
  have hW3 : ∀ a : Word, ((V.sp.toNat + 112 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 120) ∨
      (V.sp.toNat + 136 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 144) ∨
      (V.sp.toNat + 240 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 248)) →
      V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := fun a ha => by omega
  have hB : Multilinear.ExtendClaims.BK m1 _ (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO ++ bufs) :=
    bk_stk hH W3 fun a ha => by omega
  have hfr1 := hO.fr_call hfr hc (w277_out hO) (heapAt_sub hheap) h2 hst hcd
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have hT1 : Cut.Tr V.env V.pbs V.R0 m1 t4 := ⟨etA ▸ htr, etA ▸ hpa⟩
  have hT3 := hO.tr_keep hT1 W3 fun a ha => ⟨by omega, by omega, by omega⟩
  have kw : ∀ o, (o + 8 ≤ 112 ∨ 120 ≤ o ∧ o + 8 ≤ 136 ∨ 144 ≤ o ∧ o + 8 ≤ 240 ∨ 248 ≤ o) → o + 8 ≤ 0x5b8 →
      (((m1.setMem (V.sp + 112#64) (r .x22)).setMem (V.sp + 136#64) (r .x24)).setMem (V.sp + 240#64)
        (r .x20)).getMem (Cut.sl V.R0 o) = m1.getMem (Cut.sl V.R0 o) := fun o h1 h2 =>
    W3 _ fun h => by simp only at h; rw [hO.sl_eq, hO.sl_toNat (by omega)] at h; omega
  have k1 : ∀ o, (o + 8 ≤ 248 ∨ 608 ≤ o ∧ o + 8 ≤ 1048 ∨ 1168 ≤ o ∧ o + 8 ≤ 0x5b8) →
      m1.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o ho => w277_kw hO hc ho
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ho3
  refine ⟨hO.fr_stk hfr1 W3 hW3 h2 (V.env.static_frameW hst W3 fun a ha => .inr (by omega))
      (by simp only [MachineState.code_setMem]),
    ⟨⟨hrun.ns, hrun.checks, hrun.built, hrun.stk, hrun.ns8F⟩, by exact hcm, by exact hro, by exact hvb, by exact hn2F,
      Cut.not_readOodFail_of_some hro, by exact hnf⟩,
    h23', h25'.trans h25, ?_, by rw [h26, h27]; exact hann, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_,
    hO.words_keep hw3 W3 fun a ha => by omega, by rw [h21]; exact hhv, hT3,
    heapAt_stk hH W3 fun a ha => by omega⟩
  · rw [hO.sl_eq]; simp (config := { decide := true }) only [MachineState.getMem_setMem_eq]
    exact h20
  · rw [hO.sl_eq]; simp (config := { decide := true }) only [getMem_sl_ne, MachineState.getMem_setMem_eq]
    refine hr3.keep hB.left.left.left.left.right ?_
    obtain ⟨-, hbuf', -⟩ := hr3
    rcases hbuf' with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
    · omega
    · have := heapAt_bnd hH b (by simp [hbe])
      have := le_alignSize 48
      omega
  · rw [kw _ (by omega) (by omega), k1 _ (by omega)]; exact h90
  · rw [kw _ (by omega) (by omega), k1 _ (by omega)]; exact hhc
  · rw [hO.sl_eq] at hd3 ⊢
    exact Rv64mc.Proof.Transcript.digest_keep hd3 fun y h1 h2 => W3 y fun h => by
      rw [toNat_alignToDword, hO.sl_toNat (by decide)] at h1; omega
  · unfold Cut.OodAt
    rw [kw 0x98 (by omega) (by omega)]
    refine ⟨(kw _ (by omega) (by omega)).trans o1, ?_, o2,
      Cut.elist_keep o3 (by simpa [vBus] using o4) hB.left.right, o4,
      (kw _ (by omega) (by omega)).trans o5, (kw _ (by omega) (by omega)).trans o6⟩
    rw [hO.sl_eq]; simp (config := { decide := true }) only [getMem_sl_ne, MachineState.getMem_setMem_eq]
    exact h22
  · rw [hO.sl_eq]
    refine Cut.busResult_move hbus (fun o ho _ => W3 _ fun h => ?_) hB.right
    simp only at h; rw [addK_addK, hO.sl_toNat (by omega)] at h; omega
  · rw [hO.sl_eq, addK_addK, addK_addK]
    rw [addK_addK, addK_addK] at hcap
    exact (W3 _ fun h => by simp only at h; rw [hO.sl_toNat (by decide)] at h; omega).trans hcap
  · refine ⟨?_, ?_, ?_⟩
    · rw [h18, kw _ (by omega) (by omega), hO.sl_eq]
    · rw [h9, kw _ (by omega) (by omega), hO.sl_eq]
    · rw [h8, kw _ (by omega) (by omega), hO.sl_eq]
  · unfold Cut.LayAt at hl3 ⊢
    refine Multilinear.ExtendClaims.layout_move hl3 (fun o ho _ => W3 _ ?_) hB.left.left.left.right
    beta_reduce
    rw [hO.sl_eq, addK_addK, hO.sl_toNat (o := 1264 + o) (by omega)]; omega

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.w277_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.w277_out

/-- info: 'Rv64mc.ProofF.Walk.w277_kw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.w277_kw

/-- info: 'Rv64mc.ProofF.Walk.vbb_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.vbb_keep

/-- info: 'Rv64mc.ProofF.Walk.busResult_ne_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.busResult_ne_err

/-- info: 'Rv64mc.ProofF.Walk.vbb_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.vbb_none

/-- info: 'Rv64mc.ProofF.Walk.vbb_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.vbb_some

/-- info: 'Rv64mc.ProofF.Walk.vbb_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.vbb_err

/-- info: 'Rv64mc.ProofF.Walk.vbb_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.vbb_ok

end Rv64mc.ProofF.Walk
