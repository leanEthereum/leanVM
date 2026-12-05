/-
  Rv64mcFaithful.ProofF.Walk.P3Ood

  **P3's OOD sample** (labels 257 to 272, 336 to 339): from `S257`, `read_ood` (260); its `Err` forwarded into the
  slot (to `E488`); else the point's capacity, pointer and the value's limbs stored in the frame, the halves'
  capacity at `sp + 0xa8`, the point's length in `s6`, to `S273`.

  ## Main definitions

  * `S273`
  * `W260`, `vOod`

  ## Main results

  * `segOod`
  * `w260_out`, `ood_keep`, `ood_none`, `ood_some`, `ood_vec`, `ood_err`, `ood_ok`
-/

import Rv64mcFaithful.ProofF.Walk.P3Ns

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Walk.Cut (E488 Bk)
open Rv64mc.ProofF.Layout.Tables (getMem_sl_ne)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Label 273**: past `read_ood` (its run to `v.ood`, `v.t3`), the OOD point's capacity at `sp + 0xa0`, pointer
at `0x98`, value at `0x80`, `0x78`, its length in `s6`, the halves' capacity at `0xa8`, `s3` the `Err` niche;
`S257`'s registers and buffers. -/
structure S273 (V : Ent) (v : Cut.V) (k : Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop where
  fr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M
  run : Cut.RunA V.bc V.pi V.pf v
  commit : (Model.TM.commit (Model.stackShape v.l.stackLog v.rate).1 (Model.stackShape v.l.stackLog v.rate).2).run
    v.t1 = some (v.root, v.t2)
  ood : (Model.readOodRust v.l.stackLog 15).run v.t2 = some (v.ood, v.t3)
  ns2F : ¬ nextScalarsFail 2 v.t1
  slot : r .x23 = V.R0 .x10
  alloc : r .x25 = Cut.allocW V.env ∧ r .x20 = Cut.allocW V.env + 8#64
  ann : Cut.AnnBuf (r .x26) (r .x27) k.bA
  rows : Cut.RowsBuf M (r .x24) (Cut.rowsOf v.ann) k.bR
  rate : M.getMem (Cut.sl V.R0 0x90) = BitVec.ofNat 64 v.rate
  words : Cut.PubWords V.pi V.R0 M
  transcript : Cut.Tr V.env V.pbs V.R0 M v.t3
  layout : Cut.LayAt V.R0 M v.l k.bL
  root : DigestAtH M (Cut.sl V.R0 0x260) v.root
  halves : Cut.HalvesBuf (r .x21) 4#64 k.bH
  halvesCap : M.getMem (Cut.sl V.R0 0xa8) = 4#64
  niche : r .x19 = 18446744073709551615#64
  len : r .x22 = BitVec.ofNat 64 v.ood.1.length
  oodAt : M.getMem (Cut.sl V.R0 0xa0) = BitVec.ofNat 64 v.ood.1.length ∧ v.ood.1.length < 2 ^ 32 ∧
    EListAtH M (M.getMem (Cut.sl V.R0 0x98)) (v.ood.1.map Model.limbs) ∧
    BufH (M.getMem (Cut.sl V.R0 0x98)) (16 * v.ood.1.length) k.bO ∧
    M.getMem (Cut.sl V.R0 0x80) = (Model.limbs v.ood.2).1 ∧ M.getMem (Cut.sl V.R0 0x78) = (Model.limbs v.ood.2).2
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO) 5 (alignSize 48)

/-- **`read_ood`'s write set** at the call of label 260: its stack, the slot at `sp + 0x418`, the transcript, the
allocator's static and the free heap. -/
abbrev W260 (V : Ent) (lv : List Hole) : Word → Prop :=
  MayWriteH V.env.stackLimit V.env.alloc lv [] V.sp (fun a =>
    (V.sp + 1048#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 1048#64).toNat + GenF.Layouts.ResultVecEE.byteSize ∨
      (V.sp + 248#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 248#64).toNat + GenF.Layouts.Transcript.byteSize)

theorem w260_out (hO : Ok V L need) : ∀ a : Word, (V.sp + 1048#64).toNat ≤ a.toNat ∧
    a.toNat < (V.sp + 1048#64).toNat + GenF.Layouts.ResultVecEE.byteSize ∨ (V.sp + 248#64).toNat ≤ a.toNat ∧
    a.toNat < (V.sp + 248#64).toNat + GenF.Layouts.Transcript.byteSize →
    V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := fun a ha => by
  have hfrn := hO.frn
  rw [hO.sl_toNat (o := 248) (by decide), hO.sl_toNat (o := 1048) (by decide)] at ha
  simp only [GenF.Layouts.ResultVecEE.byteSize, GenF.Layouts.Transcript.byteSize] at ha
  omega

/-- **What `S257` keeps across `read_ood`**: the layout, the rows, the public input's words, the root, the rate. -/
theorem ood_keep (hO : Ok V L need) {v : Cut.V} {k : Bk} {lv : List Hole} {r : Reg → Word} {M m1 : MachineState}
    (hheap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL ++ k.bH) 4 (alignSize 48))
    (hlay : Cut.LayAt V.R0 M v.l k.bL) (hrows : Cut.RowsBuf M (r .x24) (Cut.rowsOf v.ann) k.bR)
    (hwords : Cut.PubWords V.pi V.R0 M) (hroot : DigestAtH M (Cut.sl V.R0 0x260) v.root)
    (h90 : M.getMem (Cut.sl V.R0 0x90) = BitVec.ofNat 64 v.rate) (hc : FrameW (W260 V lv) M m1) :
    Cut.LayAt V.R0 m1 v.l k.bL ∧ Cut.RowsBuf m1 (r .x24) (Cut.rowsOf v.ann) k.bR ∧ Cut.PubWords V.pi V.R0 m1 ∧
      DigestAtH m1 (Cut.sl V.R0 0x260) v.root ∧ m1.getMem (Cut.sl V.R0 0x90) = BitVec.ofNat 64 v.rate := by
  have hfrn := hO.frn
  have hal16 : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e1048 := hO.sl_toNat (o := 1048) (by decide)
  have kw : ∀ y : Word, V.sp.toNat ≤ y.toNat → (y.toNat < V.sp.toNat + 248 ∨ V.sp.toNat + 608 ≤ y.toNat) →
      (y.toNat < V.sp.toNat + 1048 ∨ V.sp.toNat + 1088 ≤ y.toNat) → m1.getMem y = M.getMem y :=
    fun y h1 h2 h3 => hc y (hO.mw_frame h1 fun h => by
      rw [e248, e1048] at h
      simp only [GenF.Layouts.ResultVecEE.byteSize, GenF.Layouts.Transcript.byteSize] at h
      omega)
  have hB : Multilinear.ExtendClaims.BK M m1 (k.bA ++ k.bR ++ k.bL ++ k.bH) :=
    fun y hy => hc y (hO.mw_blk hheap (fun a ha => (w260_out hO a ha).1) hy)
  refine ⟨?_, ?_, hO.words_keep hwords hc fun a ha => ?_, ?_, ?_⟩
  · unfold Cut.LayAt at hlay ⊢
    rw [hO.sl_eq] at hlay ⊢
    refine Multilinear.ExtendClaims.layout_move hlay (fun o ho _ => kw _ ?_ ?_ ?_) hB.left.right
    all_goals rw [addK_addK, hO.sl_toNat (o := 1264 + o) (by omega)]; omega
  · refine hrows.keep hB.left.left.right ?_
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
    · have := w260_out hO a ha; rw [e248, e1048] at ha
      simp only [GenF.Layouts.ResultVecEE.byteSize, GenF.Layouts.Transcript.byteSize] at ha
      omega
    · omega
    · omega
  · rw [hO.sl_eq] at hroot ⊢
    exact Rv64mc.Proof.Transcript.digest_keep hroot fun y h1 h2 => kw y (by
      rw [toNat_alignToDword, hO.sl_toNat (by decide)] at h1; omega) (by
      rw [toNat_alignToDword, hO.sl_toNat (by decide)] at h1; omega) (by
      rw [hO.sl_toNat (by decide)] at h2; omega)
  · rw [hO.sl_eq] at h90 ⊢
    rw [kw _ (by rw [hO.sl_toNat (by decide)]; omega) (by rw [hO.sl_toNat (by decide)]; omega)
      (by rw [hO.sl_toNat (by decide)]; omega), h90]

/-- `read_ood`'s post at the call of label 260, its `Err`. -/
theorem ood_none {t : Model.TState} {lv lv' : List Hole} {regs : Reg → Word} {M m1 : MachineState} {n : Nat}
    (h10 : regs .x10 = V.sp + 1048#64) (h12 : (regs .x12).toNat = n)
    (hnone : (Model.readOodRust n 15).run t = none) (h : ReadOodPost V.env t V.pbs lv regs M m1 lv') :
    lv'.Perm lv ∧ m1.getMem (V.sp + 1048#64) = 18446744073709551615#64 ∧ ¬ readOodFail n t := by
  unfold ReadOodPost at h
  rw [h12, hnone] at h
  obtain ⟨hp, ht, -, hf⟩ := h
  rw [h10] at ht
  exact ⟨hp, by simpa using ht, hf⟩

/-- `read_ood`'s post at the call of label 260, its `Ok`. -/
theorem ood_some {t t3 : Model.TState} {ood : List E × E} {lv lv' : List Hole} {regs : Reg → Word}
    {M m1 : MachineState} {n : Nat} (h10 : regs .x10 = V.sp + 1048#64) (h11 : regs .x11 = V.sp + 248#64)
    (h12 : (regs .x12).toNat = n) (h12' : regs .x12 = BitVec.ofNat 64 n)
    (hsome : (Model.readOodRust n 15).run t = some (ood, t3)) (h : ReadOodPost V.env t V.pbs lv regs M m1 lv') :
    ∃ bufs, lv'.Perm (bufs ++ lv) ∧ (∀ b ∈ bufs, b ∉ lv) ∧
      EVecAtH m1 (V.sp + 1048#64) (ood.1.map Model.limbs) bufs ∧
      m1.getMem (V.sp + 1048#64) = BitVec.ofNat 64 n ∧ EAtH m1 (V.sp + 1072#64) (Model.limbs ood.2) ∧
      TranscriptAtH V.env m1 (V.sp + 248#64) t3 V.pbs ∧
      proofAddr m1 (V.sp + 248#64) = proofAddr M (V.sp + 248#64) := by
  unfold ReadOodPost at h
  rw [h12, hsome] at h
  obtain ⟨bufs, hp, hn, hv, hc, he, ht, hq⟩ := h
  rw [h10] at hv hc he
  rw [h11] at ht hq
  rw [h12'] at hc
  simp only [GenF.Layouts.VecEE.f0, GenF.Layouts.VecEE.f1, GenF.Layouts.Vec.cap, BitVec.add_zero, Nat.add_zero,
    addK_addK, Nat.reduceAdd] at hv hc he
  exact ⟨bufs, hp, hn, hv, hc, he, ht, hq⟩

/-- **The OOD point's `Vec`** of `n` coordinates, capacity `n`, at `a`: its length word, its elements' limbs from
the pointer, its buffer. -/
theorem ood_vec {M : MachineState} {a : Word} {zs : List E} {bs : List Hole} {n : Nat}
    (h : EVecAtH M a (zs.map Model.limbs) bs) (hl : zs.length = n) (hn : n < 2 ^ 32)
    (hc : M.getMem a = BitVec.ofNat 64 n) :
    M.getMem (a + 16#64) = BitVec.ofNat 64 n ∧ EListAtH M (M.getMem (a + 8#64)) (zs.map Model.limbs) ∧
      BufH (M.getMem (a + 8#64)) (16 * n) bs := by
  obtain ⟨cap, ptr, buf, ebs, hc', hp, hlen, hle, hc64, hp64, hbuf, hebs, hel, hbs⟩ := h
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero,
    List.length_map, hl, GenF.Layouts.E.byteSize] at hc' hp hlen hle hp64 hbuf hebs
  rw [hc] at hc'
  have hcn : cap = n := by
    have := congrArg BitVec.toNat hc'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hc64] at this
    exact this.symm
  subst hcn
  have hbA : bs = buf := by
    rw [hbs]
    have : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
      exact (hel k (by simp only [List.length_map, hl]; omega) hk).2
    rw [this, List.append_nil]
  subst hbA
  rw [hp]
  refine ⟨hlen, ⟨by simp only [List.length_map, hl, GenF.Layouts.E.byteSize]; omega, fun k hk => ?_⟩, hbuf⟩
  exact (hel k hk (by rw [hebs]; simpa [hl] using hk)).1

/-- **`E488` after `read_ood`'s `Err`** (labels 265, 336 to 339): the callee's result forwarded into the slot. -/
theorem ood_err (hO : Ok V L need) {v : Cut.V} {k : Bk} {lv lv' : List Hole} {r regs : Reg → Word}
    {M m1 : MachineState} {τ : Nat} {g' : LHeap}
    (hfr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M)
    (hc : FrameW (W260 V lv) M m1) (hst : V.env.Static m1) (hcd : m1.code = M.code)
    (hheap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL ++ k.bH) 4 (alignSize 48))
    (hτ : HeapPre V.env.alloc lv [] τ M)
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 4 + alignSize 48)
    (hrun : Cut.RunA V.bc V.pi V.pf v)
    (hcm : (Model.TM.commit (Model.stackShape v.l.stackLog v.rate).1 (Model.stackShape v.l.stackLog v.rate).2).run
      v.t1 = some (v.root, v.t2)) (hn2F : ¬ nextScalarsFail 2 v.t1)
    (hl3 : Cut.LayAt V.R0 m1 v.l k.bL)
    (hrows : Cut.RowsBuf M (r .x24) (Cut.rowsOf v.ann) k.bR) (hann : Cut.AnnBuf (r .x26) (r .x27) k.bA)
    (hhv : Cut.HalvesBuf (r .x21) (r .x8) k.bH)
    (h25 : r .x25 = Cut.allocW V.env) (h20 : r .x20 = Cut.allocW V.env + 8#64)
    (hA' : AllocAt V.env.alloc m1 g' lv') (hP' : PostRel lv [] τ (readOodP v.l.stackLog) lv') (hperm : lv'.Perm lv)
    (hnone : (Model.readOodRust v.l.stackLog 15).run v.t2 = none) (hnf : ¬ readOodFail v.l.stackLog v.t2)
    (h2 : regs .x2 = V.sp) (h25' : regs .x25 = r .x25) (h20' : regs .x20 = r .x20)
    (h26 : regs .x26 = r .x26) (h27 : regs .x27 = r .x27) (h24 : regs .x24 = r .x24) (h21 : regs .x21 = r .x21)
    (h8 : regs .x8 = r .x8) (v8 v16 : Word) :
    V.on E488 lv' regs (((m1.setMem (V.R0 .x10) 18446744073709551615#64).setMem (V.R0 .x10 + 8#64) v8).setMem
      (V.R0 .x10 + 16#64) v16) k.bA k.bR k.bL k.bH := by
  have hfr1 := hO.fr_call hfr hc (w260_out hO) (heapAt_sub hheap) h2 hst hcd
  have hH := heapAt_err (j' := 5) hheap hτ hbud hA' hP' hperm (Cut.spentTo_succ (Cut.RunA.walkCosts_get4 hrun))
  obtain ⟨f, h, t⟩ := hO.err3 hfr1 hH rfl 18446744073709551615#64 v8 v16
  refine ⟨⟨f, t.trans rfl, Cut.errFin_ood hrun hcm hnone hnf hn2F⟩, by rw [h26, h27]; exact hann,
    by rw [h24]; exact hrows.2.1, ⟨v.l, ?_⟩, by rw [h21, h8]; exact hhv, ⟨h25'.trans h25, h20'.trans h20⟩,
    ⟨5, alignSize 48, h⟩⟩
  unfold Cut.LayAt at hl3 ⊢
  refine Multilinear.ExtendClaims.layout_move hl3 (fun o ho _ => hO.out_keep3 _ _ _ ?_)
    (fun y hy => hO.out_keep3 _ _ _ ?_)
  · have hfrn := hO.frn
    rw [hO.sl_eq, addK_addK, hO.sl_toNat (by omega)]; omega
  · exact heapAt_lt_top hO hH (fun b hb => by simp [hb]) y hy

/-- **The Model's values past `read_ood`.** -/
def vOod (v : Cut.V) (ood : List E × E) (t3 : Model.TState) : Cut.V := { v with ood := ood, t3 := t3 }

/-- **`S273` after `read_ood`'s `Ok`** (labels 261 to 272): the point's capacity, pointer and value stored in the
frame, the halves' capacity at `sp + 0xa8`, from the call's post at `m1`. -/
theorem ood_ok (hO : Ok V L need) {v : Cut.V} {k : Bk} {lv lv' bufs : List Hole} {r regs : Reg → Word}
    {M m1 : MachineState} {ood : List E × E} {t3 : Model.TState} {τ : Nat} {g' : LHeap}
    (hfr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M)
    (hc : FrameW (W260 V lv) M m1) (hst : V.env.Static m1) (hcd : m1.code = M.code)
    (hheap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL ++ k.bH) 4 (alignSize 48))
    (hτ : HeapPre V.env.alloc lv [] τ M)
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 4 + alignSize 48)
    (hrun : Cut.RunA V.bc V.pi V.pf v)
    (hcm : (Model.TM.commit (Model.stackShape v.l.stackLog v.rate).1 (Model.stackShape v.l.stackLog v.rate).2).run
      v.t1 = some (v.root, v.t2)) (hn2F : ¬ nextScalarsFail 2 v.t1)
    (hro : (Model.readOodRust v.l.stackLog 15).run v.t2 = some (ood, t3))
    (hann : Cut.AnnBuf (r .x26) (r .x27) k.bA)
    (hhv : Cut.HalvesBuf (r .x21) (r .x8) k.bH)
    (h25 : r .x25 = Cut.allocW V.env) (h20 : r .x20 = Cut.allocW V.env + 8#64)
    (hl3 : Cut.LayAt V.R0 m1 v.l k.bL) (hr3 : Cut.RowsBuf m1 (r .x24) (Cut.rowsOf v.ann) k.bR)
    (hw3 : Cut.PubWords V.pi V.R0 m1) (hd3 : DigestAtH m1 (Cut.sl V.R0 0x260) v.root)
    (h903 : m1.getMem (Cut.sl V.R0 0x90) = BitVec.ofNat 64 v.rate)
    (hA' : AllocAt V.env.alloc m1 g' lv') (hP' : PostRel lv [] τ (readOodP v.l.stackLog) lv')
    (hperm : lv'.Perm (bufs ++ lv)) (hnew : ∀ b ∈ bufs, b ∉ lv)
    (hvec : EVecAtH m1 (V.sp + 1048#64) (ood.1.map Model.limbs) bufs)
    (hcap : m1.getMem (V.sp + 1048#64) = BitVec.ofNat 64 v.l.stackLog)
    (hval : EAtH m1 (V.sp + 1072#64) (Model.limbs ood.2))
    (htr : TranscriptAtH V.env m1 (V.sp + 248#64) t3 V.pbs)
    (hpa : proofAddr m1 (V.sp + 248#64) = V.R0 .x13)
    (h2 : regs .x2 = V.sp) (h23' : regs .x23 = V.R0 .x10) (h25' : regs .x25 = r .x25) (h20' : regs .x20 = r .x20)
    (h26 : regs .x26 = r .x26) (h27 : regs .x27 = r .x27) (h24 : regs .x24 = r .x24) (h21 : regs .x21 = r .x21)
    (h19 : regs .x19 = 18446744073709551615#64) (h22 : regs .x22 = m1.getMem (V.sp + 1064#64)) :
    S273 V (vOod v ood t3) { k with bO := bufs } lv' regs
      (((((m1.setMem (V.sp + 160#64) (m1.getMem (V.sp + 1048#64))).setMem (V.sp + 152#64)
        (m1.getMem (V.sp + 1056#64))).setMem (V.sp + 168#64) (r .x8)).setMem (V.sp + 128#64)
        (m1.getMem (V.sp + 1072#64))).setMem (V.sp + 120#64) (m1.getMem (V.sp + 1080#64))) := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hstk := hrun.stk
  have hl := Cut.readOod_length hro
  obtain ⟨hlen, hel, hbuf⟩ := ood_vec hvec hl (by omega) hcap
  simp only [addK_addK, Nat.reduceAdd] at hlen hel hbuf
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero, addK_addK, Nat.reduceAdd] at hval
  have hH := heapAt_call (j' := 5) hheap hτ hbud hA' hP' hperm hnew
    (Cut.spentTo_succ (Cut.RunA.walkCosts_get4 hrun))
  have W5 : FrameW (fun a => (V.sp.toNat + 120 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 136) ∨
      (V.sp.toNat + 152 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 176)) m1
      (((((m1.setMem (V.sp + 160#64) (m1.getMem (V.sp + 1048#64))).setMem (V.sp + 152#64)
        (m1.getMem (V.sp + 1056#64))).setMem (V.sp + 168#64) (r .x8)).setMem (V.sp + 128#64)
        (m1.getMem (V.sp + 1072#64))).setMem (V.sp + 120#64) (m1.getMem (V.sp + 1080#64))) := by
    refine (((((FrameW.refl _ _).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_ <;>
      (rw [hO.sl_toNat (by decide)]; omega)
  have hW5 : ∀ a : Word, ((V.sp.toNat + 120 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 136) ∨
      (V.sp.toNat + 152 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 176)) →
      V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := fun a ha => by omega
  have hB : Multilinear.ExtendClaims.BK m1 _ (k.bA ++ k.bR ++ k.bL ++ k.bH ++ bufs) := bk_stk hH W5 fun a ha => by
    omega
  have hfr1 := hO.fr_call hfr hc (w260_out hO) (heapAt_sub hheap) h2 hst hcd
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have hT1 : Cut.Tr V.env V.pbs V.R0 m1 t3 := ⟨etA ▸ htr, etA ▸ hpa⟩
  have hT5 := hO.tr_keep hT1 W5 fun a ha => ⟨by omega, by omega, by omega⟩
  have kw : ∀ o, (o + 8 ≤ 120 ∨ 136 ≤ o ∧ o + 8 ≤ 152 ∨ 176 ≤ o) → o + 8 ≤ 0x5b8 →
      (((((m1.setMem (V.sp + 160#64) (m1.getMem (V.sp + 1048#64))).setMem (V.sp + 152#64)
        (m1.getMem (V.sp + 1056#64))).setMem (V.sp + 168#64) (r .x8)).setMem (V.sp + 128#64)
        (m1.getMem (V.sp + 1072#64))).setMem (V.sp + 120#64) (m1.getMem (V.sp + 1080#64))).getMem
        (V.sp + BitVec.ofNat 64 o) = m1.getMem (V.sp + BitVec.ofNat 64 o) := fun o h1 h2 =>
    W5 _ fun h => by simp only at h; rw [hO.sl_toNat (by omega)] at h; omega
  refine ⟨hO.fr_stk hfr1 W5 hW5 h2 (V.env.static_frameW hst W5 fun a ha => .inr (by omega))
      (by simp only [MachineState.code_setMem]), ⟨hrun.ns, hrun.checks, hrun.built, hrun.stk, hrun.ns8F⟩,
    by exact hcm, by exact hro, by exact hn2F, h23', ⟨h25'.trans h25, h20'.trans h20⟩,
    by rw [h26, h27]; exact hann, ?_, ?_, hO.words_keep hw3 W5 fun a ha => by omega, hT5, ?_, ?_,
    by rw [h21]; exact ⟨rfl, hhv.2⟩, ?_, h19, ?_, ?_, heapAt_stk hH W5 fun a ha => by omega⟩
  · rw [h24]
    refine hr3.keep hB.left.left.left.right ?_
    obtain ⟨-, hbuf', -⟩ := hr3
    rcases hbuf' with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
    · omega
    · have := heapAt_bnd hH b (by simp [hbe])
      have := le_alignSize 48
      omega
  · rw [hO.sl_eq] at h903 ⊢; rw [kw _ (by omega) (by omega)]; exact h903
  · unfold Cut.LayAt at hl3 ⊢
    refine Multilinear.ExtendClaims.layout_move hl3 (fun o ho _ => W5 _ ?_) hB.left.left.right
    beta_reduce
    rw [hO.sl_eq, addK_addK, hO.sl_toNat (o := 1264 + o) (by omega)]; omega
  · rw [hO.sl_eq] at hd3 ⊢
    exact Rv64mc.Proof.Transcript.digest_keep hd3 fun y h1 h2 => W5 y fun h => by
      rw [toNat_alignToDword, hO.sl_toNat (by decide)] at h1; omega
  · rw [hO.sl_eq]
    simp (config := { decide := true }) only [getMem_sl_ne, MachineState.getMem_setMem_eq]
    exact hhv.1
  · rw [h22, hlen, vOod, hl]
  · have hE := Cut.elist_keep (M' := (((((m1.setMem (V.sp + 160#64) (m1.getMem (V.sp + 1048#64))).setMem
      (V.sp + 152#64) (m1.getMem (V.sp + 1056#64))).setMem (V.sp + 168#64) (r .x8)).setMem (V.sp + 128#64)
      (m1.getMem (V.sp + 1072#64))).setMem (V.sp + 120#64) (m1.getMem (V.sp + 1080#64))))
      hel (by simpa [hl] using hbuf) fun y ⟨b, hb, hm⟩ => hB y ⟨b, List.mem_append_right _ hb, hm⟩
    rw [hO.sl_eq, hO.sl_eq, hO.sl_eq, hO.sl_eq]
    simp (config := { decide := true }) only [getMem_sl_ne, MachineState.getMem_setMem_eq, vOod]
    exact ⟨by rw [hcap, hl], by rw [hl]; omega, hE, by rw [hl]; exact hbuf, hval.1, hval.2⟩

set_option maxHeartbeats 360000 in -- one executor run over `read_ood`'s call, then the post's two Model cases
set_option rv_sym.heap true in
/-- **Labels 257 to 272, 336 to 339**: from `S257`, `read_ood`, to `E488` (its `Err`) or `S273`. -/
theorem segOod (hO : Ok V L need) (hK : ∀ v k lv r M, S273 V v k lv r M → At V 546 r M) (hE : KE488 V)
    (v : Cut.V) (k : Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) (hS : S257 V v k lv r M) :
    At V 514 r M := by
  obtain ⟨hfr, hrun, hcm, hn2F, h23, ⟨h25, h20⟩, hann, hrows, h90, hwords, htr, hlay, hroot, hhv, h12, hheap⟩ := hS
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nR, hro, hnR⟩ := hO.callees.readOod
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hst : V.env.Static M := hfr.static
  have hpre := hO.fx.pre
  have hblk : ∀ b ∈ V.pbs, b ∈ V.live ∧ InHeapB V.env b := fun b hb =>
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 b (List.mem_append_right _ hb)
  have hq13 := hpre.2.2.2.2.2.1
  rw [hO.fx.r0sp] at hq13
  unfold OnCallerStack at hq13
  simp only [GenF.Layouts.Proof.byteSize] at hq13
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e1048 := hO.sl_toNat (o := 1048) (by decide)
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have hab : ∀ b ∈ V.pbs, (BitVec.ofNat 64 b.addr).toNat + b.size ≤ V.env.alloc.top := fun b hb => by
    have := (hblk b hb).2; unfold InHeapB at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have htA : TranscriptAtH V.env M (V.sp + 248#64) v.t2 V.pbs := etA ▸ htr.at_
  have hq : M.getMem (V.sp + 576#64) = V.R0 .x13 := by
    have := htr.proof; rw [etA] at this; unfold proofAddr at this; rwa [addK_addK] at this
  obtain ⟨τ, hτ, hbud⟩ := hheap.budget
  have hlv : ∀ b ∈ V.pbs, b ∈ lv := fun b hb =>
    hheap.perm.symm.subset (List.mem_append_right _ (hblk b hb).1)
  have hroom : τ + readOodP v.l.stackLog ≤ V.τ + walkP V.bc V.pi V.pf := by
    have h4 := Cut.RunA.walkCosts_get4 hrun
    have := Cut.budget_call hbud hheap.charged (Cut.walkCosts_lt_length h4)
    rwa [Cut.walkCosts_getElem h4] at this
  have hsl' : (BitVec.ofNat 64 v.l.stackLog).toNat = v.l.stackLog := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hrun.stk; omega)]
  clear htr
  have stash : True → Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL ++ k.bH) 4
      (alignSize 48) ∧ Cut.LayAt V.R0 M v.l k.bL ∧ Cut.RowsBuf M (r .x24) (Cut.rowsOf v.ann) k.bR ∧
      Cut.PubWords V.pi V.R0 M ∧ DigestAtH M (Cut.sl V.R0 0x260) v.root ∧
      M.getMem (Cut.sl V.R0 0x90) = BitVec.ofNat 64 v.rate :=
    fun _ => ⟨hheap, hlay, hrows, hwords, hroot, h90⟩
  clear hheap hlay hrows hwords hroot h90
  unfold At Layout.Frame.At
  have hR := And.intro h2 (And.intro h23 h12)
  rv_introT hR
  rv_symTH hp stop [546, 976] with [hL, hnR] using [hro v.t2 V.pbs lv [] τ]
  · rw [hq]; simp only [GenF.Layouts.Proof.byteSize]
    refine .inr ⟨inWindow_iff.2 (.inr ⟨?_, ?_⟩), .inr ?_⟩ <;> (try simp only [BitVec.toNat_ofNat]) <;> omega
  · exact fun b hb => .inl (by have := hab b hb; rw [e248]; omega)
  · exact .inr (.inl ⟨.inr (by rw [e248]; omega), .inr (by rw [e248]; omega)⟩)
  · rw [hq]; exact .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩)
  · exact .inr (.inl ⟨.inr (by rw [e1048]; omega), .inr (by rw [e1048]; omega)⟩)
  · exact fun b hb => .inl (by have := hab b hb; rw [e1048]; omega)
  · exact hτ
  · intro fr st r' m' hs hacc
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x12, hsl'] at hs
    refine hO.hstop fr st r' m' ⟨hs.1, ?_⟩ hacc
    rcases hs.2 with h | h
    · -- Budget note: `read_ood`'s `HeapStop` goes to `¬ Room` for `walkP`, by `Cut.budget_call` at `j = 4`
      -- (`RunA.walkCosts_get4`).
      exact .inl fun hR => h (by unfold Room at hR ⊢; omega)
    · -- Budget note: `read_ood`'s `Fail` at `t2` is `walkFail`'s disjunct after the commit.
      exact .inr (.inr ⟨_, _, hrun.ann_eq, .inr ⟨_, _, hcm, .inl h⟩⟩)
  all_goals obtain ⟨g', lv', hA', hP', hpost⟩ := hret1_16
  all_goals simp only [hsl'] at hP'
  all_goals have hc1 : FrameW (W260 V lv) M m1 := hret1_14
  all_goals obtain ⟨hheap, hlay, hrows, hwords, hroot, h90⟩ := stash trivial
  all_goals obtain ⟨hl3, hr3, hw3, hd3, h903⟩ := ood_keep hO hheap hlay hrows hwords hroot h90 hc1
  all_goals rcases hro2 : (Model.readOodRust v.l.stackLog 15).run v.t2 with _ | ⟨ood, t3⟩
  all_goals try (obtain ⟨hperm, htag, hnf⟩ := ood_none (V := V) rfl (by exact hsl') hro2 hpost
                 first
                 | exact absurd htag hc
                 | exact hE _ _ _ _ lv' _ _ (ood_err hO hfr hc1 hret1_15 hret1_17 hheap hτ hbud hrun hcm hn2F hl3
                     hrows hann hhv h25 h20 hA' hP' hperm hro2 hnf (Tactic.rf_get_x2 ..) (Tactic.rf_get_x25 ..)
                     (Tactic.rf_get_x20 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x24 ..)
                     (Tactic.rf_get_x21 ..) (Tactic.rf_get_x8 ..) _ _))
  all_goals obtain ⟨bufs, hperm, hnew, hvec, hcap, hval, htr', hpa⟩ :=
              ood_some (V := V) rfl rfl (by exact hsl') rfl hro2 hpost
  all_goals try (exfalso; have h1 := congrArg BitVec.toNat (hcap.symm.trans hc)
                 rw [hsl'] at h1; have := hrun.stk; simp only [BitVec.toNat_ofNat] at h1; omega)
  have hq' : proofAddr M (V.sp + 248#64) = V.R0 .x13 := by unfold proofAddr; rw [addK_addK]; exact hq
  exact hK _ _ lv' _ _ (ood_ok hO hfr hc1 hret1_15 hret1_17 hheap hτ hbud hrun hcm hn2F hro2 hann hhv h25 h20 hl3
    hr3 hw3 hd3 h903 hA' hP' hperm hnew hvec hcap hval htr' (hpa.trans hq') (Tactic.rf_get_x2 ..)
    (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x26 ..)
    (Tactic.rf_get_x27 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x19 ..)
    (Tactic.rf_get_x22 ..))

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.w260_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.w260_out

/-- info: 'Rv64mc.ProofF.Walk.ood_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ood_keep

/-- info: 'Rv64mc.ProofF.Walk.ood_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ood_none

/-- info: 'Rv64mc.ProofF.Walk.ood_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ood_some

/-- info: 'Rv64mc.ProofF.Walk.ood_vec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ood_vec

/-- info: 'Rv64mc.ProofF.Walk.ood_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ood_err

/-- info: 'Rv64mc.ProofF.Walk.ood_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ood_ok

/-- info: 'Rv64mc.ProofF.Walk.segOod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.segOod

end Rv64mc.ProofF.Walk
