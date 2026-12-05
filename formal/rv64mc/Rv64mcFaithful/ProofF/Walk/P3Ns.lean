/-
  Rv64mcFaithful.ProofF.Walk.P3Ns

  **P3's commit** (labels 232 to 256, 332 to 335): from `S232`, `next_scalars(2)` (236); its `Err` forwarded into the
  slot (to `E498`); else the halves' `Vec` read (its length `2`, so neither panic 1323 nor 1329), the rate stored at
  `sp + 0x90`, the root `Digest::from_halves` makes stored at `sp + 0x260` (253 to 256), the stack's log in `a2`, to
  `S257`.

  ## Main definitions

  * `S257`
  * `cmOf`, `W236`, `vN2`, `N2Post`

  ## Main results

  * `halves_data`, `digest_words`, `commit_run`, `segN2`
  * `tr_cm`, `n2_keep`, `ne_of_toNat_lt`, `n2_buf`, `n2_ok`, `n2_err`, `n2_none`, `n2_some`
-/

import Rv64mcFaithful.ProofF.Walk.P3Front
import Rv64mc.Proof.Merkle.HashLeafP

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Walk.Cut (E498 Bk)
open Rv64mc.ProofF.Layout.Tables (getMem_sl_ne)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The halves' `Vec`** of two scalars, capacity `4`, at `a`: its length word `2`, its buffer, its limbs. -/
theorem halves_data {M : MachineState} {a : Word} {vs : List E} {bs : List Hole}
    (h : EVecAtH M a (vs.map Model.limbs) bs) (hl : vs.length = 2)
    (hc : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 4#64) :
    M.getMem (a + 16#64) = 2#64 ∧ Cut.HalvesBuf (M.getMem (a + 8#64)) (M.getMem a) bs ∧
      M.getMem (M.getMem (a + 8#64)) = (Model.limbs (vs.getD 0 0)).1 ∧
      M.getMem (M.getMem (a + 8#64) + 8#64) = (Model.limbs (vs.getD 0 0)).2 ∧
      M.getMem (M.getMem (a + 8#64) + 16#64) = (Model.limbs (vs.getD 1 0)).1 ∧
      M.getMem (M.getMem (a + 8#64) + 24#64) = (Model.limbs (vs.getD 1 0)).2 := by
  obtain ⟨cap, ptr, buf, ebs, hc', hp, hlen, hle, hc64, hp64, hbuf, hebs, hel, hbs⟩ := h
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero,
    List.length_map, hl] at hc hc' hp hlen hp64 hbuf
  rw [hc] at hc'
  have hc4 : cap = 4 := by
    have := congrArg BitVec.toNat hc'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt hc64] at this
    exact this.symm
  subst hc4
  have hbA : bs = buf := by
    rw [hbs]
    have : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
      exact (hel k (by have := hebs; simp only [List.length_map, hl] at this; omega) hk).2
    rw [this, List.append_nil]
  subst hbA
  have e : ∀ k (hk : k < 2), EAtH M (ptr + BitVec.ofNat 64 (16 * k)) (Model.limbs (vs.getD k 0)) := fun k hk => by
    have he := (hel k (by simp [hl]; omega) (by rw [hebs]; simp [hl]; omega)).1
    simp only [GenF.Layouts.E.byteSize, List.getElem_map] at he
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact he
  have e0 := e 0 (by decide)
  have e1 := e 1 (by decide)
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero, Nat.mul_zero, Nat.mul_one,
    BitVec.add_assoc, BitVec.reduceAdd] at e0 e1
  rw [hp]
  exact ⟨hlen, ⟨hc, hbuf⟩, e0.1, e0.2, e1.1, e1.2⟩

/-- **The root's bytes** from its four words stored at an aligned `a`. -/
theorem digest_words {M : MachineState} {a : Word} {w0 w1 w2 w3 : Word} (ha : a.toNat % 8 = 0)
    (hn : a.toNat + 32 < 2 ^ 64) (h0 : M.getMem a = w0) (h1 : M.getMem (a + 8#64) = w1)
    (h2 : M.getMem (a + 16#64) = w2) (h3 : M.getMem (a + 24#64) = w3) :
    DigestAtH M a (Model.digestFromHalvesRust (w0, w1) (w2, w3)) := by
  have hw : WordsAt M a [w0, w1, w2, w3] := ⟨by simp; omega, fun j hj => by
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · simpa using h0
    · exact h1
    · exact h2
    · exact h3⟩
  refine ⟨by simp [Model.digestFromHalvesRust, Model.length_toLeBytes], ?_, fun k hk => ?_⟩
  · simp [Model.digestFromHalvesRust, Model.length_toLeBytes]; omega
  · have hk' : k < 8 * [w0, w1, w2, w3].length := by
      simp [Model.digestFromHalvesRust, Model.length_toLeBytes] at hk; simp; omega
    exact Rv64mc.Proof.Merkle.HashLeafP.bytes_of_words hw ha hk'

/-- The transcript after `commit`: `next_scalars(2)`'s, with the root kept as a ghost. -/
def cmOf (h w : Nat) (hv : List E) (t : Model.TState) : Model.TState :=
  { t with roots := t.roots ++ [(LeanVM.Protocol.KeccakHash.digestFromHalves (hv.getD 0 0, hv.getD 1 0), h, w)] }

theorem commit_run {h w : Nat} {t0 t1 : Model.TState} {hv : List E}
    (h1 : (Model.TM.nextScalars 2).run t0 = some (hv, t1)) :
    (Model.TM.commit h w).run t0 =
      some (Model.digestFromHalvesRust (Model.limbs (hv.getD 0 0)) (Model.limbs (hv.getD 1 0)), cmOf h w hv t1) := by
  unfold Model.TM.commit
  rw [StateT.run_bind, h1]
  rfl

/-- `TranscriptAtH` does not read the ghost roots. -/
theorem tr_cm {env : EnvH} {M : MachineState} {a : Word} {h w : Nat} {hv : List E} {t : Model.TState}
    {bs : List Hole} (ht : TranscriptAtH env M a t bs) : TranscriptAtH env M a (cmOf h w hv t) bs :=
  ⟨ht.1, ht.2, ht.3, ht.4, ht.5, ht.6, ht.7, ht.8, ht.9, ht.10⟩

/-- **Label 257**: past the commit (`RunA` at `v`, the commit's run to `v.root`, `v.t2`), the rate at `sp + 0x90`,
the root at `sp + 0x260`, the halves' buffer in `s5` (capacity `s0`), the stack's log in `a2`; `S232`'s registers
and buffers. -/
structure S257 (V : Ent) (v : Cut.V) (k : Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop where
  fr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M
  run : Cut.RunA V.bc V.pi V.pf v
  commit : (Model.TM.commit (Model.stackShape v.l.stackLog v.rate).1 (Model.stackShape v.l.stackLog v.rate).2).run
    v.t1 = some (v.root, v.t2)
  ns2F : ¬ nextScalarsFail 2 v.t1
  slot : r .x23 = V.R0 .x10
  alloc : r .x25 = Cut.allocW V.env ∧ r .x20 = Cut.allocW V.env + 8#64
  ann : Cut.AnnBuf (r .x26) (r .x27) k.bA
  rows : Cut.RowsBuf M (r .x24) (Cut.rowsOf v.ann) k.bR
  rate : M.getMem (Cut.sl V.R0 0x90) = BitVec.ofNat 64 v.rate
  words : Cut.PubWords V.pi V.R0 M
  transcript : Cut.Tr V.env V.pbs V.R0 M v.t2
  layout : Cut.LayAt V.R0 M v.l k.bL
  root : DigestAtH M (Cut.sl V.R0 0x260) v.root
  halves : Cut.HalvesBuf (r .x21) (r .x8) k.bH
  a2 : r .x12 = BitVec.ofNat 64 v.l.stackLog
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL ++ k.bH) 4 (alignSize 48)

/-- **`next_scalars(2)`'s write set** at the call of label 236: its stack, the slot at `sp + 0x418`, the
transcript, the allocator's static and the free heap. -/
abbrev W236 (V : Ent) (lv : List Hole) : Word → Prop :=
  MayWriteH V.env.stackLimit V.env.alloc lv [] V.sp (fun a =>
    (V.sp + 1048#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 1048#64).toNat + GenF.Layouts.ResultVecE.byteSize ∨
      (V.sp + 248#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 248#64).toNat + GenF.Layouts.Transcript.byteSize)

/-- **What `S232` keeps across `next_scalars(2)`**: the layout, the rows, the public input's words. -/
theorem n2_keep (hO : Ok V L need) {v : Cut.V} {k : Bk} {lv : List Hole} {r : Reg → Word} {M m1 : MachineState}
    (hheap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL) 3 (alignSize 48))
    (hlay : Cut.LayAt V.R0 M v.l k.bL) (hrows : Cut.RowsBuf M (r .x24) (Cut.rowsOf v.ann) k.bR)
    (hwords : Cut.PubWords V.pi V.R0 M) (hc : FrameW (W236 V lv) M m1) :
    Cut.LayAt V.R0 m1 v.l k.bL ∧ Cut.RowsBuf m1 (r .x24) (Cut.rowsOf v.ann) k.bR ∧ Cut.PubWords V.pi V.R0 m1 := by
  have hfrn := hO.frn
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e1048 := hO.sl_toNat (o := 1048) (by decide)
  have hout : ∀ a : Word, (V.sp + 1048#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 1048#64).toNat +
      GenF.Layouts.ResultVecE.byteSize ∨ (V.sp + 248#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 248#64).toNat +
      GenF.Layouts.Transcript.byteSize → V.sp.toNat ≤ a.toNat := fun a ha => by rw [e248, e1048] at ha; omega
  have hB : Multilinear.ExtendClaims.BK M m1 (k.bA ++ k.bR ++ k.bL) := fun y hy => hc y (hO.mw_blk hheap hout hy)
  refine ⟨?_, ?_, hO.words_keep hwords hc fun a ha => ?_⟩
  · unfold Cut.LayAt at hlay ⊢
    rw [hO.sl_eq] at hlay ⊢
    refine Multilinear.ExtendClaims.layout_move hlay (fun o ho _ => hc _ (hO.mw_frame ?_ ?_)) hB.right
    · rw [addK_addK, hO.sl_toNat (o := 1264 + o) (by omega)]; omega
    · rw [addK_addK, e248, e1048, hO.sl_toNat (o := 1264 + o) (by omega)]
      simp only [GenF.Layouts.ResultVecE.byteSize, GenF.Layouts.Transcript.byteSize]; omega
  · refine hrows.keep hB.left.right ?_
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
    · rw [e248, e1048] at ha; simp only [GenF.Layouts.ResultVecE.byteSize, GenF.Layouts.Transcript.byteSize] at ha
      omega
    · omega
    · omega

/-- A word below another is not it. -/
theorem ne_of_toNat_lt {x y : Word} (h : x.toNat < y.toNat) : x ≠ y := fun he => by rw [he] at h; omega

/-- **The halves' buffer after `next_scalars(2)`'s `Ok`**: the length `2`, the capacity `4`, the buffer in the heap
and 8-aligned, the heap past entry 3 of `walkCosts`. -/
theorem n2_buf {v : Cut.V} {own lv lv' bufs : List Hole} {M m1 : MachineState} {τ : Nat}
    {g' : LHeap} {hv : List E} {t2 : Model.TState}
    (hheap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own 3 (alignSize 48))
    (hτ : HeapPre V.env.alloc lv [] τ M)
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 3 + alignSize 48)
    (hrun : Cut.RunA V.bc V.pi V.pf v) (hA' : AllocAt V.env.alloc m1 g' lv')
    (hP' : PostRel lv [] τ (collectP 2) lv') (hns2 : (Model.TM.nextScalars 2).run v.t1 = some (hv, t2))
    (hperm : lv'.Perm (bufs ++ lv)) (hnew : ∀ b ∈ bufs, b ∉ lv)
    (hvec : ResultVecEAt m1 (V.sp + 1048#64) (some (hv.map Model.limbs)) bufs)
    (hcap : m1.getMem (V.sp + 1048#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap 2)) :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' m1 (own ++ bufs) 4 (alignSize 48) ∧
      m1.getMem (V.sp + 1064#64) = 2#64 ∧ m1.getMem (V.sp + 1048#64) = 4#64 ∧
      BufH (m1.getMem (V.sp + 1056#64)) (16 * 4) bufs ∧
      V.env.alloc.bottom ≤ (m1.getMem (V.sp + 1056#64)).toNat ∧
      (m1.getMem (V.sp + 1056#64)).toNat + 64 ≤ V.env.alloc.top ∧ (m1.getMem (V.sp + 1056#64)).toNat % 8 = 0 ∧
      m1.getMem (m1.getMem (V.sp + 1056#64)) = (Model.limbs (hv.getD 0 0)).1 ∧
      m1.getMem (m1.getMem (V.sp + 1056#64) + 8#64) = (Model.limbs (hv.getD 0 0)).2 ∧
      m1.getMem (m1.getMem (V.sp + 1056#64) + 16#64) = (Model.limbs (hv.getD 1 0)).1 ∧
      m1.getMem (m1.getMem (V.sp + 1056#64) + 24#64) = (Model.limbs (hv.getD 1 0)).2 := by
  have hl2 := Model.Returns.nextScalars 2 _ _ _ hns2
  have hc4 : m1.getMem (V.sp + 1048#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 4#64 := by rw [hcap]; rfl
  obtain ⟨hlen, ⟨hcap4, hbuf⟩, l0, l1, l2, l3⟩ := halves_data hvec hl2 hc4
  simp only [addK_addK, Nat.reduceAdd] at hlen hbuf l0 l1 l2 l3
  have hH := heapAt_call (j' := 4) hheap hτ hbud hA' hP' hperm hnew
    (Cut.spentTo_succ (Cut.RunA.walkCosts_get3 hrun))
  refine ⟨hH, hlen, hcap4, hbuf, ?_⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
  · omega
  have hbI := (hH.fresh b (by simp [hbe])).2
  unfold InHeapB at hbI
  have := le_alignSize (16 * 4)
  exact ⟨by omega, by omega, by omega, l0, l1, l2, l3⟩

/-- **The Model's values past the commit**: the root from the halves `hv`, the transcript `t2` with the root kept. -/
def vN2 (v : Cut.V) (hv : List E) (t2 : Model.TState) : Cut.V :=
  { v with
    root := Model.digestFromHalvesRust (Model.limbs (hv.getD 0 0)) (Model.limbs (hv.getD 1 0))
    t2 := cmOf (Model.stackShape v.l.stackLog v.rate).1 (Model.stackShape v.l.stackLog v.rate).2 hv t2 }

/-- **`S257` after `next_scalars(2)`'s `Ok`** (labels 237 to 256): the rate stored at `sp + 0x90` and the halves'
four words at `sp + 0x260`, from the call's post at `m1`. -/
theorem n2_ok (hO : Ok V L need) {v : Cut.V} {k : Bk} {lv' bufs : List Hole} {r regs : Reg → Word}
    {M m1 : MachineState} {hv : List E} {t2 : Model.TState}
    (hfr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M) {lv : List Hole}
    (hc : FrameW (W236 V lv) M m1) (hsub : ∀ b ∈ V.live, b ∈ lv) (hst : V.env.Static m1) (hcd : m1.code = M.code)
    (hrun : Cut.RunA V.bc V.pi V.pf v) (hns2 : (Model.TM.nextScalars 2).run v.t1 = some (hv, t2))
    (h19 : r .x19 = Cut.rateOf v.ann) (hann : Cut.AnnBuf (r .x26) (r .x27) k.bA)
    (h25 : r .x25 = Cut.allocW V.env) (h20 : r .x20 = Cut.allocW V.env + 8#64)
    (hl3 : Cut.LayAt V.R0 m1 v.l k.bL) (hr3 : Cut.RowsBuf m1 (r .x24) (Cut.rowsOf v.ann) k.bR)
    (hw3 : Cut.PubWords V.pi V.R0 m1)
    (htr : TranscriptAtH V.env m1 (V.sp + 248#64) t2 V.pbs) (hpa : proofAddr m1 (V.sp + 248#64) = V.R0 .x13)
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' m1 (k.bA ++ k.bR ++ k.bL ++ bufs) 4 (alignSize 48))
    (hcap4 : m1.getMem (V.sp + 1048#64) = 4#64) (hbuf : BufH (m1.getMem (V.sp + 1056#64)) (16 * 4) bufs)
    (hhi : (m1.getMem (V.sp + 1056#64)).toNat + 64 ≤ V.env.alloc.top)
    (hal : (m1.getMem (V.sp + 1056#64)).toNat % 8 = 0)
    (l0 : m1.getMem (m1.getMem (V.sp + 1056#64)) = (Model.limbs (hv.getD 0 0)).1)
    (l1 : m1.getMem (m1.getMem (V.sp + 1056#64) + 8#64) = (Model.limbs (hv.getD 0 0)).2)
    (l2 : m1.getMem (m1.getMem (V.sp + 1056#64) + 16#64) = (Model.limbs (hv.getD 1 0)).1)
    (l3 : m1.getMem (m1.getMem (V.sp + 1056#64) + 24#64) = (Model.limbs (hv.getD 1 0)).2)
    (h2 : regs .x2 = V.sp) (h23 : regs .x23 = V.R0 .x10) (h25' : regs .x25 = r .x25) (h20' : regs .x20 = r .x20)
    (h26 : regs .x26 = r .x26) (h27 : regs .x27 = r .x27) (h24 : regs .x24 = r .x24)
    (h21 : regs .x21 = m1.getMem (V.sp + 1056#64)) (h8 : regs .x8 = m1.getMem (V.sp + 1048#64))
    (h12 : regs .x12 = m1.getMem (V.sp + 1432#64)) :
    S257 V (vN2 v hv t2) { k with bH := bufs } lv' regs
      ((((((m1.setMem (V.sp + 144#64) (r .x19)).setMem (V.sp + 608#64)
        ((m1.setMem (V.sp + 144#64) (r .x19)).getMem (m1.getMem (V.sp + 1056#64)))).setMem (V.sp + 616#64)
        ((m1.setMem (V.sp + 144#64) (r .x19)).getMem (m1.getMem (V.sp + 1056#64) + 8#64))).setMem (V.sp + 624#64)
        ((m1.setMem (V.sp + 144#64) (r .x19)).getMem (m1.getMem (V.sp + 1056#64) + 16#64))).setMem (V.sp + 632#64)
        ((m1.setMem (V.sp + 144#64) (r .x19)).getMem (m1.getMem (V.sp + 1056#64) + 24#64)))) := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e1048 := hO.sl_toNat (o := 1048) (by decide)
  have e144 := hO.sl_toNat (o := 144) (by decide)
  have hal16 : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  generalize hp : m1.getMem (V.sp + 1056#64) = p at *
  have ep : ∀ c : Nat, c < 64 → (p + BitVec.ofNat 64 c).toNat = p.toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  have hx : ∀ c : Nat, c < 64 → (m1.setMem (V.sp + 144#64) (r .x19)).getMem (p + BitVec.ofNat 64 c) =
      m1.getMem (p + BitVec.ofNat 64 c) := fun c hc =>
    MachineState.getMem_setMem_ne (ne_of_toNat_lt (by rw [ep c hc, e144]; omega))
  have hx0 := hx 0 (by decide)
  rw [BitVec.add_zero] at hx0
  rw [hx0, hx 8 (by decide), hx 16 (by decide), hx 24 (by decide), l0, l1, l2, l3]
  have W5 : FrameW (fun a => (V.sp.toNat + 144 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 152) ∨
      (V.sp.toNat + 608 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 640)) m1
      ((((((m1.setMem (V.sp + 144#64) (r .x19)).setMem (V.sp + 608#64) (Model.limbs (hv.getD 0 0)).1).setMem
        (V.sp + 616#64) (Model.limbs (hv.getD 0 0)).2).setMem (V.sp + 624#64) (Model.limbs (hv.getD 1 0)).1).setMem
        (V.sp + 632#64) (Model.limbs (hv.getD 1 0)).2)) := by
    refine (((((FrameW.refl _ _).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_ <;>
      first | (rw [e144]; omega) | (rw [hO.sl_toNat (by decide)]; omega)
  have hW5 : ∀ a : Word, ((V.sp.toNat + 144 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 152) ∨
      (V.sp.toNat + 608 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 640)) →
      V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := fun a ha => by omega
  have hout : ∀ a : Word, (V.sp + 1048#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 1048#64).toNat +
      GenF.Layouts.ResultVecE.byteSize ∨ (V.sp + 248#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 248#64).toNat +
      GenF.Layouts.Transcript.byteSize → V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := fun a ha => by
    rw [e248, e1048] at ha; simp only [GenF.Layouts.ResultVecE.byteSize, GenF.Layouts.Transcript.byteSize] at ha
    omega
  have hB : Multilinear.ExtendClaims.BK m1 _ (k.bA ++ k.bR ++ k.bL ++ bufs) := bk_stk hH W5 fun a ha => by omega
  have hfr1 := hO.fr_call hfr hc hout hsub h2 hst hcd
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have hT1 : Cut.Tr V.env V.pbs V.R0 m1 t2 := ⟨etA ▸ htr, etA ▸ hpa⟩
  have hT5 := hO.tr_keep hT1 W5 fun a ha => ⟨by omega, by omega, by omega⟩
  refine ⟨hO.fr_stk hfr1 W5 hW5 h2 (V.env.static_frameW hst W5 fun a ha => .inr (by omega))
      (by simp only [MachineState.code_setMem]), ⟨hrun.ns, hrun.checks, hrun.built, hrun.stk, hrun.ns8F⟩,
    commit_run hns2, Cut.not_nextScalarsFail_of_some hns2, h23, ⟨h25'.trans h25, h20'.trans h20⟩,
    by rw [h26, h27]; exact hann, ?_, ?_, hO.words_keep hw3 W5 fun a ha => by omega,
    ⟨tr_cm hT5.at_, hT5.proof⟩, ?_, ?_, by rw [h21, h8]; exact ⟨hcap4, hbuf⟩, ?_,
    heapAt_stk hH W5 fun a ha => by omega⟩
  · rw [h24]
    refine hr3.keep hB.left.left.right ?_
    obtain ⟨-, hbuf', -⟩ := hr3
    rcases hbuf' with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
    · omega
    · have := heapAt_bnd hH b (by simp [hbe])
      have := le_alignSize 48
      omega
  · rw [hO.sl_eq]
    simp (config := { decide := true }) only [getMem_sl_ne, MachineState.getMem_setMem_eq, h19, Cut.V.rate,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · unfold Cut.LayAt at hl3 ⊢
    refine Multilinear.ExtendClaims.layout_move hl3 (fun o ho _ => W5 _ ?_) hB.left.right
    beta_reduce
    rw [hO.sl_eq, addK_addK, hO.sl_toNat (o := 1264 + o) (by omega)]; omega
  · rw [hO.sl_eq]
    refine digest_words (by rw [hO.sl_toNat (by decide)]; omega) (by rw [hO.sl_toNat (by decide)]; omega) ?_ ?_ ?_ ?_
      <;> simp (config := { decide := true }) only [addK_addK, Nat.reduceAdd, getMem_sl_ne,
        MachineState.getMem_setMem_eq]
    all_goals rfl
  · rw [h12]
    have h8' := hl3.2.2.2.2.2.2.2.2.1
    rw [hO.sl_eq, addK_addK] at h8'
    simpa only [vN2, GenF.Layouts.Layout.stack_log, Nat.reduceAdd] using h8'

/-- **`E498` after `next_scalars(2)`'s `Err`** (labels 241, 332 to 335): the callee's result forwarded into the slot.
-/
theorem n2_err (hO : Ok V L need) {v : Cut.V} {k : Bk} {lv lv' : List Hole} {r regs : Reg → Word}
    {M m1 : MachineState} {τ : Nat} {g' : LHeap}
    (hfr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M)
    (hc : FrameW (W236 V lv) M m1) (hst : V.env.Static m1) (hcd : m1.code = M.code)
    (hheap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL) 3 (alignSize 48))
    (hτ : HeapPre V.env.alloc lv [] τ M)
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 3 + alignSize 48)
    (hrun : Cut.RunA V.bc V.pi V.pf v) (hl3 : Cut.LayAt V.R0 m1 v.l k.bL)
    (hrows : Cut.RowsBuf M (r .x24) (Cut.rowsOf v.ann) k.bR) (hann : Cut.AnnBuf (r .x26) (r .x27) k.bA)
    (h25 : r .x25 = Cut.allocW V.env) (h20 : r .x20 = Cut.allocW V.env + 8#64)
    (hA' : AllocAt V.env.alloc m1 g' lv') (hP' : PostRel lv [] τ (collectP 2) lv') (hperm : lv'.Perm lv)
    (hnone : (Model.TM.nextScalars 2).run v.t1 = none) (hnf : ¬ nextScalarsFail 2 v.t1)
    (h2 : regs .x2 = V.sp) (h25' : regs .x25 = r .x25) (h20' : regs .x20 = r .x20)
    (h26 : regs .x26 = r .x26) (h27 : regs .x27 = r .x27) (h24 : regs .x24 = r .x24) (v8 v16 : Word) :
    V.on E498 lv' regs (((m1.setMem (V.R0 .x10) 18446744073709551615#64).setMem (V.R0 .x10 + 8#64) v8).setMem
      (V.R0 .x10 + 16#64) v16) k.bA k.bR k.bL := by
  have hfrn := hO.frn
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e1048 := hO.sl_toNat (o := 1048) (by decide)
  have hout : ∀ a : Word, (V.sp + 1048#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 1048#64).toNat +
      GenF.Layouts.ResultVecE.byteSize ∨ (V.sp + 248#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 248#64).toNat +
      GenF.Layouts.Transcript.byteSize → V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := fun a ha => by
    rw [e248, e1048] at ha; simp only [GenF.Layouts.ResultVecE.byteSize, GenF.Layouts.Transcript.byteSize] at ha
    omega
  have hfr1 := hO.fr_call hfr hc hout (heapAt_sub hheap) h2 hst hcd
  have hH := heapAt_err (j' := 4) hheap hτ hbud hA' hP' hperm (Cut.spentTo_succ (Cut.RunA.walkCosts_get3 hrun))
  obtain ⟨f, h, t⟩ := hO.err3 hfr1 hH rfl 18446744073709551615#64 v8 v16
  refine ⟨⟨f, t.trans rfl, Cut.errFin_commit hrun hnone hnf⟩, by rw [h26, h27]; exact hann,
    by rw [h24]; exact hrows.2.1, ⟨v.l, ?_⟩, ⟨h25'.trans h25, h20'.trans h20⟩, ⟨4, alignSize 48, h⟩⟩
  unfold Cut.LayAt at hl3 ⊢
  refine Multilinear.ExtendClaims.layout_move hl3 (fun o ho _ => hO.out_keep3 _ _ _ ?_)
    (fun y hy => hO.out_keep3 _ _ _ ?_)
  · rw [hO.sl_eq, addK_addK, hO.sl_toNat (by omega)]; omega
  · exact heapAt_lt_top hO hH (fun b hb => by simp [hb]) y hy

/-- `next_scalars(2)`'s post at the slot `sp + 0x418` and the transcript `sp + 0xf8`. -/
abbrev N2Post (V : Ent) (t1 : Model.TState) (lv lv' : List Hole) (M m1 : MachineState) : Prop :=
  match (Model.TM.nextScalars 2).run t1 with
  | some (vs, t') => ∃ bufs, lv'.Perm (bufs ++ lv) ∧ (∀ b ∈ bufs, b ∉ lv) ∧
      ResultVecEAt m1 (V.sp + 1048#64) (some (vs.map Model.limbs)) bufs ∧
      m1.getMem (V.sp + 1048#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap 2) ∧
      TranscriptAtH V.env m1 (V.sp + 248#64) t' V.pbs ∧ proofAddr m1 (V.sp + 248#64) = proofAddr M (V.sp + 248#64)
  | none => lv'.Perm lv ∧ ResultVecEAt m1 (V.sp + 1048#64) none [] ∧
      m1.getMem (V.sp + 1048#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) =
        BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∧ ¬ nextScalarsFail 2 t1

/-- `next_scalars(2)`'s post, its `Err`. -/
theorem n2_none {t1 : Model.TState} {lv lv' : List Hole} {M m1 : MachineState}
    (hns2 : (Model.TM.nextScalars 2).run t1 = none) (h : N2Post V t1 lv lv' M m1) :
    lv'.Perm lv ∧ m1.getMem (V.sp + 1048#64) = 18446744073709551615#64 ∧ ¬ nextScalarsFail 2 t1 := by
  unfold N2Post at h
  rw [hns2] at h
  obtain ⟨hp, ⟨-, ht⟩, -, hf⟩ := h
  exact ⟨hp, by simpa using ht, hf⟩

/-- `next_scalars(2)`'s post, its `Ok`. -/
theorem n2_some {t1 t2 : Model.TState} {hv : List E} {lv lv' : List Hole} {M m1 : MachineState}
    (hns2 : (Model.TM.nextScalars 2).run t1 = some (hv, t2)) (h : N2Post V t1 lv lv' M m1) :
    ∃ bufs, lv'.Perm (bufs ++ lv) ∧ (∀ b ∈ bufs, b ∉ lv) ∧
      ResultVecEAt m1 (V.sp + 1048#64) (some (hv.map Model.limbs)) bufs ∧
      m1.getMem (V.sp + 1048#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap 2) ∧
      TranscriptAtH V.env m1 (V.sp + 248#64) t2 V.pbs ∧
      proofAddr m1 (V.sp + 248#64) = proofAddr M (V.sp + 248#64) := by
  unfold N2Post at h
  rw [hns2] at h
  exact h

set_option maxHeartbeats 450000 in -- one executor run over `next_scalars`' call, then the post's two Model cases
set_option rv_sym.heap true in
/-- **Labels 232 to 256, 332 to 335**: from `S232`, `next_scalars(2)`, to `E498` (its `Err`) or `S257`. -/
theorem segN2 (hO : Ok V L need) (hK : ∀ v k lv r M, S257 V v k lv r M → At V 514 r M) (hE2 : KE498 V)
    (v : Cut.V) (k : Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) (hS : S232 V v k lv r M) :
    At V 464 r M := by
  obtain ⟨hfr, hrun, h23, h19, ⟨h25, h20⟩, hann, hrows, hwords, htr, hlay, hheap⟩ := hS
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nN, hns, hnN⟩ := hO.callees.nextScalars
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
  have htA : TranscriptAtH V.env M (V.sp + 248#64) v.t1 V.pbs := etA ▸ htr.at_
  have hq : M.getMem (V.sp + 576#64) = V.R0 .x13 := by
    have := htr.proof; rw [etA] at this; unfold proofAddr at this; rwa [addK_addK] at this
  obtain ⟨τ, hτ, hbud⟩ := hheap.budget
  have hlv : ∀ b ∈ V.pbs, b ∈ lv := fun b hb =>
    hheap.perm.symm.subset (List.mem_append_right _ (hblk b hb).1)
  have hroom : τ + collectP 2 ≤ V.τ + walkP V.bc V.pi V.pf := by
    have h3 := Cut.RunA.walkCosts_get3 hrun
    have := Cut.budget_call hbud hheap.charged (Cut.walkCosts_lt_length h3)
    rwa [Cut.walkCosts_getElem h3] at this
  clear htr
  have stash : True → Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.bA ++ k.bR ++ k.bL) 3 (alignSize 48) ∧
      Cut.LayAt V.R0 M v.l k.bL ∧ Cut.RowsBuf M (r .x24) (Cut.rowsOf v.ann) k.bR ∧ Cut.PubWords V.pi V.R0 M :=
    fun _ => ⟨hheap, hlay, hrows, hwords⟩
  clear hheap hlay hrows hwords
  unfold At Layout.Frame.At
  have hR := And.intro h2 h23
  rv_introT hR
  rv_symTH hp stop [514, 996, 2646, 2658] with [hL, hnN] using [hns v.t1 V.pbs lv [] τ]
  · rw [hq]; simp only [GenF.Layouts.Proof.byteSize]
    refine .inr ⟨inWindow_iff.2 (.inr ⟨?_, ?_⟩), .inr ?_⟩ <;> (try simp only [BitVec.toNat_ofNat]) <;> omega
  · exact fun b hb => .inl (by have := hab b hb; rw [e248]; omega)
  · exact .inr (.inl ⟨.inr (by rw [e248]; omega), .inr (by rw [e248]; omega)⟩)
  · rw [hq]; exact .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩)
  · exact .inr (.inl ⟨.inr (by rw [e1048]; omega), .inr (by rw [e1048]; omega)⟩)
  · exact fun b hb => .inl (by have := hab b hb; rw [e1048]; omega)
  · exact hτ
  · intro fr st r' m' hs hacc
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x12, show (2#64).toNat = 2 from rfl] at hs
    refine hO.hstop fr st r' m' ⟨hs.1, ?_⟩ hacc
    rcases hs.2 with h | h
    · -- Budget note: `next_scalars(2)`'s `HeapStop` goes to `¬ Room` for `walkP`, by `Cut.budget_call` at
      -- `j = 3` (`RunA.walkCosts_get3`).
      exact .inl fun hR => h (by unfold Room at hR ⊢; omega)
    · -- Budget note: `next_scalars(2)`'s `Fail` at `t1` is `walkFail`'s disjunct after step 1.
      exact .inr (.inr ⟨_, _, hrun.ann_eq, .inl h⟩)
  all_goals obtain ⟨g', lv', hA', hP', hpost⟩ := hret1_16
  all_goals simp only [show (2#64).toNat = 2 from rfl] at hP' hpost
  all_goals have hc1 : FrameW (W236 V lv) M m1 := hret1_14
  all_goals obtain ⟨hheap, hlay, hrows, hwords⟩ := stash trivial
  all_goals obtain ⟨hl3, hr3, hw3⟩ := n2_keep hO hheap hlay hrows hwords hc1
  all_goals rcases hns2 : (Model.TM.nextScalars 2).run v.t1 with _ | ⟨hv, t2⟩
  all_goals try (obtain ⟨hperm, htag, hnf⟩ := n2_none hns2 hpost
                 first
                 | exact absurd htag hc_1
                 | exact hE2 _ _ _ lv' _ _ (n2_err hO hfr hc1 hret1_15 hret1_17 hheap hτ hbud hrun hl3 hrows hann
                     h25 h20 hA' hP' hperm hns2 hnf (Tactic.rf_get_x2 ..) (Tactic.rf_get_x25 ..)
                     (Tactic.rf_get_x20 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x24 ..) _ _))
  all_goals obtain ⟨bufs, hperm, hnew, hvec, hcap, htr', hpa⟩ := n2_some hns2 hpost
  all_goals obtain ⟨hH, hlen, hcap4, hbuf, hlo, hhi, hal, l0, l1, l2, l3⟩ :=
              n2_buf hheap hτ hbud hrun hA' hP' hns2 hperm hnew hvec hcap
  all_goals try (rw [hcap4] at hc; simp at hc)
  all_goals try (rw [hlen] at hc; simp at hc; done)
  all_goals try exact hWs.heap (by omega) (by omega)
  all_goals try omega
  all_goals try exact hWs.heap (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  all_goals try (rw [toNat_add_ofNat (by omega)]; omega)
  have hq' : proofAddr M (V.sp + 248#64) = V.R0 .x13 := by unfold proofAddr; rw [addK_addK]; exact hq
  exact hK _ _ lv' _ _ (n2_ok hO hfr hc1 (heapAt_sub hheap) hret1_15 hret1_17 hrun hns2 h19 hann h25 h20 hl3 hr3 hw3
    htr' (hpa.trans hq') hH hcap4 hbuf hhi hal l0 l1 l2 l3 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..)
    (Tactic.rf_get_x25 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x24 ..)
    (Tactic.rf_get_x21 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x12 ..))

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.halves_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.halves_data

/-- info: 'Rv64mc.ProofF.Walk.digest_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.digest_words

/-- info: 'Rv64mc.ProofF.Walk.commit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.commit_run

/-- info: 'Rv64mc.ProofF.Walk.tr_cm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.tr_cm

/-- info: 'Rv64mc.ProofF.Walk.n2_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.n2_keep

/-- info: 'Rv64mc.ProofF.Walk.ne_of_toNat_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.ne_of_toNat_lt

/-- info: 'Rv64mc.ProofF.Walk.n2_buf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.n2_buf

/-- info: 'Rv64mc.ProofF.Walk.n2_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.n2_ok

/-- info: 'Rv64mc.ProofF.Walk.n2_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.n2_err

/-- info: 'Rv64mc.ProofF.Walk.n2_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.n2_none

/-- info: 'Rv64mc.ProofF.Walk.n2_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.n2_some

/-- info: 'Rv64mc.ProofF.Walk.segN2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.segN2

end Rv64mc.ProofF.Walk
