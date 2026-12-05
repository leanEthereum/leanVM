/-
  Rv64mcFaithful.ProofF.Walk.P11C

  **The `Summary` written** (labels 1146 to 1167): from `S1146`, the slot's ten words stored (`table_rows`' header, the
  bus's `bytecode_point`'s header, `log_memory`, the rate, the stream's positions around `verify_keccak`), the stack
  claims dropped, to label 1168 (`p1146`). The buffers left are read at the stored memory below the entry's top
  (`slk11`, `wk11`, `f1179_of11`), `table_rows`' buffer becomes the summary's (`rowsVec11`), and a
  slot word is read after another's store (`Ok.rd11`, `Ok.rd0_11`, `Ok.rd_0_11`).

  ## Main results

  * `slk11`, `wk11`, `f1179_of11`, `rowsVec11`, `Ok.rd11`, `Ok.rd0_11`, `Ok.rd_0_11`, `p1146`
-/

import Rv64mcFaithful.ProofF.Walk.P11Common

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK evec_move formVecs_move layout_move)
open Rv64mc.ProofF.Whir.StackedOpening (vsoFail vsoRun)

variable {V : Ent} {L : Link} {need : Nat}

section Keep

variable {M M' : MachineState} (hO : Ok V L need)
  (kk : ∀ y : Word, y.toNat < V.top.toNat → M'.getMem y = M.getMem y)
include hO kk

/-- A frame word is kept where every word below the entry's top is. -/
theorem slk11 {o : Nat} (ho : o < 0x620) : M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) :=
  kk _ (by rw [hO.sl_eq, hO.sl_toNat ho]; have := hO.frn; omega)

/-- A frame window is kept where every word below the entry's top is. -/
theorem wk11 {o n : Nat} (h : o + n ≤ 0x620) : WK M M' (Cut.sl V.R0 o) (Cut.sl V.R0 o) n := fun o' h1 _ => by
  rw [Rv64mc.ProofF.Layout.addN]
  exact kk _ (by
    rw [show Cut.spOf V.R0 + BitVec.ofNat 64 (o + o') = Cut.sl V.R0 (o + o') from rfl, hO.sl_eq,
      hO.sl_toNat (by omega)]
    have := hO.frn; omega)

/-- **`F1179` at a memory that keeps every word below the entry's top** and the blocks, from `Md`, the public point,
the claims and the bus's point, forms and totals. -/
theorem f1179_of11 {v : Cut.V} {k : Cut.Bk} {r : Reg → Word} {bT bF bQ : List Hole}
    {cs : List LeanVM.Protocol.Verifier.ColumnClaim} {xq xt : List (Word × Word)}
    {fs : List (List LeanVM.Protocol.Verifier.Form)}
    (hmd : Cut.Md V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M v k)
    (hpt : Cut.PubPt V.R0 M v k.bP) (hcl : ColumnClaimsAtH M (Cut.sl V.R0 0x328) cs k.bC)
    (hQ : EVecAtH M (Cut.sl V.R0 0x2b0) xq bQ) (hF : FormVecsAtH M (Cut.sl V.R0 0x2c8) fs bF)
    (hT : EVecAtH M (Cut.sl V.R0 0x2e0) xt bT) (hb : BK M M' (k.bC ++ (k.bE ++ blkOk k bT bF bQ))) :
    F1179 V k bT bF bQ M' := by
  have ks : ∀ o, o < 0x620 → M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o ho => slk11 hO kk ho
  obtain ⟨p40, p60, p68⟩ := hmd.ptrs
  obtain ⟨h50, h48⟩ := hmd.ann
  obtain ⟨hh58, hha8⟩ := hmd.halves
  have bC := BK.left hb
  have bE := BK.left (BK.right hb)
  have bX := BK.left (BK.right (BK.right hb))
  have bQ' := BK.left (BK.right (BK.right (BK.right hb)))
  have bF' := BK.left (BK.right (BK.right (BK.right (BK.right hb))))
  have bT' := BK.left (BK.right (BK.right (BK.right (BK.right (BK.right hb)))))
  have bL := BK.left (BK.right (BK.right (BK.right (BK.right (BK.right (BK.right (BK.right hb)))))))
  refine ⟨point_of11 hpt ks, ⟨cs, claims_keep8 hcl (ks _ (by decide)) ?_ ?_ bC⟩,
    ⟨v.evs, rows_move6 hmd.evs.1 (wk11 hO kk (by decide)) bE⟩,
    ⟨⟨_, evec_move hmd.xi (wk11 hO kk (by decide)) bX, by rw [ks _ (by decide), ks _ (by decide)]; exact p68⟩,
      ⟨_, evec_move hQ (wk11 hO kk (by decide)) bQ', by rw [ks _ (by decide), ks _ (by decide)]; exact p60⟩,
      ⟨_, formVecs_move hF (wk11 hO kk (by decide)) bF'⟩,
      ⟨_, evec_move hT (wk11 hO kk (by decide)) bT', by rw [ks _ (by decide), ks _ (by decide)]; exact p40⟩,
      ⟨by rw [ks _ (by decide)]; exact hh58, by rw [ks _ (by decide)]; exact hha8⟩,
      ⟨v.l, layout_move hmd.layout (wk11 hO kk (by decide)) bL⟩,
      by rw [ks _ (by decide)]; exact h50, by rw [ks _ (by decide)]; exact h48⟩⟩
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x330 (by decide)
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x338 (by decide)

end Keep

/-- **`table_rows`' buffer as the summary's `Vec<usize>`**: capacity and length `6` and the pointer stored. -/
theorem rowsVec11 {M1 : MachineState} {ptr a : Word} {rows : List (BitVec 64)} {bR : List Hole}
    (h : Cut.RowsBuf M1 ptr rows bR) (h0 : M1.getMem a = 6#64) (h8 : M1.getMem (a + 8#64) = ptr)
    (h16 : M1.getMem (a + 16#64) = 6#64) (hn : ptr.toNat + 48 < 2 ^ 64) :
    U64VecAtH M1 (a + BitVec.ofNat 64 GenF.Layouts.Summary.table_rows) rows bR := by
  obtain ⟨hl, hbuf, hel⟩ := h
  refine ⟨6, ptr, bR, List.replicate 6 [], ?_, ?_, ?_, by omega, by decide, hn, hbuf, by simp [hl],
    fun k hk hk' => ⟨?_, List.getElem_replicate ..⟩, by simp⟩
  · simpa [GenF.Layouts.Summary.table_rows, GenF.Layouts.Vec.cap] using h0
  · simpa [GenF.Layouts.Summary.table_rows, GenF.Layouts.Vec.ptr] using h8
  · simpa [GenF.Layouts.Summary.table_rows, GenF.Layouts.Vec.len, hl] using h16
  · exact hel k hk

/-- A store into the result's slot at offset `o` leaves the slot's word at another offset `o'`. -/
theorem Ok.rd11 (hO : Ok V L need) {M : MachineState} {w : Word} {o o' : Nat} (ho : o < 80) (ho' : o' < 80)
    (hne : o ≠ o') :
    (M.setMem (V.R0 .x10 + BitVec.ofNat 64 o) w).getMem (V.R0 .x10 + BitVec.ofNat 64 o') =
      M.getMem (V.R0 .x10 + BitVec.ofNat 64 o') :=
  MachineState.getMem_setMem_ne fun he => by
    have e1 := (hO.out_toNat ho).1
    have e2 := (hO.out_toNat ho').1
    have := congrArg BitVec.toNat he
    omega

/-- `Ok.rd11` with the first word stored. -/
theorem Ok.rd0_11 (hO : Ok V L need) {M : MachineState} {w : Word} {o' : Nat} (ho' : o' < 80) (hne : 0 < o') :
    (M.setMem (V.R0 .x10) w).getMem (V.R0 .x10 + BitVec.ofNat 64 o') = M.getMem (V.R0 .x10 + BitVec.ofNat 64 o') := by
  have := hO.rd11 (M := M) (w := w) (o := 0) (by decide) ho' (by omega)
  rwa [BitVec.add_zero] at this

/-- `Ok.rd11` reading the first word. -/
theorem Ok.rd_0_11 (hO : Ok V L need) {M : MachineState} {w : Word} {o : Nat} (ho : o < 80) (hne : 0 < o) :
    (M.setMem (V.R0 .x10 + BitVec.ofNat 64 o) w).getMem (V.R0 .x10) = M.getMem (V.R0 .x10) := by
  have := hO.rd11 (M := M) (w := w) (o' := 0) ho (by decide) (by omega)
  rwa [BitVec.add_zero] at this

-- The ten stores and the call to the drop are one symbolic run over the stored memory.
set_option maxHeartbeats 460000 in
set_option rv_sym.heap true in
/-- **Labels 1146 to 1167**: from `S1146`, the `Summary` stored in the slot, the stack claims dropped, to label
1168. -/
theorem p1146 (hO : Ok V L need) (hK : k1168 V) : k1146 V := by
  intro v k lv r M hS
  obtain ⟨hmd, hmod, hext, ⟨t9, t10, hs, hf⟩, hpt, hcl, hsl, hstk, ⟨h23, h24⟩, j, oc, hh⟩ := hS
  obtain ⟨hsome, hnw⟩ := hmod.ok11 hext hs hf
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have hae := hO.fx.ctx.hae
  have hfr := hmd.fr
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hslot : M.getMem (V.sp + 176#64) = V.R0 .x10 := by rw [← hO.sl_eq]; exact hmd.slot
  obtain ⟨e0, ht, hb⟩ := hO.out_toNat (o := 0) (by decide)
  obtain ⟨b2, b3, b4, b5, hb2, hb3, hb4, hb5, hbB⟩ := hmd.busRest
  -- the slot's ten words stored: the frame, the heap and every word below the top kept
  set M1 := (((((((((M.setMem (V.R0 .x10) 6#64).setMem (V.R0 .x10 + 8#64) (M.getMem (V.sp + 136#64))).setMem
        (V.R0 .x10 + 16#64) 6#64).setMem (V.R0 .x10 + 24#64) (M.getMem (V.sp + 664#64))).setMem (V.R0 .x10 + 32#64)
        (M.getMem (V.sp + 672#64))).setMem (V.R0 .x10 + 40#64) (M.getMem (V.sp + 680#64))).setMem (V.R0 .x10 + 48#64)
        (M.getMem (V.sp + 1416#64))).setMem (V.R0 .x10 + 56#64) (M.getMem (V.sp + 144#64))).setMem (V.R0 .x10 + 64#64)
        (r .x23)).setMem (V.R0 .x10 + 72#64) (r .x24) with hM1
  have st : ∀ {M' : MachineState} {o : Nat}, o < 80 → ∀ w : Word,
      (Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M' ∧
        Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M'
          (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bB ++ k.bX ++ k.bE ++ k.bC ++ k.bP ++ k.bK ++
          k.bS) j oc ∧
        ∀ y : Word, y.toNat < V.top.toNat → M'.getMem y = M.getMem y) →
      (Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r (M'.setMem (V.R0 .x10 + BitVec.ofNat 64 o) w) ∧
        Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv (M'.setMem (V.R0 .x10 + BitVec.ofNat 64 o) w)
          (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bB ++ k.bX ++ k.bE ++ k.bC ++ k.bP ++ k.bK ++
          k.bS) j oc ∧
        ∀ y : Word, y.toNat < V.top.toNat → (M'.setMem (V.R0 .x10 + BitVec.ofNat 64 o) w).getMem y = M.getMem y) :=
    fun ho w ⟨f, h, k⟩ => ⟨hO.fr_out f rfl ho w, hO.heapAt_out h ho w,
      fun y hy => (hO.out_keep11 ho w hy).trans (k y hy)⟩
  have P1 : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M1 ∧
      Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M1
        (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bB ++ k.bX ++ k.bE ++ k.bC ++ k.bP ++ k.bK ++ k.bS) j oc ∧
      ∀ y : Word, y.toNat < V.top.toNat → M1.getMem y = M.getMem y := by
    have h0 := st (o := 0) (by decide) 6#64 ⟨hfr, hh, fun _ _ => rfl⟩
    rw [BitVec.add_zero] at h0
    exact st (by decide) _ (st (by decide) _ (st (by decide) _ (st (by decide) _ (st (by decide) _ (st (by decide) _
      (st (by decide) _ (st (by decide) _ (st (o := 8) (by decide) _ h0))))))))
  obtain ⟨fr1, hh1, kk1⟩ := P1
  have hbt : ∀ bs : List Hole,
      (∀ b ∈ bs, b ∈ k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bB ++ k.bX ++ k.bE ++ k.bC ++ k.bP ++ k.bK ++ k.bS) →
      BK M M1 bs :=
    fun bs hs y hy => kk1 y (heapAt_lt_top hO hh hs y hy)
  -- the summary read back
  have r0 : M1.getMem (V.R0 .x10) = 6#64 := by
    rw [hM1]; simp (disch := decide) only [hO.rd_0_11, MachineState.getMem_setMem_eq]
  have r8 : M1.getMem (V.R0 .x10 + 8#64) = M.getMem (V.sp + 136#64) := by
    rw [hM1]; simp (disch := decide) only [hO.rd11, MachineState.getMem_setMem_eq]
  have r16 : M1.getMem (V.R0 .x10 + 16#64) = 6#64 := by
    rw [hM1]; simp (disch := decide) only [hO.rd11, MachineState.getMem_setMem_eq]
  have r24 : M1.getMem (V.R0 .x10 + 24#64) = M.getMem (V.sp + 664#64) := by
    rw [hM1]; simp (disch := decide) only [hO.rd11, MachineState.getMem_setMem_eq]
  have r32 : M1.getMem (V.R0 .x10 + 32#64) = M.getMem (V.sp + 672#64) := by
    rw [hM1]; simp (disch := decide) only [hO.rd11, MachineState.getMem_setMem_eq]
  have r40 : M1.getMem (V.R0 .x10 + 40#64) = M.getMem (V.sp + 680#64) := by
    rw [hM1]; simp (disch := decide) only [hO.rd11, MachineState.getMem_setMem_eq]
  have r48 : M1.getMem (V.R0 .x10 + 48#64) = M.getMem (V.sp + 1416#64) := by
    rw [hM1]; simp (disch := decide) only [hO.rd11, MachineState.getMem_setMem_eq]
  have r56 : M1.getMem (V.R0 .x10 + 56#64) = M.getMem (V.sp + 144#64) := by
    rw [hM1]; simp (disch := decide) only [hO.rd11, MachineState.getMem_setMem_eq]
  have r64 : M1.getMem (V.R0 .x10 + 64#64) = r .x23 := by
    rw [hM1]; simp (disch := decide) only [hO.rd11, MachineState.getMem_setMem_eq]
  have r72 : M1.getMem (V.R0 .x10 + 72#64) = r .x24 := by
    rw [hM1]; simp (disch := decide) only [MachineState.getMem_setMem_eq]
  have hn : (M.getMem (Cut.sl V.R0 0x88)).toNat + 48 < 2 ^ 64 := by
    obtain ⟨-, hbuf, -⟩ := hmd.rows
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, hbR, hba, hbs⟩
    · omega
    · have hi := (hh.fresh b (by rw [hbR]; simp)).2
      unfold InHeapB at hi
      rw [hae] at hi
      simp only [AllocEnv.image] at hi
      have : alignSize 48 = 48 := by decide
      omega
  have hsum : SummaryAtH M1 (V.R0 .x10) (Cut.sum11 v) (k.bR ++ b2) := by
    have wbp : WK M M1 (Cut.sl V.R0 0x298) (V.R0 .x10 + BitVec.ofNat 64 GenF.Layouts.Summary.bytecode_point) 24 :=
      fun o h1 h2 => by
        obtain rfl | rfl | rfl : o = 0 ∨ o = 8 ∨ o = 16 := by omega
        all_goals simp only [GenF.Layouts.Summary.bytecode_point, hO.sl_eq, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
          Nat.reduceAdd, BitVec.add_zero]
        · exact r24
        · exact r32
        · exact r40
    have hlay := hmd.layout.2.2.2.2.2.1
    rw [hO.sl_eq, BitVec.add_assoc] at hlay
    have hrate := hmd.rate
    rw [hO.sl_eq] at hrate
    refine ⟨by rw [r0]; exact Cut.six_ne_errTag, k.bR, b2,
      rowsVec11 (Cut.RowsBuf.keep hmd.rows (hbt _ fun b hb => by simp [hb]) hn.le) r0
        (by rw [r8, ← hO.sl_eq]) r16 hn,
      evec_move hb2 wbp (hbt _ fun b hb => by simp [hbB, hb]), ?_, ?_, ?_, ?_, rfl⟩
    · show M1.getMem (V.R0 .x10 + 48#64) = _
      rw [r48]; exact hlay
    · show M1.getMem (V.R0 .x10 + 56#64) = _
      rw [r56]; exact hrate
    · show M1.getMem (V.R0 .x10 + 64#64) = _
      rw [r64]; exact h23
    · show M1.getMem (V.R0 .x10 + 72#64) = _
      rw [r72]; exact h24
  -- the buffers left, at the stored memory
  have hF1 : F1179 V k b5 b4 b3 M1 := f1179_of11 hO kk1 hmd hpt hcl hb3 hb4 hb5
    (hbt _ fun b hb => by simp only [List.mem_append, hbB] at hb ⊢; tauto)
  have hstk1 : StackClaimsAtH M1 (V.sp + 856#64) v.scs k.bS := by
    rw [← hO.sl_eq]
    refine Rv64mc.ProofF.Multilinear.ExtendClaims.StackClaimsAtH.keep hstk (fun o' h1 _ => ?_)
      (fun y hy => kk1 y (heapAt_lt_top hO hh (fun b hb => by simp [hb]) y hy))
    rw [Rv64mc.ProofF.Layout.addN]
    exact kk1 _ (by rw [show Cut.spOf V.R0 + BitVec.ofNat 64 (856 + o') = Cut.sl V.R0 (856 + o') from rfl,
      hO.sl_eq, hO.sl_toNat (by omega)]; omega)
  have e856 : (V.sp + 856#64).toNat = V.sp.toNat + 856 := hO.sl_toNat (o := 856) (by decide)
  obtain ⟨hnd, hsub⟩ := pe_sub (rest := k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bB ++ k.bX ++ k.bE ++ k.bC ++ k.bP ++ k.bK)
    hh1 (List.Perm.refl _) (List.Perm.refl k.bS)
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh1.budget
  obtain ⟨nS, hDS, hnS⟩ := hO.callees.dropSC
  have hDrop := (hDS v.scs k.bS lv k.bS τ).mono_pre
    (Pre' := fun regs m => regs .x10 = V.sp + 856#64 ∧ regs .x2 = V.sp ∧ m = M1) fun regs m ⟨h10, h2', hm⟩ => by
      subst hm
      unfold Drop.StackClaims.StackClaimsDropPre Drop.Claim.HdrAtN
      rw [h10, h2']
      refine ⟨⟨hstk1, ⟨?_, .inl ⟨?_, ?_⟩⟩, hnd, fun b hb => hb⟩, g, hA, hsub, hτ⟩ <;>
        (try simp only [GenF.Layouts.Vec.byteSize]) <;> rw [e856] <;> omega
  clear hDS
  have hbud := Cut.budget_own (own := oc) (a := 0) hbu (by have := hh1.charged; omega)
  have hhP : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M1
      ((k.bR ++ b2) ++ (k.bS ++ (k.bK ++ (k.bP ++ (k.bC ++ (k.bE ++ blkOk k b5 b4 b3)))))) j oc :=
    heapAt_perm6 hh1 (pe_perm fun a => by simp only [List.count_append, hbB]; omega)
  have h1 : StageOk V (k.bR ++ b2) (k.bS ++ (k.bK ++ (k.bP ++ (k.bC ++ (k.bE ++ blkOk k b5 b4 b3)))))
      (F1179 V k b5 b4 b3) lv r M1 :=
    ⟨fr1, ⟨Cut.sum11 v, hsome, hnw, hsum⟩, ⟨(kk1 _ (by rw [hO.sl_eq, hO.sl_toNat (by decide)]; omega)).trans
      hmd.alloc.1, (kk1 _ (by rw [hO.sl_eq, hO.sl_toNat (by decide)]; omega)).trans hmd.alloc.2⟩, hF1, j, oc, hhP⟩
  have hst1 := fr1.static
  -- the facts only the closers read wait here, out of the executor's context
  have stash : True → _ := fun _ => And.intro h1 (And.intro hhP (And.intro hbud hsl))
  clear h1 hhP hbud hsl hF1 hsum hstk1 hstk hh1 hh fr1 hmd hpt hcl hb2 hb3 hb4 hb5 kk1 hbt
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [2336] with [hL, hnS, hslot] using [hDrop]
  all_goals obtain ⟨h1, hhP, hbud, hsl⟩ := stash trivial
  · simp only [hslot]; exact hst1
  · simp only [hslot]; rfl
  · -- Budget note: the drop's `HeapStop` at peak `0` (no `Room` for nothing above `τ`) is `¬ Room` for `walkP`
    -- above the entry's `τ`, by `Cut.budget_own` with no allocation.
    rintro fr st r' m' ⟨h10', hnr⟩ hacc
    exact hO.hstop fr st r' m' ⟨h10', .inl fun hR => hnr (by unfold Room at hR ⊢; omega)⟩ hacc
  · obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
    simp only [hslot] at hret1_14 hret1_17
    rw [← hM1] at hret1_14 hret1_17
    obtain ⟨c, e19, hc, hK22⟩ := hsl
    exact Exists.elim (pokS_drop (bs := k.bK ++ (k.bP ++ (k.bC ++ (k.bE ++ blkOk k b5 b4 b3))))
      (F' := F1179 V k b5 b4 b3) hO h1 hhP List.perm_append_comm (List.Perm.refl _) hA hτ hbu
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hret1_14 hA1 hrel hD hret1_15 hret1_17
      (fun M' hk hb => f1179_move hO hk (BK.right hb) h1.f) (Tactic.rf_get_x2 ..))
      fun lv' hS' => hK k (k.bR ++ b2) b5 b4 b3 lv' _ _ ⟨hS', c, (Tactic.rf_get_x19 ..).trans e19, hc,
        by rw [Tactic.rf_get_x22]; exact hK22⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.slk11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slk11

/-- info: 'Rv64mc.ProofF.Walk.wk11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wk11

/-- info: 'Rv64mc.ProofF.Walk.f1179_of11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms f1179_of11

/-- info: 'Rv64mc.ProofF.Walk.rowsVec11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rowsVec11

/-- info: 'Rv64mc.ProofF.Walk.Ok.rd11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.rd11

/-- info: 'Rv64mc.ProofF.Walk.Ok.rd0_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.rd0_11

/-- info: 'Rv64mc.ProofF.Walk.Ok.rd_0_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.rd_0_11

/-- info: 'Rv64mc.ProofF.Walk.p1146' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p1146

end Rv64mc.ProofF.Walk
