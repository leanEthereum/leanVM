/-
  Rv64mcFaithful.ProofF.Walk.P5C

  **P5's third segment** (labels 563 to 585): from `S563`, `table_sumcheck`'s arguments (the layout's tables and
  heights, the bus result's forms and point, `xi`'s powers split at `n_constraints`, the target, the transcript), the
  call (585), to `C5`.

  ## Main definitions

  * `S584`

  ## Main results

  * `vecBlk5`, `blkFacts5`, `s584_of`, `seg5T1`, `seg5T2`
-/

import Rv64mcFaithful.ProofF.Walk.P5B
import Rv64mcFaithful.ProofF.Walk.Obligations.SafeShapes
import Rv64mcFaithful.ProofF.Transcript.Merkle.Phase
import Rv64mcFaithful.ProofF.Shared.Lemmas.MultilinearArgs

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Bus.TableSumcheck
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A nonempty `Vec` whose blocks are in use and in the heap** lies inside its buffer's block. -/
theorem vecBlk5 {env : EnvH} {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop}
    {M : MachineState} {a : Word} {xs : List α} {bs lv : List Hole} (h : VecAtH sz El M a xs bs) (hsz : 0 < sz)
    (hne : xs ≠ []) (hlv : ∀ b ∈ bs, b ∈ lv ∧ InHeapB env b) :
    ∃ b ∈ lv, InHeapB env b ∧ b.addr = (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat ∧
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat + sz * xs.length ≤ b.addr + b.size := by
  have hl := List.length_pos_iff.2 hne
  obtain ⟨b, hb, -, -, -, ha, hs, -⟩ := Rv64mc.ProofF.Transcript.Merkle.VecAtH.elemBlk h (k := xs.length - 1) (by
      omega) hsz
  exact ⟨b, (hlv b hb).1, (hlv b hb).2, ha, by rw [show xs.length = xs.length - 1 + 1 by omega]; exact hs⟩

/-- **Bytes inside a heap block in use** are kept by an allocating callee, readable, in a window below the stack, and
apart from anything at or above the heap's top. -/
theorem blkFacts5 {env : EnvH} {lv : List Hole} {b : Hole} (hb : b ∈ lv) (hi : InHeapB env b) {p : Word} {n : Nat}
    (hlo : b.addr ≤ p.toNat) (hhi : p.toNat + n ≤ b.addr + b.size) (hal : p.toNat % 8 = 0) (sp : Word)
    (hwin : 0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000) (hsl : env.alloc.top ≤ env.stackLimit.toNat) :
    KeptH env lv [] sp p n ∧ ReadAtH lv sp p n ∧
      (∀ (t : Word) (c : Nat), env.alloc.top ≤ t.toNat → Rv64mc.Spec.Transcript.Apart p n t c) ∧
      (p.toNat % 8 = 0 ∧ inWindow p n = true ∧ (p.toNat + n ≤ env.stackLimit.toNat ∨ sp.toNat ≤ p.toNat)) := by
  unfold InHeapB at hi
  exact ⟨KeptH.of_block hb List.not_mem_nil hlo hhi hi.1 hi.2.1, ⟨hal, .inr ⟨b, hb, hlo, hhi⟩⟩,
    fun t c ht => .inl (by omega), hal, inWindow_iff.2 (.inl ⟨by omega, by omega⟩), .inl (by omega)⟩

/-- **Label 584**: `table_sumcheck`'s arguments in place; `S563`'s facts, the registers and the four stack words of
the call, `xi`'s and the bus point's pointers stored at `0x68` and `0x60`. -/
structure S584 (V : Ent) (v : Cut.V) (k : Cut.Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop where
  hd : Cut.Hd V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M v k
  model : Cut.RunG V.bc V.pi V.pf v
  nC : nConstraintsOf v.l = 2
  alloc : M.getMem (V.sp + 232#64) = Cut.allocW V.env
  halves : Cut.HalvesBuf (r .x21) (r .x8) k.bH
  xi : EVecAtH M (V.sp + 760#64) ((Cut.xiPowers v.l v.xi).map Model.limbs) k.bX
  transcript : Cut.Tr V.env V.pbs V.R0 M v.tx
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toB ++ k.bX) 7 (alignSize 48)
  regs : r .x2 = V.sp ∧ r .x9 = V.sp + 248#64 ∧ r .x10 = V.sp + 1048#64 ∧ r .x11 = M.getMem (V.sp + 1272#64) ∧
    r .x12 = M.getMem (V.sp + 1280#64) ∧ r .x13 = M.getMem (V.sp + 1392#64) ∧ r .x14 = M.getMem (V.sp + 1400#64) ∧
    r .x15 = M.getMem (V.sp + 720#64) ∧ r .x16 = M.getMem (V.sp + 728#64) ∧ r .x17 = M.getMem (V.sp + 768#64) ∧
    r .x18 = M.getMem (V.sp + 744#64) ∧ r .x19 = M.getMem (V.sp + 768#64) ∧ r .x22 = 2#64 ∧ r .x28 = 2#64 ∧
    r .x29 = M.getMem (V.sp + 768#64) + 32#64 ∧ r .x30 = 3#64 ∧ r .x31 = M.getMem (V.sp + 696#64)
  slots : M.getMem V.sp = M.getMem (V.sp + 704#64) ∧ M.getMem (V.sp + 8#64) = (Model.limbs v.target).1 ∧
    M.getMem (V.sp + 16#64) = (Model.limbs v.target).2 ∧ M.getMem (V.sp + 24#64) = V.sp + 248#64 ∧
    M.getMem (V.sp + 96#64) = M.getMem (V.sp + 696#64) ∧ M.getMem (V.sp + 104#64) = M.getMem (V.sp + 768#64)

/-- **`S584` from `S563`** across the stores of labels 572 to 583 (all below `sp + 0x70`), given the registers and the
four stack words and two pointers stored. -/
theorem s584_of (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r r1 : Reg → Word}
    {M M1 : MachineState} (hS : S563 V v k lv r M)
    (hF0 : FrameW (fun a => V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x70) M M1) (hcd : M1.code = M.code)
    (hr : r1 .x2 = V.sp ∧ r1 .x8 = r .x8 ∧ r1 .x9 = V.sp + 248#64 ∧ r1 .x10 = V.sp + 1048#64 ∧
      r1 .x11 = M.getMem (V.sp + 1272#64) ∧ r1 .x12 = M.getMem (V.sp + 1280#64) ∧
      r1 .x13 = M.getMem (V.sp + 1392#64) ∧ r1 .x14 = M.getMem (V.sp + 1400#64) ∧
      r1 .x15 = M.getMem (V.sp + 720#64) ∧ r1 .x16 = M.getMem (V.sp + 728#64) ∧
      r1 .x17 = M.getMem (V.sp + 768#64) ∧ r1 .x18 = M.getMem (V.sp + 744#64) ∧
      r1 .x19 = M.getMem (V.sp + 768#64) ∧ r1 .x21 = r .x21 ∧ r1 .x22 = 2#64 ∧ r1 .x23 = r .x23 ∧
      r1 .x26 = r .x26 ∧ r1 .x27 = r .x27 ∧ r1 .x28 = 2#64 ∧ r1 .x29 = M.getMem (V.sp + 768#64) + 32#64 ∧
      r1 .x30 = 3#64 ∧ r1 .x31 = M.getMem (V.sp + 696#64))
    (hm : M1.getMem V.sp = M.getMem (V.sp + 704#64) ∧ M1.getMem (V.sp + 8#64) = (Model.limbs v.target).1 ∧
      M1.getMem (V.sp + 16#64) = (Model.limbs v.target).2 ∧ M1.getMem (V.sp + 24#64) = V.sp + 248#64 ∧
      M1.getMem (V.sp + 96#64) = M.getMem (V.sp + 696#64) ∧ M1.getMem (V.sp + 104#64) = M.getMem (V.sp + 768#64)) :
    S584 V v k lv r1 M1 := by
  obtain ⟨hd, hrun, -, ⟨-, hn2⟩, h232, hhv, -, ⟨hxi, -⟩, -, -, htr, hheap⟩ := hS
  obtain ⟨r2, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r21, r22, r23, r26, r27, r28, r29, r30,
    r31⟩ := hr
  obtain ⟨m0, m8, m16, m24, m96, m104⟩ := hm
  have hfrn := hO.frn
  have hly := V.env.layout
  have hfr := hd.fr
  have kw : ∀ o, 0x70 ≤ o → o < 0x620 → M1.getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hF0 _ fun ⟨h3, h4⟩ => by rw [hO.sl_toNat h2] at h3 h4; omega
  have hst1 : V.env.Static M1 := V.env.static_frame M M1 (fun a h1 h2 => hF0 a fun h => by omega) hfr.static
  have hW5 : FrameW (WS V lv (Out5 V)) M M1 := hF0.mono fun a ha => .inr (.inl (by unfold Out5 HdW; omega))
  have hstk : ∀ a : Word, V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x70 → V.env.stackLimit.toNat ≤ a.toNat ∧
      (a.toNat < V.sp.toNat + 0xf8 ∨ V.sp.toNat + 0x260 ≤ a.toNat) ∧ a.toNat < V.top.toNat := fun a ha => by omega
  refine ⟨hO.hd_ws5 hd hheap (fun b hb => List.mem_append_left _ hb) hW5 r2 hst1 hcd ⟨r23, r26, r27⟩, hrun, hn2,
    (kw 232 (by omega) (by omega)).trans h232, by rw [r21, r8]; exact hhv, ?_, hO.tr_keep htr hF0 hstk,
    heapAt_stk hheap hF0 fun a ha => (hstk a ha).1, ⟨r2, r9, r10, r11.trans (kw 1272 (by omega) (by omega)).symm,
    r12.trans (kw 1280 (by omega) (by omega)).symm, r13.trans (kw 1392 (by omega) (by omega)).symm,
    r14.trans (kw 1400 (by omega) (by omega)).symm, r15.trans (kw 720 (by omega) (by omega)).symm,
    r16.trans (kw 728 (by omega) (by omega)).symm, r17.trans (kw 768 (by omega) (by omega)).symm,
    r18.trans (kw 744 (by omega) (by omega)).symm, r19.trans (kw 768 (by omega) (by omega)).symm, r22, r28,
    r29.trans (by rw [kw 768 (by omega) (by omega)]), r30, r31.trans (kw 696 (by omega) (by omega)).symm⟩,
    ⟨m0.trans (kw 704 (by omega) (by omega)).symm, m8, m16, m24, m96.trans (kw 696 (by omega) (by omega)).symm,
    m104.trans (kw 768 (by omega) (by omega)).symm⟩⟩
  refine hxi.keep hF0 ⟨?_, ?_, ?_⟩ fun b hb x h1 h2 hw => ?_
  all_goals try (simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, addK_addK,
    Nat.reduceAdd]; rw [hO.sl_toNat (by decide)]; omega)
  have := (hheap.fresh b (List.mem_append_right _ hb)).2
  unfold InHeapB at this
  omega

set_option rv_sym.heap true in
/-- **Labels 563 to 583**: the arguments loaded, the four stack words and the two pointers stored, to `S584`. -/
theorem seg5T1 (hO : Ok V L need) (v : Cut.V) (k : Cut.Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState)
    (hK : ∀ r M, S584 V v k lv r M → At V 1168 r M) (hS : S563 V v k lv r M) : At V 1126 r M := by
  have hfr := hS.hd.fr
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hWsp : WindowsH V.env V.sp M := hWs.callee (by omega)
  have hst : V.env.Static M := hfr.static
  have h22 := hS.nC.1
  rw [hS.nC.2] at h22
  have h24 := hS.fp.1
  rw [hS.xi.2] at h24
  have hR := And.intro h2 (And.intro h22 (And.intro hS.x9 (And.intro hS.target.1 (And.intro hS.target.2
    (And.intro hS.totP (And.intro hS.xi.2 (And.intro h24 hS.fp.2)))))))
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [1168] with [hL]
  have hly := V.env.layout
  have n0 : ∀ o, 0 < o → o < 0x620 → V.sp ≠ V.sp + BitVec.ofNat 64 o := fun o h1 h2 h => by
    have := congrArg BitVec.toNat h; rw [hO.sl_toNat h2] at this; omega
  have no : ∀ o o', o < 0x620 → o' < 0x620 → o ≠ o' → V.sp + BitVec.ofNat 64 o ≠ V.sp + BitVec.ofNat 64 o' :=
    fun o o' h1 h2 h3 h => by have := congrArg BitVec.toNat h; rw [hO.sl_toNat h1, hO.sl_toNat h2] at this; omega
  have w0 : ∀ o, o < 0x70 → V.sp.toNat ≤ (V.sp + BitVec.ofNat 64 o).toNat ∧
      (V.sp + BitVec.ofNat 64 o).toNat < V.sp.toNat + 0x70 := fun o ho => by
    rw [hO.sl_toNat (by omega)]; omega
  refine hK _ _ (s584_of hO hS (((((((FrameW.refl _ M).setMem ⟨le_refl _, by omega⟩).setMem (w0 8 (by omega))).setMem
      (w0 104 (by omega))).setMem (w0 96 (by omega))).setMem (w0 16 (by omega))).setMem (w0 24 (by omega)))
    (by simp only [MachineState.code_setMem]) ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 ..,
      Tactic.rf_get_x10 .., Tactic.rf_get_x11 .., Tactic.rf_get_x12 .., Tactic.rf_get_x13 .., Tactic.rf_get_x14 ..,
      Tactic.rf_get_x15 .., Tactic.rf_get_x16 .., Tactic.rf_get_x17 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..,
      Tactic.rf_get_x28 .., Tactic.rf_get_x29 .., Tactic.rf_get_x30 .., Tactic.rf_get_x31 ..⟩ ⟨?_, ?_, ?_,
      MachineState.getMem_setMem_eq, ?_, ?_⟩)
  · rw [MachineState.getMem_setMem_ne (n0 24 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n0 16 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n0 96 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n0 104 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n0 8 (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (no 8 24 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (no 8 16 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (no 8 96 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (no 8 104 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (no 16 24 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (no 96 24 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (no 96 16 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (no 104 24 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (no 104 16 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (no 104 96 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]

set_option maxHeartbeats 330000 in -- one executor run over `table_sumcheck`'s call, its side goals, both results
set_option rv_sym.heap true in
/-- **Labels 584, 585**: `table_sumcheck`, to `C5`. -/
theorem seg5T2 (hO : Ok V L need) (v : Cut.V) (k : Cut.Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState)
    (hK : ∀ k lv r M, V.on Cut.C5 lv r M v k → At V 1172 r M) (hS : S584 V v k lv r M) : At V 1168 r M := by
  obtain ⟨hd, hrun, hn2, h232, hhv, hxi, htr, hheap, hR, ⟨m0, m8, m16, m24, m96, m104⟩⟩ := hS
  have hfr := hd.fr
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  obtain ⟨nT, htc, hnT⟩ := hO.callees.ts
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hWsp : WindowsH V.env V.sp M := hWs.callee (by omega)
  have hst : V.env.Static M := hfr.static
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hly := V.env.layout
  obtain ⟨τ, hτ, hbud⟩ := hheap.budget
  have hpre := hO.fx.pre
  have hblk : ∀ b ∈ V.bbs ++ V.pbs, b ∈ V.live ∧ InHeapB V.env b := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hq13 := hpre.2.2.2.2.2.1
  rw [hO.fx.r0sp] at hq13
  unfold OnCallerStack at hq13
  simp only [GenF.Layouts.Proof.byteSize] at hq13
  have hlvP : ∀ b ∈ V.pbs, b ∈ lv := fun b hb => heapAt_sub hheap b (hblk b (List.mem_append_right _ hb)).1
  have hab : ∀ b ∈ V.pbs, (BitVec.ofNat 64 b.addr).toNat + b.size ≤ V.env.alloc.top := fun b hb => by
    have := (hblk b (List.mem_append_right _ hb)).2; unfold InHeapB at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hown : ∀ b ∈ k.toB ++ k.bX, b ∈ lv ∧ InHeapB V.env b := fun b hb =>
    ⟨hheap.perm.symm.subset (List.mem_append_left _ hb), (hheap.fresh b hb).2⟩
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e1048 := hO.sl_toNat (o := 1048) (by decide)
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have htrA : TranscriptAtH V.env M (V.sp + 248#64) v.tx V.pbs := etA ▸ htr.at_
  have hq : proofAddr M (V.sp + 248#64) = V.R0 .x13 := etA ▸ htr.proof
  have hLA : LayoutAtH M (V.sp + 1264#64) v.l (V.R0 .x11) k.bL := by
    have := hd.layout; unfold Cut.LayAt at this; rwa [hO.sl_eq] at this
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt, bp, bl, bc', bpl, bh, hT, -, -, -, -, hH, hbL⟩ := hLA
  obtain ⟨c1, c2, c3, c4, c5, -, -, hpt, hfv, -, hbB⟩ := hd.bus.1
  rw [hO.sl_eq] at hpt hfv
  simp only [GenF.Layouts.Layout.tables, GenF.Layouts.Layout.table_log_heights, GenF.Layouts.BusResult.point,
    GenF.Layouts.BusResult.forms, addK_addK, Nat.reduceAdd] at hT hH hpt hfv
  have hinT : ∀ b ∈ bt, b ∈ lv ∧ InHeapB V.env b := fun b hb => hown b (by simp [Cut.Bk.toB, hbL, hb])
  have hinH : ∀ b ∈ bh, b ∈ lv ∧ InHeapB V.env b := fun b hb => hown b (by simp [Cut.Bk.toB, hbL, hb])
  have hinP : ∀ b ∈ c3, b ∈ lv ∧ InHeapB V.env b := fun b hb => hown b (by simp [Cut.Bk.toB, hbB, hb])
  have hinF : ∀ b ∈ c4, b ∈ lv ∧ InHeapB V.env b := fun b hb => hown b (by simp [Cut.Bk.toB, hbB, hb])
  have hinX : ∀ b ∈ k.bX, b ∈ lv ∧ InHeapB V.env b := fun b hb => hown b (List.mem_append_right _ hb)
  have hwin : 0x10000000 ≤ V.env.alloc.bottom ∧ V.env.alloc.top ≤ 0x78000000 :=
    ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1⟩
  have hHs := UsizeSliceH.of_usizeVecAtH (top := V.sp) hH (fun b hb => (hinH b hb).2) hwin
  have hPs := ESliceH.of_eVecAtH (top := V.sp) hpt (fun b hb => (hinP b hb).2) hwin
  have hXs := ESliceH.of_eVecAtH (top := V.sp) hxi (fun b hb => (hinX b hb).2) hwin
  have hTl := hT.len_eq
  have hFl := hfv.len_eq
  obtain ⟨capT, -, -, hcT, -, hwT, -, -⟩ := hT.header
  obtain ⟨capF, -, -, hcF, -, hwF, -, -⟩ := hfv.header
  simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, addK_addK, Nat.reduceAdd] at hHs hPs hXs hTl hFl hwT hwF
  have hlay := hrun.b.a.layoutOk
  have hshape := Obligations.tsShape _ _ _ _ _ _
    ⟨_, _, by simp [Cut.rowsOf, hrun.b.a.checks.1], hrun.b.a.built⟩ hrun.b.vbb
  have hlen := xiPowers_length5 v.l v.xi
  rw [hn2] at hlen
  have hT6 : v.l.tables.length = 6 := by rw [hlay.tables]; rfl
  have hH6 : v.l.tableLogHeights.length = 6 := hlay.heights
  have hH' := hH
  have hxi' := hxi
  unfold UsizeVecAtH PVecAtH at hH'
  unfold EVecAtH PVecAtH at hxi'
  obtain ⟨bT, hbT, hiT, haT, hsT⟩ := vecBlk5 hT (by decide) (by intro h; rw [h] at hT6; simp at hT6) hinT
  obtain ⟨bH, hbH, hiH, haH, hsH⟩ := vecBlk5 hH' (by decide)
    (by intro h; rw [h] at hH6; simp at hH6) hinH
  obtain ⟨bX, hbX, hiX, haX, hsX⟩ := vecBlk5 hxi'
    (by decide) (by intro h; have := congrArg List.length h; simp [hlen] at this) hinX
  simp only [GenF.Layouts.Vec.ptr, addK_addK, Nat.reduceAdd] at haT hsT haH hsH haX hsX
  have hfs := hXs.sub (k := 2) (by omega)
  rw [hlen, show 16 * 2 = 32 from rfl, show 2 + 3 - 2 = 3 from rfl, ← hn2] at hfs
  have e32 : (M.getMem (V.sp + 768#64) + 32#64).toNat = (M.getMem (V.sp + 768#64)).toNat + 32 := by
    have := hXs.2.1.1; simp only [List.length_map, hlen, GenF.Layouts.E.byteSize] at this
    exact toNat_add_ofNat (by omega)
  have hsl : V.env.alloc.top ≤ V.env.stackLimit.toNat := by omega
  have htl : (List.take (nConstraintsOf v.l) (Cut.xiPowers v.l v.xi)).length = 2 := by
    rw [List.length_take, hlen, hn2]; rfl
  have hdl : (List.drop (nConstraintsOf v.l) (Cut.xiPowers v.l v.xi)).length = 3 := by
    rw [List.length_drop, hlen, hn2]
  simp only [List.length_map, hlen, GenF.Layouts.E.byteSize] at hsX
  have hfv' := hfv
  unfold FormVecsAtH at hfv'
  have hpt' := hpt
  unfold EVecAtH PVecAtH at hpt'
  have hFk : v.bus.forms = [] ∨ ∃ b ∈ lv, InHeapB V.env b ∧ b.addr = (M.getMem (V.sp + 720#64)).toNat ∧
      (M.getMem (V.sp + 720#64)).toNat + GenF.Layouts.Vec.byteSize * v.bus.forms.length ≤ b.addr + b.size := by
    rcases eq_or_ne v.bus.forms [] with h | h
    · exact .inl h
    · obtain ⟨b, hb, hi, ha, hs⟩ := vecBlk5 hfv' (by decide) h hinF
      simp only [GenF.Layouts.Vec.ptr, addK_addK, Nat.reduceAdd] at ha hs
      exact .inr ⟨b, hb, hi, ha, hs⟩
  have hPk : v.bus.point = [] ∨ ∃ b ∈ lv, InHeapB V.env b ∧ b.addr = (M.getMem (V.sp + 696#64)).toNat ∧
      (M.getMem (V.sp + 696#64)).toNat + GenF.Layouts.E.byteSize * v.bus.point.length ≤ b.addr + b.size := by
    rcases eq_or_ne v.bus.point [] with h | h
    · exact .inl h
    · obtain ⟨b, hb, hi, ha, hs⟩ := vecBlk5 hpt' (by decide) (by simpa using h) hinP
      simp only [GenF.Layouts.Vec.ptr, addK_addK, Nat.reduceAdd, List.length_map] at ha hs
      exact .inr ⟨b, hb, hi, ha, hs⟩
  -- the heap blocks' facts, as functions of the range's length (no disjunction for the executor's `omega`)
  have kT := fun n (h : (M.getMem (V.sp + 1272#64)).toNat + n ≤ bT.addr + bT.size) =>
    blkFacts5 hbT hiT (p := M.getMem (V.sp + 1272#64)) (n := n) (by omega) h (by rw [← haT]; exact hiT.2.2) V.sp
      hwin hsl
  have kH := fun n (h : (M.getMem (V.sp + 1392#64)).toNat + n ≤ bH.addr + bH.size) =>
    blkFacts5 hbH hiH (p := M.getMem (V.sp + 1392#64)) (n := n) (by omega) h (by rw [← haH]; exact hiH.2.2) V.sp
      hwin hsl
  have kX := fun n (h : (M.getMem (V.sp + 768#64)).toNat + n ≤ bX.addr + bX.size) =>
    blkFacts5 hbX hiX (p := M.getMem (V.sp + 768#64)) (n := n) (by omega) h (by rw [← haX]; exact hiX.2.2) V.sp
      hwin hsl
  have kX2 := fun n (h : (M.getMem (V.sp + 768#64)).toNat + 32 + n ≤ bX.addr + bX.size) =>
    blkFacts5 hbX hiX (p := M.getMem (V.sp + 768#64) + 32#64) (n := n) (by omega) (by rw [e32]; exact h)
      (by rw [e32, ← haX]; have := hiX.2.2; omega) V.sp hwin hsl
  -- the executor's `omega` case-splits on every disjunction in context: the facts the closers need wait here
  have stash : True → _ := fun _ => And.intro hO (And.intro hfr (And.intro hd (And.intro hrun (And.intro htr (And.intro
      hheap (And.intro hwf (And.intro hly (And.intro hτ (And.intro hbud (And.intro hpre (And.intro hblk (And.intro hq13
      (And.intro hlvP (And.intro hab (And.intro hown (And.intro e248 (And.intro e1048 (And.intro etA (And.intro htrA
      (And.intro hq (And.intro hT (And.intro hH (And.intro hbL (And.intro hpt (And.intro hfv (And.intro hbB (And.intro
      hinT (And.intro hinH (And.intro hinP (And.intro hinF (And.intro hinX (And.intro hwin (And.intro hHs (And.intro hPs
      (And.intro hXs (And.intro hTl (And.intro hFl (And.intro hcT (And.intro hcF (And.intro hwT (And.intro hwF
      (And.intro hlay (And.intro hshape (And.intro hlen (And.intro hT6 (And.intro hH6 (And.intro hH' (And.intro hxi'
      (And.intro hxi (And.intro hbT (And.intro hiT (And.intro haT (And.intro hsT (And.intro hbH (And.intro hiH
      (And.intro haH (And.intro hsH (And.intro hbX (And.intro hiX (And.intro haX (And.intro hsX (And.intro hfs
      (And.intro hFk (And.intro hPk (And.intro hfv' (And.intro hpt'
      (e32)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  clear hO hfr hd hrun htr hheap hwf hly hτ hbud hpre hblk hq13 hlvP hab hown e248 e1048 etA htrA hq hT hH hbL hpt hfv
      hbB hinT hinH hinP hinF hinX hwin hHs hPs hXs hTl hFl hcT hcF hwT hwF hlay hshape hlen hT6 hH6 hH' hxi' hxi hbT
      hiT haT hsT hbH hiH haH hsH hbX hiX haX hsX hfs hFk hPk hfv' hpt' e32
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [1172] with [hL, hnT] using [htc v.l.tables v.l.tableLogHeights v.bus.forms
    ((Cut.xiPowers v.l v.xi).take (nConstraintsOf v.l)) ((Cut.xiPowers v.l v.xi).drop (nConstraintsOf v.l))
    v.bus.point v.target v.tx V.pbs lv [] τ]
  all_goals obtain ⟨hO, hfr, hd, hrun, htr, hheap, hwf, hly, hτ, hbud, hpre, hblk, hq13, hlvP, hab, hown, e248, e1048,
      etA, htrA, hq, hT, hH, hbL, hpt, hfv, hbB, hinT, hinH, hinP, hinF, hinX, hwin, hHs, hPs, hXs, hTl, hFl, hcT, hcF,
      hwT, hwF, hlay, hshape, hlen, hT6, hH6, hH', hxi', hxi, hbT, hiT, haT, hsT, hbH, hiH, haH, hsH, hbX, hiX, haX,
      hsX, hfs, hFk, hPk, hfv', hpt', e32⟩ := stash trivial
  all_goals try simp only [trAddr, arg, Tactic.rf_set_x1, Tactic.rf_get_x2, Tactic.rf_get_x12, Tactic.rf_get_x14,
    Tactic.rf_get_x16, Nat.reduceMul, BitVec.add_zero, m0, m8, m16, m24]
  · exact hlvP
  · exact htrA
  · simp only [GenF.Layouts.Transcript.byteSize]; rw [e248]; exact .inr (.inl ⟨by omega, by omega⟩)
  · rw [hq]; simp only [GenF.Layouts.Proof.byteSize]
    refine .inr ⟨inWindow_iff.2 (.inr ⟨?_, ?_⟩), .inr ?_⟩ <;> (try simp only [BitVec.toNat_ofNat]) <;> omega
  · exact fun b hb => .inl (by have := hab b hb; rw [e248]; omega)
  · exact .inr (.inl ⟨.inr (by rw [e248]; omega), .inr (by rw [e248]; omega)⟩)
  · rw [hq]; exact .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩)
  · exact .inr (.inl ⟨.inr (by rw [e1048]; omega), .inr (by rw [e1048]; omega)⟩)
  · simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.ResultTableEvaluations.byteSize]; rw [e248, e1048]
    omega
  · rw [hq]; simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.ResultTableEvaluations.byteSize]; rw [e1048]
    omega
  · exact fun b hb => .inl (by have := hab b hb; rw [e1048]; omega)
  · exact hTl
  · simp only [GenF.Layouts.Table.byteSize] at hwT ⊢; omega
  · exact .inr ⟨(kT _ hsT).2.2.2.1, (kT _ hsT).1⟩
  · exact .inr (kT _ hsT).2.1
  · intro j hj
    obtain ⟨-, -, eb, -, hel, -, -, -⟩ := Rv64mc.ProofF.Transcript.Merkle.VecAtH.elemBlk hT hj (by decide)
    obtain ⟨-, hop, -⟩ := hel
    simp only [GenF.Layouts.Vec.ptr, addK_addK, Nat.reduceAdd] at hop
    refine ⟨?_, hop⟩
    have h6 : ∀ t ∈ Model.tablesRust, t.opcode < 6 := by decide
    exact h6 _ (by rw [← hlay.tables]; exact List.getElem_mem hj)
  · exact hHs.1
  · exact hHs.2.1
  · exact hHs.2.2.1
  · exact hHs.2.2.2
  · exact (kH _ hsH).1
  · exact hFl
  · simp only [GenF.Layouts.Vec.byteSize] at hwF ⊢; omega
  · rcases hFk with h | ⟨b, hb, hi, ha, hs⟩
    · exact .inl h
    · have := blkFacts5 hb hi (p := M.getMem (V.sp + 720#64)) (by omega) hs (by rw [← ha]; exact hi.2.2) V.sp hwin hsl
      exact .inr ⟨this.2.2.2.1, this.1⟩
  · rcases hFk with h | ⟨b, hb, hi, ha, hs⟩
    · exact .inl h
    · exact .inr (blkFacts5 hb hi (p := M.getMem (V.sp + 720#64)) (by omega) hs (by rw [← ha]; exact hi.2.2) V.sp
        hwin hsl).2.1
  · intro j hj
    obtain ⟨-, -, eb, heb, hel, -, -, -⟩ := Rv64mc.ProofF.Transcript.Merkle.VecAtH.elemBlk hfv' hj (by decide)
    simp only [GenF.Layouts.Vec.ptr, addK_addK, Nat.reduceAdd] at hel
    exact ⟨eb, hel, fun c hc => ⟨(hinF c (heb c hc)).1, (hinF c (heb c hc)).2.2.2⟩⟩
  · rw [htl]
  · simp only [List.length_map, htl, GenF.Layouts.E.byteSize]
    have := hXs.2.1.1; simp only [List.length_map, hlen, GenF.Layouts.E.byteSize] at this; omega
  · intro j hj
    have hj' : j < ((Cut.xiPowers v.l v.xi).map Model.limbs).length := by
      rw [List.length_map, htl] at hj; rw [List.length_map, hlen]; omega
    have := hXs.2.1.2 j hj'
    simpa only [List.getElem_map, List.getElem_take] using this
  · rw [htl]; refine .inr (kX _ ?_).2.2.2; simp only [GenF.Layouts.E.byteSize]; omega
  · rw [htl]; refine (kX _ ?_).1; simp only [GenF.Layouts.E.byteSize]; omega
  · rw [hdl]
  · exact hfs.2.1.1
  · exact hfs.2.1.2
  · exact hfs.2.2
  · rw [hdl]; refine (kX2 _ ?_).1; simp only [GenF.Layouts.E.byteSize]; omega
  · exact hPs.1
  · exact hPs.2.1.1
  · exact hPs.2.1.2
  · exact hPs.2.2
  · rcases hPk with h | ⟨b, hb, hi, ha, hs⟩
    · simp only [h, List.length_nil, Nat.mul_zero]; exact KeptH.zero
    · exact (blkFacts5 hb hi (p := M.getMem (V.sp + 696#64)) (by omega) hs (by rw [← ha]; exact hi.2.2) V.sp
        hwin hsl).1
  · exact hshape.1
  · exact hshape.2.1
  · rw [htl]; exact hn2.le
  · exact hshape.2.2
  · exact .inl (by rw [e248]; omega)
  · exact .inr ((kT _ hsT).2.2.1 _ _ (by rw [e248]; omega))
  · exact .inr ((kH _ hsH).2.2.1 _ _ (by rw [e248]; omega))
  · rcases hFk with h | ⟨b, hb, hi, ha, hs⟩
    · exact .inl h
    · exact .inr ((blkFacts5 hb hi (p := M.getMem (V.sp + 720#64)) (by omega) hs (by rw [← ha]; exact hi.2.2) V.sp
        hwin hsl).2.2.1 _ _ (by rw [e248]; omega))
  · intro j hj bk hbk c hc
    obtain ⟨-, -, eb, heb, hel, -, -, -⟩ := Rv64mc.ProofF.Transcript.Merkle.VecAtH.elemBlk hfv' hj (by decide)
    simp only [GenF.Layouts.Vec.ptr, addK_addK, Nat.reduceAdd] at hel
    rw [VecAtH.unique (fun _ _ _ _ h h' => FormAtH.unique h h') hbk hel] at hc
    have := (hinF c (heb c hc)).2
    unfold InHeapB at this
    exact .inl (by rw [e248, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  · refine .inr ((kX _ ?_).2.2.1 _ _ (by rw [e248]; omega)); rw [htl]; simp only [GenF.Layouts.E.byteSize]; omega
  · refine .inr ((kX2 _ ?_).2.2.1 _ _ (by rw [e248]; omega)); rw [hdl]; simp only [GenF.Layouts.E.byteSize]; omega
  · rcases hPk with h | ⟨b, hb, hi, ha, hs⟩
    · exact .inl h
    · exact .inr ((blkFacts5 hb hi (p := M.getMem (V.sp + 696#64)) (by omega) hs (by rw [← ha]; exact hi.2.2) V.sp
        hwin hsl).2.2.1 _ _ (by rw [e248]; omega))
  · exact hτ
  · intro fr st r' m' hs hacc
    rcases hs.2 with hR' | hF
    · refine hO.hstop fr st r' m' ⟨hs.1, .inl fun hR => hR' ?_⟩ hacc
      -- Budget note: `table_sumcheck`'s `HeapStop` (no `Room` for `tableSumcheckP` above `τ`) goes to `¬ Room` for
      -- `walkP` above the entry's `τ`, by `Cut.budget_call` at `j = 7` (`RunB.walkCosts_get7`).
      have h7 := hrun.b.walkCosts_get7
      have hb := Cut.budget_call hbud hheap.charged (Cut.walkCosts_lt_length h7)
      rw [Cut.walkCosts_getElem h7] at hb
      unfold Room at hR ⊢
      omega
    · -- Budget note: `table_sumcheck`'s failure at the run's values is `walkFail`'s disjunct past `dot`.
      exact hO.hstop fr st r' m' ⟨hs.1, .inr (Cut.walkFail_of_ts hrun hF)⟩ hacc
  delta TableSumcheckOut trAddr at hret1_14
  simp only [HeapW, arg, Tactic.rf_set_x1, Tactic.rf_get_x2, Tactic.rf_get_x10, Nat.reduceMul, m24]
    at hret1_14
  obtain ⟨g', lv', hA', hPR, hnF, hpost⟩ := hret1_16
  have hf1 : FrameW (MayWriteH V.env.stackLimit V.env.alloc lv [] V.sp fun a =>
      ((V.sp + 1048#64).toNat ≤ a.toNat ∧
        a.toNat < (V.sp + 1048#64).toNat + GenF.Layouts.ResultTableEvaluations.byteSize) ∨
      ((V.sp + 248#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 248#64).toNat + GenF.Layouts.Transcript.byteSize))
      M m1 := hret1_14
  have hout : ∀ a : Word, (((V.sp + 1048#64).toNat ≤ a.toNat ∧
        a.toNat < (V.sp + 1048#64).toNat + GenF.Layouts.ResultTableEvaluations.byteSize) ∨
      ((V.sp + 248#64).toNat ≤ a.toNat ∧ a.toNat < (V.sp + 248#64).toNat + GenF.Layouts.Transcript.byteSize)) →
      Out5 V a := fun a ha => by
    simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.ResultTableEvaluations.byteSize, e248, e1048] at ha
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Out5.of (lo := 1048) (hi := 1072) h1 h2 (by omega)
    · exact Out5.of (lo := 248) (hi := 608) h1 h2 (by omega)
  have nO : ∀ o, o + 8 ≤ 248 ∨ (608 ≤ o ∧ o + 8 ≤ 1048) ∨ (1072 ≤ o ∧ o + 8 ≤ 0x620) →
      m1.getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) := fun o ho =>
    hf1 _ (hO.mw_frame (by rw [hO.sl_toNat (o := o) (by omega)]; omega) fun h => by
      simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.ResultTableEvaluations.byteSize, e248, e1048,
        hO.sl_toNat (o := o) (by omega)] at h
      omega)
  have hW0 := ws5_mw (FrameW.refl _ M) hf1 (le_refl _) hout fun b hb => hb
  have hxi1 : EVecAtH m1 (V.sp + 760#64) ((Cut.xiPowers v.l v.xi).map Model.limbs) k.bX := by
    refine hxi.keep hf1 ⟨?_, ?_, ?_⟩ fun b hb x h1 h2 => hO.mw_blk hheap (fun a ha => ?_)
      ⟨b, List.mem_append_right _ hb, h1, h2⟩
    all_goals try (refine hO.mw_frame ?_ ?_ <;> simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len, addK_addK, Nat.reduceAdd, GenF.Layouts.Transcript.byteSize,
      GenF.Layouts.ResultTableEvaluations.byteSize, e248, e1048, hO.sl_toNat (o := 760) (by decide),
      hO.sl_toNat (o := 768) (by decide), hO.sl_toNat (o := 776) (by decide)] <;> omega)
    simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.ResultTableEvaluations.byteSize, e248, e1048] at ha
    omega
  rcases hts : (Model.tableSumcheckRust v.l.tables v.l.tableLogHeights v.bus.forms
      ((Cut.xiPowers v.l v.xi).take (nConstraintsOf v.l)) ((Cut.xiPowers v.l v.xi).drop (nConstraintsOf v.l))
      v.bus.point v.target).run v.tx with _ | ⟨evs, t5⟩ <;> rw [hts] at hpost <;> dsimp only at hpost <;>
    simp only [trAddr, arg, Tactic.rf_set_x1, Tactic.rf_get_x2, Tactic.rf_get_x10, Nat.reduceMul, BitVec.add_zero, m24]
      at hpost
  · obtain ⟨hperm, h1048, -⟩ := hpost
    refine hK k lv' _ m1 ⟨hO.hd_ws5 { hd with } hheap (fun b hb => List.mem_append_left _ hb) hW0
      (Tactic.rf_get_x2 ..) hret1_15 hret1_17 ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩,
      hrun, hnF, (by rw [hO.sl_eq, nO 232 (by omega)]; exact h232),
      (by rw [Tactic.rf_get_x21, Tactic.rf_get_x8]; exact hhv),
      ⟨(by rw [Tactic.rf_get_x18, hO.sl_eq, nO 744 (by omega)]),
        (by rw [hO.sl_eq, hO.sl_eq, nO 96 (by omega), nO 696 (by omega)]; exact m96)⟩,
      ⟨(by rw [hO.sl_eq]; exact hxi1), (by rw [Tactic.rf_get_x19, hO.sl_eq, nO 768 (by omega)]),
        (by rw [hO.sl_eq, hO.sl_eq, nO 104 (by omega), nO 768 (by omega)]; exact m104)⟩, ?_⟩
    rw [hts]
    refine ⟨?_, heapAt_err hheap hτ hbud hA' hPR hperm (Cut.spentTo_succ hrun.b.walkCosts_get7)⟩
    rw [hO.sl_eq]
    simpa only [GenF.Layouts.ResultTableEvaluations.tagOffset, BitVec.add_zero] using h1048
  · obtain ⟨bufs, hperm, hnew, hrows, hcap, -, -, htr', hpa⟩ := hpost
    refine hK { k with bE := bufs } lv' _ m1 ⟨hO.hd_ws5 { hd with } hheap (fun b hb => List.mem_append_left _ hb)
      hW0 (Tactic.rf_get_x2 ..) hret1_15 hret1_17
      ⟨Tactic.rf_get_x23 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩,
      hrun, hnF, (by rw [hO.sl_eq, nO 232 (by omega)]; exact h232),
      (by rw [Tactic.rf_get_x21, Tactic.rf_get_x8]; exact hhv),
      ⟨(by rw [Tactic.rf_get_x18, hO.sl_eq, nO 744 (by omega)]),
        (by rw [hO.sl_eq, hO.sl_eq, nO 96 (by omega), nO 696 (by omega)]; exact m96)⟩,
      ⟨(by rw [hO.sl_eq]; exact hxi1), (by rw [Tactic.rf_get_x19, hO.sl_eq, nO 768 (by omega)]),
        (by rw [hO.sl_eq, hO.sl_eq, nO 104 (by omega), nO 768 (by omega)]; exact m104)⟩, ?_⟩
    rw [hts]
    refine ⟨(by rw [hO.sl_eq]; exact hrows),
      (by rw [hO.sl_eq]; simpa only [GenF.Layouts.Vec.cap, BitVec.add_zero] using hcap),
      ⟨etA ▸ htr', by rw [etA, hpa]; exact hq⟩,
      heapAt_call hheap hτ hbud hA' hPR hperm hnew (Cut.spentTo_succ hrun.b.walkCosts_get7)⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.vecBlk5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vecBlk5

/-- info: 'Rv64mc.ProofF.Walk.blkFacts5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blkFacts5

/-- info: 'Rv64mc.ProofF.Walk.s584_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s584_of

/-- info: 'Rv64mc.ProofF.Walk.seg5T1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg5T1

/-- info: 'Rv64mc.ProofF.Walk.seg5T2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg5T2

end Rv64mc.ProofF.Walk
