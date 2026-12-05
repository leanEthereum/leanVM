/-
  Rv64mcFaithful.ProofF.Walk.P3FoldL

  **P3's end, the steps**: what `memcpy` (289), the stores 295 to 297 and the tables' fold (300) keep, the
  `BusResult`'s 120 bytes moved from the slot at `sp + 0x418` to `sp + 0x280`, the fold's precondition from the
  layout's tables, and `C3` at the fold's return.

  ## Main results

  * `mv_keep`, `mv_wk`, `fold_pre`, `fold_c3`
-/

import Rv64mcFaithful.ProofF.Walk.P3VbbL

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Walk.Cut (C3 Bk)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK layout_move)
open Rv64mc.ProofF.Layout.Tables (getMem_sl_ne)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The memory after the move** (`memcpy`, three stores, the fold): every word outside the callees' stacks and
`sp + 0x280` to `0x2f8` kept. -/
theorem mv_keep (hO : Ok V L need) {M m1 m2 : MachineState} {a18 a9 a8 : Word}
    (h14 : ∀ a : Word, ¬StackW V.env V.sp (fun a => (V.sp + 664#64).toNat / 8 * 8 ≤ a.toNat ∧
      a.toNat < (V.sp + 664#64).toNat + (96#64).toNat) a → m1.getMem a = M.getMem a)
    (h2 : ∀ a : Word, ¬StackW V.env V.sp (fun _ => False) a → m2.getMem a =
      (((m1.setMem (V.sp + 640#64) a18).setMem (V.sp + 648#64) a9).setMem (V.sp + 656#64) a8).getMem a)
    (y : Word) (hy1 : ¬ (V.env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < V.sp.toNat))
    (hy2 : ¬ (V.sp.toNat + 640 ≤ y.toNat ∧ y.toNat < V.sp.toNat + 760)) : m2.getMem y = M.getMem y := by
  have hfrn := hO.frn
  have e640 := hO.sl_toNat (o := 640) (by decide)
  have e648 := hO.sl_toNat (o := 648) (by decide)
  have e656 := hO.sl_toNat (o := 656) (by decide)
  have e664 := hO.sl_toNat (o := 664) (by decide)
  rw [h2 y fun h => by simp only [StackW, or_false] at h; omega,
    MachineState.getMem_setMem_ne fun he => by have := congrArg BitVec.toNat he; omega,
    MachineState.getMem_setMem_ne fun he => by have := congrArg BitVec.toNat he; omega,
    MachineState.getMem_setMem_ne fun he => by have := congrArg BitVec.toNat he; omega]
  exact h14 y fun h => by
    unfold StackW at h; rw [e664] at h; simp only [show (96#64).toNat = 96 from rfl] at h; omega

/-- **The `BusResult`'s 120 bytes moved** from the slot to `sp + 0x280`: its first three words by the stores, the
rest by `memcpy`'s bytes. -/
theorem mv_wk (hO : Ok V L need) {M m1 m2 : MachineState}
    (h16 : ∀ k < (96#64).toNat, m1.getByte (V.sp + 664#64 + BitVec.ofNat 64 k) =
      M.getByte (V.sp + 1072#64 + BitVec.ofNat 64 k))
    (h2 : ∀ a : Word, ¬StackW V.env V.sp (fun _ => False) a → m2.getMem a =
      (((m1.setMem (V.sp + 640#64) (M.getMem (V.sp + 1048#64))).setMem (V.sp + 648#64)
        (M.getMem (V.sp + 1056#64))).setMem (V.sp + 656#64) (M.getMem (V.sp + 1064#64))).getMem a) :
    WK M m2 (V.sp + 1048#64) (V.sp + 640#64) 120 := by
  have hfr := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  intro o ho h8
  rw [h2 _ fun h => by simp only [StackW, or_false] at h; rw [addK_addK, hO.sl_toNat (by omega)] at h; omega]
  rw [addK_addK, addK_addK]
  by_cases h24 : o < 24
  · have : o = 0 ∨ o = 8 ∨ o = 16 := by omega
    rcases this with rfl | rfl | rfl
    · rw [getMem_sl_ne (by decide), getMem_sl_ne (by decide), MachineState.getMem_setMem_eq]
    · rw [getMem_sl_ne (by decide), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_eq]
  · rw [getMem_sl_ne (ofNat_ne (by omega) (by omega) (by omega)),
      getMem_sl_ne (ofNat_ne (by omega) (by omega) (by omega)),
      getMem_sl_ne (ofNat_ne (by omega) (by omega) (by omega)),
      show 640 + o = 664 + (o - 24) by omega, show 1048 + o = 1072 + (o - 24) by omega, ← addK_addK,
      ← addK_addK V.sp 1072]
    exact word_of_bytes (n := 96) (by rw [hO.sl_toNat (by decide)]; omega) (by rw [hO.sl_toNat (by decide)]; omega)
      (by rw [hO.sl_toNat (by decide)]; omega) (by rw [hO.sl_toNat (by decide)]; omega) (by omega) (by omega) h16

/-- **The tables' fold's precondition** from the layout at `sp + 0x4f0` (its tables `tables()`'s six), its words
`p` (the pointer) and `w` (the length) read, the tables' words kept in `M'`. -/
theorem fold_pre (hO : Ok V L need) {M M' : MachineState} {l : Model.LayoutRust} {bcw p w : Word} {bL : List Hole}
    (hWs : WindowsH V.env V.top M) (hLA : LayoutAtH M (V.sp + 1264#64) l bcw bL)
    (hLm : ∀ b ∈ bL, InHeapB V.env b) (htab : l.tables = Model.tablesRust) (hB : BK M M' bL)
    (hp : p = M.getMem (V.sp + 1272#64)) (hw : w = M.getMem (V.sp + 1280#64)) :
    p.toNat % 8 = 0 ∧ p.toNat + GenF.Layouts.Table.byteSize * l.tables.length < 2 ^ 64 ∧
      p + (w <<< 6 + w <<< 4) = p + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * l.tables.length) ∧
      ∀ (k : ℕ) (h : k < l.tables.length),
        ReadOk V.env V.sp (p + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * k + GenF.Layouts.Table.opcode)) 8 ∧
        l.tables[k].opcode < 6 ∧
        M'.getMem (p + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * k + GenF.Layouts.Table.opcode)) =
          BitVec.ofNat 64 l.tables[k].opcode := by
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hly := V.env.layout
  have hfrn := hO.frn
  have h6 : l.tables.length = 6 := by rw [htab]; exact Bus.Obligations.tablesRust_length
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt, bp, bl, bc', bpl, bh, hvt, -, -, -, -, -, hbs⟩ := hLA
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hc64, hp64, hbuf, hebs, hel, hbs'⟩ := hvt
  simp only [GenF.Layouts.Layout.tables, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
    BitVec.add_zero, addK_addK, Nat.reduceAdd, h6] at hcap hptr hlen hle hp64 hbuf
  rw [← hp] at hptr
  rw [← hw] at hlen
  subst hptr hlen
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbsz⟩
  · simp only [GenF.Layouts.Table.byteSize] at h0; omega
  have hbL : b ∈ bL := by rw [hbs, hbs', hbe]; simp
  have hbI := hLm b hbL
  unfold InHeapB at hbI
  have hsz := le_alignSize (GenF.Layouts.Table.byteSize * cap)
  simp only [GenF.Layouts.Table.byteSize] at hsz hp64 hbsz ⊢
  have hall : ∀ t ∈ Model.tablesRust, t.opcode < 6 := by decide
  refine ⟨by omega, by omega, by rw [h6, show (6#64 <<< 6 + 6#64 <<< 4 : Word) = BitVec.ofNat 64 (80 * 6) by decide],
    fun k hk => ?_⟩
  have hop : l.tables[k].opcode < 6 := hall _ (htab ▸ List.getElem_mem hk)
  rw [h6] at hk
  have ek : (p + BitVec.ofNat 64 (80 * k + GenF.Layouts.Table.opcode)).toNat = p.toNat + 80 * k + 72 := by
    rw [toNat_add_ofNat (by simp only [GenF.Layouts.Table.opcode]; omega)]; simp only [GenF.Layouts.Table.opcode]
    omega
  have he := hel k (by omega) (by rw [hebs]; omega)
  have he2 : M.getMem (p + BitVec.ofNat 64 (80 * k + GenF.Layouts.Table.opcode)) =
      BitVec.ofNat 64 l.tables[k].opcode := by
    simpa only [addK_addK, GenF.Layouts.Table.byteSize] using he.2.1
  have hm : M'.getMem (p + BitVec.ofNat 64 (80 * k + GenF.Layouts.Table.opcode)) =
      M.getMem (p + BitVec.ofNat 64 (80 * k + GenF.Layouts.Table.opcode)) :=
    hB _ ⟨b, by rw [hbs, hbs', hbe]; simp, by simp only [Hole.Mem, Hole.stop]; rw [ek]; omega⟩
  refine ⟨.inr ⟨inWindow_iff.2 (.inl ⟨?_, ?_⟩), .inl ?_⟩, hop, hm.trans he2⟩
  · rw [BitVec.toNat_ofNat, ek]; omega
  · rw [BitVec.toNat_ofNat, ek]; omega
  · rw [ek]; omega

/-- **`C3` at the fold's return** (label 301): the `BusResult` at `sp + 0x280`, the constraints' count in `a0`, the
rest of `S285` kept. -/
theorem fold_c3 (hO : Ok V L need) {v : Cut.V} {k : Bk} {lv : List Hole} {r regs : Reg → Word}
    {M m1 m2 : MachineState} {a18 a9 a8 : Word} (hS : S285 V v k lv r M)
    (h14 : ∀ a : Word, ¬StackW V.env V.sp (fun a => (V.sp + 664#64).toNat / 8 * 8 ≤ a.toNat ∧
      a.toNat < (V.sp + 664#64).toNat + (96#64).toNat) a → m1.getMem a = M.getMem a)
    (h16 : ∀ k < (96#64).toNat, m1.getByte (V.sp + 664#64 + BitVec.ofNat 64 k) =
      M.getByte (V.sp + 1072#64 + BitVec.ofNat 64 k)) (h18 : m1.code = M.code)
    (h2m : ∀ a : Word, ¬StackW V.env V.sp (fun _ => False) a → m2.getMem a =
      (((m1.setMem (V.sp + 640#64) a18).setMem (V.sp + 648#64) a9).setMem (V.sp + 656#64) a8).getMem a)
    (hst2 : V.env.Static m2)
    (hcd2 : m2.code = (((m1.setMem (V.sp + 640#64) a18).setMem (V.sp + 648#64) a9).setMem (V.sp + 656#64) a8).code)
    (ha18 : a18 = r .x18) (ha9 : a9 = r .x9) (ha8 : a8 = r .x8)
    (h2 : regs .x2 = V.sp) (h23 : regs .x23 = r .x23) (h25 : regs .x25 = r .x25) (h26 : regs .x26 = r .x26)
    (h27 : regs .x27 = r .x27) (h21 : regs .x21 = r .x21)
    (h10 : regs .x10 = BitVec.ofNat 64 (v.l.tables.map Model.TableRust.nConstraints).sum) :
    V.on C3 lv regs m2 v k := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hal16 : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  obtain ⟨hfr, hrun, hsl, hal, hal8, hann, hrows, hrate, hhc, hroot, hood, ⟨hbus, hcap⟩, ⟨e18, e9, e8⟩, hlay,
    hwords, hhv, htr, hheap⟩ := hS
  rw [hO.sl_eq] at e18 e9 e8
  rw [ha18, e18, ha9, e9, ha8, e8] at h2m hcd2
  have hk := mv_keep hO h14 h2m
  have W : FrameW (fun a => (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) ∨
      (V.sp.toNat + 640 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 760)) M m2 :=
    fun a ha => hk a (fun h => ha (.inl h)) (fun h => ha (.inr h))
  have hW : ∀ a : Word, ((V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) ∨
      (V.sp.toNat + 640 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 760)) →
      V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := fun a ha => by omega
  have kw : ∀ o, (o + 8 ≤ 640 ∨ 760 ≤ o) → o + 8 ≤ 0x5b8 → m2.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) :=
    fun o h1 h2 => W _ fun h => by rw [hO.sl_eq, hO.sl_toNat (by omega)] at h; omega
  have hB : BK M m2 k.toB := bk_stk hheap W fun a ha => by omega
  have wk := mv_wk hO h16 h2m
  have hsp : (Cut.spOf V.R0).toNat + 0x620 ≤ 2 ^ 64 := by rw [hO.sp_eq]; omega
  refine ⟨⟨hO.fr_stk hfr W hW h2 hst2 (by rw [hcd2]; simp only [MachineState.code_setMem]; exact h18),
    h23.trans hsl, (kw _ (by omega) (by omega)).trans hal8, by rw [h26, h27]; exact hann, ?_,
    (kw _ (by omega) (by omega)).trans hrate, (kw _ (by omega) (by omega)).trans hhc, ?_,
    hood.keep (fun o ho => kw o (by simp at ho; omega) (by simp at ho; omega))
      (fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Cut.Bk.toB, hb], hm⟩), ⟨?_, ?_⟩, ?_,
    hO.words_keep hwords W fun a ha => by omega⟩, hrun, h10, h25.trans hal, by rw [h21]; exact hhv,
    hO.tr_keep htr W fun a ha => ⟨by omega, by omega, by omega⟩, heapAt_stk hheap W fun a ha => by omega⟩
  · rw [kw _ (by omega) (by omega)]
    refine hrows.keep (fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Cut.Bk.toB, hb], hm⟩) ?_
    obtain ⟨-, hbuf, -⟩ := hrows
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
    · omega
    · have := heapAt_bnd hheap b (by simp [Cut.Bk.toB, hbe])
      have := le_alignSize 48
      omega
  · rw [hO.sl_eq] at hroot ⊢
    exact Rv64mc.Proof.Transcript.digest_keep hroot fun y h1 h2 => W y fun h => by
      rw [toNat_alignToDword, hO.sl_toNat (by decide)] at h1; rw [hO.sl_toNat (by decide)] at h2; omega
  · rw [hO.sl_eq] at hbus ⊢
    exact Cut.busResult_move hbus wk fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Cut.Bk.toB, hb], hm⟩
  · have w0 := wk 0 (by decide) (by decide)
    simp only [BitVec.add_zero] at w0
    rw [hO.sl_eq] at hcap ⊢
    simp only [GenF.Layouts.BusResult.claims, GenF.Layouts.Vec.cap, BitVec.add_zero] at hcap
    rw [w0]; exact hcap
  · unfold Cut.LayAt at hlay ⊢
    rw [hO.sl_eq] at hlay ⊢
    refine layout_move hlay (fun o ho _ => W _ fun h => ?_)
      (fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Cut.Bk.toB, hb], hm⟩)
    rw [addK_addK, hO.sl_toNat (o := 1264 + o) (by omega)] at h; omega

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.mv_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.mv_keep

/-- info: 'Rv64mc.ProofF.Walk.mv_wk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.mv_wk

/-- info: 'Rv64mc.ProofF.Walk.fold_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.fold_pre

/-- info: 'Rv64mc.ProofF.Walk.fold_c3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.fold_c3

end Rv64mc.ProofF.Walk
