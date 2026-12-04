/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.T

  **The tail of `flushes_arith`** (`GT`, labels 772 to 879): `prod(FP, O_C, 0)` (`segP`), `memory` on the result
  (`segM`), the `Flushes` moved to `sret` and the first `Form`'s terms' loop entered (`segV`, into the tail's state
  `TB` by `move_tb`), then the two drops and the epilogue of `TLoop.lean`.

  ## Main results

  * `segP`, `segM`, `sret_apart`, `move_tb`, `mv_ok`, `after_move`, `segV`, `gT`
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.TLoop

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl)
open Rv64mc.ProofF.Auto (KeepA keepA_out keepA_live allocAt_frame)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)

namespace T

/-- `result`'s `Form` `k`. -/
abbrev rF (V : Ent) (k : Nat) : Form := (arithResult V.mul).getD k {}

/-- **After `prod(FP, O_C, 0)`** (label 778): `J772` with the address at `sp + 0x120`. -/
def K1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ b0 b1 bF bc, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ (b0 ++ b1) ++ bc) r M g lv ∧ Alc r ∧
    FlushesAtH M (sl V.sp 0x18) (aF3 V.op) bF ∧ FormAtH M (sl V.sp 0xf0) (rF V 0) b0 ∧
    FormAtH M (sl V.sp 0x108) (rF V 1) b1 ∧ FormAtH M (sl V.sp 0x120) (prodRust ArithCol.fp ArithCol.oC 0) bc ∧
    r .x19 = M.getMem (sl V.sp 0xf8) ∧ r .x23 = M.getMem (sl V.sp 0x100)

/-- **After `memory`** (label 784): the contract's `Flushes` at `sp + 0x18`, `result` still at `sp + 0xf0`. -/
def K2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ b0 b1 bF, Base V.env V.sp V.R0 V.m0 V.live V.τ D (b0 ++ b1 ++ bF) r M g lv ∧ Alc r ∧
    FlushesAtH M (sl V.sp 0x18) (flushesArithRust V.op V.mul) bF ∧ FormAtH M (sl V.sp 0xf0) (rF V 0) b0 ∧
    FormAtH M (sl V.sp 0x108) (rF V 1) b1 ∧ r .x19 = M.getMem (sl V.sp 0xf8) ∧ r .x23 = M.getMem (sl V.sp 0x100)

variable {V : Ent} {L : Link} {need : Nat}

theorem alc_of {sp : Word} {r r' : Reg → Word} (h : Alc r) (habi : AbiRegs sp r r') : Alc r' :=
  ⟨habi.2.2.2.2.2.2.2.1.trans h.1, habi.2.1.trans h.2⟩

theorem ar_two (m : Bool) : arithResult m = [(arithResult m).getD 0 {}, (arithResult m).getD 1 {}] := by
  cases m <;> rfl

set_option rv_sym.heap true in
/-- **Labels 772 to 777**: `prod(FP, O_C, 0)` into `sp + 0x120`. -/
theorem segP (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on J772 D r M g lv)
    (k : ∀ r M g lv, K1 V (D + prodP) r M g lv → At V 1556 r M) : At V 1544 r M := by
  obtain ⟨b0, b1, ⟨bF, hB, hA, hF⟩, h0, h1, h19, h23⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have hin : ∀ b ∈ bF ++ (b0 ++ b1), b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  unfold At
  rv_introT h2
  rv_symTH hp stop [1555]
  refine fa_prod_call hO hP hS (base_regs hO hB (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x9 ..).trans hB.sret))
    (by body_at) (callee_site hL.prod hL.s50 (Tactic.rf_get_x1 ..)) (o := 0x120) (by decide) (by decide)
    (Tactic.rf_get_x10 ..) fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨b0, b1, bF, bc, hB',
      alc_of ⟨(Tactic.rf_get_x22 ..).trans hA.1, (Tactic.rf_get_x8 ..).trans hA.2⟩ habi,
      hK.flushes (by decide) (by decide) hF (fun b hb => hin b (List.mem_append_left _ hb)),
      hK.form (by decide) (by decide) h0 (fun b hb => hin b (by simp [hb])),
      hK.form (by decide) (by decide) h1 (fun b hb => hin b (by simp [hb])), ?_,
      habi.2.2.2.2.1.trans (h19.trans (hK.1 _ (by decide) (by decide)).symm),
      habi.2.2.2.2.2.2.2.2.1.trans (h23.trans (hK.1 _ (by decide) (by decide)).symm)⟩
  rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 .., Tactic.rf_get_x13 ..] at hF'
  exact hF'

set_option rv_sym.heap true in
/-- **Labels 778 to 783**: `memory(&mut sp[0x18], sp[0x120], CNT_C, &result)`. -/
theorem segM (hO : OkP V L need) {D P : Nat}
    (hP : D + memoryP 4 4 (prodRust ArithCol.fp ArithCol.oC 0) ArithCol.cntC (arithResult V.mul) ≤ P)
    (hS : Stops V P) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : K1 V D r M g lv)
    (k : ∀ r M g lv, K2 V (D + memoryP 4 4 (prodRust ArithCol.fp ArithCol.oC 0) ArithCol.cntC (arithResult V.mul))
      r M g lv → At V 1568 r M) : At V 1556 r M := by
  have hO' := hO.toOk
  obtain ⟨b0, b1, bF, bc, hB, hA, hF, h0, h1, hc, h19, h23⟩ := hC
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have h2 := hB.hsp
  have hin : ∀ b ∈ b0 ++ b1, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (by simp at hb ⊢; tauto)
  have hfr := hO'.fr
  have hsl : sl V.sp 0xf0 + 24#64 = sl V.sp 0x108 := addN _ _ _
  have hV : FormSliceAtH M (sl V.sp 0xf0) (arithResult V.mul) (b0 ++ b1) := by
    rw [ar_two]
    exact Tables.T14.slice2 (by rw [fa_sl_toNat hO' (by decide)]; omega) h0 (by rw [hsl]; exact h1)
  unfold At
  rv_introT h2
  rv_symTH hp stop [1567]
  refine fa_memory_call hO (f := aF3 V.op) hP hS (base_regs hO' hB (Tactic.rf_get_x2 ..)
    ((Tactic.rf_get_x9 ..).trans hB.sret)) (Bo := b0 ++ b1) (bF := bF) (abs := bc)
    (List.perm_append_comm.append_right bc)
    (by body_at) (callee_site hL.memory hL.s51 (Tactic.rf_get_x1 ..)) (o := 0x18) (oa := 0x120) (ov := 0xf0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Tactic.rf_get_x10 ..)
    (Tactic.rf_get_x11 ..) (by rw [Tactic.rf_get_x12 ..]; rfl) (Tactic.rf_get_x13 ..) hF hc
    (by cases V.mul <;> rfl) hV (fun b hb => hb) fun r' M' g' lv' bs hB' hF' habi hK => k r' M' g' lv'
      ⟨b0, b1, bs, hB', alc_of ⟨(Tactic.rf_get_x22 ..).trans hA.1, (Tactic.rf_get_x8 ..).trans hA.2⟩ habi,
      by rw [← aF3_full]; exact hF', hK.form (by decide) (by decide) h0 (fun b hb => by simp [hb]),
      hK.form (by decide) (by decide) h1 (fun b hb => by simp [hb]),
      habi.2.2.2.2.1.trans (h19.trans (hK.1 _ (by decide) (by decide)).symm),
      habi.2.2.2.2.2.2.2.2.1.trans (h23.trans (hK.1 _ (by decide) (by decide)).symm)⟩


/-- **`sret`'s words against the frame and the heap**: no frame slot, in no block in use but the entry's, kept by the
allocator, outside the static data. -/
theorem sret_apart (hO : Ok V L need) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) (hl : ∀ c ∈ V.live, c ∈ lv) {a : Word}
    (ha : (V.R0 .x10).toNat ≤ a.toNat ∧ a.toNat < (V.R0 .x10).toNat + 48) :
    (∀ o, o < 0x1a0 → sl V.sp o ≠ a) ∧ (∀ c ∈ lv, c ∉ V.live → ¬ c.Mem a.toNat) ∧ KeepA V.env g a ∧
      (a.toNat < V.env.staticLo.toNat ∨ V.env.staticHi.toNat ≤ a.toNat) := by
  have hfr := hO.fr
  have hae := hO.fx.hae
  have hss := V.env.stat_le_stack
  have hlay := V.env.layout
  rw [hae] at hss hlay; simp only [AllocEnv.image] at hss hlay
  have hsl : ∀ o, o < 0x1a0 → (sl V.sp o).toNat = V.sp.toNat + o := fun o ho => fa_sl_toNat hO ho
  rcases (sret_loc hO).2 with h | ⟨c0, hc0, h1, h2⟩
  · refine ⟨fun o ho he => ?_, fun c hc _ hm => ?_, keepA_out hA.1 ⟨?_, ?_⟩, .inr (by omega)⟩
    · have := congrArg BitVec.toNat he; rw [hsl o ho] at this; omega
    · have := fa_blk_bd hO hA hc; simp only [Hole.Mem, Hole.stop] at hm; omega
    all_goals rw [hae]; simp only [AllocEnv.image]; omega
  · have hb0 := fa_blk_bd hO hA (hl c0 hc0)
    simp only [Hole.stop] at h2
    refine ⟨fun o ho he => ?_, fun c hc hcl hm => ?_, keepA_live hA.1 ?_ (hl c0 hc0) ⟨by omega, by
      simp only [Hole.stop]; omega⟩, .inl (by omega)⟩
    · have := congrArg BitVec.toNat he; rw [hsl o ho] at this; omega
    · have hne : c ≠ c0 := fun e => hcl (e ▸ hc0)
      have := Layout.live_disj hA hc (hl c0 hc0) hne
      simp only [Disj, Hole.Mem, Hole.stop] at this hm; omega
    · rw [hae]; simp only [AllocEnv.image]; omega

/-- **The move to `sret`** (labels 784 to 795): the `Flushes` at `sp + 0x18` copied to `sret`'s 48 bytes, into the
tail's state `TB` against the memory after it, the other blocks' words and the frame slots kept. -/
theorem move_tb (hO : Ok V L need) {D : Nat} {B bs : List Hole} {r : Reg → Word} {M Ms : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (B ++ bs) r M g lv)
    (hF : FlushesAtH M (sl V.sp 0x18) (flushesArithRust V.op V.mul) bs)
    (hf : FrameW (fun a => (V.R0 .x10).toNat ≤ a.toNat ∧ a.toNat < (V.R0 .x10).toNat + 48) M Ms)
    (hc : Ms.code = M.code)
    (hw : ∀ o, o < 48 → o % 8 = 0 →
      Ms.getMem (V.R0 .x10 + BitVec.ofNat 64 o) = M.getMem (sl V.sp 0x18 + BitVec.ofNat 64 o))
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hA : Alc r') :
    TB V D bs B Ms r' Ms g lv ∧ Kp V B M Ms := by
  have hl : ∀ c ∈ V.live, c ∈ lv := fun c hc => hB.heap.2.1.symm.subset (List.mem_append_right _ hc)
  have key := fun a => sret_apart hO hB.heap.1 hl (a := a)
  have hlv : ∀ c ∈ B ++ bs, c ∈ lv ∧ c ∉ V.live := fun c hc =>
    ⟨hB.heap.2.1.symm.subset (List.mem_append_left _ hc), (hB.heap.2.2.1 c hc).1⟩
  have hslot : ∀ o, o < 0x1a0 → Ms.getMem (sl V.sp o) = M.getMem (sl V.sp o) := fun o ho =>
    hf _ fun h => (key _ h).1 o ho rfl
  have hblk : ∀ c ∈ B ++ bs, ∀ a : Word, c.Mem a.toNat → Ms.getMem a = M.getMem a := fun c hc a hm =>
    hf _ fun h => (key _ h).2.1 c (hlv c hc).1 (hlv c hc).2 hm
  refine ⟨⟨⟨Ms, ⟨h2, hO.ctx.km M Ms (fun o ho _ => hslot o ho) hB.saved, trivial,
      ⟨allocAt_frame hB.heap.1 hf fun a h => (key a h).2.2.1, hB.heap.2.1, hB.heap.2.2.1, hB.heap.2.2.2⟩,
      FrameW.refl _ _, V.env.static_frame M Ms (fun a h1 h2 => hf a fun h => by
        rcases (key a h).2.2.2 with h' | h' <;> omega) hB.static, rfl⟩,
      FrameW.trans (hB.frame.mono fun a h => .inl h) hf fun a h => .inr h, hc.trans hB.code⟩,
    Tables.flushesAtH_move hF hw fun y ⟨c, hc, hm⟩ => hblk c (List.mem_append_right _ hc) y hm, hA, Kp.refl _ _⟩,
    fun o ho => hslot o ho, fun c hc a hm => hblk c (List.mem_append_left _ hc) a hm⟩


/-- The memory after the move's six stores (labels 790 to 795), the loads (784 to 789) from `M`. -/
def mvM (M : MachineState) (x sp : Word) : MachineState :=
  (((((M.setMem (x + 32#64) (M.getMem (sp + 56#64))).setMem (x + 40#64) (M.getMem (sp + 64#64))).setMem x
    (M.getMem (sp + 24#64))).setMem (x + 8#64) (M.getMem (sp + 32#64))).setMem (x + 16#64)
    (M.getMem (sp + 40#64))).setMem (x + 24#64) (M.getMem (sp + 48#64))

theorem o48 {o : Nat} (h1 : o < 48) (h2 : o % 8 = 0) :
    o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by omega

theorem add_ofNat_zero (p : Word) : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p

theorem offs_ne {x : Word} (hx : x.toNat + 48 < 2 ^ 64) {a b : Nat} (ha : a < 48) (hb : b < 48) (h : a ≠ b) :
    x + BitVec.ofNat 64 a ≠ x + BitVec.ofNat 64 b := fun he => by
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this; omega

theorem offs_ne0 {x : Word} (hx : x.toNat + 48 < 2 ^ 64) {a : Nat} (ha : a < 48) (h : a ≠ 0) :
    x + BitVec.ofNat 64 a ≠ x := fun he => by
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat (by omega)] at this; omega

/-- **The move's six stores**: within `sret`'s 48 bytes, the `Flushes`' words at `sp + 0x18` there. -/
theorem mv_ok {M : MachineState} {x sp : Word} (hx : x.toNat + 48 < 2 ^ 64) :
    FrameW (fun a => x.toNat ≤ a.toNat ∧ a.toNat < x.toNat + 48) M (mvM M x sp) ∧ (mvM M x sp).code = M.code ∧
      ∀ o, o < 48 → o % 8 = 0 →
        (mvM M x sp).getMem (x + BitVec.ofNat 64 o) = M.getMem (sl sp 0x18 + BitVec.ofNat 64 o) := by
  have w : ∀ k, k < 48 →
      x.toNat ≤ (x + BitVec.ofNat 64 k).toNat ∧ (x + BitVec.ofNat 64 k).toNat < x.toNat + 48 :=
    fun k hk => by rw [toNat_add_ofNat (by omega)]; omega
  refine ⟨((((((FrameW.refl _ M).setMem (w 32 (by decide))).setMem (w 40 (by decide))).setMem
    ⟨le_refl _, by omega⟩).setMem (w 8 (by decide))).setMem (w 16 (by decide))).setMem (w 24 (by decide)),
    by simp only [mvM, MachineState.code_setMem], fun o h1 h2 => ?_⟩
  obtain rfl | rfl | rfl | rfl | rfl | rfl := o48 h1 h2
  all_goals unfold mvM
  all_goals try rw [add_ofNat_zero]
  all_goals rw [addN]
  all_goals simp (disch := first
    | exact offs_ne hx (by decide) (by decide) (by decide)
    | exact offs_ne0 hx (by decide) (by decide)
    | exact (offs_ne0 hx (by decide) (by decide)).symm) only [MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne]

/-- **After the move**: the two drops and the epilogue from the tail's state, the first loop entered (`s1`, `s2` its
cursor and end, `s3` its buffer) or skipped. -/
theorem after_move (hO : Ok V L need) {D : Nat} {b0 b1 bF : List Hole} {r : Reg → Word} {Ms : MachineState}
    {g : LHeap} {lv : List Hole} (hT : TB V D bF (b0 ++ b1) Ms r Ms g lv)
    (h0 : FormAtH Ms (sl V.sp 0xf0) (rF V 0) b0) (h1 : FormAtH Ms (sl V.sp 0x108) (rF V 1) b1)
    (k : From V (V.on CR D) 1760) {w : Word} (hw : w = Ms.getMem (sl V.sp 0x100))
    (h19 : r .x19 = Ms.getMem (sl V.sp 0xf8)) :
    (r .x9 = r .x19 + 8#64 → r .x18 = r .x9 + (w <<< 5 + w <<< 3) → w ≠ 0#64 → At V 1610 r Ms) ∧
      (w = 0#64 → At V 1634 r Ms) := by
  obtain ⟨cap0, ptr0, buf0, ebs0, h0c, h0p, h0l, hn0, hcap0, hw0, hbuf0, hlen0, hT0, rfl⟩ := h0
  obtain ⟨cap1, ptr1, buf1, ebs1, h1c, h1p, h1l, hn1, hcap1, hw1, hbuf1, hlen1, hT1, rfl⟩ := h1
  simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, addN,
    Nat.add_zero, Nat.reduceAdd] at h0c h0p h0l h1c h1p h1l
  simp only [GenF.Layouts.VecUsizeE.byteSize] at hw0 hbuf0 hT0 hw1 hbuf1 hT1
  generalize (rF V 0).terms = ts0 at h0l hn0 hlen0 hT0
  generalize (rF V 1).terms = ts1 at h1l hn1 hlen1 hT1
  have kC : ∀ r' M' g' lv', LX V D bF [] Ms .x9 ptr1 buf1 r' M' g' lv' → At V 1706 r' M' :=
    fun r' M' g' lv' hX => partC hO h1c hcap1 hbuf1 hX k
  have kL1 : ∀ r' M' g' lv', LJ V D bF [] Ms .x9 .x18 .x19 ptr1 buf1 ebs1 ts1.length 0 r' M' g' lv' →
      At V 1682 r' M' :=
    fun r' M' g' lv' hJ => loop_gen (bk := 1678)
      (fun j r M g lv hJ kN => term1 hO hn1 hw1 hbuf1 hlen1 hT1 hJ kN)
      (fun j r M g lv hN kJ kX => next1 (n := ts1.length) hO hlen1 (by omega) hN kJ kX) kC ts1.length 0 r' M' g' lv'
      (by omega) hJ
  have kB : ∀ r' M' g' lv', LX V D bF (buf1 ++ ebs1.flatten) Ms .x19 ptr0 buf0 r' M' g' lv' → At V 1634 r' M' :=
    fun r' M' g' lv' hX => partB hO h0c hcap0 hw0 hbuf0 hX fun r' M' g' lv' hY =>
      partB2 hO h1p h1l hn1 hw1 hbuf1 hlen1 (by rw [List.append_nil]; exact hY) kL1 kC
  have kL0 : ∀ r' M' g' lv', LJ V D bF (buf1 ++ ebs1.flatten) Ms .x19 .x9 .x18 ptr0 buf0 ebs0 ts0.length 0
      r' M' g' lv' → At V 1610 r' M' :=
    fun r' M' g' lv' hJ => loop_gen (bk := 1606)
      (fun j r M g lv hJ kN => term0 hO hn0 hw0 hbuf0 hlen0 hT0 hJ kN)
      (fun j r M g lv hN kJ kX => next0 (n := ts0.length) hO hlen0 (by omega) hN kJ kX) kB ts0.length 0 r' M' g' lv'
      (by omega) hJ
  have e0 : w = BitVec.ofNat 64 ts0.length := hw.trans h0l
  refine ⟨fun h9 h18 hne => kL0 _ _ _ _ (ent hO hn0 hw0 hbuf0 hT (fun e => hne (by rw [e0, e]))
    (h19.trans h0p) e0 rfl h9 h18), fun hz => kB _ _ _ _ (entx ?_ hT (h19.trans h0p))⟩
  rw [hlen0]; exact (ofNat_eq (by omega) (by decide)).1 (e0.symm.trans hz)

set_option rv_sym.heap true in
/-- **Labels 784 to 802**: the move to `sret`, then the first `Form`'s terms' loop entered or skipped. -/
theorem segV (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : K2 V D r M g lv) (k : From V (V.on CR D) 1760) : At V 1568 r M := by
  obtain ⟨b0, b1, bF, hB, hA, hF, h0, h1, h19, h23⟩ := hC
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  have h9 := hB.sret
  have hl : ∀ c ∈ V.live, c ∈ lv := fun c hc => hB.heap.2.1.symm.subset (List.mem_append_right _ hc)
  have hsN : (V.R0 .x10).toNat % 8 = 0 ∧ ((V.sp.toNat + 0x1a0 ≤ (V.R0 .x10).toNat ∧
      (V.R0 .x10).toNat + 48 ≤ 0xc0000000) ∨ (0x20000000 ≤ (V.R0 .x10).toNat ∧
      (V.R0 .x10).toNat + 48 ≤ 0x78000000)) := by
    refine ⟨(sret_loc hO).1, ?_⟩
    rcases (sret_loc hO).2 with h | ⟨c, hc, h1, h2⟩
    · exact .inl (by omega)
    · have := fa_blk_bd hO hB.heap.1 (hl c hc); simp only [Hole.stop] at h2; exact .inr (by omega)
  have hx : (V.R0 .x10).toNat + 48 < 2 ^ 64 := by omega
  obtain ⟨hf, hc, hw⟩ := mv_ok (M := M) (sp := V.sp) hx
  have hmv := fun {r' : Reg → Word} (h2' : r' .x2 = V.sp) (hA' : Alc r') =>
    move_tb hO (B := b0 ++ b1) hB hF hf hc (fun o h1 h2 => by rw [hw o h1 h2]) h2' hA'
  have hk0 : ∀ o, o < 0x1a0 → (mvM M (V.R0 .x10) V.sp).getMem (sl V.sp o) = M.getMem (sl V.sp o) :=
    fun o ho => (hmv (r' := fun x => if x = .x22 then 0xa0002008#64 else if x = .x8 then 0xa0002010#64 else V.sp)
      (by simp) ⟨by simp, by simp⟩).2.1 o ho
  have hK := (hmv (r' := fun x => if x = .x22 then 0xa0002008#64 else if x = .x8 then 0xa0002010#64 else V.sp)
    (by simp) ⟨by simp, by simp⟩).2
  have h0' := Kp.form hK (by decide) h0 fun b hb => List.mem_append_left _ hb
  have h1' := Kp.form hK (by decide) h1 fun b hb => List.mem_append_right _ hb
  have hw' : r .x23 = (mvM M (V.R0 .x10) V.sp).getMem (sl V.sp 0x100) := h23.trans (hk0 0x100 (by decide)).symm
  have h19' : r .x19 = (mvM M (V.R0 .x10) V.sp).getMem (sl V.sp 0xf8) := h19.trans (hk0 0xf8 (by decide)).symm
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hR := And.intro h2 (And.intro h9 (And.intro hA.1 hA.2))
  unfold At
  rv_introT hR
  rv_symTH hp stop [1610, 1634]
  · refine (after_move hO (hmv ?_ ?_).1 h0' h1' k hw' ?_).2 hc
    · rfl
    · exact ⟨rfl, rfl⟩
    · exact h19'
  · refine (after_move hO (hmv ?_ ?_).1 h0' h1' k hw' ?_).1 ?_ ?_ hc
    · rfl
    · exact ⟨rfl, rfl⟩
    · exact h19'
    · rfl
    · rfl

end T

open T in
/-- **The tail** (labels 772 to 879). -/
theorem gT : GT := by
  intro V L need hO D hS k r M g lv hC
  have hO' := hO.toOk
  refine segP hO' (P := D + cT V.mul) (by simp only [cT]; omega) hS hC fun r M g lv h1 => ?_
  refine segM hO (P := D + cT V.mul) (by simp only [cT]; omega) hS h1 fun r M g lv h2 => ?_
  exact segV hO' (D := D + cT V.mul) (by simpa only [cT, Nat.add_assoc] using h2) k

end Rv64mc.ProofF.Layout.FlushesArith

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.gT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.gT

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.segP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.segP

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.segM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.segM

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.move_tb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.move_tb

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.mv_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.mv_ok

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.after_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.after_move

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.segV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.segV
