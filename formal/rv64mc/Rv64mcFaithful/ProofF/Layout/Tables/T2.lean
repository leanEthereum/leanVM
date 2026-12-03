/-
  Rv64mcFaithful.ProofF.Layout.Tables.T2

  **T2 of `tables`** (`GT2`, labels 60 to 151): the operands `col(2 + k, 0)` of `flushes_keccak`'s `bytecode` call,
  for `k < 8`. Each of the eight steps moves the `Form` in the scratch slot `sp + 0x2c0` into the operands' buffer
  (three stores into its block) and calls `col(3 + k, 0)` into the slot again (`col_call`).

  ## Main definitions

  * `S`: the state after `k` steps (at labels 60, 71, 82, 93, 105, 117, 128, 140, 152)

  ## Main results

  * `kOperands_take_succ`, `seg_tail`, `seg0` to `seg7`, `gT2`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Call
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

/-- **After `k` of T2's steps**: `C60`'s facts with the buffer's first `k` operands, `col(2 + k, 0)` in the scratch
slot, and the column constants set so far (`s3 = 6` from step 4, `s5 = 7` from 5, `s4 = 9` from 7, `s7 = 10` from
8). -/
def S (V : Ent) (D k : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF ob ebs bc, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ [ob] ++ ebs.flatten ++ bc) r M g lv ∧ Alc r ∧
    r .x18 = 1#64 ∧ r .x26 = 8#64 ∧ (4 ≤ k → r .x19 = 6#64) ∧ (5 ≤ k → r .x21 = 7#64) ∧
    (7 ≤ k → r .x20 = 9#64) ∧ (8 ≤ k → r .x23 = 10#64) ∧ FlushesAtH M (sl V.sp 0x4c0) kf0 bF ∧
    ob.addr = (r .x22).toNat ∧ ob.size = alignSize 0x120 ∧ (r .x22).toNat % 8 = 0 ∧
    Layout.ArrH GenF.Layouts.Form.byteSize FormAtH M (r .x22) (kOperands.take k) ebs ∧
    FormAtH M (sl V.sp 0x2c0) (colRust (2 + k) 0) bc

theorem kOperands_take_succ {k : Nat} (hk : k < 8) :
    kOperands.take (k + 1) = kOperands.take k ++ [colRust (2 + k) 0] := by
  interval_cases k <;> rfl

theorem kOperands_take_length {k : Nat} (hk : k ≤ 12) : (kOperands.take k).length = k := by
  rw [List.length_take]; simp only [kOperands, List.length_map, List.length_append, KeccakCol.oM, List.length_cons,
    List.length_nil]; omega

variable {V : Ent} {L : Link} {need : Nat}

theorem getMem_base_ne {M : MachineState} {t d v : Word} (h : 0#64 ≠ d) :
    (M.setMem (t + d) v).getMem t = M.getMem t := by
  simpa only [BitVec.add_zero] using getMem_sl_ne (M := M) (t := t) (v := v) h

theorem getMem_ne_base {M : MachineState} {t c v : Word} (h : c ≠ 0#64) :
    (M.setMem t v).getMem (t + c) = M.getMem (t + c) := by
  simpa only [BitVec.add_zero] using getMem_sl_ne (M := M) (t := t) (v := v) (d := 0#64) h

/-- **A step's stores and reads**: the frame of three stores into the buffer's slot, their values read back. -/
macro "t2_mem" e22:ident : tactic =>
  `(tactic| (all_goals first
    | (repeat refine FrameW.setMem ?_ ?_
       all_goals first
        | exact FrameW.refl _ _
        | (beta_reduce; first | (rw [$e22:ident _ (by decide)]; omega) | omega))
    | (simp (disch := decide) only [sl, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, getMem_sl_ne, getMem_base_ne,
        getMem_ne_base, MachineState.getMem_setMem_eq])))

/-- A store into the heap window hits no code. -/
theorem nc_heap (hO : Ok V L need) {M : MachineState} (hc : M.code = V.m0.code) {x : Word}
    (h1 : 0x10000000 ≤ x.toNat) (h2 : x.toNat + 8 ≤ 0x78000000) : noCodeAt M x 8 = true :=
  (hO.pre.2.after hc).noCodeAt (inWindow_iff.2 (by omega)) (by decide)

/-- **One step after its stores**: from `S k` at `M`, the scratch `Form` stored into the buffer's slot `k` (the
memory `M1` differing from `M` only there), the call's arguments `col(3 + k, 0)` into `sp + 0x2c0`, the call, to
`S (k + 1)` at `D + colP`. -/
theorem seg_tail (hO : Ok V L need) {D P k : Nat} (hk8 : k < 8) (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hSk : S V D k r M g lv)
    {r1 : Reg → Word} {M1 : MachineState}
    (hf : FrameW (fun a => (r .x22).toNat + 24 * k ≤ a.toNat ∧ a.toNat < (r .x22).toNat + 24 * k + 24) M M1)
    (hw0 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * k)) = M.getMem (sl V.sp 0x2c0))
    (hw8 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * k + 8)) = M.getMem (sl V.sp 0x2c8))
    (hw16 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * k + 16)) = M.getMem (sl V.sp 0x2d0))
    (hcode : M1.code = M.code) (h2 : r1 .x2 = V.sp) (h10 : r1 .x10 = sl V.sp 0x2c0)
    (h11 : r1 .x11 = BitVec.ofNat 64 (3 + k)) (h12 : r1 .x12 = 0#64)
    (hr : r1 .x8 = r .x8 ∧ r1 .x9 = r .x9 ∧ r1 .x18 = r .x18 ∧ r1 .x22 = r .x22 ∧ r1 .x26 = r .x26)
    (hx : (4 ≤ k + 1 → r1 .x19 = 6#64) ∧ (5 ≤ k + 1 → r1 .x21 = 7#64) ∧ (7 ≤ k + 1 → r1 .x20 = 9#64) ∧
      (8 ≤ k + 1 → r1 .x23 = 10#64))
    {pc pc' : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.col.idx) (hpc : pc + 1 = pc')
    (kS : ∀ r M g lv, S V (D + colP) (k + 1) r M g lv → At V pc' r M) : At V pc r1 M1 := by
  subst hpc
  obtain ⟨bF, ob, ebs, bc, hB, ⟨h9, h8⟩, h18, h26, -, -, -, -, hF, hoa, hos, h22a, hE, hC⟩ := hSk
  have hfr := hO.fr
  have hA := hB.heap.1
  have hp := hB.heap.2.1
  have hin : ∀ b ∈ bF ++ [ob] ++ ebs.flatten ++ bc, b ∈ lv := fun b hb =>
    hp.symm.subset (List.mem_append_left _ hb)
  have hnd : (bF ++ [ob] ++ ebs.flatten ++ bc).Nodup :=
    (List.nodup_append.1 (hp.nodup_iff.1 (canon_nodup hA.1.2.2.1))).1
  have hob : ob ∈ bF ++ [ob] ++ ebs.flatten ++ bc := by simp
  have hobl := hin ob hob
  have hbh := blk_heap hO hA hobl
  have hal := le_alignSize' 0x120
  simp only [GenF.Layouts.Form.byteSize] at hE
  -- a block other than `ob` misses the step's window
  have hapart : ∀ b ∈ bF ++ [ob] ++ ebs.flatten ++ bc, b ≠ ob → ∀ y : Word, b.Mem y.toNat →
      ¬ ((r .x22).toNat + 24 * k ≤ y.toNat ∧ y.toNat < (r .x22).toNat + 24 * k + 24) := fun b hb hne y hy hw => by
    have hd := Layout.live_disj hA hobl (hin b hb) (Ne.symm hne)
    simp only [Disj, Hole.Mem, Hole.stop] at hd hy
    omega
  have hno : ob ∉ bF ++ (ebs.flatten ++ bc) := by
    have : (bF ++ ob :: (ebs.flatten ++ bc)).Nodup := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append,
        List.nil_append] using hnd
    exact (List.nodup_cons.1 (List.nodup_middle.1 this)).1
  have hk8' : k ≤ 12 := by omega
  -- the stores' frame inside `ob`
  have hfo : FrameW (fun a => ob.Mem a.toNat) M M1 :=
    hf.mono fun a ha => by simp only [Hole.Mem, Hole.stop]; omega
  have hB1 := base_storeB hO hB hob hfo hcode h2
  have hout : ∀ b ∈ bF ++ [ob] ++ ebs.flatten ++ bc, b ≠ ob → ∀ y : Word, b.Mem y.toNat →
      M1.getMem y = M.getMem y := fun b hb hne y hy => hf y (hapart b hb hne y hy)
  have nob : ∀ b, b ∈ bF ∨ b ∈ ebs.flatten ∨ b ∈ bc →
      b ∈ bF ++ [ob] ++ ebs.flatten ++ bc ∧ b ≠ ob :=
    fun b hb => ⟨by rcases hb with h | h | h <;> simp [h], fun he => hno (by
      subst he; rcases hb with h | h | h <;> simp [h])⟩
  -- the scratch `Form` now in slot `k`
  have hC1 : FormAtH M1 (r .x22 + BitVec.ofNat 64 (24 * k)) (colRust (2 + k) 0) bc := by
    refine Layout.formAtH_move hC hw0 ?_ ?_ fun y ⟨b, hb, hm⟩ => hout b (nob b (.inr (.inr hb))).1
      (nob b (.inr (.inr hb))).2 y hm
    · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Layout.addN, hw8, sl_add8]
    · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, Layout.addN, hw16, sl, Layout.addN]
  have hE1 : Layout.ArrH 24 FormAtH M1 (r .x22) (kOperands.take k) ebs := by
    refine Layout.ArrH.keepF hE (by rw [kOperands_take_length hk8']; omega) fun y hy => ?_
    rcases hy with hy | ⟨b, hb, hm⟩
    · rw [kOperands_take_length hk8'] at hy; exact hf y (by omega)
    · exact hout b (nob b (.inr (.inl hb))).1 (nob b (.inr (.inl hb))).2 y hm
  have hE2 : Layout.ArrH 24 FormAtH M1 (r .x22) (kOperands.take (k + 1)) (ebs ++ [bc]) := by
    rw [kOperands_take_succ hk8]
    exact hE1.snoc (by rw [kOperands_take_length hk8']; exact hC1)
  have hF1 : FlushesAtH M1 (sl V.sp 0x4c0) kf0 bF :=
    flushes_keepG hf (fun o ho h => by
      rw [Layout.addN] at h; have := sl_toNat hO (o := 0x4c0 + o) (by omega); unfold sl at this; omega)
      hF fun b hb x h1 h3 => hapart b (nob b (.inl hb)).1 (nob b (.inl hb)).2 x ⟨h1, h3⟩
  refine col_call hO hP hS hB1 hi hc (o := 0x2c0) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc' hB' hF' habi hK => kS r' M' g' lv' ?_
  obtain ⟨a2, a8, a9, a18, a19, a20, a21, a22, a23, -, -, a26, -⟩ := habi
  obtain ⟨r8, r9, r18, r22, r26⟩ := hr
  obtain ⟨x19, x21, x20, x23⟩ := hx
  have eB : bF ++ [ob] ++ (ebs ++ [bc]).flatten = bF ++ [ob] ++ ebs.flatten ++ bc := by simp
  have hin' : ∀ b ∈ bF ++ [ob] ++ (ebs ++ [bc]).flatten, b ∈ lv := fun b hb => hin b (eB ▸ hb)
  refine ⟨bF, ob, ebs ++ [bc], bc', ?_, ⟨by rw [a9, r9, h9], by rw [a8, r8, h8]⟩, by rw [a18, r18, h18],
    by rw [a26, r26, h26], fun h => by rw [a19]; exact x19 h, fun h => by rw [a21]; exact x21 h,
    fun h => by rw [a20]; exact x20 h, fun h => by rw [a23]; exact x23 h,
    hK.flushes (by decide) (by decide) hF1 fun b hb => hin b (nob b (.inl hb)).1, by rw [a22, r22]; exact hoa, hos,
    by rw [a22, r22]; exact h22a, ?_, ?_⟩
  · rw [eB]; exact hB'
  · rw [a22, r22]
    simp only [GenF.Layouts.Form.byteSize]
    refine hK.arr hE2 (by rw [kOperands_take_length (by omega)]; omega) hobl (by omega)
      (by rw [kOperands_take_length (by omega)]; omega) fun b hb => hin' b (List.mem_append_right _ hb)
  · rw [h11, h12] at hF'
    have e3 : (BitVec.ofNat 64 (3 + k)).toNat = 2 + (k + 1) := by rw [BitVec.toNat_ofNat]; omega
    rwa [e3] at hF'

set_option rv_sym.heap true in
/-- Step 0: labels 60 to 70. -/
theorem seg0 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hSk : S V D 0 r M g lv)
    (kS : ∀ r M g lv, S V (D + colP) 1 r M g lv → At V 142 r M) : At V 120 r M := by
  have hS0 := hSk
  obtain ⟨bF, ob, ebs, bc, hB, -, -, -, y19, y21, y20, y23, -, hoa, hos, h22a, -, -⟩ := hSk
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hbh := blk_lo hO hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp)) : ob ∈ lv)
  have hal := le_alignSize' 0x120
  have hx22 : 0x20000000 ≤ (r .x22).toNat ∧ (r .x22).toNat + 0x120 ≤ 0x78000000 := by omega
  have e22 : ∀ o, o < 0x120 → (r .x22 + BitVec.ofNat 64 o).toNat = (r .x22).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [141]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    first | (rw [e22 _ (by decide)]; omega) | omega
  refine seg_tail hO (k := 0) (by decide) hP hS hS0 ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem])
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x22 .., Tactic.rf_get_x26 ..⟩
    ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    rfl (callee_site hL.col hL.s5 (Tactic.rf_get_x1 ..)) rfl kS
  t2_mem e22

set_option rv_sym.heap true in
/-- Step 1: labels 71 to 81. -/
theorem seg1 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hSk : S V D 1 r M g lv)
    (kS : ∀ r M g lv, S V (D + colP) 2 r M g lv → At V 164 r M) : At V 142 r M := by
  have hS0 := hSk
  obtain ⟨bF, ob, ebs, bc, hB, -, -, -, y19, y21, y20, y23, -, hoa, hos, h22a, -, -⟩ := hSk
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hbh := blk_lo hO hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp)) : ob ∈ lv)
  have hal := le_alignSize' 0x120
  have hx22 : 0x20000000 ≤ (r .x22).toNat ∧ (r .x22).toNat + 0x120 ≤ 0x78000000 := by omega
  have e22 : ∀ o, o < 0x120 → (r .x22 + BitVec.ofNat 64 o).toNat = (r .x22).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [163]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    (rw [e22 _ (by decide)]; omega)
  refine seg_tail hO (k := 1) (by decide) hP hS hS0 ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem])
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x22 .., Tactic.rf_get_x26 ..⟩
    ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    rfl (callee_site hL.col hL.s6 (Tactic.rf_get_x1 ..)) rfl kS
  t2_mem e22

set_option rv_sym.heap true in
/-- Step 2: labels 82 to 92. -/
theorem seg2 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hSk : S V D 2 r M g lv)
    (kS : ∀ r M g lv, S V (D + colP) 3 r M g lv → At V 186 r M) : At V 164 r M := by
  have hS0 := hSk
  obtain ⟨bF, ob, ebs, bc, hB, -, -, -, y19, y21, y20, y23, -, hoa, hos, h22a, -, -⟩ := hSk
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hbh := blk_lo hO hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp)) : ob ∈ lv)
  have hal := le_alignSize' 0x120
  have hx22 : 0x20000000 ≤ (r .x22).toNat ∧ (r .x22).toNat + 0x120 ≤ 0x78000000 := by omega
  have e22 : ∀ o, o < 0x120 → (r .x22 + BitVec.ofNat 64 o).toNat = (r .x22).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [185]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    (rw [e22 _ (by decide)]; omega)
  refine seg_tail hO (k := 2) (by decide) hP hS hS0 ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem])
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x22 .., Tactic.rf_get_x26 ..⟩
    ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    rfl (callee_site hL.col hL.s7 (Tactic.rf_get_x1 ..)) rfl kS
  t2_mem e22

set_option rv_sym.heap true in
/-- Step 3: labels 93 to 104. -/
theorem seg3 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hSk : S V D 3 r M g lv)
    (kS : ∀ r M g lv, S V (D + colP) 4 r M g lv → At V 210 r M) : At V 186 r M := by
  have hS0 := hSk
  obtain ⟨bF, ob, ebs, bc, hB, -, -, -, y19, y21, y20, y23, -, hoa, hos, h22a, -, -⟩ := hSk
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hbh := blk_lo hO hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp)) : ob ∈ lv)
  have hal := le_alignSize' 0x120
  have hx22 : 0x20000000 ≤ (r .x22).toNat ∧ (r .x22).toNat + 0x120 ≤ 0x78000000 := by omega
  have e22 : ∀ o, o < 0x120 → (r .x22 + BitVec.ofNat 64 o).toNat = (r .x22).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [209]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    (rw [e22 _ (by decide)]; omega)
  refine seg_tail hO (k := 3) (by decide) hP hS hS0 ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem])
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x22 .., Tactic.rf_get_x26 ..⟩
    ⟨fun _ => Tactic.rf_get_x19 ..,
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    rfl (callee_site hL.col hL.s8 (Tactic.rf_get_x1 ..)) rfl kS
  t2_mem e22

set_option rv_sym.heap true in
/-- Step 4: labels 105 to 116. -/
theorem seg4 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hSk : S V D 4 r M g lv)
    (kS : ∀ r M g lv, S V (D + colP) 5 r M g lv → At V 234 r M) : At V 210 r M := by
  have hS0 := hSk
  obtain ⟨bF, ob, ebs, bc, hB, -, -, -, y19, y21, y20, y23, -, hoa, hos, h22a, -, -⟩ := hSk
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hbh := blk_lo hO hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp)) : ob ∈ lv)
  have hal := le_alignSize' 0x120
  have hx22 : 0x20000000 ≤ (r .x22).toNat ∧ (r .x22).toNat + 0x120 ≤ 0x78000000 := by omega
  have e22 : ∀ o, o < 0x120 → (r .x22 + BitVec.ofNat 64 o).toNat = (r .x22).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [233]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    (rw [e22 _ (by decide)]; omega)
  refine seg_tail hO (k := 4) (by decide) hP hS hS0 ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem])
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x22 .., Tactic.rf_get_x26 ..⟩
    ⟨fun _ => (Tactic.rf_get_x19 ..).trans (y19 (by decide)),
      fun _ => Tactic.rf_get_x21 ..,
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    rfl (callee_site hL.col hL.s9 (Tactic.rf_get_x1 ..)) rfl kS
  t2_mem e22

set_option rv_sym.heap true in
/-- Step 5: labels 117 to 127. -/
theorem seg5 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hSk : S V D 5 r M g lv)
    (kS : ∀ r M g lv, S V (D + colP) 6 r M g lv → At V 256 r M) : At V 234 r M := by
  have hS0 := hSk
  obtain ⟨bF, ob, ebs, bc, hB, -, -, -, y19, y21, y20, y23, -, hoa, hos, h22a, -, -⟩ := hSk
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hbh := blk_lo hO hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp)) : ob ∈ lv)
  have hal := le_alignSize' 0x120
  have hx22 : 0x20000000 ≤ (r .x22).toNat ∧ (r .x22).toNat + 0x120 ≤ 0x78000000 := by omega
  have e22 : ∀ o, o < 0x120 → (r .x22 + BitVec.ofNat 64 o).toNat = (r .x22).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [255]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    (rw [e22 _ (by decide)]; omega)
  refine seg_tail hO (k := 5) (by decide) hP hS hS0 ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem])
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x22 .., Tactic.rf_get_x26 ..⟩
    ⟨fun _ => (Tactic.rf_get_x19 ..).trans (y19 (by decide)),
      fun _ => (Tactic.rf_get_x21 ..).trans (y21 (by decide)),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    rfl (callee_site hL.col hL.s10 (Tactic.rf_get_x1 ..)) rfl kS
  t2_mem e22

set_option rv_sym.heap true in
/-- Step 6: labels 128 to 139. -/
theorem seg6 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hSk : S V D 6 r M g lv)
    (kS : ∀ r M g lv, S V (D + colP) 7 r M g lv → At V 280 r M) : At V 256 r M := by
  have hS0 := hSk
  obtain ⟨bF, ob, ebs, bc, hB, -, -, -, y19, y21, y20, y23, -, hoa, hos, h22a, -, -⟩ := hSk
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hbh := blk_lo hO hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp)) : ob ∈ lv)
  have hal := le_alignSize' 0x120
  have hx22 : 0x20000000 ≤ (r .x22).toNat ∧ (r .x22).toNat + 0x120 ≤ 0x78000000 := by omega
  have e22 : ∀ o, o < 0x120 → (r .x22 + BitVec.ofNat 64 o).toNat = (r .x22).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [279]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    (rw [e22 _ (by decide)]; omega)
  refine seg_tail hO (k := 6) (by decide) hP hS hS0 ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem])
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x22 .., Tactic.rf_get_x26 ..⟩
    ⟨fun _ => (Tactic.rf_get_x19 ..).trans (y19 (by decide)),
      fun _ => (Tactic.rf_get_x21 ..).trans (y21 (by decide)),
      fun _ => Tactic.rf_get_x20 ..,
      fun h => absurd h (by decide)⟩
    rfl (callee_site hL.col hL.s11 (Tactic.rf_get_x1 ..)) rfl kS
  t2_mem e22

set_option rv_sym.heap true in
/-- Step 7: labels 140 to 151. -/
theorem seg7 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hSk : S V D 7 r M g lv)
    (kS : ∀ r M g lv, S V (D + colP) 8 r M g lv → At V 304 r M) : At V 280 r M := by
  have hS0 := hSk
  obtain ⟨bF, ob, ebs, bc, hB, -, -, -, y19, y21, y20, y23, -, hoa, hos, h22a, -, -⟩ := hSk
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hbh := blk_lo hO hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp)) : ob ∈ lv)
  have hal := le_alignSize' 0x120
  have hx22 : 0x20000000 ≤ (r .x22).toNat ∧ (r .x22).toNat + 0x120 ≤ 0x78000000 := by omega
  have e22 : ∀ o, o < 0x120 → (r .x22 + BitVec.ofNat 64 o).toNat = (r .x22).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [303]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    (rw [e22 _ (by decide)]; omega)
  refine seg_tail hO (k := 7) (by decide) hP hS hS0 ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem])
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x22 .., Tactic.rf_get_x26 ..⟩
    ⟨fun _ => (Tactic.rf_get_x19 ..).trans (y19 (by decide)),
      fun _ => (Tactic.rf_get_x21 ..).trans (y21 (by decide)),
      fun _ => (Tactic.rf_get_x20 ..).trans (y20 (by decide)),
      fun _ => Tactic.rf_get_x23 ..⟩
    rfl (callee_site hL.col hL.s12 (Tactic.rf_get_x1 ..)) rfl kS
  t2_mem e22

theorem gT2 : GT2 := by
  intro V L need hO D hS hk r M g lv hC
  obtain ⟨bF, ob, bc, hB, hA, h18, h26, hF, hoa, hos, h22, hC⟩ := hC
  have h0 : S V D 0 r M g lv := ⟨bF, ob, [], bc, by simpa only [List.flatten_nil, List.append_nil] using hB, hA, h18,
    h26, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), hF, hoa, hos, h22, Layout.ArrH.nil, hC⟩
  refine seg0 hO (by unfold cT2; omega) hS h0 fun r M g lv h => ?_
  refine seg1 hO (by unfold cT2; omega) hS h fun r M g lv h => ?_
  refine seg2 hO (by unfold cT2; omega) hS h fun r M g lv h => ?_
  refine seg3 hO (by unfold cT2; omega) hS h fun r M g lv h => ?_
  refine seg4 hO (by unfold cT2; omega) hS h fun r M g lv h => ?_
  refine seg5 hO (by unfold cT2; omega) hS h fun r M g lv h => ?_
  refine seg6 hO (by unfold cT2; omega) hS h fun r M g lv h => ?_
  refine seg7 hO (by unfold cT2; omega) hS h fun r M g lv h => ?_
  have e : D + colP + colP + colP + colP + colP + colP + colP + colP = D + cT2 := by unfold cT2; omega
  rw [e] at h
  obtain ⟨bF, ob, ebs, bc, hB, hA, h18, h26, y19, y21, y20, y23, hF, hoa, hos, h22, hE, hC⟩ := h
  exact hk r M g lv ⟨bF, ob, ebs, bc, hB, hA, h18, y19 (by decide), y20 (by decide), y21 (by decide),
    y23 (by decide), h26, hF, hoa, hos, h22, hE, hC⟩

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT2
