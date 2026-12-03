/-
  Rv64mcFaithful.ProofF.Layout.Tables.T3

  **T3 of `tables`** (`GT3`, labels 152 to 202): the last four operands of `flushes_keccak`'s `bytecode` call and the
  call. Steps 8 to 10 move the `Form` in the scratch slot `sp + 0x2c0` into the operands' buffer (three stores into
  its block) and call `col(3 + k, 0)` into the slot again (`col_call`), as T2's steps do; step 11 moves the last one,
  stores the `Vec<Form>` header `(12, s6, 12)` at `sp + 0x2c0` and calls `bytecode` on `kf0` at `sp + 0x4c0`
  (`bytecode_call`), from `C152` to `C203`.

  ## Main definitions

  * `T3.R`: the column constants in the callee-saved registers before step `k`
  * `T3.SK`: the state before step `k` (labels 152, 164, 176, 188)
  * `T3.YK`: the state after step `k`'s stores

  ## Main results

  * in `T3`: `take_succ`, `store`, `colT`, `tailB`, `seg8` to `seg10`, `seg11a`, `seg11b`
  * `gT3`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T2
import Rv64mcFaithful.ProofF.Layout.Tables.CallBC
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

namespace T3

/-- **The column constants before step `k`**: `C152`'s, then `s8 = 11` from step 9, `s9 = 12` from 10, `s11 = 13`
from 11. -/
def R (k : Nat) (r : Reg → Word) : Prop :=
  r .x18 = 1#64 ∧ r .x19 = 6#64 ∧ r .x20 = 9#64 ∧ r .x21 = 7#64 ∧ r .x23 = 10#64 ∧ r .x26 = 8#64 ∧
    (9 ≤ k → r .x24 = 11#64) ∧ (10 ≤ k → r .x25 = 12#64) ∧ (11 ≤ k → r .x27 = 13#64)

/-- **Before step `k`**: the buffer's first `k` operands, `col(2 + k, 0)` in the scratch slot. -/
def SK (V : Ent) (D k : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF ob ebs bc, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ [ob] ++ ebs.flatten ++ bc) r M g lv ∧ Alc r ∧
    R k r ∧ FlushesAtH M (sl V.sp 0x4c0) kf0 bF ∧ ob.addr = (r .x22).toNat ∧ ob.size = alignSize 0x120 ∧
    (r .x22).toNat % 8 = 0 ∧ Layout.ArrH 24 FormAtH M (r .x22) (kOperands.take k) ebs ∧
    FormAtH M (sl V.sp 0x2c0) (colRust (2 + k) 0) bc

/-- **After step `k`'s stores**: the buffer's first `k + 1` operands. -/
def YK (V : Ent) (D k : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF ob ebs, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ [ob] ++ ebs.flatten) r M g lv ∧
    FlushesAtH M (sl V.sp 0x4c0) kf0 bF ∧ ob.addr = (r .x22).toNat ∧ ob.size = alignSize 0x120 ∧
    (r .x22).toNat % 8 = 0 ∧ Layout.ArrH 24 FormAtH M (r .x22) (kOperands.take (k + 1)) ebs

theorem take_succ {k : Nat} (hk : k < 12) :
    kOperands.take (k + 1) = kOperands.take k ++ [colRust (2 + k) 0] := by
  interval_cases k <;> rfl

variable {V : Ent} {L : Link} {need : Nat}

/-- **A step's stores**: from `SK k` at `M`, the scratch `Form` stored into the buffer's slot `k` (the memory `M1`
differing from `M` only there), to `YK k`. -/
theorem store (hO : Ok V L need) {D k : Nat} (hk : k < 12) {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hSk : SK V D k r M g lv) {r1 : Reg → Word} {M1 : MachineState}
    (hf : FrameW (fun a => (r .x22).toNat + 24 * k ≤ a.toNat ∧ a.toNat < (r .x22).toNat + 24 * k + 24) M M1)
    (hw0 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * k)) = M.getMem (sl V.sp 0x2c0))
    (hw8 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * k + 8)) = M.getMem (sl V.sp 0x2c8))
    (hw16 : M1.getMem (r .x22 + BitVec.ofNat 64 (24 * k + 16)) = M.getMem (sl V.sp 0x2d0))
    (hcode : M1.code = M.code) (h2 : r1 .x2 = V.sp) (h22 : r1 .x22 = r .x22) : YK V D k r1 M1 g lv := by
  obtain ⟨bF, ob, ebs, bc, hB, -, -, hF, hoa, hos, h22a, hE, hC⟩ := hSk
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
  have hapart : ∀ b ∈ bF ++ [ob] ++ ebs.flatten ++ bc, b ≠ ob → ∀ y : Word, b.Mem y.toNat →
      ¬ ((r .x22).toNat + 24 * k ≤ y.toNat ∧ y.toNat < (r .x22).toNat + 24 * k + 24) := fun b hb hne y hy hw => by
    have hd := Layout.live_disj hA hobl (hin b hb) (Ne.symm hne)
    simp only [Disj, Hole.Mem, Hole.stop] at hd hy
    omega
  have hno : ob ∉ bF ++ (ebs.flatten ++ bc) := by
    have : (bF ++ ob :: (ebs.flatten ++ bc)).Nodup := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hnd
    exact (List.nodup_cons.1 (List.nodup_middle.1 this)).1
  have hk' : k ≤ 12 := by omega
  have hfo : FrameW (fun a => ob.Mem a.toNat) M M1 :=
    hf.mono fun a ha => by simp only [Hole.Mem, Hole.stop]; omega
  have hB1 := base_storeB hO hB hob hfo hcode h2
  have hout : ∀ b ∈ bF ++ [ob] ++ ebs.flatten ++ bc, b ≠ ob → ∀ y : Word, b.Mem y.toNat →
      M1.getMem y = M.getMem y := fun b hb hne y hy => hf y (hapart b hb hne y hy)
  have nob : ∀ b, b ∈ bF ∨ b ∈ ebs.flatten ∨ b ∈ bc →
      b ∈ bF ++ [ob] ++ ebs.flatten ++ bc ∧ b ≠ ob :=
    fun b hb => ⟨by rcases hb with h | h | h <;> simp [h], fun he => hno (by
      subst he; rcases hb with h | h | h <;> simp [h])⟩
  have hC1 : FormAtH M1 (r .x22 + BitVec.ofNat 64 (24 * k)) (colRust (2 + k) 0) bc := by
    refine Layout.formAtH_move hC hw0 ?_ ?_ fun y ⟨b, hb, hm⟩ => hout b (nob b (.inr (.inr hb))).1
      (nob b (.inr (.inr hb))).2 y hm
    · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Layout.addN, hw8, sl_add8]
    · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, Layout.addN, hw16, sl, Layout.addN]
  have hE1 : Layout.ArrH 24 FormAtH M1 (r .x22) (kOperands.take k) ebs := by
    refine Layout.ArrH.keepF hE (by rw [kOperands_take_length hk']; omega) fun y hy => ?_
    rcases hy with hy | ⟨b, hb, hm⟩
    · rw [kOperands_take_length hk'] at hy; exact hf y (by omega)
    · exact hout b (nob b (.inr (.inl hb))).1 (nob b (.inr (.inl hb))).2 y hm
  have hE2 : Layout.ArrH 24 FormAtH M1 (r .x22) (kOperands.take (k + 1)) (ebs ++ [bc]) := by
    rw [take_succ hk]
    exact hE1.snoc (by rw [kOperands_take_length hk']; exact hC1)
  have hF1 : FlushesAtH M1 (sl V.sp 0x4c0) kf0 bF :=
    flushes_keepG hf (fun o ho h => by
      rw [Layout.addN] at h; have := sl_toNat hO (o := 0x4c0 + o) (by omega); unfold sl at this; omega)
      hF fun b hb x h1 h3 => hapart b (nob b (.inl hb)).1 (nob b (.inl hb)).2 x ⟨h1, h3⟩
  have eB : bF ++ [ob] ++ (ebs ++ [bc]).flatten = bF ++ [ob] ++ ebs.flatten ++ bc := by simp
  exact ⟨bF, ob, ebs ++ [bc], by rw [eB]; exact hB1, hF1, by rw [h22]; exact hoa, hos, by rw [h22]; exact h22a,
    by rw [h22]; exact hE2⟩

/-- **A step's `col(3 + k, 0)` into the scratch slot**, `k < 11`: from `YK k`, the call, to `SK (k + 1)` at
`D + colP`. -/
theorem colT (hO : Ok V L need) {D P k : Nat} (hk : k < 11) (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hY : YK V D k r M g lv) (hA : Alc r)
    (hR : R (k + 1) r) (h10 : r .x10 = sl V.sp 0x2c0) (h11 : r .x11 = BitVec.ofNat 64 (3 + k))
    (h12 : r .x12 = 0#64) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.col.idx)
    (hpc : pc + 1 = pc') (kS : ∀ r M g lv, SK V (D + colP) (k + 1) r M g lv → At V pc' r M) : At V pc r M := by
  subst hpc
  obtain ⟨bF, ob, ebs, hB, hF, hoa, hos, h22a, hE⟩ := hY
  have hA' := hB.heap.1
  have hin : ∀ b ∈ bF ++ [ob] ++ ebs.flatten, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hobl : ob ∈ lv := hin ob (by simp)
  have hbh := blk_heap hO hA' hobl
  have hal := le_alignSize' 0x120
  have hk' : k + 1 ≤ 12 := by omega
  refine col_call hO hP hS hB hi hc (o := 0x2c0) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => kS r' M' g' lv' ?_
  obtain ⟨-, a8, a9, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27⟩ := habi
  obtain ⟨r18, r19, r20, r21, r23, r26, r24, r25, r27⟩ := hR
  refine ⟨bF, ob, ebs, bc, hB', ⟨by rw [a9]; exact hA.1, by rw [a8]; exact hA.2⟩,
    ⟨a18.trans r18, a19.trans r19, a20.trans r20, a21.trans r21, a23.trans r23, a26.trans r26,
      fun h => a24.trans (r24 h), fun h => a25.trans (r25 h), fun h => a27.trans (r27 h)⟩,
    hK.flushes (by decide) (by decide) hF fun b hb => hin b (by simp [hb]), by rw [a22]; exact hoa, hos,
    by rw [a22]; exact h22a, ?_, ?_⟩
  · rw [a22]
    exact hK.arr hE (by rw [kOperands_take_length hk']; omega) hobl (by omega)
      (by rw [kOperands_take_length hk']; omega) fun b hb => hin b (List.mem_append_right _ hb)
  · rw [h11, h12] at hF'
    have e3 : (BitVec.ofNat 64 (3 + k)).toNat = 2 + (k + 1) := by rw [BitVec.toNat_ofNat]; omega
    rwa [e3] at hF'

theorem kOperands_length : kOperands.length = 12 := rfl

/-- **Step 11's header and `bytecode`**: from `YK 11` at `M`, the header `(s9, s6, s9)` stored at `sp + 0x2c0` (the
memory `M2` differing from `M` only in `[0x2c0, 0x2d8)`), `bytecode(&mut sp[0x4c0], KECCAK_CNT_BC, OP_KECCAK,
sp[0x2c0])`, to `C203`. -/
theorem tailB (hO : OkP V L need) {D P : Nat}
    (hP : D + bytecodeP kf0.push.length kf0.pull.length keccakCntBcRust opKeccakRust kOperands ≤ P)
    (hS : Stops V P) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hY : YK V D 11 r M g lv)
    (hA : Alc r) (hR : R 11 r) {r1 : Reg → Word} {M2 : MachineState} (hf : FrameW (FW V 0x2c0 0x2d8) M M2)
    (hh0 : M2.getMem (sl V.sp 0x2c0) = r .x25) (hh8 : M2.getMem (sl V.sp 0x2c8) = r .x22)
    (hh16 : M2.getMem (sl V.sp 0x2d0) = r .x25) (hcode : M2.code = M.code) (h2 : r1 .x2 = V.sp)
    (h10 : r1 .x10 = sl V.sp 0x4c0) (h11 : r1 .x11 = 91#64) (h12 : r1 .x12 = 5#64)
    (h13 : r1 .x13 = sl V.sp 0x2c0)
    (hr : r1 .x8 = r .x8 ∧ r1 .x9 = r .x9 ∧ r1 .x18 = r .x18 ∧ r1 .x19 = r .x19 ∧ r1 .x20 = r .x20 ∧
      r1 .x21 = r .x21 ∧ r1 .x23 = r .x23 ∧ r1 .x24 = r .x24 ∧ r1 .x25 = r .x25 ∧ r1 .x26 = r .x26 ∧
      r1 .x27 = r .x27)
    {pc pc' : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.bytecode.idx) (hpc : pc + 1 = pc')
    (k : From V (V.on C203 (D + bytecodeP kf0.push.length kf0.pull.length keccakCntBcRust opKeccakRust kOperands))
      pc') : At V pc r1 M2 := by
  subst hpc
  have hO' := hO.toOk
  have hfr := hO'.fr
  obtain ⟨bF, ob, ebs, hB, hF, hoa, hos, h22a, hE⟩ := hY
  obtain ⟨r18, r19, r20, r21, r23, r26, r24, r25, r27⟩ := hR
  obtain ⟨q8, q9, q18, q19, q20, q21, q23, q24, q25, q26, q27⟩ := hr
  have hA' := hB.heap.1
  have hin : ∀ b ∈ bF ++ [ob] ++ ebs.flatten, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hobl : ob ∈ lv := hin ob (by simp)
  have hbh := blk_heap hO' hA' hobl
  have hal := le_alignSize' 0x120
  have e12 : kOperands.take (11 + 1) = kOperands := rfl
  rw [e12] at hE
  have hB2 := base_keep hO' hB hf (by decide) (by decide) hcode h2
  have hF2 := flushes_keep hO' hA' hf (a := 0x4c0) (by decide) (.inr (by decide)) hF
    fun b hb => hin b (by simp [hb])
  have hE2 : Layout.ArrH 24 FormAtH M2 (r .x22) kOperands ebs :=
    Layout.ArrH.keepF hE (by rw [kOperands_length]; omega) fun y hy => hf y fun hw => by
      unfold FW at hw
      rcases hy with hy | ⟨b, hb, hm⟩
      · rw [kOperands_length] at hy; omega
      · have := blk_heap hO' hA' (hin b (by simp [hb])); simp only [Hole.Mem, Hole.stop] at hm; omega
  have hV : FormsAtH M2 (sl V.sp 0x2c0) kOperands ([ob] ++ ebs.flatten) := by
    refine Layout.VecAtH.of_arr (cap := 12) ?_ ?_ ?_ (by rw [kOperands_length]) (by decide)
      (by simp only [GenF.Layouts.Form.byteSize]; omega) (.inr ⟨by decide, ob, rfl, hoa, by rw [hos]; rfl⟩) hE2
    · rw [sl, Layout.addN]; exact hh0.trans (r25 (by decide))
    · rw [sl, Layout.addN]; exact hh8
    · rw [sl, Layout.addN, kOperands_length]; exact hh16.trans (r25 (by decide))
  refine bytecode_call hO hP hS hB2 (Bo := []) (List.Perm.of_eq (by simp)) hi hc (o := 0x4c0) (ov := 0x2c0)
    (by decide) (by decide) (by decide) (by decide) (by decide) h10 (by rw [h11]; rfl) (by rw [h12]; rfl) h13
    hF2 hV fun r' M' g' lv' bs hB' hF' habi hK => k r' M' g' lv' ⟨bs, by simpa using hB', ?_⟩
  obtain ⟨-, a8, a9, a18, a19, a20, a21, -, a23, a24, a25, a26, a27⟩ := habi
  exact ⟨⟨by rw [a9, q9]; exact hA.1, by rw [a8, q8]; exact hA.2⟩, by rw [a18, q18, r18],
    by rw [a19, q19, r19], by rw [a20, q20, r20], by rw [a21, q21, r21], by rw [a23, q23, r23],
    by rw [a24, q24, r24 (by decide)], by rw [a25, q25, r25 (by decide)], by rw [a26, q26, r26],
    by rw [a27, q27, r27 (by decide)], hF'⟩

/-! ## The segments -/

set_option rv_sym.heap true in
/-- Step 8: labels 152 to 163. -/
theorem seg8 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hSk : SK V D 8 r M g lv)
    (kS : ∀ r M g lv, SK V (D + colP) 9 r M g lv → At V 328 r M) : At V 304 r M := by
  have hS0 := hSk
  obtain ⟨bF, ob, ebs, bc, hB, hA, hR, -, hoa, hos, h22a, -, -⟩ := hSk
  obtain ⟨r18, r19, r20, r21, r23, r26, -, -, -⟩ := hR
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
  rv_symTH hp stop [327]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    (rw [e22 _ (by decide)]; omega)
  refine colT hO (k := 8) (by decide) hP hS
    (store hO (k := 8) (by decide) hS0 ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x22 ..))
    ⟨(Tactic.rf_get_x9 ..).trans hA.1, (Tactic.rf_get_x8 ..).trans hA.2⟩
    ⟨(Tactic.rf_get_x18 ..).trans r18, (Tactic.rf_get_x19 ..).trans r19, (Tactic.rf_get_x20 ..).trans r20,
      (Tactic.rf_get_x21 ..).trans r21, (Tactic.rf_get_x23 ..).trans r23, (Tactic.rf_get_x26 ..).trans r26,
      fun _ => Tactic.rf_get_x24 .., fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s13 (Tactic.rf_get_x1 ..)) rfl kS
  t2_mem e22

set_option rv_sym.heap true in
/-- Step 9: labels 164 to 175. -/
theorem seg9 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hSk : SK V D 9 r M g lv)
    (kS : ∀ r M g lv, SK V (D + colP) 10 r M g lv → At V 352 r M) : At V 328 r M := by
  have hS0 := hSk
  obtain ⟨bF, ob, ebs, bc, hB, hA, hR, -, hoa, hos, h22a, -, -⟩ := hSk
  obtain ⟨r18, r19, r20, r21, r23, r26, r24, -, -⟩ := hR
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
  rv_symTH hp stop [351]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    (rw [e22 _ (by decide)]; omega)
  refine colT hO (k := 9) (by decide) hP hS
    (store hO (k := 9) (by decide) hS0 ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x22 ..))
    ⟨(Tactic.rf_get_x9 ..).trans hA.1, (Tactic.rf_get_x8 ..).trans hA.2⟩
    ⟨(Tactic.rf_get_x18 ..).trans r18, (Tactic.rf_get_x19 ..).trans r19, (Tactic.rf_get_x20 ..).trans r20,
      (Tactic.rf_get_x21 ..).trans r21, (Tactic.rf_get_x23 ..).trans r23, (Tactic.rf_get_x26 ..).trans r26,
      fun _ => (Tactic.rf_get_x24 ..).trans (r24 (by decide)), fun _ => Tactic.rf_get_x25 ..,
      fun h => absurd h (by decide)⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s14 (Tactic.rf_get_x1 ..)) rfl kS
  t2_mem e22

set_option rv_sym.heap true in
/-- Step 10: labels 176 to 187. -/
theorem seg10 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hSk : SK V D 10 r M g lv)
    (kS : ∀ r M g lv, SK V (D + colP) 11 r M g lv → At V 376 r M) : At V 352 r M := by
  have hS0 := hSk
  obtain ⟨bF, ob, ebs, bc, hB, hA, hR, -, hoa, hos, h22a, -, -⟩ := hSk
  obtain ⟨r18, r19, r20, r21, r23, r26, r24, r25, -⟩ := hR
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
  rv_symTH hp stop [375]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    (rw [e22 _ (by decide)]; omega)
  refine colT hO (k := 10) (by decide) hP hS
    (store hO (k := 10) (by decide) hS0 ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem])
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x22 ..))
    ⟨(Tactic.rf_get_x9 ..).trans hA.1, (Tactic.rf_get_x8 ..).trans hA.2⟩
    ⟨(Tactic.rf_get_x18 ..).trans r18, (Tactic.rf_get_x19 ..).trans r19, (Tactic.rf_get_x20 ..).trans r20,
      (Tactic.rf_get_x21 ..).trans r21, (Tactic.rf_get_x23 ..).trans r23, (Tactic.rf_get_x26 ..).trans r26,
      fun _ => (Tactic.rf_get_x24 ..).trans (r24 (by decide)), fun _ => (Tactic.rf_get_x25 ..).trans (r25 (by decide)),
      fun _ => Tactic.rf_get_x27 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s15 (Tactic.rf_get_x1 ..)) rfl kS
  t2_mem e22

set_option rv_sym.heap true in
/-- Step 11's stores: labels 188 to 193. -/
theorem seg11a (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hSk : SK V D 11 r M g lv) (kS : ∀ r M g lv, YK V D 11 r M g lv → Alc r → R 11 r → At V 388 r M) :
    At V 376 r M := by
  have hS0 := hSk
  obtain ⟨bF, ob, ebs, bc, hB, hA, hR, -, hoa, hos, h22a, -, -⟩ := hSk
  obtain ⟨r18, r19, r20, r21, r23, r26, r24, r25, r27⟩ := hR
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  have hbh := blk_lo hO hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp)) : ob ∈ lv)
  have hal := le_alignSize' 0x120
  have hx22 : 0x20000000 ≤ (r .x22).toNat ∧ (r .x22).toNat + 0x120 ≤ 0x78000000 := by omega
  have e22 : ∀ o, o < 0x120 → (r .x22 + BitVec.ofNat 64 o).toNat = (r .x22).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [388]
  all_goals try refine nc_heap hO (by simp only [MachineState.code_setMem, hB.code]) ?_ ?_ <;>
    (rw [e22 _ (by decide)]; omega)
  refine kS _ _ _ _ (store hO (k := 11) (by decide) hS0 ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem])
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x22 ..))
    ⟨(Tactic.rf_get_x9 ..).trans hA.1, (Tactic.rf_get_x8 ..).trans hA.2⟩
    ⟨(Tactic.rf_get_x18 ..).trans r18, (Tactic.rf_get_x19 ..).trans r19, (Tactic.rf_get_x20 ..).trans r20,
      (Tactic.rf_get_x21 ..).trans r21, (Tactic.rf_get_x23 ..).trans r23, (Tactic.rf_get_x26 ..).trans r26,
      fun h => (Tactic.rf_get_x24 ..).trans (r24 h), fun h => (Tactic.rf_get_x25 ..).trans (r25 h),
      fun h => (Tactic.rf_get_x27 ..).trans (r27 h)⟩
  t2_mem e22

set_option rv_sym.heap true in
/-- Step 11's header and call: labels 194 to 202. -/
theorem seg11b (hO : OkP V L need) {D P : Nat}
    (hP : D + bytecodeP kf0.push.length kf0.pull.length keccakCntBcRust opKeccakRust kOperands ≤ P)
    (hS : Stops V P) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hY : YK V D 11 r M g lv)
    (hA : Alc r) (hR : R 11 r)
    (k : From V (V.on C203 (D + bytecodeP kf0.push.length kf0.pull.length keccakCntBcRust opKeccakRust kOperands))
      406) : At V 388 r M := by
  have hO' := hO.toOk
  obtain ⟨_, _, _, hB, -⟩ := id hY
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [405]
  refine tailB hO hP hS hY hA hR ?_ ?_ ?_ ?_ (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x20 ..,
      Tactic.rf_get_x21 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 ..,
      Tactic.rf_get_x27 ..⟩
    (by body_at) (callee_site hL.bytecode hL.s16 (Tactic.rf_get_x1 ..)) rfl k
  · repeat refine FrameW.setMem ?_ ?_
    all_goals first
      | exact FrameW.refl _ _
      | exact fw_sl hO' (by decide) (by decide) (by decide)
  all_goals simp (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq]

end T3

open T3 in
theorem gT3 : GT3 cT3 := by
  intro V L need hO D hS hk r M g lv hC
  have hO' := hO.toOk
  obtain ⟨bF, ob, ebs, bc, hB, hA, h18, h19, h20, h21, h23, h26, hF, hoa, hos, h22, hE, hC⟩ := hC
  have h0 : SK V D 8 r M g lv := ⟨bF, ob, ebs, bc, hB, hA, ⟨h18, h19, h20, h21, h23, h26,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, hF, hoa, hos, h22,
    hE, hC⟩
  refine seg8 hO' (by unfold cT3; omega) hS h0 fun r M g lv h => ?_
  refine seg9 hO' (by unfold cT3; omega) hS h fun r M g lv h => ?_
  refine seg10 hO' (by unfold cT3; omega) hS h fun r M g lv h => ?_
  refine seg11a hO' h fun r M g lv h hA hR => ?_
  refine seg11b hO (by unfold cT3; omega) hS h hA hR ?_
  have e : D + colP + colP + colP + bytecodeP kf0.push.length kf0.pull.length keccakCntBcRust opKeccakRust
      kOperands = D + cT3 := by unfold cT3; omega
  rw [e]
  exact hk

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT3
