/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Mid

  **`counted`'s second side** (labels 75 to 92, pc 150 to 185): `col(count, 0)` into the frame at `sp + 0x60`
  (`col_callC`), the slices `(prefix, 2)`, `(sp + 0x60, 1)`, `(suffix, len)` stored at `sp + 0x30`, then
  `concat` into `sp + 0x18` (`concat_callC`), the column's drop (`drop2`) and the pushes (`at260`).

  The entry's slices are as at entry at any `Cut` (`sliceC_keep`), and a call's slices are read by `hss3`.

  ## Main results

  * `hdrH_keep`, `sliceC_keep`, `hss3`, `at150`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Drop2
import Rv64mcFaithful.ProofF.Layout.Flushes.Counted.End

namespace Rv64mc.ProofF.Layout.Counted

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout (InBlocks addN ArrH formSliceAtH_arr)
open Rv64mc.ProofF.Layout.StateDerived (Ent At HA Img blk_img formsV_of)
open Rv64mc.GenF.Verifier.Layout.Flushes.Counted (Link tmpl)

variable {V : Ent} {L : Link} {nK nD nC nG : Nat} {A : Args}

section Keep

variable {D : Nat} {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}

/-- **A word of a region the precondition places by `HdrH`** is as at entry at a cut before the pushes. -/
theorem hdrH_keep (hO : Ok V L nK nD nC nG A) (hB : Cut V A.cbs D B r M g lv) {a n : Nat}
    (h : HdrH V.live V.own V.top a n) {y : Word} (hy : a ≤ y.toNat ∧ y.toNat < a + n) :
    M.getMem y = V.m0.getMem y := by
  have hI := hO.toImg
  have hf := hO.fr
  have hss := V.env.stat_le_stack
  rcases h.2 with ⟨h1, -⟩ | ⟨c, hc, hco, h1, h3⟩
  · refine hB.frame _ fun h => ?_
    have := hI.stk
    rcases h with h | h | h | ⟨-, h, -⟩
    · omega
    · exact h
    · rw [hO.hae] at h hss; simp only [AllocEnv.image] at h hss; omega
    · rw [hO.hae] at h; simp only [AllocEnv.image] at h; omega
  · have hcc : c ∉ A.cbs := fun h => hco (by rw [hO.pre.1]; exact List.mem_append_right _ h)
    exact liveC_keep hO hB hc hcc (by simp only [Hole.Mem, Hole.stop] at h3 ⊢; omega)

/-- **A slice of the entry is as at entry** at a cut before the pushes: its words where `SrcH` says, its blocks in
use and not owned. -/
theorem sliceC_keep (hO : Ok V L nK nD nC nG A) (hB : Cut V A.cbs D B r M g lv) {a : Word} {fs : List Form}
    {bs : List Hole} (hs : SrcH V.live V.own V.top a.toNat (24 * fs.length)) (hf : FormSliceAtH V.m0 a fs bs)
    (hbs : ∀ b ∈ bs, b ∈ V.live ∧ b ∉ V.own) : FormSliceAtH M a fs bs := by
  obtain ⟨ebs, hp, harr, rfl⟩ := formSliceAtH_arr hf
  refine FormSliceAtH.of_arr hp (harr.keepF hp fun y hy => ?_)
  rcases hy with hy | ⟨b, hb, hm⟩
  · rcases hs with h0 | hh
    · omega
    · exact hdrH_keep hO hB hh hy
  · exact liveC_keep hO hB (hbs b hb).1 (fun h => (hbs b hb).2 (by rw [hO.pre.1]; exact List.mem_append_right _ h))
      hm

end Keep

/-- **A `concat`'s three slices** from the frame's words at `sp + 0x30` to `sp + 0x58`. -/
theorem hss3 {M : MachineState} {lv : List Hole} {s0 s1 s2 : List Form}
    (l0 : M.getMem (spC V + 56#64) = BitVec.ofNat 64 s0.length)
    (l1 : M.getMem (spC V + 72#64) = BitVec.ofNat 64 s1.length)
    (l2 : M.getMem (spC V + 88#64) = BitVec.ofNat 64 s2.length)
    (c0 : SrcH lv [] (spC V) (M.getMem (spC V + 48#64)).toNat (24 * s0.length))
    (c1 : SrcH lv [] (spC V) (M.getMem (spC V + 64#64)).toNat (24 * s1.length))
    (c2 : SrcH lv [] (spC V) (M.getMem (spC V + 80#64)).toNat (24 * s2.length))
    (f0 : ∃ sbs, FormSliceAtH M (M.getMem (spC V + 48#64)) s0 sbs ∧ ∀ b ∈ sbs, b ∈ lv)
    (f1 : ∃ sbs, FormSliceAtH M (M.getMem (spC V + 64#64)) s1 sbs ∧ ∀ b ∈ sbs, b ∈ lv)
    (f2 : ∃ sbs, FormSliceAtH M (M.getMem (spC V + 80#64)) s2 sbs ∧ ∀ b ∈ sbs, b ∈ lv) :
    ∀ k (h : k < [s0, s1, s2].length),
      M.getMem (spC V + 48#64 + BitVec.ofNat 64 (16 * k + 8)) = BitVec.ofNat 64 [s0, s1, s2][k].length ∧
      SrcH lv [] (spC V) (M.getMem (spC V + 48#64 + BitVec.ofNat 64 (16 * k + 0))).toNat
        (24 * [s0, s1, s2][k].length) ∧
      ∃ sbs, FormSliceAtH M (M.getMem (spC V + 48#64 + BitVec.ofNat 64 (16 * k + 0))) [s0, s1, s2][k] sbs ∧
        ∀ b ∈ sbs, b ∈ lv
  | 0, _ => by rw [BitVec.add_assoc, BitVec.add_assoc]; exact ⟨l0, c0, f0⟩
  | 1, _ => by rw [BitVec.add_assoc, BitVec.add_assoc]; exact ⟨l1, c1, f1⟩
  | 2, _ => by rw [BitVec.add_assoc, BitVec.add_assoc]; exact ⟨l2, c2, f2⟩
  | k + 3, h => absurd h (by simp)

theorem Cut.memB {cbs : List Hole} {D : Nat} {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : Cut V cbs D B r M g lv) {b : Hole} (hb : b ∈ B) : b ∈ lv :=
  h.heap.2.1.symm.subset (List.mem_append_left _ hb)

/-- **A frame's `Vec<Form>` from a `FormsAtH`** at its slot. -/
theorem slotV_of {M : MachineState} {o : Nat} {xs : List Form} {bs : List Hole}
    (h : FormsAtH M (spC V + BitVec.ofNat 64 o) xs bs) : SlotV V M o xs bs := by
  have e : ∀ k, spC V + BitVec.ofNat 64 o + BitVec.ofNat 64 k = spC V + BitVec.ofNat 64 (o + k) := fun k => by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have h' := formsV_of h
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e, e] at h'
  exact h'

/-- **A frame's `Vec<Form>` kept by a call** writing elsewhere in the frame and keeping the blocks in use. -/
theorem slotV_kp {M M' : MachineState} {lv : List Hole} {o o0 n : Nat} {xs : List Form} {bs : List Hole}
    (h : SlotV V M o xs bs) (hK : KpC V lv o0 n M M') (ho : o + 24 ≤ o0 ∨ o0 + n ≤ o) (ho' : o + 24 ≤ 0xd0)
    (hbs : ∀ b ∈ bs, b ∈ lv) : SlotV V M' o xs bs := by
  unfold SlotV
  rw [hK.1 o (by omega) (by omega), hK.1 (o + 8) (by omega) (by omega), hK.1 (o + 16) (by omega) (by omega)]
  exact h.keepB fun y ⟨b, hb, hm⟩ => hK.2 b (hbs b hb) y hm

/-- **A frame's `Vec<Form>` kept by a drop**, which keeps the frame and the blocks still in use. -/
theorem slotV_drop (hO : Ok V L nK nD nC nG A) {M M' : MachineState} {lv : List Hole} {o : Nat} {xs : List Form}
    {bs : List Hole} (h : SlotV V M o xs bs) (ho' : o + 24 ≤ 0xd0)
    (hab : ∀ a : Word, spC V ≤ a → M'.getMem a = M.getMem a)
    (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M'.getMem a = M.getMem a) (hbs : ∀ b ∈ bs, b ∈ lv) :
    SlotV V M' o xs bs :=
  slotV_keep hO ho' h (fun y h1 _ => hab y (BitVec.le_def.2 h1)) fun y ⟨b, hb, hm⟩ => hkp b (hbs b hb) y hm

/-- **A frame's `Form` kept by a call** writing elsewhere in the frame and keeping the blocks in use. -/
theorem formC_kp {M M' : MachineState} {lv : List Hole} {o o0 n : Nat} {x : Form} {bs : List Hole}
    (h : FormAtH M (spC V + BitVec.ofNat 64 o) x bs) (hK : KpC V lv o0 n M M') (ho : o + 24 ≤ o0 ∨ o0 + n ≤ o)
    (ho' : o + 24 ≤ 0xd0) (hbs : ∀ b ∈ bs, b ∈ lv) : FormAtH M' (spC V + BitVec.ofNat 64 o) x bs := by
  have e : ∀ k, spC V + BitVec.ofNat 64 o + BitVec.ofNat 64 k = spC V + BitVec.ofNat 64 (o + k) := fun k => by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  refine Layout.formAtH_move h (hK.1 o (by omega) (by omega)) ?_ ?_ fun y ⟨b, hb, hm⟩ => hK.2 b (hbs b hb) y hm
  · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, e]; exact hK.1 (o + 8) (by omega) (by omega)
  · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e]; exact hK.1 (o + 16) (by omega) (by omega)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **After `col`** (label 81): the slices stored, the second `concat` into `sp + 0x18`, the column's drop, then
the pushes. -/
theorem at162 (hO : Ok V L nK nD nC nG A) {D : Nat} {B e1b cb : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Cut V A.cbs D B r M g lv)
    (hBp : B.Perm (flushesBufs V.m0 (V.R0 .x10).toNat ++ e1b ++ cb)) (hlv : ∀ b ∈ V.live, b ∉ A.cbs → b ∈ lv)
    (hcf : ∀ c ∈ V.live, c ∉ A.cbs → c ∉ cb)
    (hD : D + concatP [A.pre, [colRust (cntC V) 0], A.suffix] + pushP A.f.push.length + pushP A.f.pull.length ≤
      PK V A)
    (h8 : r .x8 = V.R0 .x10) (h9 : r .x9 = V.R0 .x15) (h18 : r .x18 = V.R0 .x14) (h19 : r .x19 = V.R0 .x11)
    (h20 : r .x20 = spC V + 96#64) (h23 : r .x23 = 0xa0002008#64)
    (he1 : SlotV V M 0 (A.pre ++ [A.counter] ++ A.suffix) e1b)
    (hc : FormAtH M (spC V + BitVec.ofNat 64 96) (colRust (cntC V) 0) cb) :
    At V 162 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  have hR := And.intro hB.hsp (And.intro h8 (And.intro h9 (And.intro h18 (And.intro h19 (And.intro h20 h23)))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [185]
  all_goals try with_reducible first | exact slC_win hO (by omega) | exact slC_al hO (by omega) (by omega)
  all_goals try with_reducible
    exact hO.win.noCodeAt_of_code (by simp only [MachineState.code_setMem, hB.code]) (slC_win hO (by omega)) (by decide)
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = (((((M.setMem (spC V + 48#64) (V.R0 .x11)).setMem (spC V + 56#64) 2#64).setMem
      (spC V + 64#64) (spC V + 96#64)).setMem (spC V + 72#64) 1#64).setMem (spC V + 80#64) (V.R0 .x14)).setMem
      (spC V + 88#64) (V.R0 .x15) := ⟨_, rfl⟩
  rw [← hM1]
  have s48 := slC_toNat hO (o := 48) (by omega)
  have s56 := slC_toNat hO (o := 56) (by omega)
  have s64 := slC_toNat hO (o := 64) (by omega)
  have s72 := slC_toNat hO (o := 72) (by omega)
  have s80 := slC_toNat hO (o := 80) (by omega)
  have s88 := slC_toNat hO (o := 88) (by omega)
  have kst : ∀ a : Word, ¬((spC V).toNat + 0x30 ≤ a.toNat ∧ a.toNat < (spC V).toNat + 0x60) →
      M1.getMem a = M.getMem a := fun a ha => by
    rw [hM1]
    simp (disch := (apply Tactic.ne_of_toNat; simp only [s48, s56, s64, s72, s80, s88]; omega)) only
      [MachineState.getMem_setMem_ne]
  have vst : M1.getMem (spC V + 48#64) = V.R0 .x11 ∧ M1.getMem (spC V + 56#64) = 2#64 ∧
      M1.getMem (spC V + 64#64) = spC V + 96#64 ∧ M1.getMem (spC V + 72#64) = 1#64 ∧
      M1.getMem (spC V + 80#64) = V.R0 .x14 ∧ M1.getMem (spC V + 88#64) = V.R0 .x15 := by
    rw [hM1]
    simp (disch := (apply Tactic.ne_of_toNat; simp only [s48, s56, s64, s72, s80, s88]; omega)) only
      [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, and_self]
  obtain ⟨v48, v56, v64, v72, v80, v88⟩ := vst
  have hcode1 : M1.code = M.code := by rw [hM1]; simp only [MachineState.code_setMem]
  have hheap : ∀ b ∈ lv, ∀ y : Word, b.Mem y.toNat → M1.getMem y = M.getMem y := fun b hb y hm => kst y (by
    have := blkC hO hB.heap.1 hb
    simp only [Hole.Mem, Hole.stop] at hm
    omega)
  have he1b : ∀ b ∈ e1b, b ∈ lv := fun b hb => hB.memB (hBp.symm.subset (List.mem_append_left _
    (List.mem_append_right _ hb)))
  have hcb : ∀ b ∈ cb, b ∈ lv := fun b hb => hB.memB (hBp.symm.subset (List.mem_append_right _ hb))
  have he1' : SlotV V M1 0 (A.pre ++ [A.counter] ++ A.suffix) e1b := by
    have k0 := slC_toNat hO (o := 0) (by omega)
    have k8 := slC_toNat hO (o := 0 + 8) (by omega)
    have k16 := slC_toNat hO (o := 0 + 16) (by omega)
    unfold SlotV
    rw [kst _ (by omega), kst _ (by omega), kst _ (by omega)]
    exact he1.keepB fun y ⟨b, hb, hm⟩ => hheap b (he1b b hb) y hm
  have hc' : FormAtH M1 (spC V + BitVec.ofNat 64 96) (colRust (cntC V) 0) cb := by
    have k0 := slC_toNat hO (o := 96) (by omega)
    have k8 : (spC V + BitVec.ofNat 64 96 + 8#64).toNat = (spC V).toNat + 104 := by
      rw [BitVec.toNat_add, k0]; simp only [BitVec.toNat_ofNat]; omega
    have k16 : (spC V + BitVec.ofNat 64 96 + 16#64).toNat = (spC V).toNat + 112 := by
      rw [BitVec.toNat_add, k0]; simp only [BitVec.toNat_ofNat]; omega
    exact Layout.formAtH_move hc (kst _ (by omega)) (kst _ (by omega)) (kst _ (by omega))
      fun y ⟨b, hb, hm⟩ => hheap b (hcb b hb) y hm
  have hB1 : ∀ r' : Reg → Word, r' .x2 = spC V → KS V r' → Cut V A.cbs D B r' M1 g lv := fun _ h2 hks =>
    hB.store hO (fun a ha => kst a (by omega)) hcode1 h2 hks
  have hlvo : ∀ b ∈ V.live, b ∉ V.own → b ∈ lv := fun b hb hbo =>
    hlv b hb fun h => hbo (by rw [hO.pre.1]; exact List.mem_append_right _ h)
  obtain ⟨-, -, -, hl2, hh11, hs11, hp11, -, -, h15, hh14, hs14, hp14⟩ := hO.pre
  rw [hO.hsp] at hh11 hh14
  have hc0 : SrcH V.live V.own V.top (V.R0 .x11).toNat (24 * A.pre.length) := by
    rw [hl2]; exact .inr hh11
  have hc2 : SrcH V.live V.own V.top (V.R0 .x14).toNat (24 * A.suffix.length) := hh14
  have hflat : [A.pre, [colRust (cntC V) 0], A.suffix].flatten = A.pre ++ [colRust (cntC V) 0] ++ A.suffix := by
    simp
  have k96 := slC_toNat hO (o := 96) (by omega)
  refine concat_callC hO (ss := [A.pre, [colRust (cntC V) 0], A.suffix]) (D := D) (B := B) (M := M1) (g := g)
    (lv := lv) (P := PK V A) (by omega) hO.hstop (by exact hB1 _ rfl hB.ks) hlv (by body_at)
    (by exact callee_site hL.concat hL.s4 (Tactic.rf_get_x1 ..)) (o := 24) (by omega) (by omega)
    (by simp only [Tactic.rf_get_x10]) (by simp only [Tactic.rf_get_x11]) rfl
    (hss3 (by rw [v56, hl2]) (by rw [v72]; rfl) (by rw [v88, h15])
      (by rw [v48]; exact srcH_cut hO hlvo hc0)
      (by rw [v64, k96]; exact .inr ⟨by have := hO.al; have := hO.fr; omega, .inl ⟨by omega, by
        have := hO.fr; simp only [List.length_singleton]; omega⟩⟩)
      (by rw [v80]; exact srcH_cut hO hlvo hc2)
      ⟨_, by rw [v48]; exact sliceC_keep hO (hB1 r hB.hsp hB.ks) hc0 hs11 hp11, fun b hb => hlvo b (hp11 b hb).1
        (hp11 b hb).2⟩
      ⟨cb ++ [], by rw [v64]; exact FormSliceAtH.cons hc' FormSliceAtH.nil (by simp only [List.length_nil]; omega),
        fun b hb => hcb b (by simpa using hb)⟩
      ⟨_, by rw [v80]; exact sliceC_keep hO (hB1 r hB.hsp hB.ks) hc2 hs14 hp14, fun b hb => hlvo b (hp14 b hb).1
        (hp14 b hb).2⟩)
    fun r2 M2 g2 lv2 e2b hC2 hF2 habi hK hfr hperm => ?_
  obtain ⟨-, a8, -, -, -, -, -, -, a23, -⟩ := habi
  rw [hflat] at hF2
  have hlv2 : ∀ b ∈ V.live, b ∉ A.cbs → b ∈ lv2 := fun b hb hbc =>
    hperm.symm.subset (List.mem_append_right _ (hlv b hb hbc))
  have he1'' := slotV_kp he1' hK (by omega) (by omega) he1b
  have he2 := slotV_of hF2
  refine drop2 hO (B1 := flushesBufs V.m0 (V.R0 .x10).toNat ++ e1b ++ e2b) hC2 ?_ hlv2 hcf
    (formC_kp hc' hK (by omega) (by omega) hcb) a8 a23 fun r3 M3 g3 lv3 hC3 hlv3 hkp hab h83 => ?_
  · rw [List.perm_iff_count]
    intro x
    have := (List.perm_iff_count.1 hBp) x
    simp only [List.count_append] at this ⊢
    omega
  have hm3 : ∀ b ∈ e1b ++ e2b, b ∈ lv3 := fun b hb => hC3.memB (by
    rcases List.mem_append.1 hb with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ h)
  exact at260 hO hC3 (List.Perm.of_eq (List.append_assoc _ _ _)) hlv3 (by omega) h83
    (slotV_drop hO he1'' (by omega) hab hkp fun b hb => hm3 b (List.mem_append_left _ hb))
    (slotV_drop hO he2 (by omega) hab hkp fun b hb => hm3 b (List.mem_append_right _ hb))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **After `counter`'s drop** (label 75): `col(count, 0)` into `sp + 0x60`, then `at162`. -/
theorem at150 (hO : Ok V L nK nD nC nG A) {D : Nat} {B e1b : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Cut V A.cbs D B r M g lv)
    (hBp : B.Perm (flushesBufs V.m0 (V.R0 .x10).toNat ++ e1b)) (hlv : ∀ b ∈ V.live, b ∉ A.cbs → b ∈ lv)
    (hD : D + colP + concatP [A.pre, [colRust (cntC V) 0], A.suffix] + pushP A.f.push.length +
      pushP A.f.pull.length ≤ PK V A)
    (h8 : r .x8 = V.R0 .x10) (h9 : r .x9 = V.R0 .x15) (h18 : r .x18 = V.R0 .x14) (h19 : r .x19 = V.R0 .x11)
    (h20 : r .x20 = V.R0 .x13) (h23 : r .x23 = 0xa0002008#64)
    (he1 : SlotV V M 0 (A.pre ++ [A.counter] ++ A.suffix) e1b) :
    At V 150 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  have hR := And.intro hB.hsp (And.intro h8 (And.intro h9 (And.intro h18 (And.intro h19 (And.intro h20 h23)))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [161]
  refine col_callC hO (D := D) (B := B) (M := M) (g := g) (lv := lv) (P := PK V A) (by omega) hO.hstop
    (by exact hB.regs rfl hB.ks) hlv (by body_at)
    (by exact callee_site hL.col hL.s3 (Tactic.rf_get_x1 ..)) (o := 96) (by omega) (by omega)
    (by simp only [Tactic.rf_get_x10])
    fun r' M' g' lv' bc hC hF habi hK hfr hperm => ?_
  obtain ⟨-, a8, a9, a18, a19, a20, -, -, a23, -⟩ := habi
  have he1b : ∀ b ∈ e1b, b ∈ lv := fun b hb => hB.memB (hBp.symm.subset (List.mem_append_right _ hb))
  exact at162 hO hC ((hBp.append_right _).trans (List.Perm.refl _))
    (fun b hb hbc => hperm.symm.subset (List.mem_append_right _ (hlv b hb hbc)))
    (fun c hc hcc hb => hfr c hb (hlv c hc hcc)) (by omega) a8 a9 a18 a19 a20 a23
    (slotV_kp he1 hK (by omega) (by omega) he1b) hF

end Rv64mc.ProofF.Layout.Counted
