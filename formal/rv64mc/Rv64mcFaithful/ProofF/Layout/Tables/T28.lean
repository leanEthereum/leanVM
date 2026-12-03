/-
  Rv64mcFaithful.ProofF.Layout.Tables.T28

  **T28 of `tables`** (`GT28`, labels 2357 to 2457): `flushes_jump`'s `next_pc` and `next_fp`'s first `+`.
  `col(PC, 1)` into `sp + 0x460` (`col_call`), added into the sum at `sp + 0x568` (`addScaled_call`), then dropped;
  `prod(B, V_FP, 0)` into `sp + 0x580` and `prod(B, FP, 0)` into `sp + 0x460` (`prod_call`), the second added into
  the first, then dropped, to `CJ2`.

  ## Main definitions

  * `Q1` to `Q6`: the states after each call and after the first drop

  ## Main results

  * in `T28`: `SD.tabs`, `SD.form`, `tail0` to `tail4`, `seg0` to `seg4`, `dropA`, `dropB`
  * `gT28`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T28a

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

namespace T28

open T27

/-- `next_pc`'s third summand. -/
abbrev c1 : Form := colRust JumpCol.pc 1

/-- `next_fp`'s first summand. -/
abbrev v1 : Form := prodRust JumpCol.b JumpCol.vFp 0

/-- `next_fp`'s second summand. -/
abbrev v2 : Form := prodRust JumpCol.b JumpCol.fp 0

/-- **After `col`** (label 2362). -/
def Q1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bn bc, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bn ++ bc) r M g lv ∧
    Tabs V r M bK bT b3 ∧ FormAtH M (sl V.sp 0x568) (addRust p1 p2) bn ∧ FormAtH M (sl V.sp 0x460) c1 bc

/-- **After the first `add_scaled`** (label 2368): `next_pc` at `sp + 0x568`, `col(PC, 1)` still at `sp + 0x460`. -/
def Q2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bc bn, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bc ++ bn) r M g lv ∧
    Tabs V r M bK bT b3 ∧ FormAtH M (sl V.sp 0x460) c1 bc ∧ FormAtH M (sl V.sp 0x568) jNpc bn

/-- **After the first drop** (label 2404). -/
def Q3 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bn, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bn) r M g lv ∧
    Tabs V r M bK bT b3 ∧ FormAtH M (sl V.sp 0x568) jNpc bn

/-- **After the first `prod`** (label 2410). -/
def Q4 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bn q1, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bn ++ q1) r M g lv ∧
    Tabs V r M bK bT b3 ∧ FormAtH M (sl V.sp 0x568) jNpc bn ∧ FormAtH M (sl V.sp 0x580) v1 q1

/-- **After the second `prod`** (label 2416). -/
def Q5 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bn q1 q2, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bn ++ q1 ++ q2) r M g lv ∧
    Tabs V r M bK bT b3 ∧ FormAtH M (sl V.sp 0x568) jNpc bn ∧ FormAtH M (sl V.sp 0x580) v1 q1 ∧
    FormAtH M (sl V.sp 0x460) v2 q2

/-- **After the second `add_scaled`** (label 2422): the sum at `sp + 0x580`, the second summand still at
`sp + 0x460`. -/
def Q6 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bn q2 bf, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bn ++ q2 ++ bf) r M g lv ∧
    Tabs V r M bK bT b3 ∧ FormAtH M (sl V.sp 0x568) jNpc bn ∧ FormAtH M (sl V.sp 0x460) v2 q2 ∧
    FormAtH M (sl V.sp 0x580) (addRust v1 v2) bf

variable {V : Ent} {L : Link} {need : Nat}

/-- **`Tabs` kept by a drop.** -/
theorem SD.tabs {D : Nat} {B bK bT b3 : List Hole} {r r' : Reg → Word} {M M' : MachineState} {g' : LHeap}
    {lv' : List Hole} (hT : Tabs V r M bK bT b3) (hD : SD V D M r B r' M' g' lv')
    (hbs : ∀ b ∈ bK ++ bT ++ b3, b ∈ B) : Tabs V r' M' bK bT b3 := by
  obtain ⟨hB3, hA3, h18, h19, h21, hK3⟩ := hD
  exact hT.keep (hK3.kpO 0x600 0) (by decide)
    (fun b hb => hB3.heap.2.1.symm.subset (List.mem_append_left _ (hbs b hb)))
    ⟨hA3.2.trans hT.1.2.symm, hA3.1.trans hT.1.1.symm, h18, h19, h21⟩

/-- **A `Form` kept by a drop.** -/
theorem SD.form {D : Nat} {B : List Hole} {r r' : Reg → Word} {M M' : MachineState} {g' : LHeap}
    {lv' : List Hole} (hD : SD V D M r B r' M' g' lv') {a : Nat} (ha : a + 24 ≤ 0x600) {f : Form}
    {bs : List Hole} (hF : FormAtH M (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ B) : FormAtH M' (sl V.sp a) f bs :=
  hD.2.2.2.2.2.form ha hF fun b hb => hD.1.heap.2.1.symm.subset (List.mem_append_left _ (hbs b hb))

/-- **After label 2361's arguments**: `col(PC, 1)` into `sp + 0x460`, to `Q1`. -/
theorem tail0 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {bK bT b3 bn : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bn) r M g lv) (hT : Tabs V r M bK bT b3)
    (hF : FormAtH M (sl V.sp 0x568) (addRust p1 p2) bn)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hr : RegK r r1) (h10 : r1 .x10 = sl V.sp 0x460)
    (h11 : r1 .x11 = 0#64) (h12 : r1 .x12 = 1#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.col.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, Q1 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bn, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x460) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, b3, bn, bc, hB',
      hT.keep hK (by decide) (fun b hb => hin b (List.mem_append_left _ hb)) (hr.trans (RegK.of_abi habi)),
      hK.form (by decide) (by decide) hF (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-- **After label 2367's arguments**: `col(PC, 1)` added into the sum, to `Q2`. -/
theorem tail1 (hO : Ok V L need) {D P : Nat} (hP : D + asP 2 1 ≤ P) (hS : Stops V P) {bK bT b3 bn bc : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bn ++ bc) r M g lv)
    (hT : Tabs V r M bK bT b3) (hF1 : FormAtH M (sl V.sp 0x568) (addRust p1 p2) bn)
    (hF2 : FormAtH M (sl V.sp 0x460) c1 bc)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hr : RegK r r1) (h10 : r1 .x10 = sl V.sp 0x568)
    (h11 : r1 .x11 = sl V.sp 0x460) (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, Q2 V (D + asP 2 1) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  have hB1 : Base V.env V.sp V.R0 V.m0 V.live V.τ D ((bK ++ bT ++ b3 ++ bc) ++ bn) r1 M g lv :=
    { base_perm hB (by
        simp only [List.append_assoc]
        exact ((List.perm_append_comm.append_left _).append_left _).append_left _) with hsp := h2 }
  refine addScaled_call hO (f := addRust p1 p2) (g := c1) (lf := 2) (deg := 1)
    (t := ([JumpCol.pc], gpowRust (BitVec.ofNat 64 1))) (by decide +kernel) rfl rfl hP hS hB1
    hi hc (o := 0x568) (o2 := 0x460) (by decide) (by decide) (by decide) (by decide) (by decide) h10 h11 h12 h13 hF1
    hF2 (fun b hb => List.mem_append_right _ hb)
    fun r' M' g' lv' bufs hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, b3, bc, bufs, hB',
      hT.keep hK (by decide) (fun b hb => List.mem_append_left _ hb) (hr.trans (RegK.of_abi habi)),
      hK.form (by decide) (by decide) hF2 (fun b hb => List.mem_append_right _ hb), hF'⟩

/-- **After label 2409's arguments**: `prod(B, V_FP, 0)` into `sp + 0x580`, to `Q4`. -/
theorem tail2 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P) {bK bT b3 bn : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bn) r M g lv) (hT : Tabs V r M bK bT b3)
    (hF : FormAtH M (sl V.sp 0x568) jNpc bn)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hr : RegK r r1) (h10 : r1 .x10 = sl V.sp 0x580)
    (h11 : r1 .x11 = 13#64) (h12 : r1 .x12 = 7#64) (h13 : r1 .x13 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, Q4 V (D + prodP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bn, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine prod_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x580) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, b3, bn, bc, hB',
      hT.keep hK (by decide) (fun b hb => hin b (List.mem_append_left _ hb)) (hr.trans (RegK.of_abi habi)),
      hK.form (by decide) (by decide) hF (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12, h13] at hF'
  exact hF'

/-- **After label 2415's arguments**: `prod(B, FP, 0)` into `sp + 0x460`, to `Q5`. -/
theorem tail3 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P) {bK bT b3 bn q1 : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bn ++ q1) r M g lv) (hT : Tabs V r M bK bT b3)
    (hF : FormAtH M (sl V.sp 0x568) jNpc bn) (hF1 : FormAtH M (sl V.sp 0x580) v1 q1)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hr : RegK r r1) (h10 : r1 .x10 = sl V.sp 0x460)
    (h11 : r1 .x11 = 13#64) (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, Q5 V (D + prodP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bn ++ q1, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine prod_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x460) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, b3, bn, q1, bc, hB',
      hT.keep hK (by decide) (fun b hb => hin b (List.mem_append_left _ (List.mem_append_left _ hb)))
        (hr.trans (RegK.of_abi habi)),
      hK.form (by decide) (by decide) hF (fun b hb => hin b (List.mem_append_left _ (List.mem_append_right _ hb))),
      hK.form (by decide) (by decide) hF1 (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12, h13] at hF'
  exact hF'

/-- **After label 2421's arguments**: `prod(B, FP, 0)` added into `prod(B, V_FP, 0)`, to `Q6`. -/
theorem tail4 (hO : Ok V L need) {D P : Nat} (hP : D + asP 1 2 ≤ P) (hS : Stops V P)
    {bK bT b3 bn q1 q2 : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bn ++ q1 ++ q2) r M g lv)
    (hT : Tabs V r M bK bT b3) (hF : FormAtH M (sl V.sp 0x568) jNpc bn) (hF1 : FormAtH M (sl V.sp 0x580) v1 q1)
    (hF2 : FormAtH M (sl V.sp 0x460) v2 q2)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hr : RegK r r1) (h10 : r1 .x10 = sl V.sp 0x580)
    (h11 : r1 .x11 = sl V.sp 0x460) (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, Q6 V (D + asP 1 2) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  have hB1 : Base V.env V.sp V.R0 V.m0 V.live V.τ D ((bK ++ bT ++ b3 ++ bn ++ q2) ++ q1) r1 M g lv :=
    { base_perm hB (by
        simp only [List.append_assoc]
        exact (((List.perm_append_comm.append_left _).append_left _).append_left _).append_left _) with hsp := h2 }
  refine addScaled_call hO (f := v1) (g := v2) (lf := 1) (deg := 2)
    (t := ([min JumpCol.b JumpCol.fp, max JumpCol.b JumpCol.fp], gpowRust (BitVec.ofNat 64 0))) rfl rfl rfl hP hS
    hB1 hi hc (o := 0x580) (o2 := 0x460) (by decide) (by decide) (by decide) (by decide) (by decide) h10 h11 h12 h13
    hF1 hF2 (fun b hb => List.mem_append_right _ hb)
    fun r' M' g' lv' bufs hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, b3, bn, q2, bufs, hB',
      hT.keep hK (by decide) (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb))
        (hr.trans (RegK.of_abi habi)),
      hK.form (by decide) (by decide) hF (fun b hb => List.mem_append_left _ (List.mem_append_right _ hb)),
      hK.form (by decide) (by decide) hF2 (fun b hb => List.mem_append_right _ hb), hF'⟩

set_option rv_sym.heap true in
/-- **Labels 2357 to 2361**: `col`'s arguments. -/
theorem seg0 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CJ1 D r M g lv)
    (k : ∀ r M g lv, Q1 V (D + colP) r M g lv → At V 4724 r M) : At V 4714 r M := by
  obtain ⟨bK, bT, b3, bn, hB, hAlc, hKe, hF3, hT3, hFl, hFn⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4723]
  exact tail0 hO hP hS hB ⟨hAlc, hKe, hF3, hT3, hFl⟩ hFn (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s152 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2362 to 2367**: the first `add_scaled`'s arguments. -/
theorem seg1 (hO : Ok V L need) {D P : Nat} (hP : D + asP 2 1 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q1 V D r M g lv)
    (k : ∀ r M g lv, Q2 V (D + asP 2 1) r M g lv → At V 4736 r M) : At V 4724 r M := by
  obtain ⟨bK, bT, b3, bn, bc, hB, hT, hF1, hF2⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4735]
  exact tail1 hO hP hS hB hT hF1 hF2 (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.addScaled hL.s153 (Tactic.rf_get_x1 ..)) rfl k

/-- **Labels 2368 to 2403**: `col(PC, 1)` dropped, to `Q3`. -/
theorem dropA (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : Q2 V D r M g lv) (k : ∀ r M g lv, Q3 V D r M g lv → At V 4808 r M) : At V 4736 r M := by
  obtain ⟨bK, bT, b3, bc, bn, hB, hT, hFc, hFn⟩ := hC
  refine drop hO (runsA hO) (X := bK ++ bT ++ b3) (Y := bn) hB hT.1 hFc rfl fun r' M' g' lv' hD => ?_
  exact k r' M' g' lv' ⟨bK, bT, b3, bn, hD.1, SD.tabs hT hD (fun b hb => List.mem_append_left _ hb),
    SD.form hD (by decide) hFn (fun b hb => List.mem_append_right _ hb)⟩

set_option rv_sym.heap true in
/-- **Labels 2404 to 2409**: the first `prod`'s arguments. -/
theorem seg2 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q3 V D r M g lv)
    (k : ∀ r M g lv, Q4 V (D + prodP) r M g lv → At V 4820 r M) : At V 4808 r M := by
  obtain ⟨bK, bT, b3, bn, hB, hT, hF⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4819]
  exact tail2 hO hP hS hB hT hF (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.prod hL.s156 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2410 to 2415**: the second `prod`'s arguments. -/
theorem seg3 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q4 V D r M g lv)
    (k : ∀ r M g lv, Q5 V (D + prodP) r M g lv → At V 4832 r M) : At V 4820 r M := by
  obtain ⟨bK, bT, b3, bn, q1, hB, hT, hF, hF1⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4831]
  exact tail3 hO hP hS hB hT hF hF1 (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.prod hL.s157 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2416 to 2421**: the second `add_scaled`'s arguments. -/
theorem seg4 (hO : Ok V L need) {D P : Nat} (hP : D + asP 1 2 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q5 V D r M g lv)
    (k : ∀ r M g lv, Q6 V (D + asP 1 2) r M g lv → At V 4844 r M) : At V 4832 r M := by
  obtain ⟨bK, bT, b3, bn, q1, q2, hB, hT, hF, hF1, hF2⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4843]
  exact tail4 hO hP hS hB hT hF hF1 hF2 (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.addScaled hL.s158 (Tactic.rf_get_x1 ..)) rfl k

/-- **Labels 2422 to 2457**: `prod(B, FP, 0)` dropped, to `CJ2`. -/
theorem dropB (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : Q6 V D r M g lv) (k : ∀ r M g lv, V.on CJ2 D r M g lv → At V 4916 r M) : At V 4844 r M := by
  obtain ⟨bK, bT, b3, bn, q2, bf, hB, hT, hFn, hF2, hFf⟩ := hC
  refine drop hO (runsB hO) (X := bK ++ bT ++ b3 ++ bn) (Y := bf) hB hT.1 hF2 rfl fun r' M' g' lv' hD => ?_
  obtain ⟨hA, hKe, hF3, hT3, hFl⟩ := SD.tabs hT hD fun b hb => by simp only [List.mem_append] at hb ⊢; tauto
  exact k r' M' g' lv' ⟨bK, bT, b3, bn, bf, hD.1, hA, hKe, hF3, hT3, hFl,
    SD.form hD (by decide) hFn (fun b hb => by simp only [List.mem_append]; tauto),
    SD.form hD (by decide) hFf (fun b hb => List.mem_append_right _ hb)⟩

end T28

open T28 in
theorem gT28 : GT28 := by
  intro V L need hO D hS hk r M g lv hC
  have eD : D + colP + asP 2 1 + prodP + prodP + asP 1 2 = D + cT28 := by unfold cT28; omega
  refine seg0 hO (by unfold cT28; omega) hS hC fun r M g lv h => ?_
  refine seg1 hO (by unfold cT28; omega) hS h fun r M g lv h => ?_
  refine dropA hO h fun r M g lv h => ?_
  refine seg2 hO (by unfold cT28; omega) hS h fun r M g lv h => ?_
  refine seg3 hO (by unfold cT28; omega) hS h fun r M g lv h => ?_
  refine seg4 hO (by omega) hS h fun r M g lv h => ?_
  refine dropB hO h fun r M g lv h => ?_
  rw [eD] at h
  exact hk r M g lv h

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT28
