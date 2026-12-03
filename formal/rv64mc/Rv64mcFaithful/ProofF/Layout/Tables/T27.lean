/-
  Rv64mcFaithful.ProofF.Layout.Tables.T27

  **T27 of `tables`** (`GT27`, labels 2303 to 2356): `flushes_jump`'s `next_pc`, first `+`: `prod(B, V_PC, 0)` into
  `sp + 0x568` and `prod(B, PC, 1)` into `sp + 0x460` (`prod_call`), the second added into the first
  (`addScaled_call`), then the inlined drop of the second: its one term's monomial freed where its capacity is not
  zero, then its terms' buffer, to `CJ1`.

  ## Main definitions

  * `RegK`, `Tabs`: the registers and the finished tables every state of the part keeps
  * `S1`, `S2`, `S3`: the states after each call
  * `SD`, `DJ`: the drop's states

  ## Main results

  * in `T27`: `RegK.of_abi`, `RegK.trans`, `Tabs.keep`, `one_termG`, `tailA`, `tailB`, `tailC`, `segA`, `segB`,
    `segC`, `d0`, `d1`, `d2`
  * `gT27`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.CallAS
import Rv64mcFaithful.ProofF.Layout.Tables.T9b
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

namespace T27

/-- The callee-saved registers the finished tables are read through: the allocator's, `s2`, `s3`, `s5`. -/
def RegK (r r' : Reg → Word) : Prop :=
  r' .x8 = r .x8 ∧ r' .x9 = r .x9 ∧ r' .x18 = r .x18 ∧ r' .x19 = r .x19 ∧ r' .x21 = r .x21

/-- **What every state of the part keeps from `CD5`**: the allocator's registers, the result's buffer and `KECCAK`'s
table, `XOR`, `MUL`, `SET` and `DEREF` built, `JUMP`'s empty `Flushes`. -/
def Tabs (V : Ent) (r : Reg → Word) (M : MachineState) (bK bT b3 : List Hole) : Prop :=
  Alc r ∧ Kept V.sp r M bK ∧ Fin3 V.sp M bT ∧ TabAt M (sl V.sp 0x538) (r .x18) (tab 3) b3 ∧
    FlushesAtH M (sl V.sp 0x120) {} []

/-- `next_pc`'s first summand. -/
abbrev p1 : Form := prodRust JumpCol.b JumpCol.vPc 0

/-- `next_pc`'s second summand. -/
abbrev p2 : Form := prodRust JumpCol.b JumpCol.pc 1

/-- **After the first `prod`** (label 2309). -/
def S1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 b1, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ b1) r M g lv ∧ Tabs V r M bK bT b3 ∧
    FormAtH M (sl V.sp 0x568) p1 b1

/-- **After the second `prod`** (label 2315). -/
def S2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 b1 b2, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ b1 ++ b2) r M g lv ∧
    Tabs V r M bK bT b3 ∧ FormAtH M (sl V.sp 0x568) p1 b1 ∧ FormAtH M (sl V.sp 0x460) p2 b2

/-- **After `add_scaled`** (label 2321): the sum at `sp + 0x568`, the second summand still at `sp + 0x460`. -/
def S3 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 b2 bn, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ b2 ++ bn) r M g lv ∧
    Tabs V r M bK bT b3 ∧ FormAtH M (sl V.sp 0x460) p2 b2 ∧ FormAtH M (sl V.sp 0x568) (addRust p1 p2) bn

/-- **The drop's state**: the blocks `B`, the allocator's registers, the tables' registers as in `Rk`, the words
kept against `Ms`. -/
def SD (V : Ent) (D : Nat) (Ms : MachineState) (Rk : Reg → Word) (B : List Hole) (r : Reg → Word)
    (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ Alc r ∧ r .x18 = Rk .x18 ∧ r .x19 = Rk .x19 ∧
    r .x21 = Rk .x21 ∧ Kp V lv Ms M

/-- **The drop's terms' loop** (labels 2332 and 2330): the terms' buffer `ptr` in `s4`, the cursor `s6` at its one
term plus 8, the end `s7`. -/
def DJ (V : Ent) (D : Nat) (Ms : MachineState) (Rk : Reg → Word) (B : List Hole) (ptr : Word) (r : Reg → Word)
    (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  SD V D Ms Rk B r M g lv ∧ r .x20 = ptr ∧ (r .x22).toNat = ptr.toNat + 8 ∧ (r .x23).toNat = ptr.toNat + 48

variable {V : Ent} {L : Link} {need : Nat}

theorem RegK.of_abi {sp : Word} {r r' : Reg → Word} (h : AbiRegs sp r r') : RegK r r' :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

theorem RegK.trans {r r' r'' : Reg → Word} (h : RegK r r') (h' : RegK r' r'') : RegK r r'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.trans h.2.2.2.2⟩

/-- **`Tabs` kept** by a call or a run of frees that keeps the frame slots outside `[o, o + n)` and the tables'
blocks. -/
theorem Tabs.keep {lk : List Hole} {o n : Nat} {Ms M : MachineState} {r r' : Reg → Word} {bK bT b3 : List Hole}
    (h : Tabs V r Ms bK bT b3) (hK : KpO V lk o n Ms M) (hw : 0x568 ≤ o ∨ (0x150 ≤ o ∧ o + n ≤ 0x538))
    (hbs : ∀ b ∈ bK ++ bT ++ b3, b ∈ lk) (hr : RegK r r') : Tabs V r' M bK bT b3 := by
  obtain ⟨⟨h9, h8⟩, hKe, hF3, hT3, hFl⟩ := h
  obtain ⟨r8, r9, r18, r19, r21⟩ := hr
  refine ⟨⟨r9.trans h9, r8.trans h8⟩, hK.kept (by omega) hKe (fun b hb => hbs b (by simp [hb])) r21 r19,
    hK.fin3 (by omega) hF3 (fun b hb => hbs b (by simp [hb])), ?_,
    hK.flushes (by decide) (by omega) hFl (fun b hb => absurd hb (List.not_mem_nil))⟩
  rw [r18]
  exact hK.tabAt (by decide) (by omega) hT3 fun b hb => hbs b (by simp [hb])

/-- **A one-term `Form`**: its header, its terms' buffer's block first (capacity at least one), then its monomial's
buffer. -/
theorem one_termG {M : MachineState} {a : Word} {f : Form} {t : List Nat × LeanVM.Parameters.E} {bs : List Hole}
    (hf : FormAtH M a f bs) (ht : f.terms = [t]) :
    ∃ cap p tc tp mb, M.getMem a = BitVec.ofNat 64 cap ∧ M.getMem (a + 8#64) = p ∧ M.getMem (a + 16#64) = 1#64 ∧
      1 ≤ cap ∧ cap < 2 ^ 64 ∧ p.toNat + 40 * cap < 2 ^ 64 ∧ bs = ⟨p.toNat, alignSize (40 * cap)⟩ :: mb ∧
      M.getMem p = BitVec.ofNat 64 tc ∧ M.getMem (p + 8#64) = tp ∧ tp.toNat + 8 * tc < 2 ^ 64 ∧
      BufH tp (8 * tc) mb := by
  obtain ⟨cap, p, buf, ebs, hc, hp, hl, hcl, hcap, hw, hbuf, hlen, hT, rfl⟩ := hf
  simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
    BitVec.add_zero, GenF.Layouts.VecUsizeE.byteSize] at hc hp hl hbuf hT hw
  rw [ht] at hl hcl hlen hT
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hl hcl hlen
  obtain rfl := buf_blk hbuf (by decide) (by omega)
  obtain ⟨mb, rfl⟩ : ∃ mb, ebs = [mb] := List.length_eq_one_iff.1 hlen
  obtain ⟨tc, tp, h0c, h8p, -, htw, htb⟩ := pvec_buf (hT 0 (by simp) (by simp)).1
  simp only [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, Nat.mul_zero,
    BitVec.add_zero] at h0c h8p
  exact ⟨cap, p, tc, tp, mb, hc, hp, hl, hcl, hcap, hw, by simp, h0c, h8p, htw, htb⟩

/-- **After label 2308's arguments**: the first `prod`, into `sp + 0x568`, to `S1`. -/
theorem tailA (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P) {bK bT b3 : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3) r M g lv) (hT : Tabs V r M bK bT b3)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hr : RegK r r1) (h10 : r1 .x10 = sl V.sp 0x568)
    (h11 : r1 .x11 = 13#64) (h12 : r1 .x12 = 6#64) (h13 : r1 .x13 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S1 V (D + prodP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  have hin : ∀ b ∈ bK ++ bT ++ b3, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine prod_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x568) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, b3, bc, hB',
      hT.keep hK (by decide) hin (hr.trans (RegK.of_abi habi)), ?_⟩
  rw [h11, h12, h13] at hF'
  exact hF'

/-- **After label 2314's arguments**: the second `prod`, into `sp + 0x460`, to `S2`. -/
theorem tailB (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P) {bK bT b3 b1 : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ b1) r M g lv) (hT : Tabs V r M bK bT b3)
    (hF1 : FormAtH M (sl V.sp 0x568) p1 b1)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hr : RegK r r1) (h10 : r1 .x10 = sl V.sp 0x460)
    (h11 : r1 .x11 = 13#64) (h12 : r1 .x12 = 0#64) (h13 : r1 .x13 = 1#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S2 V (D + prodP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ b1, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine prod_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x460) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, b3, b1, bc, hB',
      hT.keep hK (by decide) (fun b hb => hin b (List.mem_append_left _ hb)) (hr.trans (RegK.of_abi habi)),
      hK.form (by decide) (by decide) hF1 (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12, h13] at hF'
  exact hF'

/-- **After label 2320's arguments**: the second summand added into the first, to `S3`. -/
theorem tailC (hO : Ok V L need) {D P : Nat} (hP : D + asP 1 2 ≤ P) (hS : Stops V P) {bK bT b3 b1 b2 : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ b1 ++ b2) r M g lv)
    (hT : Tabs V r M bK bT b3) (hF1 : FormAtH M (sl V.sp 0x568) p1 b1) (hF2 : FormAtH M (sl V.sp 0x460) p2 b2)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hr : RegK r r1) (h10 : r1 .x10 = sl V.sp 0x568)
    (h11 : r1 .x11 = sl V.sp 0x460) (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S3 V (D + asP 1 2) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  have hB1 : Base V.env V.sp V.R0 V.m0 V.live V.τ D ((bK ++ bT ++ b3 ++ b2) ++ b1) r1 M g lv :=
    { base_perm hB (by
        simp only [List.append_assoc]
        exact ((List.perm_append_comm.append_left _).append_left _).append_left _) with hsp := h2 }
  refine addScaled_call hO (f := p1) (g := p2) (lf := 1) (deg := 2)
    (t := ([min JumpCol.b JumpCol.pc, max JumpCol.b JumpCol.pc], gpowRust (BitVec.ofNat 64 1))) rfl rfl rfl hP hS hB1
    hi hc (o := 0x568) (o2 := 0x460) (by decide) (by decide) (by decide) (by decide) (by decide) h10 h11 h12 h13 hF1
    hF2 (fun b hb => List.mem_append_right _ hb)
    fun r' M' g' lv' bufs hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, b3, b2, bufs, hB',
      hT.keep hK (by decide) (fun b hb => List.mem_append_left _ hb) (hr.trans (RegK.of_abi habi)),
      hK.form (by decide) (by decide) hF2 (fun b hb => List.mem_append_right _ hb), hF'⟩

set_option rv_sym.heap true in
/-- **Labels 2303 to 2308**: the first `prod`'s arguments. -/
theorem segA (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CD5 D r M g lv)
    (k : ∀ r M g lv, S1 V (D + prodP) r M g lv → At V 4618 r M) : At V 4606 r M := by
  obtain ⟨bK, bT, b3, hB, hAlc, hKe, hF3, hT3, hFl⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4617]
  exact tailA hO hP hS hB ⟨hAlc, hKe, hF3, hT3, hFl⟩ (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.prod hL.s147 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2309 to 2314**: the second `prod`'s arguments. -/
theorem segB (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S1 V D r M g lv)
    (k : ∀ r M g lv, S2 V (D + prodP) r M g lv → At V 4630 r M) : At V 4618 r M := by
  obtain ⟨bK, bT, b3, b1, hB, hT, hF1⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4629]
  exact tailB hO hP hS hB hT hF1 (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.prod hL.s148 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2315 to 2320**: `add_scaled`'s arguments. -/
theorem segC (hO : Ok V L need) {D P : Nat} (hP : D + asP 1 2 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S2 V D r M g lv)
    (k : ∀ r M g lv, S3 V (D + asP 1 2) r M g lv → At V 4642 r M) : At V 4630 r M := by
  obtain ⟨bK, bT, b3, b1, b2, hB, hT, hF1, hF2⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4641]
  exact tailC hO hP hS hB hT hF1 hF2 (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.addScaled hL.s149 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2321 to 2329**: the second summand's length (one) and buffer read, the terms' loop entered. -/
theorem d0 (hO : Ok V L need) {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {B : List Hole} {ptr : Word}
    (hpw : ptr.toNat + 48 < 2 ^ 64) (h468 : Ms.getMem (sl V.sp 0x468) = ptr) (h470 : Ms.getMem (sl V.sp 0x470) = 1#64)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hS : SD V D Ms Rk B r M g lv)
    (k : ∀ r M g lv, DJ V D Ms Rk B ptr r M g lv → At V 4664 r M) : At V 4642 r M := by
  obtain ⟨hB, ⟨h9, h8⟩, h18, h19, h21, hK⟩ := hS
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have m468 : M.getMem (V.sp + 1128#64) = ptr := (hK.1 _ (by decide)).trans h468
  have m470 : M.getMem (V.sp + 1136#64) = 1#64 := (hK.1 _ (by decide)).trans h470
  have hR := And.intro h2 (And.intro h9 h8)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4664, 4688]
  all_goals try exact sl_win hO (by decide)
  · exact absurd (m470.symm.trans hc) (by decide)
  · refine k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK⟩, m468, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [m468, toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [m468, m470, show (1#64 <<< 5 + 1#64 <<< 3 : Word) = 40#64 from by decide, BitVec.add_assoc,
        show (8#64 + 40#64 : Word) = BitVec.ofNat 64 48 from rfl, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **Labels 2332 to 2343**: the term's monomial freed where its capacity is not zero. -/
theorem d1 (hO : Ok V L need) {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {P Q mb : List Hole}
    {ptr tp : Word} {tc : Nat} (hp1 : 0x20000000 ≤ ptr.toNat) (hp2 : ptr.toNat + 16 ≤ 0x78000000)
    (hp3 : ptr.toNat % 8 = 0) (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hS : DJ V D Ms Rk (P ++ mb ++ Q) ptr r M g lv)
    (h0 : M.getMem ptr = BitVec.ofNat 64 tc) (h8 : M.getMem (ptr + 8#64) = tp)
    (k : ∀ r M g lv, DJ V D Ms Rk (P ++ Q) ptr r M g lv → At V 4660 r M) : At V 4664 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, h18, h19, h21, hK⟩, h20, h22, h23⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have he0 : r .x22 + 0xfffffffffffffff8#64 = ptr := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, h22]; simp only [BitVec.toNat_ofNat]; omega)
  have he8 : r .x22 = ptr + 8#64 := BitVec.eq_of_toNat_eq (by rw [h22, toNat_add_ofNat (by omega)])
  have m0 : M.getMem (r .x22 + 0xfffffffffffffff8#64) = BitVec.ofNat 64 tc := by rw [he0, h0]
  have m8 : M.getMem (r .x22) = tp := by rw [he8, h8]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4660] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (m0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK⟩, h20, h22, h23⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [m0, e])
    have hbb := buf_blk (sz := 8) hmb (by decide) htc0
    subst hbb
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (8 * tc)
    have hsh : (M.getMem (r .x22 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
      rw [m0, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [m8]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [m8])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ Q = P ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: Q by
      simp] at hB2
    exact k _ _ _ _ ⟨⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK2⟩, h20, h22,
      h23⟩

set_option rv_sym.heap true in
/-- **Labels 2330 to 2356**: the loop's exit, the terms' buffer freed (its capacity is not zero), to `CJ1`. -/
theorem d2 (hO : Ok V L need) {D : Nat} {Ms : MachineState} {Rk : Reg → Word} {X bn : List Hole}
    {ptr : Word} {cap : Nat} (hc1 : 1 ≤ cap) (hcw : ptr.toNat + 40 * cap < 2 ^ 64)
    (h460 : Ms.getMem (sl V.sp 0x460) = BitVec.ofNat 64 cap)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms Rk (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) ptr r M g lv)
    (k : ∀ r M g lv, SD V D Ms Rk (X ++ bn) r M g lv → At V 4714 r M) : At V 4660 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, h18, h19, h21, hK⟩, h20, h22, h23⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr.toNat, alignSize (40 * cap)⟩
  have m0 : M.getMem (V.sp + 1120#64) = BitVec.ofNat 64 cap := (hK.1 _ (by decide)).trans h460
  have he : (r .x22 + 40#64).toNat = (r .x23).toNat := by rw [toNat_add_ofNat (by omega), h22, h23]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4664, 4714] with [hL, hnD] using [hFree]
  · exact absurd ((ofNat_eq (by omega) (by decide)).1 (m0.symm.trans hc)) (by omega)
  · exact hB.static
  all_goals
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (40 * cap)
    have hsh : (M.getMem (V.sp + 1120#64) <<< 5 + M.getMem (V.sp + 1120#64) <<< 3).toNat = 40 * cap := by
      rw [m0, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h20]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨ptr.toNat, alignSize (40 * cap)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h20])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    exact k _ _ _ _ ⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h21, hK2⟩
  · exact absurd (BitVec.eq_of_toNat_eq he) hc

end T27

open T27 in
theorem gT27 : GT27 := by
  intro V L need hO D hS hk r M g lv hC
  have eD : D + prodP + prodP + asP 1 2 = D + cT27 := by unfold cT27; omega
  refine segA hO (by unfold cT27; omega) hS hC fun r M g lv h => ?_
  refine segB hO (by unfold cT27; omega) hS h fun r M g lv h => ?_
  refine segC hO (by omega) hS h fun r M g lv h => ?_
  obtain ⟨bK, bT, b3, b2, bn, hB, hT, hF2, hFn⟩ := h
  obtain ⟨cap, ptr, tc, tp, mb, hc0, hp8, hl1, hc1, hcap, hw, rfl, hm0, hm8, htw, hmb⟩ := one_termG hF2 rfl
  rw [sl_add8] at hp8
  rw [show sl V.sp 0x460 + 16#64 = sl V.sp 0x470 from addN _ _ _] at hl1
  have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  obtain ⟨p1', p2', -, p4'⟩ := blk_bd hO hB.heap.1 hbl
  simp only at p1' p2' p4'
  have hal := le_alignSize' (40 * cap)
  have hbs : ∀ b ∈ bK ++ bT ++ b3, b ∈ bK ++ bT ++ b3 ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: mb ++ bn :=
    fun b hb => by simp only [List.mem_append] at hb ⊢; tauto
  refine d0 hO (by omega) hp8 hl1 ⟨hB, hT.1, rfl, rfl, rfl, Kp.refl _ _⟩ fun r1 M1 g1 lv1 hJ => ?_
  have hm : ∀ {lv' : List Hole} {M' : MachineState}, Kp V lv' M M' →
      (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv' → ∀ o, o < 40 →
      M'.getMem (ptr + BitVec.ofNat 64 o) = M.getMem (ptr + BitVec.ofNat 64 o) := fun hK hh o ho =>
    hK.2 _ hh _ (by
      have := toNat_add_ofNat (a := ptr) (k := o) (by omega)
      simp only [Hole.Mem, Hole.stop, this]; omega)
  refine d1 hO (P := bK ++ bT ++ b3 ++ [⟨ptr.toNat, alignSize (40 * cap)⟩]) (Q := bn) p1' (by omega) p4' htw hmb
    (by simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hJ)
    (by rw [← hm0]; simpa using hm hJ.1.2.2.2.2.2 (hJ.1.1.heap.2.1.symm.subset (by simp)) 0 (by decide))
    (by rw [← hm8]; exact hm hJ.1.2.2.2.2.2 (hJ.1.1.heap.2.1.symm.subset (by simp)) 8 (by decide))
    fun r2 M2 g2 lv2 hJ2 => ?_
  refine d2 hO (X := bK ++ bT ++ b3) hc1 hw hc0
    (by simpa only [List.append_assoc, List.singleton_append, List.cons_append] using hJ2) fun r3 M3 g3 lv3 hD => ?_
  obtain ⟨hB3, hA3, h18, h19, h21, hK3⟩ := hD
  rw [eD] at hB3
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bn, b ∈ lv3 := fun b hb =>
    hB3.heap.2.1.symm.subset (List.mem_append_left _ hb)
  obtain ⟨hA, hKe, hF3, hT3, hFl⟩ := hT.keep (hK3.kpO 0x600 0) (by decide)
    (fun b hb => hin b (List.mem_append_left _ hb))
    ⟨hA3.2.trans hT.1.2.symm, hA3.1.trans hT.1.1.symm, h18, h19, h21⟩
  exact hk r3 M3 g3 lv3 ⟨bK, bT, b3, bn, hB3, hA, hKe, hF3, hT3, hFl,
    hK3.form (by decide) hFn fun b hb => hin b (List.mem_append_right _ hb)⟩

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT27
