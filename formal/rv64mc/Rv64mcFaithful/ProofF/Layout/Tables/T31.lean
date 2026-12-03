/-
  Rv64mcFaithful.ProofF.Layout.Tables.T31

  **T31 of `tables`** (`GT31`, labels 2627 to 2685): `JUMP`'s last two memory flushes and its padding.
  `prod(FP, O_D, 0)` into `sp + 0x460` (`prod_call`), `memory_cols` with `&[V_PC]` (`memoryCols_call`),
  `prod(FP, O_F, 0)` into `sp + 0x460`, `memory_cols` with `&[V_FP]`; then the flushes moved from `sp + 0x120` to
  `sp + 0x460`, the padding's `0xe0` bytes allocated by the inlined `GlobalAlloc::alloc` (`allocate_first_fit`
  through `AffSpecT.site`, `halt` on `Err`, the part's stop) and zeroed by `memset`, from `CJ4` to `CJ5`.

  ## Main definitions

  * `T31.JK`: the registers and the finished tables every state of the part keeps from `CJ4`
  * `T31.RegJ`: the callee-saved registers `JK` reads
  * `T31.W0`, `T31.W1`: the states before and after each `prod`
  * `T31.os31`: the frame slots of the flushes' move

  ## Main results

  * in `T31`: `RegJ.of_abi`, `RegJ.trans`, `JK.regs`, `JK.keep`, `tailP`, `tailM`, `seg0` to `seg3`, `pad4`,
    `fin31`, `tail31`
  * `gT31`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T29
import Rv64mcFaithful.ProofF.Layout.Tables.T26
import Rv64mcFaithful.ProofF.Layout.Tables.CallMem

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

namespace T31

open T27 T29

/-- **What every state of the part keeps from `CJ4`**: `T29.TJ` (the allocator's registers, the result's buffer and
`KECCAK`'s table, `XOR`, `MUL`, `SET` and `DEREF` built) and the epilogue's opcodes. -/
def JK (V : Ent) (r : Reg → Word) (M : MachineState) (bK bT b3 : List Hole) : Prop :=
  TJ V r M bK bT b3 ∧ Ops r

/-- The callee-saved registers `JK` reads. -/
def RegJ (r r' : Reg → Word) : Prop :=
  RegK r r' ∧ r' .x20 = r .x20 ∧ r' .x22 = r .x22 ∧ r' .x25 = r .x25 ∧ r' .x26 = r .x26

/-- **Before a `prod`**: the flushes `F` at `sp + 0x120`, `s8 = 3`. -/
def W0 (V : Ent) (F : Flushes) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b3 bF, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bF) r M g lv ∧ JK V r M bK bT b3 ∧
    r .x24 = 3#64 ∧ FlushesAtH M (sl V.sp 0x120) F bF

/-- **After a `prod`**: its address `a` at `sp + 0x460` beside `W0`'s facts. -/
def W1 (V : Ent) (F : Flushes) (a : Form) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  ∃ bK bT b3 bF ba, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bF ++ ba) r M g lv ∧
    JK V r M bK bT b3 ∧ r .x24 = 3#64 ∧ FlushesAtH M (sl V.sp 0x120) F bF ∧ FormAtH M (sl V.sp 0x460) a ba

variable {V : Ent} {L : Link} {need : Nat}

theorem RegJ.of_abi {sp : Word} {r r' : Reg → Word} (h : AbiRegs sp r r') : RegJ r r' := by
  obtain ⟨-, -, -, -, -, a20, -, a22, -, -, a25, a26, -⟩ := id h
  exact ⟨RegK.of_abi h, a20, a22, a25, a26⟩

theorem RegJ.refl {r : Reg → Word} : RegJ r r := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem RegJ.trans {r r' r'' : Reg → Word} (h : RegJ r r') (h' : RegJ r' r'') : RegJ r r'' :=
  ⟨h.1.trans h'.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.trans h.2.2.2.2⟩

theorem Ops.regs {r r' : Reg → Word} (h : Ops r) (hr : RegJ r r') : Ops r' := by
  obtain ⟨o25, o26, o22, o20⟩ := h
  obtain ⟨-, r20, r22, r25, r26⟩ := hr
  exact ⟨r25.trans o25, r26.trans o26, r22.trans o22, r20.trans o20⟩

/-- **`JK` kept** by a call that keeps the frame slots below `0xf0` and in `[0x538, 0x568)`, and the tables'
blocks. -/
theorem JK.keep {lk : List Hole} {o n : Nat} {Ms M : MachineState} {r r' : Reg → Word} {bK bT b3 : List Hole}
    (h : JK V r Ms bK bT b3) (hK : KpO V lk o n Ms M) (hw : 0xf0 ≤ o) (hw' : 0x568 ≤ o ∨ o + n ≤ 0x538)
    (hbs : ∀ b ∈ bK ++ bT ++ b3, b ∈ lk) (hr : RegJ r r') : JK V r' M bK bT b3 :=
  ⟨h.1.keep hK hw hw' hbs hr.1, Ops.regs h.2 hr⟩

/-- **`JK` through a change of registers** keeping the ones it reads. -/
theorem JK.regs {r r' : Reg → Word} {M : MachineState} {bK bT b3 : List Hole} (h : JK V r M bK bT b3)
    (hr : RegJ r r') : JK V r' M bK bT b3 :=
  h.keep (o := 0x568) (n := 0) ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (by decide) (by decide) (fun b hb => hb) hr

/-- **A `prod(FP, c, 0)` into `sp + 0x460`**, from `W0` to `W1`. -/
theorem tailP (hO : Ok V L need) {F : Flushes} {a : Form} {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : W0 V F D r M g lv) {r1 : Reg → Word}
    (h2 : r1 .x2 = V.sp) (hr : RegJ r r1) (h24 : r1 .x24 = r .x24) (h10 : r1 .x10 = sl V.sp 0x460)
    (ha : prodRust (r1 .x11).toNat (r1 .x12).toNat (r1 .x13).toNat = a) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, W1 V F a (D + prodP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, b3, bF, hB, hJ, h24', hF⟩ := hC
  have hin : ∀ b ∈ bK ++ bT ++ b3 ++ bF, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine prod_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x460) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, a24, -, -, -⟩ := id habi
  refine k r' M' g' lv' ⟨bK, bT, b3, bF, bc, hB',
    hJ.keep hK (by decide) (by decide) (fun b hb => hin b (List.mem_append_left _ hb))
      (hr.trans (RegJ.of_abi habi)), a24.trans (h24.trans h24'),
    hK.flushes (by decide) (by decide) hF (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [ha] at hF'
  exact hF'

/-- **A `memory_cols(&mut sp[0x120], sp[0x460], cnt, cols)`**, from `W1` to `W0`. -/
theorem tailM (hO : OkP V L need) {F : Flushes} {a : Form} {cols : List Word} {cl : List Nat} {cnt D P : Nat}
    (hcl : cols.map BitVec.toNat = cl)
    (hP : D + memoryColsP F.push.length F.pull.length a cnt cl ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : W1 V F a D r M g lv) {r1 : Reg → Word}
    (h2 : r1 .x2 = V.sp) (hr : RegJ r r1) (h24 : r1 .x24 = r .x24) (h10 : r1 .x10 = sl V.sp 0x120)
    (h11 : r1 .x11 = sl V.sp 0x460) (h12 : (r1 .x12).toNat = cnt) (h13 : DataWords V.env (r1 .x13) cols)
    (h14 : r1 .x14 = BitVec.ofNat 64 cols.length) (hl1 : 1 ≤ cols.length) (hl2 : cols.length < 2 ^ 64)
    {pc pc' : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.memoryCols.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, W0 V (FlushesRust.memoryCols F a cnt cl)
      (D + memoryColsP F.push.length F.pull.length a cnt cl) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc hcl
  obtain ⟨bK, bT, b3, bF, ba, hB, hJ, h24', hF, hA⟩ := hC
  refine memoryCols_call hO hP hS { hB with hsp := h2 } (Bo := bK ++ bT ++ b3) (bF := bF) (abs := ba)
    (List.Perm.of_eq (by simp)) hi hc (o := 0x120) (oa := 0x460) (by decide) (by decide) (by decide) (by decide)
    (by decide) h10 h11 h12 h13 h14 hl1 hl2 hF hA fun r' M' g' lv' bs hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, a24, -, -, -⟩ := id habi
  exact k r' M' g' lv' ⟨bK, bT, b3, bs, hB',
    hJ.keep hK (by decide) (by decide) (fun b hb => hb) (hr.trans (RegJ.of_abi habi)), a24.trans (h24.trans h24'),
    hF'⟩

/-! ## The segments, up to each call -/

set_option rv_sym.heap true in
/-- **Labels 2627 to 2632**: the first `prod`'s arguments, `s8 = 3`. -/
theorem seg0 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CJ4 D r M g lv)
    (k : ∀ r M g lv, W1 V jF2 (prodRust JumpCol.fp JumpCol.oD 0) (D + prodP) r M g lv → At V 5268 r M) :
    At V 5254 r M := by
  obtain ⟨bK, bT, b3, bF, hB, hAlc, hOps, hKe, hF3, hT3, hFl⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [5267]
  refine tailP hO (a := prodRust JumpCol.fp JumpCol.oD 0) (pc' := 5268) (g := g) (lv := lv) hP hS ?_
    (Tactic.rf_get_x2 ..) RegJ.refl rfl
    (Tactic.rf_get_x10 ..) rfl (by body_at)
    (callee_site hL.prod hL.s175 (Tactic.rf_get_x1 ..)) rfl k
  exact ⟨bK, bT, b3, bF, { hB with hsp := Tactic.rf_get_x2 .. },
    JK.regs ⟨⟨hAlc, hKe, hF3, hT3⟩, hOps⟩ ⟨⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
      Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩, Tactic.rf_get_x20 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 ..,
      Tactic.rf_get_x26 ..⟩, Tactic.rf_get_x24 .., hFl⟩

set_option rv_sym.heap true in
/-- **Labels 2634 to 2640**: the first `memory_cols`' arguments, `&[V_PC]`. -/
theorem seg1 (hO : OkP V L need) {D P : Nat}
    (hP : D + memoryColsP jF2.push.length jF2.pull.length (prodRust JumpCol.fp JumpCol.oD 0) JumpCol.cntD
      [JumpCol.vPc] ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : W1 V jF2 (prodRust JumpCol.fp JumpCol.oD 0) D r M g lv)
    (k : ∀ r M g lv, W0 V jF3 (D + memoryColsP jF2.push.length jF2.pull.length (prodRust JumpCol.fp JumpCol.oD 0)
      JumpCol.cntD [JumpCol.vPc]) r M g lv → At V 5284 r M) : At V 5268 r M := by
  obtain ⟨_, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [5283]
  exact tailM hO (cols := GenF.Verifier.Layout.Tables.d_c8_23d7f42b_words) (pc' := 5284) rfl hP hS hC
    (Tactic.rf_get_x2 ..) ⟨⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 ..,
      Tactic.rf_get_x21 ..⟩, Tactic.rf_get_x20 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 ..⟩
    (Tactic.rf_get_x24 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (by rw [Tactic.rf_get_x12 ..]; rfl)
    (by rw [Tactic.rf_get_x13 ..]; exact hO.fx.d6) (by rw [Tactic.rf_get_x14 ..]; rfl) (by decide) (by decide)
    (by body_at) (callee_site hL.memoryCols hL.s176 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2642 to 2646**: the second `prod`'s arguments. -/
theorem seg2 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : W0 V jF3 D r M g lv)
    (k : ∀ r M g lv, W1 V jF3 (prodRust JumpCol.fp JumpCol.oF 0) (D + prodP) r M g lv → At V 5296 r M) :
    At V 5284 r M := by
  obtain ⟨_, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [5295]
  exact tailP hO (a := prodRust JumpCol.fp JumpCol.oF 0) (pc' := 5296) hP hS hC (Tactic.rf_get_x2 ..)
    ⟨⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩,
      Tactic.rf_get_x20 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 ..⟩
    (Tactic.rf_get_x24 ..) (Tactic.rf_get_x10 ..)
    (by rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 .., Tactic.rf_get_x13 ..]; rfl)
    (by body_at) (callee_site hL.prod hL.s177 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2648 to 2654**: the second `memory_cols`' arguments, `&[V_FP]`. -/
theorem seg3 (hO : OkP V L need) {D P : Nat}
    (hP : D + memoryColsP jF3.push.length jF3.pull.length (prodRust JumpCol.fp JumpCol.oF 0) JumpCol.cntF
      [JumpCol.vFp] ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : W1 V jF3 (prodRust JumpCol.fp JumpCol.oF 0) D r M g lv)
    (k : ∀ r M g lv, W0 V flushesJumpRust (D + memoryColsP jF3.push.length jF3.pull.length
      (prodRust JumpCol.fp JumpCol.oF 0) JumpCol.cntF [JumpCol.vFp]) r M g lv → At V 5312 r M) :
    At V 5296 r M := by
  obtain ⟨_, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [5311]
  exact tailM hO (cols := GenF.Verifier.Layout.Tables.d_c8_aae89fc0_1_words) (pc' := 5312) rfl hP hS hC
    (Tactic.rf_get_x2 ..) ⟨⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 ..,
      Tactic.rf_get_x21 ..⟩, Tactic.rf_get_x20 .., Tactic.rf_get_x22 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 ..⟩
    (Tactic.rf_get_x24 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (by rw [Tactic.rf_get_x12 ..]; rfl)
    (by rw [Tactic.rf_get_x13 ..]; exact hO.fx.d7') (by rw [Tactic.rf_get_x14 ..]; rfl) (by decide) (by decide)
    (by body_at) (callee_site hL.memoryCols hL.s178 (Tactic.rf_get_x1 ..)) rfl k

/-! ## The flushes moved, the padding -/

/-- The frame slots labels 2662 to 2667 store into. -/
abbrev os31 : List Nat := [0x460, 0x468, 0x470, 0x478, 0x480, 0x488]

theorem pad4 : (tab 4).padding.map Model.limbs = List.replicate 14 (0#64, 0#64) := by
  rw [show (tab 4).padding = List.replicate 14 0 from rfl, List.map_replicate, Model.limbs_zero]; rfl

/-- **`CJ5` from labels 2656 to 2685**: the stores' frame and words, the allocation's block, `memset`'s zeros. -/
theorem fin31 (hO : Ok V L need) {D : Nat} {bK bT b3 bF : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b3 ++ bF) r M g lv)
    (hJ : JK V r M bK bT b3) (hF : FlushesAtH M (sl V.sp 0x120) flushesJumpRust bF)
    {M0 m1 M' : MachineState} {pp v : Word} {g' : LHeap} (hf0 : FrameW (SW V os31) M M0)
    (hmv : ∀ o, o < 48 → o % 8 = 0 →
      M0.getMem (sl V.sp 0x460 + BitVec.ofNat 64 o) = M.getMem (sl V.sp 0x120 + BitVec.ofNat 64 o))
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 288#64 ∨ a = V.sp + 288#64 + 8 ∨
      a = V.sp + 288#64 + 16) M0 m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 224 8 pp.toNat g' (m1.setMem 2684362760#64 v))
    (hf3 : FrameW (StackW V.env V.sp (fun a => pp.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < pp.toNat + 224))
      (m1.setMem 2684362760#64 v) M')
    (hz : ∀ k < 224, M'.getByte (pp + BitVec.ofNat 64 k) = 0#8) (hst : V.env.Static M') (hc : M'.code = M.code)
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hOps : Ops r') (h18 : r' .x18 = r .x18) (h19 : r' .x19 = r .x19)
    (h21 : r' .x21 = r .x21) (h24 : r' .x24 = 3#64) (h8 : r' .x8 = pp) :
    V.on CJ5 (D + alignSize 224) r' M' g' (⟨pp.toNat, alignSize 224⟩ :: lv) := by
  have hfr := hO.fr
  have hae := hO.fx.hae
  have I := imgFacts hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := I
  have hss := V.env.stat_le_stack
  have hlay := V.env.layout
  have hlo := hD.lo
  have hhi := hD.hi
  have hal8 := hD.al8
  have a224 : alignSize 224 = 224 := by decide
  rw [a224] at hhi
  have hx2 := hB.hsp
  have hA := hB.heap.1
  have hbs : ∀ b ∈ bK ++ bT ++ b3 ++ bF, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have e288 : (V.sp + 288#64).toNat = V.sp.toNat + 288 := toNat_add_ofNat (by omega)
  have hsw : ∀ a, SW V os31 a → V.sp.toNat + 0x460 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x490 := fun a ha => by
    have := sw_within (lo := 0x460) (hi := 0x490) (a := 0) (n := 0) hO (os := os31) (by decide) a ha; omega
  have hblk : ∀ a : Word, pp.toNat / 8 * 8 ≤ a.toNat → a.toNat < pp.toNat + 224 →
      (⟨pp.toNat, alignSize 224⟩ : Hole).Mem a.toNat := fun a h1 h3 => by
    simp only [Hole.Mem, Hole.stop, a224]; omega
  -- the allocator after the stores and after `memset`
  have hA0 : AllocAt V.env.alloc M0 g lv := allocAt_frame hA hf0 fun a ha => by
    have := hsw a ha; exact keepA_out hA.1 (by omega)
  have hA3 : AllocAt V.env.alloc M' g' (⟨pp.toNat, alignSize 224⟩ :: lv) := allocAt_frame hD.mem hf3 fun a ha => by
    rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact keepA_out hD.mem.1 (by omega)
    · exact hD.keepA (hblk a h1 h3)
  -- from the stores on: a heap contract's frame owning nothing, its `Out` the slots `[0x120, 0x138)`
  have hFr0 : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + 0x120 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + 0x120 + 0x18) r M0) M0 M' := by
    refine FrameW.trans ((hf1.mono fun a ha => ?_).setMem ?_) hf3 fun a ha => ?_
    · rcases ha with h | rfl | rfl | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · have : (V.sp + 288#64 + 8).toNat = V.sp.toNat + 296 := by rw [BitVec.toNat_add, e288]; simp; omega
        exact .inr (.inl ⟨by omega, by omega⟩)
      · have : (V.sp + 288#64 + 16).toNat = V.sp.toNat + 304 := by rw [BitVec.toNat_add, e288]; simp; omega
        exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))
    · rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exact .inl ⟨h1, by rw [hx2]; exact h3⟩
      · exact (hD.stepW (sp := V.sp) (hblk a h1 h3)).heapW (fun b hb _ => hb) (by rw [hx2])
  have hK0 := kpO_of_frame hO hx2 (fun a ha => ha) hA0 hFr0
  -- the whole run: `Out` the slots `[0x120, 0x490)`
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + 0x120 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + 0x120 + 0x370) r M) M M' :=
    FrameW.trans (hf0.mono fun a ha => .inr (.inl (by have := hsw a ha; omega))) hFr0 fun a ha => by
      rcases ha with h | h | h | h
      · exact .inl h
      · exact .inr (.inl ⟨h.1, by omega⟩)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
  obtain ⟨hB', hK⟩ := base_call hO hB (regs := r) (bufs := [⟨pp.toNat, alignSize 224⟩]) hx2 (fun a ha => ha)
    (by decide) (by decide) hA3 (hD.postRel []) (by simp) (by simpa using hD.fresh) hFr hst hc h2
  -- the padding
  have hzw := Rv64mc.Proof.Bytecode.StartsB.starts_zero (K := 27) (M := M') hal8 (by omega) hz
  have hpad : EBufH M' pp ((tab 4).padding.map Model.limbs) [⟨pp.toNat, alignSize 224⟩] := by
    rw [pad4]
    refine ⟨by simp only [List.length_replicate, GenF.Layouts.E.byteSize]; omega,
      .inr ⟨by decide, _, rfl, rfl, by simp only [List.length_replicate, GenF.Layouts.E.byteSize]⟩,
      fun k hk => ?_⟩
    simp only [List.length_replicate] at hk
    simp only [List.getElem_replicate, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, addN]
    exact ⟨by rw [show 16 * k + 0 = 8 * (2 * k) by omega]; exact hzw _ (by omega),
      by rw [show 16 * k + 8 = 8 * (2 * k + 1) by omega]; exact hzw _ (by omega)⟩
  obtain ⟨⟨-, hKe, hF3, hT3⟩, -⟩ := hJ
  refine ⟨bK, bT, b3, bF ++ [⟨pp.toNat, alignSize 224⟩], by simpa only [List.append_assoc] using hB', hOps, h24,
    hK.kept (by decide) hKe (fun c hc => hbs c (by simp [hc])) h21 h19,
    hK.fin3 (by decide) hF3 (fun c hc => hbs c (by simp [hc])),
    by rw [h18]; exact hK.tabAt (by decide) (by decide) hT3 fun c hc => hbs c (by simp [hc]),
    ⟨bF, [_], ?_, by rw [h8]; exact hpad, rfl⟩⟩
  refine flushesAtH_move hF (fun o ho h8' => ?_) fun y ⟨c, hc, hm⟩ => hK.2 c (hbs c (by simp [hc])) y hm
  have e := sl_toNat hO (o := 0x460 + o) (by omega)
  have h1 := hmv o ho h8'
  rw [show sl V.sp 0x460 + BitVec.ofNat 64 o = sl V.sp (0x460 + o) from addN _ _ _] at h1 ⊢
  rw [hK0.1 _ (by omega) (by omega)]
  exact h1

set_option rv_sym.heap true in
/-- **Labels 2656 to 2685**: the flushes moved to `sp + 0x460`, the padding allocated (halting on `Err`, the part's
stop) and zeroed, to `CJ5`. -/
theorem tail31 (hO : Ok V L need) {D P : Nat} (hP : D + alignSize 224 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : W0 V flushesJumpRust D r M g lv)
    (k : From V (V.on CJ5 (D + alignSize 224)) 5372) : At V 5312 r M := by
  obtain ⟨bK, bT, b3, bF, hB, hJ, h24, hF⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have hA := hJ.1.1
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  obtain ⟨nM, hM, hnM⟩ := hO.callees.memset
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have hR := And.intro h2 (And.intro hA.1 hA.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [5372] with [hL, hnM] using [ha, hM, hH]
  · have hss := V.env.stat_le_stack
    have hlay := V.env.layout
    refine V.env.static_frameW hB.static (W := SW V os31) (by fw_tac) fun a ha => ?_
    have := sw_within (lo := 0x460) (hi := 0x490) (a := 0) (n := 0) hO (os := os31) (by decide) a ha
    omega
  · have e296 : (V.sp + 296#64).toNat = (V.sp + 288#64).toNat + 8 := by
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
    have hn := AffErr.of_eq hret1_16 e296 hc
    intro fr st r' m' h10 hacc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    have a224 : alignSize 224 = 224 := by decide
    unfold Room at hr ⊢
    rw [show (224#64 : Word).toNat = 224 from rfl]
    omega
  all_goals
    have e288 : (V.sp + 288#64).toNat = V.sp.toNat + 288 := toNat_add_ofNat (by omega)
    have e296 : (V.sp + 296#64).toNat = (V.sp + 288#64).toNat + 8 := by
      rw [toNat_add_ofNat (by omega), e288]
    have e304 : (V.sp + 304#64).toNat = (V.sp + 288#64).toNat + 16 := by
      rw [toNat_add_ofNat (by omega), e288]
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e296 hc
    have hq := hN.ptr (V.sp + 288#64) rfl
    have hD := hN.done (V.sp + 304#64) e304
    have e224 : (224#64 : Word).toNat = 224 := rfl
    have e8 : (8#64 : Word).toNat = 8 := rfl
    have a224 : alignSize 224 = 224 := by decide
    simp only [e224, e8] at hD
    try simp only [e224] at hret3_14 hret3_16 hret3_17
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    rw [a224] at hhi
    rw [← hq] at hlo hhi hal8
  · exact .inr (.inr ⟨by omega, by omega⟩)
  · subst hq
    refine k _ _ _ _ (fin31 hO hB hJ hF (by fw_tac) ?_ hret1_14 hD hret3_14 (fun k hk => (hret3_16 k hk).trans rfl)
      hret3_15 (by simp only [MachineState.code_setMem, hret3_18, hret1_17]) (Tactic.rf_get_x2 ..)
      ⟨(Tactic.rf_get_x25 ..).trans hJ.2.1, (Tactic.rf_get_x26 ..).trans hJ.2.2.1,
        (Tactic.rf_get_x22 ..).trans hJ.2.2.2.1, (Tactic.rf_get_x20 ..).trans hJ.2.2.2.2⟩
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x24 ..).trans h24)
      (Tactic.rf_get_x8 ..))
    intro o ho h8
    obtain rfl | rfl | rfl | rfl | rfl | rfl : o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by omega
    all_goals simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc,
      BitVec.reduceAdd, getMem_sl_ne, MachineState.getMem_setMem_eq]

end T31

open T31 in
theorem gT31 : GT31 cT31 := by
  intro V L need hO D hS hk r M g lv hC
  have hO' := hO.toOk
  have eD : D + prodP + memoryColsP jF2.push.length jF2.pull.length (prodRust JumpCol.fp JumpCol.oD 0)
      JumpCol.cntD [JumpCol.vPc] + prodP + memoryColsP jF3.push.length jF3.pull.length
      (prodRust JumpCol.fp JumpCol.oF 0) JumpCol.cntF [JumpCol.vFp] + alignSize 224 = D + cT31 := by
    unfold cT31; omega
  refine seg0 hO' (by unfold cT31; omega) hS hC fun r M g lv h => ?_
  refine seg1 hO (by unfold cT31; omega) hS h fun r M g lv h => ?_
  refine seg2 hO' (by unfold cT31; omega) hS h fun r M g lv h => ?_
  refine seg3 hO (by unfold cT31; omega) hS h fun r M g lv h => ?_
  refine tail31 hO' (by omega) hS h ?_
  rw [eD]
  exact hk

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT31
