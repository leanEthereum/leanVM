/-
  Rv64mcFaithful.ProofF.Layout.Tables.T7

  **T7 of `tables`** (`GT7`, labels 410 to 460 and 895 to 954): side 0's address `keccakAddressRust c` built at
  `sp + 0xc0`. The dispatch (labels 410 to 417, 895, 943) on the cell: below 4, `prod(FP, O_M[c], 0)` inlined (its
  monomial in 16 bytes, its one-term buffer of 40 bytes, both through the inlined `GlobalAlloc::alloc`, `halt` on
  `Err`, the part's stop); from 4 to 7, `prod(FP, O_TAIL, c - 4)` inlined likewise with `E::pow(GEN, c - 4)`; then
  the header `(1, buf, 1)` (labels 939 to 942); from 8, `prod` called (`prod_call`). Each path ends in `CA0`.

  ## Main definitions

  * `T7.EK`, `T7.RK`: what every state keeps; `T7.MB`: after the monomial; `T7.TB`: the terms' buffer built

  ## Main results

  * in `T7`: `termAtH_of`, `allocTerm` (an inlined one-term buffer as a `TermBufH`), `kpO_fw`, `termBuf_keep`
  * in `T7`: `seg0`, `seg0b`, `seg1`, `seg1b`, `finT`, `segH`, `tailP`
  * `T7.gT7`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T13b
import Rv64mcFaithful.ProofF.Layout.Tables.T14

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

namespace T7

/-- **What every state of T7 keeps from its cut**: the cell's `Flushes`, side 0's slots, the lane tables, the
`values`, side 1's tuple. -/
def EK (V : Ent) (c : Nat) (bF bv : List Hole) (M : MachineState) : Prop :=
  c < keccakCellsRust ∧ FlushesAtH M (sl V.sp 0x4c0) (kfCell 0 c) bF ∧ SideSlots V.sp M 0 ∧ LaneTabs V.sp M ∧
    Vals V.sp M 0 c bv ∧ SideTup V.sp M 1

/-- **The loop's registers T7 keeps**: the allocator's, `s2 = 1`, `s3 = c`, `s8 = 2`, `s9 = 8`, `s11`, the count. -/
def RK (V : Ent) (c : Nat) (r : Reg → Word) : Prop :=
  Alc r ∧ r .x18 = 1#64 ∧ r .x19 = BitVec.ofNat 64 c ∧ r .x24 = 2#64 ∧ r .x25 = 8#64 ∧ r .x27 = sl V.sp 0x520 ∧
    r .x26 = BitVec.ofNat 64 (kCount 0 c)

/-- **After the monomial `[FP, m]`** (labels 441 and 918): its block of 16 bytes at `s4`, at `D + alignSize 16`. -/
def MB (V : Ent) (D c : Nat) (bF bv : List Hole) (m : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  ∃ q : Word, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16) (bF ++ bv ++ [⟨q.toNat, alignSize 16⟩]) r M g
    lv ∧ EK V c bF bv M ∧ RK V c r ∧ r .x20 = q ∧ M.getMem q = 1#64 ∧ M.getMem (q + 8#64) = BitVec.ofNat 64 m

variable {V : Ent} {L : Link} {need : Nat}

/-- **`EK` kept** by a call or a run that keeps the frame slots outside `[o, o + 24)` and the cell's blocks. -/
theorem EK.keep {c : Nat} {bF bv lk : List Hole} {o : Nat} {Ms M : MachineState} (h : EK V c bF bv Ms)
    (hK : KpO V lk o 24 Ms M) (ho : (0xc0 ≤ o ∧ o + 24 ≤ 0x120) ∨ (0x538 ≤ o ∧ o + 24 ≤ 0x568))
    (hbs : ∀ b ∈ bF ++ bv, b ∈ lk) : EK V c bF bv M := by
  obtain ⟨hc, hF, ⟨a1, a2, a3, a4, a5, a6, a7⟩, hLT, ⟨b0, b1, h0, h1, rfl⟩, hT⟩ := h
  have k : ∀ o', o' < 0x600 → (o' < o ∨ o + 24 ≤ o') → M.getMem (sl V.sp o') = Ms.getMem (sl V.sp o') := hK.1
  refine ⟨hc, hK.flushes (by decide) (by omega) hF fun x hx => hbs x (by simp [hx]),
    ⟨(k _ (by decide) (by omega)).trans a1, (k _ (by decide) (by omega)).trans a2,
      (k _ (by decide) (by omega)).trans a3, (k _ (by decide) (by omega)).trans a4,
      (k _ (by decide) (by omega)).trans a5, (k _ (by decide) (by omega)).trans a6,
      optU_keep (k _ (by decide) (by omega)) (by rw [sl_add8]; exact k _ (by decide) (by omega)) a7⟩,
    laneTabs_keep (fun o' h1 h2 => k o' (by omega) (by omega)) hLT,
    ⟨b0, b1, hK.form (by decide) (by omega) h0 fun x hx => hbs x (by simp [hx]),
      hK.form (by decide) (by omega) h1 fun x hx => hbs x (by simp [hx]), rfl⟩,
    sideTup_keep (fun o' h1 h2 => k o' (by omega) (by omega)) hT⟩

/-- **`RK` kept** by a call. -/
theorem RK.abi {c : Nat} {r r' : Reg → Word} (h : RK V c r) (ha : AbiRegs V.sp r r') : RK V c r' := by
  obtain ⟨⟨h9, h8⟩, h18, h19, h24, h25, h27, h26⟩ := h
  obtain ⟨-, a8, a9, a18, a19, -, -, -, -, a24, a25, a26, a27⟩ := ha
  exact ⟨⟨a9.trans h9, a8.trans h8⟩, a18.trans h18, a19.trans h19, a24.trans h24, a25.trans h25, a27.trans h27,
    a26.trans h26⟩

/-- `O_M[c]`, a word of the image's static data. -/
theorem om_mem (hO : Ok V L need) {c : Nat} (hc : c < 4) :
    (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo + BitVec.ofNat 64 c <<< 3,
      BitVec.ofNat 64 (KeccakCol.oM.getD c 0)) ∈ V.env.data := by
  have h := hO.fx.dOM c (by simp only [GenF.Verifier.Layout.Tables.d_c32_b0e6f25f_words]; simp; omega)
  interval_cases c <;> exact h

/-- `O_M[c] + (O_M[c] < 1)` is `O_M[c]`, every entry being at least 2. -/
theorem om_ult {c : Nat} (hc : c < 4) :
    BitVec.ofNat 64 (KeccakCol.oM.getD c 0) + BinOp.ult.eval (BitVec.ofNat 64 (KeccakCol.oM.getD c 0)) 1#64 =
      BitVec.ofNat 64 (KeccakCol.oM.getD c 0) := by
  interval_cases c <;> rfl

set_option rv_sym.heap true in
/-- **Labels 423 to 440** (`c < 4`): the monomial's 16 bytes allocated (halting on `Err`, the part's stop),
`[FP, O_M[c]]` stored in it, to `MB`. -/
theorem seg0 (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cT7)) {bF bv : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bv) r M g lv) (hE : EK V c bF bv M) (hR : RK V c r)
    (h21 : r .x21 = BitVec.ofNat 64 (KeccakCol.oM.getD c 0)) (hc4 : c < 4)
    (k : ∀ r M g lv, MB V D c bF bv (KeccakCol.oM.getD c 0) r M g lv → At V 882 r M) : At V 846 r M := by
  have hR0 := hR
  obtain ⟨hAlc, h18, h19, h24, h25, h27, h26⟩ := hR
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 0x538 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1344#64).toNat = (V.sp + 1336#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1352#64).toNat = (V.sp + 1336#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [882] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try first
    | (intro fr st r' m' h10 hacc
       have hn := AffErr.of_eq hret1_16 e8 (by assumption)
       refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
         hacc
       unfold Room at hr ⊢
       unfold cT7 at hr
       rw [show (16#64 : Word).toNat = 16 from rfl]
       omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 1336#64) rfl
    have hD := hN.done (V.sp + 1352#64) e16
    subst hq
    simp only [show (16#64 : Word).toNat = 16 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a16 : alignSize 16 = 16 := by decide
    have hq8 : (m1.getMem (V.sp + 1336#64) + 8#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 8 :=
      toNat_add_ofNat (by omega)
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  have hne : m1.getMem (V.sp + 1336#64) ≠ m1.getMem (V.sp + 1336#64) + 8#64 := fun h => by
    have := congrArg BitVec.toNat h; omega
  have hf2 : FrameW (fun a => ((m1.getMem (V.sp + 1336#64)).toNat ≤ a.toNat ∧
      a.toNat < (m1.getMem (V.sp + 1336#64)).toNat + alignSize 16) ∨ FW V 0x538 0x550 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat))
      (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64))) _ :=
    FrameW.refl _ _
    |>.setMem (a := m1.getMem (V.sp + 1336#64)) (v := r .x18) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 8#64) (v := r .x21 + BinOp.ult.eval (r .x21) 1#64)
      (.inl ⟨by omega, by omega⟩)
  obtain ⟨hB', hK⟩ := T13.alloc_base hO hB hret1_14 hD hf2
    (V.env.static_frameW (V.env.static_setMem hret1_15 (by rw [eA]; omega)) hf2 fun a ha => by
      rcases ha with h | h | h
      · omega
      · unfold FW at h; omega
      · omega)
    (by simp only [MachineState.code_setMem, hret1_17]) (Tactic.rf_get_x2 ..)
  have hbs : ∀ b ∈ bF ++ bv, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine k _ _ _ _ ⟨m1.getMem (V.sp + 1336#64), hB', hE.keep hK (.inr ⟨le_refl _, by decide⟩) hbs,
    ⟨⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x19 ..).trans h19,
      (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x25 ..).trans h25, (Tactic.rf_get_x27 ..).trans h27,
      (Tactic.rf_get_x26 ..).trans h26⟩, Tactic.rf_get_x20 .., ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq, h18]
  · rw [MachineState.getMem_setMem_eq, h21, om_ult hc4]

/-- The exponent `c - 4` of `prod(FP, O_TAIL, c - 4)`. -/
theorem sub4 {c : Nat} (h4 : 4 ≤ c) (hc : c < keccakCellsRust) :
    BitVec.ofNat 64 c + 18446744073709551612#64 = BitVec.ofNat 64 (c - 4) := by
  simp only [keccakCellsRust] at hc
  interval_cases c <;> rfl

set_option rv_sym.heap true in
/-- **Labels 896 to 917** (`4 ≤ c < 8`): the monomial's 16 bytes allocated (halting on `Err`, the part's stop),
`[FP, O_TAIL]` stored in it, `E::pow(GEN, c - 4)`, to `MB` with the power in `a0`, `a1`. -/
theorem seg1 (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cT7)) {bF bv : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bv) r M g lv) (hE : EK V c bF bv M) (hR : RK V c r)
    (hc4 : 4 ≤ c)
    (k : ∀ r M g lv, MB V D c bF bv 6 r M g lv → r .x10 = (ePow (2#64, 0#64) (BitVec.ofNat 64 (c - 4))).1 →
      r .x11 = (ePow (2#64, 0#64) (BitVec.ofNat 64 (c - 4))).2 → At V 1836 r M) : At V 1792 r M := by
  obtain ⟨hAlc, h18, h19, h24, h25, h27, h26⟩ := hR
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  obtain ⟨nP, hP, hnP⟩ := hO.callees.pow
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have hx := sub4 hc4 hE.1
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 0x538 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1344#64).toNat = (V.sp + 1336#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1352#64).toNat = (V.sp + 1336#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1836] with [hL, hnP] using [ha, hP, hH]
  · exact hB.static
  all_goals try first
    | (intro fr st r' m' h10 hacc
       have hn := AffErr.of_eq hret1_16 e8 (by assumption)
       refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
         hacc
       unfold Room at hr ⊢
       unfold cT7 at hr
       rw [show (16#64 : Word).toNat = 16 from rfl]
       omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 1336#64) rfl
    have hD := hN.done (V.sp + 1352#64) e16
    subst hq
    simp only [show (16#64 : Word).toNat = 16 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a16 : alignSize 16 = 16 := by decide
    have hq8 : (m1.getMem (V.sp + 1336#64) + 8#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 8 :=
      toNat_add_ofNat (by omega)
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  have hne : m1.getMem (V.sp + 1336#64) ≠ m1.getMem (V.sp + 1336#64) + 8#64 := fun h => by
    have := congrArg BitVec.toNat h; omega
  have hf2 : FrameW (fun a => ((m1.getMem (V.sp + 1336#64)).toNat ≤ a.toNat ∧
      a.toNat < (m1.getMem (V.sp + 1336#64)).toNat + alignSize 16) ∨ FW V 0x538 0x550 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat))
      (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64))) m2 :=
    FrameW.trans (((FrameW.refl _ _).setMem (.inl ⟨by omega, by omega⟩)).setMem (.inl ⟨by omega, by omega⟩))
      hret2_14 fun a ha => by rcases ha with h | h; exact .inr (.inr h); exact h.elim
  obtain ⟨hB', hK⟩ := T13.alloc_base hO hB hret1_14 hD hf2 hret2_15
    (hret2_18.trans (by simp only [MachineState.code_setMem, hret1_17])) (Tactic.rf_get_x2 ..)
  have hbs : ∀ b ∈ bF ++ bv, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hst : ¬ StackW V.env V.sp (fun _ => False) (m1.getMem (V.sp + 1336#64)) := by
    rintro (⟨h1, -⟩ | h); omega; exact h
  have hst8 : ¬ StackW V.env V.sp (fun _ => False) (m1.getMem (V.sp + 1336#64) + 8#64) := by
    rintro (⟨h1, -⟩ | h); omega; exact h
  refine k _ _ _ _ ⟨m1.getMem (V.sp + 1336#64), hB', hE.keep hK (.inr ⟨le_refl _, by decide⟩) hbs,
    ⟨⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x19 ..).trans h19,
      (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x25 ..).trans h25, (Tactic.rf_get_x27 ..).trans h27,
      (Tactic.rf_get_x26 ..).trans h26⟩, Tactic.rf_get_x20 .., ?_, ?_⟩
    (by rw [Tactic.rf_get_x10, h19, hx]) (by rw [Tactic.rf_get_x11, h19, hx])
  · rw [hret2_14 _ hst, MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq, h18]
  · rw [hret2_14 _ hst8, MachineState.getMem_setMem_eq]

/-! ## A one-term buffer -/

/-- **A term `(ms, e)` at `Q`**, its monomial's buffer at `q1` holding exactly `ms` (nonempty). -/
theorem termAtH_of {M : MachineState} {Q q1 : Word} {ms : List Nat} {e : LeanVM.Parameters.E} (hn : ms.length ≠ 0)
    (hq : q1.toNat + 8 * ms.length < 2 ^ 64) (t0 : M.getMem Q = BitVec.ofNat 64 ms.length)
    (t8 : M.getMem (Q + 8#64) = q1) (t16 : M.getMem (Q + 16#64) = BitVec.ofNat 64 ms.length)
    (t24 : M.getMem (Q + 24#64) = (limbs e).1) (t32 : M.getMem (Q + 32#64) = (limbs e).2)
    (he : ∀ k (h : k < ms.length),
      ms[k] < 2 ^ 64 ∧ M.getMem (q1 + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ms[k]) :
    TermAtH M Q (ms, e) [⟨q1.toNat, alignSize (8 * ms.length)⟩] := by
  refine ⟨?_, ?_⟩
  · have hu := Layout.usizeVecAtH_of (a := Q) hn hq t0 t8 t16 he
    simpa [GenF.Layouts.VecUsizeE.f0] using hu
  · simp only [EAtH, GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c0, GenF.Layouts.E.c1]
    exact ⟨by simpa using t24, by simpa [BitVec.add_assoc] using t32⟩

/-- **An inlined allocation of a one-term buffer** (40 bytes, its result in the slot `sp + 0x538`), then its term
`(ms, e)` stored in it, the monomial's buffer at `q1` a block of `Base`: `Base` at `D + alignSize 40` with the
buffer added, `KpO` for the blocks in use before, the buffer as a `TermBufH` owning both blocks. -/
theorem allocTerm (hO : Ok V L need) {D s1 : Nat} {B : List Hole} {q1 : Word} {ms : List Nat}
    {e : LeanVM.Parameters.E} {r r' : Reg → Word} {M m1 M' : MachineState} {g g' : LHeap} {lv : List Hole}
    {q : Nat} {v : Word} (hs1 : alignSize (8 * ms.length) = s1)
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (B ++ [⟨q1.toNat, s1⟩]) r M g lv) (hn : ms.length ≠ 0)
    (hms : ∀ k (h : k < ms.length),
      ms[k] < 2 ^ 64 ∧ M.getMem (q1 + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ms[k])
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1336#64 ∨ a = V.sp + 1336#64 + 8 ∨
      a = V.sp + 1336#64 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 40 8 q g' (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize 40) ∨ FW V 0x538 0x550 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64 v) M')
    (hst : V.env.Static M') (hcd : M'.code = M.code) (h2 : r' .x2 = V.sp) {Q : Word} (hQ : Q.toNat = q)
    (t0 : M'.getMem Q = BitVec.ofNat 64 ms.length) (t8 : M'.getMem (Q + 8#64) = q1)
    (t16 : M'.getMem (Q + 16#64) = BitVec.ofNat 64 ms.length)
    (t24 : M'.getMem (Q + 24#64) = (limbs e).1) (t32 : M'.getMem (Q + 32#64) = (limbs e).2) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 40) (B ++ [⟨q1.toNat, s1⟩] ++ [⟨Q.toNat, alignSize 40⟩])
      r' M' g' (⟨q, alignSize 40⟩ :: lv) ∧ KpO V lv 0x538 24 M M' ∧
      TermBufH M' Q ⟨[(ms, e)]⟩ [⟨Q.toNat, alignSize 40⟩, ⟨q1.toNat, s1⟩] ∧ Q.toNat + 40 ≤ 0x78000000 := by
  subst hQ hs1
  obtain ⟨hB', hK⟩ := T13.alloc_base hO hB hf1 hD hf2 hst hcd h2
  have I := imgFacts hO.fx.hae
  unfold ImgFacts at I
  have hlo := hD.lo
  have hhi := hD.hi
  have a40 : alignSize 40 = 40 := by decide
  have hbl1 : (⟨q1.toNat, alignSize (8 * ms.length)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  have hq1 := blk_heap hO hB.heap.1 hbl1
  have hal := le_alignSize' (8 * ms.length)
  simp only at hq1
  refine ⟨hB', hK, ⟨(ms, e), _, _, rfl, rfl, rfl, rfl, termAtH_of hn (by omega) t0 t8 t16 t24 t32 fun j hj => ?_⟩,
    by omega⟩
  refine ⟨(hms j hj).1, (hK.2 _ hbl1 _ ?_).trans (hms j hj).2⟩
  rw [toNat_add_ofNat (by omega)]
  simp only [Hole.Mem, Hole.stop]
  omega

/-! ## Side 0's address as an inlined `Form::term` (cells 0 to 7) -/

/-- **Side 0's address's terms' buffer built** (label 939): in `a0`, owning `ba`, at `D + cT7`. -/
def TB (V : Ent) (D c : Nat) (bF bv : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  ∃ ba, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + cT7) (bF ++ (bv ++ ba)) r M g lv ∧ EK V c bF bv M ∧ RK V c r ∧
    TermBufH M (r .x10) (keccakAddressRust c) ba ∧ (r .x10).toNat + 40 ≤ 0x78000000

/-- **`TB` from a run past the terms' allocation**: the monomial `[FP, m]` in the block at `q1`, the term
`([FP, m], e)` stored in the new block, its address in `a0`. -/
theorem finT (hO : Ok V L need) {D c m : Nat} {e : LeanVM.Parameters.E} {e0 e1 : Word}
    (hA : keccakAddressRust c = ⟨[([1, m], e)]⟩) (hle : limbs e = (e0, e1)) (hm : m < 2 ^ 64)
    {bF bv : List Hole} {q1 : Word} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16) (bF ++ bv ++ [⟨q1.toNat, alignSize 16⟩]) r M g lv)
    (hE : EK V c bF bv M) (hm0 : M.getMem q1 = 1#64) (hm8 : M.getMem (q1 + 8#64) = BitVec.ofNat 64 m)
    {m1 M' : MachineState} {q : Nat} {g' : LHeap} {v : Word}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1336#64 ∨ a = V.sp + 1336#64 + 8 ∨
      a = V.sp + 1336#64 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + (D + alignSize 16)) 40 8 q g' (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize 40) ∨ FW V 0x538 0x550 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64 v) M')
    (hst : V.env.Static M') (hcd : M'.code = M.code) {Q : Word} (hQ : Q.toNat = q)
    (t0 : M'.getMem Q = 2#64) (t8 : M'.getMem (Q + 8#64) = q1) (t16 : M'.getMem (Q + 16#64) = 2#64)
    (t24 : M'.getMem (Q + 24#64) = e0) (t32 : M'.getMem (Q + 32#64) = e1)
    {r1 : Reg → Word} (hR : RK V c r1) (h2 : r1 .x2 = V.sp) (h10 : r1 .x10 = Q) :
    TB V D c bF bv r1 M' g' (⟨q, alignSize 40⟩ :: lv) := by
  subst hQ
  have hms : ∀ k (h : k < [1, m].length),
      [1, m][k] < 2 ^ 64 ∧ M.getMem (q1 + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 [1, m][k] := by
    intro k hk
    rcases (show k = 0 ∨ k = 1 by simp at hk; omega) with rfl | rfl
    · exact ⟨by simp, by simpa using hm0⟩
    · exact ⟨by simpa using hm, by simpa using hm8⟩
  obtain ⟨hB', hK, hTB, h40⟩ := allocTerm hO (B := bF ++ bv) (ms := [1, m]) (e := e) (s1 := alignSize 16) rfl
    hB (by simp) hms hf1 hD
    hf2 hst hcd h2 rfl (by simpa using t0) t8 (by simpa using t16) (by rw [hle]; exact t24) (by rw [hle]; exact t32)
  have hbs : ∀ b ∈ bF ++ bv, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
  have e : D + alignSize 16 + alignSize 40 = D + cT7 := by unfold cT7; omega
  refine ⟨[⟨Q.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 16⟩], e ▸ base_perm hB' ?_,
    hE.keep hK (.inr ⟨le_refl _, by decide⟩) hbs, hR, by rw [h10, hA]; exact hTB, by rw [h10]; exact h40⟩
  exact List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega

/-- `prod(FP, O_M[c], 0)` for `c < 4`. -/
theorem addr0 {c : Nat} (hc : c < 4) :
    keccakAddressRust c = ⟨[([1, KeccakCol.oM.getD c 0], gpowRust (BitVec.ofNat 64 0))]⟩ := by
  interval_cases c <;> rfl

/-- `prod(FP, O_TAIL, c - 4)` for `4 ≤ c < 8`. -/
theorem addr1 {c : Nat} (h4 : 4 ≤ c) (h8 : c < 8) :
    keccakAddressRust c = ⟨[([1, 6], gpowRust (BitVec.ofNat 64 (c - 4)))]⟩ := by
  unfold keccakAddressRust
  simp only [show ¬ c < 4 by omega, h8, ↓reduceIte]
  rfl

set_option rv_sym.heap true in
/-- **Labels 441 to 460** (`c < 4`): the terms' 40 bytes allocated (halting on `Err`, the part's stop), the term
`([FP, O_M[c]], ONE)` stored in it, to `TB` at label 939. -/
theorem seg0b (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cT7)) (hc4 : c < 4) {bF bv : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : MB V D c bF bv (KeccakCol.oM.getD c 0) r M g lv)
    (k : ∀ r M g lv, TB V D c bF bv r M g lv → At V 1878 r M) : At V 882 r M := by
  obtain ⟨q1, hB, hE, hR, h20, hm0, hm8⟩ := hC
  have hR0 := hR
  obtain ⟨hAlc, h18, h19, h24, h25, h27, h26⟩ := hR
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 0x538 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1344#64).toNat = (V.sp + 1336#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1352#64).toNat = (V.sp + 1336#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1878] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try first
    | (intro fr st r' m' h10 hacc
       have hn := AffErr.of_eq hret1_16 e8 (by assumption)
       refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
         hacc
       unfold Room at hr ⊢
       unfold cT7 at hr
       rw [show (40#64 : Word).toNat = 40 from rfl]
       omega)
  all_goals (
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 1336#64) rfl
    have hD := hN.done (V.sp + 1352#64) e16
    subst hq
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a40 : alignSize 40 = 40 := by decide
    have x8 : (m1.getMem (V.sp + 1336#64) + 8#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 8 :=
      toNat_add_ofNat (by omega)
    have x16 : (m1.getMem (V.sp + 1336#64) + 16#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 16 :=
      toNat_add_ofNat (by omega)
    have x24 : (m1.getMem (V.sp + 1336#64) + 24#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 24 :=
      toNat_add_ofNat (by omega)
    have x32 : (m1.getMem (V.sp + 1336#64) + 32#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 32 :=
      toNat_add_ofNat (by omega))
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  have hA0 : m1.getMem (V.sp + 1336#64) + 32#64 ≠ 2684362760#64 := Tactic.ne_of_toNat (by rw [x32, eA]; omega)
  rw [setMem_comm hA0]
  have hstA : V.env.Static (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64))) :=
    V.env.static_setMem hret1_15 (by rw [eA]; omega)
  have hf2 := FrameW.refl (fun a => ((m1.getMem (V.sp + 1336#64)).toNat ≤ a.toNat ∧
      a.toNat < (m1.getMem (V.sp + 1336#64)).toNat + alignSize 40) ∨ FW V 0x538 0x550 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64)))
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 32#64) (v := 0#64) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64)) (v := r .x24) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 8#64) (v := r .x20) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 16#64) (v := r .x24) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 24#64) (v := r .x18) (.inl ⟨by omega, by omega⟩)
  have hst := V.env.static_frameW hstA hf2 fun a ha => by
    rcases ha with h | h | h
    · omega
    · unfold FW at h; omega
    · omega
  refine k _ _ _ _ (finT hO (addr0 hc4) T13.limbs_gpow0 (by interval_cases c <;> decide) hB hE hm0 hm8 hret1_14 hD
    hf2 hst (by simp only [MachineState.code_setMem, hret1_17]) rfl ?_ ?_ ?_ ?_ ?_
    ⟨⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x19 ..).trans h19,
      (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x25 ..).trans h25, (Tactic.rf_get_x27 ..).trans h27,
      (Tactic.rf_get_x26 ..).trans h26⟩ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..))
  all_goals simp (disch := (apply Tactic.ne_of_toNat; (try simp only [x8, x16, x24, x32]); omega))
    only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, h18, h20, h24]

set_option rv_sym.heap true in
/-- **Labels 918 to 938** (`4 ≤ c < 8`): the terms' 40 bytes allocated (halting on `Err`, the part's stop), the
term `([FP, O_TAIL], GEN^(c - 4))` stored in it, to `TB` at label 939. -/
theorem seg1b (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cT7)) (h4 : 4 ≤ c) (h8 : c < 8)
    {bF bv : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : MB V D c bF bv 6 r M g lv) (h10 : r .x10 = (ePow (2#64, 0#64) (BitVec.ofNat 64 (c - 4))).1)
    (h11 : r .x11 = (ePow (2#64, 0#64) (BitVec.ofNat 64 (c - 4))).2)
    (k : ∀ r M g lv, TB V D c bF bv r M g lv → At V 1878 r M) : At V 1836 r M := by
  obtain ⟨q1, hB, hE, hR, h20, hm0, hm8⟩ := hC
  have hR0 := hR
  obtain ⟨hAlc, h18, h19, h24, h25, h27, h26⟩ := hR
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 0x538 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1344#64).toNat = (V.sp + 1336#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1352#64).toNat = (V.sp + 1336#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1878] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try first
    | (intro fr st r' m' h10 hacc
       have hn := AffErr.of_eq hret1_16 e8 (by assumption)
       refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
         hacc
       unfold Room at hr ⊢
       unfold cT7 at hr
       rw [show (40#64 : Word).toNat = 40 from rfl]
       omega)
  all_goals (
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 1336#64) rfl
    have hD := hN.done (V.sp + 1352#64) e16
    subst hq
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a40 : alignSize 40 = 40 := by decide
    have x8 : (m1.getMem (V.sp + 1336#64) + 8#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 8 :=
      toNat_add_ofNat (by omega)
    have x16 : (m1.getMem (V.sp + 1336#64) + 16#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 16 :=
      toNat_add_ofNat (by omega)
    have x24 : (m1.getMem (V.sp + 1336#64) + 24#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 24 :=
      toNat_add_ofNat (by omega)
    have x32 : (m1.getMem (V.sp + 1336#64) + 32#64).toNat = (m1.getMem (V.sp + 1336#64)).toNat + 32 :=
      toNat_add_ofNat (by omega))
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  have hA0 : m1.getMem (V.sp + 1336#64) + 32#64 ≠ 2684362760#64 := Tactic.ne_of_toNat (by rw [x32, eA]; omega)
  rw [setMem_comm hA0]
  have hstA : V.env.Static (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64))) :=
    V.env.static_setMem hret1_15 (by rw [eA]; omega)
  have hf2 := FrameW.refl (fun a => ((m1.getMem (V.sp + 1336#64)).toNat ≤ a.toNat ∧
      a.toNat < (m1.getMem (V.sp + 1336#64)).toNat + alignSize 40) ∨ FW V 0x538 0x550 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64)))
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 32#64) (v := r .x11) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64)) (v := r .x24) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 8#64) (v := r .x20) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 16#64) (v := r .x24) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 24#64) (v := r .x10) (.inl ⟨by omega, by omega⟩)
  have hst := V.env.static_frameW hstA hf2 fun a ha => by
    rcases ha with h | h | h
    · omega
    · unfold FW at h; omega
    · omega
  refine k _ _ _ _ (finT hO (addr1 h4 h8)
    (show limbs _ = ((ePow (2#64, 0#64) (BitVec.ofNat 64 (c - 4))).1, (ePow (2#64, 0#64) (BitVec.ofNat 64 (c - 4))).2)
      by rw [limbs_gpowRust]; rfl) (by decide) hB hE hm0 hm8 hret1_14 hD
    hf2 hst (by simp only [MachineState.code_setMem, hret1_17]) rfl ?_ ?_ ?_ ?_ ?_
    ⟨⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x19 ..).trans h19,
      (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x25 ..).trans h25, (Tactic.rf_get_x27 ..).trans h27,
      (Tactic.rf_get_x26 ..).trans h26⟩ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..))
  all_goals simp (disch := (apply Tactic.ne_of_toNat; (try simp only [x8, x16, x24, x32]); omega))
    only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, h20, h24, h10, h11]

/-! ## The address's header, `prod` (cells 8 to 12), the dispatch -/

/-- **Stores into the frame slots `[o, o + n)`** keep the other slots and every block in use. -/
theorem kpO_fw (hO : Ok V L need) {lv : List Hole} {o n : Nat} {M M' : MachineState} {g : LHeap}
    (hA : AllocAt V.env.alloc M g lv) (hf : FrameW (FW V o (o + n)) M M') :
    KpO V lv o n M M' :=
  ⟨fun o' h1 h2 => fw_out hO hf h1 (by omega),
    fun b hb a ha => hf a (fw_blk hO hA hb a (by simp only [Hole.Mem, Hole.stop] at ha; omega))⟩

/-- **A terms' buffer is kept** where its blocks, in use, are. -/
theorem termBuf_keep {lv : List Hole} {o n : Nat} {Ms M : MachineState} (hK : KpO V lv o n Ms M) {p : Word}
    {f : Form} {bs : List Hole} (h : TermBufH Ms p f bs) (hp : p.toNat + 40 < 2 ^ 64) (hbs : ∀ b ∈ bs, b ∈ lv) :
    TermBufH M p f bs := by
  obtain ⟨t, b, bt, ht, rfl, hba, hbz, hT⟩ := h
  have a40 : alignSize 40 = 40 := by decide
  refine ⟨t, b, bt, ht, rfl, hba, hbz, termAtH_congr hT hp (fun y h1 h2 => hK.2 b (hbs b (by simp)) y ?_)
    fun y ⟨x, hx, hm⟩ => hK.2 x (hbs x (by simp [hx])) y hm⟩
  simp only [Hole.Mem, Hole.stop]; omega

/-- A frame word after the header's stores. -/
macro "t7_mem" : tactic =>
  `(tactic| simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc, BitVec.reduceAdd,
    getMem_sl_ne, MachineState.getMem_setMem_eq])

/-- **`CA0` from the state at its label**: everything but the address kept from `EK` and `RK`. -/
theorem ca0_of {D c : Nat} {bF bv ba : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ (bv ++ ba)) r M g lv)
    (hE : EK V c bF bv M) (hR : RK V c r) (hA : FormAtH M (sl V.sp 0xc0) (keccakAddressRust c) ba) :
    V.on CA0 D c r M g lv := by
  obtain ⟨hc, hF, hSS, hLT, hV, hT⟩ := hE
  obtain ⟨hAlc, h18, h19, h24, h25, h27, h26⟩ := hR
  exact ⟨bv, ba, ⟨by decide, hc, bF, hB, hAlc, h18, h19, hF, hSS, hLT, fun t h1 h2 => by
    obtain rfl : t = 1 := by omega
    exact hT⟩, ⟨hAlc, h18, h24, h25, h27⟩, h26, hV, hA⟩

/-- **Labels 939 to 942**: the address's header `(1, buf, 1)` at `sp + 0xc0`, to `CA0`. -/
theorem segH (hO : Ok V L need) {D c : Nat} {bF bv : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hC : TB V D c bF bv r M g lv) (k : From V (V.on CA0 (D + cT7) c) 1910) : At V 1878 r M := by
  obtain ⟨ba, hB, hE, hR, hT, h40⟩ := hC
  have hR0 := hR
  obtain ⟨hAlc, h18, h19, h24, h25, h27, h26⟩ := hR
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1910]
  have hf : FrameW (FW V 0xc0 0xd8) M _ := FrameW.refl _ _
    |>.setMem (a := V.sp + 192#64) (v := r .x18) (fw_sl hO (by decide) (by decide) (by decide))
    |>.setMem (a := V.sp + 200#64) (v := r .x10) (fw_sl hO (by decide) (by decide) (by decide))
    |>.setMem (a := V.sp + 208#64) (v := r .x18) (fw_sl hO (by decide) (by decide) (by decide))
  have hK := kpO_fw hO (o := 0xc0) (n := 24) hB.heap.1 hf
  have hl : ∀ b ∈ bF ++ (bv ++ ba), b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hE' := hE.keep hK (.inl ⟨le_refl _, by decide⟩) fun b hb => hl b (by
    rcases List.mem_append.1 hb with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h))
  have hT' := termBuf_keep hK hT (by omega) fun b hb => hl b (by simp [hb])
  refine k _ _ g lv (ca0_of ?_ hE' ?_ (T14.formAtH_of_termBuf hT' (by omega) ?_ ?_ ?_))
  · exact base_keep hO hB hf (by decide) (by decide) (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
  · exact ⟨⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18,
      (Tactic.rf_get_x19 ..).trans h19, (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x25 ..).trans h25,
      (Tactic.rf_get_x27 ..).trans h27, (Tactic.rf_get_x26 ..).trans h26⟩
  · t7_mem; exact h18
  · t7_mem
  · t7_mem; exact h18

/-- **Labels 943 to 954** (`c ≥ 8`): `prod(FP, O_B8, 0)` or `prod(FP, O_CAP, c - 9)` into `sp + 0xc0`, to `CA0`. -/
theorem tailP (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cT7)) {bF bv : List Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bv) r M g lv) (hE : EK V c bF bv M)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hR : RK V c r1) (h10 : r1 .x10 = sl V.sp 0xc0)
    (hA : prodRust (r1 .x11).toNat (r1 .x12).toNat (r1 .x13).toNat = keccakAddressRust c) {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[1909]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx) (k : From V (V.on CA0 (D + cT7) c) 1910) : At V 1909 r1 M := by
  have hl : ∀ b ∈ bF ++ bv, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine prod_call hO (P := D + cT7) (Nat.add_le_add_left (by unfold cT7 prodP; decide) D) hS { hB with hsp := h2 }
    hi hc (o := 0xc0) (by decide) (by decide) (by decide) h10 fun r' M' g' lv' bc hB' hF' habi hK =>
      k r' M' g' lv' (ca0_of ?_ (hE.keep hK (.inl ⟨le_refl _, by decide⟩) hl) (hR.abi habi) (hA ▸ hF'))
  rw [← List.append_assoc]; exact hB'

/-- The exponent `c - 9` of `prod(FP, O_CAP, c - 9)`. -/
theorem sub9 {c : Nat} (h9 : 9 ≤ c) (hc : c < keccakCellsRust) :
    BitVec.ofNat 64 c + 18446744073709551607#64 = BitVec.ofNat 64 (c - 9) := by
  simp only [keccakCellsRust] at hc
  interval_cases c <;> rfl

/-- A comparison of small words is one of numbers. -/
theorem wlt {a n : Nat} (ha : a < 2 ^ 64) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 a < BitVec.ofNat 64 n ↔ a < n := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hn]

/-- A comparison of small words is one of numbers. -/
theorem wle {a n : Nat} (ha : a < 2 ^ 64) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 a ≤ BitVec.ofNat 64 n ↔ a ≤ n := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hn]

set_option hygiene false in
/-- `RK` of a mid-run register file whose loop registers are the cut's. -/
macro "t7_rk" : tactic =>
  `(tactic| exact ⟨⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18,
    (Tactic.rf_get_x19 ..).trans h19, (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x25 ..).trans h25,
    (Tactic.rf_get_x27 ..).trans h27, (Tactic.rf_get_x26 ..).trans h26⟩)

/-- **T7** (labels 410 to 460, 895 to 954): side 0's address `keccakAddressRust c` at `sp + 0xc0`. -/
theorem gT7 : GT7 := by
  intro V L need hO D c hS k r M g lv hC
  obtain ⟨bv, ⟨-, hcl, bF, hB, hAlc, h18, h19, hF, hSS, hLT, hT⟩, ⟨-, -, h24, h25, h27⟩, h26, hV⟩ := hC
  have hE : EK V c bF bv M := ⟨hcl, hF, hSS, hLT, hV, hT 1 (by decide) (by decide)⟩
  have hc13 : c < 13 := hcl
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hO.fr; omega)
  have h28 : M.getMem (V.sp + 40#64) = 0#64 := hSS.2.2.1
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [824, 846, 1792, 1909]
  · rw [h19, h25] at hc_3 hc
    have h9 : 9 ≤ c := by
      have := (wle (by decide) (by omega)).1 hc_3
      have : c ≠ 8 := fun h => hc (by rw [h])
      omega
    refine tailP hO hS hB hE (Tactic.rf_get_x2 ..) (by t7_rk) (Tactic.rf_get_x10 ..) ?_ (by body_at)
      (callee_site hL.prod hL.s54 (Tactic.rf_get_x1 ..)) k
    rw [Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13, h19, sub9 h9 hcl,
      show (BitVec.ofNat 64 (c - 9)).toNat = c - 9 from by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)]
    unfold keccakAddressRust
    simp only [show ¬ c < 4 by omega, show ¬ c < 8 by omega, show c ≠ 8 by omega, ↓reduceIte]
    rfl
  · rw [h19, h25] at hc
    obtain rfl : c = 8 := (ofNat_eq (by omega) (by decide)).1 hc
    exact tailP hO hS hB hE (Tactic.rf_get_x2 ..) (by t7_rk) (Tactic.rf_get_x10 ..) rfl (by body_at)
      (callee_site hL.prod hL.s54 (Tactic.rf_get_x1 ..)) k
  · rw [h19, h25] at hc
    rw [h19] at hc_2
    have h4 := (wle (by decide) (by omega)).1 hc_2
    have h8 := (wlt (by omega) (by decide)).1 hc
    exact seg1 hO hS { hB with hsp := Tactic.rf_get_x2 .. } hE (by t7_rk) h4 fun r M g lv hC h10 h11 =>
      seg1b hO hS h4 h8 hC h10 h11 fun r M g lv hC => segH hO hC k
  all_goals try (rw [h19] at hc; have hc4 := (wlt (by omega) (by decide)).1 hc)
  · rw [h19]; exact hWs.data (om_mem hO hc4)
  · rw [h19]; exact (hWs.data_ok _ (om_mem hO hc4)).2
  · exact seg0 hO hS { hB with hsp := Tactic.rf_get_x2 .. } hE (by t7_rk)
      (by rw [Tactic.rf_get_x21, h19]; exact getMem_data (om_mem hO hc4) hB.static) hc4
      fun r M g lv hC => seg0b hO hS hc4 hC fun r M g lv hC => segH hO hC k
  · exact absurd h28 hc

end T7

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.T7.gT7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Layout.Tables.T7.gT7
