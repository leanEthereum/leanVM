/-
  Rv64mcFaithful.ProofF.Layout.Tables.T12

  **T12 of `tables`** (`GT12`, labels 410 and 599 to 680): side 1 past cell 0. The dispatch (labels 410 to 415) sets
  the flag (`OUT_TWO` for cell 1, `OUT_ALL` past it); then the address `prod(FP, O_OUT, c)` is built inline up to
  its terms' buffer (its monomial `[FP, O_OUT]` in 16 bytes, `E::pow(GEN, c)`, its one-term buffer of 40 bytes, both
  through the inlined `GlobalAlloc::alloc`, `halt` on `Err`, the part's stop), left without a header; then
  `col(count, 0)` is built inline (its monomial `[count]` in 8 bytes, its one-term buffer of 40 bytes) with its header
  at `sp + 0xf0`, to `CM0`.

  ## Main definitions

  * `T12.EK`, `T12.RK`: what every state keeps
  * `T12.A`, `T12.B`, `T12.C`, `T12.E`: the states after `E::pow`, the address's buffer, `col`'s monomial and its
    buffer

  ## Main results

  * in `T12`: `segA`, `segB`, `segC`, `segD`, `segH`
  * `T12.gT12`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T7

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

namespace T12

open T7 (allocTerm kpO_fw termBuf_keep)

/-- **What every state of T12 keeps from its cut**: the cell's `Flushes`, side 1's slots, the lane tables, the
`values`. -/
def EK (V : Ent) (c : Nat) (bF bv : List Hole) (M : MachineState) : Prop :=
  c < keccakCellsRust ∧ FlushesAtH M (sl V.sp 0x4c0) (kfCell 1 c) bF ∧ SideSlots V.sp M 1 ∧ LaneTabs V.sp M ∧
    Vals V.sp M 1 c bv

/-- **The registers T12 keeps**: the allocator's, `s2 = 1`, `s3 = c`, the flag in `s4`, the count in `s10`. -/
def RK (c : Nat) (r : Reg → Word) : Prop :=
  Alc r ∧ r .x18 = 1#64 ∧ r .x19 = BitVec.ofNat 64 c ∧ r .x20 = BitVec.ofNat 64 (kFlag c) ∧
    r .x26 = BitVec.ofNat 64 (kCount 1 c)

/-- **After the address's monomial and `E::pow(GEN, c)`** (label 622): the monomial `[FP, O_OUT]` in its block at
`s5`, the power in `a0`, `a1`. -/
def A (V : Ent) (D c : Nat) (bF bv : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  ∃ q : Word, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16) (bF ++ bv ++ [⟨q.toNat, alignSize 16⟩]) r M g
    lv ∧ EK V c bF bv M ∧ RK c r ∧ r .x21 = q ∧ M.getMem q = 1#64 ∧ M.getMem (q + 8#64) = 9#64 ∧
    r .x10 = (ePow (2#64, 0#64) (BitVec.ofNat 64 c)).1 ∧ r .x11 = (ePow (2#64, 0#64) (BitVec.ofNat 64 c)).2

/-- **The address's terms' buffer built** (label 644), in `s6`. -/
def B (V : Ent) (D c : Nat) (bF bv : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  ∃ ba, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16 + alignSize 40) (bF ++ bv ++ ba) r M g lv ∧
    EK V c bF bv M ∧ RK c r ∧ TermBufH M (r .x22) (kAddr 1 c) ba ∧ (r .x22).toNat + 40 ≤ 0x78000000

/-- **`col(count, 0)`'s monomial `[count]`** (label 659) in its block at `s5`. -/
def C (V : Ent) (D c : Nat) (bF bv : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  ∃ (ba : List Hole) (q : Word), Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16 + alignSize 40 + alignSize 8)
      (bF ++ bv ++ ba ++ [⟨q.toNat, alignSize 8⟩]) r M g lv ∧
    EK V c bF bv M ∧ RK c r ∧ TermBufH M (r .x22) (kAddr 1 c) ba ∧ (r .x22).toNat + 40 ≤ 0x78000000 ∧
    r .x21 = q ∧ M.getMem q = BitVec.ofNat 64 (kCount 1 c)

/-- **`col(count, 0)`'s terms' buffer built** (label 678), in `a0`, at `D + cT12`. -/
def E (V : Ent) (D c : Nat) (bF bv : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  ∃ ba bc, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + cT12) (bF ++ (bv ++ ba ++ bc)) r M g lv ∧
    EK V c bF bv M ∧ RK c r ∧ TermBufH M (r .x22) (kAddr 1 c) ba ∧ (r .x22).toNat + 40 ≤ 0x78000000 ∧
    TermBufH M (r .x10) (colRust (kCount 1 c) 0) bc ∧ (r .x10).toNat + 40 ≤ 0x78000000

variable {V : Ent} {L : Link} {need : Nat}

/-- **`EK` kept** by a run that keeps the frame slots outside `[o, o + 24)` and the cell's blocks. -/
theorem EK.keep {c : Nat} {bF bv lk : List Hole} {o : Nat} {Ms M : MachineState} (h : EK V c bF bv Ms)
    (hK : KpO V lk o 24 Ms M) (ho : (0xc0 ≤ o ∧ o + 24 ≤ 0x120) ∨ (0x538 ≤ o ∧ o + 24 ≤ 0x568))
    (hbs : ∀ b ∈ bF ++ bv, b ∈ lk) : EK V c bF bv M := by
  obtain ⟨hc, hF, ⟨a1, a2, a3, a4, a5, a6, a7⟩, hLT, ⟨b0, b1, h0, h1, rfl⟩⟩ := h
  have k : ∀ o', o' < 0x600 → (o' < o ∨ o + 24 ≤ o') → M.getMem (sl V.sp o') = Ms.getMem (sl V.sp o') := hK.1
  exact ⟨hc, hK.flushes (by decide) (by omega) hF fun x hx => hbs x (by simp [hx]),
    ⟨(k _ (by decide) (by omega)).trans a1, (k _ (by decide) (by omega)).trans a2,
      (k _ (by decide) (by omega)).trans a3, (k _ (by decide) (by omega)).trans a4,
      (k _ (by decide) (by omega)).trans a5, (k _ (by decide) (by omega)).trans a6,
      optU_keep (k _ (by decide) (by omega)) (by rw [sl_add8]; exact k _ (by decide) (by omega)) a7⟩,
    laneTabs_keep (fun o' h1 h2 => k o' (by omega) (by omega)) hLT,
    ⟨b0, b1, hK.form (by decide) (by omega) h0 fun x hx => hbs x (by simp [hx]),
      hK.form (by decide) (by omega) h1 fun x hx => hbs x (by simp [hx]), rfl⟩⟩

set_option hygiene false in
/-- `RK` of a mid-run register file whose registers are the cut's. -/
macro "t12_rk" : tactic =>
  `(tactic| exact ⟨⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18,
    (Tactic.rf_get_x19 ..).trans h19, (Tactic.rf_get_x20 ..).trans h20, (Tactic.rf_get_x26 ..).trans h26⟩)

set_option rv_sym.heap true in
/-- **Labels 600 to 621**: the address's monomial's 16 bytes allocated (halting on `Err`, the part's stop),
`[FP, O_OUT]` stored in it, `E::pow(GEN, c)`, to `A`. -/
theorem segA (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cT12)) {bF bv : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bv) r M g lv) (hE : EK V c bF bv M) (hR : RK c r)
    (k : ∀ r M g lv, A V D c bF bv r M g lv → At V 1244 r M) : At V 1200 r M := by
  obtain ⟨hAlc, h18, h19, h20, h26⟩ := hR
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
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 0x538 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1344#64).toNat = (V.sp + 1336#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1352#64).toNat = (V.sp + 1336#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1244] with [hL, hnP] using [ha, hP, hH]
  · exact hB.static
  all_goals try first
    | (intro fr st r' m' h10 hacc
       have hn := AffErr.of_eq hret1_16 e8 (by assumption)
       refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
         hacc
       unfold Room at hr ⊢
       unfold cT12 at hr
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
  refine k _ _ _ _ ⟨m1.getMem (V.sp + 1336#64), hB', hE.keep hK (.inr ⟨le_refl _, by decide⟩) hbs, by t12_rk,
    Tactic.rf_get_x21 .., ?_, ?_, by rw [Tactic.rf_get_x10, h19], by rw [Tactic.rf_get_x11, h19]⟩
  · rw [hret2_14 _ hst, MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq, h18]
  · rw [hret2_14 _ hst8, MachineState.getMem_setMem_eq]

set_option hygiene false in
/-- A word of a one-term buffer after its stores (the address's). -/
macro "t12_wB" : tactic =>
  `(tactic| (simp (disch := (apply Tactic.ne_of_toNat; (try simp only [x8, x16, x24, x32]); omega)) only
    [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, h10, h11, h21, limbs_gpowRust]) <;>
    (try first | rfl | decide))

set_option hygiene false in
/-- A word of a one-term buffer after its stores (`col`'s). -/
macro "t12_wD" : tactic =>
  `(tactic| (simp (disch := (apply Tactic.ne_of_toNat; (try simp only [x8, x16, x24, x32]); omega)) only
    [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, h18, h21, T13.limbs_gpow0]) <;>
    (try first | rfl | decide))

/-- `prod(FP, O_OUT, c)` past cell 0, a one-term `Form`. -/
theorem kAddr1 (c : Nat) : kAddr 1 c = ⟨[([1, 9], gpowRust (BitVec.ofNat 64 c))]⟩ := rfl

set_option rv_sym.heap true in
/-- **Labels 622 to 643**: the address's terms' 40 bytes allocated (halting on `Err`, the part's stop), the term
`([FP, O_OUT], GEN^c)` stored in it, to `B`. -/
theorem segB (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cT12)) {bF bv : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : A V D c bF bv r M g lv)
    (k : ∀ r M g lv, B V D c bF bv r M g lv → At V 1288 r M) : At V 1244 r M := by
  obtain ⟨q1, hB, hE, hR, h21, hm0, hm8, h10, h11⟩ := hC
  obtain ⟨hAlc, h18, h19, h20, h26⟩ := hR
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
  rv_symTH hp stop [1288] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try first
    | (intro fr st r' m' h10 hacc
       have hn := AffErr.of_eq hret1_16 e8 (by assumption)
       refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
         hacc
       unfold Room at hr ⊢
       unfold cT12 at hr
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
    have aS : 40 ≤ alignSize 40 := le_alignSize' 40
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
  have hstA : V.env.Static (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64))) :=
    V.env.static_setMem hret1_15 (by rw [eA]; omega)
  have hf2 := FrameW.refl (fun a => ((m1.getMem (V.sp + 1336#64)).toNat ≤ a.toNat ∧
      a.toNat < (m1.getMem (V.sp + 1336#64)).toNat + alignSize 40) ∨ FW V 0x538 0x550 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64)))
    |>.setMem (a := m1.getMem (V.sp + 1336#64)) (v := 2#64) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 8#64) (v := r .x21) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 16#64) (v := 2#64) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 24#64) (v := r .x10) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 32#64) (v := r .x11) (.inl ⟨by omega, by omega⟩)
  have hst := V.env.static_frameW hstA hf2 fun a ha => by
    rcases ha with h | h | h
    · omega
    · unfold FW at h; omega
    · omega
  have hms : ∀ k (h : k < [1, 9].length),
      [1, 9][k] < 2 ^ 64 ∧ M.getMem (q1 + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 [1, 9][k] := by
    intro k hk
    rcases (show k = 0 ∨ k = 1 by simp at hk; omega) with rfl | rfl
    · exact ⟨by simp, by simpa using hm0⟩
    · exact ⟨by simp, by simpa using hm8⟩
  obtain ⟨hB', hK, hTB, h40⟩ := allocTerm hO (B := bF ++ bv) (ms := [1, 9])
    (e := gpowRust (BitVec.ofNat 64 c)) (s1 := alignSize 16) rfl hB (by simp) hms hret1_14 hD hf2 hst
    (by simp only [MachineState.code_setMem, hret1_17]) (Tactic.rf_get_x2 ..) rfl
    (by t12_wB) (by t12_wB) (by t12_wB) (by t12_wB) (by t12_wB)
  have hbs : ∀ b ∈ bF ++ bv, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
  refine k _ _ _ _ ⟨[⟨(m1.getMem (V.sp + 1336#64)).toNat, alignSize 40⟩,
    ⟨q1.toNat, alignSize 16⟩], base_perm hB' ?_, hE.keep hK (.inr ⟨le_refl _, by decide⟩) hbs, by t12_rk,
    by rw [Tactic.rf_get_x22, kAddr1]; exact hTB, by rw [Tactic.rf_get_x22]; exact h40⟩
  exact List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega

set_option rv_sym.heap true in
/-- **Labels 644 to 658**: `col(count, 0)`'s monomial's 8 bytes allocated (halting on `Err`, the part's stop),
`[count]` stored in it, to `C`. -/
theorem segC (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cT12)) {bF bv : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : B V D c bF bv r M g lv)
    (k : ∀ r M g lv, C V D c bF bv r M g lv → At V 1318 r M) : At V 1288 r M := by
  obtain ⟨ba, hB, hE, hR, hT, h40⟩ := hC
  have hR0 := hR
  obtain ⟨hAlc, h18, h19, h20, h26⟩ := hR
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
  rv_symTH hp stop [1318] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try first
    | (intro fr st r' m' h10 hacc
       have hn := AffErr.of_eq hret1_16 e8 (by assumption)
       refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
         hacc
       unfold Room at hr ⊢
       unfold cT12 at hr
       rw [show (8#64 : Word).toNat = 8 from rfl]
       omega)
  all_goals (
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 1336#64) rfl
    have hD := hN.done (V.sp + 1352#64) e16
    subst hq
    simp only [show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have aS : 8 ≤ alignSize 8 := le_alignSize' 8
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
  have hstA : V.env.Static (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64))) :=
    V.env.static_setMem hret1_15 (by rw [eA]; omega)
  have hf2 := FrameW.refl (fun a => ((m1.getMem (V.sp + 1336#64)).toNat ≤ a.toNat ∧
      a.toNat < (m1.getMem (V.sp + 1336#64)).toNat + alignSize 8) ∨ FW V 0x538 0x550 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64)))
    |>.setMem (a := m1.getMem (V.sp + 1336#64)) (v := r .x26) (.inl ⟨by omega, by omega⟩)
  have hst := V.env.static_frameW hstA hf2 fun a ha => by
    rcases ha with h | h | h
    · omega
    · unfold FW at h; omega
    · omega
  obtain ⟨hB', hK⟩ := T13.alloc_base hO hB hret1_14 hD hf2 hst
    (by simp only [MachineState.code_setMem, hret1_17]) (Tactic.rf_get_x2 ..)
  have hl : ∀ b ∈ bF ++ bv ++ ba, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hT' := termBuf_keep hK hT (by omega) fun b hb => hl b (List.mem_append_right _ hb)
  refine k _ _ _ _ ⟨ba, m1.getMem (V.sp + 1336#64), hB',
    hE.keep hK (.inr ⟨le_refl _, by decide⟩) fun b hb => hl b (List.mem_append_left _ hb), by t12_rk,
    by rw [Tactic.rf_get_x22]; exact hT', by rw [Tactic.rf_get_x22]; exact h40, Tactic.rf_get_x21 .., ?_⟩
  rw [MachineState.getMem_setMem_eq, h26]

set_option rv_sym.heap true in
/-- **Labels 659 to 677**: `col(count, 0)`'s terms' 40 bytes allocated (halting on `Err`, the part's stop), the term
`([count], ONE)` stored in it, to `E`. -/
theorem segD (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cT12)) {bF bv : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : C V D c bF bv r M g lv)
    (k : ∀ r M g lv, E V D c bF bv r M g lv → At V 1356 r M) : At V 1318 r M := by
  obtain ⟨ba, q1, hB, hE, hR, hT, h40, h21, hm0⟩ := hC
  have hR0 := hR
  obtain ⟨hAlc, h18, h19, h20, h26⟩ := hR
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
  rv_symTH hp stop [1356] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try first
    | (intro fr st r' m' h10 hacc
       have hn := AffErr.of_eq hret1_16 e8 (by assumption)
       refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
         hacc
       unfold Room at hr ⊢
       unfold cT12 at hr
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
    have aS : 40 ≤ alignSize 40 := le_alignSize' 40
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
  have hstA : V.env.Static (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64))) :=
    V.env.static_setMem hret1_15 (by rw [eA]; omega)
  have hA0 : m1.getMem (V.sp + 1336#64) + 32#64 ≠ 2684362760#64 := Tactic.ne_of_toNat (by rw [x32, eA]; omega)
  rw [setMem_comm hA0]
  have hf2 := FrameW.refl (fun a => ((m1.getMem (V.sp + 1336#64)).toNat ≤ a.toNat ∧
      a.toNat < (m1.getMem (V.sp + 1336#64)).toNat + alignSize 40) ∨ FW V 0x538 0x550 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64
      (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64)))
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 32#64) (v := 0#64) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64)) (v := r .x18) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 8#64) (v := r .x21) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 16#64) (v := r .x18) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 24#64) (v := r .x18) (.inl ⟨by omega, by omega⟩)
  have hst := V.env.static_frameW hstA hf2 fun a ha => by
    rcases ha with h | h | h
    · omega
    · unfold FW at h; omega
    · omega
  have hc13 : kCount 1 c < 2 ^ 64 := (T13.flag_lt hE.1).2
  have hms : ∀ k (h : k < [kCount 1 c].length),
      [kCount 1 c][k] < 2 ^ 64 ∧ M.getMem (q1 + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 [kCount 1 c][k] := by
    intro k hk
    obtain rfl : k = 0 := by simpa using hk
    exact ⟨by simpa using hc13, by simpa using hm0⟩
  obtain ⟨hB', hK, hTB, h40'⟩ := allocTerm hO (B := bF ++ bv ++ ba) (ms := [kCount 1 c])
    (e := gpowRust (BitVec.ofNat 64 0)) (s1 := alignSize 8) rfl hB (by simp) hms hret1_14 hD hf2 hst
    (by simp only [MachineState.code_setMem, hret1_17]) (Tactic.rf_get_x2 ..) rfl
    (by t12_wD) (by t12_wD) (by t12_wD) (by t12_wD) (by t12_wD)
  have hl : ∀ b ∈ bF ++ bv ++ ba, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
  have hT' := termBuf_keep hK hT (by omega) fun b hb => hl b (List.mem_append_right _ hb)
  have e : D + alignSize 16 + alignSize 40 + alignSize 8 + alignSize 40 = D + cT12 := by unfold cT12; omega
  refine k _ _ _ _ ⟨ba, [⟨(m1.getMem (V.sp + 1336#64)).toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 8⟩],
    e ▸ base_perm hB' ?_, hE.keep hK (.inr ⟨le_refl _, by decide⟩) fun b hb => hl b (List.mem_append_left _ hb),
    by t12_rk, by rw [Tactic.rf_get_x22]; exact hT', by rw [Tactic.rf_get_x22]; exact h40,
    by rw [Tactic.rf_get_x10]; exact hTB,
    by rw [Tactic.rf_get_x10]; exact h40'⟩
  exact List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega

/-- A frame word after the header's stores. -/
macro "t12_mem" : tactic =>
  `(tactic| simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc, BitVec.reduceAdd,
    getMem_sl_ne, MachineState.getMem_setMem_eq])

/-- **Labels 678 to 680**: `col(count, 0)`'s header `(1, buf, 1)` at `sp + 0xf0`, to `CM0`. -/
theorem segH (hO : Ok V L need) {D c : Nat} (hc0 : 0 < c) {bF bv : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hC : E V D c bF bv r M g lv) (k : From V (V.on CM0 (D + cT12) c) 1362) :
    At V 1356 r M := by
  obtain ⟨ba, bc, hB, hE, hR, hT, h40, hTc, h40c⟩ := hC
  obtain ⟨hAlc, h18, h19, h20, h26⟩ := hR
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1362]
  have hf : FrameW (FW V 0xf0 0x108) M _ := FrameW.refl _ _
    |>.setMem (a := V.sp + 240#64) (v := r .x18) (fw_sl hO (by decide) (by decide) (by decide))
    |>.setMem (a := V.sp + 248#64) (v := r .x10) (fw_sl hO (by decide) (by decide) (by decide))
    |>.setMem (a := V.sp + 256#64) (v := r .x18) (fw_sl hO (by decide) (by decide) (by decide))
  have hK := kpO_fw hO (o := 0xf0) (n := 24) hB.heap.1 hf
  have hl : ∀ b ∈ bF ++ (bv ++ ba ++ bc), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  obtain ⟨hc, hF, hSS, hLT, hV⟩ := hE
  have hF' := hK.flushes (by decide) (by decide) hF fun b hb => hl b (List.mem_append_left _ hb)
  have hSS' := T13.EK.keep (V := V) (c := c) (bF := bF) (bv := bv) (ba := ba) (ap := r .x22) ⟨hc, by omega, hF,
    hSS, hLT, hV, hT⟩ hK (.inl ⟨by decide, by decide⟩) fun b hb => hl b (by
      rcases List.mem_append.1 hb with h | h
      · rcases List.mem_append.1 h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h))
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h)))
  obtain ⟨-, -, hF2, hSS2, hLT2, hV2, hT2⟩ := hSS'
  have hTc' := termBuf_keep hK hTc (by omega) fun b hb => hl b (by simp [hb])
  refine k _ _ g lv ⟨hc0, bv, ba, bc, ⟨by decide, hc, bF, ?_, ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩,
    (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x19 ..).trans h19, hF2, hSS2, hLT2,
    fun t h1 h3 => absurd h3 (by omega)⟩, (Tactic.rf_get_x20 ..).trans h20, (Tactic.rf_get_x26 ..).trans h26, hV2,
    by rw [Tactic.rf_get_x22]; exact hT2, T14.formAtH_of_termBuf hTc' (by omega) ?_ ?_ ?_⟩
  · exact base_keep hO hB hf (by decide) (by decide) (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
  · t12_mem; exact h18
  · t12_mem
  · t12_mem; exact h18

/-- **T12** (labels 410, 599 to 680): side 1 past cell 0, the address's buffer and `col(count, 0)`. -/
theorem gT12 : GT12 := by
  intro V L need hO D c hc0 hS k r M g lv hC
  obtain ⟨bv, ⟨-, hcl, bF, hB, hAlc, h18, h19, hF, hSS, hLT, -⟩, ⟨-, -, -, -, -⟩, h26, hV⟩ := hC
  have hE : EK V c bF bv M := ⟨hcl, hF, hSS, hLT, hV⟩
  have hc13 : c < 13 := hcl
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hO.fr; omega)
  have h28 : M.getMem (V.sp + 40#64) = 1#64 := hSS.2.2.1
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [832, 922, 1200]
  · exact absurd (h28.symm.trans hc) (by decide)
  · rw [h19] at hc
    exact absurd ((ofNat_eq (by omega) (by decide)).1 hc) (by omega)
  · rw [h19, h18] at hc
    have hc1 : c ≠ 1 := fun h => hc (by rw [h])
    exact segA hO hS { hB with hsp := Tactic.rf_get_x2 .. } hE ⟨⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩,
      (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x19 ..).trans h19,
      by rw [Tactic.rf_get_x20]; unfold kFlag; simp only [hc1, ↓reduceIte]; rfl, (Tactic.rf_get_x26 ..).trans h26⟩
      fun r M g lv hC => segB hO hS hC fun r M g lv hC => segC hO hS hC fun r M g lv hC =>
        segD hO hS hC fun r M g lv hC => segH hO hc0 hC k
  · rw [h19, h18] at hc
    obtain rfl : c = 1 := (ofNat_eq (by omega) (by decide)).1 hc
    exact segA hO hS { hB with hsp := Tactic.rf_get_x2 .. } hE ⟨⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩,
      (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x19 ..).trans h19, Tactic.rf_get_x20 ..,
      (Tactic.rf_get_x26 ..).trans h26⟩
      fun r M g lv hC => segB hO hS hC fun r M g lv hC => segC hO hS hC fun r M g lv hC =>
        segD hO hS hC fun r M g lv hC => segH hO hc0 hC k

end T12

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.T12.gT12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Layout.Tables.T12.gT12
