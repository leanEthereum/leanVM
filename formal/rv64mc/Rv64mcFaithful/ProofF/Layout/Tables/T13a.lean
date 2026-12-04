/-
  Rv64mcFaithful.ProofF.Layout.Tables.T13a

  **T13a of `tables`** (`GT13a`, labels 681 to 737): side 1 past cell 0, `memory_if`'s counter, first `+`:
  `prod(flag, count, 1)` built inline (its monomial `[flag, count]` in 16 bytes, `E::pow(GEN, 1)`, its one-term
  buffer of 40 bytes, both through the inlined `GlobalAlloc::alloc`, `halt` on `Err`, the part's stop), its header
  `(1, buf, 1)` at `sp + 0x538`, then added into `col(count, 0)` at `sp + 0xf0` (`addScaled_call`), to `CM1`.

  ## Main definitions

  * `T13.EK`: what every state of T13 keeps from its cut (the cell's `Flushes`, the side's slots, the lane tables,
    the `values`, the address's terms' buffer)
  * `T13.A7`: the state after the monomial and `E::pow` (label 707)

  ## Main results

  * in `T13`: `EK.keep`, `flag_lt`, `alloc_base`, `segA`, `tailA`, `segC`
  * `gT13a`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T27
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Layout.FormLemmas
import Rv64mc.Model.Extra.Layout

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

namespace T13

/-- **What every state of T13 keeps from its cut**: the cell's `Flushes`, the side's slots, the lane tables, the
`values` and the address's terms' buffer at `ap`, inside the heap. -/
def EK (V : Ent) (c : Nat) (bF bv ba : List Hole) (ap : Word) (M : MachineState) : Prop :=
  c < keccakCellsRust ∧ ap.toNat + 40 ≤ 0x78000000 ∧ FlushesAtH M (sl V.sp 0x4c0) (kfCell 1 c) bF ∧
    SideSlots V.sp M 1 ∧ LaneTabs V.sp M ∧ Vals V.sp M 1 c bv ∧ TermBufH M ap (kAddr 1 c) ba

/-- **After `prod(flag, count, 1)`'s monomial and `E::pow`** (label 707): the monomial `[flag, count]` in the new
block at `s11`, the power in `a0`, `a1`, `min` and `max` of the flag and the count in `s5` and `s4`. -/
def A7 (V : Ent) (D c : Nat) (bF bv ba bc : List Hole) (ap : Word) (r : Reg → Word) (M : MachineState)
    (g : LHeap) (lv : List Hole) : Prop :=
  ∃ q : Word, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16)
      (bF ++ (bv ++ ba ++ bc) ++ [⟨q.toNat, alignSize 16⟩]) r M g lv ∧
    EK V c bF bv ba ap M ∧ FormAtH M (sl V.sp 0xf0) (colRust (kCount 1 c) 0) bc ∧ Alc r ∧ r .x18 = 1#64 ∧
    r .x19 = BitVec.ofNat 64 c ∧ r .x20 = BitVec.ofNat 64 (kCount 1 c) ∧ r .x21 = BitVec.ofNat 64 (kFlag c) ∧
    r .x22 = ap ∧ r .x26 = BitVec.ofNat 64 (kCount 1 c) ∧ r .x27 = q ∧ r .x10 = (ePow (2#64, 0#64) 1#64).1 ∧
    r .x11 = (ePow (2#64, 0#64) 1#64).2 ∧ M.getMem q = BitVec.ofNat 64 (kFlag c) ∧
    M.getMem (q + 8#64) = BitVec.ofNat 64 (kCount 1 c)

variable {V : Ent} {L : Link} {need : Nat}

/-- **`EK` kept** by a call or a run that keeps the frame slots outside `[o, o + 24)` and the cell's blocks. -/
theorem EK.keep {c : Nat} {bF bv ba lk : List Hole} {ap : Word} {o : Nat} {Ms M : MachineState}
    (h : EK V c bF bv ba ap Ms) (hK : KpO V lk o 24 Ms M)
    (ho : (0x70 ≤ o ∧ o + 24 ≤ 0x120) ∨ (0x538 ≤ o ∧ o + 24 ≤ 0x568))
    (hbs : ∀ b ∈ bF ++ bv ++ ba, b ∈ lk) : EK V c bF bv ba ap M := by
  obtain ⟨hc, hap, hF, ⟨a1, a2, a3, a4, a5, a6, a7⟩, hLT, ⟨b0, b1, h0, h1, rfl⟩,
    ⟨t, b, bt, ht, rfl, hba, hbz, hT⟩⟩ := h
  have k : ∀ o', o' < 0x600 → (o' < o ∨ o + 24 ≤ o') → M.getMem (sl V.sp o') = Ms.getMem (sl V.sp o') := hK.1
  refine ⟨hc, hap, hK.flushes (by decide) (by omega) hF fun x hx => hbs x (by simp [hx]),
    ⟨(k _ (by decide) (by omega)).trans a1, (k _ (by decide) (by omega)).trans a2,
      (k _ (by decide) (by omega)).trans a3, (k _ (by decide) (by omega)).trans a4,
      (k _ (by decide) (by omega)).trans a5, (k _ (by decide) (by omega)).trans a6,
      optU_keep (k _ (by decide) (by omega)) (by rw [sl_add8]; exact k _ (by decide) (by omega)) a7⟩,
    laneTabs_keep (fun o' h1 h2 => k o' (by omega) (by omega)) hLT,
    ⟨b0, b1, hK.form (by decide) (by omega) h0 fun x hx => hbs x (by simp [hx]),
      hK.form (by decide) (by omega) h1 fun x hx => hbs x (by simp [hx]), rfl⟩,
    ⟨t, b, bt, ht, rfl, hba, hbz, termAtH_congr hT (by omega) (fun y h1 h2 => hK.2 b (hbs b (by simp)) y ?_)
      fun y ⟨x, hx, hm⟩ => hK.2 x (hbs x (by simp [hx])) y hm⟩⟩
  have : alignSize 40 = 40 := by decide
  simp only [Hole.Mem, Hole.stop]; omega

/-- **The flag is below the count**, both words. -/
theorem flag_lt {c : Nat} (hc : c < keccakCellsRust) : kFlag c < kCount 1 c ∧ kCount 1 c < 2 ^ 64 := by
  have : keccakCntRust = 65 := by decide
  unfold kFlag kCount; simp only [keccakCellsRust, KeccakCol.outTwo, KeccakCol.outAll, this] at hc ⊢
  split <;> omega

/-- **An inlined allocation of `s` bytes, its result in the slot `sp + 0x538`, then stores into the new block, into
the slots `[0x538, 0x550)` and below the frame**: `Base` at `D + alignSize s` with the block added, and `KpO` for the
blocks in use before. -/
theorem alloc_base (hO : Ok V L need) {D s : Nat} {B : List Hole} {r r' : Reg → Word} {M m1 M' : MachineState}
    {g g' : LHeap} {lv : List Hole} {q : Nat} {v : Word}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1336#64 ∨ a = V.sp + 1336#64 + 8 ∨
      a = V.sp + 1336#64 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) s 8 q g' (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize s) ∨ FW V 0x538 0x550 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64 v) M')
    (hst : V.env.Static M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize s) (B ++ [⟨q, alignSize s⟩]) r' M' g'
      (⟨q, alignSize s⟩ :: lv) ∧ KpO V lv 0x538 24 M M' := by
  have hfr := hO.fr
  have hae := hO.fx.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hss := V.env.stat_le_stack
  have hlo := hD.lo
  have hhi := hD.hi
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 0x538 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1336#64 + 8).toNat = V.sp.toNat + 0x540 := by
    rw [BitVec.toNat_add, e0]; simp; omega
  have e16 : (V.sp + 1336#64 + 16).toNat = V.sp.toNat + 0x548 := by
    rw [BitVec.toNat_add, e0]; simp; omega
  have hblk : ∀ a : Word, q ≤ a.toNat → a.toNat < q + alignSize s → (⟨q, alignSize s⟩ : Hole).Mem a.toNat :=
    fun a h1 h3 => by simp only [Hole.Mem, Hole.stop]; omega
  have hA' : AllocAt V.env.alloc M' g' (⟨q, alignSize s⟩ :: lv) := allocAt_frame hD.mem hf2 fun a ha => by
    rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact hD.keepA (hblk a h1 h3)
    · exact keepA_out hD.mem.1 (by omega)
    · exact keepA_out hD.mem.1 (by omega)
  have hx2 := hB.hsp
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + 0x538 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + 0x538 + 24) r M) M M' := by
    refine FrameW.trans ((hf1.mono fun a ha => ?_).setMem ?_) hf2 fun a ha => ?_
    · rcases ha with h | rfl | rfl | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))
    · rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exact (hD.stepW (sp := V.sp) (hblk a h1 h3)).heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inl ⟨h1, by rw [hx2]; exact h3⟩
  exact base_call hO hB (regs := r) (bufs := [⟨q, alignSize s⟩]) hx2 (fun a ha => ha) (by decide) (by decide) hA'
    (hD.postRel []) (by simp) (by simpa using hD.fresh) hFr hst hc h2

set_option rv_sym.heap true in
/-- **Labels 681 to 706**: the monomial's 16 bytes allocated (halting on `Err`, the part's stop), `[flag, count]`
stored in it, `E::pow(GEN, 1)`, to `A7`. -/
theorem segA (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cT13a)) {bF bv ba bc : List Hole} {ap : Word}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ (bv ++ ba ++ bc)) r M g lv) (hE : EK V c bF bv ba ap M)
    (hF0 : FormAtH M (sl V.sp 0xf0) (colRust (kCount 1 c) 0) bc) (hAlc : Alc r) (h18 : r .x18 = 1#64)
    (h19 : r .x19 = BitVec.ofNat 64 c) (h20 : r .x20 = BitVec.ofNat 64 (kFlag c))
    (h22 : r .x22 = ap) (h26 : r .x26 = BitVec.ofNat 64 (kCount 1 c))
    (k : ∀ r M g lv, A7 V D c bF bv ba bc ap r M g lv → At V 1414 r M) : At V 1362 r M := by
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
  have hfl := flag_lt hE.1
  have hlt : r .x20 < r .x26 := by
    rw [h20, h26, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hfl.2]
    exact hfl.1
  have hlt' : ¬ r .x26 < r .x20 := BitVec.not_lt.2 (BitVec.le_of_lt hlt)
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 0x538 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1344#64).toNat = (V.sp + 1336#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1352#64).toNat = (V.sp + 1336#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1414] with [hL, hnP] using [ha, hP, hH]
  all_goals try first
    | exact absurd hc hlt'
    | exact absurd hlt (BitVec.not_lt.2 hc_2)
  · exact hB.static
  all_goals try first
    | (intro fr st r' m' h10 hacc
       have hn := AffErr.of_eq hret1_16 e8 (by assumption)
       refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
         hacc
       unfold Room at hr ⊢
       unfold cT13a at hr
       rw [show (16#64 : Word).toNat = 16 from rfl]
       omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc_1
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
      (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64))) m3 :=
    FrameW.trans (((FrameW.refl _ _).setMem (.inl ⟨by omega, by omega⟩)).setMem (.inl ⟨by omega, by omega⟩))
      hret3_14 fun a ha => by rcases ha with h | h; exact .inr (.inr h); exact h.elim
  obtain ⟨hB', hK⟩ := alloc_base hO hB hret1_14 hD hf2 hret3_15
    (hret3_18.trans (by simp only [MachineState.code_setMem, hret1_17])) (Tactic.rf_get_x2 ..)
  have hbs : ∀ b ∈ bF ++ bv ++ ba ++ bc, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ (by simpa only [List.append_assoc] using hb))
  have hst : ¬ StackW V.env V.sp (fun _ => False) (m1.getMem (V.sp + 1336#64)) := by
    rintro (⟨h1, -⟩ | h); omega; exact h
  have hst8 : ¬ StackW V.env V.sp (fun _ => False) (m1.getMem (V.sp + 1336#64) + 8#64) := by
    rintro (⟨h1, -⟩ | h); omega; exact h
  refine k _ _ _ _ ⟨m1.getMem (V.sp + 1336#64), hB', hE.keep hK (.inr ⟨le_refl _, by decide⟩)
      (fun b hb => hbs b (List.mem_append_left _ hb)),
    hK.form (by decide) (by decide) hF0 (fun b hb => hbs b (List.mem_append_right _ hb)),
    ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x19 ..).trans h19,
    (Tactic.rf_get_x20 ..).trans h26, (Tactic.rf_get_x21 ..).trans h20, (Tactic.rf_get_x22 ..).trans h22,
    (Tactic.rf_get_x26 ..).trans h26, Tactic.rf_get_x27 .., Tactic.rf_get_x10 .., Tactic.rf_get_x11 .., ?_, ?_⟩
  · rw [hret3_14 _ hst, MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq, h20]
  · rw [hret3_14 _ hst8, MachineState.getMem_setMem_eq, h26]

/-- **`add_scaled(&mut sp[0xf0], &sp[0x538], ONE)`**: `prod(flag, count, 1)` at `sp + 0x538` (capacity one)
added into `col(count, 0)` at `sp + 0xf0`, to `CM1`. -/
theorem tailA (hO : Ok V L need) {D P c : Nat} (hPe : D + asP 1 2 = P) (hS : Stops V P) (hc0 : 0 < c)
    {bF bv ba bc br : List Hole} {ap : Word} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bv ++ ba ++ br ++ bc) r M g lv) (hE : EK V c bF bv ba ap M)
    (hF0 : FormAtH M (sl V.sp 0xf0) (colRust (kCount 1 c) 0) bc)
    (hFr : FormAtH M (sl V.sp 0x538) (prodRust (kFlag c) (kCount 1 c) 1) br) (h538 : M.getMem (sl V.sp 0x538) = 1#64)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hA : Alc r1) (h18 : r1 .x18 = 1#64) (h19 : r1 .x19 = BitVec.ofNat 64 c)
    (h20 : r1 .x20 = BitVec.ofNat 64 (kCount 1 c)) (h21 : r1 .x21 = BitVec.ofNat 64 (kFlag c)) (h22 : r1 .x22 = ap)
    (h23 : r1 .x23 = M.getMem (sl V.sp 0x540)) (h26 : r1 .x26 = BitVec.ofNat 64 (kCount 1 c))
    (h10 : r1 .x10 = sl V.sp 0xf0) (h11 : r1 .x11 = sl V.sp 0x538) (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64)
    {pc pc' : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx) (hpc : pc + 1 = pc')
    (k : From V (V.on CM1 P c) pc') : At V pc r1 M := by
  subst hpc hPe
  have hfl := flag_lt hE.1
  refine addScaled_call hO (f := colRust (kCount 1 c) 0) (g := prodRust (kFlag c) (kCount 1 c) 1) (lf := 1)
    (deg := 2) (t := ([min (kFlag c) (kCount 1 c), max (kFlag c) (kCount 1 c)], gpowRust (BitVec.ofNat 64 1))) rfl
    rfl rfl le_rfl hS { hB with hsp := h2 } hi hc (o := 0xf0) (o2 := 0x538) (by decide) (by decide) (by decide)
    (by decide) (by decide) h10 h11 h12 h13 hF0 hFr (fun b hb => List.mem_append_right _ hb)
    fun r' M' g' lv' bufs hB' hF' habi hK => ?_
  obtain ⟨-, a8, a9, a18, a19, a20, a21, a22, a23, -, -, a26, -⟩ := habi
  obtain ⟨hcc, -, hF, hSS, hLT, hV, hT⟩ :=
    hE.keep hK (.inl ⟨by decide, by decide⟩) fun b hb => List.mem_append_left _ hb
  refine k r' M' g' lv' ⟨hc0, bv, ba, bufs, br, ⟨by decide, hcc, bF, base_perm hB' ?_,
    ⟨a9.trans hA.1, a8.trans hA.2⟩, a18.trans h18, a19.trans h19, hF, hSS, hLT,
    fun t h1 h2 => absurd h2 (by omega)⟩,
    a20.trans (h20.trans (by rw [Nat.max_eq_right hfl.1.le])), a21.trans (h21.trans (by rw [Nat.min_eq_left hfl.1.le])),
    a26.trans h26, hV, by rw [a22, h22]; exact hT, hF',
    hK.form (by decide) (by decide) hFr (fun b hb => List.mem_append_right _ hb),
    (hK.1 _ (by decide) (by decide)).trans h538, a23.trans (h23.trans (hK.1 _ (by decide) (by decide)).symm)⟩
  exact List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega

/-- **`CM1` from labels 707 to 736's run**: the terms' block allocated, the term and the header stored, the
arguments of `add_scaled` set. -/
theorem finC (hO : Ok V L need) {D c : Nat} (hc0 : 0 < c) (hS : Stops V (D + cT13a)) {bF bv ba bc : List Hole}
    {ap q1 : Word} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16)
      (bF ++ (bv ++ ba ++ bc) ++ [⟨q1.toNat, alignSize 16⟩]) r M g lv)
    (hE : EK V c bF bv ba ap M) (hF0 : FormAtH M (sl V.sp 0xf0) (colRust (kCount 1 c) 0) bc)
    (hm0 : M.getMem q1 = BitVec.ofNat 64 (kFlag c)) (hm8 : M.getMem (q1 + 8#64) = BitVec.ofNat 64 (kCount 1 c))
    {m1 M' : MachineState} {q : Nat} {g' : LHeap} {v : Word}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1336#64 ∨ a = V.sp + 1336#64 + 8 ∨
      a = V.sp + 1336#64 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + (D + alignSize 16)) 40 8 q g' (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize 40) ∨ FW V 0x538 0x550 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64 v) M')
    (hst : V.env.Static M') (hcd : M'.code = M.code) {Q : Word} (hQ : Q.toNat = q)
    (t0 : M'.getMem Q = 2#64) (t8 : M'.getMem (Q + 8#64) = q1) (t16 : M'.getMem (Q + 16#64) = 2#64)
    (t24 : M'.getMem (Q + 24#64) = (ePow (2#64, 0#64) 1#64).1)
    (t32 : M'.getMem (Q + 32#64) = (ePow (2#64, 0#64) 1#64).2)
    (s0 : M'.getMem (sl V.sp 0x538) = 1#64) (s8 : M'.getMem (sl V.sp 0x540) = Q)
    (s16 : M'.getMem (sl V.sp 0x548) = 1#64)
    {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hA : Alc r1) (h18 : r1 .x18 = 1#64) (h19 : r1 .x19 = BitVec.ofNat 64 c)
    (h20 : r1 .x20 = BitVec.ofNat 64 (kCount 1 c)) (h21 : r1 .x21 = BitVec.ofNat 64 (kFlag c)) (h22 : r1 .x22 = ap)
    (h23 : r1 .x23 = Q) (h26 : r1 .x26 = BitVec.ofNat 64 (kCount 1 c))
    (h10 : r1 .x10 = sl V.sp 0xf0) (h11 : r1 .x11 = sl V.sp 0x538) (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64)
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[1475]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx) (k : From V (V.on CM1 (D + cT13a) c) 1476) :
    At V 1475 r1 M' := by
  subst hQ
  have I := imgFacts hO.fx.hae
  unfold ImgFacts at I
  obtain ⟨hB', hK⟩ := alloc_base hO hB hf1 hD hf2 hst hcd h2
  have a16 : alignSize 16 = 16 := by decide
  have a40 : alignSize 40 = 40 := by decide
  have hlo := hD.lo
  have hhi := hD.hi
  have hfl := flag_lt hE.1
  have hbl1 : (⟨q1.toNat, alignSize 16⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  have hq1 := blk_heap hO hB.heap.1 hbl1
  simp only at hq1
  have hm0' : M'.getMem q1 = BitVec.ofNat 64 (kFlag c) :=
    (hK.2 _ hbl1 q1 (by simp only [Hole.Mem, Hole.stop]; omega)).trans hm0
  have hm8' : M'.getMem (q1 + 8#64) = BitVec.ofNat 64 (kCount 1 c) :=
    (hK.2 _ hbl1 _ (by rw [toNat_add_ofNat (by omega)]; simp only [Hole.Mem, Hole.stop]; omega)).trans hm8
  have hFr : FormAtH M' (sl V.sp 0x538) (prodRust (kFlag c) (kCount 1 c) 1)
      [⟨Q.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 16⟩] := by
    rw [a40]
    show FormAtH _ _ ⟨[([min (kFlag c) (kCount 1 c), max (kFlag c) (kCount 1 c)], gpowRust (BitVec.ofNat 64 1))]⟩ _
    refine formAtH_single (q2 := Q) (q1 := q1) rfl rfl rfl (by simp) (by simp; omega) (by omega) s0
      (by rw [sl_add8]; exact s8) (by rw [addN]; exact s16) (by simpa using t0) t8 (by simpa using t16)
      (by rw [limbs_gpowRust]; exact t24) (by rw [limbs_gpowRust]; exact t32) fun j hj => ?_
    rcases (show j = 0 ∨ j = 1 by simp at hj; omega) with rfl | rfl
    · refine ⟨by simp; omega, ?_⟩
      simp only [Nat.mul_zero, List.getElem_cons_zero, Nat.min_eq_left hfl.1.le]
      rw [show q1 + BitVec.ofNat 64 0 = q1 from BitVec.add_zero q1]; exact hm0'
    · refine ⟨by simp; omega, ?_⟩
      simp only [Nat.mul_one, List.getElem_cons_succ, List.getElem_cons_zero, Nat.max_eq_right hfl.1.le]
      exact hm8'
  have hlv : ∀ b ∈ bF ++ (bv ++ ba ++ bc), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
  have hE3 : ∀ b ∈ bF ++ bv ++ ba, b ∈ bF ++ (bv ++ ba ++ bc) := fun b hb => by
    rcases List.mem_append.1 hb with hb | hb
    · rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ hb
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hb))
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hb))
  exact tailA hO (D := D + alignSize 16 + alignSize 40) (P := D + cT13a) (by unfold cT13a; omega) hS hc0
    (base_perm hB' (List.perm_iff_count.2 fun a => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega))
    (hE.keep hK (.inr ⟨le_refl _, by decide⟩) fun b hb => hlv b (hE3 b hb))
    (hK.form (by decide) (by decide) hF0 fun b hb => hlv b (List.mem_append_right _ (List.mem_append_right _ hb)))
    hFr s0 h2 hA h18 h19 h20 h21 h22
    (h23.trans s8.symm) h26 h10 h11 h12 h13 hi hc rfl k

/-- **Labels 707 to 737**: the terms' 40 bytes allocated (halting on `Err`, the part's stop), the term (the
monomial `(2, q1, 2)`, the power) stored in it, the header `(1, buf, 1)` at `sp + 0x538`, `add_scaled`'s
arguments. -/
theorem segC (hO : Ok V L need) {D c : Nat} (hc0 : 0 < c) (hS : Stops V (D + cT13a)) {bF bv ba bc : List Hole}
    {ap : Word} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : A7 V D c bF bv ba bc ap r M g lv) (k : From V (V.on CM1 (D + cT13a) c) 1476) : At V 1414 r M := by
  obtain ⟨q1, hB, hE, hF0, hAlc, h18, h19, h20, h21, h22, h26, h27, h10, h11, hm0, hm8⟩ := hC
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
  rv_symTH hp stop [1475] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try first
    | (intro fr st r' m' h10 hacc
       have hn := AffErr.of_eq hret1_16 e8 (by assumption)
       refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
         hacc
       unfold Room at hr ⊢
       unfold cT13a at hr
       rw [show (40#64 : Word).toNat = 40 from rfl]
       omega)
  · decide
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
  have hfr8 := hO.fr
  have e48 : (V.sp + 1352#64).toNat = V.sp.toNat + 0x548 := by rw [e16, e0]
  have e40 : (V.sp + 1344#64).toNat = V.sp.toNat + 0x540 := by rw [e8, e0]
  have hu := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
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
    |>.setMem (a := m1.getMem (V.sp + 1336#64)) (v := 2#64) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 8#64) (v := r .x27) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 16#64) (v := 2#64) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 24#64) (v := r .x10) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := V.sp + 1336#64) (v := r .x18) (.inr (.inl ⟨by omega, by omega⟩))
    |>.setMem (a := V.sp + 1344#64) (v := m1.getMem (V.sp + 1336#64)) (.inr (.inl ⟨by omega, by omega⟩))
    |>.setMem (a := V.sp + 1352#64) (v := r .x18) (.inr (.inl ⟨by omega, by omega⟩))
  have hst := V.env.static_frameW hstA hf2 fun a ha => by
    rcases ha with h | h | h
    · omega
    · unfold FW at h; omega
    · omega
  refine finC hO hc0 hS hB hE hF0 hm0 hm8 hret1_14 hD hf2 hst (by simp only [MachineState.code_setMem, hret1_17]) rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Tactic.rf_get_x2 ..) ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩
    ((Tactic.rf_get_x18 ..).trans h18) ((Tactic.rf_get_x19 ..).trans h19) ((Tactic.rf_get_x20 ..).trans h20)
    ((Tactic.rf_get_x21 ..).trans h21) ((Tactic.rf_get_x22 ..).trans h22) (Tactic.rf_get_x23 ..)
    ((Tactic.rf_get_x26 ..).trans h26) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
    (Tactic.rf_get_x13 ..) (by body_at) (callee_site hL.addScaled hL.s38 (Tactic.rf_get_x1 ..)) k
  all_goals try unfold sl
  all_goals simp (disch := (apply Tactic.ne_of_toNat; (try simp only [x8, x16, x24, x32, e0, e40, e48]); omega))
    only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, h18, h27, h10, h11]

/-- **T13a** (labels 681 to 737): `prod(flag, count, 1)` built at `sp + 0x538` and added into `col(count, 0)`. -/
theorem gT13a : GT13a := by
  intro V L need hO D c hS k r M g lv hC
  obtain ⟨hc0, bv, ba, bc, ⟨-, hcl, bF, hB, hAlc, h18, h19, hF, hSS, hLT, -⟩, h20, h26, hV, hT, hF0⟩ := hC
  have hap : (r .x22).toNat + 40 ≤ 0x78000000 := by
    obtain ⟨t, b, bt, -, hba, hbp, hbs, -⟩ := hT
    have hbl : b ∈ lv := hB.heap.2.1.symm.subset
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_right _ (hba ▸ List.mem_cons_self ..)))))
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hB.heap.1 hbl
    rw [hbp, hbs, show alignSize 40 = 40 by decide] at b2
    exact b2
  exact segA hO hS hB ⟨hcl, hap, hF, hSS, hLT, hV, hT⟩ hF0 hAlc h18 h19 h20 rfl h26
    fun r M g lv h => segC hO hc0 hS h k

end T13

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.T13.gT13a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Layout.Tables.T13.gT13a
