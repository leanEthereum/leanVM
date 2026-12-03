/-
  Rv64mcFaithful.ProofF.Layout.Tables.T10

  **T10 of `tables`** (`GT10`, labels 410 and 461 to 573): side 1's cell 0, past the dispatch (labels 410 to 412):
  `memory(prod(FP, O_OUT, 0), constant(GEN), col(count, 1), values)` with every argument built inline through the
  inlined `GlobalAlloc::alloc` (`halt` on `Err`, the part's stop): the address `prod(FP, O_OUT, 0)` (its monomial
  `[FP, O_OUT]` in 16 bytes, its terms' buffer of 40 bytes, header at `sp + 0x550`), `constant(GEN)` (its terms'
  buffer of 40 bytes, header at `sp + 0x538`), `col(count, 1)` at `sp + 0xf0` (its monomial in 8 bytes,
  `E::pow(GEN, 1)`, its terms' buffer of 40 bytes), then `Flushes::counted` on the `Flushes` at `sp + 0x4c0`
  (`counted_call`), to `CC1`.

  ## Main definitions

  * `T10.U1`, `T10.U2`, `T10.U3`, `T10.U4`: the states after the address's monomial (label 478), its terms' buffer
    (label 497), the two headers (label 522), `col`'s monomial and `E::pow` (label 544)

  ## Main results

  * `termAtH_ofW`, `KpG.termBuf`
  * in `T10`: `seg0`, `run1`, `seg1`, `run2`, `seg2`, `seg3`, `call4`, `run4`, `seg4`
  * `gT10`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T8

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A term `(ms, e)` at `Q`**, its monomial's buffer at `q1` holding exactly `ms` (nonempty). -/
theorem termAtH_ofW {M : MachineState} {Q q1 : Word} {ms : List Nat} {e : LeanVM.Parameters.E}
    (hn : ms.length ≠ 0) (hq : q1.toNat + 8 * ms.length < 2 ^ 64) (t0 : M.getMem Q = BitVec.ofNat 64 ms.length)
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

/-- **A terms' buffer kept** where `KpG` keeps its blocks. -/
theorem KpG.termBuf {lv : List Hole} {P : Nat → Prop} {Ms M : MachineState} (hK : KpG V lv P Ms M) {p : Word}
    {f : Form} {bs : List Hole} (hT : TermBufH Ms p f bs) (hp : p.toNat + 40 < 2 ^ 64) (hbs : ∀ b ∈ bs, b ∈ lv) :
    TermBufH M p f bs := by
  obtain ⟨t, b, bt, ht, rfl, hba, hbz, hT⟩ := hT
  refine ⟨t, b, bt, ht, rfl, hba, hbz, termAtH_congr hT hp (fun y h1 h2 => hK.2 b (hbs b (by simp)) y ?_)
    fun y ⟨x, hx, hm⟩ => hK.2 x (hbs x (by simp [hx])) y hm⟩
  have : alignSize 40 = 40 := by decide
  simp only [Hole.Mem, Hole.stop]; omega

namespace T10

open T8 (EK RK)

/-- **After the address's monomial** (label 478): `[FP, O_OUT]` in the block at `q1` (in `s4`). -/
def U1 (V : Ent) (D : Nat) (bF bv : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) :
    Prop :=
  ∃ q1 : Word, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16) (bF ++ bv ++ [⟨q1.toNat, alignSize 16⟩]) r M
      g lv ∧ EK V 1 0 bF bv M ∧ RK V 1 0 r ∧ r .x20 = q1 ∧ M.getMem q1 = 1#64 ∧ M.getMem (q1 + 8#64) = 9#64

set_option rv_sym.heap true in
/-- **Labels 410 to 412, 461 to 477**: the dispatch to side 1's cell 0, the address's monomial's 16 bytes allocated
(halting on `Err`, the part's stop), `[FP, O_OUT]` stored in it, to `U1`. -/
theorem seg0 (hO : OkP V L need) {D : Nat} (hS : Stops V (D + cT10)) {bF bv : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bv) r M g lv) (hE : EK V 1 0 bF bv M) (hR : RK V 1 0 r)
    (k : ∀ r M g lv, U1 V D bF bv r M g lv → At V 956 r M) : At V 820 r M := by
  obtain ⟨hAlc, h18, h19, h24, h25, h27, h26⟩ := hR
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hae := hO'.fx.hae
  have h28 : M.getMem (V.sp + 40#64) = BitVec.ofNat 64 1 := hE.2.2.1.2.2.1
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO'.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO'.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 0x538 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1344#64).toNat = (V.sp + 1336#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1352#64).toNat = (V.sp + 1336#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [826, 832, 956] with [hL] using [ha, hH]
  · exact absurd (h28.symm.trans hc) (by decide)
  · exact hB.static
  all_goals try exact absurd (h19.trans rfl) hc
  all_goals try
    (intro fr st r' m' h10 hacc
     have hn := AffErr.of_eq hret1_16 e8 (by assumption)
     refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
       hacc
     unfold Room at hr ⊢
     unfold cT10 prodP at hr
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
    | exact (hO'.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  have hne : m1.getMem (V.sp + 1336#64) ≠ m1.getMem (V.sp + 1336#64) + 8#64 := fun h => by
    have := congrArg BitVec.toNat h; omega
  have hf2 : FrameW (fun a => ((m1.getMem (V.sp + 1336#64)).toNat ≤ a.toNat ∧
      a.toNat < (m1.getMem (V.sp + 1336#64)).toNat + alignSize 16) ∨ FW V 0x538 0x538 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat))
      (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (V.sp + 1352#64))) _ :=
    FrameW.refl _ _
    |>.setMem (a := m1.getMem (V.sp + 1336#64)) (v := r .x18) (.inl ⟨by omega, by omega⟩)
    |>.setMem (a := m1.getMem (V.sp + 1336#64) + 8#64) (v := 9#64) (.inl ⟨by omega, by omega⟩)
  obtain ⟨hB', hK⟩ := allocG hO' (o := 0x538) (w0 := 0x538) (w1 := 0x538) (lo := 0x538) (hi := 0x550) (by decide)
    (by decide) le_rfl (by decide) le_rfl (by decide) hB hret1_14 hD hf2
    (V.env.static_frameW (V.env.static_setMem hret1_15 (by rw [eA]; omega)) hf2 fun a ha => by
      rcases ha with h | h | h
      · omega
      · unfold FW at h; omega
      · omega)
    (by simp only [MachineState.code_setMem, hret1_17]) (Tactic.rf_get_x2 ..)
  have hbs : ∀ b ∈ bF ++ bv, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine k _ _ g' (⟨(m1.getMem (V.sp + 1336#64)).toNat, alignSize 16⟩ :: lv) ⟨m1.getMem (V.sp + 1336#64), hB',
    hE.keepG hK (fun o' h => by omega) hbs,
    ⟨⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18,
      (Tactic.rf_get_x19 ..).trans h19, (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x25 ..).trans h25,
      (Tactic.rf_get_x27 ..).trans h27, (Tactic.rf_get_x26 ..).trans h26⟩, Tactic.rf_get_x20 .., ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq, h18]
  · rw [MachineState.getMem_setMem_eq]

/-- **After the address's terms' buffer** (label 497): `prod(FP, O_OUT, 0)`'s one term at `Q1` (in `s6`), no header
yet. -/
def U2 (V : Ent) (D : Nat) (bF bv : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) :
    Prop :=
  ∃ q1 Q1 : Word, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16 + alignSize 40)
      (bF ++ bv ++ [⟨q1.toNat, alignSize 16⟩] ++ [⟨Q1.toNat, alignSize 40⟩]) r M g lv ∧
    EK V 1 0 bF bv M ∧ RK V 1 0 r ∧ r .x22 = Q1 ∧ Q1.toNat + 40 ≤ 0x78000000 ∧
    TermBufH M Q1 (kAddr 1 0) [⟨Q1.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 16⟩]

/-- **`U2` from the run's memory**: the stores of labels 478 to 496 after the allocation, read back. -/
theorem run1 (hO : Ok V L need) {D : Nat} {bF bv : List Hole} {q1 : Word} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16) (bF ++ bv ++ [⟨q1.toNat, alignSize 16⟩]) r M g lv)
    (hE : EK V 1 0 bF bv M) (hm0 : M.getMem q1 = 1#64) (hm8 : M.getMem (q1 + 8#64) = 9#64)
    {m1 : MachineState} {Q1 v : Word} {g' : LHeap}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1336#64 ∨ a = V.sp + 1336#64 + 8 ∨
      a = V.sp + 1336#64 + 16) M m1) (hst1 : V.env.Static m1) (hcd1 : m1.code = M.code)
    (hD : Auto.AllocNew V.env g lv (V.τ + (D + alignSize 16)) 40 8 Q1.toNat g' (m1.setMem 2684362760#64 v))
    (h18 : r .x18 = 1#64) (h20 : r .x20 = q1) (h24 : r .x24 = 2#64)
    {M' : MachineState} (hM : M' = (((((m1.setMem 2684362760#64 v).setMem Q1 (r .x24)).setMem (Q1 + 8#64)
      (r .x20)).setMem (Q1 + 16#64) (r .x24)).setMem (Q1 + 24#64) (r .x18)).setMem (Q1 + 32#64) 0#64)
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hR : RK V 1 0 r') (h22 : r' .x22 = Q1) :
    U2 V D bF bv r' M' g' (⟨Q1.toNat, alignSize 40⟩ :: lv) := by
  have hO' := hO
  have hfr := hO.fr
  have hlo := hD.lo
  have hhi := hD.hi
  have hae := hO.fx.hae
  rw [hae] at hlo hhi; simp only [AllocEnv.image] at hlo hhi
  have a40 : alignSize 40 = 40 := by decide
  rw [a40] at hhi
  have q8 : (Q1 + 8#64).toNat = Q1.toNat + 8 := toNat_add_ofNat (by omega)
  have q16 : (Q1 + 16#64).toNat = Q1.toNat + 16 := toNat_add_ofNat (by omega)
  have q24 : (Q1 + 24#64).toNat = Q1.toNat + 24 := toNat_add_ofNat (by omega)
  have q32 : (Q1 + 32#64).toNat = Q1.toNat + 32 := toNat_add_ofNat (by omega)
  have ea : (2684362760#64 : Word).toNat = 2684362760 := rfl
  have hss := V.env.stat_le_stack
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  have hfo : FrameW (fun a => a.toNat = (2684362760#64 : Word).toNat ∨
      (Q1.toNat ≤ a.toNat ∧ a.toNat < Q1.toNat + 40) ∨ FW V 0x538 0x538 a) m1 M' := by rw [hM]; frm8
  have hst : V.env.Static M' := V.env.static_frameW hst1 hfo fun a ha => by
    have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    rw [hae] at hwf; simp only [AllocEnv.image] at hwf
    rcases ha with ha | ha | ha
    · rw [ea] at ha; omega
    · omega
    · unfold FW at ha; omega
  obtain ⟨hB', hK⟩ := allocG hO (o := 0x538) (w0 := 0x538) (w1 := 0x538) (lo := 0x538) (hi := 0x550) (by decide)
    (by decide) le_rfl (by decide) le_rfl (by decide) hB hf1 hD
    (frameW_used hfo (by rw [hM]; rd8) fun a ha =>
      ha.elim (fun h => .inl ⟨h.1, by rw [a40]; exact h.2⟩) fun h => .inr (.inl h))
    hst (by rw [hM]; simp only [MachineState.code_setMem]; exact hcd1) h2
  have hbq1 : (⟨q1.toNat, alignSize 16⟩ : Hole) ∈ lv :=
    hB.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hq1 := blk_heap hO hB.heap.1 hbq1
  have a16 : alignSize 16 = 16 := by decide
  simp only [a16] at hq1
  have hm0' := (hK.2 _ hbq1 q1 (by simp only [Hole.Mem, Hole.stop, a16]; omega)).trans hm0
  have hm8' := (hK.2 _ hbq1 (q1 + 8#64) (by
    rw [toNat_add_ofNat (by omega)]; simp only [Hole.Mem, Hole.stop, a16]; omega)).trans hm8
  have hbs : ∀ b ∈ bF ++ bv, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
  refine ⟨q1, Q1, hB', hE.keepG hK (fun o' h => by omega) hbs, hR, h22, by omega,
    ([1, 9], gpowRust (BitVec.ofNat 64 0)), _, _, rfl, rfl, rfl, rfl,
    termAtH_ofW (ms := [1, 9]) (by simp) (by simp; omega) (by rw [hM]; rd8; exact h24) (by rw [hM]; rd8; exact h20)
      (by rw [hM]; rd8; exact h24) (by rw [T13.limbs_gpow0, hM]; rd8; exact h18)
      (by rw [T13.limbs_gpow0, hM]; rd8) fun j hj => ?_⟩
  rcases (show j = 0 ∨ j = 1 by simp at hj; omega) with rfl | rfl
  · exact ⟨by simp, by simpa using hm0'⟩
  · exact ⟨by simp, by simpa using hm8'⟩

set_option rv_sym.heap true in
/-- **Labels 478 to 496**: the address's terms' 40 bytes allocated (halting on `Err`, the part's stop), its term
`([FP, O_OUT], ONE)` stored in it, to `U2`. -/
theorem seg1 (hO : OkP V L need) {D : Nat} (hS : Stops V (D + cT10)) {bF bv : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : U1 V D bF bv r M g lv)
    (k : ∀ r M g lv, U2 V D bF bv r M g lv → At V 994 r M) : At V 956 r M := by
  obtain ⟨q1, hB, hE, ⟨hAlc, h18, h19, h24, h25, h27, h26⟩, h20, hm0, hm8⟩ := hC
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hae := hO'.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO'.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO'.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 0x538 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1344#64).toNat = (V.sp + 1336#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1352#64).toNat = (V.sp + 1336#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [994] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try
    (intro fr st r' m' h10 hacc
     have hn := AffErr.of_eq hret1_16 e8 (by assumption)
     refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
       hacc
     unfold Room at hr ⊢
     unfold cT10 prodP at hr
     rw [show (40#64 : Word).toNat = 40 from rfl]
     simp only [show GenF.Layouts.VecUsizeE.byteSize = 40 from rfl] at hr
     omega)
  all_goals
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
    have hq8 : ∀ k, k < 40 → (m1.getMem (V.sp + 1336#64) + BitVec.ofNat 64 k).toNat =
        (m1.getMem (V.sp + 1336#64)).toNat + k := fun k hk => toNat_add_ofNat (by omega)
    have q8 := hq8 8 (by decide)
    have q16 := hq8 16 (by decide)
    have q24 := hq8 24 (by decide)
    have q32 := hq8 32 (by decide)
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO'.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  refine k _ _ g' (⟨(m1.getMem (V.sp + 1336#64)).toNat, alignSize 40⟩ :: lv) ?_
  exact run1 hO' hB hE hm0 hm8 hret1_14 hret1_15 hret1_17 hD h18 h20 h24 rfl (Tactic.rf_get_x2 ..)
    ⟨⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18,
      (Tactic.rf_get_x19 ..).trans h19, (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x25 ..).trans h25,
      (Tactic.rf_get_x27 ..).trans h27, (Tactic.rf_get_x26 ..).trans h26⟩ (Tactic.rf_get_x22 ..)

/-- **After the two headers** (label 522): `constant(GEN)` at `sp + 0x538` (its terms' buffer in `s7`), the address
at `sp + 0x550` (in `s6`). -/
def U3 (V : Ent) (D : Nat) (bF bv : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) :
    Prop :=
  ∃ q1 Q1 Q : Word, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16 + alignSize 40 + alignSize 40)
      (bF ++ bv ++ [⟨q1.toNat, alignSize 16⟩] ++ [⟨Q1.toNat, alignSize 40⟩] ++ [⟨Q.toNat, alignSize 40⟩]) r M g lv ∧
    EK V 1 0 bF bv M ∧ RK V 1 0 r ∧ r .x22 = Q1 ∧ r .x23 = Q ∧ Q.toNat + 40 ≤ 0x78000000 ∧
    FormAtH M (sl V.sp 0x538) (constantRust gen) [⟨Q.toNat, alignSize 40⟩] ∧ M.getMem (sl V.sp 0x538) = 1#64 ∧
    M.getMem (sl V.sp 0x540) = Q ∧
    FormAtH M (sl V.sp 0x550) (kAddr 1 0) [⟨Q1.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 16⟩] ∧
    M.getMem (sl V.sp 0x550) = 1#64 ∧ M.getMem (sl V.sp 0x558) = Q1

/-- **`U3` from the run's memory**: the stores of labels 497 to 521 after the allocation, read back. -/
theorem run2 (hO : Ok V L need) {D : Nat} {bF bv : List Hole} {q1 Q1 : Word} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16 + alignSize 40)
      (bF ++ bv ++ [⟨q1.toNat, alignSize 16⟩] ++ [⟨Q1.toNat, alignSize 40⟩]) r M g lv)
    (hE : EK V 1 0 bF bv M) (hQ1 : Q1.toNat + 40 ≤ 0x78000000)
    (hT : TermBufH M Q1 (kAddr 1 0) [⟨Q1.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 16⟩])
    {m1 : MachineState} {Q v : Word} {g' : LHeap}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 1336#64 ∨ a = V.sp + 1336#64 + 8 ∨
      a = V.sp + 1336#64 + 16) M m1) (hst1 : V.env.Static m1) (hcd1 : m1.code = M.code)
    (hD : Auto.AllocNew V.env g lv (V.τ + (D + alignSize 16 + alignSize 40)) 40 8 Q.toNat g'
      (m1.setMem 2684362760#64 v))
    (h18 : r .x18 = 1#64) (h22 : r .x22 = Q1) (h24 : r .x24 = 2#64) (h25 : r .x25 = 8#64)
    {M' : MachineState} (hM : M' = (((((((((((m1.setMem (Q + 32#64) 0#64).setMem 2684362760#64 v).setMem Q
      0#64).setMem (Q + 8#64) (r .x25)).setMem (Q + 16#64) 0#64).setMem (Q + 24#64) (r .x24)).setMem
      (V.sp + 1336#64) (r .x18)).setMem (V.sp + 1344#64) Q).setMem (V.sp + 1352#64) (r .x18)).setMem
      (V.sp + 1360#64) (r .x18)).setMem (V.sp + 1368#64) (r .x22)).setMem (V.sp + 1376#64) (r .x18))
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hR : RK V 1 0 r') (h22' : r' .x22 = Q1) (h23 : r' .x23 = Q) :
    U3 V D bF bv r' M' g' (⟨Q.toNat, alignSize 40⟩ :: lv) := by
  have hO' := hO
  have hfr := hO.fr
  have hlo := hD.lo
  have hhi := hD.hi
  have hae := hO.fx.hae
  rw [hae] at hlo hhi; simp only [AllocEnv.image] at hlo hhi
  have a40 : alignSize 40 = 40 := by decide
  rw [a40] at hhi
  have q8 : (Q + 8#64).toNat = Q.toNat + 8 := toNat_add_ofNat (by omega)
  have q16 : (Q + 16#64).toNat = Q.toNat + 16 := toNat_add_ofNat (by omega)
  have q24 : (Q + 24#64).toNat = Q.toNat + 24 := toNat_add_ofNat (by omega)
  have q32 : (Q + 32#64).toNat = Q.toNat + 32 := toNat_add_ofNat (by omega)
  have ea : (2684362760#64 : Word).toNat = 2684362760 := rfl
  have s0 : (V.sp + 1336#64).toNat = V.sp.toNat + 1336 := sl_toNat hO (by decide)
  have s1 : (V.sp + 1344#64).toNat = V.sp.toNat + 1344 := sl_toNat hO (by decide)
  have s2 : (V.sp + 1352#64).toNat = V.sp.toNat + 1352 := sl_toNat hO (by decide)
  have s3 : (V.sp + 1360#64).toNat = V.sp.toNat + 1360 := sl_toNat hO (by decide)
  have s4 : (V.sp + 1368#64).toNat = V.sp.toNat + 1368 := sl_toNat hO (by decide)
  have s5 : (V.sp + 1376#64).toNat = V.sp.toNat + 1376 := sl_toNat hO (by decide)
  have hss := V.env.stat_le_stack
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  have hfo : FrameW (fun a => a.toNat = (2684362760#64 : Word).toNat ∨
      (Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + 40) ∨ FW V 0x538 0x568 a) m1 M' := by rw [hM]; frm8
  have hst : V.env.Static M' := V.env.static_frameW hst1 hfo fun a ha => by
    have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    rw [hae] at hwf; simp only [AllocEnv.image] at hwf
    rcases ha with ha | ha | ha
    · rw [ea] at ha; omega
    · omega
    · unfold FW at ha; omega
  obtain ⟨hB', hK⟩ := allocG hO (o := 0x538) (w0 := 0x538) (w1 := 0x568) (lo := 0x538) (hi := 0x568) (by decide)
    (by decide) le_rfl (by decide) le_rfl le_rfl hB hf1 hD
    (frameW_used hfo (by rw [hM]; rd8) fun a ha =>
      ha.elim (fun h => .inl ⟨h.1, by rw [a40]; exact h.2⟩) fun h => .inr (.inl h))
    hst (by rw [hM]; simp only [MachineState.code_setMem]; exact hcd1) h2
  have hlv : ∀ b ∈ bF ++ bv ++ [⟨q1.toNat, alignSize 16⟩] ++ [⟨Q1.toNat, alignSize 40⟩], b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hTB : TermBufH M' Q (constantRust gen) [⟨Q.toNat, alignSize 40⟩] :=
    ⟨([], gen), ⟨Q.toNat, alignSize 40⟩, [], rfl, rfl, rfl, rfl,
      T14.termAtH_const (w := 8#64) (by rw [hM]; rd8) (by rw [hM]; rd8; exact h25) (by rw [hM]; rd8)
        (by rw [limbs_gen, hM]; rd8; exact h24) (by rw [limbs_gen, hM]; rd8; rfl)⟩
  have hTa := hK.termBuf hT (by omega) fun b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hlv _ (List.mem_append_right _ (List.mem_singleton_self _))
    · exact hlv _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have k0 : M'.getMem (sl V.sp 0x538) = 1#64 := by show M'.getMem (V.sp + 1336#64) = _; rw [hM]; rd8; exact h18
  have k8 : M'.getMem (sl V.sp 0x540) = Q := by show M'.getMem (V.sp + 1344#64) = _; rw [hM]; rd8
  have t0 : M'.getMem (sl V.sp 0x550) = 1#64 := by show M'.getMem (V.sp + 1360#64) = _; rw [hM]; rd8; exact h18
  have t8 : M'.getMem (sl V.sp 0x558) = Q1 := by show M'.getMem (V.sp + 1368#64) = _; rw [hM]; rd8; exact h22
  refine ⟨q1, Q1, Q, hB', hE.keepG hK (fun o' h => by omega) fun b hb =>
      hlv b (List.mem_append_left _ (List.mem_append_left _ hb)), hR, h22', h23, by omega,
    T14.formAtH_of_termBuf hTB (by omega) k0 (by rw [sl_add8]; exact k8)
      (by rw [show sl V.sp 0x538 + 16#64 = sl V.sp 0x548 from addN _ _ _]
          show M'.getMem (V.sp + 1352#64) = _; rw [hM]; rd8; exact h18), k0, k8,
    T14.formAtH_of_termBuf hTa (by omega) t0 (by rw [sl_add8]; exact t8)
      (by rw [show sl V.sp 0x550 + 16#64 = sl V.sp 0x560 from addN _ _ _]
          show M'.getMem (V.sp + 1376#64) = _; rw [hM]; rd8; exact h18), t0, t8⟩

set_option rv_sym.heap true in
/-- **Labels 497 to 521**: `constant(GEN)`'s terms' 40 bytes allocated (halting on `Err`, the part's stop), its term
and header stored, the address's header, to `U3`. -/
theorem seg2 (hO : OkP V L need) {D : Nat} (hS : Stops V (D + cT10)) {bF bv : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : U2 V D bF bv r M g lv)
    (k : ∀ r M g lv, U3 V D bF bv r M g lv → At V 1044 r M) : At V 994 r M := by
  obtain ⟨q1, Q1, hB, hE, ⟨hAlc, h18, h19, h24, h25, h27, h26⟩, h22, hQ1, hT⟩ := hC
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hae := hO'.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO'.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO'.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 1336#64).toNat = V.sp.toNat + 0x538 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 1344#64).toNat = (V.sp + 1336#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 1352#64).toNat = (V.sp + 1336#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1044] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try
    (intro fr st r' m' h10 hacc
     have hn := AffErr.of_eq hret1_16 e8 (by assumption)
     refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
       hacc
     unfold Room at hr ⊢
     unfold cT10 prodP at hr
     rw [show (40#64 : Word).toNat = 40 from rfl]
     simp only [show GenF.Layouts.VecUsizeE.byteSize = 40 from rfl] at hr
     omega)
  all_goals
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
    have hq8 : ∀ k, k < 40 → (m1.getMem (V.sp + 1336#64) + BitVec.ofNat 64 k).toNat =
        (m1.getMem (V.sp + 1336#64)).toNat + k := fun k hk => toNat_add_ofNat (by omega)
    have q8 := hq8 8 (by decide)
    have q16 := hq8 16 (by decide)
    have q24 := hq8 24 (by decide)
    have q32 := hq8 32 (by decide)
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO'.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  refine k _ _ g' (⟨(m1.getMem (V.sp + 1336#64)).toNat, alignSize 40⟩ :: lv) ?_
  exact run2 hO' hB hE hQ1 hT hret1_14 hret1_15 hret1_17 hD h18 h22 h24 h25 rfl (Tactic.rf_get_x2 ..)
    ⟨⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18,
      (Tactic.rf_get_x19 ..).trans h19, (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x25 ..).trans h25,
      (Tactic.rf_get_x27 ..).trans h27, (Tactic.rf_get_x26 ..).trans h26⟩ ((Tactic.rf_get_x22 ..).trans h22)
    (Tactic.rf_get_x23 ..)

/-- **After `col`'s monomial and `E::pow`** (label 544): the count in `col`'s monomial at `q2` (in `s4`), `GEN^1`
in `s8` and `s9`. -/
def U4 (V : Ent) (D : Nat) (bF bv : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) :
    Prop :=
  ∃ q1 Q1 Q q2 : Word, Base V.env V.sp V.R0 V.m0 V.live V.τ
      (D + alignSize 16 + alignSize 40 + alignSize 40 + alignSize 8)
      (bF ++ bv ++ [⟨q1.toNat, alignSize 16⟩] ++ [⟨Q1.toNat, alignSize 40⟩] ++ [⟨Q.toNat, alignSize 40⟩] ++
        [⟨q2.toNat, alignSize 8⟩]) r M g lv ∧
    EK V 1 0 bF bv M ∧ Alc r ∧ r .x18 = 1#64 ∧ r .x19 = 0#64 ∧ r .x27 = sl V.sp 0x520 ∧
    r .x26 = BitVec.ofNat 64 (kCount 1 0) ∧ r .x22 = Q1 ∧ r .x23 = Q ∧ r .x20 = q2 ∧
    r .x24 = (ePow (2#64, 0#64) 1#64).1 ∧ r .x25 = (ePow (2#64, 0#64) 1#64).2 ∧
    M.getMem q2 = BitVec.ofNat 64 (kCount 1 0) ∧
    FormAtH M (sl V.sp 0x538) (constantRust gen) [⟨Q.toNat, alignSize 40⟩] ∧ M.getMem (sl V.sp 0x538) = 1#64 ∧
    M.getMem (sl V.sp 0x540) = Q ∧
    FormAtH M (sl V.sp 0x550) (kAddr 1 0) [⟨Q1.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 16⟩] ∧
    M.getMem (sl V.sp 0x550) = 1#64 ∧ M.getMem (sl V.sp 0x558) = Q1

set_option rv_sym.heap true in
/-- **Labels 522 to 543**: `col`'s monomial's 8 bytes allocated (halting on `Err`, the part's stop), the count
stored in it, `E::pow(GEN, 1)`, to `U4`. -/
theorem seg3 (hO : OkP V L need) {D : Nat} (hS : Stops V (D + cT10)) {bF bv : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : U3 V D bF bv r M g lv)
    (k : ∀ r M g lv, U4 V D bF bv r M g lv → At V 1088 r M) : At V 1044 r M := by
  obtain ⟨q1, Q1, Q, hB, hE, ⟨hAlc, h18, h19, -, -, h27, h26⟩, h22, h23, -, hK0, k0, k8, hA, p0, p8⟩ := hC
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hae := hO'.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO'.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  obtain ⟨nP, hP, hnP⟩ := hO'.callees.pow
  have hH := hO'.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 240#64).toNat = V.sp.toNat + 0xf0 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 248#64).toNat = (V.sp + 240#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 256#64).toNat = (V.sp + 240#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1088] with [hL, hnP] using [ha, hP, hH]
  · exact hB.static
  all_goals try
    (intro fr st r' m' h10 hacc
     have hn := AffErr.of_eq hret1_16 e8 (by assumption)
     refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
       hacc
     unfold Room at hr ⊢
     unfold cT10 prodP colP at hr
     rw [show (8#64 : Word).toNat = 8 from rfl]
     simp only [show GenF.Layouts.VecUsizeE.byteSize = 40 from rfl] at hr
     omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 240#64) rfl
    have hD := hN.done (V.sp + 256#64) e16
    subst hq
    simp only [show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a8 : alignSize 8 = 16 := by decide
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO'.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  have hf2 : FrameW (fun a => ((m1.getMem (V.sp + 240#64)).toNat ≤ a.toNat ∧
      a.toNat < (m1.getMem (V.sp + 240#64)).toNat + alignSize 8) ∨ FW V 0xf0 0xf0 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat))
      (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (V.sp + 256#64))) m2 :=
    FrameW.trans ((FrameW.refl _ _).setMem (.inl ⟨by omega, by omega⟩)) hret2_14 fun a ha => by
      rcases ha with h | h; exact .inr (.inr h); exact h.elim
  obtain ⟨hB', hK⟩ := allocG hO' (o := 0xf0) (w0 := 0xf0) (w1 := 0xf0) (lo := 0xf0) (hi := 0x108) (by decide)
    (by decide) le_rfl (by decide) le_rfl (by decide) hB hret1_14 hD hf2 hret2_15
    (hret2_18.trans (by simp only [MachineState.code_setMem, hret1_17])) (Tactic.rf_get_x2 ..)
  have hlv : ∀ b ∈ bF ++ bv ++ [⟨q1.toNat, alignSize 16⟩] ++ [⟨Q1.toNat, alignSize 40⟩] ++
      [⟨Q.toNat, alignSize 40⟩], b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hP' : ∀ o', (0xf0 ≤ o' ∧ o' < 0xf0 + 24) ∨ (0xf0 ≤ o' ∧ o' < 0xf0) →
      (0xc0 ≤ o' ∧ o' < 0x120) ∨ (0x538 ≤ o' ∧ o' < 0x568) := fun o' h => by omega
  have hst : ¬ StackW V.env V.sp (fun _ => False) (m1.getMem (V.sp + 240#64)) := by
    rintro (⟨h1, -⟩ | h); omega; exact h
  refine k _ _ g' (⟨(m1.getMem (V.sp + 240#64)).toNat, alignSize 8⟩ :: lv) ⟨q1, Q1, Q, m1.getMem (V.sp + 240#64),
    hB', hE.keepG hK hP' fun b hb =>
      hlv b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))),
    ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x19 ..).trans h19,
    (Tactic.rf_get_x27 ..).trans h27, (Tactic.rf_get_x26 ..).trans h26, (Tactic.rf_get_x22 ..).trans h22,
    (Tactic.rf_get_x23 ..).trans h23, Tactic.rf_get_x20 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 .., ?_,
    hK.form (by decide) (fun o' h => by omega) hK0 (fun b hb => hlv b (by
      simp only [List.mem_singleton] at hb; subst hb; exact List.mem_append_right _ (List.mem_singleton_self _))),
    (hK.1 _ (by decide) (by omega)).trans k0, (hK.1 _ (by decide) (by omega)).trans k8,
    hK.form (by decide) (fun o' h => by omega) hA (fun b hb => hlv b (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))),
    (hK.1 _ (by decide) (by omega)).trans p0, (hK.1 _ (by decide) (by omega)).trans p8⟩
  rw [hret2_14 _ hst, MachineState.getMem_setMem_eq, h26]

/-- **`counted`'s call** (label 573) from its arguments in place: `constant(GEN)` at `sp + 0x538`, the address at
`sp + 0x550`, `col(count, 1)` at `sp + 0xf0`, to `CC1`. -/
theorem call4 (hO : OkP V L need) {D : Nat} (hS : Stops V (D + cT10)) (k : From V (V.on CC1 (D + cT10) 0) 1148)
    {bF bv : List Hole} {q1 Q1 Q q2 Q2 : Word} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ
      (D + alignSize 16 + alignSize 40 + alignSize 40 + alignSize 8 + alignSize 40)
      (bF ++ bv ++ [⟨q1.toNat, alignSize 16⟩] ++ [⟨Q1.toNat, alignSize 40⟩] ++ [⟨Q.toNat, alignSize 40⟩] ++
        [⟨q2.toNat, alignSize 8⟩] ++ [⟨Q2.toNat, alignSize 40⟩]) r M g lv)
    (hE : EK V 1 0 bF bv M) (hK0 : FormAtH M (sl V.sp 0x538) (constantRust gen) [⟨Q.toNat, alignSize 40⟩])
    (k0 : M.getMem (sl V.sp 0x538) = 1#64) (k8 : M.getMem (sl V.sp 0x540) = Q)
    (hA : FormAtH M (sl V.sp 0x550) (kAddr 1 0) [⟨Q1.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 16⟩])
    (p0 : M.getMem (sl V.sp 0x550) = 1#64) (p8 : M.getMem (sl V.sp 0x558) = Q1)
    (hCt : FormAtH M (sl V.sp 0xf0) (colRust (kCount 1 0) 1) [⟨Q2.toNat, alignSize 40⟩, ⟨q2.toNat, alignSize 8⟩])
    (hAlc : Alc r) (h18 : r .x18 = 1#64) (h19 : r .x19 = 0#64) (h22 : r .x22 = Q1) (h23 : r .x23 = Q)
    (h27 : r .x27 = sl V.sp 0x520)
    (h10 : r .x10 = sl V.sp 0x4c0) (h11 : r .x11 = sl V.sp 0x538) (h12 : r .x12 = sl V.sp 0xf0)
    (h13 : r .x13 = BitVec.ofNat 64 (kCount 1 0)) (h14 : r .x14 = sl V.sp 0x508) (h15 : r .x15 = 2#64)
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[1147]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.counted.idx) : At V 1147 r M := by
  have hO' := hO.toOk
  have hfr := hO'.fr
  have eD : D + alignSize 16 + alignSize 40 + alignSize 40 + alignSize 8 + alignSize 40 +
      countedP (kfCell 1 0).push.length (kfCell 1 0).pull.length [constantRust gen, kAddr 1 0] (kCounter 1 0)
        (kCount 1 0) (kLimbs 1 0) = D + cT10 := by
    unfold cT10 prodP colP; simp only [show GenF.Layouts.VecUsizeE.byteSize = 40 from rfl]; omega
  obtain ⟨hcc, hF, hSS, hLT, ⟨b0, b1, hv0, hv1, rfl⟩, hT⟩ := hE
  have e1 := sl_toNat hO' (o := 0x538) (by decide)
  have e2 := sl_toNat hO' (o := 0x508) (by decide)
  refine counted_call hO (f := kfCell 1 0) (pre := [constantRust gen, kAddr 1 0]) (counter := kCounter 1 0)
    (suffix := kLimbs 1 0) (cnt := kCount 1 0)
    (Bo := (b0 ++ b1) ++ ([⟨Q.toNat, alignSize 40⟩] ++ [⟨Q1.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 16⟩]))
    (bF := bF) (cbs := [⟨Q2.toNat, alignSize 40⟩, ⟨q2.toNat, alignSize 8⟩]) eD.le hS hB ?_ hi hc (o := 0x4c0)
    (op := 0x538) (oc := 0xf0) (os := 0x508)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [T14.kLimbs_length]; decide) (by decide) h10 h11 h12
    (by rw [h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (T14.kCount_lt hcc)]) h14 (by rw [h15, T14.kLimbs_length]) hF
    rfl (T14.slice2 (by rw [e1]; omega) hK0
      (by rw [show sl V.sp 0x538 + 24#64 = sl V.sp 0x550 from addN _ _ _]; exact hA))
    (fun b hb => List.mem_append_right _ hb) hCt
    (T14.slice2 (by rw [e2]; omega) hv0
      (by rw [show sl V.sp 0x508 + 24#64 = sl V.sp 0x520 from addN _ _ _]; exact hv1))
    (fun b hb => List.mem_append_left _ hb) fun r' M' g' lv' bs hB' hF' habi hK => ?_
  · refine List.perm_iff_count.2 fun a => ?_
    simp only [List.count_append, List.count_cons, List.count_nil]; omega
  rw [eD] at hB'
  obtain ⟨-, a8', a9', a18, a19, -, -, a22, a23, -, -, -, a27⟩ := habi
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hSS
  have kk : ∀ o', o' < 0x600 → (o' < 0x4c0 ∨ 0x4f0 ≤ o') → M'.getMem (sl V.sp o') = M.getMem (sl V.sp o') :=
    fun o' h1 h2 => hK.1 o' h1 (by omega)
  refine k r' M' g' lv' ⟨b0 ++ b1, [⟨Q.toNat, alignSize 40⟩], [⟨Q1.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 16⟩],
    ⟨by decide, hcc, bs, base_perm hB' ?_, ⟨a9'.trans hAlc.1, a8'.trans hAlc.2⟩, a18.trans h18, a19.trans h19,
    by rw [kfCell_succ 1 0 (by decide)]; exact hF',
    ⟨(kk _ (by decide) (by omega)).trans s1, (kk _ (by decide) (by omega)).trans s2,
      (kk _ (by decide) (by omega)).trans s3, (kk _ (by decide) (by omega)).trans s4,
      (kk _ (by decide) (by omega)).trans s5, (kk _ (by decide) (by omega)).trans s6,
      optU_keep (kk _ (by decide) (by omega)) (by rw [sl_add8]; exact kk _ (by decide) (by omega)) s7⟩,
    laneTabs_keep (fun o' h1 h2 => kk o' (by omega) (by omega)) hLT,
    fun t h1 h2 => sideTup_keep (fun o' h3 h4 => kk o' (by omega) (by omega)) (hT t h1 h2)⟩,
    a27.trans h27, fun h => absurd rfl h,
    ⟨b0, b1, hK.form (by decide) (by decide) hv0 fun b hb => List.mem_append_left _ (List.mem_append_left _ hb),
      hK.form (by decide) (by decide) hv1 fun b hb => List.mem_append_left _ (List.mem_append_right _ hb), rfl⟩,
    hK.form (by decide) (by decide) hK0 (fun b hb => List.mem_append_right _ (List.mem_append_left _ hb)),
    (kk _ (by decide) (by omega)).trans k0,
    a23.trans (h23.trans (k8.symm.trans (kk _ (by decide) (by omega)).symm)),
    hK.form (by decide) (by decide) hA (fun b hb => List.mem_append_right _ (List.mem_append_right _ hb)),
    (kk _ (by decide) (by omega)).trans p0,
    a22.trans (h22.trans (p8.symm.trans (kk _ (by decide) (by omega)).symm))⟩
  refine List.perm_iff_count.2 fun a => ?_
  simp only [List.count_append, List.count_cons, List.count_nil]; omega

/-- **`counted`'s arguments from labels 544 to 572's run**: the terms' block allocated at `Q2`, `col`'s term
stored in it, its header at `sp + 0xf0`. -/
theorem run4 (hO : OkP V L need) {D : Nat} (hS : Stops V (D + cT10)) (k : From V (V.on CC1 (D + cT10) 0) 1148)
    {bF bv : List Hole} {q1 Q1 Q q2 : Word} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16 + alignSize 40 + alignSize 40 + alignSize 8)
      (bF ++ bv ++ [⟨q1.toNat, alignSize 16⟩] ++ [⟨Q1.toNat, alignSize 40⟩] ++ [⟨Q.toNat, alignSize 40⟩] ++
        [⟨q2.toNat, alignSize 8⟩]) r M g lv)
    (hE : EK V 1 0 bF bv M) (hm : M.getMem q2 = BitVec.ofNat 64 (kCount 1 0))
    (hK0 : FormAtH M (sl V.sp 0x538) (constantRust gen) [⟨Q.toNat, alignSize 40⟩])
    (k0 : M.getMem (sl V.sp 0x538) = 1#64) (k8 : M.getMem (sl V.sp 0x540) = Q)
    (hA : FormAtH M (sl V.sp 0x550) (kAddr 1 0) [⟨Q1.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 16⟩])
    (p0 : M.getMem (sl V.sp 0x550) = 1#64) (p8 : M.getMem (sl V.sp 0x558) = Q1)
    {m1 : MachineState} {Q2 v : Word} {g' : LHeap}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 240#64 ∨ a = V.sp + 240#64 + 8 ∨
      a = V.sp + 240#64 + 16) M m1) (hst1 : V.env.Static m1) (hcd1 : m1.code = M.code)
    (hD : Auto.AllocNew V.env g lv (V.τ + (D + alignSize 16 + alignSize 40 + alignSize 40 + alignSize 8)) 40 8
      Q2.toNat g' (m1.setMem 2684362760#64 v))
    {M' : MachineState} (hM : M' = (((((((((m1.setMem (Q2 + 32#64) (r .x25)).setMem 2684362760#64 v).setMem Q2
      (r .x18)).setMem (Q2 + 8#64) (r .x20)).setMem (Q2 + 16#64) (r .x18)).setMem (Q2 + 24#64) (r .x24)).setMem
      (V.sp + 240#64) (r .x18)).setMem (V.sp + 248#64) Q2).setMem (V.sp + 256#64) (r .x18)))
    (h18 : r .x18 = 1#64) (h20 : r .x20 = q2) (h24 : r .x24 = (ePow (2#64, 0#64) 1#64).1)
    (h25 : r .x25 = (ePow (2#64, 0#64) 1#64).2)
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hAlc : Alc r') (h18' : r' .x18 = 1#64)
    (h19 : r' .x19 = 0#64) (h22 : r' .x22 = Q1) (h23 : r' .x23 = Q) (h27 : r' .x27 = sl V.sp 0x520)
    (h10 : r' .x10 = sl V.sp 0x4c0) (h11 : r' .x11 = sl V.sp 0x538) (h12 : r' .x12 = sl V.sp 0xf0)
    (h13 : r' .x13 = BitVec.ofNat 64 (kCount 1 0)) (h14 : r' .x14 = sl V.sp 0x508) (h15 : r' .x15 = 2#64)
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[1147]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r' tgt = some L.counted.idx) : At V 1147 r' M' := by
  have hO' := hO.toOk
  have hfr := hO'.fr
  have hlo := hD.lo
  have hhi := hD.hi
  have hae := hO'.fx.hae
  rw [hae] at hlo hhi; simp only [AllocEnv.image] at hlo hhi
  have a40 : alignSize 40 = 40 := by decide
  have a8 : alignSize 8 = 16 := by decide
  rw [a40] at hhi
  have q8 : (Q2 + 8#64).toNat = Q2.toNat + 8 := toNat_add_ofNat (by omega)
  have q16 : (Q2 + 16#64).toNat = Q2.toNat + 16 := toNat_add_ofNat (by omega)
  have q24 : (Q2 + 24#64).toNat = Q2.toNat + 24 := toNat_add_ofNat (by omega)
  have q32 : (Q2 + 32#64).toNat = Q2.toNat + 32 := toNat_add_ofNat (by omega)
  have ea : (2684362760#64 : Word).toNat = 2684362760 := rfl
  have s0 : (V.sp + 240#64).toNat = V.sp.toNat + 240 := sl_toNat hO' (by decide)
  have s1 : (V.sp + 248#64).toNat = V.sp.toNat + 248 := sl_toNat hO' (by decide)
  have s2 : (V.sp + 256#64).toNat = V.sp.toNat + 256 := sl_toNat hO' (by decide)
  have hss := V.env.stat_le_stack
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  have hfo : FrameW (fun a => a.toNat = (2684362760#64 : Word).toNat ∨
      (Q2.toNat ≤ a.toNat ∧ a.toNat < Q2.toNat + 40) ∨ FW V 0xf0 0x108 a) m1 M' := by rw [hM]; frm8
  have hst : V.env.Static M' := V.env.static_frameW hst1 hfo fun a ha => by
    have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after (hB.code)).callee (by omega)
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    rw [hae] at hwf; simp only [AllocEnv.image] at hwf
    rcases ha with ha | ha | ha
    · rw [ea] at ha; omega
    · omega
    · unfold FW at ha; omega
  obtain ⟨hB', hK⟩ := allocG hO' (o := 0xf0) (w0 := 0xf0) (w1 := 0x108) (lo := 0xf0) (hi := 0x108) (by decide)
    (by decide) le_rfl le_rfl le_rfl le_rfl hB hf1 hD
    (frameW_used hfo (by rw [hM]; rd8) fun a ha =>
      ha.elim (fun h => .inl ⟨h.1, by rw [a40]; exact h.2⟩) fun h => .inr (.inl h))
    hst (by rw [hM]; simp only [MachineState.code_setMem]; exact hcd1) h2
  have hlv : ∀ b ∈ bF ++ bv ++ [⟨q1.toNat, alignSize 16⟩] ++ [⟨Q1.toNat, alignSize 40⟩] ++
      [⟨Q.toNat, alignSize 40⟩] ++ [⟨q2.toNat, alignSize 8⟩], b ∈ lv :=
    fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbq2 : (⟨q2.toNat, alignSize 8⟩ : Hole) ∈ lv := hlv _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hq2 := blk_heap hO' hB.heap.1 hbq2
  simp only [a8] at hq2
  have hP : ∀ o', (0xf0 ≤ o' ∧ o' < 0xf0 + 24) ∨ (0xf0 ≤ o' ∧ o' < 0x108) →
      (0xc0 ≤ o' ∧ o' < 0x120) ∨ (0x538 ≤ o' ∧ o' < 0x568) := fun o' h => by omega
  have hm' := (hK.2 _ hbq2 q2 (by simp only [Hole.Mem, Hole.stop, a8]; omega)).trans hm
  have hCt : FormAtH M' (sl V.sp 0xf0) (colRust (kCount 1 0) 1)
      [⟨Q2.toNat, alignSize 40⟩, ⟨q2.toNat, alignSize 8⟩] := by
    rw [a40]
    refine formAtH_single (ms := [kCount 1 0]) (c := gpowRust (BitVec.ofNat 64 1)) rfl rfl rfl (by simp)
      (by simp; omega) (by omega) (by show M'.getMem (V.sp + 240#64) = _; rw [hM]; rd8; exact h18)
      (by rw [sl_add8]; show M'.getMem (V.sp + 248#64) = _; rw [hM]; rd8)
      (by rw [addN]; show M'.getMem (V.sp + 256#64) = _; rw [hM]; rd8; exact h18)
      (by rw [hM]; rd8; exact h18) (by rw [hM]; rd8; exact h20) (by rw [hM]; rd8; exact h18)
      (by rw [limbs_gpowRust, hM]; rd8; exact h24) (by rw [limbs_gpowRust, hM]; rd8; exact h25) fun j hj => ?_
    obtain rfl : j = 0 := by simpa using hj
    refine ⟨T14.kCount_lt hE.1, ?_⟩
    simp only [Nat.mul_zero, List.getElem_cons_zero]
    rw [show q2 + BitVec.ofNat 64 0 = q2 from BitVec.add_zero q2]
    exact hm'
  exact call4 hO hS k hB' (hE.keepG hK hP fun b hb =>
      hlv b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))))
    (hK.form (by decide) (fun o' h => by omega) hK0 fun b hb => hlv b (by
      simp only [List.mem_singleton] at hb; subst hb
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))
    ((hK.1 _ (by decide) (by omega)).trans k0) ((hK.1 _ (by decide) (by omega)).trans k8)
    (hK.form (by decide) (fun o' h => by omega) hA fun b hb => hlv b (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_singleton_self _))))))
    ((hK.1 _ (by decide) (by omega)).trans p0) ((hK.1 _ (by decide) (by omega)).trans p8)
    hCt hAlc h18' h19 h22 h23 h27 h10 h11 h12 h13 h14 h15 hi hc

set_option rv_sym.heap true in
/-- **Labels 544 to 573**: `col`'s terms' 40 bytes allocated (halting on `Err`, the part's stop), its term and
header stored at `sp + 0xf0`, `counted`'s arguments; then the call, to `CC1`. -/
theorem seg4 (hO : OkP V L need) {D : Nat} (hS : Stops V (D + cT10)) {bF bv : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : U4 V D bF bv r M g lv)
    (k : From V (V.on CC1 (D + cT10) 0) 1148) : At V 1088 r M := by
  obtain ⟨q1, Q1, Q, q2, hB, hE, hAlc, h18, h19, h27, h26, h22, h23, h20, h24, h25, hm, hK0, k0, k8, hA, p0, p8⟩ :=
    hC
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hae := hO'.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO'.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO'.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 240#64).toNat = V.sp.toNat + 0xf0 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 248#64).toNat = (V.sp + 240#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 256#64).toNat = (V.sp + 240#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1147] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try
    (intro fr st r' m' h10 hacc
     have hn := AffErr.of_eq hret1_16 e8 (by assumption)
     refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
       hacc
     unfold Room at hr ⊢
     unfold cT10 prodP colP at hr
     rw [show (40#64 : Word).toNat = 40 from rfl]
     simp only [show GenF.Layouts.VecUsizeE.byteSize = 40 from rfl] at hr
     omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 240#64) rfl
    have hD := hN.done (V.sp + 256#64) e16
    subst hq
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a40 : alignSize 40 = 40 := by decide
    have hq8 : ∀ k, k < 40 → (m1.getMem (V.sp + 240#64) + BitVec.ofNat 64 k).toNat =
        (m1.getMem (V.sp + 240#64)).toNat + k := fun k hk => toNat_add_ofNat (by omega)
    have q8 := hq8 8 (by decide)
    have q16 := hq8 16 (by decide)
    have q24 := hq8 24 (by decide)
    have q32 := hq8 32 (by decide)
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO'.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  exact run4 hO hS k hB hE hm hK0 k0 k8 hA p0 p8 hret1_14 hret1_15 hret1_17 hD rfl h18 h20 h24 h25
    (Tactic.rf_get_x2 ..) ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩ ((Tactic.rf_get_x18 ..).trans h18)
    ((Tactic.rf_get_x19 ..).trans h19) ((Tactic.rf_get_x22 ..).trans h22) ((Tactic.rf_get_x23 ..).trans h23)
    ((Tactic.rf_get_x27 ..).trans h27) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
    ((Tactic.rf_get_x13 ..).trans h26) (Tactic.rf_get_x14 ..) (Tactic.rf_get_x15 ..) (by body_at)
    (callee_site hL.counted hL.s27 (Tactic.rf_get_x1 ..))

end T10

/-- **T10**: from `CV` on side 1's cell 0 at label 410 to `CC1` at label 574. -/
theorem gT10 : GT10 cT10 := by
  intro V L need hO D hS k r M g lv hC
  obtain ⟨bv, ⟨-, hcc, bF, hB, -, -, h19, hF, hSS, hLT, hT⟩, ⟨hAlc, h18, h24, h25, h27⟩, h26, hV⟩ := hC
  exact T10.seg0 hO hS hB ⟨hcc, hF, hSS, hLT, hV, hT⟩ ⟨hAlc, h18, h19, h24, h25, h27, h26⟩
    fun r M g lv h => T10.seg1 hO hS h fun r M g lv h => T10.seg2 hO hS h fun r M g lv h =>
      T10.seg3 hO hS h fun r M g lv h => T10.seg4 hO hS h k

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT10
