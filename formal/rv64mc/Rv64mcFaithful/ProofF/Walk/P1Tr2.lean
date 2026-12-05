/-
  Rv64mcFaithful.ProofF.Walk.P1Tr2

  **P1's third segment** (labels 126 to 145): the rest of the inlined `Transcript::new`: the permuted state copied
  into the sponge, the queue zeroed (`memset`), the proof reference and the ground tag stored, the sponge copied into
  the transcript at `sp + 0xf8` (`memcpy`), the offsets and `checked` stored, to `S146`, where the transcript is the
  Model's `walkT0` (`tr_new`).

  ## Main definitions

  * `S146`

  ## Main results

  * `tr_new`, `seg2`
-/

import Rv64mcFaithful.ProofF.Walk.P1Tr
import Rv64mc.Proof.Transcript.SpongeNewP
import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Layout.Tables (getMem_sl_ne)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The transcript `Transcript::new` leaves at `sp + 0xf8`**: from its words, the state at `sp + 0x110`. -/
theorem tr_new (hO : Ok V L need) {M : MachineState}
    (hs : WordsAt M (V.sp + 272#64) (Model.keccakFRust (Model.newLanes V.bc.fiatShamirIv V.pi)))
    (hg : M.getMem (V.sp + 248#64) = 0#64) (hn : M.getMem (V.sp + 568#64) = 0#64)
    (hq : M.getMem (V.sp + 576#64) = V.R0 .x13) (ho : M.getMem (V.sp + 584#64) = 0#64)
    (hoo : M.getMem (V.sp + 592#64) = 0#64) (hc : M.getByte (V.sp + 600#64) = 1#8)
    (hpf : ProofAtH V.env M (V.R0 .x13) V.pf V.pbs) :
    TranscriptAtH V.env M (V.sp + 248#64) (walkT0 V.bc V.pi V.pf) V.pbs := by
  have hfr := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have e := hO.sl_toNat (o := 248) (by decide)
  have hq13 := hO.fx.pre.2.2.2.2.2.1
  rw [hO.fx.r0sp] at hq13
  unfold OnCallerStack at hq13
  have hpa : proofAddr M (V.sp + 248#64) = V.R0 .x13 := by
    unfold proofAddr; rw [addK_addK]; exact hq
  have hlen := length_keccakF (Rv64mc.Proof.Transcript.newLanes_length V.bc.fiatShamirIv V.pi)
  refine ⟨by rw [e]; omega, by rw [e]; simp only [GenF.Layouts.Transcript.byteSize]; omega, Nat.zero_le _,
    Nat.zero_le _, ⟨?_, ⟨?_, by simp [walkT0, Model.SpongeRust.new], by simp [walkT0, Model.SpongeRust.new]⟩, ?_,
      ?_, ?_, ?_⟩, by rw [hpa]; exact hpf, ?_, ?_, ?_, ?_⟩
  · simp only [GenF.Layouts.Transcript.sponge, Rv64mc.Layouts.Sponge.byteAlign, BitVec.add_zero, e]; omega
  · simp only [walkT0, Rv64mc.Proof.Transcript.SpongeNewP.new_state]; exact hlen
  · simp only [walkT0, Rv64mc.Proof.Transcript.SpongeNewP.new_state, addK_addK]; exact hs
  · simp only [walkT0, Model.SpongeRust.new, List.take_zero]
    exact fun k h => absurd h (Nat.not_lt_zero _)
  · simp only [walkT0, Model.SpongeRust.new, addK_addK]; exact hn
  · simp only [walkT0, Model.SpongeRust.new, addK_addK, Rv64mc.Spec.Transcript.OptionEAt]; exact hg
  · rw [hpa]; simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize, e]; omega
  · simp only [walkT0, addK_addK]; exact ho
  · simp only [walkT0, addK_addK]; exact hoo
  · simp only [walkT0, addK_addK]; exact hc

/-- **Label 146**: the transcript at `sp + 0xf8` the Model's `walkT0`, its proof reference the entry's `a3`; the
registers `S126`'s. -/
def S146 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = V.sp ∧ r .x18 = V.R0 .x11 ∧ r .x23 = V.R0 .x10 ∧
    r .x19 = Cut.pw V.pi 0 ∧ r .x20 = Cut.pw V.pi 1 ∧ r .x22 = Cut.pw V.pi 2 ∧ r .x24 = Cut.pw V.pi 3 ∧
    TranscriptAtH V.env M (V.sp + 248#64) (walkT0 V.bc V.pi V.pf) V.pbs ∧ M.getMem (V.sp + 576#64) = V.R0 .x13 ∧
    Cut.Saved V.R0 M ∧ SW V V.m0 M ∧ M.code = V.m0.code

set_option rv_sym.heap true in
/-- **Labels 126 to 145**: the state copied to `sp + 0x428`, the queue zeroed, the proof reference and the ground
tag stored, the sponge copied into the transcript, the offsets and `checked` stored, to `S146`. -/
theorem seg2 (hO : Ok V L need) (k : ∀ r M, S146 V r M → At V 292 r M) (r : Reg → Word) (M : MachineState)
    (hS : S126 V r M) : At V 252 r M := by
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.frn
  obtain ⟨nS, hms, hnS⟩ := hO.callees.memset
  obtain ⟨nC, hmc, hnC⟩ := hO.callees.memcpy
  obtain ⟨h2, h8, h9, h18, h23, h19, h20, h22, h24, hlw, hsv, hsw, hcd⟩ := hS
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hcd
  have hst : V.env.Static M := V.env.static_frameW hO.pre.1.2.2.1 hsw fun a hw => by
    have := V.env.layout; omega
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [292] with [hL, hnS, hnC] using [hms, hmc]
  all_goals try exact hO.readOk (by decide) (by decide)
  have hlen := length_keccakF (Rv64mc.Proof.Transcript.newLanes_length V.bc.fiatShamirIv V.pi)
  have e1064 := hO.sl_toNat (o := 1064) (by decide)
  have e1264 := hO.sl_toNat (o := 1264) (by decide)
  have e472 := hO.sl_toNat (o := 472) (by decide)
  have e256 := hO.sl_toNat (o := 256) (by decide)
  have e272 := hO.sl_toNat (o := 272) (by decide)
  have al600 := hO.align_sl (o := 600) (by decide) (by decide)
  have hA : WordsAt m1 (V.sp + 1064#64) (Model.keccakFRust (Model.newLanes V.bc.fiatShamirIv V.pi)) :=
    Rv64mc.Proof.Transcript.SpongeNewP.words_of_copy (by rw [e1064]; omega) (by rw [e1264]; omega)
      (by rw [e1064, hlen]; omega) hlw fun j hj => hret1_16 j (by
        rw [show (200#64).toNat = 200 from rfl]; rw [hlen] at hj; omega)
  have hB : WordsAt ((m2.setMem (V.sp + 576#64) (r .x9)).setMem (V.sp + 248#64) 0#64) (V.sp + 1064#64)
      (Model.keccakFRust (Model.newLanes V.bc.fiatShamirIv V.pi)) := words_keep hA fun j hj => by
    rw [hlen] at hj
    have ea : (V.sp + BitVec.ofNat 64 (1064 + 8 * j)).toNat = V.sp.toNat + (1064 + 8 * j) := hO.sl_toNat (by omega)
    rw [addK_addK, getMem_sl_ne (ofNat_ne (by omega) (by omega) (by omega)),
      getMem_sl_ne (ofNat_ne (by omega) (by omega) (by omega))]
    exact hret2_14 _ fun h => by simp only [StackW, ea, e472, BitVec.toNat_ofNat] at h; omega
  have hC : WordsAt m3 (V.sp + 272#64) (Model.keccakFRust (Model.newLanes V.bc.fiatShamirIv V.pi)) :=
    Rv64mc.Proof.Transcript.SpongeNewP.words_of_copy (by rw [e272]; omega) (by rw [e1064]; omega)
      (by rw [e272, hlen]; omega) hB fun j hj => by
        rw [hlen] at hj
        have h := hret3_16 (j + 16) (by rw [show (216#64).toNat = 216 from rfl]; omega)
        rw [addK_addK, addK_addK, show 256 + (j + 16) = 272 + j by omega,
          show 1048 + (j + 16) = 1064 + j by omega] at h
        rw [addK_addK, addK_addK]; exact h
  have ne600 : ∀ {o : Nat}, o < 0x620 → o ≠ 600 →
      V.sp + BitVec.ofNat 64 o ≠ alignToDword (V.sp + 600#64) := fun ho h => by
    rw [al600]; exact hO.sl_ne ho (by decide) h
  have hk3 : ∀ {o : Nat}, o < 0x620 → (o < 256 ∨ 472 ≤ o) →
      m3.getMem (V.sp + BitVec.ofNat 64 o) =
        ((m2.setMem (V.sp + 576#64) (r .x9)).setMem (V.sp + 248#64) 0#64).getMem (V.sp + BitVec.ofNat 64 o) :=
    fun ho h => hret3_14 _ fun hw => by
      simp only [StackW, hO.sl_toNat ho, e256, BitVec.toNat_ofNat] at hw; omega
  -- the frame: every write of the segment below `sp + 0x5b8`
  have hfm : FrameW (fun a => V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8) M
      (((m3.setMem (V.sp + 584#64) 0#64).setMem (V.sp + 592#64) 0#64).setByte (V.sp + 600#64)
        (BitVec.truncate 8 (r .x8))) := by
    have f1 : FrameW (fun a => V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8) M m1 :=
      FrameW.mono hret1_14 fun a h => by simp only [StackW, e1064, BitVec.toNat_ofNat] at h; omega
    have f2 := f1.trans hret2_14 fun a h => by simp only [StackW, e472, BitVec.toNat_ofNat] at h; omega
    have hw : ∀ {o : Nat}, o < 0x5b8 →
        V.env.stackLimit.toNat ≤ (V.sp + BitVec.ofNat 64 o).toNat ∧
          (V.sp + BitVec.ofNat 64 o).toNat < V.sp.toNat + 0x5b8 := fun ho =>
      ⟨(hO.sw_sl (by omega)).1, by rw [hO.sl_toNat (by omega)]; omega⟩
    have f3 : FrameW (fun a => V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8) M
        ((m2.setMem (V.sp + 576#64) (r .x9)).setMem (V.sp + 248#64) 0#64) :=
      (f2.setMem (hw (by decide))).setMem (hw (by decide))
    have f4 := f3.trans hret3_14 fun a h => by simp only [StackW, e256, BitVec.toNat_ofNat] at h; omega
    exact ((f4.setMem (hw (by decide))).setMem (hw (by decide))).setByte (by rw [al600]; exact hw (by decide))
  have hsw' := hsw.call hfm fun a ha => ⟨ha.1, by omega⟩
  have hpre := hO.fx.pre
  have hq13 := hpre.2.2.2.2.2.1
  rw [hO.fx.r0sp] at hq13
  unfold OnCallerStack at hq13
  have hpf : ProofAtH V.env _ (V.R0 .x13) V.pf V.pbs :=
    ProofAtH.keep hpre.2.2.2.2.2.2.2.2.2.2.2.2.1 hsw'
      (fun x h1 h2 hw => by simp only [GenF.Layouts.Proof.byteSize] at h2 hq13; omega)
      fun b hb x h1 h2 hw => by
        have hh := (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 b (List.mem_append_right _ hb)).2
        have := V.env.layout
        unfold InHeapB at hh; omega
  have hq : (((m3.setMem (V.sp + 584#64) 0#64).setMem (V.sp + 592#64) 0#64).setByte (V.sp + 600#64)
      (BitVec.truncate 8 (r .x8))).getMem (V.sp + 576#64) = V.R0 .x13 := by
    rw [getMem_setByte_ne (ne600 (by decide) (by decide)), getMem_sl_ne (by decide), getMem_sl_ne (by decide),
      hk3 (by decide) (by decide), getMem_sl_ne (by decide), MachineState.getMem_setMem_eq, h9]
  refine k _ _ ⟨Tactic.rf_get_x2 .., (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x23 ..).trans h23,
    (Tactic.rf_get_x19 ..).trans h19, (Tactic.rf_get_x20 ..).trans h20, (Tactic.rf_get_x22 ..).trans h22,
    (Tactic.rf_get_x24 ..).trans h24, tr_new hO ?_ ?_ ?_ hq ?_ ?_ ?_ hpf, hq,
    hO.saved_keep hfm (fun a ha => ha.2) hsv, hsw', ?_⟩
  · refine words_keep hC fun j hj => ?_
    rw [hlen] at hj
    rw [addK_addK, getMem_setByte_ne (ne600 (by omega) (by omega)),
      getMem_sl_ne (ofNat_ne (by omega) (by omega) (by omega)),
      getMem_sl_ne (ofNat_ne (by omega) (by omega) (by omega))]
  · rw [getMem_setByte_ne (ne600 (by decide) (by decide)), getMem_sl_ne (by decide), getMem_sl_ne (by decide),
      hk3 (by decide) (by decide), MachineState.getMem_setMem_eq]
  · rw [getMem_setByte_ne (ne600 (by decide) (by decide)), getMem_sl_ne (by decide), getMem_sl_ne (by decide),
      hk3 (by decide) (by decide), getMem_sl_ne (by decide), getMem_sl_ne (by decide)]
    have h568 : (V.sp + 568#64).toNat % 8 = 0 := by rw [hO.sl_toNat (o := 568) (by decide)]; omega
    refine Rv64mc.Proof.Transcript.getMem_of_zero_bytes h568 fun t ht => ?_
    have h := hret2_16 (96 + t) (by rw [show (104#64).toNat = 104 from rfl]; omega)
    rw [addK_addK, show 472 + (96 + t) = 568 + t by omega] at h
    rw [addK_addK, h]; rfl
  · rw [getMem_setByte_ne (ne600 (by decide) (by decide)), getMem_sl_ne (by decide),
      MachineState.getMem_setMem_eq]
  · rw [getMem_setByte_ne (ne600 (by decide) (by decide)), MachineState.getMem_setMem_eq]
  · rw [getByte_setByte_eq, h8, hpre.2.1]; rfl
  · simp only [setByte_def, MachineState.code_setMem, hret3_18, hret2_18, hret1_18, hcd]

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.tr_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.tr_new

/-- info: 'Rv64mc.ProofF.Walk.seg2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.seg2
