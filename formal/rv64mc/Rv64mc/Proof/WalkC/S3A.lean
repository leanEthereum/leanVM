/-
  Rv64mc.Proof.WalkC.S3A

  `walk`'s combined part `S3C`, its first run (template labels 138 to 169, pc 276 to the tables' loop at pc 340):
  `WalkB.s3aX`'s and `WalkW.s3aW`'s run in one, the bus result's words stored into the frame. Beside their facts,
  `SQ` of the claims' capacity (`s7`) is built from `I138C`'s `SepAt` of the result at the slot (`sq_intro`): the
  stores copy its pointer to `sp + 0x90` and its length to `sp + 0x70`, and keep the heap.

  ## Main results

  * `sq_intro`, `s3aC`
-/

import Rv64mc.Proof.WalkC.S3Defs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr BaseM LayS Agree M3 FrameW stores I138 I252 X192 H5 W5)
open Rv64mc.Proof.WalkW (CCs F3 OpW nCs)
open Rv64mc.Proof.WalkB (I138X L170X HX TabOps XB3 lay slot)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`SQ` from the result's `SepAt`** across stores copying its pointer to `sp + 0x90` and its length to
    `sp + 0x70`, keeping the heap below `NEXT`. -/
theorem sq_intro {M M' : MachineState} {top : Word} {cs : List LeanVM.Protocol.Verifier.ColumnClaim}
    (h : Bus.BusBalBS.SepAt M (WalkW.slot top) (vecLen M (WalkW.slot top)).toNat)
    (e90 : M'.getMem (top + 18446744073709550496#64) = M.getMem (top + 18446744073709551064#64))
    (e70 : M'.getMem (top + 18446744073709550464#64) = M.getMem (top + 18446744073709551072#64))
    (hcc : CCs env M' (M'.getMem (top + 18446744073709550496#64)) (M'.getMem (top + 18446744073709550464#64)) cs)
    (hN : env.next M' = env.next M) (hk : ∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b) :
    SQ top (M.getMem (top + 18446744073709551056#64)) M' := by
  have hl := cc_bound hcc
  rw [hN] at hl
  unfold SQ
  rw [e90, e70] at hl ⊢
  have ep : vecPtr M (WalkW.slot top) = M.getMem (top + 18446744073709551064#64) := by
    simp only [vecPtr, Layouts.Vec.ptr, WalkW.slot, BitVec.add_assoc]; rfl
  have el : vecLen M (WalkW.slot top) = M.getMem (top + 18446744073709551072#64) := by
    simp only [vecLen, Layouts.Vec.len, WalkW.slot, BitVec.add_assoc]; rfl
  have ec : vecCap M (WalkW.slot top) = M.getMem (top + 18446744073709551056#64) := by
    simp only [vecCap, Layouts.Vec.cap, WalkW.slot, BitVec.add_zero]
  unfold Bus.BusBalBS.SepAt at h
  rw [ep, el, ec] at h
  exact sepQ_keep h hl (env.next M).isLt hk

/-- The frame offsets of the stores of steps 138 to 161. -/
private def offs3C : List Word :=
  [18446744073709550496#64, 18446744073709550456#64, 18446744073709550464#64, 18446744073709550416#64,
    18446744073709550488#64, 18446744073709550472#64, 18446744073709550480#64, 18446744073709551280#64,
    18446744073709551288#64, 18446744073709550408#64, 18446744073709550448#64, 18446744073709550440#64,
    18446744073709550432#64, 18446744073709550424#64]

/-- The values of the stores of steps 138 to 161. -/
private def vals3C (M : MachineState) (R : Reg → Word) (top : Word) : List Word :=
  [M.getMem (top + 18446744073709551064#64), R .x18, M.getMem (top + 18446744073709551072#64), R .x25,
    M.getMem (top + 18446744073709551120#64), M.getMem (top + 18446744073709551136#64),
    M.getMem (top + 18446744073709551144#64), M.getMem (top + 18446744073709551088#64),
    M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551080#64), R .x20, R .x21, R .x24,
    R .x27]

private theorem offs3C_ok : ∀ c ∈ offs3C, WalkT.FrameOk c := by unfold offs3C; frame_ok

private theorem offs3C_lay : ∀ c ∈ offs3C, WalkT.OffLay c := by unfold offs3C; off_lay

set_option hygiene false in
/-- A word read through the stores of steps 138 to 161. -/
local macro "rdC" : tactic => `(tactic| simp (disch := decide) only [offs3C, vals3C, stores, List.zip_cons_cons,
  List.zip_nil_left, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])

/-- `Ground` kept by a memory keeping the transcript's first word. -/
private theorem ground_keepC {top : Word} {M X : MachineState} (h : Ground M (tr top) false)
    (hk : X.getMem (tr top) = M.getMem (tr top)) : Ground X (tr top) false := by
  show X.getMem (tr top) = 0#64
  rw [hk]; exact h

set_option rv_sym.heap true in
/-- **`S3C` to the tables' loop**: the bus result's words stored, `s3aX`'s and `s3aW`'s facts, and `SQ`. -/
theorem s3aC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : LeanVM.Protocol.Compile.Proof}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1264 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (g340 : ∀ P, WalkT.POk env P → Goes env p i Q ret top rest regs m 340 (L170C P 0 bc pi pf)) :
    Goes env p i Q ret top rest regs m 276 (I138D bc pi pf) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, h18a, h18b, hLS, hO, h23, h12, h11, -, hR⟩, hTB, hLM⟩, hCF, h5B⟩,
    ⟨g, bus, tk, ⟨⟨hRun, hT⟩, hGh, hFr, hBus, hRB⟩, hLK⟩, hSep⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hTab : TabOps env (M.getMem (top + 18446744073709550872#64)) M := by
    obtain ⟨l, bc, hBL, hOk, -⟩ := hLM
    exact WalkB.tabOps_of hBL hOk
  have h26 : (M.getMem (top + 18446744073709551168#64)).toNat = 3 := by
    obtain ⟨l, bc, -, -, -, -, -, -, h3, -⟩ := hLM
    simp only [slot, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at h3
    exact h3
  have hOp := WalkW.opW_of hFr.1 (WalkW.s3_tables hGh.1.choose_spec)
  have hbo := WalkW.bcOwned hC hB
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = M.getMem (top + 18446744073709551056#64) ∧ R .x12 = M.getMem (top + 18446744073709551064#64) ∧
      R .x11 = M.getMem (top + 18446744073709551072#64) := ⟨hR2, hR8, h22, h23, h12, h11⟩
  clear hR2 hR8 h22 h23 h12 h11
  have hX := PLift.up (And.intro hLS (And.intro hO (And.intro hR hpM)))
  have hY := PLift.up (And.intro hTB (And.intro hLM (And.intro hTab (And.intro hCF (And.intro h5B hSep)))))
  have hZ := PLift.up (And.intro hRun (And.intro hT (And.intro hGh (And.intro hFr (And.intro hBus
    (And.intro hRB (And.intro hOp (And.intro hbo hLK))))))))
  replace hC := fun (_ : True) => hC
  clear hLS hO hR hpM hTB hLM hTab hCF h5B hSep hRun hT hGh hFr hBus hRB hOp hbo hLK
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [340, 352]
  all_goals
    obtain ⟨hLS, hO, hR, hpM⟩ := hX.down
    obtain ⟨⟨lm, hLay⟩, -, -⟩ := id hLS
    have e6 : M.getMem (top + 18446744073709550880#64) = 6#64 := by
      have := hLay.1.2.2.1
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
      simpa only [BitVec.reduceAdd] using this
  · exact absurd (e6.symm.trans hc) (by decide)
  · obtain ⟨hTB, hLM, hTab, hCF, h5B, hSep⟩ := hY.down
    obtain ⟨hRun, hT, hGh, hFr, hBus, hRB, hOp, hbo, hLK⟩ := hZ.down
    obtain ⟨hB', hA⟩ := BaseM.stores (X := M) offs3C (vals3C M R top) hB hpO offs3C_ok hlim
    have hLS' := hLS.keep hA (by omega) fun b h1 h2 => WalkT.stores_lay (by omega) _ _ offs3C_lay b h1 h2
    have hM3 := WalkT.m3_intro hR hA hLS' (by rdC; exact ⟨h18a, h18b⟩) (by rdC; exact hO.mono hA.next) (by rdC)
      (by rdC) (by rdC) (by rdC) (by rdC)
    have hk : Keeps M (stores M top (offs3C.zip (vals3C M R top))) (lay top) 192 := fun b hb => by
      unfold InRange at hb
      rw [show (lay top).toNat = top.toNat - 752 by tn] at hb
      exact WalkT.stores_lay (by omega) _ _ offs3C_lay b (by omega) (by omega)
    have hXB := WalkB.xb3_intro hlim (hC trivial) hB hLS hR hTB.2.1 hLM hA hk (hB'.2.2.2.trans hB.2.2.2.symm)
      (by rdC) (by rdC) (by rdC) (by rdC) (by rdC) (by rdC)
    have hG : Ground (stores M top (offs3C.zip (vals3C M R top))) (tr top) false := ground_keepC hTB.1 (by
      show (stores M top (offs3C.zip (vals3C M R top))).getMem (top + 18446744073709550504#64) =
        M.getMem (top + 18446744073709550504#64)
      rdC)
    have hN := WalkB.stores_next (X := M) hlim offs3C (vals3C M R top) offs3C_ok
    have e90 : (stores M top (offs3C.zip (vals3C M R top))).getMem (top + 18446744073709550496#64) =
        M.getMem (top + 18446744073709551064#64) := by rdC
    have e70 : (stores M top (offs3C.zip (vals3C M R top))).getMem (top + 18446744073709550464#64) =
        M.getMem (top + 18446744073709551072#64) := by rdC
    have hHX : HX env top regs m (stores M top (offs3C.zip (vals3C M R top)))
        (M.getMem (top + 18446744073709551056#64)) := by
      refine ⟨WalkT.h5_intro (hC trivial) (by omega) hCF hR hA
        (fun b h1 h2 => WalkT.stores_lay (by omega) _ _ offs3C_lay b h1 h2) hM3.2.1 e90 (by rdC) (by rdC), ?_⟩
      rw [e90]
      exact h5B.keep ⟨hA.next, fun b hb _ => hA.below b hb, hA.above, hk⟩
    have hG3 := WalkW.g3_intro hRB hFr hA (by omega) hal
      (fun b h1 h2 => WalkW.stores_keep (lo := 752) (hi := 560) (by omega) _ _ (WalkW.s3offs (.inl rfl)) b h1 h2)
      (fun b h1 h2 => WalkW.stores_keep (lo := 368) (hi := 336) (by omega) _ _ (WalkW.s3offs (.inr (.inl rfl))) b
        h1 h2)
      (hLay.2.2.2.2.2.2.1) (hC trivial).bc.2.1 hbo e90 e70 (by rdC) (by rdC) (by rdC) (by rdC) (by rdC) (by rdC)
      (by rdC) (by rdC)
    have hT' := WalkW.S2P.trAt_keep hT hA
      (fun b h1 h2 => WalkW.stores_keep (lo := 1112) (hi := 752) (by omega) _ _ (WalkW.s3offs (.inr (.inr rfl))) b
        h1 h2) (by omega) hB.2.2.2 hpO
    have hSQ := sq_intro hSep e90 e70 hG3.2.1 hN hA.below
    have e440 : (stores M top (offs3C.zip (vals3C M R top))).getMem (top + 18446744073709550440#64) = R .x21 := by
      rdC
    have hLK' : LKO env bc top (stores M top (offs3C.zip (vals3C M R top))) (M.getMem (top + 18446744073709551056#64))
        ((stores M top (offs3C.zip (vals3C M R top))).getMem (top + 18446744073709550496#64))
        ((stores M top (offs3C.zip (vals3C M R top))).getMem (top + 18446744073709550440#64)) g := by
      rw [e90, e440]
      exact hLK.keep ⟨hA.next, fun b hb _ => hA.below b hb, hA.above, hk⟩
    obtain ⟨hb, -, -⟩ := Layout.FormReprT.vecT_buf hLay.1.1
    rw [hLay.1.2.2.1, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at hb
    simp only [BitVec.reduceAdd] at hb
    have hP : WalkT.POk env (M.getMem (top + 18446744073709550872#64)) := by
      rcases hb with h0 | ⟨h1, h2, h3⟩
      · simp at h0
      · unfold Env.Live at h2; simp only [BitVec.toNat_ofNat] at h2; exact ⟨h1, by omega, h3⟩
    have hP' := hP
    obtain ⟨p1, p2, p3⟩ := hP'
    have := hW.heapEnd_le
    refine g340 _ hP _ _ ⟨⟨⟨⟨⟨⟨rfl, rfl, hB', WalkT.OpeningsT.keep hpM hpO hA⟩, rfl, hM3⟩, by decide, ?_, ?_⟩, hXB, hG,
      ?_, h26, rfl, hTab.keep hA⟩, hHX⟩, ⟨⟨g, bus, tk, ⟨⟨hRun, hT'⟩, hGh, hBus, hG3⟩, hLK'⟩, hOp.keep hA, rfl⟩, hSQ⟩
    · show (M.getMem (top + 18446744073709550872#64) + 72#64).toNat = _
      rw [toNat_add_ofNat (by omega)]
    · show (M.getMem (top + 18446744073709550872#64) + 72#64 +
        (M.getMem (top + 18446744073709550880#64) <<< 6 + M.getMem (top + 18446744073709550880#64) <<< 4)).toNat = _
      rw [e6, show (6#64 : Word) <<< 6 + 6#64 <<< 4 = 480#64 from by decide, BitVec.add_assoc,
        show (72#64 : Word) + 480#64 = 552#64 from rfl, toNat_add_ofNat (by omega)]
    · show (env.next (stores M top (offs3C.zip (vals3C M R top)))).toNat ≤ _
      rw [hN]; exact hTB.2.2

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.s3aC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s3aC
