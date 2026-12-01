/-
  Rv64mc.Proof.WalkB.S7XB

  The middle pieces of `walk`'s part `S7X` (template labels 585 to 632) with no abort accepted: `WalkT.S7B`'s `pb1`
  (`ring_switch` (61)) and `pb2` (`committed` (57)) carrying `S7`'s B facts. `ring_switch` is called through
  `BoolB2a4.ringSwitchW`'s statement (its precondition: no ground challenge waiting, the stream and the slices
  `Placed`, `Fits rsBudget` at `64` slices) and the owed `HRsPt` (the weight's point the argument's, so
  `log_steps + 6` long); `committed` through `BoolB3b.committedW`'s statement (`NEXT` kept) and
  `LayoutLeafT.committed`'s (`CommittedT.specT`, functional: on `Ok` the placement of `QKECCAK`, whose variables
  `qk_ok` gives).

  ## Main definitions

  * `RsPreX`, `RsPostX`, `CmPreX`, `CmPostX`

  ## Main results

  * `tb_ground`, `rsSealedX`, `pb1X`, `placements_live`, `cmSealedX`, `qk_res`, `pb2X`
-/

import Rv64mc.Proof.WalkB.S7XA

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr fw BaseM J585 J606 J632 R7 K st7 rd_ne rd_eq x192_out X192 RsPre RsPost
  base_call_b base_call_k cm_of_lay CmPre CmPreS CmPostS)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Bus.GkrT (VecOk vecOk_of)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Spec.Layout (ResultPlacementAt)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `st7` at a frame word `top + c`. -/
local macro "st7m" a:term:max v:term:max : term =>
  `(st7 (a := $a) (v := $v) hB hO hR hC hlim (by tn) (by tn) (by tn) (by tn))

/-- **`TB` at a memory with no ground challenge waiting**, keeping the heap below the entry's `NEXT`, the words at or
    above `top` and the transcript's proof word, `NEXT` no lower and within `c'`. -/
theorem tb_ground {top : Word} {regs : Reg → Word} {m M X : MachineState} {c c' : Nat} (hC : Ctx env top regs m)
    (h328 : M.getMem (tr top + 328#64) = regs .x13) (hT : TB env top m c M)
    (hnn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next m).toNat → X.getMem b = M.getMem b)
    (ht : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b) (hG : Ground X (tr top) false)
    (h3 : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64))
    (hn : (env.next X).toNat ≤ (env.next m).toNat + c') : TB env top m c' X := by
  obtain ⟨-, hS, -⟩ := hT
  have hpO := hC.pO
  simp only [Env.Owned, Layouts.Proof.byteSize] at hpO
  have kp : ∀ j : Nat, j + 8 ≤ 48 →
      X.getMem (regs .x13 + BitVec.ofNat 64 j) = M.getMem (regs .x13 + BitVec.ofNat 64 j) := fun j hj => by
    have e : (regs .x13 + BitVec.ofNat 64 j).toNat = (regs .x13).toNat + j := toNat_add_ofNat (by omega)
    rcases hpO.1 with h | h
    · exact hk _ (by rw [e]; omega)
    · exact ht _ (by rw [e]; omega)
  refine ⟨hG, ?_, hn⟩
  unfold StreamPlaced at hS ⊢
  rw [h3, h328]
  rw [h328] at hS
  rw [kp 16 (by decide), kp 8 (by decide)]
  rcases hS with h | h
  · exact .inl h
  · right
    unfold Placed at h ⊢
    omega


/-! ## `ring_switch` -/

/-- `ring_switch`'s arguments at its call (label 589) with no abort, sealed: `RsPre`, no ground challenge waiting, the
    stream `Placed`, `64` slices, the heap holding `cR7`. -/
@[irreducible] def RsPreX (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  RsPre env ret top regs m r M' ∧ Ground M' (tr top) false ∧ StreamPlaced env M' (tr top) ∧ (r .x13).toNat = 64 ∧
    (env.next M').toNat + cR7 ≤ env.heapEnd.toNat

/-- After `ring_switch` with no abort, sealed: `RsPost`, `NEXT` within `cR7`, the heap below `NEXT`, the words at or
    above `top`, the proof word, the out-of-domain point's length, the `Layout` and the column claims' header kept;
    unless `Err`, no ground challenge waiting and the weight's point's length (`slot + 32`) the argument's
    (`sp + 0x450`). -/
@[irreducible] def RsPostX (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  RsPost env ret top regs m r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + cR7 ∧ HeapKept env M' m' ∧
    (∀ b : Word, top.toNat ≤ b.toNat → m'.getMem b = M'.getMem b) ∧
    m'.getMem (tr top + 328#64) = M'.getMem (tr top + 328#64) ∧
    m'.getMem (top + 18446744073709550448#64) = M'.getMem (top + 18446744073709550448#64) ∧
    Keeps M' m' (lay top) 192 ∧
    m'.getMem (top + 18446744073709551320#64) = M'.getMem (top + 18446744073709551320#64) ∧
    m'.getMem (top + 18446744073709551328#64) = M'.getMem (top + 18446744073709551328#64) ∧
    (m'.getMem (top + 18446744073709551072#64) ≠ 18446744073709551615#64 →
      Ground m' (tr top) false ∧
        m'.getMem (top + 18446744073709551088#64) = M'.getMem (top + 18446744073709551456#64))

/-- **`ring_switch`'s no-abort contract at its call** (label 589), from `RsPreX` to `RsPostX`. -/
theorem rsSealedX {p : Lprog (Op Reg) Reg} {j needR : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    (hrs : HoldsT env p j needR (Whir.RingSwitchB.PreB env)
      (fun regs m r' m' => Whir.RingSwitchB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Whir.RingSwitchB.rsBudget regs m)
      Whir.RingSwitchT.Out)
    (hpt : HRsPt env p j needR)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needR (RsPreX env ret top regs m) (RsPostX env ret top regs m) Whir.RingSwitchT.Out := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have ep : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  have etr' : (tr top).toNat = top.toNat - 1112 := by tn
  have hP1 := hC.pO.1
  simp only [Layouts.Proof.byteSize] at hP1
  refine Isa.TContract.mono (hrs.and_post (hpt.pre_mono fun _ _ h => h.1))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold RsPreX at hcp
    obtain ⟨hcp, hG, hS, h64, hfit⟩ := hcp
    unfold RsPre at hcp
    obtain ⟨e2, e10, e11, e14, ⟨c, hs⟩, hpt, hB, -, -⟩ := hcp
    have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
    have hnm : (env.next m).toNat ≤ (env.next M').toNat := hB.1.1.1
    obtain ⟨hb, hle, hc16⟩ := hs
    have hsP : (r .x13).toNat = 0 ∨ (InWin env (r .x12) (16 * (r .x13).toNat) ∧ (r .x12).toNat % 8 = 0) ∧
        Placed env M' (r .x12) (16 * (r .x13).toNat) := by
      rcases Nat.eq_zero_or_pos (r .x13).toNat with h0 | h0
      · exact .inl h0
      · rcases hb with hb | ⟨hb1, hb2, hb3⟩
        · omega
        · unfold Env.Live at hb2
          exact .inr ⟨⟨.inl ⟨hb1, by omega⟩, hb3⟩, .inl (by omega)⟩
    refine ⟨?_, by rw [e14]; exact hG, by rw [e14]; exact hS, ?_, hsP.imp id fun h => h.2⟩
    · unfold Whir.RingSwitchT.PreT
      rw [e2, e10, e11, e14]
      refine ⟨hB.2.1, hB.2.2.1, .inr ⟨by omega, by omega⟩, by rw [es]; omega, ⟨.inr (by rw [es, hsp]; omega),
        by omega⟩, by unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Transcript.byteSize]
                      rw [es, etr']; omega,
        by rw [hB.2.2.2]; unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Proof.byteSize]; rw [es]
           rcases hP1 with h | h <;> omega,
        Bus.GkrT.vecT_of (.inr ⟨by omega, by omega⟩) (by rw [ep]; omega) rfl
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
          hpt,
        ⟨.inr (by rw [ep, hsp]; omega), by omega⟩,
        by unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Transcript.byteSize]; rw [ep, etr']; omega,
        by unfold Rv64mc.Spec.Transcript.Apart; rw [ep, es]; omega, hsP.imp id fun h => h.1⟩
    · unfold Fits Whir.RingSwitchB.rsBudget
      rw [h64]
      have := rs_fit
      omega
  · have he2 := hpre.1.1.2
    have hcp := hpre.1.2.2.2.2.1
    unfold RsPreX at hcp
    obtain ⟨hcp, -, -, h64, -⟩ := hcp
    unfold RsPre at hcp
    obtain ⟨e2, e10, e11, e14, -, -, hB, hO, hR7⟩ := hcp
    have e2' : top' = sp top := he2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨⟨⟨hPT, hGd⟩, hnx⟩, hRP⟩ := hP
    unfold Whir.RingSwitchT.PostT at hPT
    rw [e14] at hPT
    obtain ⟨hT, -, hP328, hok⟩ := hPT
    have e336 : (tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = top.toNat - 776 := by
      simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega
    have hO' : ∀ a, Whir.RingSwitchT.Out r M' a → (top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 496) ∨
        (top.toNat - 1112 ≤ a.toNat ∧ a.toNat < top.toNat - 784) ∨ a.toNat = top.toNat - 776 := fun a h => by
      unfold Whir.RingSwitchT.Out InRange at h; rw [e10, e14] at h
      simp only [Layouts.Sponge.byteSize] at h
      rcases h with h | h | h
      · rw [es] at h; omega
      · rw [etr'] at h; omega
      · rw [h, e336]; omega
    obtain ⟨hB', hO'', rd, hb⟩ := base_call_b hB hO hC hlim hf hc hst
      (fun a h => by have := hO' a h; omega)
      (fun a h1 h2 => hf.getMem_above (by omega) (BitVec.le_def.1 h1) h2) hT hP328
    have hR7' := hR7.keep hlim hf.1 hb fun b hb' => rd b (by omega) fun h => by have := hO' b h; omega
    have kf : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → (b.toNat < top.toNat - 1112 ∨
        (top.toNat - 784 ≤ b.toNat ∧ b.toNat < top.toNat - 776) ∨ (top.toNat - 776 < b.toNat ∧
          b.toNat < top.toNat - 560) ∨ top.toNat - 496 ≤ b.toNat) → m'.getMem b = M'.getMem b :=
      fun b h1 h2 => rd b h1 fun h => by have := hO' b h; omega
    have ea := lay_toNat (top := top) (by omega)
    unfold RsPostX
    refine ⟨?_, ?_, ⟨hf.1, hb⟩, fun b hb' => kf b (by omega) (.inr (.inr (.inr (by omega)))), hP328,
      kf _ (by tn) (.inl (by tn)), fun b hb' => ?_, kf _ (by tn) (.inr (.inr (.inr (by tn)))),
      kf _ (by tn) (.inr (.inr (.inr (by tn)))), fun hn => ?_⟩
    · unfold RsPost
      refine ⟨hB', hO'', hR7', fun hn => ?_⟩
      unfold Whir.RingSwitchT.OkW at hok
      rw [e10] at hok
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hok
      obtain ⟨v1, v2⟩ := hok hn
      have o1 := Bus.GkrT.vecOk_of v1
      have o2 := Bus.GkrT.vecOk_of v2
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at o1 o2
      exact ⟨o1, o2⟩
    · unfold Whir.RingSwitchB.rsBudget at hnx
      rw [h64] at hnx
      have := rs_fit
      omega
    · unfold InRange at hb'; rw [ea] at hb'
      exact kf b (by omega) (.inr (.inr (.inl ⟨by omega, by omega⟩)))
    · unfold RsPtB at hRP
      rw [e10] at hGd hRP
      rw [e11] at hRP
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hGd hRP
      rw [e14] at hGd
      exact ⟨hGd hn, hRP hn⟩


theorem kB_k7 : kA + cR7 ≤ k7 := by have := kC_k7; unfold kC kB at this; omega

/-- **Labels 585 to 606 with no abort**: `ring_switch`; its `Err` into the result and `X192`, else the ring weight's
    words into the frame, `J606X`. -/
theorem pb1X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1264 + needR ≤ need)
    (hrs : HoldsT env p L.ringSwitch.idx needR (Whir.RingSwitchB.PreB env)
      (fun regs m r' m' => Whir.RingSwitchB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Whir.RingSwitchB.rsBudget regs m)
      Whir.RingSwitchT.Out)
    (hpt : HRsPt env p L.ringSwitch.idx needR) :
    PartB env p i need 1170 J585X [(1212, J606X), (384, X192)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g606 : Goes env p i Q ret top rest regs m 1212 J606X := houts (1212, J606X) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hR8, hB, hO⟩, hR7, h0, hpt', hs⟩, h13, hb7⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 := ⟨hR, hR8⟩
  clear hR hR8
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hfit : (env.next M).toNat + cR7 ≤ env.heapEnd.toNat := fit7 hb7.1.2.2 hCB.fit kB_k7
  have hrs' := rsSealedX (ret := ret) hrs hpt hC hlim htop hal
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro hpt' (And.intro hs
    (And.intro hb7 hfit))))))
  replace hC := fun (_ : True) => hC
  clear hB hO hR7 hpt' hs hb7 hfit hCB
  rv_introT hR'
  rv_symT hp stop [1212, 384] with [hL, hlim] using [hrs']
  · obtain ⟨hB, hO, hR7, hpt, hs, hb7, hfit⟩ := hX.down
    unfold RsPreX RsPre
    exact ⟨⟨rfl, rfl, rfl, rfl, hs, hpt, hB, hO, hR7⟩, hb7.1.1, hb7.1.2.1, h13, hfit⟩
  · unfold RsPostX at hret1_16
    obtain ⟨hrp, -⟩ := hret1_16
    unfold RsPost at hrp
    obtain ⟨bB, -, ⟨bL, b3, -⟩, -⟩ := hrp
    exact g192 _ _ (x192_out bB bL b3 (hC trivial) hlim rfl)
  · obtain ⟨hB0, -, hR70, -, -, hb7, -⟩ := hX.down
    have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB0.1.1.1
    have h328 : M.getMem (tr top + 328#64) = regs .x13 := hB0.2.2.2
    unfold RsPostX at hret1_16
    obtain ⟨hrp, hnx1, hK1, kt1, k3281, kood1, klay1, k3c81, k3d01, hok1⟩ := hret1_16
    unfold RsPost at hrp
    obtain ⟨hB, hO, bR, bok⟩ := hrp
    have hR : R7 env top regs m1 (R .x22) := bR
    obtain ⟨o1, o2⟩ := bok hc
    obtain ⟨hG1, hpt1⟩ := hok1 hc
    have hnx1' : (env.next m1).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
    have cm := cm_of_lay hR.1 hnx1'
    have hT1 : TB env top m kB m1 := tb_ground (hC trivial) h328 hb7.1 hK1.1 (fun b hb' => hK1.2 b (by omega)) kt1
      hG1 k3281 (by have := hb7.1.2.2; unfold kB; omega)
    have h3281 : m1.getMem (tr top + 328#64) = regs .x13 := k3281.trans h328
    have f1 := FK.set (FK.refl (env := env) (top := top) (M := m1)) hlim hnx1' (by tn) (by tn)
      (a := top + 18446744073709551408#64) (v := m1.getMem (top + 18446744073709551080#64))
    have f2 := FK.set f1 hlim hnx1' (by tn) (by tn)
      (a := top + 18446744073709551416#64) (v := m1.getMem (top + 18446744073709551088#64))
    have f3 := FK.set f2 hlim hnx1' (by tn) (by tn)
      (a := top + 18446744073709551392#64) (v := m1.getMem (top + 18446744073709551104#64))
    have f4 := FK.set f3 hlim hnx1' (by tn) (by tn)
      (a := top + 18446744073709551400#64) (v := m1.getMem (top + 18446744073709551112#64))
    have hbl := claims_below hR70.2.2
    have hC := hC trivial
    obtain ⟨hB, hO, hR, n1⟩ := st7m (top + 18446744073709551408#64) (m1.getMem (top + 18446744073709551080#64))
    obtain ⟨hB, hO, hR, n2⟩ := st7m (top + 18446744073709551416#64) (m1.getMem (top + 18446744073709551088#64))
    obtain ⟨hB, hO, hR, n3⟩ := st7m (top + 18446744073709551392#64) (m1.getMem (top + 18446744073709551104#64))
    obtain ⟨hB, hO, hR, n4⟩ := st7m (top + 18446744073709551400#64) (m1.getMem (top + 18446744073709551112#64))
    have hfk := f4.1
    have hn4 := f4.2
    have hr : RelB env top M m1 (M.getMem (top + 18446744073709551320#64))
        (M.getMem (top + 18446744073709551328#64)) := ⟨hK1.1, fun b hb' _ => hK1.2 b hb', kt1, klay1⟩
    refine g606 _ _ ⟨⟨⟨rfl, rfl, hB, hO⟩, hR, h0, cm, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp (disch := decide) only [rd_ne, rd_eq]
      exact o1.mono (by rw [n4, n3, n2, n1])
    · simp (disch := decide) only [rd_ne, rd_eq]
      exact o2.mono (by rw [n4, n3, n2, n1])
    · simp (disch := decide) only [rd_ne, Tactic.rf_get_x11]
    · simp (disch := decide) only [rd_ne, Tactic.rf_get_x12]
    · simp (disch := decide) only [rd_ne]
      rw [k3c81, k3d01]
      refine hb7.keep (hr.trans (hfk.relB _ _)) (hfk.tb hC (by have := hK1.1; omega) h3281 hT1
        (by rw [hn4]; exact hT1.2.2)) (hfk.2.2.2.2.1.trans kood1) fun l bc _ _ ⟨⟨h160, hcm⟩, h450⟩ =>
          ⟨⟨h160, ?_⟩, ?_⟩
      · simp (disch := decide) only [rd_ne]
        rw [k3d01]
        exact hcm.keep hbl fun b hb' => (hfk.1.2 b (by have := hK1.1; omega)).trans (hK1.2 b hb')
      · simp (disch := decide) only [rd_eq]
        rw [hpt1]
        exact h450


/-! ## `committed` -/

/-- The placements' buffer of a Model layout is live. -/
theorem placements_live {M : MachineState} {la : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M la l bc) : env.Live M (M.getMem (la + 104#64)) (24 * l.placements.length) := by
  obtain ⟨ptr, cap, hV, hL⟩ := hB.placements
  have e104 : M.getMem (la + 104#64) = ptr := by
    have := hV.ptr_eq
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at this
    exact this
  rw [e104]; exact hL

/-- `committed`'s arguments at its call (label 609) with no abort, sealed: `CmPreS`, the placements' slice the
    `Layout`'s words, column `4`, the `Layout` the Model layout `l`. -/
@[irreducible] def CmPreX (l : Model.LayoutRust) (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  CmPreS env ret top regs m r M' ∧ r .x11 = M'.getMem (top + 18446744073709550968#64) ∧
    r .x12 = M'.getMem (top + 18446744073709550976#64) ∧ r .x13 = 4#64 ∧ ∃ bc, BuiltLayoutAt env M' (lay top) l bc

/-- After `committed` with no abort, sealed: `CmPostS`, `FK` (and `NEXT` kept), the column claims' header and the
    ring weight's point's length kept, the result `QKECCAK`'s placement in `l`. -/
@[irreducible] def CmPostX (l : Model.LayoutRust) (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CmPostS env ret top regs m r M' r' m' ∧ FK env top M' m' ∧ (env.next m').toNat ≤ (env.next M').toNat ∧
    m'.getMem (top + 18446744073709551320#64) = M'.getMem (top + 18446744073709551320#64) ∧
    m'.getMem (top + 18446744073709551328#64) = M'.getMem (top + 18446744073709551328#64) ∧
    m'.getMem (top + 18446744073709551416#64) = M'.getMem (top + 18446744073709551416#64) ∧
    ResultPlacementAt m' (top + 18446744073709551056#64) (l.placements.getD 4 none)

/-- **`committed`'s no-abort contract at its call** (label 609), from `CmPreX` to `CmPostX`. -/
theorem cmSealedX (l : Model.LayoutRust) {p : Lprog (Op Reg) Reg} {j needC : Nat} {ret top : Word}
    {regs : Reg → Word} {m : MachineState} (hcmF : Layout.CommittedT.specT env p j needC)
    (hcmW : HoldsT env p j needC (CmPreB env) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Spec.Layout.Committed.Out)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needC (CmPreX l env ret top regs m) (CmPostX l env ret top regs m)
      Spec.Layout.Committed.Out := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have hc2 := (hcmW.pre_mono (Pre' := fun r M => Layout.CommittedT.PreT env l.placements r M ∧ CmPreB env r M)
    fun _ _ h => h.2).and_post (((hcmF l.placements).pre_mono fun _ _ h => h.1).mono_stop
      (Stop' := AbortStop) fun _ _ _ _ _ h => h.elim)
  refine Isa.TContract.mono hc2 (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h.elim)
  · unfold CmPreX at hcp
    obtain ⟨hcp, e11, e12, -, bc, hBl⟩ := hcp
    unfold CmPreS at hcp
    obtain ⟨e2, e10, hs, hB, -⟩ := hcp
    have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
    obtain ⟨p112, hlt, hel⟩ := placements_at hBl
    have hlv := placements_live hBl
    unfold Env.Live at hlv
    simp only [lay, BitVec.add_assoc, BitVec.reduceAdd] at p112 hel hlv
    rw [← e11] at hel hlv
    rw [← e12] at p112
    have hcm : CmPre env r M' := by unfold CmPre; rw [e10]; exact ⟨hs, .inr ⟨by omega, by omega⟩, by rw [es]; omega⟩
    have hhe := env.heapEnd.isLt
    have hown : env.Owned M' (r .x2) (r .x10) Layouts.ResultPlacement.byteSize := by
      unfold Env.Owned; rw [e10, e2, es, hsp]; simp only [Layouts.ResultPlacement.byteSize]; omega
    refine ⟨⟨⟨⟨p112, by simp only [Layouts.OptionPlacement.byteSize]; omega, hel⟩, hown⟩, hcm.1, hcm.2.1, hcm.2.2⟩,
      hcm, ?_, by rw [e10]; exact .inr (by rw [es]; omega)⟩
    rcases Nat.eq_zero_or_pos (r .x12).toNat with h0 | h0
    · exact .inl h0
    · right; unfold Placed; left
      rw [p112, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · have he2 := hpre.1.1.2
    have hcp := hpre.1.2.2.2.2.1
    unfold CmPreX at hcp
    obtain ⟨hcp, -, -, e13, -⟩ := hcp
    unfold CmPreS at hcp
    obtain ⟨e2, e10, -, hB, hO, hR7, v1, v2⟩ := hcp
    have e2' : top' = sp top := he2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨⟨-, hnx⟩, hRes⟩ := hP
    have hO' : ∀ a, Rv64mc.Spec.Layout.Committed.Out r M' a →
        top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 536 := fun a h => by
      unfold Rv64mc.Spec.Layout.Committed.Out InRange at h; rw [e10, es] at h
      simp only [Layouts.ResultPlacement.byteSize] at h; omega
    have hout : ∀ a, Rv64mc.Spec.Layout.Committed.Out r M' a →
        top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a h => by
      have := hO' a h; exact ⟨(Nat.sub_le_sub_left (by decide) _).trans this.1, by omega⟩
    have hnt : ∀ a, Rv64mc.Spec.Layout.Committed.Out r M' a →
        a.toNat + 8 ≤ top.toNat - 1112 ∨ top.toNat - 752 ≤ a.toNat := fun a h =>
      .inr ((Nat.sub_le_sub_left (by decide) _).trans (hO' a h).1)
    obtain ⟨hB', hO'', rd, hb⟩ := base_call_k hB hO hC hlim hf hc hst hout hnt
    have hR7' := hR7.keep hlim hf.1 hb fun b hb' => rd b (by omega) fun h => by have := hO' b h; omega
    have k : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → (b.toNat < top.toNat - 560 ∨ top.toNat - 536 ≤ b.toNat) →
        m'.getMem b = M'.getMem b := fun b h1 h2 => rd b h1 fun h => by have := hO' b h; omega
    have kc : ∀ c : Word, top.toNat - 224 ≤ (top + c).toNat → (top + c).toNat < top.toNat - 192 →
        m'.getMem (top + c) = M'.getMem (top + c) := fun c h1 h2 => k _ (by omega) (.inr (by omega))
    have etr : (tr top).toNat = top.toNat - 1112 := fw (by omega) rfl
    have e328 : (tr top + 328#64).toNat = top.toNat - 784 := by
      rw [toNat_add_ofNat (by have := top.isLt; omega), etr]; omega
    have ea := lay_toNat (top := top) (by omega)
    unfold CmPostX CmPostS
    rw [kc _ (by tn) (by tn), kc _ (by tn) (by tn), kc _ (by tn) (by tn), kc _ (by tn) (by tn)]
    refine ⟨⟨hB', hO'', hR7', v1.mono hf.1, v2.mono hf.1⟩, ⟨⟨hf.1, hb⟩, fun b hb' => k b (by omega) (.inr (by omega)),
      k _ (by rw [etr]; omega) (.inl (by rw [etr]; omega)), k _ (by rw [e328]; omega) (.inl (by rw [e328]; omega)),
      k _ (by tn) (.inl (by tn)), fun b hb' => ?_⟩, by omega, k _ (by tn) (.inr (by tn)), k _ (by tn) (.inr (by tn)),
      rfl, ?_⟩
    · unfold InRange at hb'; rw [ea] at hb'; exact k b (by omega) (.inl (by omega))
    · unfold Spec.Layout.Committed.Post at hRes
      rw [e10, e13] at hRes
      exact hRes


/-- **`QKECCAK`'s variables from `committed`'s `Ok`**: the placement's variables (`a + 8`) are `log_steps + 6`, at
    most `stack_log`. -/
theorem qk_res {M : MachineState} {a : Word} {l : Model.LayoutRust} (hOk : LayoutOkI l)
    (h : ResultPlacementAt M a (l.placements.getD 4 none)) (h0 : M.getMem a = 0#64) :
    (M.getMem (a + 8#64)).toNat = l.keccak.logSteps + 6 ∧ l.keccak.logSteps + 6 ≤ l.stackLog := by
  have hs := hOk.ok.stackLog.2
  have hn : ∀ {x : Option (Option Model.PlacementRust)}, x.getD none = none →
      ¬ ResultPlacementAt M a (x.getD none) := fun {x} hx hr => by
    rw [hx] at hr
    simp only [ResultPlacementAt, Layouts.ResultPlacement.tagOffset, Layouts.ResultPlacement.Err.tag,
      Layouts.ResultPlacement.Err.f0, BitVec.add_zero] at hr
    rw [h0] at hr
    exact absurd hr.1 (by decide)
  rw [List.getD_eq_getElem?_getD] at h
  cases hq : l.placements[4]? with
  | none => rw [hq] at h; exact absurd h (hn rfl)
  | some o =>
    cases o with
    | none => rw [hq] at h; exact absurd h (hn rfl)
    | some p =>
      rw [hq] at h
      simp only [Option.getD_some, ResultPlacementAt, Layouts.ResultPlacement.tagOffset,
        Layouts.ResultPlacement.Ok.tag, Layouts.ResultPlacement.Ok.f0, Layouts.Placement.variables,
        Layouts.Placement.index, Nat.add_zero, BitVec.add_zero] at h
      obtain ⟨e1, e2⟩ := (qk_ok hOk).2 p hq
      rw [h.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e1]
      exact ⟨rfl, by omega⟩

/-- **Labels 606 to 632 with no abort**: `committed`; its `Err` into the result and `X192`, else `J632X`. -/
theorem pb2X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1264 + needC ≤ need) (hcmF : Layout.CommittedT.specT env p L.committed.idx needC)
    (hcmW : HoldsT env p L.committed.idx needC (CmPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Layout.Committed.Out) :
    PartB env p i need 1212 J606X [(1264, J632X), (384, X192)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g632 : Goes env p i Q ret top rest regs m 1264 J632X := houts (1264, J632X) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hR8, hB, hO⟩, hR7, h0, hs, v1, v2⟩, hx11, hx12, hb7⟩ := hI
  obtain ⟨-, l, bc, hOkl, -, hBl, hKl, -, -⟩ := id hb7
  have hR' : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 := ⟨hR, hR8⟩
  clear hR hR8
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hcm' := cmSealedX l (ret := ret) hcmF hcmW hC hlim htop hal
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro hs (And.intro v1 (And.intro v2
    (And.intro hb7 (And.intro hBl (And.intro hKl (And.intro hx11 hx12))))))))))
  replace hC := fun (_ : True) => hC
  clear hB hO hR7 hs v1 v2 hb7 hBl hKl hx11 hx12 hCB
  rv_introT hR'
  rv_symT hp stop [1264, 384] with [hL, hlim] using [hcm']
  · obtain ⟨hB, hO, hR7, hs, v1, v2, -, hBl, -, hx11, hx12⟩ := hX.down
    unfold CmPreX CmPreS
    exact ⟨⟨rfl, rfl, hs, hB, hO, hR7, v1, v2⟩, hx11, hx12, rfl, bc, hBl⟩
  all_goals
    unfold CmPostX at hret1_16
    obtain ⟨hcp, hfk, hnn, k3c8, k3d0, k428, hres⟩ := hret1_16
    unfold CmPostS at hcp
    obtain ⟨bB, bO, bR, b1, b2⟩ := hcp
  · obtain ⟨hB0, -, hR70, -, -, -, hb7, -, hKl, -, -⟩ := hX.down
    have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB0.1.1.1
    have h328 : M.getMem (tr top + 328#64) = regs .x13 := hB0.2.2.2
    have hbl := claims_below hR70.2.2
    have hBm := hKl _ (hfk.relB (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64)))
    obtain ⟨xv, xle⟩ := qk_res hOkl hres (by simpa using hc)
    refine g632 _ _ ⟨⟨⟨rfl, rfl, bB, bO⟩, bR, h0, b1, b2⟩, ?_⟩
    rw [k3c8, k3d0]
    refine hb7.keep (hfk.relB _ _) (hfk.tb (hC trivial) hnm h328 hb7.1 (by have := hb7.1.2.2; omega))
      hfk.2.2.2.2.1 fun l' bc' hOk' hB' ⟨⟨h160, hcm⟩, h428⟩ => ?_
    obtain ⟨es, eh⟩ := relink hBm hB' hOkl hOk'
    have ek : l.keccak = l'.keccak := by rw [hOkl.ok.keccak.1, hOk'.ok.keccak.1, eh]
    refine ⟨⟨h160, ?_⟩, by rw [k428]; exact h428, ?_, by rw [← ek, ← es]; exact xle⟩
    · rw [k3d0]; exact hcm.keep hbl hfk.1.2
    · simp only [BitVec.add_assoc, BitVec.reduceAdd] at xv
      rw [Tactic.rf_get_x27, ← ek]; exact xv
  · exact g192 _ _ (x192_out bB bR.1 bR.2.1 (hC trivial) hlim rfl)

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.pb1X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.pb1X

/-- info: 'Rv64mc.Proof.WalkB.pb2X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.pb2X
