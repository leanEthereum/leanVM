/-
  Rv64mc.Proof.WalkC.S7EA

  The first sub-part of `walk`'s combined part `S7E` (template labels 541 to 559, `pa0E`): `pa0D`'s run from
  `I541E`, keeping `F541S` (`F541`, `Rob7`, `OpApart`) across the five frame stores (`f541S_keep`: by a memory
  agreeing on the heap and above `top`, keeping the frame words `W541` and the claims' capacity word).

  ## Main definitions

  * `W541E`, `J559E`

  ## Main results

  * `BufApart.keep`, `f541S_keep`, `pa0E`
-/

import Rv64mc.Proof.WalkC.S541Defs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Goes Ctx sp tr R7 x192_out st7 rd_ne rd_eq)
open Rv64mc.Proof.WalkW (InvW RunEq Rest RetW F541 slot lay)
open Rv64mc.Proof.WalkB (I541X J559X FK claims_below b7_541 PO)
open Rv64mc.Proof.Bus.GkrT (vecOk_of)
open Rv64mc.Spec.Keccak.VerifyKeccak (OpeningsAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## `F541S` kept -/

theorem BufApart.keep {M X : MachineState} {a : Word} {n lo hi : Nat} (h : BufApart M a n lo hi)
    (e : vecPtr X a = vecPtr M a) : BufApart X a n lo hi := by
  unfold BufApart at h ⊢; rw [e]; exact h

/-- The frame words `F541S` reads: `W541` and the claims' capacity word (`sp + 0x3c8`). -/
def W541E (top b : Word) : Prop :=
  W541 top b ∨ (top.toNat - 296 ≤ b.toNat ∧ b.toNat < top.toNat - 288)

/-- **`F541S` kept** by a memory agreeing on the heap and above `top`, keeping the frame words `W541E`, `NEXT` within
    the heap. -/
theorem f541S_keep {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top q pq : Word}
    {M X : MachineState} (h : F541S env bc pi pf top M) (hA : WalkT.Agree env top M X)
    (hnX : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hk : ∀ b, W541E top b → X.getMem b = M.getMem b) (hlim : 1264 ≤ top.toNat) (htop : top.toNat < 2 ^ 63)
    (hal : top.toNat % 8 = 0) (hq : M.getMem (lay top + 144#64) = q) (hqa : q.toNat % 8 = 0)
    (hqo : env.Owned M top q Layouts.Bytecode.byteSize) (hpq : M.getMem (tr top + 328#64) = pq)
    (hpo : env.Owned M top pq Layouts.Proof.byteSize) : F541S env bc pi pf top X := by
  obtain ⟨g, bus, claims, o, ks, tk, ⟨hR, hT⟩, hG, hF, hCC, hO, hRob, hAp⟩ := h
  have hH : HeapKept env M X := ⟨hA.next, hA.below⟩
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have es : (slot top).toNat = top.toNat - 560 := by tn
  have k288 : X.getMem (top + 18446744073709551328#64) = M.getMem (top + 18446744073709551328#64) :=
    hk _ (.inl (.inr (.inr (.inr ⟨by tn, by tn⟩))))
  have k280 : X.getMem (top + 18446744073709551336#64) = M.getMem (top + 18446744073709551336#64) :=
    hk _ (.inl (.inr (.inr (.inr ⟨by tn, by tn⟩))))
  have k296 : X.getMem (top + 18446744073709551320#64) = M.getMem (top + 18446744073709551320#64) :=
    hk _ (.inr ⟨by tn, by tn⟩)
  have kp : ∀ k, k + 16 ≤ 88 →
      vecPtr X (slot top + BitVec.ofNat 64 k) = vecPtr M (slot top + BitVec.ofNat 64 k) := fun k hk' => by
    have e1 : (slot top + BitVec.ofNat 64 k).toNat = top.toNat - 560 + k := by rw [toNat_add_ofNat (by omega), es]
    have e2 : (slot top + BitVec.ofNat 64 k + BitVec.ofNat 64 Layouts.Vec.ptr).toNat = top.toNat - 560 + k + 8 := by
      rw [toNat_add_ofNat (by rw [e1]; simp only [Layouts.Vec.ptr]; omega), e1]
    unfold vecPtr
    exact hk _ (.inl (.inr (.inr (.inl ⟨by rw [e2]; omega, by rw [e2]; omega⟩))))
  refine ⟨g, bus, claims, o, ks, tk, ⟨hR, ?_⟩, hG, frF_keep hF hA (fun b hb => hk b (.inl (.inl hb))) hlim hal hq hqa
    hqo, ?_, openingsAt_keep hO hH (by omega) fun b hb => hk b (.inl (.inr (.inr (.inl ?_)))), ?_, ?_⟩
  · refine hT.keep (by simp only [Layouts.Transcript.byteSize]; omega)
      (fun b hb => hk b (.inl (.inr (.inl ?_)))) ?_ hH
    · unfold InRange at hb; simp only [Layouts.Transcript.byteSize] at hb; omega
    · simp only [Layouts.Transcript.proof]
      rw [show tr top + BitVec.ofNat 64 328 = tr top + 328#64 from rfl, hpq]
      intro b hb
      unfold InRange at hb
      rcases hpo.1 with h1 | h1
      · exact hA.below b (by omega)
      · exact hA.above b (by omega)
  · rw [k288, k280]
    exact WalkW.cCs_keep hH hCC
  · unfold InRange at hb; omega
  · rw [k296, k288, k280]
    exact hRob.keep ⟨hA.next, hnX, fun b hb _ => hA.below b hb, hA.above, fun b hb => hk b (.inl (.inl hb))⟩
  · rw [k296, k288]
    obtain ⟨a1, a2, a3⟩ := hAp
    refine ⟨a1.keep (kp _ (by decide)), a2.keep (kp _ (by decide)), ?_⟩
    revert a3
    cases o.outputs with
    | none => intro _; trivial
    | some pw => intro a3; exact a3.keep (kp _ (by decide))

/-- **The words labels 541 to 558 move**: `s9`, `s7`, `s8` the outputs' capacity and value words (`slot + 48`,
    `+ 72`, `+ 80`), the frame words `sp + 0x430`, `0x438` the outputs' pointer and length (`slot + 56`, `+ 64`), and
    `s6` the claims' length word (`sp + 0x3d8`). -/
def Regs559 (top : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x25 = M.getMem (top + 18446744073709551104#64) ∧ R .x23 = M.getMem (top + 18446744073709551128#64) ∧
    R .x24 = M.getMem (top + 18446744073709551136#64) ∧
    M.getMem (top + 18446744073709551424#64) = M.getMem (top + 18446744073709551112#64) ∧
    M.getMem (top + 18446744073709551432#64) = M.getMem (top + 18446744073709551120#64) ∧
    R .x22 = M.getMem (top + 18446744073709551336#64)

/-- **The inputs' copies labels 541 to 558 make**: the frame words `sp + 0x440` to `0x450` the inputs' point's header
    (`slot`, `+ 8`, `+ 16`), `a2`, `a3` the slices' pointer and length (`slot + 32`, `+ 40`). -/
def Cp559 (top : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551440#64) = M.getMem (top + 18446744073709551056#64) ∧
    M.getMem (top + 18446744073709551448#64) = M.getMem (top + 18446744073709551064#64) ∧
    M.getMem (top + 18446744073709551456#64) = M.getMem (top + 18446744073709551072#64) ∧
    R .x12 = M.getMem (top + 18446744073709551088#64) ∧ R .x13 = M.getMem (top + 18446744073709551096#64)

/-- **Step 1118**: `J559X` with `F541S` (the stores into the frame keep it), `Regs559` and `Cp559`. -/
def J559E : InvW := fun bc pi pf env ret top regs m R M =>
  J559X env ret top regs m R M ∧ F541S env bc pi pf top M ∧ Regs559 top R M ∧ Cp559 top R M

set_option hygiene false in
/-- `st7` at a frame word `top + c`. -/
local macro "st7m" a:term:max v:term:max : term =>
  `(st7 (a := $a) (v := $v) hB hO hR hC hlim (by tn) (by tn) (by tn) (by tn))

/-- **Labels 541 to 559**, combined, with `S7`'s separation: the Keccak result's tag; an `Err` into the result and
    `X192C`, else its words into the frame, `J559E`. -/
theorem pa0E (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) : PartC env p i need 1082 I541E [(1118, J559E), (384, X192C)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hAl hF houts R M hI
  have g559 : Goes env p i Q ret top rest regs m 1118 (J559E bc pi pf) := houts (1118, J559E) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 (X192C bc pi pf) := houts (384, X192C) (by simp)
  clear houts hAl hF
  obtain ⟨hI, hFk⟩ := hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hb7 := PLift.up fun hne => b7_541 hI hne
  obtain ⟨⟨⟨⟨hR, hR8, hB, hO⟩, hLS, hW3, hCl, h22, hres, h70⟩, -⟩, h0, hH, -⟩ := hI
  obtain ⟨lmw, hLW⟩ := hLS.1
  have hY := PLift.up (And.intro hFk (And.intro (show M.getMem (lay top + 144#64) = regs .x11 from
    hLW.2.2.2.2.2.2.1) (And.intro (show M.getMem (tr top + 328#64) = regs .x13 from hB.2.2.2) hB.1.1.1)))
  clear hLW hFk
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
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hLS (And.intro hW3 (And.intro hCl hres)))))
  clear hB hO hLS hW3 hCl hres hCB
  rv_introT hR'
  rv_symT hp stop [1118, 384] with [hlim]
  · obtain ⟨hB, -, hL, h3, -⟩ := hX.down
    refine g192 _ _ ⟨x192_out hB hL h3 hC hlim rfl, ?_⟩
    rcases hY.down.1 with hOk | hErr
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hOp, -, -⟩ := hOk
      exact absurd hc (openings_tag hOp)
    · exact retW_err3 hErr.1
  · obtain ⟨hB, hO, hL, h3, hCl, hres⟩ := hX.down
    obtain ⟨hFk, hbcw, hpq, hnm⟩ := hY.down
    obtain ⟨v0, v24, v48⟩ := hres hc
    have hb7' := hb7.down hc
    have hbl := claims_below hCl
    have h328 : M.getMem (tr top + 328#64) = regs .x13 := hB.2.2.2
    have hR : R7 env top regs M (R .x22) := by rw [h22]; exact ⟨hL, h3, hCl⟩
    have f1 := WalkB.FK.set (WalkB.FK.refl (env := env) (top := top) (M := M)) hlim hnx (by tn) (by tn)
      (a := top + 18446744073709551424#64) (v := M.getMem (top + 18446744073709551112#64))
    have f2 := WalkB.FK.set f1 hlim hnx (by tn) (by tn)
      (a := top + 18446744073709551432#64) (v := M.getMem (top + 18446744073709551120#64))
    have f3 := WalkB.FK.set f2 hlim hnx (by tn) (by tn)
      (a := top + 18446744073709551440#64) (v := M.getMem (top + 18446744073709551056#64))
    have f4 := WalkB.FK.set f3 hlim hnx (by tn) (by tn)
      (a := top + 18446744073709551448#64) (v := M.getMem (top + 18446744073709551064#64))
    have f5 := WalkB.FK.set f4 hlim hnx (by tn) (by tn)
      (a := top + 18446744073709551456#64) (v := M.getMem (top + 18446744073709551072#64))
    obtain ⟨hB, hO, hR, n1⟩ := st7m (top + 18446744073709551424#64) (M.getMem (top + 18446744073709551112#64))
    obtain ⟨hB, hO, hR, n2⟩ := st7m (top + 18446744073709551432#64) (M.getMem (top + 18446744073709551120#64))
    obtain ⟨hB, hO, hR, n3⟩ := st7m (top + 18446744073709551440#64) (M.getMem (top + 18446744073709551056#64))
    obtain ⟨hB, hO, hR, n4⟩ := st7m (top + 18446744073709551448#64) (M.getMem (top + 18446744073709551064#64))
    obtain ⟨hB, hO, hR, n5⟩ := st7m (top + 18446744073709551456#64) (M.getMem (top + 18446744073709551072#64))
    have hn5 : (env.next M).toNat ≤ (env.next (((((M.setMem (top + 18446744073709551424#64)
        (M.getMem (top + 18446744073709551112#64))).setMem (top + 18446744073709551432#64)
        (M.getMem (top + 18446744073709551120#64))).setMem (top + 18446744073709551440#64)
        (M.getMem (top + 18446744073709551056#64))).setMem (top + 18446744073709551448#64)
        (M.getMem (top + 18446744073709551064#64))).setMem (top + 18446744073709551456#64)
        (M.getMem (top + 18446744073709551072#64)))).toNat := by rw [n5, n4, n3, n2, n1]
    have o0 := (vecOk_of v0).mono hn5
    have o24 := (vecOk_of v24).mono hn5
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at o0 o24
    have hk5 := fun b hb => set5_keep (M := M) (top := top) (b := b) (v1 := M.getMem (top + 18446744073709551112#64))
      (v2 := M.getMem (top + 18446744073709551120#64)) (v3 := M.getMem (top + 18446744073709551056#64))
      (v4 := M.getMem (top + 18446744073709551064#64)) (v5 := M.getMem (top + 18446744073709551072#64))
      (by omega) hb
    have hF541 : F541S env bc pi pf top (((((M.setMem (top + 18446744073709551424#64)
        (M.getMem (top + 18446744073709551112#64))).setMem (top + 18446744073709551432#64)
        (M.getMem (top + 18446744073709551120#64))).setMem (top + 18446744073709551440#64)
        (M.getMem (top + 18446744073709551056#64))).setMem (top + 18446744073709551448#64)
        (M.getMem (top + 18446744073709551064#64))).setMem (top + 18446744073709551456#64)
        (M.getMem (top + 18446744073709551072#64))) := by
      rcases hFk with hOk | hErr
      · refine f541S_keep hOk ⟨hn5, fun b hb => hk5 b (.inl (by omega)), fun b hb => hk5 b (.inr (by omega))⟩
          (by rw [n5, n4, n3, n2, n1]; exact hnx)
          (fun b hb => hk5 b ?_) (by omega) (by omega) (by omega) hbcw (hC.bc.2.1)
          ⟨hC.bc.2.2.1.1.imp_left fun h => le_trans h hnm, hC.bc.2.2.1.2⟩ hpq
          ⟨hC.pO.1.imp_left fun h => le_trans h hnm, hC.pO.2⟩
        unfold W541E W541 FrW at hb
        omega
      · exact absurd hErr.2 hc
    refine g559 _ _
      ⟨⟨⟨⟨rfl, rfl, hB, hO⟩, hR, by rw [h22]; exact h0, ?_, ?_, rfl, ?_, ⟨_, o24⟩, fun h25 => ?_⟩, ?_, ?_⟩, hF541, ?_,
        ?_⟩
    · simp (disch := decide) only [rd_ne]
      refine hH.keep (WalkT.Rl.of (by rw [n5, n4, n3, n2, n1]) (fun b hb _ => ?_) (fun b hb => ?_)
        (fun b hb => ?_)) <;>
        rw [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne,
          MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne] <;>
        exact Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    · refine (h22.trans h70).trans ?_
      simp (disch := decide) only [rd_ne]
    · simp (disch := decide) only [rd_ne, rd_eq]
      exact o0
    · simp only [BitVec.add_assoc, BitVec.reduceAdd] at v48
      have o48 := (vecOk_of (v48 h25)).mono hn5
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at o48
      simp (disch := decide) only [rd_ne, rd_eq]
      exact o48
    · obtain ⟨-, l, bc, -, -, -, -, -, -, -, -, h40, -⟩ := hb7'
      exact h40
    · have hfk := f5.1
      have hn := f5.2
      simp (disch := decide) only [rd_ne]
      refine hb7'.keep (hfk.relB _ _) (hfk.tb hC hnm h328 hb7'.1 (by rw [hn]; exact hb7'.1.2.2)) hfk.2.2.2.2.1
        fun l bc _ _ ⟨hc9, hcm, h16, _, h64⟩ => ⟨⟨by rw [h22]; exact hc9, ?_, ?_⟩, fun h25 => ?_⟩
      · rw [h22]; simp (disch := decide) only [rd_ne]; exact hcm.keep hbl hfk.1.2
      · rw [rd_eq (by decide)]; exact h16
      · rw [Tactic.rf_get_x25] at h25
        unfold PO; simp (disch := decide) only [rd_ne]; rw [rd_eq (by decide)]; exact h64 h25
    · unfold Regs559
      simp (disch := decide) only [Tactic.rf_get_x25, Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x22, rd_ne,
        rd_eq]
      exact ⟨trivial, trivial, trivial, trivial, trivial, h22⟩
    · unfold Cp559
      simp (disch := decide) only [Tactic.rf_get_x12, Tactic.rf_get_x13, rd_ne, rd_eq]
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.pa0E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.pa0E
