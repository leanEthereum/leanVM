/-
  Rv64mc.Proof.Bus.BusBalT.Bs1

  The bytecode's share's first part (instructions 266 to 298) of `verify_bus_balance`: `next_scalar` (the share,
  stored at `sp + 0x230`), `sumcheck` over `BUS_BITS` rounds of degree three with the static `eq_factors`
  (`[None; 4]`, `d_c96_2ea9ab91`, in a window and aligned: `TranscriptT7b.eqFactorsStatic`, passed as `hst`), its
  claim saved at `sp + 0xb0`, `sp + 0xa8`; or an error (`err_ok` at 548, 704). `sumcheck` is called through
  `scb_sealed`.

  ## Main definitions

  * `ScbPre`, `ScbPost`, `BS1Inv`

  ## Main results

  * `scb_sealed`, `bs1_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.Cl2e
import Rv64mc.Proof.Transcript.SumcheckT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **What a transcript call with a frame slot `[S, S + n)` cannot write**: a word below `top` outside the slot (the
    sponge and the stream offset lie at or above `top`, in the caller's frame). -/
theorem ns_not_out (hC : Ctx env top regs m) {r : Reg → Word} {M' : MachineState} {S x : Word} {n : Nat}
    (h10 : r .x10 = S) (h11 : r .x11 = regs .x12) (hx : x.toNat < top.toNat)
    (hS : x.toNat < S.toNat ∨ S.toNat + n ≤ x.toNat) : ¬ NextScalar.Out n r M' x := fun h => by
  have hT := hC.hT
  unfold NextScalar.Out at h
  rw [h10, h11] at h
  rcases h with h | h | h
  · unfold InRange at h; omega
  · unfold InRange at h; omega
  · have := congrArg BitVec.toNat h
    have hl := hC.tT.2.1.lt
    simp only [Layouts.Transcript.byteSize] at hl
    rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at this
    omega

/-- `sumcheck`'s arguments, sealed: the stack pointer, the result's slot (`a0`) 40 bytes of the frame, the
    transcript in `a1`, the equality factors (`a5`, `a6`) none or in a window and aligned, `BaseM`. -/
@[irreducible] def ScbPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ FSlot top (r .x10) 40 ∧ r .x11 = regs .x12 ∧
    (r .x16 = 0#64 ∨ inWindow (r .x15) (24 * (r .x16).toNat) = true ∧ (r .x15).toNat % 8 = 0) ∧
    BaseM env ret top regs m M'

/-- After `sumcheck`, sealed: `BaseM`, the frame but the slot and the function's heap kept, and unless `Err` the
    challenges at the slot a vector of `a6` elements. -/
@[irreducible] def ScbPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 40) M' m' ∧ HKeep env m M' m' ∧
    (m'.getMem (r .x10) ≠ 18446744073709551615#64 → VecT env m' (r .x10) 16 ∧ vecLen m' (r .x10) = r .x16)

/-- **`sumcheck`'s contract at its call**, from `ScbPre` to `ScbPost`. -/
theorem scb_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsc : Transcript.SumcheckT.specT env p j needS)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needS (ScbPre env ret top regs m) (ScbPost env ret top regs m) Transcript.SumcheckT.Out
      (Stop := AbortStop) := by
  refine Isa.TContract.mono hsc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold ScbPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, e11, heq, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := r .x10) (n := 40) l1 (by omega)
    rw [Transcript.SumcheckT.PreT, e2, e11]
    exact ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, al, ho, hap1, hap2, heq⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold ScbPre at hcp
    obtain ⟨e2, hS, e11, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold ScbPost
    rw [Transcript.SumcheckT.PostT, e11] at hP
    obtain ⟨b, k1, k2⟩ := tr_slot_post hO hB hlim hf hc hst hS hP.1.1 fun a h => ns_out' e11 h
    exact ⟨b, k1, k2, hP.2.2.2⟩

/-- After the bytecode's sumcheck (instruction 298): `C2Inv`'s registers but `x19`, which holds the challenges'
    pointer, their length `4` in `x9`; `BaseM`, `CMem`, the claims, the challenges `SlOk`. -/
def BS1Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧ R .x23 = regs .x11 ∧
    R .x18 = m.getMem (regs .x11 + 160#64) ∧
    R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧ R .x9 = 4#64 ∧
    BaseM env ret top regs m M ∧ CMem env top m M (regs .x11) ∧ ClaimsC env m M (top + 18446744073709550968#64) ∧
    SlOk env M (R .x19) 4#64

set_option rv_sym.heap true in
/-- **The share and the sumcheck**: `BS1Inv`, or an error's start (548, 704). -/
theorem bs1_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needS : Nat} (hnN : 1152 + needN ≤ need) (hnS : 1152 + needS ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needN)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needS)
    (hst : inWindow L.d_c96_2ea9ab91.addr (24 * 4) = true ∧ L.d_c96_2ea9ab91.addr.toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (herr : ∀ pc R M, (pc = 548 ∨ pc = 704) → XInv env ret top regs m pc R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, BS1Inv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 596, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, C2Inv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 532, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hns' := ns_sealed (ret := ret) hns hC.tO hlim hW.top_le
  have hsc' := scb_sealed (ret := ret) hsc hC.tO hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x18 = m.getMem (regs .x11 + 160#64) := ⟨h2, h8, h22, h23, h18⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro (show CMem env top m M (regs .x11) from
    ⟨hL3, hWv, hWl, hPt, hVa, hMe⟩) hCl))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20 (And.intro h21 h25)))))
  clear hB h2 h8 h22 h23 hC h19 h18 h24 h26 h27 h20 h21 h25 hL3 hWv hWl hPt hVa hMe hCl
  rv_introT hR
  rv_symT hp stop [596, 548, 704] with [hL, hlim] using [hns', hsc']
  · unfold SlPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    exact ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, hX.down.1⟩
  · unfold SlPost at hret1_16
    unfold ScbPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x15,
      Tactic.rf_get_x16, reduceCtorEq, ite_false]
    refine ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, .inr ⟨?_, ?_⟩, ?_⟩
    · rw [hL.d_c96_2ea9ab91]; exact hst.1
    · rw [hL.d_c96_2ea9ab91]; exact hst.2
    · exact bs_slot hCX.down.tO hlim (c := 18446744073709551032#64) (by decide) (by decide)
        (bs_slot hCX.down.tO hlim (c := 18446744073709551024#64) (by decide) (by decide) hret1_16.1)
  · unfold SlPost at hret1_16
    unfold ScbPost at hret2_16
    refine herr 704 _ _ (.inr rfl) ?_
    exact ⟨rfl, rfl, hret2_16.1, fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => rfl,
      fun h => absurd h (by decide)⟩
  · unfold ScbPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x16, reduceCtorEq, ite_false] at hret2_16
    obtain ⟨hB2, -, -, hV2⟩ := hret2_16
    obtain ⟨hV, hL2⟩ := hV2 hc
    obtain ⟨-, hCm, hCl⟩ := hX.down
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hY.down
    have hlay := env.layout
    have hO := hCX.down.tO
    have es : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    have e1 : (top + 18446744073709551024#64).toNat = top.toNat - 592 := by tn
    have e2 : (top + 18446744073709551032#64).toNat = top.toNat - 584 := by tn
    have e3 : (top + 18446744073709550640#64).toNat = top.toNat - 976 := by tn
    have e4 : (top + 18446744073709550632#64).toNat = top.toNat - 984 := by tn
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    simp (disch := decide) only [next_slot hlim] at n2
    have hr10 : ∀ r : Reg → Word, ∀ v : Word, updReg r Reg.x1 v Reg.x10 = r Reg.x10 := fun r v => by
      simp only [updReg, reduceCtorEq, ite_false]
    have hr11 : ∀ r : Reg → Word, ∀ v : Word, updReg r Reg.x1 v Reg.x11 = r Reg.x11 := fun r v => by
      simp only [updReg, reduceCtorEq, ite_false]
    have K : ∀ x : Word, (x.toNat < (env.next M).toNat ∨ (top.toNat - 1152 ≤ x.toNat ∧ x.toNat < top.toNat - 984) ∨
        (top.toNat - 968 ≤ x.toNat ∧ x.toNat < top.toNat - 592) ∨
        (top.toNat - 576 ≤ x.toNat ∧ x.toNat < top.toNat - 440)) →
        (((MachineState.setMem m2 (top + 18446744073709550640#64)
          (MachineState.getMem m2 (top + 18446744073709551200#64))).setMem
            (top + 18446744073709550632#64) (MachineState.getMem m2 (top + 18446744073709551208#64)))).getMem x =
          M.getMem x := fun x hx => by
      have hx1 : x.toNat < top.toNat - 440 := by omega
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e4]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e3]; omega)),
        keep2_2 x (by rw [es]; simp (disch := decide) only [next_slot hlim]; omega)
          (ns_not_out hCX.down (S := top + 18446744073709551176#64) (by rw [hr10]; rfl)
            (by rw [hr11]; rfl) (by omega) (by rw [eS]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e2]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1]; omega)),
        keep1_2 x (by rw [es]; omega)
          (ns_not_out hCX.down (S := top + 18446744073709551176#64) (by rw [hr10]; rfl)
            (by rw [hr11]; rfl) (by omega) (by rw [eS]; omega))]
    have nF : (env.next M).toNat ≤ (env.next (((MachineState.setMem m2 (top + 18446744073709550640#64)
        (MachineState.getMem m2 (top + 18446744073709551200#64))).setMem
          (top + 18446744073709550632#64) (MachineState.getMem m2 (top + 18446744073709551208#64))))).toNat := by
      simp (disch := decide) only [next_slot hlim]; omega
    have eC : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by tn
    have kF : ∀ a b, top.toNat - 1152 ≤ a → (b ≤ top.toNat - 984 ∨ (top.toNat - 968 ≤ a ∧ b ≤ top.toNat - 592) ∨
        (top.toNat - 576 ≤ a ∧ b ≤ top.toNat - 440)) → FR a b M _ := fun a b ha hb x h1 h2 => K x (.inr (by omega))
    have hv := GkrT.vecOk_of hV
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hL2
    simp only [BitVec.reduceAdd] at hL2
    rw [hL2] at hv
    refine hnext _ _ ⟨rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, hL2,
      bs_slot hO hlim (c := 18446744073709550632#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709550640#64) (by decide) (by decide) hB2),
      cmem_keep hCm hlim (kF _ _ (by omega) (.inl (by omega))) (kF _ _ (by omega) (.inr (.inl ⟨by omega, by omega⟩)))
        (kF _ _ (by omega) (.inr (.inl ⟨by omega, by omega⟩))) nF,
      claimsC_keep hCl nF (fun b h3 h4 => kF (top.toNat - 648) (top.toNat - 624) (by omega)
        (.inr (.inl ⟨by omega, by omega⟩)) b (by omega) (by omega)) fun b hb => K b (.inl hb),
      _, hv.mono (by simp (disch := decide) only [next_slot hlim]; exact le_rfl)⟩
  · unfold SlPost at hret1_16
    refine herr 548 _ _ (.inl rfl) ?_
    exact ⟨rfl, rfl, hret1_16.1, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

end Rv64mc.Proof.Bus.BusBalT
