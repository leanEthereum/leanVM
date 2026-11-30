/-
  Rv64mc.Proof.Bus.OnStackB

  `ColumnClaim::on_stack` never aborts (`specB`) where the claim's column is below the layout's placements' count
  (`ColOk`: the bounds check passes) and the heap at entry holds `stack_point`'s budget (`osBudget`:
  `StackPointB.stBudget` at the registers of its call, the placement's `variables`, the layout's `stack_log` and the
  claim's point length, read at entry). The proof is `OnStackT`'s, with `stack_point` through `StackPointB.specB`
  and its `Fits` carried to the call (`tailB`).

  ## Main definitions

  * `colW`, `varW`, `osBudget`, `ColOk`, `PreB`, `specB`

  ## Main results

  * `tailB`, `totalB`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Bus.OnStackT
import Rv64mc.Proof.Multilinear.StackPointB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Bus.OnStackB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Multilinear.StackPointB (stBudget)
open Rv64mc.Proof.Bus.OnStackT (PreT PostT Mem TInv FInv fin elem_ok)
open Rv64mc.Gen.Verifier.Bus.ColumnClaim.OnStack (Link tmpl)

/-- The claim's column (`a1 + 24`). -/
def colW (regs : Reg → Word) (m : MachineState) : Word := m.getMem (regs .x11 + 24#64)

/-- The `variables` word of the claim's column's placement (its word `8`, the placements at `a2 + 104`). -/
def varW (regs : Reg → Word) (m : MachineState) : Word :=
  m.getMem (m.getMem (regs .x12 + 104#64) + (colW regs m <<< 4 + colW regs m <<< 3) + 8#64)

/-- `on_stack`'s budget: `stack_point`'s for the layout's `stack_log` (`a2 + 168`), the placement's `variables` and
    the claim's point length (`a1 + 16`). -/
def osBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  400 * ((m.getMem (regs .x12 + 168#64) - varW regs m).toNat + (m.getMem (regs .x11 + 16#64)).toNat) + 2300

/-- The column is below the placements' count (`a2 + 112`). -/
def ColOk (regs : Reg → Word) (m : MachineState) : Prop :=
  colW regs m < m.getMem (regs .x12 + 112#64)

/-- The precondition with no abort: `PreT`, `ColOk` and `Fits` of `osBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ ColOk regs m ∧ Fits env osBudget regs m

/-- **`on_stack` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize)

set_option rv_sym.heap true in
/-- **From `stack_point`'s call**, as `OnStackT.tail`, with `stack_point` through `specB` and its `Fits` at the
    call's registers. -/
theorem tailB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 32 + needS ≤ need) (hsp : Multilinear.StackPointB.specB env p L.stackPoint.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize) ret top regs m
      r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 80) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 80)
    (hwC : InWin env (regs .x11) 48) (haC : (regs .x11).toNat % 8 = 0) {R : Reg → Word} {M : MachineState}
    (hI : TInv env ret top regs m R M) (hfit : Fits env stBudget R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 32 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hM, hO, hn⟩ := id hI
  rv_introT hI
  rv_symT hp stop [54] with [hL, hlim] using [hsp]
  · have h := hfit
    unfold Fits stBudget at h
    simp only [stBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact h
  have hlay := env.layout
  have hl := hwS.lt
  have e584 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hout : ∀ a, Spec.Whir.SretOut Layouts.Vec.byteSize
      (updReg (Tactic.rf (R .x0) L.s0.hi (top + 18446744073709551584#64) (R .x3) (R .x4) (R .x5) (R .x6) (R .x7)
        (regs .x10) (regs .x11) (regs .x10 + 8#64) (R .x11) (R .x12) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17)
        (regs .x18) (regs .x19) (regs .x20) (regs .x21) (regs .x22) (regs .x23) (regs .x24) (regs .x25) (regs .x26)
        (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 108#64)) M a →
      InRange (regs .x10) 80 a := fun a ha => by
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize] at ha
    rw [toNat_add_ofNat (by omega)] at ha
    exact ⟨by omega, by omega⟩
  have hnx := hM.1.2.1
  rw [hn] at hnx
  have hM1 := hM.call (Runtime.SavedT.slots_le (K := 24)) (by omega) (by omega) hret1_14 hret1_24 hret1_15
    (fun a ha => Tactic.mw_out (hout a ha)) fun a h1 h2 => keep1_1 a (Tactic.le_of_toNat (by omega)) fun h => by
      have := hout a h; unfold InRange at this; rcases hoS.1 with h' | h' <;> omega
  refine fin env p i L hp hk hstk (by omega) hal hW hwS haS hoS hwC haC
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1⟩
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩ ?_
  simpa only [Env.Fresh, hn] using hret1_23

set_option rv_sym.heap true in
/-- **`on_stack` never aborts** under `PreB`: the bounds check passes by `ColOk`, and `stack_point`'s `Fits` is
    `osBudget`'s, read at entry. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needB : Nat} (hnS : 32 + needS ≤ need) (hnB : 32 + needB ≤ need)
    (hsp : Multilinear.StackPointB.specB env p L.stackPoint.idx needS)
    (hpbc : Aborts env p L.panicBoundsCheck.idx needB) :
    specB env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 32 ≤ top.toNat)]
  replace hpre_18 := fun (_ : True) => hpre_18
  replace hpre_19 := fun (_ : True) => hpre_19
  replace hpre_20 := fun (_ : True) => hpre_20
  replace hpre_22 := fun (_ : True) => hpre_22
  have hcol : m.getMem (regs .x11 + 24#64) < m.getMem (regs .x12 + 112#64) := hpre_21
  clear hpre_21
  rv_symT hp stop [50] with [hL, hcol, (by omega : env.stackLimit.toNat + 32 ≤ top.toNat)] using [hsp, hpbc]
  all_goals
    have hpl := hpre_19 trivial
    rw [hpre_2] at hpl
  -- the placement's three words
  · simpa using (elem_ok hpre_24 hpl hcol 0 (by omega) rfl).1
  · simpa using (elem_ok hpre_24 hpl hcol 0 (by omega) rfl).2
  -- no placement: `None`
  · exact .inl rfl
  · exact (elem_ok hpre_24 hpl hcol 8 (by omega) rfl).1
  · exact (elem_ok hpre_24 hpl hcol 8 (by omega) rfl).2
  · exact (elem_ok hpre_24 hpl hcol 16 (by omega) rfl).1
  · exact (elem_ok hpre_24 hpl hcol 16 (by omega) rfl).2
  -- `stack_point`'s call
  · have hlay := env.layout
    have hP : Mem env ret top regs m (((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
    have hn : env.next (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)) = env.next m := by
      have e : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 32 → c + top ≠ env.nextAddr := fun c k hc hk =>
        Tactic.next_ne_of_stack (by rw [BitVec.toNat_add]; omega)
      rw [Tactic.next_setMem (by rw [BitVec.add_comm]; exact e _ 24 rfl (by omega)),
        Tactic.next_setMem (by rw [BitVec.add_comm]; exact e _ 16 rfl (by omega)),
        Tactic.next_setMem (by rw [BitVec.add_comm]; exact e _ 8 rfl (by omega))]
    have hO := Multilinear.OwnSliceT.OwnSlice.frame (hpre_20 trivial) (top' := top + 18446744073709551584#64) hP.1
      (by rw [hpre_2, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    refine tailB env p i L hp hL hnS hsp hk hpre_3 hpre_23 hpre_24 hpre_6 hpre_7 ⟨hpre_2 ▸ hpre_8, hpre_9⟩
      hpre_10 hpre_11 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hP, hO, hn⟩ ?_
    have h := hpre_22 trivial
    unfold Fits osBudget varW colW at h
    unfold Fits stBudget
    simp only [Tactic.rf]
    rw [hn]
    -- the placement's `variables` word, apart from the three saves (below `NEXT` or above `top`)
    have hW := hpre_24
    have hhe := hW.heapEnd_le
    have hna := hW.nextAddr_ge
    have hi := BitVec.lt_def.1 hcol
    rcases hpl with h0 | ⟨hw, -, ho⟩
    · rw [h0] at hi; exact absurd hi (Nat.not_lt_zero _)
    have hwl := hw.lt
    have e : (m.getMem (regs .x12 + 104#64) + (m.getMem (regs .x11 + 24#64) <<< 4 +
        m.getMem (regs .x11 + 24#64) <<< 3) + 8#64).toNat =
        (m.getMem (regs .x12 + 104#64)).toNat + 24 * (m.getMem (regs .x11 + 24#64)).toNat + 8 := by
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
    have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 32 → (top + c).toNat = top.toNat - k :=
      fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
    have hne : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 32 → 8 ≤ k →
        m.getMem (regs .x12 + 104#64) + (m.getMem (regs .x11 + 24#64) <<< 4 +
          m.getMem (regs .x11 + 24#64) <<< 3) + 8#64 ≠ top + c := fun c k hc hk h8 =>
      Tactic.ne_of_toNat (by rw [e, g c k hc hk]; unfold InWin at hw; rcases ho.1 with h' | h' <;> omega)
    rw [MachineState.getMem_setMem_ne (hne _ 24 rfl (by omega) (by omega)),
      MachineState.getMem_setMem_ne (hne _ 16 rfl (by omega) (by omega)),
      MachineState.getMem_setMem_ne (hne _ 8 rfl (by omega) (by omega))]
    exact h

/-- `PreB` at the heap end `hE = NEXT + osBudget`: the slot, the claim, the layout and the placements `Owned`, so
    `Placed`; the point `OwnSlice` (`OwnSliceB.lower`). -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + osBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hw0, ha0, ho0, hw1, ha1, ho1, hw2, ha2, ho2, hsep, hpl, hpt⟩, hc, hf⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  open Rv64mc.Proof.Multilinear.OwnSliceB in
  refine ⟨⟨inWin_lower hw0 ho0 hlim hn hge, ha0, ho0, inWin_lower hw1 ho1 hlim hn hge, ha1, ho1,
    inWin_lower hw2 ho2 hlim hn hge, ha2, ho2, hsep,
    hpl.imp id fun ⟨hw, ha, ho⟩ => ⟨inWin_lower hw ho hlim hn hge, ha, ho⟩, lower hpt hlim hn hge⟩, hc, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd (by omega)]
  exact Nat.le_of_eq hle

/-- **`on_stack`'s heap use**: `NEXT` at most `osBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + osBudget regs m)
      (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize) :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Bus.OnStackB

/-- info: 'Rv64mc.Proof.Bus.OnStackB.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.OnStackB.totalB
