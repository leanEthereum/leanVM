/-
  Rv64mc.Proof.Bus.OnStackBL

  `ColumnClaim::on_stack` with no abort, a second contract beside `OnStackB.specB` (`specL`), for
  `extend_desugared`'s loop: its budget `osBudgetL` is `0` where the placement's tag has its low bit clear (`None`:
  `stack_point` is not called and the placement's `variables` word, unspecified, is not read), else `osBudget`; its
  postcondition adds `LenL`: on `Some`, the tag's low bit set and the point `lenC` long, `stack_point`'s length (the
  claim's point's length plus `stack_log - variables`). The proof is `OnStackB.totalB`'s, with `OnStackT.fin` and
  `OnStackB.tailB` restated to carry the length (`finL`, `tailL`).

  ## Main definitions

  * `plAt`, `lenC`, `osBudgetL`, `PreL`, `LenL`, `PostL`, `specL`

  ## Main results

  * `finL`, `tailL`, `totalL`, `preL_lower`, `withinL`
-/

import Rv64mc.Proof.Bus.OnStackB

namespace Rv64mc.Proof.Bus.OnStackBL

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Multilinear.StackPointB (stBudget)
open Rv64mc.Proof.Bus.OnStackT (PreT PostT Mem TInv FInv elem_ok)
open Rv64mc.Proof.Bus.OnStackB (ColOk osBudget)
open Rv64mc.Gen.Verifier.Bus.ColumnClaim.OnStack (Link tmpl)

/-- The placement of the claim at `c` (its column at `c + 24`) in the layout at `l` (placements at `l + 104`). -/
def plAt (c l : Word) (m : MachineState) : Word :=
  m.getMem (l + 104#64) + (m.getMem (c + 24#64) <<< 4 + m.getMem (c + 24#64) <<< 3)

/-- `stack_point`'s result length for the claim at `c`: `stack_log - variables` (a word difference) plus the claim's
    point length. -/
def lenC (c l : Word) (m : MachineState) : Nat :=
  (m.getMem (l + 168#64) - m.getMem (plAt c l m + 8#64)).toNat + (m.getMem (c + 16#64)).toNat

theorem osBudget_eq (regs : Reg → Word) (m : MachineState) :
    osBudget regs m = 400 * lenC (regs .x11) (regs .x12) m + 2300 := rfl

/-- `on_stack`'s budget: none where the placement's tag has its low bit clear, else `osBudget`. -/
def osBudgetL (regs : Reg → Word) (m : MachineState) : Nat :=
  if m.getMem (plAt (regs .x11) (regs .x12) m) &&& 1#64 = 0#64 then 0
  else 400 * lenC (regs .x11) (regs .x12) m + 2300

/-- The precondition: `PreT`, `ColOk` and `Fits` of `osBudgetL`. -/
def PreL (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ ColOk regs m ∧ Fits env osBudgetL regs m

/-- On `Some`, the tag's low bit set and the point `lenC` long. -/
def LenL (regs : Reg → Word) (m m' : MachineState) : Prop :=
  m'.getMem (regs .x10) = 0x8000000000000000#64 →
    m.getMem (plAt (regs .x11) (regs .x12) m) &&& 1#64 ≠ 0#64 ∧
      (vecLen m' (regs .x10 + 8#64)).toNat = lenC (regs .x11) (regs .x12) m

/-- The postcondition: `PostT` and `LenL`. -/
def PostL (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ LenL regs m m'

/-- **`on_stack` with no abort, the point's length.** -/
def specL (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreL env) (PostL env) (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize)

set_option rv_sym.heap true in
/-- **From `stack_point`'s return**, as `OnStackT.fin`, the point's length `hlen` kept. -/
theorem finL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostL env) (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize) ret top regs m
      r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn32 : 32 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 80) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 80)
    (hwC : InWin env (regs .x11) 48) (haC : (regs .x11).toNat % 8 = 0) {R : Reg → Word} {M : MachineState}
    (hI : FInv env ret top regs m R M) (hV : VecT env M (regs .x10 + 8#64) 16)
    (hF : (vecLen M (regs .x10 + 8#64)).toNat = 0 ∨
      env.Fresh m M (vecPtr M (regs .x10 + 8#64)) ((vecLen M (regs .x10 + 8#64)).toNat * 16))
    (hlen : m.getMem (plAt (regs .x11) (regs .x12) m) &&& 1#64 ≠ 0#64 ∧
      (vecLen M (regs .x10 + 8#64)).toNat = lenC (regs .x11) (regs .x12) m) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 32 ≤ top.toNat := by omega
  replace hV := fun (_ : True) => hV
  replace hF := fun (_ : True) => hF
  replace hlen := fun (_ : True) => hlen
  rv_introT hI
  rv_symT hp with [hlim]
  all_goals
    have hl := hwS.lt
    have o : ∀ k : Nat, k < 80 → Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize regs m
        (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; simp; omega⟩
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hI_14 (o 64 (by omega))
      (hwS.ne_next_add (o := 64) (by omega))) (o 72 (by omega)) (hwS.ne_next_add (o := 72) (by omega)))
      (by simpa using o 0 (by omega)) (hwS.ne_next (Nat.le_refl _) (by omega))
  · have hn : ∀ v1 v2 v3 : Word, env.next (((M.setMem (regs .x10 + 64#64) v1).setMem (regs .x10 + 72#64) v2).setMem
        (regs .x10) v3) = env.next M := fun v1 v2 v3 => by
      rw [Tactic.next_setMem (hwS.ne_next (Nat.le_refl _) (by omega)),
        Tactic.next_setMem (hwS.ne_next_add (o := 72) (by omega)),
        Tactic.next_setMem (hwS.ne_next_add (o := 64) (by omega))]
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have hk : ∀ b : Word, (regs .x10 + 8#64).toNat ≤ b.toNat → b.toNat < (regs .x10 + 8#64).toNat + 24 →
        (((M.setMem (regs .x10 + 64#64) (M.getMem (regs .x11 + 32#64))).setMem (regs .x10 + 72#64)
          (M.getMem (regs .x11 + 40#64))).setMem (regs .x10) 9223372036854775808#64).getMem b = M.getMem b := by
      intro b h1 h2
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega))]
    have e16 : regs .x10 + 8#64 + 16#64 = regs .x10 + 24#64 := by rw [BitVec.add_assoc]; rfl
    have e8' : regs .x10 + 8#64 + 8#64 = regs .x10 + 16#64 := by rw [BitVec.add_assoc]; rfl
    have hF' := hF trivial
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, e16, e8'] at hF'
    have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
    refine .inr ⟨rfl, Layout.FormReprT.vecT_keep (hV trivial) (by rw [hn]) hk, ?_⟩
    rcases hF' with h0 | ⟨f1, f2⟩
    · exact .inl h0
    · exact .inr ⟨f1, by rw [hn]; exact f2⟩
  · intro _
    have e16 : regs .x10 + 8#64 + 16#64 = regs .x10 + 24#64 := by rw [BitVec.add_assoc]; rfl
    have h2 := (hlen trivial).2
    rw [Runtime.VecHdrT.vecLen_eq, e16] at h2
    exact ⟨(hlen trivial).1, h2⟩

set_option rv_sym.heap true in
/-- **From `stack_point`'s call**, as `OnStackB.tailB`, the tag's low bit and the length at the call's registers
    `hlen` carried to `finL`. -/
theorem tailL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 32 + needS ≤ need) (hsp : Multilinear.StackPointB.specB env p L.stackPoint.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostL env) (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize) ret top regs m
      r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 80) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 80)
    (hwC : InWin env (regs .x11) 48) (haC : (regs .x11).toNat % 8 = 0) {R : Reg → Word} {M : MachineState}
    (hI : TInv env ret top regs m R M) (hfit : Fits env stBudget R M)
    (hlen : m.getMem (plAt (regs .x11) (regs .x12) m) &&& 1#64 ≠ 0#64 ∧
      (R .x14).toNat + (R .x15 - R .x11).toNat = lenC (regs .x11) (regs .x12) m) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 32 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hM, hO, hn⟩ := id hI
  replace hlen := fun (_ : True) => hlen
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
  refine finL env p i L hp hk hstk (by omega) hal hW hwS haS hoS hwC haC
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1⟩
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩ ?_ ⟨(hlen trivial).1, ?_⟩
  · simpa only [Env.Fresh, hn] using hret1_23
  · rw [hret1_22]
    exact (hlen trivial).2

set_option rv_sym.heap true in
/-- **`on_stack` never aborts, the point's length**: `OnStackB.totalB`'s proof, `stack_point`'s `Fits` and length
    read at entry on the branch where the tag's low bit is set. -/
theorem totalL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needB : Nat} (hnS : 32 + needS ≤ need) (hnB : 32 + needB ≤ need)
    (hsp : Multilinear.StackPointB.specB env p L.stackPoint.idx needS)
    (hpbc : Aborts env p L.panicBoundsCheck.idx needB) :
    specL env p i need := by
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
    have hW := hpre_24
    have hhe := hW.heapEnd_le
    have hna := hW.nextAddr_ge
    have hi := BitVec.lt_def.1 hcol
    rcases hpl with h0 | ⟨hw, -, ho⟩
    · rw [h0] at hi; exact absurd hi (Nat.not_lt_zero _)
    have hwl := hw.lt
    -- the placement's tag and `variables` words, apart from the three saves (below `NEXT` or above `top`)
    have e : ∀ o, o ≤ 8 → (m.getMem (regs .x12 + 104#64) + (m.getMem (regs .x11 + 24#64) <<< 4 +
        m.getMem (regs .x11 + 24#64) <<< 3) + BitVec.ofNat 64 o).toNat =
        (m.getMem (regs .x12 + 104#64)).toNat + 24 * (m.getMem (regs .x11 + 24#64)).toNat + o := fun o ho => by
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
    have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 32 → (top + c).toNat = top.toNat - k :=
      fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
    have hne : ∀ o, o ≤ 8 → ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 32 → 8 ≤ k →
        m.getMem (regs .x12 + 104#64) + (m.getMem (regs .x11 + 24#64) <<< 4 +
          m.getMem (regs .x11 + 24#64) <<< 3) + BitVec.ofNat 64 o ≠ top + c := fun o h8o c k hc hk h8 =>
      Tactic.ne_of_toNat (by rw [e o h8o, g c k hc hk]; unfold InWin at hw; rcases ho.1 with h' | h' <;> omega)
    have k0 := fun o ho => (show (((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).getMem
        (m.getMem (regs .x12 + 104#64) + (m.getMem (regs .x11 + 24#64) <<< 4 +
          m.getMem (regs .x11 + 24#64) <<< 3) + BitVec.ofNat 64 o) =
        m.getMem (m.getMem (regs .x12 + 104#64) + (m.getMem (regs .x11 + 24#64) <<< 4 +
          m.getMem (regs .x11 + 24#64) <<< 3) + BitVec.ofNat 64 o) by
      rw [MachineState.getMem_setMem_ne (hne o ho _ 24 rfl (by omega) (by omega)),
        MachineState.getMem_setMem_ne (hne o ho _ 16 rfl (by omega) (by omega)),
        MachineState.getMem_setMem_ne (hne o ho _ 8 rfl (by omega) (by omega))])
    have kt := k0 0 (by omega)
    have kv := k0 8 (by omega)
    rw [BitVec.add_zero] at kt
    rw [kt] at hc
    have htag : m.getMem (plAt (regs .x11) (regs .x12) m) &&& 1#64 ≠ 0#64 := hc
    have h := hpre_22 trivial
    unfold osBudgetL at h
    simp only [htag, ↓reduceIte] at h
    refine tailL env p i L hp hL hnS hsp hk hpre_3 hpre_23 hpre_24 hpre_6 hpre_7 ⟨hpre_2 ▸ hpre_8, hpre_9⟩
      hpre_10 hpre_11 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hP, hO, hn⟩ ?_
      ⟨htag, ?_⟩
    · unfold Fits stBudget
      simp only [Tactic.rf]
      rw [hn, kv]
      exact h
    · simp only [Tactic.rf]
      rw [kv]
      exact Nat.add_comm _ _

/-- `PreL` at the heap end `hE = NEXT + osBudgetL`: the slot, the claim, the layout and the placements `Owned`, so
    `Placed`; the point `OwnSlice` (`OwnSliceB.lower`). -/
theorem preL_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreL env) ret top regs m)
    (hle : (env.next m).toNat + osBudgetL regs m = hE.toNat) : PreL (env.lowerHeap hE) regs m := by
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

/-- **`on_stack`'s heap use**: `NEXT` at most `osBudgetL` higher (`HoldsT.within`). -/
theorem withinL {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specL env p i need)
    (hl : ∀ hE, specL (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreL env)
      (fun regs m r' m' => PostL env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + osBudgetL regs m)
      (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize) :=
  HoldsT.within (Pre := PreL) h hl fun _ _ _ _ _ h hE => preL_lower h hE

end Rv64mc.Proof.Bus.OnStackBL

/-- info: 'Rv64mc.Proof.Bus.OnStackBL.totalL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.OnStackBL.totalL
