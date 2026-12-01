/-
  Rv64mc.Proof.Multilinear.StackOffsetsW.Loops

  `StackOffsetsT`'s parts re-run with the values: each invariant is `StackOffsetsT`'s, the sizes still in memory
  (`Sz`) and what the loops have computed so far (`Vals`).

  ## Main definitions

  * `Sz`, `MInvF`, `Inv66F`, `Inv74F`, `IInvF`, `FinF`, `OInvF`, `ExitF`, `PostF`

  ## Main results

  * `maxLoopF`, `innerF`, `outerF`, `midF`, `finF`, `exitF`
-/

import Rv64mc.Proof.Multilinear.StackOffsetsT
import Rv64mc.Proof.Multilinear.StackOffsetsW.Vals
import Rv64mc.Spec.Multilinear.StackOffsets

namespace Rv64mc.Proof.Multilinear.StackOffsetsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT)
open Rv64mc.Proof.Multilinear.StackOffsetsT
open Rv64mc.Gen.Verifier.Multilinear.StackOffsets (Link tmpl)

/-- The sizes `ws` still at `a1`. -/
def Sz (M : MachineState) (regs : Reg → Word) (ws : List Word) : Prop :=
  ∀ j (h : j < ws.length), M.getMem (regs .x11 + BitVec.ofNat 64 (8 * j)) = ws[j]

/-- The maximum's loop head with the running maximum of the sizes read so far in `x11`. -/
def MInvF (env : Env) (m : MachineState) (top ret P : Word) (regs : Reg → Word) (ws : List Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  MInv env m top ret P regs k R M ∧ Sz M regs ws ∧ WordsAt M P (init ws).1 ∧
    ∀ j, j + k + 2 = ws.length → (R .x11).toNat = ((ns ws).take (j + 1)).foldl max 0

/-- Instruction 66 with the largest size in `x11`. -/
def Inv66F (env : Env) (m : MachineState) (top ret P : Word) (regs : Reg → Word) (ws : List Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Inv66 env m top ret P regs R M ∧ Sz M regs ws ∧ WordsAt M P (init ws).1 ∧ (R .x11).toNat = big ws

set_option rv_sym.heap true in
/-- **The maximum's loop**, from its head to instruction 66, the running maximum carried. -/
theorem maxLoopF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top P : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {ws : List Word} (hlen : ws.length = (regs .x12).toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hW : Windows env top m)
    (hA : BufT env m (regs .x12) (regs .x11) 8)
    (hk : ∀ R M, Inv66F env m top ret P regs ws R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, MInvF env m top ret P regs ws k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 56, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (MInvF env m top ret P regs ws) fun k R M hIF ih => ?_
  obtain ⟨hI, hSz, hZ, hmx⟩ := hIF
  have hlay := env.layout
  obtain ⟨⟨hC, hP, hx13⟩, hx14, j, hj, hx12⟩ := id hI
  have hM := hC.1.2.2.2.2.2.2.2.2.2.2
  have hbuf := hC.2.2.2.2.2
  have hW1 := hW.heapEnd_le
  obtain ⟨a1, a2, a3⟩ : 0x10000000 ≤ (regs .x11).toNat ∧
      (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat ∧ (regs .x11).toNat % 8 = 0 := by
    rcases hA with h | ⟨h1, h2, h3⟩
    · omega
    · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
  have w12 := elem_ok (j := j + 1) (c := (regs .x12).toNat) a1 a2 a3 hnx hW1 (by rw [hx12]; omega) (by omega)
  have hs : (regs .x12 <<< 3).toNat = 8 * (regs .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have e14 : (regs .x11 + regs .x12 <<< 3).toNat = (regs .x11).toNat + 8 * (regs .x12).toNat := by
    rw [BitVec.toNat_add, hs]; omega
  have e12 : (R .x12 + 8#64).toNat = (R .x12).toNat + 8 := toNat_add_ofNat (by omega)
  have hv : M.getMem (R .x12) = ws[j + 1]'(by omega) := by
    rw [← hSz (j + 1) (by omega)]
    congr 1
    exact BitVec.eq_of_toNat_eq (by rw [hx12, toNat_add_ofNat (by omega)]; omega)
  have hmx1 : ((ns ws).take (j + 2)).foldl max 0 =
      max (R .x11).toNat (M.getMem (R .x12)).toNat := by
    rw [max_take ws (by omega), hmx j (by omega), hv]
  rv_introT hI
  rv_symT hp stop [56, 66, 52] with [_hL]
  all_goals rv_symT hp stop [56, 66] with [_hL]
  all_goals first
    | have hn : (R .x11).toNat = ((ns ws).take (j + 2)).foldl max 0 := by
        rw [hmx1, Nat.max_eq_left (Nat.le_of_lt (BitVec.lt_def.1 hc_1))]
      clear hc_1
    | have hn : (M.getMem (R .x12)).toNat = ((ns ws).take (j + 2)).foldl max 0 := by
        rw [hmx1, Nat.max_eq_right (BitVec.le_def.1 hc_1)]
      clear hc_1
  iterate 2
    · exact hk _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩, rfl, rfl, rfl, rfl, hbuf⟩,
        hP, rfl⟩, hSz, hZ,
        by have hn1 : j + 2 = ws.length := by
             have := congrArg BitVec.toNat hc; rw [e12, e14] at this; omega
           rw [← take_all, ← hn1]; exact hn⟩
    · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e12, e14]; omega))
      exact ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩,
        rfl, rfl, rfl, rfl, hbuf⟩,
        hP, rfl⟩, rfl, j + 1, by omega, by simp only [Tactic.rf]; rw [e12]; omega⟩, hSz, hZ,
        fun j' hj' => by rw [show j' = j + 1 by omega]; exact hn⟩

/-- A store at or above `NEXT` at entry keeps the sizes. -/
theorem sz_store {env : Env} {m M : MachineState} {regs : Reg → Word} {ws : List Word} {a v : Word}
    (h : Sz M regs ws) (hlen : ws.length = (regs .x12).toNat) (hA : BufT env m (regs .x12) (regs .x11) 8)
    (ha : (env.next m).toNat ≤ a.toNat) : Sz (M.setMem a v) regs ws := by
  intro j hj
  rcases hA with h0 | ⟨-, h2, -⟩
  · omega
  · unfold Env.Live at h2
    rw [MachineState.getMem_setMem_ne fun e => by
      have := congrArg BitVec.toNat e; rw [toNat_add_ofNat (by omega)] at this; omega]
    exact h j hj

/-- One step of a pass where the size differs. -/
theorem step_skip (ws : List Word) {s j : Nat} (hj : j < ws.length) (h : ws[j].toNat ≠ s) (st : List Word × Word) :
    Model.stackStep (ns ws) s st j = st := by
  unfold Model.stackStep
  rw [ite_eq_right (by simpa [List.getD_eq_getElem?_getD, hj] using h)]

/-- One step of a pass where the size is `s`: the offset placed, the cursor moved. -/
theorem step_hit (ws : List Word) {s j : Nat} (hj : j < ws.length) (h : ws[j].toNat = s) (st : List Word × Word) :
    Model.stackStep (ns ws) s st j = (st.1.set j st.2, st.2 + 1#64 <<< (s % 64)) := by
  unfold Model.stackStep
  rw [ite_eq_left (by simpa [List.getD_eq_getElem?_getD, hj] using h)]

/-- The outer loop's test (instruction 74) after the pass over `s`, its state `stF s`. -/
def Inv74F (env : Env) (m : MachineState) (top ret P : Word) (regs : Reg → Word) (ws : List Word) (s : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Inv74 env m top ret P regs s R M ∧ Sz M regs ws ∧ s.toNat ≤ big ws ∧ WordsAt M P (stF ws s.toNat).1 ∧
    R .x14 = (stF ws s.toNat).2

/-- The inner loop's head in the pass over `s`, the state after the sizes before the current one, the cursor's
    increment in `x17`. -/
def IInvF (env : Env) (m : MachineState) (top ret P : Word) (regs : Reg → Word) (ws : List Word) (s : Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  IInv env m top ret P regs s k R M ∧ Sz M regs ws ∧ s.toNat ≤ big ws ∧ R .x17 = 1#64 <<< (s.toNat % 64) ∧
    ∀ j, j + k + 1 = ws.length → WordsAt M P (stIn ws s.toNat j).1 ∧ R .x14 = (stIn ws s.toNat j).2

set_option rv_sym.heap true in
/-- **The inner loop**, from its head to the outer loop's test, the pass's state carried. -/
theorem innerF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 64 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top P s : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ws : List Word} (hlen : ws.length = (regs .x12).toNat)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hA : BufT env m (regs .x12) (regs .x11) 8)
    (hn0 : (regs .x12).toNat ≠ 0)
    (hk : ∀ R M, Inv74F env m top ret P regs ws s R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, IInvF env m top ret P regs ws s k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInvF env m top ret P regs ws s) fun k R M hIF ih => ?_
  obtain ⟨hI, hSz, hsb, hx17, hst⟩ := hIF
  have hlay := env.layout
  obtain ⟨⟨⟨⟨-, -, -, -, -, -, -, -, -, -, hM⟩, -, -, -, -, hbuf⟩, -, -, -, hx16⟩, j, hj, hx7, hx6, hx5, hx11⟩ := id hI
  obtain ⟨hWj, hcj⟩ := hst j (by omega)
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  obtain ⟨hP1, hP2, hP3, hP8⟩ := hbuf.resolve_left hn0
  obtain ⟨a1, a2, a3⟩ : 0x10000000 ≤ (regs .x11).toNat ∧
      (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat ∧ (regs .x11).toNat % 8 = 0 := by
    rcases hA with h | ⟨h1, h2, h3⟩
    · exact absurd h hn0
    · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
  have w7 := elem_ok (j := j) (c := (regs .x12).toNat) a1 a2 a3 hnx hW1 hx7 (by omega)
  have w6 := elem_ok (j := j) (c := (regs .x12).toNat) hP1 hP3 hP8 hnM hW1 hx6 (by omega)
  obtain ⟨hM1, hn1⟩ := store_ok (a := R .x6) (v := R .x14) (by omega) hM (by omega) (by omega)
  have h8 := Runtime.CloneT.toNat_add_neg (t := R .x5) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have hv : M.getMem (R .x7) = ws[j]'(by omega) := by
    rw [← hSz j (by omega), show R .x7 = regs .x11 + BitVec.ofNat 64 (8 * j) from
      BitVec.eq_of_toNat_eq (by rw [hx7, toNat_add_ofNat (by omega)])]
  have hSz1 := sz_store (a := R .x6) (v := R .x14) hSz hlen hA (by omega)
  have hW1' := wordsAt_set (v := R .x14) hWj (by rw [stIn_len]; omega) hx6
  rv_introT hI
  rv_symT hp stop [104, 74, 94] with [hL] using [hpb]
  all_goals rv_symT hp stop [104, 74] with [hL]
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [h8] at this; simp at this; omega
    have e : stIn ws s.toNat (j + 1) = stIn ws s.toNat j := by
      rw [stIn_succ, step_skip ws _ (fun h => hc_1 (by rw [hv]; exact BitVec.eq_of_toNat_eq h))]
    have ef : stF ws s.toNat = stIn ws s.toNat j := by rw [← stIn_all ws hsb, show ws.length = j + 1 by omega, e]
    exact hk _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩, rfl, rfl, rfl, rfl, hbuf⟩,
      rfl, rfl, rfl, rfl⟩,
      hSz, hsb, by rw [ef]; exact hWj, by simp only [Tactic.rf]; rw [ef]; exact hcj⟩
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h8]; simp; omega))
    have e : stIn ws s.toNat (j + 1) = stIn ws s.toNat j := by
      rw [stIn_succ, step_skip ws _ (fun h => hc_1 (by rw [hv]; exact BitVec.eq_of_toNat_eq h))]
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩,
      rfl, rfl, rfl, rfl, hbuf⟩,
      rfl, rfl, rfl, rfl⟩, j + 1, by omega, ?_, ?_, ?_, ?_⟩, hSz, hsb, ?_, fun j' hj' => ?_⟩ <;> simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [h8]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · exact hx17
    · rw [show j' = j + 1 by omega, e]; exact ⟨hWj, hcj⟩
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [h8] at this; simp at this; omega
    have e : stIn ws s.toNat (j + 1) = ((stIn ws s.toNat j).1.set j (R .x14), R .x14 + R .x17) := by
      rw [stIn_succ, step_hit ws _ (by rw [← hv, hc_1]), hx17, ← hcj]
    have ef : stF ws s.toNat = ((stIn ws s.toNat j).1.set j (R .x14), R .x14 + R .x17) := by
      rw [← stIn_all ws hsb, show ws.length = j + 1 by omega, e]
    exact hk _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1⟩, rfl, rfl, rfl, rfl,
      .inr ⟨hP1, hP2, by rw [hn1]; exact hP3, hP8⟩⟩, rfl, rfl, rfl, rfl⟩,
      hSz1, hsb, by rw [ef]; exact hW1', by simp only [Tactic.rf]; rw [ef]⟩
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h8]; simp; omega))
    have e : stIn ws s.toNat (j + 1) = ((stIn ws s.toNat j).1.set j (R .x14), R .x14 + R .x17) := by
      rw [stIn_succ, step_hit ws _ (by rw [← hv, hc_1]), hx17, ← hcj]
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1⟩, rfl, rfl, rfl, rfl,
      .inr ⟨hP1, hP2, by rw [hn1]; exact hP3, hP8⟩⟩, rfl, rfl, rfl, rfl⟩, j + 1, by omega, ?_, ?_, ?_,
      ?_⟩, hSz1, hsb, ?_,
      fun j' hj' => ?_⟩ <;> simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [h8]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · exact hx17
    · rw [show j' = j + 1 by omega, e]; exact ⟨hW1', rfl⟩

/-- After the loops (instruction 116): every pass done, the offsets and the cursor `stF 0`. -/
def FinF (env : Env) (m : MachineState) (top ret P : Word) (regs : Reg → Word) (ws : List Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret P regs R M ∧ R .x12 = P ∧ WordsAt M P (stF ws 0).1 ∧ R .x14 = (stF ws 0).2

/-- The outer loop's head with the passes over the sizes above `k` done. -/
def OInvF (env : Env) (m : MachineState) (top ret P : Word) (regs : Reg → Word) (ws : List Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  OInv env m top ret P regs k R M ∧ Sz M regs ws ∧ k ≤ big ws ∧ WordsAt M P (stF ws (k + 1)).1 ∧
    R .x14 = (stF ws (k + 1)).2

set_option rv_sym.heap true in
/-- **The outer loop**, one pass per size from the largest down to `0`, to instruction 116. -/
theorem outerF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 64 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top P : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ws : List Word} (hlen : ws.length = (regs .x12).toNat)
    (hfin : ∀ R M, FinF env m top ret P regs ws R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hA : BufT env m (regs .x12) (regs .x11) 8) :
    ∀ k R M, OInvF env m top ret P regs ws k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvF env m top ret P regs ws) fun k R M hIF ih => ?_
  obtain ⟨hI, hSz, hkb, hWk, hck⟩ := hIF
  have hlay := env.layout
  have hx := hI.2.2.2.2
  have h74 : ∀ R' M', Inv74F env m top ret P regs ws (R .x11) R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R', M'⟩ := by
    intro R' M' hJF
    obtain ⟨hJ, hSz', hsb, hWs, hcs⟩ := hJF
    obtain ⟨hC, -, -, -, -⟩ := id hJ
    have hM := hC.1.2.2.2.2.2.2.2.2.2.2
    have hbuf := hC.2.2.2.2.2
    rv_introT hJ
    rv_symT hp stop [78, 116] with [hL]
    · have e0 : (R .x11).toNat = 0 := by rw [hc]; rfl
      exact hfin _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩, rfl, rfl, rfl, rfl, hbuf⟩, rfl,
        by rw [← e0]; exact hWs, by simp only [Tactic.rf]; rw [hcs, e0]⟩
    · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [hx, h0]; rfl))
      have e1 : ((R .x11 + 18446744073709551615#64).toNat) = k - 1 := by
        rw [Runtime.CloneT.toNat_add_neg (c := 18446744073709551615#64) (k := 1) rfl (by omega)]; omega
      have ek : k - 1 + 1 = (R .x11).toNat := by omega
      exact ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩,
        rfl, rfl, rfl, rfl, hbuf⟩,
        rfl, rfl, rfl, by simp only [Tactic.rf]; exact e1⟩, hSz', by omega, by rw [ek]; exact hWs,
        by simp only [Tactic.rf]; rw [ek]; exact hcs⟩
  obtain ⟨hC, -, -, -, -⟩ := id hI
  have hM := hC.1.2.2.2.2.2.2.2.2.2.2
  have hbuf := hC.2.2.2.2.2
  have hs : (regs .x12 <<< 3).toNat = 8 * (regs .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rv_introT hI
  rv_symT hp stop [74, 104] with [hL]
  · have hn : ws.length = 0 := by rw [hlen, hc]; rfl
    have ef : stF ws (R .x11).toNat = stF ws (k + 1) := by rw [hx]; exact stF_nil ws hn hkb
    exact h74 _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩, rfl, rfl, rfl, rfl, hbuf⟩,
      rfl, rfl, rfl, rfl⟩,
      hSz, by omega, by rw [ef]; exact hWk, by simp only [Tactic.rf]; rw [ef]; exact hck⟩
  · have hn0 : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine innerF hp hL hnP hpb hlen hstop hstk hnx hW h16 hA hn0 h74 ((regs .x12).toNat - 1) _ _
      ⟨⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩, rfl, rfl, rfl, rfl, hbuf⟩, rfl, rfl, rfl, rfl⟩, 0,
        by omega, ?_, ?_, ?_, ?_⟩, hSz, by omega, ?_, fun j hj => ?_⟩ <;> simp only [Tactic.rf]
    · omega
    · omega
    · rw [hs]; omega
    · rfl
    · exact shl_eq _
    · rw [show j = 0 by omega, stIn, List.range_zero, List.foldl_nil, hx]; exact ⟨hWk, hck⟩

set_option rv_sym.heap true in
/-- **From instruction 66**, the largest size found, to the outer loop's head: no pass done yet. -/
theorem midF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top P : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {ws : List Word} (hstk : env.stackLimit.toNat + 64 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0)
    (hk : ∀ k R M, OInvF env m top ret P regs ws k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv66F env m top ret P regs ws R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hIF
  obtain ⟨hI, hSz, hZ, hbig⟩ := hIF
  obtain ⟨hC, -, -⟩ := id hI
  have hM := hC.1.2.2.2.2.2.2.2.2.2.2
  have hbuf := hC.2.2.2.2.2
  have hlay := env.layout
  have e40 := Runtime.CloneT.toNat_add_neg (t := top) (c := 18446744073709551576#64) (k := 40) rfl (by omega)
  have hw40 : inWindow (top + 18446744073709551576#64) 8 = true := by
    have := hW.top_le
    have := hW.nextAddr_ge
    rw [inWindow_iff, e40]; omega
  have ha40 : (top + 18446744073709551576#64).toNat % 8 = 0 := by rw [e40]; omega
  have ef : stF ws ((R .x11).toNat + 1) = init ws := by rw [hbig]; exact stF_top ws
  rv_introT hI
  rv_symT hp stop [78] with [_hL]
  exact hk _ _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩, rfl, rfl, rfl, rfl, hbuf⟩, hI_23, rfl, rfl,
    rfl⟩, hSz, by simp only [Tactic.rf]; omega, by simp only [Tactic.rf]; rw [ef]; exact hZ,
    by simp only [Tactic.rf]; rw [ef]; rfl⟩

/-- The result's stores (instruction 210): the log of the final cursor in `x11`. -/
def ExitF (env : Env) (m : MachineState) (top ret P : Word) (regs : Reg → Word) (ws : List Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret P regs R M ∧ R .x12 = P ∧ WordsAt M P (stF ws 0).1 ∧
    R .x11 = BitVec.ofNat 64 (Model.log2CeilRust (stF ws 0).2)

set_option rv_sym.heap true in
/-- **After the loops**, from instruction 116 to 210: the `log2_ceil` of the cursor. -/
theorem finF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top P : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {ws : List Word}
    (hk : ∀ R M, ExitF env m top ret P regs ws R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, FinF env m top ret P regs ws R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hIF
  obtain ⟨hI, hP, hW0, hc0⟩ := hIF
  have hlay := env.layout
  obtain ⟨hB, -, -, -, -, hbuf⟩ := id hI
  rv_introT hI
  rv_symT hp stop [210] with [_hL]
  · exact hk _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hB.2.2.2.2.2.2.2.2.2.2⟩,
      rfl, rfl, rfl, rfl, hbuf⟩,
      hP, hW0, by simp only [Tactic.rf]; rw [← hc0]; exact log_zero hc⟩
  · exact hk _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hB.2.2.2.2.2.2.2.2.2.2⟩,
      rfl, rfl, rfl, rfl, hbuf⟩,
      hP, hW0, by simp only [Tactic.rf]; rw [← hc0]; exact log_pos _⟩

/-- **The functional postcondition**: `StackOffsetsT`'s and `StackOffsets.Post` (the offsets and the log
    `Model.stackOffsetsRust` gives). -/
def PostF (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Runtime.CloneT.ClonePostT env 8 regs m r' m' ∧ Spec.Multilinear.StackOffsets.Post env ws regs m r' m'

set_option rv_sym.heap true in
/-- **The return**, from instruction 210: the result's four words, then the saved registers. -/
theorem exitF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top P : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {ws : List Word} (hlen : ws.length = (regs .x12).toNat)
    (hx12 : regs .x12 = BitVec.ofNat 64 ws.length)
    (hk : ∀ r' m', HoldsT.post env (PostF env ws) (Spec.Whir.SretOut 32) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + 64 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 32) (hwin : InWin env (regs .x10) 32) (hal : (regs .x10).toNat % 8 = 0)
    (hn8 : (regs .x12).toNat * 8 < 2 ^ 63) :
    ∀ R M, ExitF env m top ret P regs ws R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hIF
  obtain ⟨hI, hP, hWo, hx11⟩ := hIF
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hM⟩, -, -, -, -, hbuf⟩ := id hI
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  obtain ⟨hM', hn', r0, r8, r16⟩ := hdr4 (v0 := regs .x12) (v1 := R .x12) (v2 := regs .x12) (v3 := R .x11) (by omega)
    rfl hown hwin hM
  obtain ⟨⟨s1, s2, s3, s4⟩, hF, hS, hc⟩ := hM'
  have hl : (stF ws 0).1.length = ws.length := stF_len ws 0
  have h32 := hown.2
  have hap : ∀ c : Nat, c ≤ 24 → (stF ws 0).1.length = 0 ∨
      (regs .x10 + BitVec.ofNat 64 c).toNat + 8 ≤ P.toNat ∨
      P.toNat + 8 * (stF ws 0).1.length ≤ (regs .x10 + BitVec.ofNat 64 c).toNat := fun c hc => by
    rw [toNat_add_ofNat (by omega), hl]
    rcases hbuf with h0 | ⟨h1, h2, h3, -⟩
    · omega
    · have := hW.heapEnd_le; rcases hown.1 with h | h <;> omega
  have hWf : WordsAt ((((M.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) (R .x12)).setMem
      (regs .x10 + 16#64) (regs .x12)).setMem (regs .x10 + 24#64) (R .x11)) P (stF ws 0).1 :=
    wordsAt_apart (wordsAt_apart (wordsAt_apart (wordsAt_apart hWo (by simpa using hap 0 (by omega)))
      (hap 8 (by omega))) (hap 16 (by omega))) (hap 24 (by omega))
  have hPost : ∀ r, PostF env ws regs m r ((((M.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64)
      (R .x12)).setMem (regs .x10 + 16#64) (regs .x12)).setMem (regs .x10 + 24#64) (R .x11)) := fun r =>
    ⟨Runtime.VecHdrT.post_ok (Runtime.MemsetT.InWin.sub hwin (Nat.le_refl _) (by omega)) hal r0 r8 r16
      (by rcases hbuf with h0 | ⟨h1, h2, h3, h4⟩
          · exact .inl h0
          · exact .inr ⟨by rw [hP]; exact h1, by rw [hP]; exact h2, by rw [hn', hP]; omega, by rw [hP]; exact h4⟩)
      hn8,
     ⟨⟨P, ws.length, ⟨by rw [Runtime.VecHdrT.vecPtr_eq, r8, hP], by rw [Runtime.VecHdrT.vecCap_eq, r0, hx12],
        by rw [Runtime.VecHdrT.vecLen_eq, r16, hx12, rust_eq, hl], by rw [rust_eq, hl], by omega,
        by rw [rust_eq]; exact hWf⟩,
        by rcases hbuf with h0 | ⟨h1, h2, h3, h4⟩
           · exact .inl (by omega)
           · exact .inr ⟨h2, by rw [hn']; omega⟩⟩,
      by rw [MachineState.getMem_setMem_eq, hx11, rust_eq]⟩⟩
  rv_introT hI
  rv_symT hp with [_hL]
  refine ⟨?_, ?_, ?_, hPost _⟩ <;> rv_closeT

end Rv64mc.Proof.Multilinear.StackOffsetsW
