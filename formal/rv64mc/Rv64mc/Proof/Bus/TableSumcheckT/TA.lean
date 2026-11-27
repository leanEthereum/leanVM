/-
  Rv64mc.Proof.Bus.TableSumcheckT.TA

  The terminal loop of `table_sumcheck`, the start of a pass (instructions 330 to 348): the accumulator's and the
  weight's spills, the table's kind, `n_constraints`, and the constraint powers' range `[x20, x20 + nc)` checked
  against their length (`slice_index_fail` otherwise). What a pass keeps of memory is `PM`, carried across calls
  (`pm_call`), frame stores (`pm_slot`) and stores into what the pass allocated (`pm_buf`).

  ## Main definitions

  * `PM`, `S349`

  ## Main results

  * `RowsOk.keepR`, `pm_of`, `pm_call`, `pm_slot`, `pm_buf`, `ta_ok`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.TF
import Rv64mc.Proof.Layout.TableT

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`RowsOk` kept** by a memory agreeing on the rows' buffer, `NEXT` no lower. -/
theorem RowsOk.keepR {env : Env} {m M X : MachineState} {RP L : Word} {n : Nat} (h : RowsOk env m M RP L n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : L.toNat ≠ 0 → ∀ b : Word, b.toNat < RP.toNat + 48 * L.toNat → X.getMem b = M.getMem b) :
    RowsOk env m X RP L n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.imp id fun ⟨a, b, c, d⟩ => ⟨a, b, c, by omega⟩, h2, h3, fun j hj => ?_⟩
  rcases h1 with h0 | ⟨hw, -, -, hR⟩
  · omega
  have hlt := hw.lt
  have hk' := hk (by omega)
  have e : (RP + BitVec.ofNat 64 (48 * j)).toNat = RP.toNat + 48 * j := toNat_add_ofNat (by omega)
  have e24 : (RP + BitVec.ofNat 64 (48 * j) + 24#64).toNat = RP.toNat + 48 * j + 24 := by
    rw [toNat_add_ofNat (by omega), e]
  obtain ⟨v1, v2⟩ := h4 j hj
  exact ⟨Layout.FormReprT.vecT_keep v1 hn fun b _ hb => hk' b (by omega),
    Layout.FormReprT.vecT_keep v2 hn fun b _ hb => hk' b (by omega)⟩

/-- **What a pass of the terminal loop keeps** of memory: `BaseM`, the frame's words `tcCs`, the rows' header and
    buffer with `n` rows, the weights. -/
def PM (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n : Nat)
    (M : MachineState) : Prop :=
  BaseM env ret top regs m M ∧ Saved top tcCs (tcVs regs W) M ∧ RH top RP (regs .x12) n M ∧
    RowsOk env m M RP (regs .x12) n ∧ PointOk env m M W (regs .x12)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {W RP : Word} {n : Nat}

theorem pm_of {R : Reg → Word} {Z t : Nat} (h : L6 env ret top regs m W RP n Z t R M) :
    PM env ret top regs m W RP n M :=
  ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **`PM` across a call** from `sp` writing at most the frame's slot `[sp + 0x90, sp + 0xa8)` and what it
    allocates; the frame's words outside its `out` read as before. -/
theorem pm_call {X : MachineState} {out' : Word → Prop} (hC : Ctx env top regs m)
    (hP : PM env ret top regs m W RP n M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551280#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → top.toNat - 192 ≤ a.toNat ∧ a.toNat < top.toNat - 168)
    (hk : ∀ a : Word, top + 18446744073709551280#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hx2 : regs .x2 = top) :
    PM env ret top regs m W RP n X ∧
      ∀ a : Word, top.toNat - 336 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := by
  obtain ⟨hB, hS, hR, hRo, hPt⟩ := hP
  have hl := env.layout
  have hnM := hB.1.1.2.1
  obtain ⟨hB1, rd⟩ := base_callF hC hB hlim hf hc hs (fun a ha => .inl (by have := hout a ha; omega)) hk hx2
  have rdk : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat →
      (a.toNat + 8 ≤ top.toNat - 192 ∨ top.toNat - 168 ≤ a.toNat) → X.getMem a = M.getMem a :=
    fun a h1 _ h3 => rd a h1 fun ha => by have := hout a ha; omega
  refine ⟨⟨hB1, Saved.keepOut (by omega) rdk ?_ hS, Saved.keepOut (by omega) rdk ?_ hR,
    hRo.keep hf.1 fun b hb => hf.getMem_below_next hnM hb fun ha => by have := hout b ha; omega,
    hPt.mono hf.1⟩, rd⟩ <;>
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BitVec.toNat_ofNat]
    omega

/-- **`PM` across a store into the frame** at `top + c`, below the slots and none of `PM`'s words. -/
theorem pm_slot {c v : Word} (hC : Ctx env top regs m) (hP : PM env ret top regs m W RP n M)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hc1 : c ∉ tcCs)
    (hc2 : c ∉ [18446744073709551488#64, 18446744073709551496#64, 18446744073709551504#64])
    (hlo : top.toNat - 336 ≤ (top + c).toNat) (hhi : (top + c).toNat + 112 ≤ top.toNat) :
    PM env ret top regs m W RP n (M.setMem (top + c) v) ∧ env.next (M.setMem (top + c) v) = env.next M := by
  obtain ⟨hB, hS, hR, hRo, hPt⟩ := hP
  have hl := env.layout
  have hnM := hB.1.1.2.1
  obtain ⟨b1, n1⟩ := base_slot hC hB hlim hlo hhi
  refine ⟨⟨b1, Saved.store hS hc1, Saved.store hR hc2,
    hRo.keep (by rw [n1]) fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    hPt.mono (by rw [n1])⟩, n1⟩

/-- **`PM` across a store into what the pass allocated**, at or above the rows' buffer and `NEXT` at the entry. -/
theorem pm_buf {a v : Word} (hC : Ctx env top regs m) (hP : PM env ret top regs m W RP n M)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hlo : (env.next m).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (env.next M).toNat)
    (hR : (regs .x12).toNat = 0 ∨ RP.toNat + 48 * (regs .x12).toNat ≤ a.toNat) :
    PM env ret top regs m W RP n (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  obtain ⟨hB, hS, hRH, hRo, hPt⟩ := hP
  have hl := env.layout
  have hnM := hB.1.1.2.1
  obtain ⟨b1, n1⟩ := base_fresh hC hB hlim hlo hhi
  have hk : ∀ b : Word, top.toNat - 336 ≤ b.toNat → b.toNat < top.toNat →
      (M.setMem a v).getMem b = M.getMem b :=
    fun b h1 _ => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  refine ⟨⟨b1, Saved.keep (by omega) hk Runtime.SavedT.slots_le hS, Saved.keep (by omega) hk
    Runtime.SavedT.slots_le hRH, hRo.keepR (by rw [n1]) fun h0 b hb =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hPt.mono (by rw [n1])⟩, n1⟩

/-- A doubleword `k` bytes into a window of `N` bytes: in the statement's windows. -/
theorem inWin_at {a b top : Word} {N k w : Nat} (h : InWin env a N) (hW : Windows env top m)
    (e : b.toNat = a.toNat + k) (hk : k + w ≤ N) : inWindow b w = true := by
  have := hW.heapEnd_le
  have := hW.nextAddr_ge
  have := env.layout
  rw [inWindow_iff, e]
  unfold InWin at h
  omega

/-- An addition that does not wrap, as the code checks it. -/
theorem nowrap {a b : Word} (h : a ≤ a + b) : (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.le_def, BitVec.toNat_add] at h
  rw [BitVec.toNat_add]
  have := a.isLt
  have := b.isLt
  rcases Nat.lt_or_ge (a.toNat + b.toNat) (2 ^ 64) with h1 | h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- `x <<< s` as `2^s x`, below the bound. -/
theorem shl_toNat {x : Word} {s : Nat} (h : 2 ^ s * x.toNat < 2 ^ 64) : (x <<< s).toNat = 2 ^ s * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact h), Nat.mul_comm]

/-- Instruction 349, at the table `t`: the rows' pointer `x8`, the size bound `x26`, `t` in `x22`, `16 t` in `x24`,
    `Z` in `x27`, the constraint powers' range `[x20, x18)` of `x21` elements within their length; `PM`. -/
def S349 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551280#64 ∧ R .x8 = RP ∧ R .x26 = 9223372036854775800#64) ∧ (R .x22).toNat = t ∧
    (R .x24).toNat = 16 * t ∧ (R .x27).toNat = Z ∧ (R .x20).toNat + (R .x21).toNat = (R .x18).toNat ∧
    (R .x18).toNat ≤ (regs .x28).toNat ∧ t < Z ∧ Z ≤ (regs .x12).toNat ∧ Z ≤ n ∧
    Z ≤ (regs .x16).toNat ∧
    PM env ret top regs m W RP n M

set_option rv_sym.heap true in
/-- **A pass's start** (instructions 330 to 348): the spills, the weight, the kind, `n_constraints`, the range
    check. -/
theorem ta_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needS : Nat} (hnC : 336 + needC ≤ need) (hnS : 336 + needS ≤ need)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needC)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat}
    (hok : ∀ R M, S349 env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 698, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L6 env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hP := pm_of hI
  obtain ⟨hR, h22, h27, htZ, hZL, hZn, hZf, -⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  obtain ⟨hB, -, -, -, hWt⟩ := id hP
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  clear hB
  obtain h0 | ⟨hTw, hTa⟩ := hC.tab
  · have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hlT := hTw.lt
  obtain h0 | ⟨hWw, hWa, -, -⟩ := hWt
  · omega
  have hlW := hWw.lt
  have hX := PLift.up hP
  clear hP
  rv_introT hR
  rv_symT hp stop [698] with [hL, hlim] using [hnc, hsf]
  rotate_right
  · have hP := hX.down
    obtain ⟨P3, -⟩ := pm_slot (c := 18446744073709551400#64) hC
      (pm_slot (c := 18446744073709551416#64) (v := R .x14) hC
        (pm_slot (c := 18446744073709551408#64) (v := R .x13) hC hP hlim (by decide) (by decide) (by tn)
          (by tn)).1 hlim (by decide) (by decide) (by tn) (by tn)).1 hlim (by decide) (by decide) (by tn) (by tn)
    obtain ⟨P4, -⟩ := pm_call hC P3 hlim hret1_14 hret1_17 hret1_15 (fun _ h => h.elim) (fun a h _ => keep1_1 a h)
      hx2
    have h30 : M.getMem (top + 18446744073709551328#64) = regs .x28 := hP.2.1.2.2.1
    have e := nowrap hc_1
    rw [BitVec.le_def, h30] at hc
    refine hok _ _ ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, htZ, hZL, hZn, hZf, P4⟩
    · rfl
    · rfl
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x24, shl_toNat (by omega), h22]; rfl
    · rw [Tactic.rf_get_x27]; exact h27
    · rw [Tactic.rf_get_x20, Tactic.rf_get_x21, Tactic.rf_get_x18, e]; omega
    · rw [Tactic.rf_get_x18]; exact hc
  all_goals
    have hs4 : (R .x22 <<< 4).toNat = 16 * t := by rw [shl_toNat (by omega), h22]; rfl
    have hs6 : (R .x22 <<< 6).toNat = 64 * t := by rw [shl_toNat (by omega), h22]; rfl
    have e1 : (W + R .x22 <<< 4).toNat = W.toNat + 16 * t := by rw [BitVec.toNat_add, hs4]; omega
    have e2 : (W + R .x22 <<< 4 + 8#64).toNat = W.toNat + (16 * t + 8) := by
      rw [BitVec.toNat_add, e1, BitVec.toNat_ofNat]; omega
    have e3 : (regs .x11 + (R .x22 <<< 6 + R .x22 <<< 4) + 72#64).toNat = (regs .x11).toNat + (80 * t + 72) := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hs4, hs6, BitVec.toNat_ofNat]; omega
  · exact inWin_at hWw hW e1 (by omega)
  · rw [e1]; have := hWa; omega
  · exact inWin_at hWw hW e2 (by omega)
  · rw [e2]; have := hWa; omega
  · exact inWin_at hTw hW e3 (by omega)
  · rw [e3]; omega

end Rv64mc.Proof.Bus.TableSumcheckT
