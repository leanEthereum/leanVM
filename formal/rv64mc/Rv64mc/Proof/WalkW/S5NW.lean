/-
  Rv64mc.Proof.WalkW.S5NW

  The step to the next row of `walk`'s column claims' loop (template labels 321 to 325), `WalkT.nx` re-run with the
  functional fact carried: from `N321W` at `k` (row `k`'s claims pushed, the length in `s2`) the length stored, to
  the loop head at `k + 1` (`OInvW`) or, after the sixth row, to label 382 (`I382W`, every row's claims: the six
  column bases cut the rows at six, `tableClaims_take`). The column claims' fact survives a store or a call that keeps
  what it reads (`fcw_ks`): the heap below `NEXT`, the frame at and above `top`, the words `PW`, the transcript's
  proof owned.

  ## Main results

  * `ptr_keep`, `fcw_ks`, `tableClaims_take`, `nxW`
-/

import Rv64mc.Proof.WalkW.S5AW

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Spec.Bus (ColumnClaimAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)
open S5P

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A live column claim's point pointer kept** by `HeapKept`. -/
theorem ptr_keep {M X : MachineState} (hH : HeapKept env M X) {a : Word} {c : ColumnClaim}
    (h : ColumnClaimAt env M a c) (hl : env.Live M a Layouts.ColumnClaim.byteSize) :
    vecPtr X (a + BitVec.ofNat 64 Layouts.ColumnClaim.point) =
      vecPtr M (a + BitVec.ofNat 64 Layouts.ColumnClaim.point) := by
  obtain ⟨-, -, ⟨cap, hv⟩, h4, -⟩ := h
  simp only [Layouts.ColumnClaim.byteSize] at hl
  have l0 : env.Live M (a + BitVec.ofNat 64 Layouts.ColumnClaim.point) 24 := live_sub hl (by decide)
  exact (hv.keep (by unfold Env.Live at l0; have := (env.next M).isLt; simp only [Layouts.Vec.byteSize]; omega)
    (hH.keeps l0) fun he => keepEList hH he (by rw [List.length_map]; exact h4)).ptr_eq

/-- **`PtsAway` kept** by `HeapKept`, the claims live. -/
theorem ptsAway_keep {Ms M X : MachineState} (hH : HeapKept env M X) {nb : Nat} {c q l : Word}
    {cs : List ColumnClaim} (hc : CCs env M q l cs) (h : PtsAway env Ms M nb c q cs) : PtsAway env Ms X nb c q cs := by
  intro j hj hb
  rw [ptr_keep hH (hc.1.2 j hj) (ArrayAt.live_elem hc.2 hj)]
  exact h j hj hb

/-- **The column claims' fact kept** by a memory `KS` to the state, the transcript's proof owned. -/
theorem fcw_ks {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word} {Ms M X : MachineState}
    {c0 q0 rq rn c q l q13 : Word} {cs : List (List E × List E) → List ColumnClaim}
    (h : FCw env bc pi pf top Ms c0 q0 rq rn cs c q l M) (hks : KS env top M X)
    (hpO : env.Owned M top q13 Layouts.Proof.byteSize) (h328 : M.getMem (tr top + 328#64) = q13)
    (hlim : 1264 ≤ top.toNat) : FCw env bc pi pf top Ms c0 q0 rq rn cs c q l X := by
  obtain ⟨g, bus, evs, tk, ⟨hR, hT⟩, hgo, hbo, hsep, hel, hw, hcc, hpa⟩ := h
  have hH : HeapKept env M X := ⟨hks.ag.next, hks.ag.below⟩
  refine ⟨g, bus, evs, tk, ⟨hR, S2P.trAt_keep hT hks.ag (fun b h1 h2 => hks.fw b ?_) hlim h328 hpO⟩, hgo, hbo,
    hsep, hel, fun b hb => ((hks.rl (lo := 0) (hi := 0)).2 b hb).trans (hw b hb), cCs_keep hH hcc,
    ptsAway_keep hH hcc hpa⟩
  unfold PW; omega

/-- A zip with a list no longer than `k` reads only `k` elements of the other. -/
theorem zip_take_of_le {α β : Type} : ∀ (l : List α) (xs : List β) (k : Nat), l.length ≤ k →
    l.zip (xs.take k) = l.zip xs
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => by simp
  | _ :: _, _ :: _, 0, h => absurd h (by simp)
  | a :: l, x :: xs, k + 1, h => by
    simp only [List.take_succ_cons, List.zip_cons_cons]
    rw [zip_take_of_le l xs k (by simpa using h)]

/-- The six column bases cut the rows at six. -/
theorem tableClaims_take {evs : List (List E × List E)} {k : Nat} (h : 6 ≤ k ∨ evs.length ≤ k) :
    Model.tableClaimsRust (evs.take k) = Model.tableClaimsRust evs := by
  rcases h with h | h
  · have hb : Model.globalColumnBasesRust.length = 6 := by decide
    unfold Model.tableClaimsRust
    rw [zip_take_of_le _ _ _ (by omega)]
  · rw [List.take_of_length_le h]

set_option hygiene false in
/-- One frame store of `St5.frame`, its side goals closed. -/
local macro "s5f" : tactic => `(tactic| refine St5.frame ?_ hC hH hlim (by tn) (by tn)
  (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  (by unfold W5; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The next row** (labels 321 to 325): from `N321W` at `k` to the loop head at `k + 1`, or after the sixth row to
    label 382. -/
theorem nxW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) {Ms : MachineState}
    {c0 q0 rq rn : Word}
    (hH : H5 env top regs m Ms c0 q0) {k : Nat}
    (gL : ∀ R M, OInvW Ms c0 q0 rq rn (k + 1) bc pi pf env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 652, ret, top⟩ :: rest, R, M⟩)
    (gX : Goes env p i Q ret top rest regs m 764 (I382W Ms c0 q0 rq rn bc pi pf)) :
    Goes env p i Q ret top rest regs m 642 (N321W Ms c0 q0 rq rn k bc pi pf) := by
  intro R M ⟨⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, c, q, l, hS, h18, h25, hc8, hd0, h90⟩, hF⟩
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hS.base.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have h328 : M.getMem (tr top + 328#64) = regs .x13 := hS.base.2.2.2
  rw [hc8, hd0] at hF
  have hX := PLift.up (And.intro hS (And.intro hF (And.intro hpO h328)))
  clear hS hF hpO h328
  rv_introT hR'
  rv_symT hp stop [652, 764] with [hlim]
  · obtain ⟨hS, hF, hpO, h328⟩ := hX.down
    have hks : KS env top M (M.setMem (top + 18446744073709551336#64) (R .x18)) :=
      KS.st KS.refl hnx hlim (by tn) (by tn) (by unfold PW; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hF' := fcw_ks hF hks hpO h328 (by omega)
    have h6 : k + 1 = 6 := by
      have e := congrArg BitVec.toNat hc
      rw [h19] at e
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
      omega
    have et : (fun evs : List (List E × List E) => Model.tableClaimsRust (evs.take (k + 1))) =
        Model.tableClaimsRust := funext fun _ => tableClaims_take (.inl (by omega))
    rw [et] at hF'
    refine gX _ _ ⟨⟨rfl, h8, h22, ?_, ?_, c, q, l, ?_, h18, h25, ?_, ?_, ?_⟩, ?_⟩
    on_goal 7 =>
      unfold FC
      have w1 : (M.setMem (top + 18446744073709551336#64) (R .x18)).getMem (top + 18446744073709551320#64) = c := by
        simp (config := { decide := true }) only [MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj,
          not_false_eq_true]; exact hc8
      have w2 : (M.setMem (top + 18446744073709551336#64) (R .x18)).getMem (top + 18446744073709551328#64) = q := by
        simp (config := { decide := true }) only [MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj,
          not_false_eq_true]; exact hd0
      rw [w1, w2, MachineState.getMem_setMem_eq]
      exact hF'
    on_goal 3 => s5f; exact hS
    all_goals simp (config := { decide := true }) only [MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true]
    exacts [h28, h30, hc8, hd0, h18]
  · obtain ⟨hS, hF, hpO, h328⟩ := hX.down
    have hks : KS env top M (M.setMem (top + 18446744073709551336#64) (R .x18)) :=
      KS.st KS.refl hnx hlim (by tn) (by tn) (by unfold PW; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hF' := fcw_ks hF hks hpO h328 (by omega)
    have hk5 : k + 1 < 6 := by
      refine Nat.lt_of_le_of_ne hk6 fun h => hc ?_
      obtain rfl : k = 5 := by omega
      rw [h19]; rfl
    refine gL _ _ ⟨⟨rfl, h8, h22, ?_, ?_, hk5, hkn, ?_, ?_, ?_, c, q, l, ?_, h18, h25, ?_, ?_, ?_, ?_⟩, ?_⟩
    on_goal 11 =>
      unfold FC
      have w1 : (M.setMem (top + 18446744073709551336#64) (R .x18)).getMem (top + 18446744073709551320#64) = c := by
        simp (config := { decide := true }) only [MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj,
          not_false_eq_true]; exact hc8
      have w2 : (M.setMem (top + 18446744073709551336#64) (R .x18)).getMem (top + 18446744073709551328#64) = q := by
        simp (config := { decide := true }) only [MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj,
          not_false_eq_true]; exact hd0
      rw [w1, w2, MachineState.getMem_setMem_eq]
      exact hF'
    on_goal 6 => s5f; exact hS
    all_goals simp (config := { decide := true }) only [Tactic.rf, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true]
    · rw [h19]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [h27, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exacts [h88, h28, h30, hc8, hd0, h18, h90]

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.nxW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.nxW
