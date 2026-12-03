/-
  Rv64mcFaithful.ProofF.Bus.Selectors.Step

  **`from_iter` with closure 3: the call of `eq_above`** (wave B2), labels 40 to 44: `point`'s pointer and length
  read through `&point`, then `Placement::eq_above(&pls[j], point)` (F's `EqAboveC`, scoped), to `Mid` at label 45.
  The placement and `point`'s slice are kept by the call (`KeptH`, at a lower stack top and over more blocks in use);
  the result's block, in use, keeps the selectors written so far; the callee's stop is the caller's, at a peak no
  lower (`stop_call`).

  ## Main results

  * `placement_keep`, `elist_keep`, `stop_call`, `step`
-/

import Rv64mcFaithful.ProofF.Bus.Selectors.After

namespace Rv64mc.ProofF.Bus.Selectors

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH0a73a2e7.FromIter (Link tmpl)

/-- **A placement survives** a run that keeps its 16 bytes. -/
theorem placement_keep {M M' : MachineState} {a : Word} {pl : Model.PlacementRust}
    (hk : ∀ y : Word, a.toNat ≤ y.toNat → y.toNat < a.toNat + 16 → M'.getMem y = M.getMem y)
    (h : PlacementAtH M a pl) (ha : a.toNat + 16 ≤ 2 ^ 64) : PlacementAtH M' a pl := by
  obtain ⟨h0, h1, h2⟩ := h
  have e0 : (a + BitVec.ofNat 64 GenF.Layouts.Placement.variables).toNat = a.toNat := by
    simp only [GenF.Layouts.Placement.variables, BitVec.add_zero]
  have e1 : (a + BitVec.ofNat 64 GenF.Layouts.Placement.index).toNat = a.toNat + 8 :=
    toNat_add_lt (by simp only [GenF.Layouts.Placement.index]; omega)
  exact ⟨h0, by rw [hk _ (by omega) (by omega)]; exact h1, by rw [hk _ (by omega) (by omega)]; exact h2⟩

/-- **A list of `E`s survives** a run that keeps its bytes. -/
theorem elist_keep {M M' : MachineState} {a : Word} {es : List (Word × Word)}
    (hk : ∀ y : Word, a.toNat ≤ y.toNat → y.toNat < a.toNat + 16 * es.length → M'.getMem y = M.getMem y)
    (h : EListAtH M a es) : EListAtH M' a es := by
  obtain ⟨hb, he⟩ := h
  simp only [GenF.Layouts.E.byteSize] at hb he
  refine ⟨by simpa only [GenF.Layouts.E.byteSize] using hb, fun k hk' => ?_⟩
  simp only [GenF.Layouts.E.byteSize]
  have hx : (a + BitVec.ofNat 64 (16 * k)).toNat = a.toNat + 16 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact EAtH.keep (fun y h1 h2 => hk y (by omega) (by omega)) (he k hk') (by omega)

/-- **What the caller reads at `ReadAtH`** lies outside its entry's write set, from a ghost over more blocks. -/
theorem readAt_notW {env : EnvH} {live lv : List Hole} {g : LHeap} (hg : GhostOk env.alloc g lv)
    (hl : ∀ b ∈ live, b ∈ lv) {regs : Reg → Word} {m : MachineState} {a : Word} {n : Nat}
    (hsp : env.stackLimit.toNat ≤ (regs .x2).toNat) (h : ReadAtH live (regs .x2) a n) :
    ∀ y : Word, a.toNat ≤ y.toNat → y.toNat < a.toNat + n →
      ¬ HeapW env live [] (fun _ _ _ => False) regs m y := by
  have hly := env.layout
  have hst := env.stat_le_stack
  have hao := env.alloc_ok.2.2.1
  obtain ⟨h8, h | ⟨b, hb, h1, h2⟩⟩ := h
  · intro y hy1 hy2 hw
    rcases hw with ⟨-, hw⟩ | hw | ⟨-, hw⟩ | ⟨-, hw, -⟩
    · omega
    · exact hw
    · omega
    · omega
  · have hk := hg.2.2.1.block b (hl b hb)
    rw [hg.1, hg.2.1] at hk
    simp only [Hole.stop] at hk
    intro y hy1 hy2 hw
    rcases hw with ⟨hw1, -⟩ | hw | ⟨hw1, hw2⟩ | ⟨-, -, hw⟩
    · omega
    · exact hw
    · omega
    · exact hw ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The callee's stop is the caller's**: `eq_above` stops only without `Room` for its peak above the result's
block, at most the caller's peak. -/
theorem stop_call {ae : AllocEnv} {τ n d D : Nat} (hd : d ≤ n) (h : ¬ Room ae (τ + D) (eqAboveP d)) :
    ¬ Room ae τ (D + eqAboveP n) := fun hr => h (by
  unfold Room at hr ⊢
  have : eqAboveP d ≤ eqAboveP n := by
    unfold eqAboveP
    split_ifs with h1 h2
    · omega
    · omega
    · omega
    · exact Rv64mc.Heap.Classes.alignSize_mono (by simp only [GenF.Layouts.E.byteSize]; omega)
  omega)

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 40 to 44**: from `Inv` at `k`, the call of `eq_above` on placement `j = n - 1 - k`, to `Mid`. -/
theorem step {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {pls : List Model.PlacementRust} {pt : List E} {Qw E22 : Word} {q : Nat}
    (F : Fx env p i L need Q ret top rest regs m live τ pls pt Qw E22 q) {k : Nat} {R : Reg → Word}
    {M : MachineState}
    (hI : Inv env live ⟨q, alignSize (16 * pls.length)⟩ (τ + alignSize (16 * pls.length)) top ret regs m pls pt Qw
      (m.getMem (regs .x11)) E22 k R M)
    (hk' : ∀ v R' M', Mid env live ⟨q, alignSize (16 * pls.length)⟩ (τ + alignSize (16 * pls.length)) top ret
      regs m pls pt Qw (m.getMem (regs .x11)) E22 k v R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hR, hkn, ⟨g, hA, hhi⟩, hFr, hSv, hSt, hW, hcd, vs, hvl, hel⟩ := hI
  obtain ⟨nE, hEA, hnE⟩ := F.hEA
  have hp := F.hp
  have hL := F.hL
  have hq := F.hq
  have hn28 := F.n28
  have hqt := F.qt
  have hqb := F.qb
  have hpre_2 := F.x2
  have hal16 := F.al
  have hstk := F.stk
  obtain ⟨-, -, -, -, h5, h6, h7, -, hSn, hpl, hPA, ⟨hPR, hES, hKS⟩, hvc⟩ := F.pre
  obtain ⟨hS8, hRO, hKP⟩ := hpl.resolve_left F.hn
  simp only [GenF.Layouts.Placement.byteSize] at hSn hRO hKP hPA
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  have hlim96 : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  obtain ⟨j, hjk⟩ : ∃ j, j = pls.length - 1 - k := ⟨_, rfl⟩
  rw [← hjk] at hR hvl
  have hj : j < pls.length := by omega
  have hsp : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [hpre_2]; omega
  have eS : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  -- the placement, read as at entry
  have hS16 : (m.getMem (regs .x11) + BitVec.ofNat 64 (16 * j)).toNat = (m.getMem (regs .x11)).toNat + 16 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hPl : PlacementAtH M (m.getMem (regs .x11) + BitVec.ofNat 64 (16 * j)) pls[j] :=
    placement_keep (fun y h1 h2 => hFr y (hKP y (by omega) (by omega))) (hPA j hj) (by omega)
  -- `point`'s header and slice, read as at entry
  have hPRk := readAt_notW (m := m) hA.1 (fun b hb => List.mem_cons_of_mem _ hb) hsp hPR
  have hPR8 := hPR.1
  simp only [GenF.Layouts.Vec.byteSize] at hPRk
  generalize hPRw : m.getMem (regs .x11 + 16#64) = PR at hPRk hPR8 hES hKS hR hPR
  simp only [GenF.Layouts.Vec.byteSize] at hPR
  have hPRb : PR.toNat + 24 < 2 ^ 64 := by
    rcases hPR.2 with h | ⟨b, hb, h1, h2⟩
    · omega
    · have hk := hA.1.2.2.1.block b (List.mem_cons_of_mem _ hb)
      rw [hA.1.1, hA.1.2.1] at hk
      simp only [Hole.stop] at hk
      omega
  have e8 : PR + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = PR + 8#64 := rfl
  have e16 : PR + BitVec.ofNat 64 GenF.Layouts.Vec.len = PR + 16#64 := rfl
  rw [e8] at hES hKS
  rw [e16] at hES
  have hM8 : M.getMem (PR + 8#64) = m.getMem (PR + 8#64) :=
    hFr _ (hPRk _ (by rw [toNat_add_lt (by omega)]; omega) (by rw [toNat_add_lt (by omega)]; omega))
  have hM16 : M.getMem (PR + 16#64) = m.getMem (PR + 16#64) :=
    hFr _ (hPRk _ (by rw [toNat_add_lt (by omega)]; omega) (by rw [toNat_add_lt (by omega)]; omega))
  generalize m.getMem (PR + 8#64) = Pp at hM8 hES hKS
  generalize m.getMem (PR + 16#64) = Pl at hM16 hES hKS
  obtain ⟨hPl1, hPl2, hPl3⟩ := hES
  have hES' : ESliceH env (top + 18446744073709551520#64) Pp Pl pt M := by
    refine ⟨hPl1, elist_keep (fun y h1 h2 => hFr y (hKS y h1 (by simpa using h2))) hPl2, ?_⟩
    rcases hPl3 with h | ⟨h1, h2, h3 | h3⟩
    · exact .inl h
    · exact .inr ⟨h1, h2, .inl h3⟩
    · exact .inr ⟨h1, h2, .inr (by rw [eS]; rw [hpre_2] at h3; omega)⟩
  have hKS' := kept_mono (sp' := top + 18446744073709551520#64) hKS (by rw [eS, hpre_2]; omega)
    (lv := ⟨q, alignSize (16 * pls.length)⟩ :: live) fun b hb => List.mem_cons_of_mem _ hb
  have hKP' := kept_mono (sp' := top + 18446744073709551520#64)
    (show KeptH env live [] (regs .x2) (m.getMem (regs .x11) + BitVec.ofNat 64 (16 * j)) 16 from
      fun y h1 h2 => hKP y (by omega) (by omega)) (by rw [eS, hpre_2]; omega)
    (lv := ⟨q, alignSize (16 * pls.length)⟩ :: live) fun b hb => List.mem_cons_of_mem _ hb
  have hRO' : ReadOk env (top + 18446744073709551520#64) (m.getMem (regs .x11) + BitVec.ofNat 64 (16 * j)) 16 :=
    readOk_sub hRO hS8 (by omega) (by omega) (by omega) (by norm_num) (by rw [eS, hpre_2]; omega)
  have hvc' : pls[j].variableCount ≤ pt.length := hvc _ (List.getElem_mem hj)
  have hPRw8 : ∀ o : Nat, o ≤ 16 → inWindow (PR + BitVec.ofNat 64 o) 8 = true := fun o ho => by
    rw [inWindow_iff, toNat_add_lt (by omega)]
    rcases hPR.2 with h | ⟨b, hb, h1, h2⟩
    · rw [hpre_2] at h; right; constructor <;> omega
    · have hk := hA.1.2.2.1.block b (List.mem_cons_of_mem _ hb)
      rw [hA.1.1, hA.1.2.1] at hk
      simp only [Hole.stop] at hk
      left; constructor <;> omega
  have hao := env.alloc_ok.2.2.1
  have hlay := env.layout
  rv_introT hR
  rv_symTH hp stop [90] with [hL] using [hEA pls[j] pt (⟨q, alignSize (16 * pls.length)⟩ :: live) []
    (τ + alignSize (16 * pls.length))]
  · exact hPRw8 8 (by norm_num)
  · exact hPRw8 16 (by norm_num)
  all_goals try simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10, Tactic.rf_get_x11,
    hM8, hM16]
  all_goals try first
    | exact hPl.2.1 | exact hPl.2.2 | exact hKP' | exact hES'.2.1.2 | exact hES'.2.2 | exact hKS'
    | exact ⟨g, hA, by simp, hhi⟩ | exact .inr (hRO'.resolve_left (by norm_num))
  -- the callee's stop
  · intro fr st r' m' hs hacc
    exact F.hstop fr st r' m' ⟨hs.1, by rw [F.hP]; exact stop_call (Nat.sub_le _ _) hs.2⟩ hacc
  -- the state after the call
  · obtain ⟨h', live', hA', -, rfl, ⟨v, hv, hv0, hv1⟩, -, -⟩ := hret1_16
    have hcf : ∀ y, ¬ HeapW env live [] (fun _ _ _ => False) regs m y → m1.getMem y = M.getMem y := fun y hy =>
      hret1_14 y fun hw => hy (by
        rcases hw with ⟨h1, h2⟩ | h | h | ⟨h1, h2, h3⟩
        · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2, eS] at h2
          exact .inl ⟨h1, by rw [hpre_2]; omega⟩
        · exact h.elim
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ =>
            h3 ⟨b, List.mem_cons_of_mem _ hb, by simp, hm⟩⟩)))
    have hcb : ∀ y : Word, q ≤ y.toNat → y.toNat < q + alignSize (16 * pls.length) → m1.getMem y = M.getMem y :=
      fun y h1 h2 => hret1_14 y fun hw => by
        rcases hw with ⟨h3, -⟩ | h | ⟨h3, -⟩ | ⟨-, -, h3⟩
        · omega
        · exact h
        · omega
        · exact h3 ⟨_, List.mem_cons_self .., by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
    have hcs : ∀ y : Word, top.toNat - 64 ≤ y.toNat → y.toNat < top.toNat → m1.getMem y = M.getMem y :=
      fun y h1 h2 => hret1_14 y fun hw => by
        rcases hw with ⟨-, h3⟩ | h | ⟨h3, h4⟩ | ⟨-, h3, -⟩
        · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2, eS] at h3; omega
        · exact h
        · omega
        · omega
    refine hk' v _ m1 ⟨⟨Tactic.rf_get_x2 .., by rw [Tactic.rf_get_x8, hjk], Tactic.rf_get_x9 ..,
      (Tactic.rf_get_x10 ..).trans hv0, (Tactic.rf_get_x11 ..).trans hv1,
      Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., by rw [Tactic.rf_get_x20, hPRw], by rw [Tactic.rf_get_x21, hjk],
      Tactic.rf_get_x22 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 ..,
      Tactic.rf_get_x27 ..⟩, ⟨hkn, by subst hjk; exact hv⟩,
      ⟨h', hA', ((GhostOk.hi_le_of_same hA.1 hA'.1 env.alloc_ok.2.1).trans hhi)⟩,
      fun y hy => (hcf y hy).trans (hFr y hy), fun y h1 h2 => (hcs y h1 h2).trans (hSv y h1 h2), hret1_15,
      hW.after (by rw [hret1_17, hcd]), by rw [hret1_17, hcd], vs, hvl.trans hjk, fun t ht ht' => ?_⟩
    have hx : (Qw + BitVec.ofNat 64 (16 * t)).toNat = q + 16 * t := by
      rw [toNat_add_lt (by omega), hq]
    have hal := le_alignSize (16 * pls.length)
    exact ⟨(hel t ht ht').1, EAtH.keep (fun y h1 h2 => hcb y (by omega) (by omega)) (hel t ht ht').2 (by omega)⟩

end Rv64mc.ProofF.Bus.Selectors

/-- info: 'Rv64mc.ProofF.Bus.Selectors.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Selectors.step
