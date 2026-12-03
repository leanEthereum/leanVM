/-
  Rv64mcFaithful.ProofF.Bus.Framework.Second

  **`verify_bus_balance`'s closure 2: the second `dot`** (wave B2), labels 53 to 86: `weights[..5]`'s bound
  (`slice_index_fail` below five elements, where the Model's second `dot` fails), `memory`'s bounds
  (`panic_bounds_check` below two elements, which `Pre` excludes),
  `[GEN, memory_index, memory_count, memory[0], memory[1]]` stored at `sp + 0x30`,
  `dot(&weights[..5], ..)` (F's `DotC`), to `third`.

  ## Main results

  * `second`
-/

import Rv64mcFaithful.ProofF.Bus.Framework.Third

namespace Rv64mc.ProofF.Bus.Framework

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance.Closure2 (Link tmpl)

/-- **An element of a slice**, as two words. -/
theorem eslice_get {env : EnvH} {sp ptr len : Word} {xs : List E} {M : MachineState}
    (h : ESliceH env sp ptr len xs M) {k : Nat} (hk : k < xs.length) :
    M.getMem (ptr + BitVec.ofNat 64 (16 * k)) = (Model.limbs xs[k]).1 ∧
      M.getMem (ptr + BitVec.ofNat 64 (16 * k) + 8#64) = (Model.limbs xs[k]).2 := by
  have := h.2.1.2 k (by simpa using hk)
  simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero,
    List.getElem_map] at this
  exact this

/-- **A window's sub-window.** -/
theorem win_sub {a : Word} {n o w : Nat} (h : inWindow a n = true) (ho : o + w ≤ n) :
    inWindow (a + BitVec.ofNat 64 o) w = true := by
  rw [inWindow_iff] at h ⊢
  rw [toNat_add_lt (by omega)]; omega

set_option hygiene false in
/-- The stack slots' addresses, as numbers. -/
local macro "es2" : tactic => `(tactic| (
  have e224 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := toNat_neg rfl (by omega);
  have e216 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := toNat_neg rfl (by omega);
  have e208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega);
  have e200 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega);
  have e192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega);
  have e184 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega);
  have e176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega);
  have e168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega);
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega);
  have e152 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega);
  have e272 : (top + 18446744073709551344#64).toNat = top.toNat - 272 := toNat_neg rfl (by omega)))

set_option maxHeartbeats 940000 in -- one executor run: the bounds, the loads, the stores and the call
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 53 to 86**: from the first `dot`'s return, the second `dot`, to `third`. -/
theorem second {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {ws mem : List E} {bw bm : List Hole} {mi bi bs pc mc bcnt : E} {Qw : Word} {q : Nat}
    (F : Fx env p i L need Q ret top rest regs m live τ ws mem bw bm mi bi bs pc mc bcnt Qw q) {a : E}
    (h1 : Model.dotRust (ws.take 3) (arr1 pc) = some a) (h3 : 2 < ws.length) (R : Reg → Word) (M : MachineState)
    (hR : R .x2 = top + 18446744073709551344#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
      R .x10 = (Model.limbs a).1 ∧ R .x11 = (Model.limbs a).2 ∧ R .x18 = regs .x17 ∧ R .x19 = regs .x16 ∧
      R .x20 = regs .x15 ∧ R .x22 = regs .x14 ∧ R .x24 = Qw ∧ R .x25 = cap regs m 0 ∧ R .x26 = 1#64 ∧
      R .x27 = regs .x27)
    (hS : St env live q top ret regs m M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hpre_2 := F.x2
  have hstk := F.stk
  have hal := F.al
  have hSI := F.hSI
  have hPB := F.hPB
  obtain ⟨nD, hD, hnD⟩ := F.hDot
  obtain ⟨-, hpre_6, hpre_7, hpre_8, hpre_9, hpre_10, hpre_11, -, hWs, hMi, hMm, hm2, -, -, -, hMc, -⟩ := F.pre
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hS.2.2.2.2.1.winFacts
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
  have hsp : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [hpre_2]; omega
  have hx2' : top.toNat ≤ (regs .x11).toNat := by rw [← hpre_2]; exact hpre_9
  have hlay := env.layout
  -- the captures and what they point to, read as at entry
  have hc1 : M.getMem (regs .x11 + 8#64) = cap regs m 1 := cap_keep hS hpre_2 (by omega) hx2' hpre_10 (by decide)
  have hc2 : M.getMem (regs .x11 + 16#64) = cap regs m 2 := cap_keep hS hpre_2 (by omega) hx2' hpre_10 (by decide)
  obtain ⟨hW8, hW16, hWsl⟩ := vec_slice (sp := top) hS hsp hWs
  obtain ⟨hM8, hM16, hMsl⟩ := vec_slice (sp := top) hS hsp hMm
  obtain ⟨hi0, hi1, hi8, hiw⟩ := e_keep hS hsp hMi
  have hhdr : ∀ (a : Word) (xs : List E) (bs : List Hole), EVecRd live (regs .x2) a xs bs m →
      a.toNat % 8 = 0 ∧ ∀ o : Nat, o ≤ 16 → inWindow (a + BitVec.ofNat 64 o) 8 = true := fun a xs bs hv => by
    obtain ⟨⟨g, hA⟩, -⟩ := hS
    have hR := hv.1
    simp only [GenF.Layouts.Vec.byteSize] at hR
    refine ⟨hR.1, fun o ho => ?_⟩
    rcases hR.2 with h | ⟨b, hb, h1, h2⟩
    · rw [inWindow_iff, toNat_add_lt (by omega)]; rw [hpre_2] at h; right; constructor <;> omega
    · have hk := hA.1.2.2.1.block b (List.mem_cons_of_mem _ hb)
      rw [hA.1.1, hA.1.2.1] at hk
      simp only [Hole.stop] at hk
      rw [inWindow_iff, toNat_add_lt (by omega)]; left; constructor <;> omega
  obtain ⟨hW8a, hWw⟩ := hhdr _ _ _ hWs
  obtain ⟨hM8a, hMw⟩ := hhdr _ _ _ hMm
  generalize hWd : cap regs m 0 = W at hW8 hW16 hWsl hR hWw hW8a
  generalize cap regs m 1 = MI at hc1 hi0 hi1 hi8 hiw
  generalize cap regs m 2 = MH at hc2 hM8 hM16 hMsl hMw hM8a
  have hWl := hWsl.1
  have hMl := hMsl.1
  generalize m.getMem (W + 8#64) = P at hW8 hWsl
  generalize m.getMem (MH + 8#64) = Pm at hM8 hMsl
  rw [hWl] at hW16
  rw [hMl] at hM16
  have hwl : ws.length < 2 ^ 60 := by
    have := hWsl.2.1.1; simp only [List.length_map, GenF.Layouts.E.byteSize] at this; omega
  have hml : mem.length < 2 ^ 60 := by
    have := hMsl.2.1.1; simp only [List.length_map, GenF.Layouts.E.byteSize] at this; omega
  -- `memory[0]`, `memory[1]`
  obtain ⟨hPm8, hPmw, -⟩ := hMsl.2.2.resolve_left (fun h => by simp [h] at hm2)
  simp only [GenF.Layouts.E.byteSize] at hPmw
  obtain ⟨hm00, hm01⟩ := eslice_get hMsl (k := 0) (by omega)
  obtain ⟨hm10, hm11⟩ := eslice_get hMsl (k := 1) (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero, Nat.mul_one, BitVec.add_assoc,
    BitVec.reduceAdd] at hm00 hm01 hm10 hm11
  have hg0 : mem.getD 0 0 = mem[0] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < mem.length)]
  have hg1 : mem.getD 1 0 = mem[1] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 1 < mem.length)]
  obtain ⟨⟨g, hA⟩, hFr, hSv, hSt, hW, hcd⟩ := id hS
  rv_introT hR
  rv_symTH hp stop [174] with [hL, hnD, hstk] using [keepAbove (hD (ws.take 5) (arr2 mem mi mc)), hSI, hPB]
  all_goals try simp only [hc1, hc2, hi0, hi1, hW8, hM8, hm00, hm01, hm10, hm11]
  all_goals have hPmb := hPmw
  all_goals rw [inWindow_iff] at hPmb
  · exact hWw 16 (by omega)
  · intro fr st r' m' hs hacc
    rw [hW16, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
    exact F.hstop fr st r' m' ⟨hs, .inr (fail_dot2 h1 (dot_short (by omega) rfl))⟩ hacc
  · exact hMw 16 (by omega)
  · intro fr st r' m' _ _
    exfalso
    rw [hc2, hM16] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this; omega
  · intro fr st r' m' _ _
    exfalso
    rw [hc2, hM16] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this; simp [this] at hm2
  · exact hMw 8 (by omega)
  · exact hWw 8 (by omega)
  · rw [inWindow_iff] at hiw ⊢; omega
  · exact win_sub hiw (o := 8) (by omega)
  · rw [inWindow_iff]; omega
  · exact hPm8
  · exact win_sub hPmw (o := 8) (by omega)
  · rw [toNat_add_lt (by omega)]; omega
  · exact win_sub hPmw (o := 16) (by omega)
  · rw [toNat_add_lt (by omega)]; omega
  · exact win_sub hPmw (o := 24) (by omega)
  · rw [toNat_add_lt (by omega)]; omega
  -- `weights[..5]`
  · have h5 : 4 < ws.length := by
      rw [hW16, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show ws.length < 2 ^ 64 by omega)] at hc_1
      exact hc_1
    rw [List.length_take, Nat.min_eq_left (by omega)]
  · have h5 : 4 < ws.length := by
      rw [hW16, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show ws.length < 2 ^ 64 by omega)] at hc_1
      exact hc_1
    exact (eslice_take hWsl (n := 5) (by omega)).2.1.1
  · es2
    have h5 : 4 < ws.length := by
      rw [hW16, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show ws.length < 2 ^ 64 by omega)] at hc_1
      exact hc_1
    exact (eslice_keep (eslice_take hWsl (n := 5) (by omega))
      (fun y hy => by rd [e224, e216, e208, e200, e192, e184, e176, e168, e160, e152])
      (by rw [e272]; omega)).2.1.2
  · es2
    have h5 : 4 < ws.length := by
      rw [hW16, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show ws.length < 2 ^ 64 by omega)] at hc_1
      exact hc_1
    exact (eslice_keep (M' := M) (eslice_take hWsl (n := 5) (by omega)) (fun _ _ => rfl) (by rw [e272]; omega)).2.2
  -- the array
  · rfl
  · es2
    simp only [e224, arr2, List.length_map, List.length_cons, List.length_nil, GenF.Layouts.E.byteSize]; omega
  · es2
    refine (arr_slice5 (env := env) (by rw [e224]; omega) (by rw [inWindow_iff, e224]; omega) (le_refl _)
      (by rw [e224]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.1.2 <;>
      rd [e224, e216, e208, e200, e192, e184, e176, e168, e160, e152]
    all_goals first | rw [limbs_gen] | rw [← hMc] | rw [hg0] | rw [hg1]
  · es2
    right
    simp only [arr2, List.length_cons, List.length_nil, GenF.Layouts.E.byteSize, e224, e272]
    refine ⟨by omega, by rw [inWindow_iff]; omega, .inr (by omega)⟩
  -- the callee's stop
  · intro fr st r' m' hs hacc
    exact F.hstop fr st r' m' ⟨hs.1, .inr (fail_dot2 h1 hs.2)⟩ hacc
  -- the return
  · es2
    have h5 : 4 < ws.length := by
      rw [hW16, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show ws.length < 2 ^ 64 by omega)] at hc_1
      exact hc_1
    simp only [hc1, hc2, hi0, hi1, hM8, hm00, hm01, hm10, hm11] at hret4_14 hret4_17 hret4_18
    obtain ⟨b, hb', hv0, hv1⟩ := hret4_16
    refine third F h1 hb' h5 _ m4 ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 ..,
      (Tactic.rf_get_x10 ..).trans hv0, (Tactic.rf_get_x11 ..).trans hv1, Tactic.rf_get_x18 ..,
      Tactic.rf_get_x19 .., Tactic.rf_get_x21 .., Tactic.rf_get_x23 ..,
      Tactic.rf_get_x24 .., (Tactic.rf_get_x25 ..).trans hWd.symm, Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
      (St.keep hS hpre_2 (by omega) (fun y hy => ?_) hret4_15 (by rw [hret4_18]; simp only [code_setMem']))
    rw [hret4_14 y fun hw => hw.elim (fun h => hy ⟨h.1, by have := h.2; rw [e272] at this; omega⟩) id]
    rd [e224, e216, e208, e200, e192, e184, e176, e168, e160, e152]

end Rv64mc.ProofF.Bus.Framework

/-- info: 'Rv64mc.ProofF.Bus.Framework.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Framework.second
