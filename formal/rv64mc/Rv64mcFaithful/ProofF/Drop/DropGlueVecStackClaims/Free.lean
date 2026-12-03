/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecStackClaims.Free

  The free sites of `drop_glue::<Vec<(StackWeight, E)>>`: the shared site (label 26, entered with the buffer's offset
  in `a0` and its capacity in `a3`), `Ring`'s point (label 48 to 60), `PlacedRing`'s point (label 48 to 74), and the
  outer buffer (label 78 to 91). Each reads a `Vec<E>`'s header from the outer buffer, still in use until the end,
  frees its buffer where the capacity is not zero, and closes with `Claim.site_gen`.

  ## Main results

  * `freeSh`, `ringHead`, `placedHead`, `outer`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecStackClaims.Cut

namespace Rv64mc.ProofF.Drop.StackClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap LeanVM.Parameters
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Drop.VecVecForm (toNat_addc word_eq ne_of_toNat_ne rd At)
open Rv64mc.ProofF.Shared (Wr HS hs_block freePre_intro free_contract)
open Rv64mc.ProofF.Drop.Claim (site_gen shl4)
open Rv64mc.ProofF.BytecodeNew.Front (toNat_ofNat_lt)
open Rv64mc.ProofF.Drop.VecPairs (VecOk)
open Rv64mc.GenF.Core.Ptr.DropGlueVecTStackWeightEE (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {top : Word}
  {m0 M1 : MachineState} {live own : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
  {regs : Reg → Word} {PW : Word}

/-- A nonzero capacity owns the buffer. -/
theorem vecOk_ne {c : Nat} {q : Word} {b : List Hole} (hc : c ≠ 0)
    (hb : (c = 0 ∧ b = []) ∨ (c ≠ 0 ∧ b = [⟨q.toNat, alignSize (16 * c)⟩])) :
    b = [⟨q.toNat, alignSize (16 * c)⟩] := by
  rcases hb with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h hc
  · exact h

/-- A zero capacity owns nothing. -/
theorem cap_zero {w : Word} {c : Nat} {q : Word} {b : List Hole} (hw : w = BitVec.ofNat 64 c) (hcl : c < 2 ^ 64)
    (h0 : w = 0#64) (hb : (c = 0 ∧ b = []) ∨ (c ≠ 0 ∧ b = [⟨q.toNat, alignSize (16 * c)⟩])) : b = [] := by
  have : c = 0 := by
    have := congrArg BitVec.toNat (hw.symm.trans h0)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl] at this
    simpa using this
  rcases hb with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd this h

set_option rv_sym.heap true in
/-- **The shared free site** (label 26 to 36): the buffer of the `Vec<E>` at `e + o` (`o + 8` in `a0`, its nonzero
capacity in `a3`) freed. -/
theorem freeSh (F : Fx env p i L needD top m0) {P len k o : Nat} {B : Hole} {b0 later fin : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : St env top live own m0 M1 regs PW r M) (hl : Lp P len k r)
    (hv : VecOk m0 (P + 80 * k + o) b0) (ho : o + 16 ≤ 80) (hP8 : P % 8 = 0) (ho8 : o % 8 = 0)
    (h10 : r .x10 = BitVec.ofNat 64 (o + 8))
    (h13 : r .x13 = m0.getMem (BitVec.ofNat 64 (P + 80 * k + o))) (hne : r .x13 ≠ 0#64)
    (hB : B ∈ later) (hBa : B.addr ≤ P + 80 * k) (hBs : P + 80 * k + 80 ≤ B.addr + B.size)
    (hHS : HS env live own m0 M (b0 ++ later) fin)
    (hk : ∀ r' M', St env top live own m0 M1 regs PW r' M' → Lp P len k r' → HS env live own m0 M' later fin →
      At p i Q ret top rest 72 r' M') :
    At p i Q ret top rest 52 r M := by
  obtain ⟨hR, hfr, hF, hSt, hcode⟩ := hS
  obtain ⟨c, q, hc0, hq0, hcl, hov, hb⟩ := hv
  have hc : c ≠ 0 := by rintro rfl; exact hne (by rw [h13, hc0])
  have hb1 := vecOk_ne hc hb
  subst hb1
  obtain ⟨h18, h20, h22, h23, h21⟩ := hl
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  have hsp80 : (top + 0xffffffffffffffb0#64).toNat = top.toNat - 80 := toNat_neg (by decide) (by omega)
  have hal := F.al
  have hBb := hs_block F.hae hHS (List.mem_append_right _ hB)
  have ha : (r .x23 + r .x10).toNat = P + 80 * k + o + 8 := by
    rw [BitVec.toNat_add, h23, h10, BitVec.toNat_ofNat]; omega
  have hm8 : (M.getMem (r .x23 + r .x10)).toNat = q.toNat := by
    rw [rd hHS (List.mem_append_right _ hB) ha (by omega) (by omega), hq0]
  have h13' : alignSize (r .x13 <<< 4).toNat = alignSize (16 * c) := by
    rw [shl4 (n := c) (by rw [h13, hc0, toNat_ofNat_lt hcl]) (by omega)]
  simp only [List.singleton_append] at hn hin hd
  have hbl := (hin _ (List.mem_cons_self ..)).1
  unfold At
  rv_introT hR
  rv_symT hp stop [72] with [F.hL] using [free_contract F.hae F.hD h lv ⟨q.toNat, alignSize (16 * c)⟩]
  all_goals try first
    | (rw [inWindow_iff, ha]; omega)
    | exact hSt
  · refine freePre_intro hat hbl ?_ ?_ ?_ ?_
    · exact h18
    · exact hm8
    · rfl
    · exact h13'
  · exact (F.win.callee (by rw [hsp80]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen F.hae F.room hfr hF hcode hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp80)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact h18)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hm8)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13')
    refine hk _ _ ?_ ?_ hHS'
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩
    · exact ⟨h18, h20, h22, h23, h21⟩

set_option rv_sym.heap true in
/-- **`Ring`'s point** (label 48 to 60, `a0 = 1`): the buffer of the `Vec<E>` at `e + 8` freed where its capacity is
not zero. -/
theorem ringHead (F : Fx env p i L needD top m0) {P len k : Nat} {B : Hole} {b0 later fin : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : St env top live own m0 M1 regs PW r M) (hl : Lp P len k r)
    (h10 : r .x10 = 1#64) (hv : VecOk m0 (P + 80 * k + 8) b0) (hP8 : P % 8 = 0)
    (hB : B ∈ later) (hBa : B.addr ≤ P + 80 * k) (hBs : P + 80 * k + 80 ≤ B.addr + B.size)
    (hHS : HS env live own m0 M (b0 ++ later) fin)
    (hk : ∀ r' M', St env top live own m0 M1 regs PW r' M' → Lp P len k r' → HS env live own m0 M' later fin →
      At p i Q ret top rest 120 r' M') :
    At p i Q ret top rest 96 r M := by
  obtain ⟨hR, hfr, hF, hSt, hcode⟩ := hS
  obtain ⟨c, q, hc0, hq0, hcl, hov, hb⟩ := hv
  obtain ⟨h18, h20, h22, h23, h21⟩ := hl
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  have hsp80 : (top + 0xffffffffffffffb0#64).toNat = top.toNat - 80 := toNat_neg (by decide) (by omega)
  have hal := F.al
  have hBb := hs_block F.hae hHS (List.mem_append_right _ hB)
  have ha0 : (r .x23 + 8#64).toNat = P + 80 * k + 8 := toNat_addc h23 (by omega)
  have ha8 : (r .x23 + 16#64).toNat = P + 80 * k + 8 + 8 := toNat_addc h23 (by omega)
  have hm0 : M.getMem (r .x23 + 8#64) = BitVec.ofNat 64 c := by
    rw [rd hHS (List.mem_append_right _ hB) ha0 (by omega) (by omega), hc0]
  have hm8 : (M.getMem (r .x23 + 16#64)).toNat = q.toNat := by
    rw [rd hHS (List.mem_append_right _ hB) ha8 (by omega) (by omega), hq0]
  have hR' := And.intro hR (And.intro h10 h22)
  unfold At
  rv_introT hR'
  rv_symT hp stop [120, 128] with [F.hL] using [free_contract F.hae F.hD h lv ⟨q.toNat, alignSize (16 * c)⟩]
  all_goals try first
    | (rw [inWindow_iff, ha0]; omega)
    | (rw [inWindow_iff, ha8]; omega)
    | exact hSt
  · -- no buffer
    have hb0 := cap_zero hm0 hcl hc hb
    subst hb0
    exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩ ⟨h18, h20, rfl, h23, h21⟩ hHS
  all_goals
    have hne : c ≠ 0 := by
      rintro rfl
      exact hc (by rw [hm0])
    have hb1 := vecOk_ne hne hb
    subst hb1
    simp only [List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have h13 : alignSize (M.getMem (r .x23 + 8#64) <<< 4).toNat = alignSize (16 * c) := by
      rw [shl4 (n := c) (by rw [hm0, toNat_ofNat_lt hcl]) (by omega)]
  · refine freePre_intro hat hbl ?_ ?_ ?_ ?_
    · exact h18
    · exact hm8
    · rfl
    · exact h13
  · exact (F.win.callee (by rw [hsp80]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen F.hae F.room hfr hF hcode hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp80)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact h18)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hm8)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩ ⟨h18, h20, rfl, h23, h21⟩ hHS'

set_option rv_sym.heap true in
/-- **`PlacedRing`'s point** (label 48 to 74, `a0 ≠ 1`, the weight's first word, the point's capacity, in `a3`): the
buffer of the `Vec<E>` at `e` freed where its capacity is not zero. -/
theorem placedHead (F : Fx env p i L needD top m0) {P len k : Nat} {B : Hole} {b0 later fin : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : St env top live own m0 M1 regs PW r M) (hl : Lp P len k r)
    (h10 : r .x10 ≠ 1#64) (h13 : r .x13 = m0.getMem (BitVec.ofNat 64 (P + 80 * k)))
    (hv : VecOk m0 (P + 80 * k) b0) (hP8 : P % 8 = 0)
    (hB : B ∈ later) (hBa : B.addr ≤ P + 80 * k) (hBs : P + 80 * k + 80 ≤ B.addr + B.size)
    (hHS : HS env live own m0 M (b0 ++ later) fin)
    (hk : ∀ r' M', St env top live own m0 M1 regs PW r' M' → Lp P len k r' → HS env live own m0 M' later fin →
      At p i Q ret top rest 148 r' M') :
    At p i Q ret top rest 96 r M := by
  obtain ⟨hR, hfr, hF, hSt, hcode⟩ := hS
  obtain ⟨c, q, hc0, hq0, hcl, hov, hb⟩ := hv
  obtain ⟨h18, h20, h22, h23, h21⟩ := hl
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  have hsp80 : (top + 0xffffffffffffffb0#64).toNat = top.toNat - 80 := toNat_neg (by decide) (by omega)
  have hal := F.al
  have hBb := hs_block F.hae hHS (List.mem_append_right _ hB)
  have ha8 : (r .x23 + 8#64).toNat = P + 80 * k + 8 := toNat_addc h23 (by omega)
  have hm0 : r .x13 = BitVec.ofNat 64 c := by rw [h13, hc0]
  have hm8 : (M.getMem (r .x23 + 8#64)).toNat = q.toNat := by
    rw [rd hHS (List.mem_append_right _ hB) ha8 (by omega) (by omega), hq0]
  have hR' := And.intro hR h22
  unfold At
  rv_introT hR'
  rv_symT hp stop [148, 98] with [F.hL] using [free_contract F.hae F.hD h lv ⟨q.toNat, alignSize (16 * c)⟩]
  all_goals try first
    | exact absurd hc h10
    | (rw [inWindow_iff, ha8]; omega)
    | exact hSt
  · -- no buffer
    have hb0 := cap_zero hm0 hcl hc hb
    subst hb0
    exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩ ⟨h18, h20, rfl, h23, h21⟩ hHS
  all_goals
    have hne : c ≠ 0 := by
      rintro rfl
      exact hc (by rw [hm0])
    have hb1 := vecOk_ne hne hb
    subst hb1
    simp only [List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have h13' : alignSize (r .x13 <<< 4).toNat = alignSize (16 * c) := by
      rw [shl4 (n := c) (by rw [hm0, toNat_ofNat_lt hcl]) (by omega)]
  · refine freePre_intro hat hbl ?_ ?_ ?_ ?_
    · exact h18
    · exact hm8
    · rfl
    · exact h13'
  · exact (F.win.callee (by rw [hsp80]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen F.hae F.room hfr hF hcode hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp80)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact h18)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hm8)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13')
    exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩ ⟨h18, h20, rfl, h23, h21⟩ hHS'

set_option rv_sym.heap true in
/-- **The outer buffer** (label 78 to 91): freed where the vector's capacity is not zero. -/
theorem outer (F : Fx env p i L needD top m0) {cap : Nat} {rem fin : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : St env top live own m0 M1 regs PW r M)
    (hcap : M.getMem (regs .x10) = BitVec.ofNat 64 cap) (hw0 : inWindow (regs .x10) 8 = true)
    (ha0 : (regs .x10).toNat % 8 = 0) (hcl : cap < 2 ^ 64) (hov : 80 * cap < 2 ^ 64)
    (hb : (cap = 0 ∧ rem = []) ∨ (cap ≠ 0 ∧ rem = [⟨PW.toNat, alignSize (80 * cap)⟩]))
    (hHS : HS env live own m0 M rem fin)
    (hk : ∀ r' M', St env top live own m0 M1 regs PW r' M' → HS env live own m0 M' [] fin →
      At p i Q ret top rest 182 r' M') :
    At p i Q ret top rest 156 r M := by
  obtain ⟨hR, hfr, hF, hSt, hcode⟩ := hS
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hroom := F.room
  have hal := F.al
  have hlim := F.win.stackLimit_ge
  have hsp80 : (top + 0xffffffffffffffb0#64).toNat = top.toNat - 80 := toNat_neg (by decide) (by omega)
  unfold At
  rv_introT hR
  rv_symT hp stop [182] with [F.hL] using [free_contract F.hae F.hD h lv ⟨PW.toNat, alignSize (80 * cap)⟩]
  all_goals try first | exact hw0 | exact hSt
  · -- no buffer
    have h0 : cap = 0 := by
      have hc' : BitVec.ofNat 64 cap = 0#64 := by rwa [hcap] at hc
      have := congrArg BitVec.toNat hc'; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl] at this
      simpa using this
    have hr0 : rem = [] := by rcases hb with ⟨-, h⟩ | ⟨h, -⟩; exact h; omega
    subst hr0
    exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hSt, hcode⟩ hHS
  all_goals
    have hne : cap ≠ 0 := by
      rintro rfl
      exact hc (by rw [hcap])
    have hr1 : rem = [⟨PW.toNat, alignSize (80 * cap)⟩] := by
      rcases hb with ⟨h, -⟩ | ⟨-, h⟩; exact absurd h hne; exact h
    subst hr1
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have h13 : alignSize (M.getMem (regs .x10) <<< 6 + M.getMem (regs .x10) <<< 4).toNat =
        alignSize (80 * cap) := by
      rw [sh64 (n := cap) (by rw [hcap, toNat_ofNat_lt hcl]) hov]
  · refine freePre_intro hat hbl ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rfl
    · exact h13
  · exact (F.win.callee (by rw [hsp80]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen F.hae F.room hfr hF hcode hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp80)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩ hHS'

end Rv64mc.ProofF.Drop.StackClaims
