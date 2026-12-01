/-
  Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit

  **`linked_list_allocator`'s `HoleList::allocate_first_fit` is total** on any program holding its template
  (`AffSpecT`, `AllocateFirstFitDefs.lean`): it returns `firstFit`'s block and the new hole list in memory, or `Err`
  with the list unchanged. The entry computes the aligned size and checks the layout (a size above `2^63 - align`
  gives `Err`, and `firstFit` none: no hole is that large), then reads `self`'s `next` word; the loop is
  `Total.loop` at its head with the holes after the current one as the measure (`Body.lean`).

  ## Main results

  * `entry47`, `entryErr`, `checkErr`, `ctx_of`, `x15_eq`: from the entry to the loop's head or to `Err`
  * `total`
-/

import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Body

namespace Rv64mc.ProofF.Alloc.AllocateFirstFit

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.GenF.LinkedListAllocator.Hole.HoleList.AllocateFirstFit (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {hs : List Hole} {regs : Reg → Word}
  {m : MachineState} {top Sw ret : Word} {Q : State rvIsa → Prop} {rest : List Frame}

/-- **Into the loop**: `self`'s `next` word holds the first hole, the invariant at the head with every hole after
it left. -/
theorem entry47 (hp : p[i]? = some (tmpl L)) (hC : Ctx env hs regs m top Sw)
    (hk : ∀ r' m', HoldsTH.post env (AffPost hs) (AffW hs) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hnz : ¬ m.getMem (regs .x11 + 8#64) = 0#64) {R : Reg → Word}
    (hR : AbiRegs top regs R ∧ R .x1 = ret ∧ R .x10 = regs .x10 ∧ R .x13 = Sw ∧ R .x14 = 8#64 ∧
      R .x15 = regs .x12 ∧ R .x17 = regs .x12 + 18446744073709551615#64 ∧ R .x5 = 0#64 - regs .x12 ∧
      R .x11 = regs .x11 ∧ R .x16 = m.getMem (regs .x11 + 8#64)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 47, ret, top⟩ :: rest, R, m⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hR
  obtain ⟨-, -, -, n4, -, -, -, -, -, -, -, n12, -⟩ := hC.nums
  have hh := hC.pre.1
  have hnx := holesAt_head hh
  rw [← toNat_add_ofNat (a := regs .x11) (k := 8) (by omega), memNat_word] at hnx
  cases hs with
  | nil => exact absurd (BitVec.eq_of_toNat_eq (by simpa using hnx)) hnz
  | cons c after =>
    refine Total.loop (I := rvIsa) (Inv (c :: after) regs m ret top Sw)
      (fun k R M hI ih => body hp hC hk k R M hI ih) after.length R m ⟨rfl, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, [],
        c, after, rfl, rfl, by rw [h9]; rfl, by rw [h9]; exact hh, by rw [h10]; simpa using hnx, rfl⟩

/-- **`Err` with no hole**: `self`'s `next` word is 0. -/
theorem entryErr (hp : p[i]? = some (tmpl L)) (hC : Ctx env hs regs m top Sw)
    (hk : ∀ r' m', HoldsTH.post env (AffPost hs) (AffW hs) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hz : m.getMem (regs .x11 + 8#64) = 0#64) {R : Reg → Word}
    (hR : AbiRegs top regs R ∧ R .x1 = ret ∧ R .x10 = regs .x10 ∧ R .x14 = 8#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 128, ret, top⟩ :: rest, R, m⟩ := by
  obtain ⟨-, n2, -, n4, -, -, -, -, -, -, -, n12, -⟩ := hC.nums
  have hh := hC.pre.1
  have hnx := holesAt_head hh
  rw [← toNat_add_ofNat (a := regs .x11) (k := 8) (by omega), memNat_word,
    show BitVec.ofNat 64 8 = 8#64 from rfl, hz] at hnx
  cases hs with
  | nil => exact errT hp hC hk rfl hR
  | cons c after =>
    have := hC.hole (g := c) (by simp)
    simp at hnx; omega

/-- **`Err` from the layout check**: a size above `2^63 - align` fits no hole. -/
theorem checkErr (hp : p[i]? = some (tmpl L)) (hC : Ctx env hs regs m top Sw)
    (hk : ∀ r' m', HoldsTH.post env (AffPost hs) (AffW hs) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hbig : 2 ^ 63 - (regs .x12).toNat < Sw.toNat) {R : Reg → Word}
    (hR : AbiRegs top regs R ∧ R .x1 = ret ∧ R .x10 = regs .x10 ∧ R .x14 = 8#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 128, ret, top⟩ :: rest, R, m⟩ := by
  obtain ⟨-, -, n3, -, -, -, -, -, -, -, -, -, -, -, -, -, n17, -⟩ := hC.nums
  refine errT hp hC hk (firstFit_none_of_lt fun g hg => ?_) hR
  have := hC.hole hg
  rw [← hC.size]; omega

/-- The entry's facts, as `rv_autoT` splits the precondition. -/
theorem ctx_of (h3 : env.stackLimit.toNat + 0 ≤ top.toNat) (h4 : env.Static m)
    (h5 : HolesAt (memNat m) 0 8 ((regs .x11).toNat + 8) hs)
    (h6 : ∀ h ∈ hs, h.addr % 8 = 0 ∧ 16 ≤ h.size ∧ h.size % 8 = 0 ∧ env.alloc.bottom ≤ h.addr ∧
      h.stop ≤ env.alloc.top) (h7 : hs.Pairwise Disj)
    (h8 : env.alloc.heap ≤ (regs .x11).toNat) (h9 : (regs .x11).toNat + 16 ≤ env.alloc.heap + env.alloc.statSize)
    (h10 : (regs .x11).toNat % 8 = 0) (h11 : env.stackLimit.toNat ≤ (regs .x10).toNat)
    (h12 : (regs .x10).toNat + 24 ≤ 0xc0000000) (h13 : (regs .x10).toNat % 8 = 0) (h14 : (regs .x12).toNat ∣ 8)
    (h15 : (regs .x13).toNat + (regs .x12).toNat ≤ 2 ^ 63) (h17 : WindowsH env top m)
    (hS : Sw.toNat = alignSize (regs .x13).toNat) : Ctx env hs regs m top Sw :=
  ⟨⟨h5, ⟨h6, h7⟩, h8, h9, h10, h11, h12, h13, h14, h15⟩, h17, h4, by omega, hS⟩

theorem x15_eq {f a : Word} (h : f = 0#64) : f + 18446744073709551615#64 &&& a = a := by
  subst h; exact BitVec.allOnes_and (x := a)

set_option rv_sym.heap true in
/-- **`allocate_first_fit` is total**, with no stack and no stop. -/
theorem total (hp : p[i]? = some (tmpl L)) : AffSpecT env p i := by
  intro hs
  rv_autoT hp stop [47, 128]
  all_goals have hal : 0 < (regs .x12).toNat := Nat.pos_of_dvd_of_pos hpre_14 (by decide)
  all_goals first
    | (have hS : (16#64 : Word).toNat = alignSize (regs .x13).toNat := by
        rw [alignS_16 _ (by rw [BitVec.le_def] at hc_1; simpa using hc_1)]; rfl
       have hC := ctx_of hpre_3 hpre_4 hpre_5 hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13
         hpre_14 hpre_15 hpre_17 hS)
    | (have hS : (regs .x13 + 7#64 &&& 18446744073709551608#64).toNat = alignSize (regs .x13).toNat :=
        toNat_alignS _ (by rw [BitVec.lt_def] at hc_1; simpa using hc_1) (by omega)
       have hC := ctx_of hpre_3 hpre_4 hpre_5 hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13
         hpre_14 hpre_15 hpre_17 hS)
  all_goals first
    | exact checkErr hp hC hk (check_big _ _ hpre_14 hc) ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl⟩
    | exact entryErr hp hC hk hc ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl⟩
    | exact entry47 hp hC hk hc
        ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, x15_eq hc_2, rfl, rfl, rfl, rfl⟩
    | (obtain ⟨n1, -, -, n4, -, n6, -, -, -, -, -, n12, -⟩ := hC.nums
       exact inWindow_iff.2 (by aff_omega))

end Rv64mc.ProofF.Alloc.AllocateFirstFit

/-- info: 'Rv64mc.ProofF.Alloc.AllocateFirstFit.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Alloc.AllocateFirstFit.total
