/-
  Rv64mc.Proof.Bytecode.CountingSortUsizeE

  `counting_sort::<usize, block_members::{closure#0}>` never aborts and returns its items' indices below the members'
  count (`totalE`, `CountingSortUsizeB.SpecE`): `CountingSortUsizeB.total`'s proof with the placing loop's invariant
  carrying `ElemsBelow` of the sorted copy (`LInv3E`). The copy starts as `memcpy`'s bytes of the items, each below
  the members' count by `ItemsOk`; each placing step stores an item over one element (`below_step`), the `starts`
  store apart.

  ## Main definitions

  * `LInv3E`

  ## Main results

  * `below_step`, `exitE`, `loop3E`, `tailE`, `totalE`
-/

import Rv64mc.Proof.Bytecode.BlockMembersCalleesB

namespace Rv64mc.Proof.Bytecode.CountingSortUsizeB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.TryAllocateInB (TryAllocPreB taBudget)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocSafePost OkBuf)
open Rv64mc.Proof.Runtime.VecHdrT (post_ok copyOut_in)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT
open Rv64mc.Proof.Bytecode.CountingSortPairsB (item_keep addrK dword_of_bytes)
open Rv64mc.Proof.Bytecode.StartsB
open Rv64mc.Gen.Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0 (Link tmpl)

/-- The placing loop's head: `LInv3B`, and the copy's words below the members' count. -/
def LInv3E (env : Env) (m : MachineState) (top ret S P : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv3B env m top ret S P regs k R M ∧ ElemsBelow M P (regs .x12).toNat (regs .x15).toNat

/-- **One placing step keeps `ElemsBelow`**: element `v` becomes a word below the bound; the store into the block
    apart. -/
theorem below_step {M : MachineState} {P A Sa it w : Word} {n b v : Nat} (hE : ElemsBelow M P n b)
    (hPn : P.toNat + 8 * n < 2 ^ 64) (hv : v < n) (eA : A.toNat = P.toNat + 8 * v) (hit : it.toNat < b)
    (hSa : Sa.toNat + 8 ≤ P.toNat) : ElemsBelow ((M.setMem A it).setMem Sa w) P n b := by
  intro c hc
  have ea : (P + BitVec.ofNat 64 (8 * c)).toNat = P.toNat + 8 * c := toNat_add_ofNat (by omega)
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  by_cases e : c = v
  · subst e
    rw [show P + BitVec.ofNat 64 (8 * c) = A from BitVec.eq_of_toNat_eq (by rw [ea, eA]),
      MachineState.getMem_setMem_eq]
    exact hit
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact hE c hc

set_option rv_sym.heap true in
/-- **The return**, from instruction 190: `exit` with `PostE`. -/
theorem exitE {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top S : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostE env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + 112 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) :
    ∀ R M, Common env m top ret S regs R M → (∀ r, PostE env regs m r M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 190, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hPost
  have hlay := env.layout
  rv_introT hI
  rv_symT hp with [_hL]
  exact ⟨⟨rfl, hI_15, hI_16, hI_17, hI_18, hI_19, hI_20, hI_21, hI_22, hI_23, hI_24, rfl, rfl⟩, hI_25, hI_26, hPost _⟩

set_option rv_sym.heap true in
/-- **The placing loop**, from its head to the return, keeping `ElemsBelow`. -/
theorem loop3E {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hn : 112 ≤ need) (hnP : 112 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top S P : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostE env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hA : Args env m regs) (hn0 : (regs .x12).toNat ≠ 0)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24)
    (hal : (regs .x10).toNat % 8 = 0) (hsr : top.toNat ≤ (regs .x10).toNat) (hok : ItemsOk m regs) :
    ∀ k R M, LInv3E env m top ret S P regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv3E env m top ret S P regs) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨hB1, hk1, hk59, hB2⟩ := hA
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, -, -, hS1, hS2, hS8, hsl, hF, hSt, hcode⟩, -, hP1, hP2, hP8, hh0, hh8, hh16, hSP,
    j, hj, hx21, hx22, hst⟩, hEl⟩ := id hI
  replace hI := hI.1
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have hS1' : 0x10000000 ≤ S.toNat := by omega
  have hP1' : 0x10000000 ≤ P.toNat := by omega
  have hS : S.toNat + 8 * ((regs .x13).toNat + 1) < 2 ^ 64 := by omega
  have hB1' : 0x10000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat ∧
      (regs .x11).toNat % 8 = 0 := by
    rcases hB1 with h | ⟨h1, h2, h3⟩
    · exact absurd h hn0
    · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
  have hB2' : (regs .x14).toNat + 32 * (regs .x15).toNat ≤ (env.next m).toNat := by
    rcases hB2 with h | ⟨-, h2, -⟩
    · rw [h]; have := (hok j (by omega)).1; omega
    · unfold Env.Live at h2; omega
  obtain ⟨hit, hmem⟩ := item_read hF hsr (by omega) hnx hB1'.2.1 hB2' hok (by omega) hx21
  have hkj := hok j (by omega)
  have hkw : (MachineState.getMem M (regs .x14 + MachineState.getMem M (R .x21) <<< 5 + 24#64)).toNat =
      keyOf m regs j := by rw [hit, hmem]; rfl
  have hv : MachineState.getMem M (S + MachineState.getMem M (regs .x14 + MachineState.getMem M (R .x21) <<< 5 +
      24#64) <<< 3) = BitVec.ofNat 64 (plcG (keyOf m regs) (regs .x12).toNat j (keyOf m regs j)) := by
    rw [addrK, hkw, hst _ (by omega)]
  have hvn : plcG (keyOf m regs) (regs .x12).toNat j (keyOf m regs j) < (regs .x12).toNat :=
    place_lt (keyOf m regs) (by omega)
  have hv64 : plcG (keyOf m regs) (regs .x12).toNat j (keyOf m regs j) < 2 ^ 64 := by omega
  have hst3 : ∀ A v : Word, S.toNat + 8 * ((regs .x13).toNat + 1) ≤ A.toNat →
      StartsAt (regs .x13).toNat ((M.setMem A v).setMem (S + MachineState.getMem M (regs .x14 +
        MachineState.getMem M (R .x21) <<< 5 + 24#64) <<< 3) ((M.setMem A v).getMem (S + MachineState.getMem M
        (regs .x14 + MachineState.getMem M (R .x21) <<< 5 + 24#64) <<< 3) + 1#64)) S
        (plcG (keyOf m regs) (regs .x12).toNat (j + 1)) := by
    intro A v hA
    have h1 := hst.store_ne hS (a := A) (v := v) (.inr hA)
    rw [addrK, hkw, h1 _ (by omega), add_ofNat]
    exact (h1.store hS (by omega)).congr fun c _ => plcG_step _ _ j c
  rv_introT hI
  rv_symT hp stop [142, 190] with [hL] using [hpb]
  -- the bounds check on `sorted[starts[key]]`: `starts[key]` is below the item count (those on `members[item]` and
  -- `starts[key]` close against `hkj`)
  all_goals try
    (guard_target = False
     rw [hv] at hc
     have h' := BitVec.le_def.1 hc
     rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64] at h'
     omega)
  · exact (member_ok hB2 hnx hW1 hc).1
  · exact (member_ok hB2 hnx hW1 hc).2
  · exact (word_ok (c := (regs .x13).toNat + 1) hS1' hS2 hS8 hnM hW1 (by have := BitVec.le_def.1 hc; omega)).1
  · exact (word_ok (c := (regs .x13).toNat + 1) hS1' hS2 hS8 hnM hW1 (by have := BitVec.le_def.1 hc; omega)).2.1
  · exact (word_ok hP1' hP2 hP8 hnM hW1 (BitVec.lt_def.1 hc)).1
  · exact (word_ok hP1' hP2 hP8 hnM hW1 (BitVec.lt_def.1 hc)).2.1
  all_goals
    have hl := BitVec.le_def.1 hc_2
    have eS := (word_ok (c := (regs .x13).toNat + 1) (K := MachineState.getMem M (regs .x14 +
      MachineState.getMem M (R .x21) <<< 5 + 24#64)) hS1' hS2 hS8 hnM hW1 (by omega)).2.2
  · exact (word_ok (c := (regs .x13).toNat + 1) hS1' hS2 hS8 hnM hW1 (by omega)).1
  · exact (word_ok (c := (regs .x13).toNat + 1) hS1' hS2 hS8 hnM hW1 (by omega)).2.1
  · exact (word_ok (c := (regs .x13).toNat + 1) hS1' hS2 hS8 hnM hW1 (by omega)).1
  · exact (word_ok (c := (regs .x13).toNat + 1) hS1' hS2 hS8 hnM hW1 (by omega)).2.1
  all_goals
    have hx := BitVec.lt_def.1 hc_3
    have eP := (word_ok hP1' hP2 hP8 hnM hW1 hx).2.2
    obtain ⟨m1, m2, m3, m4, m5⟩ := store_ok (v := MachineState.getMem M (R .x21)) (by omega) hF hSt hcode hsl
      (by rw [eP]; omega) (by rw [eP]; omega)
    have k1 := hdr_keep hown (by omega) hnM (by rw [eP]; omega) (by rw [eP]; omega)
    have nS := fun v => store_ok (v := v) (by omega) m2 m3 m4 m1 (by rw [eS]; omega) (by rw [eS, m5]; omega)
    have k2 := hdr_keep hown (by omega) (by rw [m5]; exact hnM) (by rw [eS]; omega) (by rw [eS, m5]; omega)
    have k10 := hdr_keep0 hown (by omega) hnM (by rw [eP]; omega) (by rw [eP]; omega)
    have k20 := hdr_keep0 hown (by omega) (by rw [m5]; exact hnM) (by rw [eS]; omega) (by rw [eS, m5]; omega)
    have h8 := Runtime.CloneT.toNat_add_neg (t := R .x22) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
    have hEl' := fun w => below_step (Sa := S + MachineState.getMem M (regs .x14 +
      MachineState.getMem M (R .x21) <<< 5 + 24#64) <<< 3) (it := MachineState.getMem M (R .x21)) (w := w) hEl
      (by omega) hx eP (by rw [hit]; exact hkj.1) (by rw [eS]; omega)
  · -- back to the head
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h8]; simp; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS1,
      by rw [(nS _).2.2.2.2, m5]; exact hS2, hS8, (nS _).1, (nS _).2.1, (nS _).2.2.1, (nS _).2.2.2.1⟩, rfl, hP1,
      by rw [(nS _).2.2.2.2, m5]; exact hP2, hP8, ?_, ?_, ?_, hSP, j + 1, by omega, ?_, ?_,
      hst3 _ _ (by rw [eP]; omega)⟩, hEl' _⟩
    · rw [k20, k10]; exact hh0
    · rw [k2 _ 8 (by omega), k1 _ 8 (by omega)]; exact hh8
    · rw [k2 _ 16 (by omega), k1 _ 16 (by omega)]; exact hh16
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]; omega
    · simp only [Tactic.rf]; rw [h8]; omega
  · -- past the last item
    have hn8 : (regs .x12).toNat * 8 < 2 ^ 63 := by omega
    refine exitE hp hL hk (by omega) hW h16 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS1,
      by rw [(nS _).2.2.2.2, m5]; exact hS2, hS8, (nS _).1, (nS _).2.1, (nS _).2.2.1, (nS _).2.2.2.1⟩
      fun r => ⟨post_ok hwin hal ?_ ?_ ?_ (.inr ⟨hP1', hP1, by rw [(nS _).2.2.2.2, m5]; omega, hP8⟩) hn8, ?_⟩
    · rw [k20, k10]; exact hh0
    · rw [k2 _ 8 (by omega), k1 _ 8 (by omega)]; exact hh8
    · rw [k2 _ 16 (by omega), k1 _ 16 (by omega)]; exact hh16
    · unfold vecPtr
      rw [show (BitVec.ofNat 64 Layouts.Vec.ptr : Word) = BitVec.ofNat 64 8 from rfl, k2 _ 8 (by omega),
        k1 _ 8 (by omega), hh8]
      exact hEl' _

set_option rv_sym.heap true in
/-- **From instruction 114**: the sorted copy (`alloc`, `memcpy`) and the result's header, then the placing loop; or,
    with no items, the empty result. -/
theorem tailE {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needM needP needH : Nat} (hn : 112 ≤ need) (hnA : 112 + needA ≤ need)
    (hnC : 112 + needM ≤ need) (hnP : 112 + needP ≤ need) (hnH : 112 + needH ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top S : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostE env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hA : Args env m regs)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24) (hal8 : (regs .x10).toNat % 8 = 0)
    (hsr : top.toNat ≤ (regs .x10).toNat) (hok : ItemsOk m regs) (hfit : Fits env csuBudget regs m) :
    ∀ R M, (CommonB env m top ret S regs R M ∧ R .x21 = regs .x11 ∧ R .x22 = regs .x12 <<< 3 ∧ R .x24 = regs .x24 ∧
      StartsAt (regs .x13).toNat M S (plcG (keyOf m regs) (regs .x12).toNat 0)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, -, -, hS1, hS2, hS8, hsl, hF, hSt, hcode⟩, hnB⟩, -, -, -, hst0⟩ := id hI
  obtain ⟨hB1, hk1, hk59, hB2⟩ := id hA
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have t112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 :=
    Runtime.CloneT.toNat_add_neg (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have hsep : (regs .x10).toNat + 24 ≤ top.toNat - 88 ∨ top.toNat ≤ (regs .x10).toNat := by
    rcases hown.1 with h1 | h1 <;> omega
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by have := hown.2; omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by have := hown.2; omega)
  have hs : (regs .x12 <<< 3).toNat = 8 * (regs .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rcases hB1 with h | ⟨-, h2, -⟩
    · rw [h]
    · unfold Env.Live at h2; omega
  have hS : S.toNat + 8 * ((regs .x13).toNat + 1) < 2 ^ 64 := by omega
  unfold Fits csuBudget at hfit
  rv_introT hI
  rv_symT hp stop [142, 190] with [hL] using [hal, hcp, hpb, hhe]
  · -- no items: the empty result
    have hn0 : (regs .x12).toNat = 0 := by rw [hc]; rfl
    obtain ⟨s1, f1, st1, c1, nx1, r0, r8, r16⟩ := hdr3 (v0 := 0#64) (v1 := 8#64) (v2 := 0#64) (by omega) hown hwin
      (fun b hb => hb) hI_25 hI_26 hI_27 ⟨hI_14, hI_15, hI_16, hI_17, hI_18, hI_19, hI_20, hI_21, hI_22, hI_23, hI_24⟩
    exact exitE hp hL hk (by omega) hW h16 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hI_11,
      by rw [nx1]; exact hI_12, hI_13, s1, f1, st1, c1⟩ fun r =>
      ⟨post_ok hwin hal8 (by rw [r0, hc]) r8 (by rw [r16, hc]) (.inl hn0) (by omega),
        fun c hc' => absurd hc' (by rw [hn0]; exact Nat.not_lt_zero c)⟩
  · -- `alloc`'s `Fits`: the sorted copy's share of the budget
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hs]; omega
  all_goals
    have hn0 : (regs .x12).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    obtain ⟨a1, a2, a3⟩ : 0x10000000 ≤ (regs .x11).toNat ∧
        (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat ∧ (regs .x11).toNat % 8 = 0 := by
      rcases hB1 with h | ⟨h1, h2, h3⟩
      · exact absurd h hn0
      · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
    have hn1 := hret1_14.1
    have hn2 := hret1_14.2.1
    clear hret1_19
  · -- `memcpy`'s ranges
    clear hst0 hfit hnB hsr hok hI_28
    rw [hs]
    refine .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), ?_, .inl (by omega)⟩
    rw [inWindow_iff]; omega
  · -- the placing loop from its first item
    clear hfit hnB hI_28
    have hF1 : env.Frame top (SretVecOut regs m) m m1 := Tactic.frame_callF hI_25 hret1_14 (by rw [t112]; omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by rw [t112]; omega)))
      ⟨hI_14, hI_15, hI_16, hI_17, hI_18, hI_19, hI_20, hI_21, hI_22, hI_23, hI_24⟩
    obtain ⟨s2, f2, st2, c2, nx2, r0, r8, r16⟩ := hdr3 (v0 := regs .x12) (v1 := r1 .x10) (v2 := 0#64) (by omega)
      hown hwin (fun b hb => hb) hF1 hret1_15 (hret1_20.trans hI_27) hsl1
    have hcout : ∀ b, CopyOut (updReg (Tactic.rf (r1 .x0) L.s2.hi (top + 18446744073709551504#64) (r1 .x3) (r1 .x4)
        (r1 .x5) (r1 .x6) (r1 .x7) (regs .x15) (regs .x13 + 1#64) (r1 .x10) (regs .x11) (regs .x12 <<< 3) (r1 .x13)
        (r1 .x14) (r1 .x15) (r1 .x16) (r1 .x17) (regs .x12) (regs .x14) (regs .x13) (regs .x11) (regs .x12 <<< 3)
        (regs .x10) (r1 .x10) S (regs .x26) (regs .x27) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31)) .x1
        (L.base + 280#64)) (((m1.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) (r1 .x10)).setMem
        (regs .x10 + 16#64) 0#64) b →
        (r1 .x10).toNat ≤ b.toNat ∧ b.toNat < (r1 .x10).toNat + 8 * (regs .x12).toNat :=
      fun b hb => copyOut_in (by exact rfl) (by exact hs) hret1_17 hb
    have hn3 := hret3_14.1
    rw [nx2] at hn3
    have hF3 : env.Frame top (SretVecOut regs m) m m3 := f2.trans hret3_14 (by rw [t112]; omega) fun b hb =>
      Or.inr (Or.inl ⟨by have := hcout b hb; omega, by have := hcout b hb; omega⟩)
    have hsl3 : Slots m3 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep3_1 a (BitVec.le_def.2 (by rw [t112]; omega)) fun hb => by
        have := hcout a hb; omega) s2
    have hk3 : ∀ a : Word, ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24) →
        MachineState.getMem m3 a = _ := fun a ha => keep3_2 a
      (by rw [nx2]; rcases hown.1 with h | h <;> [exact .inl (by omega); exact .inr (by rw [t112]; omega)])
      fun hb => by have := hcout a hb; rcases hown.1 with h | h <;> omega
    obtain ⟨s4, f4, st4, c4, nx4⟩ := out_store (v := regs .x12) (b := regs .x10 + 16#64) (by omega)
      ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩ (Runtime.MemsetT.InWin.sub hwin (by omega) (by omega))
      (by omega) hF3 hret3_15
      (by rw [hret3_19, c2]) hsl3
    have q0 : MachineState.getMem (MachineState.setMem m3 (regs .x10 + 16#64) (regs .x12)) (regs .x10) = regs .x12 := by
      rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
        hk3 _ ⟨by omega, by omega⟩, r0]
    have q8 : MachineState.getMem (MachineState.setMem m3 (regs .x10 + 16#64) (regs .x12)) (regs .x10 + 8#64) =
        r1 .x10 := by
      rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
        hk3 _ ⟨by omega, by omega⟩, r8]
    have sA : StartsAt (regs .x13).toNat m1 S (plcG (keyOf m regs) (regs .x12).toNat 0) :=
      hst0.keep fun b hb => keep1_2 _ (.inl (by rw [addr_toNat hS hb]; omega))
    have hx10 : S.toNat + 8 * ((regs .x13).toNat + 1) ≤ (regs .x10).toNat := by omega
    have sB := ((sA.store_ne hS (a := regs .x10) (v := regs .x12) (.inr hx10)).store_ne hS (a := regs .x10 + 8#64)
      (v := r1 .x10) (.inr (by rw [e8]; omega))).store_ne hS (a := regs .x10 + 16#64) (v := 0#64)
      (.inr (by rw [e16]; omega))
    have sC : StartsAt (regs .x13).toNat m3 S (plcG (keyOf m regs) (regs .x12).toNat 0) :=
      sB.keep fun b hb => keep3_2 _ (.inl (by rw [nx2, addr_toNat hS hb]; omega)) fun hb' => by
        have := hcout _ hb'; rw [addr_toNat hS hb] at this; omega
    have sD := sC.store_ne hS (a := regs .x10 + 16#64) (v := regs .x12) (.inr (by rw [e16]; omega))
    have hd : ElemsBelow (MachineState.setMem m3 (regs .x10 + 16#64) (regs .x12)) (r1 .x10) (regs .x12).toNat
        (regs .x15).toNat := by
      intro c hc
      have eP : (r1 .x10 + BitVec.ofNat 64 (8 * c)).toNat = (r1 .x10).toNat + 8 * c := toNat_add_ofNat (by omega)
      have eI : (regs .x11 + BitVec.ofNat 64 (8 * c)).toNat = (regs .x11).toNat + 8 * c :=
        toNat_add_ofNat (by omega)
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eP, e16]; omega)),
        dword_of_bytes (m := ((m1.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) (r1 .x10)).setMem
          (regs .x10 + 16#64) 0#64) (b := regs .x11 + BitVec.ofNat 64 (8 * c))
          (by rw [eP]; omega) (by rw [eI]; omega) fun k hk => by
            rw [BitVec.add_assoc, BitVec.add_assoc, add_ofNat]
            exact hret3_17 _ (by rw [hs]; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eI, e16]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eI, e8]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eI]; omega)),
        keep1_2 _ (.inl (by rw [eI]; omega)), item_keep hF hsr (by omega) hnx (by rw [eI]; omega)]
      exact (hok c hc).1
    refine loop3E (S := S) (P := r1 .x10) hp hL hn hnP hpb hk hstop hstk hnx hW h16 hA hn0 hown hwin hal8 hsr hok
      ((regs .x12).toNat - 1) _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hI_11, by rw [nx4]; omega, hI_13, s4, f4, st4, c4⟩, rfl,
        by omega, by rw [nx4]; omega, hret1_17, q0, q8, MachineState.getMem_setMem_eq, by omega, 0, by omega, by rfl,
        ?_, sD⟩, hd⟩
    simp only [Tactic.rf]; rw [hs]; omega

set_option rv_sym.heap true in
/-- **This `counting_sort` never aborts**, with 112 bytes of stack beyond its callees'. -/
theorem totalE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needT needA needM needP needH : Nat} (hnT : 112 + needT ≤ need) (hnA : 112 + needA ≤ need)
    (hnC : 112 + needM ≤ need) (hnP : 112 + needP ≤ need) (hnH : 112 + needH ≤ need)
    (hta : HoldsT env p L.tryAllocateInInVerifier.idx needT (TryAllocPreB env)
      (fun regs m r' m' => ((TryAllocPost env regs m r' m' ∧ TryAllocSafePost env regs m r' m' ∧
        OkBuf env (regs .x14).toNat regs m') ∧ m'.getMem (taTagAt (regs .x10)) = 0#64) ∧
        (env.next m').toNat ≤ (env.next m).toNat + taBudget regs m) TryAllocOut)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hcp : MemcpySpecT env p L.memcpy.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hhe : Aborts env p L.handleError.idx needH) : SpecE env p i need := by
  rv_autoT hp stop [66, 102] with [hL] using [hta, hhe]
  · -- `try_allocate_in`'s bytes
    have hk1 : (regs .x13 + 1#64).toNat = (regs .x13).toNat + 1 := toNat_add_ofNat (by omega)
    rw [hk1, show (8#64 : Word).toNat = 8 from rfl]
    omega
  · -- `try_allocate_in`'s `Fits`: the `starts` block's share of the budget
    have h : (env.next m).toNat + (8 * (regs .x13).toNat + 8 * (regs .x12).toNat + 22) ≤ env.heapEnd.toNat := hpre_16
    have hk1 : (regs .x13 + 1#64).toNat = (regs .x13).toNat + 1 := toNat_add_ofNat (by omega)
    simp only [taBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hk1, show (8#64 : Word).toNat = 8 from rfl]
    omega
  · -- the `Err` branch: `try_allocate_in` returned `Ok`
    exact hc hret1_19
  all_goals
    have hlay := env.layout
    rw [hpre_2] at hpre_6
    have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
    obtain ⟨hF0, hS0, hn0, hsl0, hc0⟩ := saved_ok (out := SretVecOut regs m) (ret := ret) (regs := regs) hlim hpre_5
      hpre_4
    simp only [saved] at hF0 hS0 hn0 hsl0 hc0
    have t112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 :=
      Runtime.CloneT.toNat_add_neg (c := 18446744073709551504#64) (k := 112) rfl (by omega)
    have hF1 := hF0.trans hret1_14 (by rw [t112]; omega) fun b hb => Or.inl (by
      unfold TryAllocOut InRange at hb; rw [show ((updReg (Tactic.rf (regs .x0) L.s0.hi (top + 18446744073709551504#64)
        (regs .x3) (regs .x4) (regs .x5) (regs .x6) (regs .x7) (regs .x15) (regs .x13 + 1#64)
        (top + 18446744073709551504#64) (regs .x13 + 1#64) (1#64) (8#64) (8#64) (regs .x15) (regs .x16) (regs .x17)
        (regs .x12) (regs .x14) (regs .x13) (regs .x11) (regs .x22) (regs .x10) (regs .x24) (regs .x25) (regs .x26)
        (regs .x27) (regs .x28) (regs .x29) (regs .x30) (regs .x31)) .x1 (L.base + 104#64)) .x10) =
        top + 18446744073709551504#64 from rfl, t112] at hb
      unfold tryAllocBytes at hb; omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by rw [t112]; omega)) fun hb => by
        unfold TryAllocOut InRange at hb; unfold tryAllocBytes at hb
        have : (updReg (Tactic.rf (regs .x0) L.s0.hi (top + 18446744073709551504#64)
          (regs .x3) (regs .x4) (regs .x5) (regs .x6) (regs .x7) (regs .x15) (regs .x13 + 1#64)
          (top + 18446744073709551504#64) (regs .x13 + 1#64) (1#64) (8#64) (8#64) (regs .x15) (regs .x16) (regs .x17)
          (regs .x12) (regs .x14) (regs .x13) (regs .x11) (regs .x22) (regs .x10) (regs .x24) (regs .x25) (regs .x26)
          (regs .x27) (regs .x28) (regs .x29) (regs .x30) (regs .x31)) .x1 (L.base + 104#64)) .x10 =
          top + 18446744073709551504#64 := rfl
        rw [this, t112] at hb; omega) hsl0
    have hk1 : (regs .x13 + 1#64).toNat = (regs .x13).toNat + 1 := toNat_add_ofNat (by omega)
    obtain ⟨-, hok⟩ := hret1_17 hc_1
    obtain ⟨-, hzc⟩ := hret1_16 hc_1
    rw [hk1, show (8#64 : Word).toNat = 8 from rfl, ptr_slot] at hok
    obtain ⟨-, -, hfr, hS8⟩ := hok.resolve_left (by omega)
    unfold Env.Fresh at hfr
    rw [hn0] at hfr
    have hA : Args env m regs := ⟨hpre_10, hpre_11, hpre_12, hpre_13⟩
    have hown : env.Owned m top (regs .x10) 24 := ⟨hpre_6, hpre_7⟩
    have hsr : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_14
    have hfin := tailE (S := m1.getMem (top + 18446744073709551520#64)) hp hL (by omega) hnA hnC hnP hnH hal hcp hpb hhe
      hk hstop hpre_3 hpre_5 hpre_18 hpre_17 hA hown hpre_8 hpre_9 hsr hpre_15 hpre_16
    have h2 := loop2 hp hL (by omega) hpre_3 hpre_5 hpre_18 hpre_12 hfin
    have hge := hpre_18.next_ge
    have hS2 : (m1.getMem (top + 18446744073709551520#64)).toNat + 8 * ((regs .x13).toNat + 1) ≤
        (env.next m1).toNat := by omega
    have hc1 := hret1_21.trans hc0
    have hnB : (env.next m1).toNat ≤ (env.next m).toNat + 8 * ((regs .x13).toNat + 1) + 7 := by
      have h20 := hret1_20
      simp only [taBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hk1] at h20
      rw [show (8#64 : Word).toNat = 8 from rfl] at h20
      omega
    clear hret1_20
    have hz : StartsAt (regs .x13).toNat m1 (m1.getMem (top + 18446744073709551520#64)) (fun _ => 0) := by
      rw [hk1, show (8#64 : Word).toNat = 8 from rfl, ptr_slot] at hzc
      obtain ⟨-, -, -, hzz⟩ := hzc.resolve_left (by omega)
      exact starts_zero hS8 (by omega) fun k hk => hzz (by decide) k (by omega)
  · -- no items: the prefix sums
    have hn0 : (regs .x12).toNat = 0 := by rw [hc]; rfl
    exact h2 ((regs .x13).toNat - 1) _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hfr.1, hS2, hS8, hsl1,
      hF1, hret1_15, hc1⟩, hnB⟩, rfl, rfl, rfl, rfl, 0, by omega,
      by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)],
      hz.congr fun c _ => by simp [hn0, preG, below, cnt]⟩
  · -- the counting loop from its first item
    have hn0' : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    have hB := hpre_10.resolve_left hn0'
    unfold Env.Live at hB
    have hs : (regs .x12 <<< 3).toNat = 8 * (regs .x12).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    exact loop1 hp hL (by omega) hnP hpb hstop hpre_3 hpre_5 hpre_18 hpre_17 hA hn0' hsr hpre_15 (h2 _)
      ((regs .x12).toNat - 1) _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hfr.1, hS2, hS8, hsl1, hF1, hret1_15, hc1⟩, hnB⟩, rfl,
        rfl, rfl, 0, by omega, by simp only [Tactic.rf]; omega, by simp only [Tactic.rf]; rw [hs]; omega,
        hz.congr fun c _ => (cntG_zero _ c).symm⟩

end Rv64mc.Proof.Bytecode.CountingSortUsizeB

/-- info: 'Rv64mc.Proof.Bytecode.CountingSortUsizeB.totalE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Bytecode.CountingSortUsizeB.totalE
