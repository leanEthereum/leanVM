/-
  Rv64mc.Proof.Bytecode.BlockMembersW.Empty

  `block_members`' second functional contract (`FnTE`): `PostF` and, when the result's capacity is `0`, its pointer at
  most `NEXT` (`EmptyPtr`: the dangling `8` with no groups), which an empty block's `LiveVecAt` needs. Its proof
  (`totalE`) is `total`'s with that pointer carried to the return: `retPartE` (`retPartW` with the pointer), `part46E`
  (`part46W`, the pointer `8` or the result's block at the empty return); the placing loop (`loop83W`) leaves the
  result's block below `NEXT`.

  ## Main definitions

  * `EmptyPtr`, `PostE`, `FnTE`

  ## Main results

  * `FnTE.fnT`, `retPartE`, `part46E`, `totalE`
-/

import Rv64mc.Proof.Bytecode.BlockMembersW.Total

namespace Rv64mc.Proof.Bytecode.BlockMembersW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.GroupByWordT (PostT ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.GroupByWordB (lenG)
open Rv64mc.Proof.Bytecode.BlockMembersT (Mem Common slots LInv83 LInv41 saved7 saved7_ok hdr_ok)
open Rv64mc.Proof.Bytecode.BlockMembersB (PE PEs KeepPos InPos Extra83 pes_init PEs.zero KeepPos.refl ret_extra)
open Rv64mc.Spec.Bytecode.CountingSortUsize (LensAt lenAt key)
open Rv64mc.Gen.Verifier.Bytecode.BlockMembers (Link tmpl)

/-- The result's pointer at most `NEXT` when its capacity is `0`. -/
def EmptyPtr (env : Env) (regs : Reg → Word) (m' : MachineState) : Prop :=
  (vecCap m' (regs .x10)).toNat = 0 → (vecPtr m' (regs .x10)).toNat ≤ (env.next m').toNat

/-- `PostF` and `EmptyPtr`. -/
def PostE (env : Env) (block : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostF env block regs m r' m' ∧ EmptyPtr env regs m'

/-- **`block_members`' functional total contract with the empty result's pointer.** -/
def FnTE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ block, HoldsT env p i need (PreF env block) (PostE env block) SretVecOut (Stop := AbortStop)

theorem FnTE.fnT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnTE env p i need) : FnT env p i need :=
  fun block Q ret top rest regs m hpre hstop hk => (h block) Q ret top rest regs m hpre hstop fun r' m' hpost => by
    obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hpost
    exact hk r' m' ⟨⟨a1, a2, a3, a4.1⟩, a5⟩

attribute [local irreducible] PostT PostF PostE in
set_option rv_sym.heap true in
/-- **The return with the empty result's pointer**: `retPartW`, and the pointer `B` at most `NEXT` when the capacity
    `C` is `0`, so `PostE`. -/
theorem retPartE {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 128 ≤ need) {block : List Word}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostE env block) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24) (hal : (regs .x10).toNat % 8 = 0)
    {M1 : MachineState} {Lb : Nat} {Bg G : Word} {C B n : Word} :
    ∀ R M, Common env m top ret regs R M → R .x12 = C → R .x10 = B → R .x13 = n →
      n.toNat ≤ C.toNat → C.toNat * 32 < 2 ^ 63 → BufT env M C B 32 →
      (C.toNat = 0 ∨ env.Fresh m M B (C.toNat * 32)) → MembersT env M B n.toNat →
      PEs env m M1 Lb Bg G M B n.toNat → KeepPos env m M1 Bg G M →
      (env.next M1).toNat ≤ (env.next M).toNat → n.toNat = (Model.blockMembersRust block).length →
      MemsAt M1 M B (Model.blockMembersRust block) → (C.toNat = 0 → B.toNat ≤ (env.next M).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h12 h10 h13 hnC hC63 hBC hfr hmem hpe hkp hM1 hlen hA hE
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, -, -, -, hF, hcode, hSt, hsv⟩ := id hcom
  have hI := And.intro hcom (And.intro h12 (And.intro h10 h13))
  rv_introT hI
  rv_symT hp stop [228] with [_hL]
  have hP := fun r' => GroupByWordT.ret_post (r' := r') rfl hown hwin hal (by omega) hF.2.1 hF.1 hW.next_ge hnC
    hC63 hBC hfr hmem
  rv_symT hp with [_hL]
  · have s24 := hown.2
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hne : ∀ a : Word, (regs .x10).toNat ≤ a.toNat → a.toNat < (regs .x10).toNat + 24 →
        a ≠ env.nextAddr := fun a h1 h2 he => by
      rw [he] at h1 h2; have := hW.nextAddr_ge; unfold InWin at hwin; omega
    refine Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF ?_ (hne _ (by omega) (by omega))) ?_
      (hne _ (by omega) (by omega))) ?_ (hne _ (by omega) (by omega)) <;>
      exact ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩
  · have s24 := hown.2
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hrd : vecPtr (((M.setMem (regs .x10) C).setMem (regs .x10 + 8#64) B).setMem
        (regs .x10 + 16#64) n) (regs .x10) = B ∧
        vecLen (((M.setMem (regs .x10) C).setMem (regs .x10 + 8#64) B).setMem
        (regs .x10 + 16#64) n) (regs .x10) = n := by
      refine ⟨?_, MachineState.getMem_setMem_eq⟩
      show MachineState.getMem _ (regs .x10 + 8#64) = _
      rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    have hX := ret_extra (s := regs .x10) hpe hkp hown (by omega) hF.2.1 hM1 hF.1 hnC hfr
    have hMF := ret_members (s := regs .x10) hA hlen hpe hkp hown (by omega) hF.2.1 hM1 hnC hfr
    have hne : ∀ a : Word, (regs .x10).toNat ≤ a.toNat → a.toNat < (regs .x10).toNat + 24 →
        a ≠ env.nextAddr := fun a h1 h2 he => by
      rw [he] at h1 h2; have := hW.nextAddr_ge; unfold InWin at hwin; omega
    have hnF : env.next (((M.setMem (regs .x10) C).setMem (regs .x10 + 8#64) B).setMem (regs .x10 + 16#64) n) =
        env.next M := by
      rw [Tactic.next_setMem (hne _ (by omega) (by omega)), Tactic.next_setMem (hne _ (by omega) (by omega)),
        Tactic.next_setMem (hne _ (by omega) (by omega))]
    have hcap : vecCap (((M.setMem (regs .x10) C).setMem (regs .x10 + 8#64) B).setMem (regs .x10 + 16#64) n)
        (regs .x10) = C := by
      rw [show vecCap (((M.setMem (regs .x10) C).setMem (regs .x10 + 8#64) B).setMem (regs .x10 + 16#64) n)
          (regs .x10) = MachineState.getMem (((M.setMem (regs .x10) C).setMem (regs .x10 + 8#64) B).setMem
          (regs .x10 + 16#64) n) (regs .x10) from congrArg _ (BitVec.add_zero _),
        MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
          (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    unfold PostE EmptyPtr
    refine ⟨?_, fun h0 => ?_⟩
    · unfold PostF
      rw [hrd.1, hrd.2]
      exact ⟨hP _, hlen, hMF, hX.2⟩
    · rw [hcap] at h0
      rw [hrd.1, hnF]
      exact hE h0

set_option rv_sym.heap true in
/-- **`part46W` with the empty result's pointer**: at the return with no groups, the result's pointer at most
    `NEXT`. -/
theorem part46E {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needS needH : Nat} (hn : 128 ≤ need) (hnA : 128 + needA ≤ need)
    (hnS : 128 + needS ≤ need) (hnH : 128 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA)
    (hcs : CountingSortUsizeW.FnT env p L.countingSortUsizeBlockMembersClosure0.idx needS)
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hblk : (regs .x12).toNat < 2 ^ 58) {M1 : MachineState} {gs : List (Word × List (BitVec 16))} {B N O0 : Word}
    (hgl : gs.length = N.toNat) (hgs : ∀ j (h : j < gs.length), gs[j].2.length ≤ (regs .x12).toNat)
    (h166 : ∀ k R M, LInv83W env m M1 top ret regs gs (sortOrder gs regs) B N
      (M.getMem (top + 18446744073709551520#64)) (R .x10) k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 166, ret, top⟩ :: rest, R, M⟩)
    (h206 : ∀ R M, Common env m top ret regs R M → R .x12 = 0#64 → R .x13 = 0#64 → N.toNat = 0 →
      (R .x10).toNat ≤ (env.next M).toNat → KeepPos env m M1 B N M → (env.next M1).toNat ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Common env m top ret regs R M → R .x9 = N → R .x19 = regs .x12 → R .x11 = O0 → R .x12 = N →
      M.getMem (top + 18446744073709551496#64) = B → BufT env M N O0 8 → N.toNat * 32 < 2 ^ 63 →
      (N.toNat = 0 ∨ ((env.next m).toNat ≤ B.toNat ∧ B.toNat % 8 = 0 ∧
        B.toNat + 32 * N.toNat ≤ (env.next M).toNat)) → MembersT env M B N.toNat →
      Extra92W env m M1 gs B N O0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h9 h19 h11 h12 hB hO hN63 hBf hmB hX
  obtain ⟨hkp, hpg, hNB, hord, hA⟩ := hX
  have hcs' := csRead hcs
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnM := hMem.1.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hMem.1.1
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hcnt : ∀ j, j < N.toNat → (M.getMem (B + BitVec.ofNat 64 (32 * j) + 24#64)).toNat ≤ (regs .x12).toNat :=
    fun j hj => by
      have := (hA j (by omega)).2.1
      unfold lenG at this
      rw [this]; exact hgs j (by omega)
  have hF : True → _ := fun _ => And.intro hA hgl
  clear hA
  have hI := And.intro hcom (And.intro h9 (And.intro h19 (And.intro h11 (And.intro h12 hB))))
  rv_introT hI
  rv_symT hp stop [166, 206] with [hL] using [hcs', hal', hhe]
  -- the sort's `ItemsOk`: item `j` is `j`, a group's index, its count at most the block's length
  · intro j hj
    have hj58 : j < 2 ^ 58 := by omega
    simp only [CountingSortUsizeB.itemAt, CountingSortUsizeB.keyOf, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
      ↓reduceIte]
    rw [hord j hj, hB]
    have hsh : BitVec.ofNat 64 j <<< 5 = BitVec.ofNat 64 (32 * j) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [hsh, BitVec.toNat_ofNat, toNat_add_ofNat (by omega)]
    have := hcnt j hj
    refine ⟨by omega, by omega⟩
  all_goals
    have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
    have t104 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := toNat_neg rfl (by omega)
    obtain ⟨hM1, -⟩ := hMem.call_at (K := 56) (F := 128) slots (by omega) (by omega) t128 hret1_14
      (fun a ha => by
        change (top + 18446744073709551512#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551512#64).toNat + 24 at ha
        omega)
      keep1_1 hret1_25 hret1_15
    have hlen : MachineState.getMem m1 (top + 18446744073709551528#64) = N := by
      rw [← hret1_22, (Runtime.SavedT.hdr_at _ _ _).2.2.2.2]; rfl
    have hsh : (N <<< 5).toNat = 32 * N.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hmB1 : MembersT env m1 B N.toNat := hmB.keep (fun a ha => keep1_2 a (.inl (by
        unfold InRange at ha; rcases hBf with h | h <;> omega)) (fun ho => by
        change (top + 18446744073709551512#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551512#64).toNat + 24 at ho
        unfold InRange at ha; rcases hBf with h | h <;> omega))
      (by rcases hBf with h | h <;> omega) hret1_14.1
    have hk1 : ∀ w, InPos env m M1 B N w → MachineState.getMem m1 w = M.getMem w := fun w hw => by
      obtain ⟨-, -, hw3, -⟩ := hw
      exact keep1_2 w (.inl (by omega)) (fun ho => by
        change (top + 18446744073709551512#64).toNat ≤ w.toNat ∧
          w.toNat < (top + 18446744073709551512#64).toNat + 24 at ho
        omega)
    have hnm1 := hret1_14.1
  · -- no groups: the empty result
    exact h206 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1⟩ rfl rfl (by rw [← hlen, hc]; rfl)
      (by simp only [Tactic.rf_get_x10]; show 8 ≤ _; omega) (hkp.trans hk1) (by omega)
  · -- the size `0` with a group: impossible
    rw [hlen] at hc hc_2
    exact absurd (by rw [← hsh, hc_2]; rfl : 32 * N.toNat = 0) (fun h => hc (BitVec.eq_of_toNat_eq (by simp; omega)))
  · rw [hlen, hsh]; omega
  all_goals
    obtain ⟨hM2, -⟩ := hM1.call_below (K := 56) (F := 128) slots (by omega) (by omega) t128 hret2_14 keep2_1
      hret2_19 hret2_15
    have hk2 : ∀ w, InPos env m M1 B N w → MachineState.getMem m2 w = M.getMem w := fun w hw => by
      rw [keep2_2 w (.inl (by obtain ⟨-, -, hw3, -⟩ := hw; omega)), hk1 w hw]
  · -- the placing loop from its first item
    rw [hlen] at hc hret2_18
    rw [hsh] at hret2_18
    have hN0 : N.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simp; omega))
    obtain ⟨hB0, hB8, hBn⟩ := hBf.resolve_left hN0
    obtain ⟨c1, c2, c3, c4, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551512#64 m1
    have e520 : (18446744073709551512#64 + 8#64 : Word) = 18446744073709551520#64 := rfl
    rw [c1, c2, e520] at hret1_19
    rw [c3, hret1_22] at hret1_21
    have hOf := hret1_23.resolve_left hN0
    rw [c4, e520] at hOf hret1_24
    obtain ⟨hOf1, hOf2⟩ := hOf
    obtain ⟨-, -, hO8⟩ := hret1_19.resolve_left (by omega)
    have hO1 : MachineState.getMem m2 (top + 18446744073709551520#64) =
        MachineState.getMem m1 (top + 18446744073709551520#64) :=
      keep2_1 _ (BitVec.le_def.2 (by rw [t128, toNat_neg (k := 96) rfl (by omega)]; omega))
    have hmB2 : MembersT env m2 B N.toNat := hmB1.keep (fun a ha => keep2_2 a (.inl (by
        unfold InRange at ha; have := hret1_14.1; omega)))
      (by omega) hret2_14.1
    have hpg2 : PEs env m M1 (2 ^ 64) B N m2 B N.toNat :=
      (hpg.keep (fun a ha => keep1_2 a (.inl (by unfold InRange at ha; omega)) (fun ho => by
        change (top + 18446744073709551512#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551512#64).toNat + 24 at ho
        unfold InRange at ha; omega)) (by omega)).keep
        (fun a ha => keep2_2 a (.inl (by unfold InRange at ha; omega))) (by omega)
    -- the sorted order: the model's
    obtain ⟨hA, hgl⟩ := hF trivial
    simp only [CountingSortUsizeW.sorted, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_24
    rw [hB, readItems_eq (by omega) hord, ← hgl, readLens_eq hA, toNat_add_ofNat (by omega)] at hret1_24
    have hperm := sortOrder_perm (regs := regs) hgs
    have hol : (sortOrder gs regs).length = N.toNat := by rw [hperm.length_eq, List.length_range, hgl]
    have hoN : ∀ c (h : c < (sortOrder gs regs).length), (sortOrder gs regs)[c] < N.toNat := fun c h => by
      rw [← hgl]; exact List.mem_range.mp (hperm.subset (List.getElem_mem h))
    have hOw : WordsAt m2 (MachineState.getMem m2 (top + 18446744073709551520#64))
        ((sortOrder gs regs).map (BitVec.ofNat 64)) := by
      rw [hO1]
      refine WordsAt.keep hret1_24 fun b hb => keep2_2 b (.inl ?_)
      unfold InRange at hb
      simp only [List.length_map] at hb
      have hol' : (Model.countingSortRust (List.range gs.length) ((regs .x12).toNat + 1)
        (key (lensOf gs))).length = N.toNat := hol
      omega
    have hel2 : CountingSortUsizeB.ElemsBelow m2 (MachineState.getMem m2 (top + 18446744073709551520#64)) N.toNat
        N.toNat := fun c hc' => by
      rw [hOw.2 c (by simp only [List.length_map]; omega), List.getElem_map, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hoN c (by omega); omega)]
      exact hoN c (by omega)
    have hA2 : MemsAt M1 m2 B gs := hA.keep (by omega) fun b h1 h2 => by
      rw [keep2_2 b (.inl (by have := hret1_14.1; omega)), keep1_2 b (.inl (by omega)) (fun ho => by
        change (top + 18446744073709551512#64).toNat ≤ b.toNat ∧
          b.toNat < (top + 18446744073709551512#64).toNat + 24 at ho
        omega)]
    have hz : N.toNat - (N.toNat - 1 + 1) = 0 := by omega
    refine h166 (N.toNat - 1) _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM2⟩, rfl, hB, rfl, hlen, rfl, ?_, hN63,
      hB0, hB8, ?_, ?_, ?_, hret2_17, by show (r2 .x10).toNat + 32 * N.toNat ≤ _; omega, hmB2, 0, by omega, rfl, ?_,
      ?_, MembersT.zero⟩, ⟨?_, hkp.trans hk2, hpg2, ?_, hel2⟩, hgl, hol, hoN, hOw, ?_, ?_⟩
    · show MachineState.getMem m1 _ <<< 3 = _
      rw [hlen]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
    · rw [hO1]; omega
    · rw [hO1]; exact hO8
    · show _ ≤ (r2 .x10).toNat
      rw [hO1]; omega
    · show (MachineState.getMem m1 _).toNat = _
      rw [hO1]; omega
    · show (r2 .x10 + 8#64).toNat = (r2 .x10).toNat + 8 + 32 * 0
      rw [toNat_add_ofNat (by omega)]
    · rw [hO1]; omega
    · rw [hz]; exact PEs.zero
    · rw [hz, acc_zero]; exact hA2
    · rw [hz, acc_zero]; exact MemsAt.nil
  · -- the empty result, after the allocation
    rw [hlen] at hc
    exact h206 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM2⟩ (by show MachineState.getMem m1 _ = _; rw [hlen, hc])
      rfl (by rw [hc]; rfl) (by simp only [Tactic.rf_get_x10]; omega) (hkp.trans hk2) (by have := hret2_14.1; omega)

-- Every path with the groups and their positions carried exceeds the default budget.
set_option maxHeartbeats 485000 in
set_option rv_sym.heap true in
/-- **`block_members` returns `Model.blockMembersRust block`**, the empty result's pointer at most `NEXT`. -/
theorem totalE (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needA needR needS needP needH : Nat} (hn : 128 ≤ need) (hnG : 128 + needG ≤ need)
    (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need) (hnS : 128 + needS ≤ need) (hnP : 128 + needP ≤ need)
    (hnH : 128 + needH ≤ need)
    (hgw : GroupByWordW.FnT env p L.groupByWord.idx needG) (hal : AllocSpecT env p L.alloc.idx needA)
    (hrs : ReserveSpecT env 8 8 p L.reserve.idx needR)
    (hcs : CountingSortUsizeW.FnT env p L.countingSortUsizeBlockMembersClosure0.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hhe : Aborts env p L.handleError.idx needH) :
    FnTE env p i need := by
  intro block
  have hgw' := gwRead hgw
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [82, 92] with [hL] using [hgw', hal', hhe, hrs]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
    obtain ⟨hM0, hn0⟩ := saved7_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    have hrw : readWords (saved7 m top ret regs) (regs .x11) (regs .x12).toNat = block := by
      rw [hpre_12]
      exact readWords_eq fun j hj => GroupByWordW.blk_word hM0.1 hpre_5 (by omega) (by rw [← hpre_2]; exact hpre_11)
        hpre_10 hpre_12 hpre_13 hj
    simp only [saved7] at hM0 hn0 hrw
    simp only [hrw] at hret1_24 hret1_25
    have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
    obtain ⟨hM1, -⟩ := hM0.call_at (K := 56) (F := 128) slots (by omega) hlim t128 hret1_14
      (fun a ha => by
        change (top + 18446744073709551488#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551488#64).toNat + 24 at ha
        omega)
      keep1_1 hret1_27 hret1_15
    obtain ⟨c1, c2, c3, c4, c5⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 m1
    have e8 : (18446744073709551488#64 + 8#64 : Word) = 18446744073709551496#64 := rfl
    have e16 : (18446744073709551488#64 + 16#64 : Word) = 18446744073709551504#64 := rfl
    simp only [c1, c2, c3, c4, c5, e8, e16] at hret1_19 hret1_21 hret1_22 hret1_23
    simp only [c3, c4, c5, e8, e16] at hret1_24 hret1_25 hret1_26
    have hge := hpre_15.next_ge
    have hW1 := hpre_15.heapEnd_le
    have hnm1 : (env.next m).toNat ≤ (env.next m1).toNat := by rw [← hn0]; exact hret1_14.1
    have hN63 : (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat * 32 < 2 ^ 63 := by
      simp only [c1] at hret1_20; omega
    have hBf : (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat = 0 ∨
        ((env.next m).toNat ≤ (MachineState.getMem m1 (top + 18446744073709551496#64)).toNat ∧
          (MachineState.getMem m1 (top + 18446744073709551496#64)).toNat % 8 = 0 ∧
          (MachineState.getMem m1 (top + 18446744073709551496#64)).toNat +
            32 * (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat ≤ (env.next m1).toNat) := by
      rcases Nat.eq_zero_or_pos (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat with h | h
      · exact .inl h
      · obtain ⟨-, -, h8⟩ := hret1_19.resolve_left (by omega)
        obtain ⟨f1, f2⟩ := hret1_23.resolve_left (by omega)
        exact .inr ⟨by rw [← hn0]; exact f1, h8, by omega⟩
    have hmB1 : MembersT env m1 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := hret1_22
    have hgl : (Model.groupByWordRust block).length =
        (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := hret1_24.symm
    have hA1 : MemsAt m1 m1 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (Model.groupByWordRust block) := hret1_25
    have hpe1 : PEs env m m1 (2 ^ 64) (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)) m1
        (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat :=
      pes_init hn0 hret1_21 hmB1 (fun _ _ => Nat.le_of_lt (BitVec.isLt _))
        (fun _ _ _ _ => Nat.lt_trans (BitVec.isLt _) (by norm_num)) fun e he => ⟨by
          have := (hA1 e (by omega)).2.1
          unfold lenG at this
          rw [this]; exact grp_pos (List.getElem_mem _), hret1_26 e he⟩
    have hgs : ∀ j (h : j < (Model.groupByWordRust block).length),
        (Model.groupByWordRust block)[j].2.length ≤ (regs .x12).toNat := fun j h => by
      rw [hpre_12]; exact grp_le (List.getElem_mem h)
    have hbm : Model.blockMembersRust block = (acc (Model.groupByWordRust block)
        (sortOrder (Model.groupByWordRust block) regs)
        (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat).1 := by
      rw [bm_eq, orderOf_length, orderOf_eq, ← hgl]
      unfold sortOrder
      rw [hpre_12]
    have hbml : (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat =
        (Model.blockMembersRust block).length := by rw [bm_length, hgl]
    have hblk : (regs .x12).toNat < 2 ^ 58 := by
      rcases hpre_10 with h | ⟨-, h, -⟩
      · omega
      · unfold Env.Live at h; omega
    have hown : env.Owned m top (regs .x10) 24 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have h206 := fun R M (hc : Common env m top ret regs R M) (h12 : R .x12 = 0#64) (h13 : R .x13 = 0#64)
        (hN0 : (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat = 0)
        (hx10 : (R .x10).toNat ≤ (env.next M).toNat)
        (hkp : KeepPos env m m1 (MachineState.getMem m1 (top + 18446744073709551496#64))
          (MachineState.getMem m1 (top + 18446744073709551504#64)) M)
        (hN : (env.next m1).toNat ≤ (env.next M).toNat) =>
      retPartE (block := block) (Lb := 2 ^ 64) hp hL hn hk hpre_3 hpre_15 hpre_14 hown hpre_8 hpre_9 R M hc h12 rfl h13
        (le_refl _) (by simp) (.inl rfl) (.inl rfl) MembersT.zero PEs.zero hkp hN (by rw [← hbml, hN0]; rfl)
        (MemsAt.of_length (by rw [← hbml, hN0])) fun _ => hx10
    have h166 := fun k R M (h : LInv83W env m m1 top ret regs (Model.groupByWordRust block)
        (sortOrder (Model.groupByWordRust block) regs) (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)) (M.getMem (top + 18446744073709551520#64))
        (R .x10) k R M) =>
      loop83W hp hL hn hnP hpb hstop hpre_3 hpre_15 hpre_14
        (fun R' M' hc h12 h10 h13 hmem h63 hP0 hP8 hPn hpe hkp hNB hA =>
          retPartE (block := block) hp hL hn hk hpre_3 hpre_15 hpre_14 hown hpre_8 hpre_9 R' M' hc h12 h10 h13
            (le_refl _) h63 (.inr ⟨by omega, by unfold Env.Live; omega, hP8⟩) (.inr ⟨hP0, by omega⟩) hmem hpe hkp
            hNB hbml (by rw [hbm]; exact hA) fun _ => by omega) k R M h
    have h92 := fun (O0 : Word) => part46E (M1 := m1) (B := MachineState.getMem m1 (top + 18446744073709551496#64))
      (N := MachineState.getMem m1 (top + 18446744073709551504#64)) (O0 := O0) hp hL hn hnA hnS hnH hal hcs hhe
      hstop hpre_3 hpre_15 hpre_14 hblk hgl hgs h166 h206
    have h82 := fun (O0 : Word) => loop41W (M1 := m1) (O0 := O0) hp hL hn hpre_3 hpre_15 hgl (h92 O0)
  -- no groups: the order's header `(0, 8, 0)`
  all_goals
    have hcY := (hdr_ok (X := m1) (C := 0#64) (P := 8#64) hM1 hlim).2.2.1
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; exact .inl rfl
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; simp
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; exact .inl rfl
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; simp
  all_goals
    have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
    have t120 := toNat_neg (t := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
    have g := Runtime.SavedT.hdr_at top 18446744073709551512#64
    have g1 := (g m1).1
    have g2 := (g m1).2.1
    have g96 : (top + (18446744073709551512#64 + 8#64)).toNat = top.toNat - 96 :=
      toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
    have hgo : ∀ a : Word, (a = rvCapAt (top + 18446744073709551512#64) ∨
        a = rvPtrAt (top + 18446744073709551512#64)) → a.toNat = top.toNat - 104 ∨ a.toNat = top.toNat - 96 := by
      rintro a (rfl | rfl)
      · rw [g1]; exact .inl t104
      · rw [g2]; exact .inr g96
  · -- no groups: the sort
    obtain ⟨hMY, hnY, hcY, hpY, hlY, hkY⟩ := hdr_ok (X := m1) (C := 0#64) (P := 8#64) hM1 hlim
    obtain ⟨hM2, -⟩ := hMY.call_at (K := 56) (F := 128) slots (by omega) hlim t128 hret2_14
      (fun a ha => by
        simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
        have := hgo a ha; omega)
      keep2_1 hret2_25 hret2_15
    have hl2 : MachineState.getMem m2 (top + 18446744073709551528#64) = 0#64 := by
      rw [← hlY, ← hret2_16, (g m2).2.2.2.2]; rfl
    have hB2 : MachineState.getMem m2 (top + 18446744073709551496#64) =
        MachineState.getMem m1 (top + 18446744073709551496#64) := by
      rw [keep2_1 _ (BitVec.le_def.2 (by omega)) (fun ha => by
        simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
        have := hgo _ ha; omega), hkY _ (.inl (by omega))]
    have hk2 : ∀ w, InPos env m m1 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)) w →
        MachineState.getMem m2 w = MachineState.getMem m1 w := fun w hw => by
      obtain ⟨-, -, hw3, -⟩ := hw
      have := hret1_14.2.1
      rw [keep2_2 w (.inl (by rw [hnY]; exact hw3)) (fun ha => by
        simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
        have := hgo _ ha; omega), hkY _ (.inl (by omega))]
    exact h92 _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM2⟩ rfl rfl rfl
      (by
        show MachineState.getMem m2 (top + 18446744073709551528#64) =
          MachineState.getMem m1 (top + 18446744073709551504#64)
        rw [hl2, hc]) hB2 (.inl (by rw [hc]; rfl)) hN63
      (.inl (by rw [hc]; rfl)) (by rw [hc]; exact MembersT.zero)
      ⟨KeepPos.refl.trans hk2, by rw [hc]; exact PEs.zero, by have := hret2_14.1; rw [hnY] at this; omega,
        fun j hj => absurd hj (by rw [hc]; exact Nat.not_lt_zero _),
        MemsAt.of_length (by rw [hgl, hc]; rfl)⟩
  · exact absurd hc_1 hc
  -- groups: the order's block
  all_goals
    have hsh : (MachineState.getMem m1 (top + 18446744073709551504#64) <<< 3).toNat =
        8 * (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  · rw [hsh]; omega
  all_goals
    obtain ⟨hM3, -⟩ := hM1.call_below (K := 56) (F := 128) slots (by omega) hlim t128 hret3_14 keep3_1 hret3_19
      hret3_15
    obtain ⟨hMY, hnY, hcY, hpY, hlY, hkY⟩ := hdr_ok (X := m3) (C := MachineState.getMem m1
      (top + 18446744073709551504#64)) (P := r3 .x10) hM3 hlim
    have hP1 := hret3_16
    have hP2 := hret3_18
    rw [hsh] at hP2
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY, hpY]
    exact .inr (by unfold Env.Live; rw [hnY]; omega)
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; omega
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY, hpY]
    exact .inr ⟨by omega, by unfold Env.Live; rw [hnY]; omega, hret3_17⟩
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; omega
  · exact absurd hc hc_1
  · -- the order's indices
    have hN0 : (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat ≠ 0 :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hB0, hB8, hBn⟩ := hBf.resolve_left hN0
    obtain ⟨hM4, -⟩ := hMY.call_at (K := 56) (F := 128) slots (by omega) hlim t128 hret4_14
      (fun a ha => by
        simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
        have := hgo a ha; omega)
      keep4_1 hret4_25 hret4_15
    rw [g1] at hcY
    rw [g2] at hpY
    rw [(g _).2.2.1, hcY, hlY] at hret4_17
    obtain ⟨-, hp4⟩ := hret4_17 (by simp)
    rw [(g m4).2.2.2.1, (g _).2.2.2.1, hpY] at hp4
    rw [hlY, (g m4).2.2.2.2] at hret4_16
    have nGO : ∀ a : Word, ¬ (a.toNat = top.toNat - 104 ∨ a.toNat = top.toNat - 96) →
        ¬ GrowOut (updReg (Tactic.rf (r3 .x0) L.s3.hi (top + 18446744073709551488#64) (r3 .x3) (r3 .x4) (r3 .x5)
          (r3 .x6) (r3 .x7) (regs .x10) (MachineState.getMem m1 (top + 18446744073709551504#64))
          (top + 18446744073709551512#64) (MachineState.getMem m1 (top + 18446744073709551504#64)) (r3 .x12)
          (r3 .x13) (r3 .x14) (r3 .x15) (r3 .x16) (r3 .x17)
          (MachineState.getMem m1 (top + 18446744073709551504#64) <<< 3) (regs .x12) (regs .x20) (regs .x21)
          (regs .x22) (regs .x23) (regs .x24) (regs .x25) (regs .x26) (regs .x27) (r3 .x28) (r3 .x29) (r3 .x30)
          (r3 .x31)) .x1 (L.base + 136#64)) (((MachineState.setMem m3 (top + 18446744073709551512#64)
          (MachineState.getMem m1 (top + 18446744073709551504#64))).setMem (top + 18446744073709551520#64)
          (r3 .x10)).setMem (top + 18446744073709551528#64) 0#64) a := fun a h ha => by
      simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
      exact h (hgo a ha)
    have hnm3 := hret3_14.1
    have hnm4 := hret4_14.1
    rw [hnY] at hnm4
    have hB4 : MachineState.getMem m4 (top + 18446744073709551496#64) =
        MachineState.getMem m1 (top + 18446744073709551496#64) := by
      rw [keep4_1 (top + 18446744073709551496#64) (BitVec.le_def.2 (by omega)) (nGO _ (by omega)),
        hkY _ (.inl (by omega)), keep3_1 (top + 18446744073709551496#64) (BitVec.le_def.2 (by omega))]
    have hkB : Keeps m1 m4 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (32 * (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat) := fun b hb => by
      unfold InRange at hb
      have := hret1_14.2.1
      rw [keep4_2 b (.inl (by rw [hnY]; omega)) (nGO _ (by omega)), hkY _ (.inl (by omega)),
        keep3_2 b (.inl (by omega))]
    have hmB4 : MembersT env m4 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := hmB1.keep hkB (by omega) (by omega)
    have hk4 : ∀ w, InPos env m m1 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (MachineState.getMem m1 (top + 18446744073709551504#64)) w →
        MachineState.getMem m4 w = MachineState.getMem m1 w := fun w hw => by
      obtain ⟨-, -, hw3, -⟩ := hw
      have := hret1_14.2.1
      rw [keep4_2 w (.inl (by rw [hnY]; omega)) (nGO _ (by omega)), hkY _ (.inl (by omega)),
        keep3_2 w (.inl (by omega))]
    have hA4 : MemsAt m1 m4 (MachineState.getMem m1 (top + 18446744073709551496#64))
        (Model.groupByWordRust block) :=
      hA1.keep (by rw [hgl]; omega) fun b h1 h2 => hkB b ⟨h1, by rw [hgl] at h2; omega⟩
    refine h82 (r3 .x10) ((MachineState.getMem m1 (top + 18446744073709551504#64)).toNat - 1) _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM4⟩, rfl, rfl, hp4, ?_, hB4, hN63, hB0, hB8, by omega, hret3_17,
        by omega, hmB4, 0, by omega, rfl, ?_⟩,
        hP1, KeepPos.refl.trans hk4, hpe1.keep hkB (by omega), fun j hj => absurd hj (by omega), hA4⟩
    · show MachineState.getMem m1 _ + MachineState.getMem m4 (top + 18446744073709551528#64) = _
      rw [show MachineState.getMem m4 (top + 18446744073709551528#64) = 0#64 from hret4_16, BitVec.add_zero]
    · show (MachineState.getMem m4 (top + 18446744073709551520#64) +
        MachineState.getMem m4 (top + 18446744073709551528#64) <<< 3).toNat = _
      rw [show MachineState.getMem m4 (top + 18446744073709551528#64) = 0#64 from hret4_16,
        show MachineState.getMem m4 (top + 18446744073709551520#64) = r3 .x10 from hp4]
      simp

end Rv64mc.Proof.Bytecode.BlockMembersW

/-- info: 'Rv64mc.Proof.Bytecode.BlockMembersW.totalE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.BlockMembersW.totalE
