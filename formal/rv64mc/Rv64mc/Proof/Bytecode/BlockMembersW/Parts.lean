/-
  Rv64mc.Proof.Bytecode.BlockMembersW.Parts

  `block_members`' functional proof from its placing loop on: the return (`retPartW`, from instruction 206, label
  103), which gives `PostF` from the result's elements as `MemsAt` (`ret_members`) with `BlockMembersB.ret_extra`'s
  freshness, and the placing loop (`loop83W`, from instruction 166, label 83), whose invariant is `BlockMembersB`'s
  (`LInv83` and `Extra83`) with the model's fold carried (`Fun83`): after `j` passes the members hold
  `(acc gs order j).2` and the result's first `j` elements `(acc gs order j).1`, the sorted order's words the model's
  order.

  ## Main definitions

  * `Fun83`, `LInv83W`

  ## Main results

  * `retPartW`, `loop83W`
-/

import Rv64mc.Proof.Bytecode.BlockMembersW.Mems

namespace Rv64mc.Proof.Bytecode.BlockMembersW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.GroupByWordT (PostT ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.BlockMembersT (Mem Common slots LInv83 step_ok)
open Rv64mc.Proof.Bytecode.BlockMembersB (PE PEs KeepPos InPos stepMem step_extra Extra83 ret_extra)
open Rv64mc.Gen.Verifier.Bytecode.BlockMembers (Link tmpl)

attribute [local irreducible] PostT PostF in
set_option rv_sym.heap true in
/-- **The return**, from instruction 206 (label 103): the result's header `(C, B, n)` stored, the saved registers
    restored; the result's elements `PE` and holding `Model.blockMembersRust block`, so `PostF`. -/
theorem retPartW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 128 ≤ need) {block : List Word}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env block) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24) (hal : (regs .x10).toNat % 8 = 0)
    {M1 : MachineState} {Lb : Nat} {Bg G : Word} {C B n : Word} :
    ∀ R M, Common env m top ret regs R M → R .x12 = C → R .x10 = B → R .x13 = n →
      n.toNat ≤ C.toNat → C.toNat * 32 < 2 ^ 63 → BufT env M C B 32 →
      (C.toNat = 0 ∨ env.Fresh m M B (C.toNat * 32)) → MembersT env M B n.toNat →
      PEs env m M1 Lb Bg G M B n.toNat → KeepPos env m M1 Bg G M →
      (env.next M1).toNat ≤ (env.next M).toNat → n.toNat = (Model.blockMembersRust block).length →
      MemsAt M1 M B (Model.blockMembersRust block) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h12 h10 h13 hnC hC63 hBC hfr hmem hpe hkp hM1 hlen hA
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
    unfold PostF
    rw [hrd.1, hrd.2]
    exact ⟨hP _, hlen, hMF, hX.2⟩

/-- What the placing loop carries of the model, `k + 1` items left: the groups `gs` and the order `order` (`N` of
    each, every index below `N`), the order's words at `O`, the members at `B` and the result's elements at `P` the
    model's fold after `N - (k + 1)` passes. -/
def Fun83 (M1 : MachineState) (gs : List (Word × List (BitVec 16))) (order : List Nat) (B N O P : Word) (k : Nat)
    (M : MachineState) : Prop :=
  gs.length = N.toNat ∧ order.length = N.toNat ∧ (∀ c (h : c < order.length), order[c] < N.toNat) ∧
    WordsAt M O (order.map (BitVec.ofNat 64)) ∧ MemsAt M1 M B (acc gs order (N.toNat - (k + 1))).2 ∧
    MemsAt M1 M P (acc gs order (N.toNat - (k + 1))).1

/-- The placing loop's head: `LInv83`, `Extra83` (no bound on the positions), `Fun83`. -/
def LInv83W (env : Env) (m M1 : MachineState) (top ret : Word) (regs : Reg → Word)
    (gs : List (Word × List (BitVec 16))) (order : List Nat) (B N O P : Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv83 env m top ret regs B N O P k R M ∧ Extra83 env m M1 (2 ^ 64) B N O P k M ∧ Fun83 M1 gs order B N O P k M

-- The pass's executor run with the model's fold carried exceeds the default budget.
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- **The placing loop**, from its head to the return, with the model's fold. -/
theorem loop83W {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (_hn : 128 ≤ need) (hnP : 128 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {M1 : MachineState} {gs : List (Word × List (BitVec 16))} {order : List Nat} {B N O P : Word}
    (hret : ∀ R M, Common env m top ret regs R M → R .x12 = N → R .x10 = P → R .x13 = N →
      MembersT env M P N.toNat → N.toNat * 32 < 2 ^ 63 → (env.next m).toNat ≤ P.toNat → P.toNat % 8 = 0 →
      P.toNat + 32 * N.toNat ≤ (env.next M).toNat → PEs env m M1 (2 ^ 64) B N M P N.toNat →
      KeepPos env m M1 B N M → (env.next M1).toNat ≤ (env.next M).toNat →
      MemsAt M1 M P (acc gs order N.toNat).1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv83W env m M1 top ret regs gs order B N O P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 166, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv83W env m M1 top ret regs gs order B N O P) fun k R M hIB ih => ?_
  obtain ⟨hI, ⟨hNB, hkp, hpg, hpr, hel⟩, hfun⟩ := hIB
  have hlay := env.layout
  obtain ⟨hcom, -, -, -, -, -, -, hN63, hB0, hB8, hBO, hO8, hOP, hP8, hPn, hmB, j, hj, hx13, hx19, hx15, hmP⟩ :=
    id hI
  obtain ⟨-, -, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnM := hMem.1.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hMem.1.1
  have hjk : N.toNat - (k + 1) = j := by omega
  rw [hjk] at hpr
  obtain ⟨hgl, hol, hoN, hOw, hA2, hA1⟩ := hfun
  rw [hjk] at hA2 hA1
  have hO19 : R .x19 = O + BitVec.ofNat 64 (8 * j) :=
    BitVec.eq_of_toNat_eq (by rw [hx19, toNat_add_ofNat (by omega)])
  have hlt : (MachineState.getMem M (R .x19)).toNat < N.toNat := by rw [hO19]; exact hel j (by omega)
  have hF : True → _ := fun _ => And.intro hgl (And.intro hol (And.intro hoN (And.intro hOw (And.intro hA2
    hA1))))
  clear hgl hol hoN hOw hA2 hA1
  rv_introT hI
  rv_symT hp stop [166, 206] with [hL] using [hpb]
  all_goals
    have hX := BitVec.lt_def.1 (by assumption : MachineState.getMem M (R .x19) < N)
    have hs : (MachineState.getMem M (R .x19) <<< 5).toNat = 32 * (MachineState.getMem M (R .x19)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have he : (B + MachineState.getMem M (R .x19) <<< 5).toNat =
        B.toNat + 32 * (MachineState.getMem M (R .x19)).toNat := by
      rw [BitVec.toNat_add, hs]; omega
  all_goals try (first
    | (rw [inWindow_iff, toNat_add_ofNat (by omega), he]; omega)
    | (rw [toNat_add_ofNat (by omega), he]; omega)
    | (rw [inWindow_iff, he]; omega)
    | (rw [he]; omega))
  all_goals
    obtain ⟨hgl, hol, hoN, hOw, hA2, hA1⟩ := hF trivial
    have hxo : (MachineState.getMem M (R .x19)).toNat = order[j]'(by omega) := by
      have ho := hoN j (by omega)
      rw [hO19, hOw.2 j (by simp only [List.length_map]; omega), List.getElem_map, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hst : acc gs order (j + 1) = takeStep (acc gs order j) (MachineState.getMem M (R .x19)).toNat := by
      rw [acc_succ (by omega), hxo]
    obtain ⟨hM', hnx, hmB', hmP'⟩ := step_ok (x := (MachineState.getMem M (R .x19)).toNat) (j := j) hMem
      (by omega) hB0 hBO hOP hPn hmB hmP (by omega) hX he hx15
    obtain ⟨hpg', hpr', hkp', hel'⟩ := step_extra (M1 := M1) (L := 2 ^ 64)
      (x := (MachineState.getMem M (R .x19)).toNat) (j := j) hge hBO hOP (by omega) hNB hpg hpr hkp hel
      (by omega) hX he hx15
    obtain ⟨hA2', hA1'⟩ := memsAt_step (M1 := M1) (N := N.toNat) (x := (MachineState.getMem M (R .x19)).toNat)
      (e := B + MachineState.getMem M (R .x19) <<< 5) (q := R .x15) (a := acc gs order j) (by omega) (by omega)
      (by rw [acc_snd_length]; exact hgl) (by rw [acc_fst_length _ (by omega)]; omega) hX he
      (by rw [acc_fst_length _ (by omega)]; exact hx15) hA2 hA1
    have hOw' := wordsAt_step (e := B + MachineState.getMem M (R .x19) <<< 5) (q := R .x15) (N := N.toNat) hOw
      (by simp only [List.length_map]; omega) hBO hOP (by omega) (by omega) (by omega) (by omega)
    rw [← hst] at hA2' hA1'
    simp only [stepMem] at hpg' hpr' hkp' hel' hA2' hA1' hOw'
  · -- back to the head
    have hk0 : k ≠ 0 := by rintro rfl; exact hc (by decide)
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩, rfl, rfl, rfl, rfl, rfl, ?_,
      hN63, hB0, hB8, hBO, hO8, hOP, hP8, by rw [hnx]; exact hPn, hmB', j + 1, by omega, ?_, ?_, ?_, hmP'⟩,
      ⟨hNB, hkp', hpg', by rw [show N.toNat - (k - 1 + 1) = j + 1 by omega]; exact hpr', hel'⟩,
      hgl, hol, hoN, hOw', by rw [show N.toNat - (k - 1 + 1) = j + 1 by omega]; exact hA2',
      by rw [show N.toNat - (k - 1 + 1) = j + 1 by omega]; exact hA1'⟩
    · show BitVec.ofNat 64 (8 * (k + 1)) + 18446744073709551608#64 = BitVec.ofNat 64 (8 * (k - 1 + 1))
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · show (R .x13 + 1#64).toNat = j + 1
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x19 + 8#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x15 + 32#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
  · -- past the last item
    have hk0 : k = 0 := by
      have h := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h; omega
    subst hk0
    have hjN : j + 1 = N.toNat := by omega
    rw [hjN] at hmP' hpr' hA1'
    exact hret _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩ rfl rfl
      (BitVec.eq_of_toNat_eq (by show (R .x13 + 1#64).toNat = _; rw [toNat_add_ofNat (by omega)]; omega)) hmP'
      hN63 (by omega) hP8 (by rw [hnx]; exact hPn) hpr' hkp' (by rw [hnx]; omega) hA1'

end Rv64mc.Proof.Bytecode.BlockMembersW
