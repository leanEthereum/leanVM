/-
  Rv64mc.Proof.Bytecode.BlockMembersPartsT

  The parts of `block_members`' total proof (`BlockMembersT`) from its placing loop on: the contract (`PreT`,
  `SpecT`, its postcondition `group_by_word`'s, `GroupByWordT.PostT`), what every part keeps (`Mem`, `Common`), the
  return (`retPart`, from instruction 206, label 103) and the placing loop (`loop83`, from instruction 166, label 83,
  the items left as the measure); an instruction is a template position, label `k` at `2 k`. Each pass reads an
  index of the sorted order, bounds-checks it against the groups' count, copies that group to the result's next
  element and leaves `Vec::new()` (capacity `0`, pointer `2`, length `0`) in its place (`mem::take`): the group
  stays `ElemT` (`ElemT.empty`), and so does the copy (`step_ok`).

  ## Main definitions

  * `PreT`, `SpecT`, `Mem`, `Common`, `LInv83`

  ## Main results

  * `preT_eq`, `members_step`, `step_ok`, `retPart`, `loop83`
-/

import Rv64mc.Proof.Bytecode.GroupByWordT
import Rv64mc.Proof.Bytecode.CountingSortUsizeT
import Rv64mc.Proof.Runtime.ReserveT
import Rv64mc.Proof.Runtime.SavedT
import Rv64mc.Gen.Tmpl.Verifier.Bytecode.BlockMembers

namespace Rv64mc.Proof.Bytecode.BlockMembersT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.GroupByWordT (PostT ne_of_toNat toNat_neg)
open Rv64mc.Gen.Verifier.Bytecode.BlockMembers (Link tmpl)

/-- The total precondition: the result's slot a caller's, in a window and 8-byte aligned; the block (`a1`, `a2`
    words) a slice of a block allocated before (`BufT`). `group_by_word`'s. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  SretPre env regs m ∧ InWin env (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0 ∧ BufT env m (regs .x12) (regs .x11) 8

/-- `PreT` is `group_by_word`'s. -/
theorem preT_eq (env : Env) : PreT env = GroupByWordT.PreT env := rfl

/-- **The total contract of `block_members`**: the result a `Vec<(K, Vec<u16>)>` (`MembersVecT`), its buffer fresh
    unless empty (`group_by_word`'s postcondition). -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) SretVecOut AbortStop

/-- What the parts keep of memory: `SavedT.MemOk` with the seven saved registers' slots, from `top - 8` (the return
    address) down to `top - 56` (`s5`), writing of the caller's at most the result's 24 bytes. -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (SretVecOut regs m)
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64]
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21] m M

/-- The saved slots lie in the `56` bytes below `top`. -/
theorem slots : SlotsIn 56
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64] :=
  slots_le

/-- What every part keeps: the stack pointer, the result's slot in `s0`, the callee-saved registers never saved,
    `Mem`. -/
def Common (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧
    R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧ Mem env ret top regs m M

attribute [local irreducible] PostT in
set_option rv_sym.heap true in
/-- **The return**, from instruction 206 (label 103): the result's header `(C, B, n)` stored, the saved registers
    restored. -/
theorem retPart {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 128 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24) (hal : (regs .x10).toNat % 8 = 0)
    {C B n : Word} :
    ∀ R M, Common env m top ret regs R M → R .x12 = C → R .x10 = B → R .x13 = n →
      n.toNat ≤ C.toNat → C.toNat * 32 < 2 ^ 63 → BufT env M C B 32 →
      (C.toNat = 0 ∨ env.Fresh m M B (C.toNat * 32)) → MembersT env M B n.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h12 h10 h13 hnC hC63 hBC hfr hmem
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
  · exact hP _

/-- The placing loop's head (instruction 166, label 83) with `k + 1` items left, `j` placed: `x19` at the order's
    word `j`, `x15` at the result's element `j` plus `8`, `x14` the bytes of order left; the groups (`B`, `N` of
    them, fresh since the entry), the sorted order (`O`, `N` words) and the result (`P`, `N` elements) one after
    another below `NEXT`; the groups and the `j` elements placed `MembersT`. -/
def LInv83 (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (B N O P : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Common env m top ret regs R M ∧ R .x9 = N ∧ R .x18 = B ∧ R .x10 = P ∧ R .x12 = N ∧ R .x16 = 2#64 ∧
    R .x14 = BitVec.ofNat 64 (8 * (k + 1)) ∧ N.toNat * 32 < 2 ^ 63 ∧ (env.next m).toNat ≤ B.toNat ∧
    B.toNat % 8 = 0 ∧ B.toNat + 32 * N.toNat ≤ O.toNat ∧ O.toNat % 8 = 0 ∧ O.toNat + 8 * N.toNat ≤ P.toNat ∧
    P.toNat % 8 = 0 ∧ P.toNat + 32 * N.toNat ≤ (env.next M).toNat ∧ MembersT env M B N.toNat ∧
    ∃ j, j + k + 1 = N.toNat ∧ (R .x13).toNat = j ∧ (R .x19).toNat = O.toNat + 8 * j ∧
      (R .x15).toNat = P.toNat + 8 + 32 * j ∧ MembersT env M P j

/-- **One pass's reads**, over a memory `X` that differs from `M` at most in the seven words a pass stores, and
    holds there `0`, `2`, `0` (group `x` at `e` taken) and group `x`'s positions' header (the result's element `j`
    at `q - 8`): the groups still `MembersT`, the result `MembersT` one element further. -/
theorem members_step {env : Env} {M X : MachineState} {B N P e q : Word} {j x : Nat}
    (hBP : B.toNat + 32 * N.toNat ≤ P.toNat) (hPn : P.toNat + 32 * N.toNat < 2 ^ 64)
    (hmB : MembersT env M B N.toNat) (hmP : MembersT env M P j) (hj : j < N.toNat) (hx : x < N.toNat)
    (he : e.toNat = B.toNat + 32 * x) (hq : q.toNat = P.toNat + 8 + 32 * j)
    (rd : ∀ a : Word, a.toNat ≠ e.toNat + 8 → a.toNat ≠ e.toNat + 16 → a.toNat ≠ e.toNat + 24 →
      a.toNat ≠ q.toNat - 8 → a.toNat ≠ q.toNat → a.toNat ≠ q.toNat + 8 → a.toNat ≠ q.toNat + 16 →
      X.getMem a = M.getMem a)
    (v8 : X.getMem (e + 8#64) = 0#64) (v16 : X.getMem (e + 16#64) = 2#64) (v24 : X.getMem (e + 24#64) = 0#64)
    (w8 : X.getMem q = M.getMem (e + 8#64)) (w16 : X.getMem (q + 8#64) = M.getMem (e + 16#64))
    (w24 : X.getMem (q + 16#64) = M.getMem (e + 24#64)) (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    MembersT env X B N.toNat ∧ MembersT env X P (j + 1) := by
  have ea : ∀ (Z : Word) (y o : Nat), Z.toNat + 32 * y + o < 2 ^ 64 →
      (Z + BitVec.ofNat 64 (32 * y) + BitVec.ofNat 64 o).toNat = Z.toNat + 32 * y + o := fun Z y o h => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e8 : (e + 8#64).toNat = e.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (e + 16#64).toNat = e.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (e + 24#64).toNat = e.toNat + 24 := toNat_add_ofNat (by omega)
  have q8 : (q + 8#64).toNat = q.toNat + 8 := toNat_add_ofNat (by omega)
  have q16 : (q + 16#64).toNat = q.toNat + 16 := toNat_add_ofNat (by omega)
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have f8 := ea B y 8 (by omega)
    have f16 := ea B y 16 (by omega)
    have f24 := ea B y 24 (by omega)
    by_cases hxy : y = x
    · subst hxy
      have h8 : B + BitVec.ofNat 64 (32 * y) + 8#64 = e + 8#64 := BitVec.eq_of_toNat_eq (by rw [f8, e8]; omega)
      have h16 : B + BitVec.ofNat 64 (32 * y) + 16#64 = e + 16#64 :=
        BitVec.eq_of_toNat_eq (by rw [f16, e16]; omega)
      have h24 : B + BitVec.ofNat 64 (32 * y) + 24#64 = e + 24#64 :=
        BitVec.eq_of_toNat_eq (by rw [f24, e24]; omega)
      exact ElemT.empty (by rw [h8, v8]) (by rw [h16, v16]; rfl) (by rw [h24, v24])
    · have hxy' : 32 * y + 32 ≤ 32 * x ∨ 32 * x + 32 ≤ 32 * y := by omega
      exact (hmB y hy).keep (rd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (rd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (rd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hn
  · have f8 := ea P y 8 (by omega)
    have f16 := ea P y 16 (by omega)
    have f24 := ea P y 24 (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | rfl
    · exact (hmP y hy).keep (rd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (rd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (rd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hn
    · have h8 : P + BitVec.ofNat 64 (32 * y) + 8#64 = q := BitVec.eq_of_toNat_eq (by rw [f8]; omega)
      have h16 : P + BitVec.ofNat 64 (32 * y) + 16#64 = q + 8#64 := BitVec.eq_of_toNat_eq (by rw [f16, q8]; omega)
      have h24 : P + BitVec.ofNat 64 (32 * y) + 24#64 = q + 16#64 :=
        BitVec.eq_of_toNat_eq (by rw [f24, q16]; omega)
      have hE := hmB x hx
      have hex : B + BitVec.ofNat 64 (32 * x) = e := BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
      rw [hex] at hE
      obtain ⟨b1, b2, b3, b4⟩ := hE
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h8, h16, w8, w16]; exact b1.mono hn
      · rw [h8, w8]; exact b2
      · rw [h8, h24, w8, w24]; exact b3
      · rw [h16, w16]; exact b4

/-- **One pass's seven stores**, as the executor leaves them: `Mem` and `NEXT` kept, and `members_step`'s reads. -/
theorem step_ok {env : Env} {m M : MachineState} {top ret : Word} {regs : Reg → Word} {B N O P e q : Word}
    {j x : Nat} (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (hB0 : (env.next m).toNat ≤ B.toNat) (hBO : B.toNat + 32 * N.toNat ≤ O.toNat)
    (hOP : O.toNat + 8 * N.toNat ≤ P.toNat) (hPn : P.toNat + 32 * N.toNat ≤ (env.next M).toNat)
    (hmB : MembersT env M B N.toNat) (hmP : MembersT env M P j) (hj : j < N.toNat) (hx : x < N.toNat)
    (he : e.toNat = B.toNat + 32 * x) (hq : q.toNat = P.toNat + 8 + 32 * j) :
    Mem env ret top regs m (((((((M.setMem (e + 8#64) 0#64).setMem (e + 16#64) 2#64).setMem (e + 24#64) 0#64).setMem
      (q + 18446744073709551608#64) (M.getMem e)).setMem q (M.getMem (e + 8#64))).setMem (q + 8#64)
      (M.getMem (e + 16#64))).setMem (q + 16#64) (M.getMem (e + 24#64))) ∧
    env.next (((((((M.setMem (e + 8#64) 0#64).setMem (e + 16#64) 2#64).setMem (e + 24#64) 0#64).setMem
      (q + 18446744073709551608#64) (M.getMem e)).setMem q (M.getMem (e + 8#64))).setMem (q + 8#64)
      (M.getMem (e + 16#64))).setMem (q + 16#64) (M.getMem (e + 24#64))) = env.next M ∧
    MembersT env (((((((M.setMem (e + 8#64) 0#64).setMem (e + 16#64) 2#64).setMem (e + 24#64) 0#64).setMem
      (q + 18446744073709551608#64) (M.getMem e)).setMem q (M.getMem (e + 8#64))).setMem (q + 8#64)
      (M.getMem (e + 16#64))).setMem (q + 16#64) (M.getMem (e + 24#64))) B N.toNat ∧
    MembersT env (((((((M.setMem (e + 8#64) 0#64).setMem (e + 16#64) 2#64).setMem (e + 24#64) 0#64).setMem
      (q + 18446744073709551608#64) (M.getMem e)).setMem q (M.getMem (e + 8#64))).setMem (q + 8#64)
      (M.getMem (e + 16#64))).setMem (q + 16#64) (M.getMem (e + 24#64))) P (j + 1) := by
  have hlay := env.layout
  have hnM := hM.1.2.1
  have hnm := hM.1.1
  have e8 : (e + 8#64).toNat = e.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (e + 16#64).toNat = e.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (e + 24#64).toNat = e.toNat + 24 := toNat_add_ofNat (by omega)
  have qm : (q + 18446744073709551608#64).toNat = q.toNat - 8 := toNat_neg rfl (by omega)
  have q8 : (q + 8#64).toNat = q.toNat + 8 := toNat_add_ofNat (by omega)
  have q16 : (q + 16#64).toNat = q.toNat + 16 := toNat_add_ofNat (by omega)
  obtain ⟨M1, n1⟩ := hM.fresh (a := e + 8#64) (v := 0#64) slots (by omega) (by omega) (by omega)
  obtain ⟨M2, n2⟩ := M1.fresh (a := e + 16#64) (v := 2#64) slots (by omega) (by omega) (by rw [n1]; omega)
  obtain ⟨M3, n3⟩ := M2.fresh (a := e + 24#64) (v := 0#64) slots (by omega) (by omega) (by rw [n2, n1]; omega)
  obtain ⟨M4, n4⟩ := M3.fresh (a := q + 18446744073709551608#64) (v := M.getMem e) slots (by omega) (by omega)
    (by rw [n3, n2, n1]; omega)
  obtain ⟨M5, n5⟩ := M4.fresh (a := q) (v := M.getMem (e + 8#64)) slots (by omega) (by omega)
    (by rw [n4, n3, n2, n1]; omega)
  obtain ⟨M6, n6⟩ := M5.fresh (a := q + 8#64) (v := M.getMem (e + 16#64)) slots (by omega) (by omega)
    (by rw [n5, n4, n3, n2, n1]; omega)
  obtain ⟨M7, n7⟩ := M6.fresh (a := q + 16#64) (v := M.getMem (e + 24#64)) slots (by omega) (by omega)
    (by rw [n6, n5, n4, n3, n2, n1]; omega)
  have hnx := n7.trans (n6.trans (n5.trans (n4.trans (n3.trans (n2.trans n1)))))
  clear M1 M2 M3 M4 M5 M6 n1 n2 n3 n4 n5 n6 n7
  refine ⟨M7, hnx, members_step (by omega) (by omega) hmB hmP hj hx he hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [hnx])⟩
  · intro a h1 h2 h3 h4 h5 h6 h7
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
  all_goals
    repeat rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
    exact MachineState.getMem_setMem_eq

set_option rv_sym.heap true in
/-- **The placing loop**, from its head to the return. -/
theorem loop83 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hn : 128 ≤ need) (hnP : 128 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B N O P : Word}
    (hret : ∀ R M, Common env m top ret regs R M → R .x12 = N → R .x10 = P → R .x13 = N →
      MembersT env M P N.toNat → N.toNat * 32 < 2 ^ 63 → (env.next m).toNat ≤ P.toNat → P.toNat % 8 = 0 →
      P.toNat + 32 * N.toNat ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv83 env m top ret regs B N O P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 166, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv83 env m top ret regs B N O P) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨hcom, -, -, -, -, -, -, hN63, hB0, hB8, hBO, hO8, hOP, hP8, hPn, hmB, j, hj, hx13, hx19, hx15, hmP⟩ :=
    id hI
  obtain ⟨-, -, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnM := hMem.1.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hMem.1.1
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
    obtain ⟨hM', hnx, hmB', hmP'⟩ := step_ok (x := (MachineState.getMem M (R .x19)).toNat) (j := j) hMem
      (by omega) hB0 hBO hOP hPn hmB hmP (by omega) hX he hx15
  · -- back to the head
    have hk0 : k ≠ 0 := by rintro rfl; exact hc (by decide)
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩, rfl, rfl, rfl, rfl, rfl, ?_,
      hN63, hB0, hB8, hBO, hO8, hOP, hP8, by rw [hnx]; exact hPn, hmB', j + 1, by omega, ?_, ?_, ?_, hmP'⟩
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
    rw [hjN] at hmP'
    exact hret _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩ rfl rfl
      (BitVec.eq_of_toNat_eq (by show (R .x13 + 1#64).toNat = _; rw [toNat_add_ofNat (by omega)]; omega)) hmP'
      hN63 (by omega) hP8 (by rw [hnx]; exact hPn)

end Rv64mc.Proof.Bytecode.BlockMembersT
