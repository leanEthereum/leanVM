/-
  Rv64mc.Proof.Layout.FlushesKeccakPushT

  The twelve `col` pushes of `flushes_keccak` (function 187) into the `Vec<Form>` it reserved: each `col` builds its
  `Form` in the slot `S = top - 320`, whose three words are then stored at `B + 24k` (`cp3`). `PMem k` is what holds
  before the `k`-th push: the saved words, `sret` saved, the `Flushes` at `top - 0x4b0` (`KInv`, its footprint below
  `B`), the header `(12, B, 0)` at `top - 128`, and the first `k` elements `Form`s whose terms lie at or above
  `B + 288`. `push_ok` carries it across one push; `push0` to `push11` are the twelve parts, each from its push's
  label to the next one's (`PCont`), the last ending before the length's store.

  ## Main definitions

  * `PMem`, `cp3`, `PCont`

  ## Main results

  * `push_ok`, `pmem_heap`, `push0` to `push11`
-/

import Rv64mc.Proof.Layout.FlushesKeccakBaseT
import Rv64mc.Gen.Tmpl.Verifier.Layout.FlushesKeccak

namespace Rv64mc.Proof.Layout.FlushesKeccakPushT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesSetT (Above)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

/-- **Before the `k`-th push**: the saved words, `sret` saved, the `Flushes` at `top - 0x4b0` with its footprint
    below `N ≤ B`, the block `B` (aligned, allocated since the entry, below `NEXT`), the header `(12, B, 0)` at
    `top - 128`, and the first `k` elements `Form`s with terms at or above `B + 288`. -/
def PMem (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (B : Word) (N k : Nat)
    (M : MachineState) : Prop :=
  MemOk env top Tactic.F cs (vs ret regs) m M ∧ M.getMem (top + 18446744073709550384#64) = regs .x10 ∧
    KInv env m (top + 18446744073709550416#64) N M ∧ N ≤ B.toNat ∧ (env.next m).toNat ≤ B.toNat ∧
    B.toNat % 8 = 0 ∧ B.toNat + 288 ≤ (env.next M).toNat ∧
    M.getMem (top + 18446744073709551488#64) = 12#64 ∧ M.getMem (top + 18446744073709551496#64) = B ∧
    M.getMem (top + 18446744073709551504#64) = 0#64 ∧
    ∀ j, j < k → FormT env M (B + BitVec.ofNat 64 (24 * j)) ∧
      Above M (B + BitVec.ofNat 64 (24 * j)) (B.toNat + 288)

/-- The slot's three words stored at `a0`, `a8`, `a16`, in that order. -/
def cp3 (M : MachineState) (top a0 a8 a16 : Word) : MachineState :=
  ((M.setMem a0 (M.getMem (top + 18446744073709551296#64))).setMem a8
    (M.getMem (top + 18446744073709551304#64))).setMem a16 (M.getMem (top + 18446744073709551312#64))

/-- The frame's words the pushes name, as numbers. -/
theorem pnat {top : Word} (h : 1248 ≤ top.toNat) :
    (top + 18446744073709551296#64).toNat = top.toNat - 320 ∧
    (top + 18446744073709551304#64).toNat = top.toNat - 312 ∧
    (top + 18446744073709551312#64).toNat = top.toNat - 304 ∧
    (top + 18446744073709551488#64).toNat = top.toNat - 128 ∧
    (top + 18446744073709551496#64).toNat = top.toNat - 120 ∧
    (top + 18446744073709551504#64).toNat = top.toNat - 112 ∧
    (top + 18446744073709550384#64).toNat = top.toNat - 1232 ∧
    (top + 18446744073709550416#64).toNat = top.toNat - 1200 ∧
    (top + 18446744073709550368#64).toNat = top.toNat - 1248 :=
  ⟨top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega)⟩

/-- `cp3` keeps every word outside `[B + 24k, B + 24k + 24)`. -/
theorem cp3_get {M : MachineState} {top B a0 a8 a16 x : Word} {k : Nat}
    (e0 : a0.toNat = B.toNat + 24 * k) (e8 : a8.toNat = B.toNat + 24 * k + 8)
    (e16 : a16.toNat = B.toNat + 24 * k + 16)
    (hx : x.toNat < B.toNat + 24 * k ∨ B.toNat + 24 * k + 24 ≤ x.toNat) :
    (cp3 M top a0 a8 a16).getMem x = M.getMem x := by
  unfold cp3; rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)]

/-- **One push**: `col` into the slot, its three words stored at `B + 24k`. -/
theorem push_ok {m M m1 : MachineState} {top ret B a0 a8 a16 : Word} {regs R' : Reg → Word} {N k : Nat}
    {f : LeanVM.Protocol.Verifier.Form} (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hP : PMem env top ret regs m B N k M) (hk : k < 12)
    (eB0 : a0.toNat = B.toNat + 24 * k) (eB8 : a8.toNat = B.toNat + 24 * k + 8)
    (eB16 : a16.toNat = B.toNat + 24 * k + 16)
    (hf : env.Frame (top + 18446744073709550368#64) (Term.Out R' M) M m1)
    (r10 : R' .x10 = top + 18446744073709551296#64)
    (e : FormIn (env.next M) (env.next m1) m1 (top + 18446744073709551296#64) f)
    (a : TermAlT.FormAl m1 (top + 18446744073709551296#64)) (hst : env.Static m1) (hc : m1.code = M.code) :
    PMem env top ret regs m B N (k + 1) (cp3 m1 top a0 a8 a16) := by
  obtain ⟨hM, hsr, hK, hNB, hmB, hB8, hBn, h0, h8, h16', hF⟩ := hP
  have hlay := env.layout
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hge := hWM.next_ge
  have hgm := hW.next_ge
  obtain ⟨s0, s8, s16, t128, t120, t112, t1232, t1200, t1248⟩ := pnat (top := top) (by omega)
  have hx := hM.1.2.1
  have n1 := hf.1
  have x1 := hf.2.1
  have hKN := hK.2.2
  have ho : ∀ x : Word, Term.Out R' M x → top.toNat - 320 ≤ x.toNat ∧ x.toNat < top.toNat - 296 :=
    fun x hx' => by
    unfold Term.Out InRange at hx'; rw [r10] at hx'; simp only [Layouts.Form.byteSize] at hx'; omega
  -- `col` keeps every word outside the slot, of the frame or below `NEXT`.
  have kp : ∀ x : Word, (x.toNat < top.toNat - 320 ∨ top.toNat - 296 ≤ x.toNat) →
      (top.toNat - 1248 ≤ x.toNat ∨ x.toNat < (env.next M).toNat) → m1.getMem x = M.getMem x := fun x l1 l2 =>
    fkeep hf (by rcases l2 with h | h <;> omega) (by rcases l2 with h | h <;> omega)
      (fun h => by rw [h] at l2; omega) fun h => by have := ho x h; omega
  have kq : ∀ x : Word, (x.toNat < B.toNat + 24 * k ∨ B.toNat + 24 * k + 24 ≤ x.toNat) →
      (cp3 m1 top a0 a8 a16).getMem x = m1.getMem x := fun x hx' => cp3_get eB0 eB8 eB16 hx'
  have hn2 : env.next (cp3 m1 top a0 a8 a16) = env.next m1 := kq env.nextAddr (.inr (by omega))
  have G := TermAlT.formT_of e a hge (Nat.le_refl _) x1 hE (.inr ⟨by omega, by omega⟩) (by omega)
  have GA : Above m1 (top + 18446744073709551296#64) (env.next M).toNat := by
    have hle := G.1.2.2
    unfold Above
    rcases MemoryIfT.blk_of e with h | ⟨h1, -⟩
    · exact .inl (by omega)
    · exact .inr h1
  have hM1 : MemOk env top Tactic.F cs (vs ret regs) m m1 :=
    hM.call (K := 104) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst
      (fun x hx' => by have := ho x hx'; exact Tactic.mw_stack ⟨by omega, by omega⟩)
      (fun x l1 l2 => kp x (.inr (by omega)) (.inl (by omega)))
  have hM2 : MemOk env top Tactic.F cs (vs ret regs) m (cp3 m1 top a0 a8 a16) := by
    unfold cp3
    obtain ⟨A1, n1'⟩ := hM1.fresh (K := 104) (a := a0) Runtime.SavedT.slots_le (by omega) (by omega) (by omega)
    obtain ⟨A2, n2'⟩ := A1.fresh (K := 104) (a := a8) Runtime.SavedT.slots_le (by omega) (by omega)
      (by rw [n1']; omega)
    exact (A2.fresh (K := 104) (a := a16) Runtime.SavedT.slots_le (by omega) (by omega)
      (by rw [n2', n1']; omega)).1
  -- Words neither in the slot nor in the stored element are kept by the whole push.
  have kk : ∀ x : Word, (x.toNat < top.toNat - 320 ∨ top.toNat - 296 ≤ x.toNat) →
      (top.toNat - 1248 ≤ x.toNat ∨ x.toNat < (env.next M).toNat) →
      (x.toNat < B.toNat + 24 * k ∨ B.toNat + 24 * k + 24 ≤ x.toNat) →
      (cp3 m1 top a0 a8 a16).getMem x = M.getMem x := fun x l1 l2 l3 => (kq x l3).trans (kp x l1 l2)
  have kf : ∀ x : Word, top.toNat - 1248 ≤ x.toNat → x.toNat < top.toNat - 320 ∨ top.toNat - 296 ≤ x.toNat →
      (cp3 m1 top a0 a8 a16).getMem x = M.getMem x := fun x l1 l2 => kk x l2 (.inl l1) (.inr (by omega))
  refine ⟨hM2, by rw [kf (top + 18446744073709550384#64) (by omega) (.inl (by omega))]; exact hsr, ?_, hNB, hmB, hB8,
    by rw [hn2]; omega, by rw [kf (top + 18446744073709551488#64) (by omega) (.inr (by omega))]; exact h0,
    by rw [kf (top + 18446744073709551496#64) (by omega) (.inr (by omega))]; exact h8,
    by rw [kf (top + 18446744073709551504#64) (by omega) (.inr (by omega))]; exact h16', fun j hj => ?_⟩
  · exact hK.keep (.inr ⟨by omega, by omega⟩) (by omega) (by rw [hn2]; omega)
      (fun x l1 l2 => kk x (.inl (by omega)) (.inl (by omega)) (.inr (by omega)))
      (fun x l1 => kk x (.inl (by omega)) (.inr (by omega)) (.inl (by omega)))
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · -- an earlier element: its header and terms untouched
      obtain ⟨Fj, Aj⟩ := hF j hj
      have ej : (B + BitVec.ofNat 64 (24 * j)).toNat = B.toNat + 24 * j := toNat_add_ofNat (by omega)
      have ej8 : (B + BitVec.ofNat 64 (24 * j) + 8#64).toNat = B.toNat + 24 * j + 8 := by
        rw [toNat_add_ofNat (a := B + BitVec.ofNat 64 (24 * j)) (k := 8) (by omega), ej]
      have ej16 : (B + BitVec.ofNat 64 (24 * j) + 16#64).toNat = B.toNat + 24 * j + 16 := by
        rw [toNat_add_ofNat (a := B + BitVec.ofNat 64 (24 * j)) (k := 16) (by omega), ej]
      have hh : ∀ x : Word, (B + BitVec.ofNat 64 (24 * j)).toNat ≤ x.toNat →
          x.toNat < (B + BitVec.ofNat 64 (24 * j)).toNat + 24 →
          (cp3 m1 top a0 a8 a16).getMem x = M.getMem x := fun x l1 l2 =>
        kk x (.inl (by omega)) (.inr (by omega)) (.inl (by omega))
      have ep : vecPtr (cp3 m1 top a0 a8 a16) (B + BitVec.ofNat 64 (24 * j)) =
          vecPtr M (B + BitVec.ofNat 64 (24 * j)) := by
        rw [vecPtr_eq, vecPtr_eq]; exact hh _ (by rw [ej8]; omega) (by rw [ej8]; omega)
      have el : vecLen (cp3 m1 top a0 a8 a16) (B + BitVec.ofNat 64 (24 * j)) =
          vecLen M (B + BitVec.ofNat 64 (24 * j)) := by
        rw [vecLen_eq, vecLen_eq]; exact hh _ (by rw [ej16]; omega) (by rw [ej16]; omega)
      have hb := Fj.foot
      refine ⟨FormT.keep Fj (by rw [hn2]; omega) hh fun x l1 l2 => ?_,
        by unfold Above at Aj ⊢; rw [ep, el]; exact Aj⟩
      have : (vecLen M (B + BitVec.ofNat 64 (24 * j))).toNat = 0 ∨
          B.toNat + 288 ≤ (vecPtr M (B + BitVec.ofNat 64 (24 * j))).toNat := Aj
      exact kk x (.inl (by rcases this with h | h <;> omega)) (.inr (by rcases hb with h | ⟨-, h, -⟩ <;> omega))
        (.inr (by rcases this with h | h <;> omega))
    · -- the new element, moved from the slot
      have eo : B + BitVec.ofNat 64 (24 * j) = a0 :=
        BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), eB0])
      have e8' : a0 + 8#64 = a8 := BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), eB0, eB8])
      have e16' : a0 + 16#64 = a16 := BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), eB0, eB16])
      have es8 : top + 18446744073709551296#64 + 8#64 = top + 18446744073709551304#64 := by
        rw [BitVec.add_assoc]; rfl
      have es16 : top + 18446744073709551296#64 + 16#64 = top + 18446744073709551312#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [eo]
      have hb := G.foot
      obtain ⟨G', ep, el⟩ := StateDerivedT.FormT.move (d := a0) G (by rw [hn2]) (.inl ⟨by omega, by omega⟩)
        (by omega)
        (by unfold cp3; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq])
        (by rw [e8', es8]; unfold cp3; rw [get_ne (by omega), MachineState.getMem_setMem_eq])
        (by rw [e16', es16]; unfold cp3; rw [MachineState.getMem_setMem_eq])
        (fun x l1 l2 => kq x (.inr (by
          unfold Above at GA; rcases GA with h | h
          · omega
          · omega)))
      refine ⟨G', ?_⟩
      unfold Above at GA ⊢; rw [ep, el]; rcases GA with h | h
      · exact .inl h
      · exact .inr (by omega)


/-- The block's bounds, for the executor's stores into it. -/
theorem pmem_heap {m M : MachineState} {top ret B : Word} {regs : Reg → Word} {N k : Nat} (hW : Windows env top m)
    (hP : PMem env top ret regs m B N k M) :
    0x10000000 ≤ B.toNat ∧ B.toNat + 288 ≤ 0x78000000 ∧ B.toNat % 8 = 0 := by
  have := hW.next_ge
  have := hW.heapEnd_le
  have := hP.1.1.2.1
  have := hP.2.2.2.2.1
  have := hP.2.2.2.2.2.2.1
  exact ⟨by omega, by omega, hP.2.2.2.2.2.1⟩

/-- **What a push part continues with**: from push `k`'s label (instruction `pc`), the stack pointer, `x9 = B`,
    `x8` (the reserved vector's length, `0`, plus `12` after the last push), `E` (after the last push, `x22 = 13`,
    the inner loop's bound) and `PMem k`. -/
def PCont (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (B : Word) (N k : Nat) (x8 : Word) (pc : Nat)
    (E : (Reg → Word) → Prop) : Prop :=
  ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x9 = B → R .x8 = x8 → E R →
    PMem env top ret regs m B N k M →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- **Push 0** (label 39): `col` into the slot, stored at `B + 0`. -/
theorem push0 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : PCont env p i Q ret top rest regs m B N 1 0#64 109 (fun _ => True)) :
    PCont env p i Q ret top rest regs m B N 0 0#64 79 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.2.1 hP.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP
  have hB := pmem_heap hW hP
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hz : R .x9 + (R .x8 <<< 4 + R .x8 <<< 3) = R .x9 := by rw [r8]; exact BitVec.add_zero _
  replace hP : True → PMem env top ret regs m B N 0 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [109] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.2.2.1
  · exact (hP trivial).1.1.2.1
  rw [hz]
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_ok (a0 := B) (a8 := B + 8#64) (a16 := B + 16#64) hW h16 hlim (hP trivial) (by omega)
    (by omega) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl hret1_16
    ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 1** (label 54): `col` into the slot, stored at `B + 24`. -/
theorem push1 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : PCont env p i Q ret top rest regs m B N 2 0#64 131 (fun _ => True)) :
    PCont env p i Q ret top rest regs m B N 1 0#64 109 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.2.1 hP.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP
  have hB := pmem_heap hW hP
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMem env top ret regs m B N 1 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [131] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.2.2.1
  · exact (hP trivial).1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_ok (a0 := B + 24#64) (a8 := B + 32#64) (a16 := B + 40#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 2** (label 65): `col` into the slot, stored at `B + 48`. -/
theorem push2 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : PCont env p i Q ret top rest regs m B N 3 0#64 153 (fun _ => True)) :
    PCont env p i Q ret top rest regs m B N 2 0#64 131 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.2.1 hP.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP
  have hB := pmem_heap hW hP
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMem env top ret regs m B N 2 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [153] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.2.2.1
  · exact (hP trivial).1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_ok (a0 := B + 48#64) (a8 := B + 56#64) (a16 := B + 64#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 3** (label 76): `col` into the slot, stored at `B + 72`. -/
theorem push3 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : PCont env p i Q ret top rest regs m B N 4 0#64 175 (fun _ => True)) :
    PCont env p i Q ret top rest regs m B N 3 0#64 153 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.2.1 hP.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP
  have hB := pmem_heap hW hP
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMem env top ret regs m B N 3 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [175] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.2.2.1
  · exact (hP trivial).1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_ok (a0 := B + 72#64) (a8 := B + 80#64) (a16 := B + 88#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 4** (label 87): `col` into the slot, stored at `B + 96`. -/
theorem push4 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : PCont env p i Q ret top rest regs m B N 5 0#64 197 (fun _ => True)) :
    PCont env p i Q ret top rest regs m B N 4 0#64 175 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.2.1 hP.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP
  have hB := pmem_heap hW hP
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMem env top ret regs m B N 4 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [197] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.2.2.1
  · exact (hP trivial).1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_ok (a0 := B + 96#64) (a8 := B + 104#64) (a16 := B + 112#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 5** (label 98): `col` into the slot, stored at `B + 120`. -/
theorem push5 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : PCont env p i Q ret top rest regs m B N 6 0#64 219 (fun _ => True)) :
    PCont env p i Q ret top rest regs m B N 5 0#64 197 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.2.1 hP.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP
  have hB := pmem_heap hW hP
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMem env top ret regs m B N 5 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [219] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.2.2.1
  · exact (hP trivial).1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_ok (a0 := B + 120#64) (a8 := B + 128#64) (a16 := B + 136#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 6** (label 109): `col` into the slot, stored at `B + 144`. -/
theorem push6 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : PCont env p i Q ret top rest regs m B N 7 0#64 241 (fun _ => True)) :
    PCont env p i Q ret top rest regs m B N 6 0#64 219 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.2.1 hP.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP
  have hB := pmem_heap hW hP
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMem env top ret regs m B N 6 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [241] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.2.2.1
  · exact (hP trivial).1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_ok (a0 := B + 144#64) (a8 := B + 152#64) (a16 := B + 160#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 7** (label 120): `col` into the slot, stored at `B + 168`. -/
theorem push7 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : PCont env p i Q ret top rest regs m B N 8 0#64 263 (fun _ => True)) :
    PCont env p i Q ret top rest regs m B N 7 0#64 241 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.2.1 hP.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP
  have hB := pmem_heap hW hP
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMem env top ret regs m B N 7 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [263] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.2.2.1
  · exact (hP trivial).1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_ok (a0 := B + 168#64) (a8 := B + 176#64) (a16 := B + 184#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 8** (label 131): `col` into the slot, stored at `B + 192`. -/
theorem push8 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : PCont env p i Q ret top rest regs m B N 9 0#64 287 (fun _ => True)) :
    PCont env p i Q ret top rest regs m B N 8 0#64 263 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.2.1 hP.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP
  have hB := pmem_heap hW hP
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMem env top ret regs m B N 8 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [287] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.2.2.1
  · exact (hP trivial).1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_ok (a0 := B + 192#64) (a8 := B + 200#64) (a16 := B + 208#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 9** (label 143): `col` into the slot, stored at `B + 216`. -/
theorem push9 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : PCont env p i Q ret top rest regs m B N 10 0#64 311 (fun _ => True)) :
    PCont env p i Q ret top rest regs m B N 9 0#64 287 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.2.1 hP.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP
  have hB := pmem_heap hW hP
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMem env top ret regs m B N 9 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [311] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.2.2.1
  · exact (hP trivial).1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_ok (a0 := B + 216#64) (a8 := B + 224#64) (a16 := B + 232#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 10** (label 155): `col` into the slot, stored at `B + 240`. -/
theorem push10 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : PCont env p i Q ret top rest regs m B N 11 0#64 333 (fun _ => True)) :
    PCont env p i Q ret top rest regs m B N 10 0#64 311 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.2.1 hP.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP
  have hB := pmem_heap hW hP
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMem env top ret regs m B N 10 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [333] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.2.2.1
  · exact (hP trivial).1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_ok (a0 := B + 240#64) (a8 := B + 248#64) (a16 := B + 256#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 11** (label 166): `col` into the slot, stored at `B + 264`. -/
theorem push11 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : PCont env p i Q ret top rest regs m B N 12 12#64 359 (fun R => R .x22 = 13#64)) :
    PCont env p i Q ret top rest regs m B N 11 0#64 333 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.2.1 hP.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP
  have hB := pmem_heap hW hP
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMem env top ret regs m B N 11 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [359] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.2.2.1
  · exact (hP trivial).1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]; rfl)
    (by beta_reduce; rw [Tactic.rf_get_x22]) ?_
  rw [r9]
  exact push_ok (a0 := B + 264#64) (a8 := B + 272#64) (a16 := B + 280#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

end Rv64mc.Proof.Layout.FlushesKeccakPushT
