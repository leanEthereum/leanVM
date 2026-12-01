/-
  Rv64mc.Proof.Layout.FlushesKeccakPushF

  `flushes_keccak`'s (187) twelve pushes with values: `FlushesKeccakPushT`'s parts re-run, each carrying `PMemF k`,
  `PMem k` with `self` holding `fl0` as of the bound `N` (`FlIn`) and the first `k` elements holding `col(2 + j, 0)`
  in `[B + 288, NEXT)` (`push_okF`: the `col`'s value from its total post, moved into the block by the stores).

  ## Main definitions

  * `PMemF`, `PContF`

  ## Main results

  * `push_okF`, `push0F` to `push11F`
-/

import Rv64mc.Proof.Layout.FlushesKeccakVals

namespace Rv64mc.Proof.Layout.FlushesKeccakPushF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn formIn_move)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call formIn_call formIn_keep')
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakPushT
open Rv64mc.Proof.Layout.FlushesKeccakVals
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **Before the `k`-th push, with values**: `PMem k`, `self` holding `fl0` as of `N`, the first `k` elements holding
    their `col`s in `[B + 288, NEXT)`. -/
def PMemF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (B : Word) (N k : Nat)
    (M : MachineState) : Prop :=
  PMem env top ret regs m B N k M ∧ FlIn env N M (top + 18446744073709550416#64) fl0 ∧
    ∀ j, j < k → FormIn (B + 288#64) (env.next M) M (B + BitVec.ofNat 64 (24 * j)) (Model.colRust (j + 2) 0)

/-- **One push, with values.** -/
theorem push_okF {m M m1 : MachineState} {top ret B a0 a8 a16 : Word} {regs R' : Reg → Word} {N k : Nat}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hP : PMemF env top ret regs m B N k M) (hk : k < 12)
    (eB0 : a0.toNat = B.toNat + 24 * k) (eB8 : a8.toNat = B.toNat + 24 * k + 8)
    (eB16 : a16.toNat = B.toNat + 24 * k + 16)
    (hf : env.Frame (top + 18446744073709550368#64) (Term.Out R' M) M m1)
    (r10 : R' .x10 = top + 18446744073709551296#64)
    (e : FormIn (env.next M) (env.next m1) m1 (top + 18446744073709551296#64) (Model.colRust (k + 2) 0))
    (a : TermAlT.FormAl m1 (top + 18446744073709551296#64)) (hst : env.Static m1) (hc : m1.code = M.code) :
    PMemF env top ret regs m B N (k + 1) (cp3 m1 top a0 a8 a16) := by
  obtain ⟨hP, hfl, hV⟩ := hP
  have P1 := push_ok hW h16 hlim hP hk eB0 eB8 eB16 hf r10 e a hst hc
  obtain ⟨hM, hsr, hK, hNB, hmB, hB8, hBn, -⟩ := hP
  have hlay := env.layout
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have hgm := hW.next_ge
  obtain ⟨s0, s8, s16, -, -, -, -, t1200, t1248⟩ := pnat (top := top) (by omega)
  have hx := hM.1.2.1
  have n1 := hf.1
  have x1 := hf.2.1
  have hKN := hK.2.2
  have ho : ∀ x : Word, Term.Out R' M x → top.toNat - 320 ≤ x.toNat ∧ x.toNat < top.toNat - 296 :=
    fun x hx' => by
    unfold Term.Out InRange at hx'; rw [r10] at hx'; simp only [Layouts.Form.byteSize] at hx'; omega
  have kp : ∀ x : Word, (x.toNat < top.toNat - 320 ∨ top.toNat - 296 ≤ x.toNat) →
      (top.toNat - 1248 ≤ x.toNat ∨ x.toNat < (env.next M).toNat) → m1.getMem x = M.getMem x := fun x l1 l2 =>
    fkeep hf (by rcases l2 with h | h <;> omega) (by rcases l2 with h | h <;> omega)
      (fun h => by rw [h] at l2; omega) fun h => by have := ho x h; omega
  have kq : ∀ x : Word, (x.toNat < B.toNat + 24 * k ∨ B.toNat + 24 * k + 24 ≤ x.toNat) →
      (cp3 m1 top a0 a8 a16).getMem x = m1.getMem x := fun x hx' => cp3_get eB0 eB8 eB16 hx'
  have hn2 : env.next (cp3 m1 top a0 a8 a16) = env.next m1 := kq env.nextAddr (.inr (by omega))
  have e288 : (B + 288#64).toNat = B.toNat + 288 := toNat_add_ofNat (by omega)
  have kR : KeepsIn m1 (cp3 m1 top a0 a8 a16) (B + 288#64) (env.next m1) := fun x l1 l2 =>
    kq x (.inr (by omega))
  refine ⟨P1, hfl.keep (fun x hx' => (kq x (.inl (by omega))).trans (kp x (.inl (by omega)) (.inr (by omega))))
    (fun b l1 l2 => (kq b (.inr (by omega))).trans (kp b (.inl (by omega)) (.inl (by omega)))), fun j hj => ?_⟩
  rw [hn2]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · have ej : (B + BitVec.ofNat 64 (24 * j)).toNat = B.toNat + 24 * j := toNat_add_ofNat (by omega)
    have V1 := formIn_call (hV j hj) hf (by omega) (by omega) (.inr (by omega))
      (fun x l1 l2 h => by have := ho x h; omega) (fun x l1 l2 h => by have := ho x h; omega)
    exact formIn_keep' V1 (by omega) (fun x l1 l2 => kq x (by omega)) kR
  · have eo : B + BitVec.ofNat 64 (24 * j) = a0 :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), eB0])
    rw [eo]
    have e8' : a0 + 8#64 = a8 := BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), eB0, eB8])
    have e16' : a0 + 16#64 = a16 := BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), eB0, eB16])
    have es8 : top + 18446744073709551296#64 + 8#64 = top + 18446744073709551304#64 := by
      rw [BitVec.add_assoc]; rfl
    have es16 : top + 18446744073709551296#64 + 16#64 = top + 18446744073709551312#64 := by
      rw [BitVec.add_assoc]; rfl
    refine formIn_move (formIn_lo e (by omega)) (fun i hi => ?_) kR
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [Nat.mul_zero, BitVec.add_zero]
      unfold cp3; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
    · show (cp3 m1 top a0 a8 a16).getMem (a0 + 8#64) = m1.getMem (top + 18446744073709551296#64 + 8#64)
      rw [e8', es8]; unfold cp3; rw [get_ne (by omega), MachineState.getMem_setMem_eq]
    · show (cp3 m1 top a0 a8 a16).getMem (a0 + 16#64) = m1.getMem (top + 18446744073709551296#64 + 16#64)
      rw [e16', es16]; unfold cp3; rw [MachineState.getMem_setMem_eq]

/-- **What a push part continues with, with values.** -/
def PContF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (B : Word) (N k : Nat) (x8 : Word) (pc : Nat)
    (E : (Reg → Word) → Prop) : Prop :=
  ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x9 = B → R .x8 = x8 → E R →
    PMemF env top ret regs m B N k M →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- **Push 0** (label 39), with values: `col` into the slot, stored at `B + 0`. -/
theorem push0F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat}
    (hk : PContF env p i Q ret top rest regs m B N 1 0#64 109 (fun _ => True)) :
    PContF env p i Q ret top rest regs m B N 0 0#64 79 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hz : R .x9 + (R .x8 <<< 4 + R .x8 <<< 3) = R .x9 := by rw [r8]; exact BitVec.add_zero _
  replace hP : True → PMemF env top ret regs m B N 0 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [109] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.1.2.2.1
  · exact (hP trivial).1.1.1.2.1
  rw [hz]
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_okF (a0 := B) (a8 := B + 8#64) (a16 := B + 16#64) hW h16 hlim (hP trivial) (by omega)
    (by omega) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 1** (label 54), with values: `col` into the slot, stored at `B + 24`. -/
theorem push1F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat}
    (hk : PContF env p i Q ret top rest regs m B N 2 0#64 131 (fun _ => True)) :
    PContF env p i Q ret top rest regs m B N 1 0#64 109 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMemF env top ret regs m B N 1 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [131] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.1.2.2.1
  · exact (hP trivial).1.1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_okF (a0 := B + 24#64) (a8 := B + 32#64) (a16 := B + 40#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 2** (label 65), with values: `col` into the slot, stored at `B + 48`. -/
theorem push2F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat}
    (hk : PContF env p i Q ret top rest regs m B N 3 0#64 153 (fun _ => True)) :
    PContF env p i Q ret top rest regs m B N 2 0#64 131 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMemF env top ret regs m B N 2 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [153] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.1.2.2.1
  · exact (hP trivial).1.1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_okF (a0 := B + 48#64) (a8 := B + 56#64) (a16 := B + 64#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 3** (label 76), with values: `col` into the slot, stored at `B + 72`. -/
theorem push3F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat}
    (hk : PContF env p i Q ret top rest regs m B N 4 0#64 175 (fun _ => True)) :
    PContF env p i Q ret top rest regs m B N 3 0#64 153 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMemF env top ret regs m B N 3 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [175] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.1.2.2.1
  · exact (hP trivial).1.1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_okF (a0 := B + 72#64) (a8 := B + 80#64) (a16 := B + 88#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 4** (label 87), with values: `col` into the slot, stored at `B + 96`. -/
theorem push4F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat}
    (hk : PContF env p i Q ret top rest regs m B N 5 0#64 197 (fun _ => True)) :
    PContF env p i Q ret top rest regs m B N 4 0#64 175 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMemF env top ret regs m B N 4 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [197] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.1.2.2.1
  · exact (hP trivial).1.1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_okF (a0 := B + 96#64) (a8 := B + 104#64) (a16 := B + 112#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 5** (label 98), with values: `col` into the slot, stored at `B + 120`. -/
theorem push5F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat}
    (hk : PContF env p i Q ret top rest regs m B N 6 0#64 219 (fun _ => True)) :
    PContF env p i Q ret top rest regs m B N 5 0#64 197 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMemF env top ret regs m B N 5 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [219] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.1.2.2.1
  · exact (hP trivial).1.1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_okF (a0 := B + 120#64) (a8 := B + 128#64) (a16 := B + 136#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 6** (label 109), with values: `col` into the slot, stored at `B + 144`. -/
theorem push6F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat}
    (hk : PContF env p i Q ret top rest regs m B N 7 0#64 241 (fun _ => True)) :
    PContF env p i Q ret top rest regs m B N 6 0#64 219 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMemF env top ret regs m B N 6 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [241] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.1.2.2.1
  · exact (hP trivial).1.1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_okF (a0 := B + 144#64) (a8 := B + 152#64) (a16 := B + 160#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 7** (label 120), with values: `col` into the slot, stored at `B + 168`. -/
theorem push7F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat}
    (hk : PContF env p i Q ret top rest regs m B N 8 0#64 263 (fun _ => True)) :
    PContF env p i Q ret top rest regs m B N 7 0#64 241 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMemF env top ret regs m B N 7 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [263] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.1.2.2.1
  · exact (hP trivial).1.1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]) trivial ?_
  rw [r9]
  exact push_okF (a0 := B + 168#64) (a8 := B + 176#64) (a16 := B + 184#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 8** (label 131), with values: `col` into the slot, stored at `B + 192`. -/
theorem push8F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat}
    (hk : PContF env p i Q ret top rest regs m B N 9 0#64 287 (fun R => R .x18 = 10#64)) :
    PContF env p i Q ret top rest regs m B N 8 0#64 263 (fun _ => True) := by
  intro R M r2 r9 r8 _ hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMemF env top ret regs m B N 8 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [287] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.1.2.2.1
  · exact (hP trivial).1.1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8])
    (by beta_reduce; rw [Tactic.rf_get_x18]) ?_
  rw [r9]
  exact push_okF (a0 := B + 192#64) (a8 := B + 200#64) (a16 := B + 208#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 9** (label 143), with values: `col` into the slot, stored at `B + 216`. -/
theorem push9F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat}
    (hk : PContF env p i Q ret top rest regs m B N 10 0#64 311 (fun R => R .x18 = 10#64 ∧ R .x19 = 11#64)) :
    PContF env p i Q ret top rest regs m B N 9 0#64 287 (fun R => R .x18 = 10#64) := by
  intro R M r2 r9 r8 hE hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMemF env top ret regs m B N 9 M := fun _ => hP
  have hR := And.intro r2 hE
  rv_introT hR
  rv_symT hp stop [311] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.1.2.2.1
  · exact (hP trivial).1.1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8])
    (by beta_reduce; exact ⟨by rw [Tactic.rf_get_x18], by rw [Tactic.rf_get_x19]⟩) ?_
  rw [r9]
  exact push_okF (a0 := B + 216#64) (a8 := B + 224#64) (a16 := B + 232#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 10** (label 155), with values: `col` into the slot, stored at `B + 240`. -/
theorem push10F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat}
    (hk : PContF env p i Q ret top rest regs m B N 11 0#64 333 (fun R => R .x18 = 10#64 ∧ R .x19 = 11#64)) :
    PContF env p i Q ret top rest regs m B N 10 0#64 311 (fun R => R .x18 = 10#64 ∧ R .x19 = 11#64) := by
  intro R M r2 r9 r8 hE hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMemF env top ret regs m B N 10 M := fun _ => hP
  have hR := And.intro r2 hE
  rv_introT hR
  rv_symT hp stop [333] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.1.2.2.1
  · exact (hP trivial).1.1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8])
    (by beta_reduce; exact ⟨by rw [Tactic.rf_get_x18], by rw [Tactic.rf_get_x19]⟩) ?_
  rw [r9]
  exact push_okF (a0 := B + 240#64) (a8 := B + 248#64) (a16 := B + 256#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

set_option rv_sym.heap true in
/-- **Push 11** (label 166), with values: `col` into the slot, stored at `B + 264`. -/
theorem push11F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1248 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat}
    (hk : PContF env p i Q ret top rest regs m B N 12 12#64 359 
      (fun R => R .x22 = 13#64 ∧ R .x18 = 10#64 ∧ R .x19 = 11#64)) :
    PContF env p i Q ret top rest regs m B N 11 0#64 333 (fun R => R .x18 = 10#64 ∧ R .x19 = 11#64) := by
  intro R M r2 r9 r8 hE hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.1.2.1 hP.1.1.1.1
  obtain ⟨hb1, hb2, hb3⟩ := pmem_heap hW hP.1
  have hB := pmem_heap hW hP.1
  rw [← r9] at hB
  obtain ⟨hB1, hB2, hB3⟩ := hB
  replace hP : True → PMemF env top ret regs m B N 11 M := fun _ => hP
  have hR := And.intro r2 hE
  rv_introT hR
  rv_symT hp stop [359] with [hL, hnC] using [hcol]
  · exact (hP trivial).1.1.2.2.1
  · exact (hP trivial).1.1.1.2.1
  refine hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x9, r9]) (by rw [Tactic.rf_get_x8, r8]; rfl)
    (by beta_reduce; exact ⟨by rw [Tactic.rf_get_x22], by rw [Tactic.rf_get_x18],
      by rw [Tactic.rf_get_x19]⟩) ?_
  rw [r9]
  exact push_okF (a0 := B + 264#64) (a8 := B + 272#64) (a16 := B + 280#64) hW h16 hlim (hP trivial) (by omega)
    (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) (toNat_add_ofNat (by omega)) hret1_14 rfl
    hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19

end Rv64mc.Proof.Layout.FlushesKeccakPushF
