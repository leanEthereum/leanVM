/-
  Rv64mc.Proof.Layout.ColumnKappasB

  `column_kappas` (181) never aborts (`SpecB`) where: the heap at entry holds its budget (`ckBudget`, `47 + t (3680 t +
  4157)` for `t` tables), there are at least six heights, every table's opcode (its word at offset `72`) is below
  `6`, and the result's slot is in the caller's frame (at or above the stack pointer, as at its one call site). The
  opcodes index both `table_log_heights` and `TABLE_WIDTHS`, so these two bounds checks hold; the tables lie below
  `NEXT` at entry and nothing the function writes reaches them (`MemOk`'s frame from the entry, the slot apart), so
  each opcode is read as at entry. Per table the heap grows by at most `vec![h; w]`'s block (`8 w + 7`), its
  `reserve` (stated `24 w + 71`) and the result's `reserve`, whose stated charge `(2 cap + len + w + 8) 8 + 7` is
  bounded through the invariant `cap ≤ 2 len + 8` (kept by `ReservePostB`'s capacity bound: a growth happens only when
  `cap < len + w`) and `len ≤ 5 + 92 j` after `j` tables (`XB`).

  The parts are `ColumnKappasT`'s, each carrying `XB` (or `X210` after the result's `reserve`) beside its state.

  ## Main definitions

  * `ckCost`, `ckBudget`, `ck`, `XB`, `X210`, `OpOk`, `PreB`, `SpecB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.ColumnKappasT
import Rv64mc.Proof.Layout.KeccakShapeB
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.TryAllocateInB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Layout.ColumnKappasB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecBW reserveBudget)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocSafePost OkBuf)
open Rv64mc.Proof.Runtime.TryAllocateInB (TryAllocPreB taBudget)
open Rv64mc.Proof.Layout.ColumnKappasT
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Gen.Verifier.Layout.ColumnKappas (Link tmpl d_c48_a47cc263_words)

/-- The charge per table, for `t` tables. -/
def ckCost (t : Nat) : Nat := 3680 * t + 4157

/-- `column_kappas`' budget for `t = a2` tables: the result's first block, and a charge per table. -/
def ckBudget (regs : Reg → Word) (_m : MachineState) : Nat := 47 + (regs .x12).toNat * ckCost (regs .x12).toNat

/-- The charges made before table `j`. -/
def ck (regs : Reg → Word) (j : Nat) : Nat := 47 + j * ckCost (regs .x12).toNat

theorem ck_succ (regs : Reg → Word) (j : Nat) : ck regs (j + 1) = ck regs j + ckCost (regs .x12).toNat := by
  unfold ck; rw [Nat.succ_mul]; omega

theorem ck_le {regs : Reg → Word} {j : Nat} (h : j ≤ (regs .x12).toNat) (m : MachineState) :
    ck regs j ≤ ckBudget regs m := by
  unfold ck ckBudget; have := Nat.mul_le_mul_right (ckCost (regs .x12).toNat) h; omega

/-- **The heap and the result's header at table `j`**: `NEXT` within `c` of the entry's, the length (`top - 136`) at
    most `5 + 92 j`, the capacity (`top - 152`) at most twice it and `8`. -/
def XB (env : Env) (m : MachineState) (top : Word) (j c : Nat) (M : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next m).toNat + c ∧ (M.getMem (top + 18446744073709551480#64)).toNat ≤ 5 + 92 * j ∧
    (M.getMem (top + 18446744073709551464#64)).toNat ≤ 2 * (M.getMem (top + 18446744073709551480#64)).toNat + 8

/-- After the result's `reserve` for `w` words: the capacity at most twice the length to come. -/
def X210 (env : Env) (m : MachineState) (top : Word) (regs : Reg → Word) (j : Nat) (w : Word) (M : MachineState) :
    Prop :=
  (env.next M).toNat ≤ (env.next m).toNat + ck regs (j + 1) ∧
    (M.getMem (top + 18446744073709551480#64)).toNat ≤ 5 + 92 * j ∧
    (M.getMem (top + 18446744073709551464#64)).toNat ≤
      2 * ((M.getMem (top + 18446744073709551480#64)).toNat + w.toNat) + 8

/-- Every table's opcode, its word at offset `72`, below `6`. -/
def OpOk (m : MachineState) (regs : Reg → Word) : Prop :=
  ∀ j < (regs .x12).toNat, (m.getMem (regs .x11 + BitVec.ofNat 64 (80 * j + 72))).toNat < 6

/-- The precondition with no abort: `PreT`, `Fits`, six heights at least, the opcodes, the slot in the caller's
    frame. The last, `sp ≤ a0`, is not an abort condition: it keeps the result's slot apart from the tables, so
    that `op_keep` reads every opcode as at entry. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  (PreT env regs m ∧ Fits env ckBudget regs m) ∧ 6 ≤ (regs .x16).toNat ∧ OpOk m regs ∧
    (regs .x2).toNat ≤ (regs .x10).toNat

/-- **`column_kappas` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) SretVecOut

/-- `reserve`'s charge at `x10 = a`, `x11 = b`. -/
theorem rb_gen {regs : Reg → Word} {m : MachineState} {a b : Word} (h10 : regs .x10 = a) (h11 : regs .x11 = b) :
    reserveBudget 8 regs m = (2 * (vecCap m a).toNat + (vecLen m a).toNat + b.toNat + 8) * 8 + 7 := by
  unfold reserveBudget; rw [h10, h11]

set_option rv_sym.heap true in
/-- **From instruction 202** with no abort: the result reserved under `reserve`'s second contract. -/
theorem resvB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 160 + needR ≤ need)
    (hres : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) (hfit : Fits env ckBudget regs m)
    {j : Nat} (hjt : j < (regs .x12).toNat)
    (hk : ∀ R M, CInv env m top ret regs L.d_c48_a47cc263 j R M → X210 env m top regs j (R .x21) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OBase env m top ret regs L.d_c48_a47cc263 j R M → 7 ≤ (R .x21).toNat → (R .x21).toNat ≤ 92 →
      Src env (R .x22) (R .x21).toNat M →
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ≤
        (R .x22).toNat →
      XB env m top j (ck regs j + 3022) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hw1 hw2 hS hsep hX
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, hown, hwin, hal, hB1, hB2, hov⟩ := hA
  obtain ⟨-, -, -, -, -, -, -, -, hM, hV⟩ := id hI
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  rv_introT hI
  rv_symT hp stop [210] with [hL] using [hres]
  · rw [cap_at, ptr_at]; exact .inr (by unfold Env.Live; omega)
  · change (M.getMem (rvCapAt (top + 18446744073709551464#64))).toNat * 8 < 2 ^ 63
    rw [cap_at]; exact v2
  · rw [cap_at, ptr_at]; exact .inr ⟨v3, by unfold Env.Live; omega, v6⟩
  · change (M.getMem (rvCapAt (top + 18446744073709551464#64))).toNat * 8 < 2 ^ 63
    rw [cap_at]; exact v2
  · obtain ⟨x1, x2, x3⟩ := hX
    unfold Fits
    rw [rb_gen (a := top + 18446744073709551464#64) (b := R .x21)
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte])
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]), vcap_at, len_at]
    have h1 := ck_succ regs j
    have h2 := ck_le (j := j + 1) hjt m
    unfold Fits at hfit
    unfold ckCost at h1
    omega
  obtain ⟨hM1, hV1, hS1, hr1, hs1⟩ := after_resv (by omega) hM ⟨v1, v2, v3, v4, v5, v6⟩ hS hsep hret1_14
    (fun b hb => hb) hret1_15 hret1_27 keep1_1 hret1_16 hret1_17 hret1_18 hret1_22 hret1_23 hret1_24
  have hX1 : X210 env m top regs j (R .x21) m1 := by
    obtain ⟨x1, x2, x3⟩ := hX
    have h26 := hret1_26
    rw [rb_gen (a := top + 18446744073709551464#64) (b := R .x21)
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte])
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]), vcap_at, len_at] at h26
    have h16 := hret1_16
    rw [len_at, len_at] at h16
    have h1 := ck_succ regs j
    unfold ckCost at h1
    refine ⟨by omega, by rw [h16]; exact x2, ?_⟩
    rw [h16]
    by_cases hr : (R .x21).toNat ≤ (M.getMem (top + 18446744073709551464#64)).toNat -
        (M.getMem (top + 18446744073709551480#64)).toNat
    · have h17 := (hret1_17 (by rw [vcap_at, len_at]; exact hr)).1
      rw [vcap_at, vcap_at] at h17
      rw [h17]; omega
    · have h25 := hret1_25
      rw [vcap_at, vcap_at, len_at] at h25
      omega
  exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hI_8, hM1, hV1⟩, hw1, hw2, hS1, hr1, hs1⟩ hX1

set_option rv_sym.heap true in
/-- **From instruction 210** with no abort: the table's words appended, then the next table or the return. -/
theorem copyB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 160 + needM ≤ need)
    (hcp : HoldsT env p L.memcpy.idx needM (CopyPreT false env)
      (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) {j k : Nat}
    (hj : j + k + 1 = (regs .x12).toNat)
    (hk98 : ∀ R M, j + 1 < (regs .x12).toNat → OBase env m top ret regs L.d_c48_a47cc263 (j + 1) R M →
      XB env m top (j + 1) (ck regs (j + 1)) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, CInv env m top ret regs L.d_c48_a47cc263 j R M → X210 env m top regs j (R .x21) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hX
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, hown, hwin, hal, hB1, hB2, hov⟩ := hA
  obtain ⟨⟨-, -, -, -, -, -, -, hx19, hM, hV⟩, hw1, hw2, hS, hr, hsep⟩ := id hI
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  obtain ⟨s1, s2, s3⟩ := hS
  have hnm := hM.2.1.1
  have hnM := hM.2.1.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hs : (R .x21 <<< 3).toNat = 8 * (R .x21).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hl3 : (M.getMem (top + 18446744073709551480#64) <<< 3).toNat =
      8 * (M.getMem (top + 18446744073709551480#64)).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have eD : (M.getMem (top + 18446744073709551472#64) + M.getMem (top + 18446744073709551480#64) <<< 3).toNat =
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551480#64)).toNat := by
    rw [BitVec.toNat_add, hl3]; omega
  have h6 : (regs .x12 <<< 6).toNat = 64 * (regs .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have h4 : (regs .x12 <<< 4).toNat = 16 * (regs .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have e25 : (regs .x11 + (regs .x12 <<< 6 + regs .x12 <<< 4)).toNat = (regs .x11).toNat + 80 * (regs .x12).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, h6, h4]; omega
  have e19 : (R .x19 + 80#64).toNat = (regs .x11).toNat + 80 * (j + 1) := by
    rw [toNat_add_ofNat (by omega)]; omega
  rv_introT hI
  rv_symT hp stop [98, 236] with [hL] using [hcp]
  any_goals first
    | exact absurd (congrArg BitVec.toNat hc_1) (by simp; omega)
    | (rw [eD, hs]; omega)
    | (rw [hs]; omega)
    | (rw [hs, eD]
       refine .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), ?_, .inl (by omega)⟩
       rw [inWindow_iff]; omega)
  all_goals
    have hco : ∀ b, CopyOut (updReg (Tactic.rf (R .x0) L.s6.hi (top + 18446744073709551456#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (regs .x10) (regs .x16)
        (M.getMem (top + 18446744073709551472#64) + M.getMem (top + 18446744073709551480#64) <<< 3) (R .x22)
        (R .x21 <<< 3) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (regs .x15) (R .x19) (R .x20) (R .x21) (R .x22)
        (M.getMem (top + 18446744073709551480#64)) (R .x24) (regs .x11 + (regs .x12 <<< 6 + regs .x12 <<< 4))
        (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) 9223372036854775800#64 (R .x28) (R .x29) (R .x30) (R .x31))
        .x1 (L.base + 456#64)) M b →
        (M.getMem (top + 18446744073709551472#64)).toNat ≤ b.toNat ∧
        b.toNat < (M.getMem (top + 18446744073709551472#64)).toNat +
          8 * (M.getMem (top + 18446744073709551464#64)).toNat := fun b hb => by
      have := Runtime.VecHdrT.copyOut_in
        (P := M.getMem (top + 18446744073709551472#64) + M.getMem (top + 18446744073709551480#64) <<< 3)
        (by exact rfl) (by exact hs) (by rw [eD]; omega) hb
      rw [eD] at this; omega
    obtain ⟨hM1, hV1⟩ := after_copy (v := M.getMem (top + 18446744073709551480#64) + R .x21) (n := (R .x21).toNat)
      (by omega) hM ⟨v1, v2, v3, v4, v5, v6⟩ hr (Runtime.Alloc.toNat_add_ofNat' (by omega)) hret1_14 hco
      hret1_15 hret1_20 keep1_1
    have hX1 : XB env m top (j + 1) (ck regs (j + 1))
        (m1.setMem (top + 18446744073709551480#64) (M.getMem (top + 18446744073709551480#64) + R .x21)) := by
      obtain ⟨x1, x2, x3⟩ := hX
      have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 160 → (top + c).toNat = top.toNat - k :=
        fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
      have e136 := es 18446744073709551480#64 136 rfl (by omega)
      have e152 := es 18446744073709551464#64 152 rfl (by omega)
      have e160 := es 18446744073709551456#64 160 rfl (by omega)
      have hc152 : m1.getMem (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551464#64) :=
        keep1_1 _ (BitVec.le_def.2 (by rw [e160, e152]; omega)) fun hb => by
          have := hco _ hb; rw [e152] at this; omega
      have hv : (M.getMem (top + 18446744073709551480#64) + R .x21).toNat =
          (M.getMem (top + 18446744073709551480#64)).toNat + (R .x21).toNat :=
        Runtime.Alloc.toNat_add_ofNat' (by omega)
      have hn19 := hret1_19
      refine ⟨?_, ?_, ?_⟩
      · rw [Env.next_setMem_stack (by omega)]; omega
      · rw [MachineState.getMem_setMem_eq, hv]; omega
      · rw [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne (fun h => by
          have := congrArg BitVec.toNat h; rw [e136, e152] at this; omega), hc152, hv]
        omega
  · have hlt : j + 1 < (regs .x12).toNat := by
      have : j + 1 ≠ (regs .x12).toNat := fun h => hc (BitVec.eq_of_toNat_eq (by rw [e19, e25, h]))
      omega
    exact hk98 _ _ hlt ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, e19, hM1, hV1⟩ hX1
  · exact exit hp hL hk (by omega) hW h16 hown hwin hal _ _ ⟨rfl, rfl⟩ hM1 hV1

/-- A store into the heap below `NEXT` keeps `XB`. -/
theorem xb_store {env : Env} {m M : MachineState} {top a v : Word} {j c : Nat}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (ha : a.toNat + 8 ≤ (env.next M).toNat) (hX : XB env m top j c M) : XB env m top j c (M.setMem a v) := by
  have hlay := env.layout
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 160 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 160 → (M.setMem a v).getMem (top + c) = M.getMem (top + c) :=
    fun c k hc hk => MachineState.getMem_setMem_ne fun h => by
      have := congrArg BitVec.toNat h; rw [es c k hc hk] at this; omega
  have hne : a ≠ env.nextAddr := fun e => by rw [e] at ha; omega
  unfold XB at hX ⊢
  rw [Tactic.next_setMem hne, g 18446744073709551480#64 136 rfl (by omega),
    g 18446744073709551464#64 152 rfl (by omega)]
  exact hX

/-- `XB` moved along a step that keeps the length and capacity words and raises `NEXT` by at most `d`. -/
theorem xb_keep {env : Env} {m M M' : MachineState} {top : Word} {j c d : Nat} (hX : XB env m top j c M)
    (h136 : M'.getMem (top + 18446744073709551480#64) = M.getMem (top + 18446744073709551480#64))
    (h152 : M'.getMem (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551464#64))
    (hn : (env.next M').toNat ≤ (env.next M).toNat + d) : XB env m top j (c + d) M' := by
  obtain ⟨x1, x2, x3⟩ := hX
  exact ⟨by omega, by rw [h136]; exact x2, by rw [h136, h152]; exact x3⟩

/-- The fill loop's head with `XB`. -/
def FInvB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (D : DataRef) (j : Nat) (w Pt : Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  FInv env m top ret regs D j w Pt k R M ∧ XB env m top j (ck regs j + 3022) M

set_option rv_sym.heap true in
/-- **The fill loop** with `XB`, from its head to instruction 202. -/
theorem fillB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {j : Nat} {w Pt : Word} (hlim : env.stackLimit.toNat + 160 ≤ top.toNat)
    (hW : Windows env top m) (hw1 : 7 ≤ w.toNat) (hw2 : w.toNat ≤ 92)
    (h202 : ∀ R M, OBase env m top ret regs L.d_c48_a47cc263 j R M → 7 ≤ (R .x21).toNat → (R .x21).toNat ≤ 92 →
      Src env (R .x22) (R .x21).toNat M →
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ≤
        (R .x22).toNat → XB env m top j (ck regs j + 3022) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, FInvB env m top ret regs L.d_c48_a47cc263 j w Pt k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (FInvB env m top ret regs L.d_c48_a47cc263 j w Pt) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨⟨-, -, -, -, -, -, -, hx19, hM, hV⟩, hx21, hx22, hx10, hS, hsep, hx12, i, hi, hx11⟩, hX⟩ := id hI
  obtain ⟨s1, s2, s3⟩ := hS
  have hnM := hM.2.1.2.1
  have hW1 := hW.heapEnd_le
  have v4 := hV.2.2.2.1
  have w11 : inWindow (R .x11) 8 = true := by rw [inWindow_iff, hx11]; omega
  have a11 : (R .x11).toNat % 8 = 0 := by rw [hx11]; omega
  have e11 : (R .x11 + 8#64).toNat = Pt.toNat + 8 * (i + 1) := by rw [toNat_add_ofNat (by omega)]; omega
  have w11' : inWindow (R .x11 + 8#64) 8 = true := by rw [inWindow_iff, e11]; omega
  have a11' : (R .x11 + 8#64).toNat % 8 = 0 := by rw [e11]; omega
  obtain ⟨hM1, hV1, hn1, g1, g2⟩ := heap_store (a := R .x11) (v := R .x24) hlim hM hV (by omega) (by omega)
  have hX1 := xb_store (a := R .x11) (v := R .x24) hlim hnM (by omega) hX
  rv_introT hI
  rv_symT hp stop [192, 202] with [_hL]
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e11]; omega))
    exact ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx19, hM1, hV1⟩, rfl, rfl, hx10,
      ⟨s1, by rw [hn1]; omega, s3⟩, by rw [g1, g2]; exact hsep, hx12, i + 1, by omega, e11⟩, hX1⟩
  · have he := congrArg BitVec.toNat hc
    rw [e11] at he
    obtain ⟨hM2, hV2, hn2, g3, g4⟩ := heap_store (a := R .x11 + 8#64) (v := R .x24) hlim hM1 hV1 (by omega)
      (by rw [hn1]; omega)
    have hX2 := xb_store (a := R .x11 + 8#64) (v := R .x24) hlim (by rw [hn1]; exact hnM) (by rw [hn1]; omega) hX1
    have ew : (w + R .x10).toNat = w.toNat := by rw [BitVec.toNat_add, hx10]; omega
    exact h202 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx19, hM2, hV2⟩ (by simp only [Tactic.rf]; omega)
      (by simp only [Tactic.rf]; omega) ⟨s1, by simp only [Tactic.rf]; rw [ew, hn2, hn1]; omega, s3⟩
      (by simp only [Tactic.rf]; rw [g3, g4, g1, g2]; exact hsep) hX2

set_option rv_sym.heap true in
/-- **`vec![0; w]`** with no abort, from instruction 138: `try_allocate_in`'s second contract, to 202. -/
theorem zpathB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needT needH : Nat} (hnT : 160 + needT ≤ need) (hnH : 160 + needH ≤ need)
    (hta : HoldsT env p L.tryAllocateInInVerifier.idx needT (TryAllocPreB env)
      (fun regs m r' m' => (TryAllocSafePost env regs m r' m' ∧ OkBuf env (regs .x14).toNat regs m') ∧
        m'.getMem (taTagAt (regs .x10)) = 0#64 ∧ (env.next m').toNat ≤ (env.next m).toNat + taBudget regs m)
      TryAllocOut)
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {j : Nat}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) (hfit : Fits env ckBudget regs m)
    (hjt : j < (regs .x12).toNat)
    (h202 : ∀ R M, OBase env m top ret regs L.d_c48_a47cc263 j R M → 7 ≤ (R .x21).toNat → (R .x21).toNat ≤ 92 →
      Src env (R .x22) (R .x21).toNat M →
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ≤
        (R .x22).toNat → XB env m top j (ck regs j + 3022) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OBase env m top ret regs L.d_c48_a47cc263 j R M → 7 ≤ (R .x21).toNat → (R .x21).toNat ≤ 92 →
      XB env m top j (ck regs j) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hB hw1 hw2 hX
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, hown, hwin, hal, hB1, hB2, hov⟩ := hA
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := hstk
  obtain ⟨-, -, -, -, -, -, -, hx19, hM, hV⟩ := id hB
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  have hnm := hM.2.1.1
  have hge := hW.next_ge
  have e128 := Runtime.CloneT.toNat_add_neg (t := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  rv_introT hB
  rv_symT hp stop [202] with [hL] using [hta, hhe]
  · simp only [show (8#64 : Word).toNat = 8 from rfl]; omega
  · obtain ⟨x1, -, -⟩ := hX
    unfold Fits taBudget
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte, show (8#64 : Word).toNat = 8 from rfl]
    have h1 := ck_succ regs j
    have h2 := ck_le (j := j + 1) hjt m
    unfold Fits at hfit
    unfold ckCost at h1
    omega
  · exact hc (by simpa [taTagAt] using hret1_18)
  obtain ⟨hM3, hV3, q1, q2⟩ := keep_mid hlim hM ⟨v1, v2, v3, v4, v5, v6⟩ hret1_14 (fun b hb => by
      change InRange (top + 18446744073709551488#64) tryAllocBytes b at hb
      unfold InRange tryAllocBytes at hb; rw [e128] at hb; omega) hret1_15 hret1_20 keep1_1
  have hX3 : XB env m top j (ck regs j + 3022) m1 := by
    obtain ⟨x1, x2, x3⟩ := hX
    have e136 := Runtime.CloneT.toNat_add_neg (t := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
    have e160 := Runtime.CloneT.toNat_add_neg (t := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
    have q0 : m1.getMem (top + 18446744073709551480#64) = M.getMem (top + 18446744073709551480#64) :=
      keep1_1 _ (BitVec.le_def.2 (by rw [e160, e136]; omega)) fun hb => by
        change InRange (top + 18446744073709551488#64) tryAllocBytes _ at hb
        unfold InRange tryAllocBytes at hb; rw [e128, e136] at hb; omega
    have h19 := hret1_19
    unfold taBudget at h19
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte, show (8#64 : Word).toNat = 8 from rfl] at h19
    unfold XB
    rw [q0, q1]
    exact ⟨by omega, x2, x3⟩
  obtain ⟨-, hok⟩ := hret1_16 hc
  have tp : taPtrAt (top + 18446744073709551488#64) = top + 18446744073709551504#64 := by
    unfold taPtrAt; rw [BitVec.add_assoc]; rfl
  rw [tp, show (8#64 : Word).toNat = 8 from rfl] at hok
  rcases hok with ⟨h0, -⟩ | ⟨-, -, hfr, h8⟩
  · omega
  · unfold Env.Fresh at hfr
    exact h202 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx19, hM3, hV3⟩ hw1 hw2
      ⟨by simp only [Tactic.rf]; omega, by simp only [Tactic.rf]; omega, h8⟩
      (by simp only [Tactic.rf]; rw [q1, q2]; omega) hX3

set_option rv_sym.heap true in
/-- **`vec![h; w]`** with no abort, from instruction 164: the scratch header stored and `reserve`d under its second
    contract, to the fill loop's head. -/
theorem apathB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 160 + needR ≤ need) (hres : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {j : Nat}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) (hfit : Fits env ckBudget regs m)
    (hjt : j < (regs .x12).toNat)
    (hfill : ∀ {w Pt : Word}, 7 ≤ w.toNat → w.toNat ≤ 92 →
      (∀ R M, OBase env m top ret regs L.d_c48_a47cc263 j R M → 7 ≤ (R .x21).toNat → (R .x21).toNat ≤ 92 →
        Src env (R .x22) (R .x21).toNat M →
        (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ≤
          (R .x22).toNat → XB env m top j (ck regs j + 3022) M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩) →
      ∀ k R M, FInvB env m top ret regs L.d_c48_a47cc263 j w Pt k R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩)
    (h202 : ∀ R M, OBase env m top ret regs L.d_c48_a47cc263 j R M → 7 ≤ (R .x21).toNat → (R .x21).toNat ≤ 92 →
      Src env (R .x22) (R .x21).toNat M →
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ≤
        (R .x22).toNat → XB env m top j (ck regs j + 3022) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OBase env m top ret regs L.d_c48_a47cc263 j R M → 7 ≤ (R .x21).toNat → (R .x21).toNat ≤ 92 →
      R .x10 = R .x21 → R .x23 = R .x21 <<< 3 → Src env (R .x20) (R .x21).toNat M →
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ≤
        (R .x20).toNat → XB env m top j (ck regs j + 743) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hB hw1 hw2 h10 h23 hS hsep hX
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -, -, -, -, -, -⟩ := hA
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := hstk
  obtain ⟨-, -, -, -, -, -, -, hx19, hM, hV⟩ := id hB
  obtain ⟨s1, s2, s3⟩ := hS
  rw [← h10] at hw1 hw2 s2
  have tq := tmp_pre (M7 := M) (top := top) (w := R .x10) (P := R .x20) hlim hw2 s1 s2 s3
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 160 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e128 := es 18446744073709551488#64 128 rfl (by omega)
  have e120 := es 18446744073709551496#64 120 rfl (by omega)
  have e112 := es 18446744073709551504#64 112 rfl (by omega)
  rv_introT hB
  rv_symT hp stop [192] with [hL] using [hres]
  · exact tq.1
  · exact tq.2.1
  · exact tq.2.2.1
  · exact tq.2.1
  · obtain ⟨-, -, -, tq4, -, tq6, tq7⟩ := tq
    unfold tmp3 at tq4 tq6 tq7
    obtain ⟨x1, -, -⟩ := hX
    have el : vecLen ((((M.setMem (top + 18446744073709551488#64) (R .x10)).setMem (top + 18446744073709551496#64)
        (R .x20)).setMem (top + 18446744073709551504#64) 0#64)) (top + 18446744073709551488#64) = 0#64 := by
      unfold vecLen; rw [BitVec.add_assoc]; exact tq6
    unfold Fits
    rw [rb_gen (a := top + 18446744073709551488#64) (b := R .x21)
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte])
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]), Runtime.VecHdrT.vecCap_eq, tq4, el,
      tq7]
    have h1 := ck_succ regs j
    have h2 := ck_le (j := j + 1) hjt m
    unfold Fits at hfit
    unfold ckCost at h1
    simp only [BitVec.toNat_ofNat]
    rw [h10] at hw2 ⊢
    omega
  clear hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23 hret1_24 hret1_25
  obtain ⟨-, -, -, tq4, tq5, tq6, tq7⟩ := tq
  unfold tmp3 at tq4 tq5 tq6 tq7
  obtain ⟨a1, b1, -, c1, d1⟩ := mid_store (a := top + 18446744073709551488#64) (v := R .x10) hlim hM hV
    (by omega) (by omega)
  obtain ⟨a2, b2, -, c2, d2⟩ := mid_store (a := top + 18446744073709551496#64) (v := R .x20) hlim a1 b1
    (by omega) (by omega)
  obtain ⟨a3, b3, -, c3, d3⟩ := mid_store (a := top + 18446744073709551504#64) (v := 0#64) hlim a2 b2
    (by omega) (by omega)
  obtain ⟨hM9, hV9, q3, q4⟩ := keep_mid hlim a3 b3 hret1_14 (fun b hb => by
      have hb' : b = rvCapAt (top + 18446744073709551488#64) ∨ b = rvPtrAt (top + 18446744073709551488#64) := hb
      rcases hb' with h | h
      · rw [h, tcap_at]; omega
      · rw [h, tptr_at]; omega) hret1_15 hret1_27 keep1_1
  have hX9 : XB env m top j (ck regs j + 3022) m1 := by
    have e136 := es 18446744073709551480#64 136 rfl (by omega)
    have e152 := es 18446744073709551464#64 152 rfl (by omega)
    have e160 := es 18446744073709551456#64 160 rfl (by omega)
    have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
    have q0 : m1.getMem (top + 18446744073709551480#64) = M.getMem (top + 18446744073709551480#64) := by
      rw [keep1_1 _ (BitVec.le_def.2 (by rw [e160, e136]; omega)) fun hb => by
        have hb' : top + 18446744073709551480#64 = rvCapAt (top + 18446744073709551488#64) ∨
            top + 18446744073709551480#64 = rvPtrAt (top + 18446744073709551488#64) := hb
        rcases hb' with h | h
        · rw [tcap_at] at h; have := congrArg BitVec.toNat h; rw [e136, e128] at this; omega
        · rw [tptr_at] at h; have := congrArg BitVec.toNat h; rw [e136, e120] at this; omega]
      rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by omega))]
    have h26 := hret1_26
    have el : vecLen ((((M.setMem (top + 18446744073709551488#64) (R .x10)).setMem (top + 18446744073709551496#64)
        (R .x20)).setMem (top + 18446744073709551504#64) 0#64)) (top + 18446744073709551488#64) = 0#64 := by
      unfold vecLen; rw [BitVec.add_assoc]; exact tq6
    rw [rb_gen (a := top + 18446744073709551488#64) (b := R .x21)
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte])
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]), Runtime.VecHdrT.vecCap_eq, tq4, el]
      at h26
    simp only [BitVec.toNat_ofNat] at h26
    have h10' := congrArg BitVec.toNat h10
    have := xb_keep (d := 2279) hX q0 (by rw [q3, c3, c2, c1]) (by omega)
    rwa [Nat.add_assoc] at this
  obtain ⟨l9, p9⟩ := after_tmp_resv (n := (R .x21).toNat) (by rw [h10]) tq4 tq5 tq6 hret1_16 hret1_17
  have hn9 := hret1_14.1
  have hz : (0#64 : Word) <<< 3 = 0#64 := rfl
  have hs : (R .x21 <<< 3).toNat = 8 * (R .x21).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← h10]; omega
  have eP : (R .x20 + R .x21 <<< 3).toNat = (R .x20).toNat + 8 * (R .x21).toNat := by
    rw [BitVec.toNat_add, hs, ← h10]; omega
  rw [h10] at hw1 hw2
  have e12 : (R .x20 + R .x21 <<< 3 + 18446744073709551608#64).toNat + 8 = (R .x20).toNat + 8 * (R .x21).toNat := by
    rw [Runtime.CloneT.toNat_add_neg (c := 18446744073709551608#64) (k := 8) rfl (by rw [eP]; omega), eP]; omega
  refine hfill hw1 hw2 h202 ((R .x21).toNat - 2) _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx19, hM9, hV9⟩, rfl, rfl,
    ?_, ?_, ?_, ?_, 0, by omega, ?_⟩, hX9⟩ <;> simp only [Tactic.rf]
  · rw [l9]; rfl
  · rw [p9]; refine ⟨s1, ?_, s3⟩
    rw [tq7] at hn9; rw [← h10]; omega
  · rw [p9, q3, q4, c3, c2, c1, d3, d2, d1]; exact hsep
  · simp only [l9, p9, h23, hz, BitVec.add_zero]; exact e12
  · simp only [l9, p9, hz, BitVec.add_zero]; omega

/-- The outer loop's head with `k + 1` tables left and `XB`. -/
def OInvB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (D : DataRef) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ j, j + k + 1 = (regs .x12).toNat ∧ OBase env m top ret regs D j R M ∧ XB env m top j (ck regs j) M

/-- **A table's opcode as at entry**: the tables lie below `NEXT` at entry and apart from the result's slot. -/
theorem op_keep {env : Env} {m M : MachineState} {top ret : Word} {regs : Reg → Word} {j : Nat}
    (hM : MemOk env m top ret regs M) (hj : j < (regs .x12).toNat)
    (ht : (regs .x11).toNat + 80 * (regs .x12).toNat ≤ (env.next m).toNat)
    (hsr : top.toNat ≤ (regs .x10).toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) (hop : OpOk m regs) {a : Word}
    (ha : a.toNat = (regs .x11).toNat + 80 * j + 72) : (M.getMem a).toNat < 6 := by
  have hlay := env.layout
  have hnm := hM.2.1.1
  have hnM := hM.2.1.2.1
  have e : a = regs .x11 + BitVec.ofNat 64 (80 * j + 72) :=
    BitVec.eq_of_toNat_eq (by rw [ha, toNat_add_ofNat (by omega)]; omega)
  rw [hM.2.1.2.2 a fun hw => by
    rcases hw with hw | hw | hw | hw
    · omega
    · omega
    · rw [hw] at ha; omega
    · change InRange (regs .x10) 24 a at hw; unfold InRange at hw; omega, e]
  exact hop j hj

set_option rv_sym.heap true in
/-- **The outer loop** with no abort: each opcode below `6` and below the heights' count, one table a pass. -/
theorem outerB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needA needT needR needM needH needP : Nat}
    (hnA : 160 + needA ≤ need) (hnT : 160 + needT ≤ need) (hnR : 160 + needR ≤ need) (hnM : 160 + needM ≤ need)
    (hnH : 160 + needH ≤ need) (hnP : 160 + needP ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hta : HoldsT env p L.tryAllocateInInVerifier.idx needT (TryAllocPreB env)
      (fun regs m r' m' => (TryAllocSafePost env regs m r' m' ∧ OkBuf env (regs .x14).toNat regs m') ∧
        m'.getMem (taTagAt (regs .x10)) = 0#64 ∧ (env.next m').toNat ≤ (env.next m).toNat + taBudget regs m)
      TryAllocOut)
    (hres : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    (hcp : HoldsT env p L.memcpy.idx needM (CopyPreT false env)
      (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut)
    (hhe : Aborts env p L.handleError.idx needH) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) (hfit : Fits env ckBudget regs m)
    (h6 : 6 ≤ (regs .x16).toNat) (hop : OpOk m regs) (hsr : top.toNat ≤ (regs .x10).toNat) :
    ∀ k R M, OInvB env m top ret regs L.d_c48_a47cc263 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvB env m top ret regs L.d_c48_a47cc263) fun k R M hI ih => ?_
  obtain ⟨j, hj, hB, hX⟩ := hI
  have hjt : j < (regs .x12).toNat := by omega
  have hk98 : ∀ R M, j + 1 < (regs .x12).toNat → OBase env m top ret regs L.d_c48_a47cc263 (j + 1) R M →
      XB env m top (j + 1) (ck regs (j + 1)) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := fun R M hlt hB' hX' =>
    ih (k - 1) R M (by omega) ⟨j + 1, by omega, hB', hX'⟩
  have h210 := copyB hp hL hnM hcp hk hneed hA hj hk98
  have h202 := resvB hp hL hnR hres hneed hA hfit hjt h210
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -, -, -, hB1, hB2, hov⟩ := id hA
  obtain ⟨-, -, -, -, -, -, -, hx19, hM, hV⟩ := id hB
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := hstk
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  obtain ⟨t1, t2, t3⟩ : 0x10000000 ≤ (regs .x11).toNat ∧
      (regs .x11).toNat + 80 * (regs .x12).toNat ≤ (env.next m).toNat ∧ (regs .x11).toNat % 8 = 0 := by
    rcases hB1 with h | ⟨h1, h2, h3⟩
    · omega
    · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
  have e72 : (R .x19 + 72#64).toNat = (regs .x11).toNat + 80 * j + 72 := by rw [toNat_add_ofNat (by omega)]; omega
  have hT : inWindow (R .x19 + 72#64) 8 = true ∧ (R .x19 + 72#64).toNat % 8 = 0 := by
    rw [inWindow_iff, e72]; omega
  have hop6 : (M.getMem (R .x19 + 72#64)).toNat < 6 := op_keep hM hjt t2 hsr (by omega) hop e72
  have hH : ∀ op : Word, op < regs .x16 →
      inWindow (regs .x15 + op <<< 3) 8 = true ∧ (regs .x15 + op <<< 3).toNat % 8 = 0 := fun op h => by
    have h' := BitVec.lt_def.1 h
    obtain ⟨u1, u2, u3⟩ : 0x10000000 ≤ (regs .x15).toNat ∧
        (regs .x15).toNat + 8 * (regs .x16).toNat ≤ (env.next m).toNat ∧ (regs .x15).toNat % 8 = 0 := by
      rcases hB2 with h | ⟨h1, h2, h3⟩
      · omega
      · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
    have hs : (op <<< 3).toNat = 8 * op.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have e : (regs .x15 + op <<< 3).toNat = (regs .x15).toNat + 8 * op.toNat := by rw [BitVec.toNat_add, hs]; omega
    rw [inWindow_iff, e]; omega
  have hD : ∀ op : Word, op < 6#64 →
      inWindow (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + op <<< 3) 8 = true ∧
        (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + op <<< 3).toNat % 8 = 0 ∧
        7 ≤ (M.getMem (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + op <<< 3)).toNat ∧
        (M.getMem (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + op <<< 3)).toNat ≤ 92 := fun op h =>
    width_ok hdata hM.2.2.1 hW (by have := BitVec.lt_def.1 h; simpa using this)
  have hW0 : ∀ op : Word, op < 6#64 →
      ¬ (M.getMem (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + op <<< 3) <<< 3 = 0#64) := fun op h e => by
    obtain ⟨-, -, h1, h2⟩ := hD op h
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at this
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hZ := zpathB (j := j) hp hL hnT hnH hta hhe hstop hneed hA hfit hjt h202
  have hAp := apathB (j := j) hp hL hnR hres hneed hA hfit hjt
    (fun hw1 hw2 h => fillB (j := j) hp hL hlim hW hw1 hw2 h) h202
  clear hB1 hB2
  rv_introT hB
  rv_symT hp stop [138, 160, 164] with [hL] using [hal, hhe, hpb]
  · exact (hH _ hc_1).1
  · exact (hH _ hc_1).2
  · exact (hD _ hc).1
  · exact (hD _ hc).2.1
  · obtain ⟨-, -, hw1, hw2⟩ := hD _ hc_2
    exact hZ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx19, hM, v1, v2, v3, v4, v5, v6⟩ hw1 hw2 hX
  · obtain ⟨-, -, -, hw2⟩ := hD _ hc_2
    rw [BitVec.lt_def, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at hc
    simp only [BitVec.toNat_ofNat] at hc
    omega
  · exact absurd hc (hW0 _ hc_2)
  · obtain ⟨-, -, -, hw2⟩ := hD _ hc_2
    obtain ⟨x1, -, -⟩ := hX
    unfold Fits allocBudget
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h1 := ck_succ regs j
    have h2 := ck_le (j := j + 1) hjt m
    unfold Fits at hfit
    unfold ckCost at h1
    omega
  · obtain ⟨-, -, hw1, hw2⟩ := hD _ hc_2
    obtain ⟨hM7, hV7, q1, q2⟩ := keep_mid (out := fun _ => False) hlim hM ⟨v1, v2, v3, v4, v5, v6⟩ hret4_14
      (fun b hb => hb.elim) hret4_15 hret4_20 (fun a h _ => keep4_1 a h)
    have hx7 := hret4_18
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at hx7
    have hp7 := hret4_16
    have hn7 := hret4_14.1
    have hX7 : XB env m top j (ck regs j + 743) m4 := by
      have e136 := Runtime.CloneT.toNat_add_neg (t := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
      have e160 := Runtime.CloneT.toNat_add_neg (t := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
      have h19 := hret4_19
      unfold allocBudget at h19
      simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at h19
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at h19
      exact xb_keep hX (keep4_1 _ (BitVec.le_def.2 (by rw [e160, e136]; omega))) q1 (by omega)
    exact hAp _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx19, hM7, hV7⟩ hw1 hw2 rfl rfl
      ⟨by simp only [Tactic.rf]; omega, by simp only [Tactic.rf]; omega, hret4_17⟩
      (by simp only [Tactic.rf]; rw [q1, q2]; omega) hX7

/-- `keccak_shape`'s no-abort contract for the heights memory holds: at least six of them, `Placed`, in a window;
    `NEXT` kept. -/
theorem ks_anyB {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (hks : ∀ hs, HoldsT env p i need (KeccakShapeB.PreB env hs) (fun r m r' m' =>
      Spec.Layout.KeccakShape.Post hs r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)) :
    HoldsT env p i need
      (fun regs m => (KeccakShapeT.SliceWin env regs m ∧ (regs .x10).toNat + 8 * (regs .x11).toNat < 2 ^ 64) ∧
        6 ≤ (regs .x11).toNat ∧ Placed env m (regs .x10) (8 * (regs .x11).toNat))
      (fun _ m _ m' => (env.next m').toNat ≤ (env.next m).toNat + 0) := by
  intro Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨hE, hs, hst, hnx, ⟨⟨hw, hb⟩, h6, hP⟩, h16⟩, hW⟩ := hpre
  exact hks (wordsOf m (regs .x10) (regs .x11).toNat) Q ret top rest regs m
    ⟨⟨hE, hs, hst, hnx, ⟨⟨wordsOf_pre hb, hw⟩, h6, hP⟩, h16⟩, hW⟩ hstop
    fun r' m' h => hk r' m' ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.2⟩, h.2⟩

/-- **The result's first block and header give `XB` at table `0`**: `NEXT` kept by the eight stores, the length and
    capacity `5`. -/
theorem init_xb {env : Env} {m M : MachineState} {top P v0 v1 v2 : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hP2 : P.toNat + 40 = (env.next M).toNat) (hN : (env.next M).toNat ≤ (env.next m).toNat + 47) :
    XB env m top 0 (ck regs 0) ((((((((M.setMem P v0).setMem (P + 8#64) v0).setMem (P + 16#64) v0).setMem (P + 24#64)
      v1).setMem (P + 32#64) v2).setMem (top + 18446744073709551464#64) 5#64).setMem (top + 18446744073709551472#64)
      P).setMem (top + 18446744073709551480#64) 5#64) := by
  have hlay := env.layout
  have ek : ∀ k : Nat, k ≤ 32 → (P + BitVec.ofNat 64 k).toNat = P.toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have hn : ∀ {X : MachineState} {a v : Word}, a.toNat + 8 ≤ (env.next M).toNat →
      env.next (X.setMem a v) = env.next X := fun {X a v} ha =>
    Tactic.next_setMem fun e => by rw [e] at ha; omega
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 160 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e152 := es 18446744073709551464#64 152 rfl (by omega)
  have e144 := es 18446744073709551472#64 144 rfl (by omega)
  have e136 := es 18446744073709551480#64 136 rfl (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  unfold XB ck
  rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega),
    hn (by rw [ek 32 (by omega)]; omega), hn (by rw [ek 24 (by omega)]; omega), hn (by rw [ek 16 (by omega)]; omega),
    hn (by rw [ek 8 (by omega)]; omega), hn (by omega), MachineState.getMem_setMem_eq,
    MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
    MachineState.getMem_setMem_eq]
  simp only [BitVec.toNat_ofNat]
  omega

set_option rv_sym.heap true in
/-- **`column_kappas` with no abort**, with 160 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needK needA needT needR needM needH needF needP : Nat} (hnK : 160 + needK ≤ need)
    (hnA : 160 + needA ≤ need) (hnT : 160 + needT ≤ need) (hnR : 160 + needR ≤ need) (hnM : 160 + needM ≤ need)
    (hnH : 160 + needH ≤ need) (hnF : 160 + needF ≤ need) (hnP : 160 + needP ≤ need)
    (hks : ∀ hs, HoldsT env p L.keccakShape.idx needK (KeccakShapeB.PreB env hs) (fun r m r' m' =>
      Spec.Layout.KeccakShape.Post hs r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hta : HoldsT env p L.tryAllocateInInVerifier.idx needT (TryAllocPreB env)
      (fun regs m r' m' => ((TryAllocPost env regs m r' m' ∧ TryAllocSafePost env regs m r' m' ∧
        OkBuf env (regs .x14).toNat regs m') ∧ m'.getMem (taTagAt (regs .x10)) = 0#64) ∧
        (env.next m').toNat ≤ (env.next m).toNat + taBudget regs m) TryAllocOut)
    (hres : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    (hcp : HoldsT env p L.memcpy.idx needM (CopyPreT false env)
      (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut)
    (hhe : Aborts env p L.handleError.idx needH) (hpf : Aborts env p L.panicNounwindFmt.idx needF)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) : SpecB env p i need := by
  have hta' : HoldsT env p L.tryAllocateInInVerifier.idx needT (TryAllocPreB env)
      (fun regs m r' m' => (TryAllocSafePost env regs m r' m' ∧ OkBuf env (regs .x14).toNat regs m') ∧
        m'.getMem (taTagAt (regs .x10)) = 0#64 ∧ (env.next m').toNat ≤ (env.next m).toNat + taBudget regs m)
      TryAllocOut :=
    Isa.TContract.mono hta (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨⟨_, h1, h2⟩, h3⟩, h4⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, ⟨⟨h1, h2⟩, h3, h4⟩⟩, hc⟩) fun _ _ _ _ _ _ _ h => h
  have hks' := ks_anyB hks
  rv_autoT hp stop [98, 236] with [hL] using [hks', hal, hhe, hpf]
  · unfold allocBudget
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    have h16 := hret1_16
    have h12 := hpre_12
    unfold ckBudget at h12
    simp only [BitVec.toNat_ofNat]
    omega
  all_goals
    have hlay := env.layout
    rw [hpre_2] at hpre_6
    have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
    obtain ⟨hF0, hS0, hn0, hsl0, hc0⟩ := saved_ok (out := SretVecOut regs m) (ret := ret) (regs := regs) hlim hpre_5
      hpre_4
    simp only [saved] at hF0 hS0 hn0 hsl0 hc0
    have t160 := Runtime.CloneT.toNat_add_neg (t := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
    have hF2 := Tactic.frame_callF (Tactic.frame_callF hF0 hret1_14 (by rw [t160]; omega)) hret2_14
      (by rw [t160]; omega)
    have hsl2 : Slots m2 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => (keep2_1 a (BitVec.le_def.2 (by rw [t160]; omega))).trans
        (keep1_1 a (BitVec.le_def.2 (by rw [t160]; omega)))) hsl0
    have hM2 : MemOk env m top ret regs m2 := ⟨hsl2, hF2, hret2_15, hret2_20.trans (hret1_17.trans hc0)⟩
    have hge := hpre_17.next_ge
    have hn1 := hret1_14.1
    rw [hn0] at hn1
    have h18 := hret2_18
    simp only [BitVec.toNat_ofNat] at h18
    obtain ⟨hMi, hVi⟩ := init_ok (v0 := regs .x13) (v1 := regs .x14) (v2 := r1 .x10 + 6#64) hlim hM2 hge
      (by omega) (by omega) hret2_17
    have hXi := init_xb (m := m) (top := top) (regs := regs) (v0 := regs .x13) (v1 := regs .x14)
      (v2 := r1 .x10 + 6#64) hlim hM2.2.1.2.1 h18 (by
        have := hret1_16
        have h19 := hret2_19
        unfold allocBudget at h19
        simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat] at h19
        omega)
    have hA : Args env m top regs := ⟨hlim, hpre_17, hpre_16, ⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, hpre_11, ?_⟩
  · exact exit hp hL hk hlim hpre_17 hpre_16 ⟨hpre_6, hpre_7⟩ hpre_8 hpre_9 _ _ ⟨rfl, rfl⟩ hMi hVi
  · rcases hpre_10 with h | ⟨h1, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  · have hn0' : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    exact outerB hp hL hdata hnA hnT hnR hnM hnH hnP hal hta' hres hcp hhe hpb hk hstop hpre_3 hA hpre_12 hpre_13
      hpre_14 (by rw [← hpre_2]; exact hpre_15)
      ((regs .x12).toNat - 1) _ _ ⟨0, by omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [Tactic.rf]; omega,
        hMi, hVi⟩, hXi⟩
  · rcases hpre_10 with h | ⟨h1, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega

/-- `PreB` at the heap end `hE = NEXT + ckBudget`: the result's slot `Owned`, so `Placed`; `BufT` and `OpOk` read
    `NEXT` and memory only. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + ckBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨ho, hw, ha, hb1, hb2⟩, hf⟩, h6, hop, hsr⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨⟨ho, Multilinear.OwnSliceB.inWin_lower hw ho hlim hn hge, ha, hb1, hb2⟩, ?_⟩, h6, hop, hsr⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`column_kappas`' heap use**: `NEXT` at most `ckBudget` bytes higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + ckBudget regs m)
      SretVecOut :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.ColumnKappasB

/-- info: 'Rv64mc.Proof.Layout.ColumnKappasB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ColumnKappasB.total
