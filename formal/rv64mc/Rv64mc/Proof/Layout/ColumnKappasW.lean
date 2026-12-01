/-
  Rv64mc.Proof.Layout.ColumnKappasW

  `column_kappas(tables, log_memory, log_bytecode, table_log_heights)` returns `Model.columnKappasRust`: the
  functional total contract (`SpecF`) and the windowed partial one it gives (`specW`). The precondition is
  `ColumnKappasT`'s with the tables' opcodes (`ops`, read at offset 72 of each 80-byte table) and both slices apart
  from `sret`; the postcondition `ColumnKappasT`'s with the vector's length and its elements as `usize`s, the kappas
  `ColumnKappasVals.kapsOf` of the opcodes (`columnKappasRust_eq`), over the heights the caller passed
  (`ColumnKappasT.wordsOf`).

  The proof is `ColumnKappasT`'s, its parts carrying the kappas of the tables before the current one in the result
  (`ColumnKappasVals.Res`) and the current table's scratch words (`ColumnKappasVals.Rep`).

  ## Main definitions

  * `hsOf`, `kaps`, `PreF`, `PostF`, `SpecF`, `specW`, `TryAllocZ`, `FInvF`, `OInvF`

  ## Main results

  * `exitF`, `copyF`, `resvF`, `fillF`, `zpathF`, `apathF`, `table_vals`, `outerF`, `ks_val`, `total`, `ofT`
-/

import Rv64mc.Proof.Layout.ColumnKappasVals
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Layout.ColumnKappasW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocSpecT TryAllocSafePost)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Layout.ColumnKappasT
open Rv64mc.Proof.Layout.ColumnKappasVals
open Rv64mc.Gen.Verifier.Layout.ColumnKappas (Link tmpl d_c48_a47cc263_words)

/-- The heights the caller passed (`a5`, `a6`), as numbers. -/
abbrev hsOf (m : MachineState) (regs : Reg → Word) : List Nat := wordsOf m (regs .x15) (regs .x16).toNat

/-- **The kappas of the first `j` tables**: the five leading ones (`log_memory` three times, `log_bytecode`, the
    Keccak table's height plus its slot bits), then each table's height its width times. -/
abbrev kaps (m : MachineState) (regs : Reg → Word) (ops : List Nat) (j : Nat) : List Nat :=
  kapsOf (regs .x13).toNat (regs .x14).toNat ((Model.keccakShapeOf (hsOf m regs)).logSteps + 6) (hsOf m regs)
    (ops.take j)

/-- **The functional precondition**: the total one, the tables' opcodes `ops` (word `72` of each table), the
    tables and the heights apart from `sret`. -/
def PreF (env : Env) (ops : List Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ ops.length = (regs .x12).toNat ∧
    (∀ j (h : j < ops.length), (m.getMem (regs .x11 + BitVec.ofNat 64 (80 * j + 72))).toNat = ops[j]) ∧
    ((regs .x11).toNat + 80 * (regs .x12).toNat ≤ (regs .x10).toNat ∨
      (regs .x10).toNat + 24 ≤ (regs .x11).toNat) ∧
    ((regs .x15).toNat + 8 * (regs .x16).toNat ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ (regs .x15).toNat)

/-- **The functional postcondition**: `ColumnKappasT`'s, the length and the kappas as `usize`s. -/
def PostF (env : Env) (ops : List Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ vecLen m' (regs .x10) = BitVec.ofNat 64 (kaps m regs ops ops.length).length ∧
    Spec.Layout.UsizesAt m' (vecPtr m' (regs .x10)) (kaps m regs ops ops.length)

/-- **The functional total contract of `column_kappas`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ops, HoldsT env p i need (PreF env ops) (PostF env ops) SretVecOut AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ops, HoldsW env p i need (PreF env ops) (PostF env ops) SretVecOut

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun ops => (h ops).holds_abort_code

set_option rv_sym.heap true in
/-- **The return**, from instruction 236, the result holding the kappas `K`. -/
theorem exitF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {ops : List Nat}
    (hk : ∀ r' m', HoldsT.post env (PostF env ops) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + 160 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24) (hal : (regs .x10).toNat % 8 = 0) :
    ∀ R M, (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10) → MemOk env m top ret regs M →
      RV env m top M → Res M top (kaps m regs ops ops.length) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 236, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hM hV hB
  have hlay := env.layout
  have hnM := hM.2.1.2.1
  have hU := res_sret (v0 := M.getMem (top + 18446744073709551464#64))
    (v1 := M.getMem (top + 18446744073709551472#64)) (v2 := M.getMem (top + 18446744073709551480#64)) hstk hnM hV hB
    hown
  obtain ⟨hM', hn', r0, r8, r16⟩ := hdr3 (v0 := M.getMem (top + 18446744073709551464#64))
    (v1 := M.getMem (top + 18446744073709551472#64)) (v2 := M.getMem (top + 18446744073709551480#64)) (by omega)
    hown hwin hM
  have hL1 := hB.1
  have hX1 : vecLen (((M.setMem (regs .x10) (M.getMem (top + 18446744073709551464#64))).setMem (regs .x10 + 8#64)
      (M.getMem (top + 18446744073709551472#64))).setMem (regs .x10 + 16#64)
      (M.getMem (top + 18446744073709551480#64))) (regs .x10) =
      BitVec.ofNat 64 (kaps m regs ops ops.length).length := by
    rw [Runtime.VecHdrT.vecLen_eq, r16, ← hL1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hX2 : Spec.Layout.UsizesAt (((M.setMem (regs .x10) (M.getMem (top + 18446744073709551464#64))).setMem
      (regs .x10 + 8#64) (M.getMem (top + 18446744073709551472#64))).setMem (regs .x10 + 16#64)
      (M.getMem (top + 18446744073709551480#64)))
      (vecPtr (((M.setMem (regs .x10) (M.getMem (top + 18446744073709551464#64))).setMem
      (regs .x10 + 8#64) (M.getMem (top + 18446744073709551472#64))).setMem (regs .x10 + 16#64)
      (M.getMem (top + 18446744073709551480#64))) (regs .x10)) (kaps m regs ops ops.length) := by
    rw [Runtime.VecHdrT.vecPtr_eq, r8]; exact hU
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hF, hS, hc⟩ := hM'
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  have hPost := fun r => post_ok (r := r) hwin hal r0 r8 r16 v1 v2 v3 v4 (by rw [hn']; exact v5) v6
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩, -, -, hc0⟩ := hM
  have h24 := hown.2
  have := hW.heapEnd_le
  have := hW.nextAddr_ge
  have hw : ∀ k : Nat, k ≤ 16 → inWindow (regs .x10 + BitVec.ofNat 64 k) 8 = true := fun k hk => by
    have e : (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := toNat_add_ofNat (by omega)
    rw [inWindow_iff, e]; unfold InWin at hwin; omega
  have w0 : inWindow (regs .x10) 8 = true := by simpa using hw 0 (by omega)
  have w8 := hw 8 (by omega)
  have w16 := hw 16 (by omega)
  rv_introT hR
  rv_symT hp with [_hL]
  refine ⟨?_, ?_, ?_, hPost _, hX1, hX2⟩ <;> rv_closeT

set_option rv_sym.heap true in
/-- **From instruction 210**: the table's `w` words, `w` copies of its height `h`, appended (`memcpy`), then the
    next table or the return. -/
theorem copyF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 160 + needM ≤ need) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ops : List Nat}
    (hk : ∀ r' m', HoldsT.post env (PostF env ops) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) {j k : Nat}
    (hj : j + k + 1 = (regs .x12).toNat) (hlen : ops.length = (regs .x12).toNat) {w h : Nat}
    (hkr : kaps m regs ops (j + 1) = kaps m regs ops j ++ List.replicate w h)
    (hk98 : ∀ R M, j + 1 < (regs .x12).toNat → OBase env m top ret regs L.d_c48_a47cc263 (j + 1) R M →
      Res M top (kaps m regs ops (j + 1)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, CInv env m top ret regs L.d_c48_a47cc263 j R M → Res M top (kaps m regs ops j) → (R .x21).toNat = w →
      Rep M (R .x22) w (BitVec.ofNat 64 h) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hRes hw hRep
  subst hw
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
  have es' : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 160 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e144 := es' 18446744073709551472#64 144 rfl (by omega)
  have e160 := es' 18446744073709551456#64 160 rfl (by omega)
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
    obtain ⟨hM1, hV1⟩ := after_copy (v := M.getMem (top + 18446744073709551480#64) + R .x21) (n := (R .x21).toNat)
      (by omega) hM ⟨v1, v2, v3, v4, v5, v6⟩ hr (Runtime.Alloc.toNat_add_ofNat' (by omega)) hret1_14
      (fun b hb => by
        have := Runtime.VecHdrT.copyOut_in
          (P := M.getMem (top + 18446744073709551472#64) + M.getMem (top + 18446744073709551480#64) <<< 3)
          (by exact rfl) (by exact hs) (by rw [eD]; omega) hb
        rw [eD] at this; omega) hret1_15 hret1_19 keep1_1
    have h2 : m1.getMem (top + 18446744073709551472#64) = M.getMem (top + 18446744073709551472#64) :=
      keep1_1 _ (BitVec.le_def.2 (by rw [e144, e160]; omega)) fun hb => by
        have := Runtime.VecHdrT.copyOut_in
          (P := M.getMem (top + 18446744073709551472#64) + M.getMem (top + 18446744073709551480#64) <<< 3)
          (by exact rfl) (by exact hs) (by rw [eD]; omega) hb
        rw [eD, e144] at this; omega
    have hRes1 := res_copy (h := h) (v := M.getMem (top + 18446744073709551480#64) + R .x21) (by omega) hnM
      ⟨v1, v2, v3, v4, v5, v6⟩ hRes hRep s1 s2 s3 hr (fun k hk => hret1_17 k (by rw [hs]; exact hk))
      (fun b hb hb' => hret1_18 b (by rw [hs]; exact hb) (.inl (by omega))) h2
      (Runtime.Alloc.toNat_add_ofNat' (by omega))
    rw [← hkr] at hRes1
  · have hlt : j + 1 < (regs .x12).toNat := by
      have : j + 1 ≠ (regs .x12).toNat := fun h => hc (BitVec.eq_of_toNat_eq (by rw [e19, e25, h]))
      omega
    exact hk98 _ _ hlt ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, e19, hM1, hV1⟩ hRes1
  · have hn : j + 1 = ops.length := by
      have := congrArg BitVec.toNat hc; rw [e19, e25] at this; omega
    rw [hn] at hRes1
    exact exitF hp hL hk (by omega) hW h16 hown hwin hal _ _ ⟨rfl, rfl⟩ hM1 hV1 hRes1

set_option rv_sym.heap true in
/-- **From instruction 202** to 210: the result reserved for the table's `w` words, its kappas and the scratch
    words kept. -/
theorem resvF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 160 + needR ≤ need)
    (hres : ReserveSpecT env 8 8 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) {j : Nat} {K : List Nat}
    {w : Nat} {hv : Word}
    (hk : ∀ R M, CInv env m top ret regs L.d_c48_a47cc263 j R M → Res M top K → (R .x21).toNat = w →
      Rep M (R .x22) w hv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OBase env m top ret regs L.d_c48_a47cc263 j R M → 7 ≤ (R .x21).toNat → (R .x21).toNat ≤ 92 →
      Src env (R .x22) (R .x21).toNat M →
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ≤
        (R .x22).toNat →
      Res M top K → (R .x21).toNat = w → Rep M (R .x22) w hv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hw1 hw2 hS hsep hRes hw hRep
  subst hw
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, hown, hwin, hal, hB1, hB2, hov⟩ := hA
  obtain ⟨-, -, -, -, -, -, -, -, hM, hV⟩ := id hI
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  have hnM := hM.2.1.2.1
  have hS' := hS
  obtain ⟨s1, s2, s3⟩ := hS'
  rv_introT hI
  rv_symT hp stop [210] with [hL] using [hres]
  · rw [cap_at, ptr_at]; exact .inr (by unfold Env.Live; omega)
  · change (M.getMem (rvCapAt (top + 18446744073709551464#64))).toNat * 8 < 2 ^ 63
    rw [cap_at]; exact v2
  · rw [cap_at, ptr_at]; exact .inr ⟨v3, by unfold Env.Live; omega, v6⟩
  · change (M.getMem (rvCapAt (top + 18446744073709551464#64))).toNat * 8 < 2 ^ 63
    rw [cap_at]; exact v2
  obtain ⟨hM1, hV1, hS1, hr1, hs1⟩ := after_resv (by omega) hM ⟨v1, v2, v3, v4, v5, v6⟩ hS hsep hret1_14
    (fun b hb => hb) hret1_15 hret1_25 keep1_1 hret1_16 hret1_17 hret1_18 hret1_22 hret1_23 hret1_24
  have e152 := es (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
  have e144 := es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have hRep1 := rep_frame hRep s2 hret1_14 hnM fun a ha => by
    rcases ha with h | h
    · rw [h]; change env.heapEnd.toNat ≤ (rvCapAt (top + 18446744073709551464#64)).toNat
      rw [cap_at, e152]; omega
    · rw [h]; change env.heapEnd.toNat ≤ (rvPtrAt (top + 18446744073709551464#64)).toNat
      rw [ptr_at, e144]; omega
  have l1 := hret1_16
  rw [len_at, len_at] at l1
  have hRes1 : Res m1 top K := by
    by_cases hr : (R .x21).toNat ≤ (vecCap M (top + 18446744073709551464#64)).toNat -
        (vecLen M (top + 18446744073709551464#64)).toNat
    · obtain ⟨c1, c2⟩ := hret1_17 hr
      rw [vptr_at, vptr_at] at c2
      refine res_frame ⟨v1, v2, v3, v4, v5, v6⟩ hRes hret1_14 hnM (fun a ha => ?_) c2 l1
      rcases ha with h | h
      · rw [h]; change env.heapEnd.toNat ≤ (rvCapAt (top + 18446744073709551464#64)).toNat
        rw [cap_at, e152]; omega
      · rw [h]; change env.heapEnd.toNat ≤ (rvPtrAt (top + 18446744073709551464#64)).toNat
        rw [ptr_at, e144]; omega
    · have hG := hret1_18 hr
      rw [vcap_at, len_at] at hr
      exact res_grown ⟨v1, v2, v3, v4, v5, v6⟩ hRes hG (by rw [len_at]; omega) hV1 l1
  exact hk _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hI_8, hM1, hV1⟩, hw1, hw2, hS1, hr1, hs1⟩ hRes1 rfl hRep1

/-- The fill loop's head with the kappas `K` kept, the height `hv` in `x24`, and its copies before `x11`. -/
def FInvF (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (D : DataRef) (j : Nat) (w Pt : Word)
    (K : List Nat) (hv : Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  FInv env m top ret regs D j w Pt k R M ∧ Res M top K ∧ R .x24 = hv ∧
    ∀ i, (R .x11).toNat = Pt.toNat + 8 * i → Rep M Pt i hv

set_option rv_sym.heap true in
/-- **The fill loop**, the scratch's `w` words all `hv`, from its head to instruction 202. -/
theorem fillF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {j : Nat} {w Pt : Word} {K : List Nat} {hv : Word}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat)
    (hW : Windows env top m) (hw1 : 7 ≤ w.toNat) (hw2 : w.toNat ≤ 92)
    (h202 : ∀ R M, OBase env m top ret regs L.d_c48_a47cc263 j R M → 7 ≤ (R .x21).toNat → (R .x21).toNat ≤ 92 →
      Src env (R .x22) (R .x21).toNat M →
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ≤
        (R .x22).toNat →
      Res M top K → (R .x21).toNat = w.toNat → Rep M (R .x22) w.toNat hv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, FInvF env m top ret regs L.d_c48_a47cc263 j w Pt K hv k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (FInvF env m top ret regs L.d_c48_a47cc263 j w Pt K hv) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨⟨-, -, -, -, -, -, -, hx19, hM, hV⟩, hx21, hx22, hx10, hS, hsep, hx12, i, hi, hx11⟩, hRes, hx24, hRep⟩ :=
    id hI
  have hRep0 := hRep i hx11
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
  have hRes1 := res_store (a := R .x11) (v := R .x24) hlim hV hRes (by omega) (by omega)
  have hRep1 := rep_store (v := hv) (a := R .x11) hRep0 hx11 (by have := (env.next M).isLt; omega)
  subst hx24
  clear hRes hRep hRep0
  rv_introT hI
  rv_symT hp stop [192, 202] with [_hL]
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e11]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx19, hM1, hV1⟩, rfl, rfl, hx10,
      ⟨s1, by rw [hn1]; omega, s3⟩, by rw [g1, g2]; exact hsep, hx12, i + 1, by omega, e11⟩, hRes1, rfl,
      fun i' hi' => ?_⟩
    have : i' = i + 1 := by simp only [Tactic.rf] at hi'; omega
    subst this
    exact hRep1
  · have he := congrArg BitVec.toNat hc
    rw [e11] at he
    obtain ⟨hM2, hV2, hn2, g3, g4⟩ := heap_store (a := R .x11 + 8#64) (v := R .x24) hlim hM1 hV1 (by omega)
      (by rw [hn1]; omega)
    have hRes2 := res_store (a := R .x11 + 8#64) (v := R .x24) hlim hV1 hRes1 (by rw [g1, g2]; omega) (by omega)
    have hRep2 := rep_store (v := R .x24) (a := R .x11 + 8#64) hRep1 e11 (by have := (env.next M).isLt; omega)
    have ew : (w + R .x10).toNat = w.toNat := by rw [BitVec.toNat_add, hx10]; omega
    have hiw : i + 1 + 1 = w.toNat := by omega
    rw [hiw] at hRep2
    exact h202 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx19, hM2, hV2⟩ (by simp only [Tactic.rf]; omega)
      (by simp only [Tactic.rf]; omega) ⟨s1, by simp only [Tactic.rf]; rw [ew, hn2, hn1]; omega, s3⟩
      (by simp only [Tactic.rf]; rw [g3, g4, g1, g2]; exact hsep) hRes2 (by simp only [Tactic.rf]; exact ew)
      hRep2

/-- `try_allocate_in`'s total contract with its partial one: the zeroed block's bytes. -/
abbrev TryAllocZ (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need
    (fun regs m => (TryAllocPre env regs m ∧ Runtime.TryAllocateInT.SretWin env regs m) ∧ TryAllocPre env regs m)
    (fun regs m r' m' =>
      (TryAllocSafePost env regs m r' m' ∧ Runtime.TryAllocateInT.OkBuf env (regs .x14).toNat regs m') ∧
      TryAllocPost env regs m r' m') TryAllocOut AbortStop

set_option rv_sym.heap true in
/-- **`vec![0; w]`**, from instruction 138: `try_allocate_in`'s zeroed block, `w` zero words, to instruction 202. -/
theorem zpathF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needT needH : Nat} (hnT : 160 + needT ≤ need) (hnH : 160 + needH ≤ need)
    (hta : TryAllocZ env p L.tryAllocateInInVerifier.idx needT) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {j : Nat}
    {K : List Nat} {w : Nat}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs)
    (h202 : ∀ R M, OBase env m top ret regs L.d_c48_a47cc263 j R M → 7 ≤ (R .x21).toNat → (R .x21).toNat ≤ 92 →
      Src env (R .x22) (R .x21).toNat M →
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ≤
        (R .x22).toNat →
      Res M top K → (R .x21).toNat = w → Rep M (R .x22) w 0#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OBase env m top ret regs L.d_c48_a47cc263 j R M → 7 ≤ (R .x21).toNat → (R .x21).toNat ≤ 92 →
      Res M top K → (R .x21).toNat = w →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hB hw1 hw2 hRes hw
  subst hw
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, hown, hwin, hal, hB1, hB2, hov⟩ := hA
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := hstk
  obtain ⟨-, -, -, -, -, -, -, hx19, hM, hV⟩ := id hB
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  have hnm := hM.2.1.1
  have hnM := hM.2.1.2.1
  have hge := hW.next_ge
  have e128 := Runtime.CloneT.toNat_add_neg (t := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  rv_introT hB
  rv_symT hp stop [202] with [hL] using [hta, hhe]
  obtain ⟨hM3, hV3, q1, q2⟩ := keep_mid hlim hM ⟨v1, v2, v3, v4, v5, v6⟩ hret1_14 (fun b hb => by
      change InRange (top + 18446744073709551488#64) tryAllocBytes b at hb
      unfold InRange tryAllocBytes at hb; rw [e128] at hb; omega) hret1_15 hret1_19 keep1_1
  have e136 := es (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have e144 := es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have e160 := es (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
  have k136 := keep1_1 (top + 18446744073709551480#64) (BitVec.le_def.2 (by rw [e136, e160]; omega)) fun hb => by
    change InRange (top + 18446744073709551488#64) tryAllocBytes _ at hb
    unfold InRange tryAllocBytes at hb; rw [e128, e136] at hb; omega
  have k144 := keep1_1 (top + 18446744073709551472#64) (BitVec.le_def.2 (by rw [e144, e160]; omega)) fun hb => by
    change InRange (top + 18446744073709551488#64) tryAllocBytes _ at hb
    unfold InRange tryAllocBytes at hb; rw [e128, e144] at hb; omega
  have hRes1 := res_frame ⟨v1, v2, v3, v4, v5, v6⟩ hRes hret1_14 hnM (fun b hb => by
      change InRange (top + 18446744073709551488#64) tryAllocBytes b at hb
      unfold InRange tryAllocBytes at hb; rw [e128] at hb; omega) k144 k136
  obtain ⟨-, hok⟩ := hret1_16 hc
  obtain ⟨-, hz⟩ := hret1_18 hc
  have tp : taPtrAt (top + 18446744073709551488#64) = top + 18446744073709551504#64 := by
    unfold taPtrAt; rw [BitVec.add_assoc]; rfl
  rw [tp, show (8#64 : Word).toNat = 8 from rfl] at hok hz
  rcases hok with ⟨h0, -⟩ | ⟨-, -, hfr, h8⟩
  · omega
  · have hz' := ((hz.resolve_left fun h => by omega).2.2.2) (by decide)
    have hRep : Rep m1 (m1.getMem (top + 18446744073709551504#64)) (R .x21).toNat 0#64 := fun j hj => by
      unfold Env.Fresh at hfr
      have hb := (env.next m1).isLt
      have e := elem_toNat (P := m1.getMem (top + 18446744073709551504#64)) hj (by omega)
      refine getMem_zero (by rw [e]; omega) fun k hk => ?_
      rw [show m1.getMem (top + 18446744073709551504#64) + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 k =
          m1.getMem (top + 18446744073709551504#64) + BitVec.ofNat 64 (8 * j + k) from
        BitVec.eq_of_toNat_eq (by
          rw [toNat_add_ofNat (by rw [e]; omega), e, toNat_add_ofNat (by omega)]; omega)]
      exact hz' _ (by omega)
    unfold Env.Fresh at hfr
    exact h202 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx19, hM3, hV3⟩ hw1 hw2
      ⟨by simp only [Tactic.rf]; omega, by simp only [Tactic.rf]; omega, h8⟩
      (by simp only [Tactic.rf]; rw [q1, q2]; omega) hRes1 rfl hRep

/-- **A store between the result's header and the slots keeps `Res`.** -/
theorem res_mid {env : Env} {m M : MachineState} {top a v : Word} {L : List Nat}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hV : RV env m top M) (hB : Res M top L) (ha1 : top.toNat - 128 ≤ a.toNat) (ha2 : a.toNat + 8 ≤ top.toNat - 104) :
    Res (M.setMem a v) top L := by
  have hlay := env.layout
  have e136 := es (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have e144 := es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  exact res_keep hV hB (MachineState.getMem_setMem_ne (ne _ _ (by omega)))
    (MachineState.getMem_setMem_ne (ne _ _ (by omega))) fun b _ hb => MachineState.getMem_setMem_ne (ne _ _ (by omega))

/-- **The scratch header's three stores and its `reserve` keep `Res`.** -/
theorem res_scratch {env : Env} {m M M9 : MachineState} {top v0 v1 v2 : Word} {L : List Nat} {out : Word → Prop}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hV : RV env m top M) (hB : Res M top L)
    (hF : env.Frame (top + 18446744073709551456#64) out
      (((M.setMem (top + 18446744073709551488#64) v0).setMem (top + 18446744073709551496#64) v1).setMem
        (top + 18446744073709551504#64) v2) M9)
    (hout : ∀ b, out b → b = rvCapAt (top + 18446744073709551488#64) ∨ b = rvPtrAt (top + 18446744073709551488#64))
    (hkeep : ∀ a, top + 18446744073709551456#64 ≤ a → ¬ out a →
      M9.getMem a = (((M.setMem (top + 18446744073709551488#64) v0).setMem (top + 18446744073709551496#64) v1).setMem
        (top + 18446744073709551504#64) v2).getMem a) :
    Res M9 top L := by
  have hlay := env.layout
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 160 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e128 := es 18446744073709551488#64 128 rfl (by omega)
  have e120 := es 18446744073709551496#64 120 rfl (by omega)
  have e112 := es 18446744073709551504#64 112 rfl (by omega)
  have e136 := es 18446744073709551480#64 136 rfl (by omega)
  have e144 := es 18446744073709551472#64 144 rfl (by omega)
  have e160 := es 18446744073709551456#64 160 rfl (by omega)
  have hout' : ∀ b, out b → top.toNat - 128 ≤ b.toNat ∧ b.toNat < top.toNat - 112 := fun b hb => by
    rcases hout b hb with h | h
    · rw [h, tcap_at]; omega
    · rw [h, tptr_at]; omega
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have g : ∀ a : Word, (a.toNat < top.toNat - 128 ∨ top.toNat - 104 ≤ a.toNat) →
      (((M.setMem (top + 18446744073709551488#64) v0).setMem (top + 18446744073709551496#64) v1).setMem
        (top + 18446744073709551504#64) v2).getMem a = M.getMem a := fun a ha => by
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega))]
  have hn3 : env.next (((M.setMem (top + 18446744073709551488#64) v0).setMem (top + 18446744073709551496#64)
      v1).setMem (top + 18446744073709551504#64) v2) = env.next M := by
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
  have hfh := frame_heap hF (by rw [hn3]; exact hnM) fun b hb => by have := hout' b hb; omega
  refine res_keep hV hB ?_ ?_ fun a _ ha => ?_
  · rw [hkeep _ (BitVec.le_def.2 (by rw [e144, e160]; omega)) fun h => by have := hout' _ h; omega, g _ (by omega)]
  · rw [hkeep _ (BitVec.le_def.2 (by rw [e136, e160]; omega)) fun h => by have := hout' _ h; omega, g _ (by omega)]
  · rw [hfh a (by rw [hn3]; exact ha), g _ (by omega)]

-- `ColumnKappasT.apath`'s run with the kappas carried through the scratch's stores and `reserve` exceeds the
-- default budget for one declaration.
set_option maxHeartbeats 300000 in
set_option rv_sym.heap true in
/-- **`vec![h; w]`**, from instruction 164, `alloc`'s block at `x20`: the scratch header stored and `reserve`d, to
    the fill loop's head, the kappas kept. -/
theorem apathF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 160 + needR ≤ need) (hres : ReserveSpecT env 8 8 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {j : Nat}
    {K : List Nat} {hv : Word} {w : Nat}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs)
    (hfill : ∀ {w' Pt : Word}, 7 ≤ w'.toNat → w'.toNat ≤ 92 →
      (∀ R M, OBase env m top ret regs L.d_c48_a47cc263 j R M → 7 ≤ (R .x21).toNat → (R .x21).toNat ≤ 92 →
        Src env (R .x22) (R .x21).toNat M →
        (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ≤
          (R .x22).toNat →
        Res M top K → (R .x21).toNat = w'.toNat → Rep M (R .x22) w'.toNat hv →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩) →
      ∀ k R M, FInvF env m top ret regs L.d_c48_a47cc263 j w' Pt K hv k R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩)
    (h202 : ∀ R M, OBase env m top ret regs L.d_c48_a47cc263 j R M → 7 ≤ (R .x21).toNat → (R .x21).toNat ≤ 92 →
      Src env (R .x22) (R .x21).toNat M →
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ≤
        (R .x22).toNat →
      Res M top K → (R .x21).toNat = w → Rep M (R .x22) w hv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OBase env m top ret regs L.d_c48_a47cc263 j R M → 7 ≤ (R .x21).toNat → (R .x21).toNat ≤ 92 →
      R .x10 = R .x21 → R .x23 = R .x21 <<< 3 → Src env (R .x20) (R .x21).toNat M →
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ≤
        (R .x20).toNat →
      Res M top K → R .x24 = hv → (R .x21).toNat = w →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hB hw1 hw2 h10 h23 hS hsep hRes0 h24 hw
  subst hw
  have hRes : True → Res M top K := fun _ => hRes0
  clear hRes0
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, hown, hwin, hal, hB1, hB2, hov⟩ := hA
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
  have e136 := es 18446744073709551480#64 136 rfl (by omega)
  have e160 := es 18446744073709551456#64 160 rfl (by omega)
  have hnM := hM.2.1.2.1
  rv_introT hB
  rv_symT hp stop [192] with [hL] using [hres]
  · exact tq.1
  · exact tq.2.1
  · exact tq.2.2.1
  · exact tq.2.1
  obtain ⟨-, -, -, tq4, tq5, tq6, tq7⟩ := tq
  unfold tmp3 at tq4 tq5 tq6 tq7
  obtain ⟨a1, b1, n1, c1, d1⟩ := mid_store (a := top + 18446744073709551488#64) (v := R .x10) hlim hM hV
    (by omega) (by omega)
  obtain ⟨a2, b2, n2, c2, d2⟩ := mid_store (a := top + 18446744073709551496#64) (v := R .x20) hlim a1 b1
    (by omega) (by omega)
  obtain ⟨a3, b3, n3, c3, d3⟩ := mid_store (a := top + 18446744073709551504#64) (v := 0#64) hlim a2 b2
    (by omega) (by omega)
  obtain ⟨hM9, hV9, q3, q4⟩ := keep_mid hlim a3 b3 hret1_14 (fun b hb => by
      have hb' : b = rvCapAt (top + 18446744073709551488#64) ∨ b = rvPtrAt (top + 18446744073709551488#64) := hb
      rcases hb' with h | h
      · rw [h, tcap_at]; omega
      · rw [h, tptr_at]; omega) hret1_15 hret1_25 keep1_1
  have r9 := res_scratch hlim hnM hV (hRes trivial) hret1_14 (fun b hb => hb) keep1_1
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
    ?_, ?_, ?_, ?_, 0, by omega, ?_⟩, r9, h24, fun i' hi' => ?_⟩ <;> simp only [Tactic.rf]
  · rw [l9]; rfl
  · rw [p9]; refine ⟨s1, ?_, s3⟩
    rw [tq7] at hn9; rw [← h10]; omega
  · rw [p9, q3, q4, c3, c2, c1, d3, d2, d1]; exact hsep
  · simp only [l9, p9, h23, hz, BitVec.add_zero]; exact e12
  · simp only [l9, p9, hz, BitVec.add_zero]; omega
  · intro j' hj'
    simp only [Tactic.rf, l9, hz, BitVec.add_zero] at hi'
    omega

/-- The outer loop's head (instruction 98) with `k + 1` tables left: the kappas of the tables before in the
    result. -/
def OInvF (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (D : DataRef) (ops : List Nat)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ j, j + k + 1 = (regs .x12).toNat ∧ OBase env m top ret regs D j R M ∧ Res M top (kaps m regs ops j)

/-- **Table `j`'s values read at the outer loop's head**: its opcode, its height (below the heights' length) and
    its width (below `6`), and the kappas one table on. -/
theorem table_vals {env : Env} {m M : MachineState} {top ret : Word} {regs R : Reg → Word} {D : DataRef}
    {ops : List Nat} {j : Nat} (hdata : DataRef.InData env [(D, d_c48_a47cc263_words)])
    (hB : OBase env m top ret regs D j R M) (hA : Args env m top regs) (hpre : PreF env ops regs m)
    (hj : j < (regs .x12).toNat) :
    ∃ hjo : j < ops.length, (M.getMem (R .x19 + 72#64)).toNat = ops[j] ∧
      (ops[j] < (regs .x16).toNat →
        (M.getMem (regs .x15 + M.getMem (R .x19 + 72#64) <<< 3)).toNat = (hsOf m regs).getD ops[j] 0) ∧
      (ops[j] < 6 → (M.getMem (D.hi + D.lo + M.getMem (R .x19 + 72#64) <<< 3)).toNat =
        Model.tableWidthsRust.getD ops[j] 0) ∧
      kaps m regs ops (j + 1) = kaps m regs ops j ++
        List.replicate (Model.tableWidthsRust.getD ops[j] 0) ((hsOf m regs).getD ops[j] 0) := by
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, hown, hwin, hal8, hB1, hB2, hov⟩ := hA
  obtain ⟨-, hlen, hops, hsep1, hsep2⟩ := hpre
  obtain ⟨-, -, -, -, -, -, -, hx19, hM, -⟩ := hB
  have hjo : j < ops.length := by omega
  have hop : (M.getMem (R .x19 + 72#64)).toNat = ops[j] := by
    obtain ⟨t1, t2, t3⟩ : 0x10000000 ≤ (regs .x11).toNat ∧
        (regs .x11).toNat + 80 * (regs .x12).toNat ≤ (env.next m).toNat ∧ (regs .x11).toNat % 8 = 0 := by
      rcases hB1 with h | ⟨h1, h2, h3⟩
      · omega
      · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
    have ea : R .x19 + 72#64 = regs .x11 + BitVec.ofNat 64 (80 * j + 72) := BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega)
    rw [ea, entry_keep hM (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact hops j hjo
  refine ⟨hjo, hop, fun hlt => ?_, fun h6 => ?_, kapsOf_take_succ _ _ _ _ _ hjo⟩
  · obtain ⟨u1, u2, u3⟩ : 0x10000000 ≤ (regs .x15).toNat ∧
        (regs .x15).toNat + 8 * (regs .x16).toNat ≤ (env.next m).toNat ∧ (regs .x15).toNat % 8 = 0 := by
      rcases hB2 with h | ⟨h1, h2, h3⟩
      · omega
      · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
    have hs : (M.getMem (R .x19 + 72#64) <<< 3).toNat = 8 * ops[j] := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hop]; omega
    have ea : regs .x15 + M.getMem (R .x19 + 72#64) <<< 3 = regs .x15 + BitVec.ofNat 64 (8 * ops[j]) :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, hs, toNat_add_ofNat (by omega)]; omega)
    rw [ea, entry_keep hM (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    simp only [hsOf, wordsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some]
  · rw [width_val hdata hM.2.2.1 (by omega), hop, BitVec.toNat_ofNat]
    have : Model.tableWidthsRust.getD ops[j] 0 ≤ 92 := by
      rcases (by omega : ops[j] = 0 ∨ ops[j] = 1 ∨ ops[j] = 2 ∨ ops[j] = 3 ∨ ops[j] = 4 ∨ ops[j] = 5) with
        h | h | h | h | h | h <;> rw [h] <;> decide
    omega

set_option rv_sym.heap true in
/-- **The outer loop**, one table a pass, from its head to the return. -/
theorem outerF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needA needT needR needM needH needP : Nat}
    (hnA : 160 + needA ≤ need) (hnT : 160 + needT ≤ need) (hnR : 160 + needR ≤ need) (hnM : 160 + needM ≤ need)
    (hnH : 160 + needH ≤ need) (hnP : 160 + needP ≤ need)
    (hal : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hta : TryAllocZ env p L.tryAllocateInInVerifier.idx needT)
    (hres : ReserveSpecT env 8 8 p L.reserve.idx needR) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ops : List Nat}
    (hk : ∀ r' m', HoldsT.post env (PostF env ops) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) (hpre : PreF env ops regs m) :
    ∀ k R M, OInvF env m top ret regs L.d_c48_a47cc263 ops k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvF env m top ret regs L.d_c48_a47cc263 ops) fun k R M hI ih => ?_
  obtain ⟨j, hj, hB, hRes⟩ := hI
  have hlen := hpre.2.1
  have hk98 : ∀ R M, j + 1 < (regs .x12).toNat → OBase env m top ret regs L.d_c48_a47cc263 (j + 1) R M →
      Res M top (kaps m regs ops (j + 1)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := fun R M hlt hB' hR' =>
    ih (k - 1) R M (by omega) ⟨j + 1, by omega, hB', hR'⟩
  obtain ⟨hjo, hop, hhv, hwv, hkr⟩ := table_vals hdata hB hA hpre (by omega)
  have h210 := copyF hp hL hnM hcp hk hneed hA hj hlen hkr hk98
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, hown, hwin, hal8, hB1, hB2, hov⟩ := id hA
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
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 160 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e128 := es 18446744073709551488#64 128 rfl (by omega)
  have e120 := es 18446744073709551496#64 120 rfl (by omega)
  have e112 := es 18446744073709551504#64 112 rfl (by omega)
  have e136 := es 18446744073709551480#64 136 rfl (by omega)
  have e144 := es 18446744073709551472#64 144 rfl (by omega)
  have e160 := es 18446744073709551456#64 160 rfl (by omega)
  have hRes' : True → Res M top (kaps m regs ops j) := fun _ => hRes
  clear hRes
  rv_introT hB
  rv_symT hp stop [138, 160, 164] with [hL] using [hal, hhe, hpb]
  · exact (hH _ hc_1).1
  · exact (hH _ hc_1).2
  · exact (hD _ hc).1
  · exact (hD _ hc).2.1
  · obtain ⟨-, -, hw1, hw2⟩ := hD _ hc_2
    have h6 : ops[j] < 6 := by have := BitVec.lt_def.1 hc_2; simp only [BitVec.toNat_ofNat] at this; omega
    have hlt : ops[j] < (regs .x16).toNat := by have := BitVec.lt_def.1 hc_1; omega
    have hh0 : (hsOf m regs).getD ops[j] 0 = 0 := by rw [← hhv hlt, hc]; rfl
    have h202 := resvF (K := kaps m regs ops j) (w := Model.tableWidthsRust.getD ops[j] 0) (hv := 0#64) hp hL hnR
      hres hstop hneed hA fun R M hI hR hw hRep => h210 R M hI hR hw (by rw [hh0]; exact hRep)
    exact zpathF (j := j) hp hL hnT hnH hta hhe hstop hneed hA h202 _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx19, hM, v1, v2, v3, v4, v5, v6⟩ hw1 hw2 (hRes' trivial) (hwv h6)
  · exact absurd hc (hW0 _ hc_2)
  · obtain ⟨-, -, hw1, hw2⟩ := hD _ hc_2
    have h6 : ops[j] < 6 := by have := BitVec.lt_def.1 hc_2; simp only [BitVec.toNat_ofNat] at this; omega
    have hlt : ops[j] < (regs .x16).toNat := by have := BitVec.lt_def.1 hc_1; omega
    have h24 : M.getMem (regs .x15 + M.getMem (R .x19 + 72#64) <<< 3) =
        BitVec.ofNat 64 ((hsOf m regs).getD ops[j] 0) := by
      rw [← hhv hlt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    obtain ⟨hM7, hV7, q1, q2⟩ := keep_mid (out := fun _ => False) hlim hM ⟨v1, v2, v3, v4, v5, v6⟩ hret4_14
      (fun b hb => hb.elim) hret4_15 hret4_19 (fun a h _ => keep4_1 a h)
    have hRes7 := res_frame ⟨v1, v2, v3, v4, v5, v6⟩ (hRes' trivial) hret4_14 hnM (fun b hb => hb.elim)
      (keep4_1 _ (BitVec.le_def.2 (by rw [e144, e160]; omega)))
      (keep4_1 _ (BitVec.le_def.2 (by rw [e136, e160]; omega)))
    have hx7 := hret4_18
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at hx7
    have hp7 := hret4_16
    have hn7 := hret4_14.1
    have h202 := resvF (K := kaps m regs ops j) (w := Model.tableWidthsRust.getD ops[j] 0)
      (hv := BitVec.ofNat 64 ((hsOf m regs).getD ops[j] 0)) hp hL hnR hres hstop hneed hA h210
    exact apathF (j := j) hp hL hnR hres hstop hneed hA (fun hw1 hw2 h => fillF hp hL hlim hW hw1 hw2 h) h202 _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx19, hM7, hV7⟩ hw1 hw2 rfl rfl
      ⟨by simp only [Tactic.rf]; omega, by simp only [Tactic.rf]; omega, hret4_17⟩
      (by simp only [Tactic.rf]; rw [q1, q2]; omega) hRes7 h24 (hwv h6)

/-- `keccak_shape`'s total contract for the heights memory holds: its result, the Keccak table's height. -/
theorem ks_val {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hks : KeccakShapeT.specT env p i need) :
    HoldsT env p i need
      (fun regs m => KeccakShapeT.SliceWin env regs m ∧ (regs .x10).toNat + 8 * (regs .x11).toNat < 2 ^ 64)
      (fun regs m r' _ => r' .x10 =
        BitVec.ofNat 64 (Model.keccakShapeOf (wordsOf m (regs .x10) (regs .x11).toNat)).logSteps)
      (Stop := AbortStop) := by
  intro Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨hE, hs, hst, hnx, ⟨hw, hb⟩, h16⟩, hW⟩ := hpre
  exact hks (wordsOf m (regs .x10) (regs .x11).toNat) Q ret top rest regs m
    ⟨⟨hE, hs, hst, hnx, ⟨wordsOf_pre hb, hw⟩, h16⟩, hW⟩ hstop
    fun r' m' h => hk r' m' ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩, h.2⟩

theorem wordsOf_keep {X X' : MachineState} {a : Word} {n : Nat}
    (h : ∀ k, k < n → X'.getMem (a + BitVec.ofNat 64 (8 * k)) = X.getMem (a + BitVec.ofNat 64 (8 * k))) :
    wordsOf X' a n = wordsOf X a n := by
  unfold wordsOf
  exact List.map_congr_left fun k hk => by rw [h k (List.mem_range.1 hk)]

set_option rv_sym.heap true in
/-- **`column_kappas` returns `Model.columnKappasRust`** of the tables (`columnKappasRust_eq`), with 160 bytes of
    stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needK needA needT needR needM needH needF needP : Nat} (hnK : 160 + needK ≤ need)
    (hnA : 160 + needA ≤ need) (hnT : 160 + needT ≤ need) (hnR : 160 + needR ≤ need) (hnM : 160 + needM ≤ need)
    (hnH : 160 + needH ≤ need) (hnF : 160 + needF ≤ need) (hnP : 160 + needP ≤ need)
    (hks : KeccakShapeT.specT env p L.keccakShape.idx needK) (hal : AllocSpecT env p L.alloc.idx needA)
    (hta : TryAllocZ env p L.tryAllocateInInVerifier.idx needT)
    (hres : ReserveSpecT env 8 8 p L.reserve.idx needR) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) (hpf : Aborts env p L.panicNounwindFmt.idx needF)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) : SpecF env p i need := by
  intro ops
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hks' := ks_val hks
  rv_autoT hp stop [98, 236] with [hL] using [hks', hal', hhe, hpf]
  all_goals
    have hlay := env.layout
    rw [hpre_2] at hpre_6
    have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
    obtain ⟨hF0, hS0, hn0, hsl0, hc0⟩ := saved_ok (out := SretVecOut regs m) (ret := ret) (regs := regs) hlim hpre_5
      hpre_4
    have hFs := (saved_ok (out := fun _ => False) (ret := ret) (regs := regs) hlim hpre_5 hpre_4).1
    have hws : wordsOf (saved m top ret regs) (regs .x15) (regs .x16).toNat = hsOf m regs := by
      refine wordsOf_keep fun k hk => hFs.getMem_below_next hpre_5 ?_ id
      rcases hpre_11 with h | ⟨h1, h2, -⟩
      · omega
      · unfold Env.Live at h2; rw [toNat_add_ofNat (by omega)]; omega
    simp only [saved] at hF0 hS0 hn0 hsl0 hc0 hws
    have hr1 := hret1_16
    rw [hws] at hret1_16
    have t160 := Runtime.CloneT.toNat_add_neg (t := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
    have hF2 := Tactic.frame_callF (Tactic.frame_callF hF0 hret1_14 (by rw [t160]; omega)) hret2_14
      (by rw [t160]; omega)
    have hsl2 : Slots m2 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => (keep2_1 a (BitVec.le_def.2 (by rw [t160]; omega))).trans
        (keep1_1 a (BitVec.le_def.2 (by rw [t160]; omega)))) hsl0
    have hM2 : MemOk env m top ret regs m2 := ⟨hsl2, hF2, hret2_15, hret2_19.trans (hret1_17.trans hc0)⟩
    have hge := hpre_17.next_ge
    have hn1 := hret1_14.1
    rw [hn0] at hn1
    obtain ⟨hMi, hVi⟩ := init_ok (v0 := regs .x13) (v1 := regs .x14) (v2 := r1 .x10 + 6#64) hlim hM2 hge
      (by omega) (by have := hret2_18; simp only [BitVec.toNat_ofNat] at this; omega) hret2_17
    have hRi := res_init (env := env) (M := m2) (top := top) (P := r2 .x10) (v0 := regs .x13) (v1 := regs .x14)
      (v2 := r1 .x10 + 6#64) (lm := (regs .x13).toNat) (lb := (regs .x14).toNat)
      (ks := (Model.keccakShapeOf (hsOf m regs)).logSteps + 6)
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
      (by rw [hret1_16, BitVec.ofNat_add]) hlim
      (by have := hret2_18; have := hret2_14.2.1; simp only [BitVec.toNat_ofNat] at *; omega)
    rw [hr1] at hMi hVi hRi
    have hA : Args env m top regs := ⟨hlim, hpre_17, hpre_16, ⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, hpre_11, ?_⟩
  · have h0 : ops.length = 0 := by rw [hpre_12, hc]; rfl
    have hK : kaps m regs ops ops.length = [(regs .x13).toNat, (regs .x13).toNat, (regs .x13).toNat,
        (regs .x14).toNat, (Model.keccakShapeOf (hsOf m regs)).logSteps + 6] := by
      simp only [kaps, h0, List.take_zero]; rfl
    exact exitF hp hL hk hlim hpre_17 hpre_16 ⟨hpre_6, hpre_7⟩ hpre_8 hpre_9 _ _ ⟨rfl, rfl⟩ hMi hVi
      (by rw [hK]; exact hRi)
  · rcases hpre_10 with h | ⟨h1, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  · have hn0' : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    exact outerF hp hL hdata hnA hnT hnR hnM hnH hnP hal' hta hres hcp hhe hpb hk hstop hpre_3 hA
      ⟨⟨⟨by rw [hpre_2]; exact hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, hpre_11⟩, hpre_12, hpre_13, hpre_14, hpre_15⟩
      ((regs .x12).toNat - 1) _ _ ⟨0, by omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [Tactic.rf]; omega,
        hMi, hVi⟩, by simp only [kaps, List.take_zero]; exact hRi⟩
  · rcases hpre_10 with h | ⟨h1, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega

end Rv64mc.Proof.Layout.ColumnKappasW
