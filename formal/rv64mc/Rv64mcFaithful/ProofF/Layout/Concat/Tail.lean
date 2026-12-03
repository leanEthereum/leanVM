/-
  Rv64mcFaithful.ProofF.Layout.Concat.Tail

  **`concat` after its first call** (pc 106 to the return): the second slice's arguments (7 instructions), the second
  call (`call_ok`), the third slice's arguments, the third call, the exit (`exit_ok`).

  ## Main results

  * `mid2_ok` (pc 122), `mid1_ok` (pc 106)
-/

import Rv64mcFaithful.ProofF.Layout.Concat.Call
import Rv64mcFaithful.ProofF.Layout.Concat.Exit

namespace Rv64mc.ProofF.Layout.Concat

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {ss : List (List Form)}

set_option rv_sym.heap true in
/-- **From the second call's return**: the third slice's arguments, the third call, the exit. -/
theorem mid2_ok (F : Fx env p i L needS top m0 R0 live τ ss) {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ (concatP ss)
        (ConcatPost ss live [] τ regs m r' m') m') (HeapW env live [] FormOut) ret top R0 m0 r' m' →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (concatP ss) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : Stg env top ret R0 m0 live τ ss 2 M g lv) (h2 : R .x2 = top + 18446744073709551520#64)
    (h8 : R .x8 = R0 .x10) (h9 : R .x9 = R0 .x11) (h18 : R .x18 = BitVec.ofNat 64 (ss.getD 2 []).length)
    (h23 : R .x23 = R0 .x23) (h24 : R .x24 = R0 .x24) (h25 : R .x25 = R0 .x25)
    (h26 : R .x26 = R0 .x26) (h27 : R .x27 = R0 .x27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 122, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stk
  have h3 : 2 < ss.length := by obtain ⟨-, h, -⟩ := F.pre; omega
  have hwa : inWindow (R0 .x11 + 32#64) 8 = true := F.arr_win (c := 32) (by omega)
  have hR := And.intro h2 (And.intro h9 h18)
  rv_introT hR
  rv_symTH hp stop [137] with [hL]
  · exact hwa
  have hE := F.slice_end h3
  have hl := F.len_lt h3
  have ha := F.arr_kept hS.frame (c := 32) (by omega)
  rw [List.getD_eq_getElem _ _ h3]
  refine call_ok F (k := 2) h3 rfl hstop hS (callee_site hL.specExtend hL.s4 (Tactic.rf_get_x1 ..))
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (by rw [Tactic.rf_get_x11]; exact ha)
    (by rw [Tactic.rf_get_x12, Tactic.rf_get_x11]; rw [ha]; exact shl24 hl hE)
    fun r' M' g' lv' hS' habi => ?_
  obtain ⟨a2, a8, -, -, -, -, -, -, a23, a24, a25, a26, a27⟩ := habi
  simp only [Tactic.rf_get_x2, Tactic.rf_get_x8, Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25,
    Tactic.rf_get_x26, Tactic.rf_get_x27] at a2 a8 a23 a24 a25 a26 a27
  exact exit_ok F hk hS' a2 (a8.trans h8) (a23.trans h23) (a24.trans h24) (a25.trans h25) (a26.trans h26)
    (a27.trans h27)

set_option rv_sym.heap true in
/-- **From the first call's return**: the second slice's arguments, the second call, then `mid2_ok`. -/
theorem mid1_ok (F : Fx env p i L needS top m0 R0 live τ ss) {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ (concatP ss)
        (ConcatPost ss live [] τ regs m r' m') m') (HeapW env live [] FormOut) ret top R0 m0 r' m' →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (concatP ss) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : Stg env top ret R0 m0 live τ ss 1 M g lv) (h2 : R .x2 = top + 18446744073709551520#64)
    (h8 : R .x8 = R0 .x10) (h9 : R .x9 = R0 .x11) (h18 : R .x18 = BitVec.ofNat 64 (ss.getD 2 []).length)
    (h19 : R .x19 = BitVec.ofNat 64 (ss.getD 1 []).length)
    (h23 : R .x23 = R0 .x23) (h24 : R .x24 = R0 .x24) (h25 : R .x25 = R0 .x25)
    (h26 : R .x26 = R0 .x26) (h27 : R .x27 = R0 .x27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stk
  have h3 : 1 < ss.length := by obtain ⟨-, h, -⟩ := F.pre; omega
  have hwa : inWindow (R0 .x11 + 16#64) 8 = true := F.arr_win (c := 16) (by omega)
  have hR := And.intro h2 (And.intro h9 (And.intro h18 h19))
  rv_introT hR
  rv_symTH hp stop [121] with [hL]
  · exact hwa
  have hE := F.slice_end h3
  have hl := F.len_lt h3
  have ha := F.arr_kept hS.frame (c := 16) (by omega)
  have hx : (ss.getD 1 []).length = ss[1].length := by rw [List.getD_eq_getElem _ _ h3]
  refine call_ok F (k := 1) h3 rfl hstop hS (callee_site hL.specExtend hL.s3 (Tactic.rf_get_x1 ..))
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (by rw [Tactic.rf_get_x11]; exact ha)
    (by rw [Tactic.rf_get_x12, Tactic.rf_get_x11, ha, hx]; exact shl24 hl hE)
    fun r' M' g' lv' hS' habi => ?_
  obtain ⟨a2, a8, a9, a18, -, -, -, -, a23, a24, a25, a26, a27⟩ := habi
  simp only [Tactic.rf_get_x2, Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x18, Tactic.rf_get_x23,
    Tactic.rf_get_x24, Tactic.rf_get_x25, Tactic.rf_get_x26, Tactic.rf_get_x27] at a2 a8 a9 a18 a23 a24 a25 a26 a27
  exact mid2_ok F hk hstop hS' a2 (a8.trans h8) a9 a18 (a23.trans h23) (a24.trans h24) (a25.trans h25)
    (a26.trans h26) (a27.trans h27)

end Rv64mc.ProofF.Layout.Concat

/--
info: 'Rv64mc.ProofF.Layout.Concat.mid1_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Concat.mid1_ok
