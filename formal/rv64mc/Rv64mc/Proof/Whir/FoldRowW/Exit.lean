/-
  Rv64mc.Proof.Whir.FoldRowW.Exit

  `fold_row`'s final check with the row's values (`exit_ok`): `FoldRowT.exit_ok` with the buffer holding the values
  after every round (`ExitInvW`), so that on one value left the result read back is `Model.foldRowRust`'s.

  ## Main definitions

  * `ExitInvW`

  ## Main results

  * `exit_ok`
-/

import Rv64mc.Proof.Whir.FoldRowT
import Rv64mc.Proof.Whir.FoldRowW.Model

namespace Rv64mc.Proof.Whir.FoldRowW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.FoldRowT (BufR ExitInv)
open Rv64mc.Gen.Verifier.Whir.FoldRow (Link tmpl)

/-- The final check's state with the values after every round in the buffer, as many as `x8` says. -/
def ExitInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (values : List E)
    (rs : List FoldRound) (R : Reg → Word) (M : MachineState) : Prop :=
  ExitInv env ret top regs m R M ∧
    EListAt M (m.getMem (regs .x10 + 8#64)) ((rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values).map
      Model.limbs) ∧
    (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values).length = (R .x8).toNat

set_option rv_sym.heap true in
/-- From the final check: `assert_eq!(values.len(), 1)`, the first element read, the return with its value. -/
theorem exit_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 144 + needA ≤ need)
    (haf : Aborts env p L.assertFailedUsizeUsize.idx needA) {values : List E} {rs : List FoldRound}
    {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (Spec.Whir.FoldRow.Post values rs) Spec.Whir.FoldRow.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (htop : top.toNat ≤ (regs .x10).toNat) (hw : InWin env (regs .x10) 24) (ha : (regs .x10).toNat % 8 = 0)
    (hb : BufR env m (m.getMem (regs .x10 + 8#64)) (m.getMem (regs .x10 + 16#64))) :
    ∀ R M, ExitInvW env ret top regs m values rs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 144, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, hE, hlen⟩
  have := hW.top_le
  have hlay := env.layout
  have hl := hw.lt
  unfold InWin at hw
  rv_introT hinv
  have hge := hW.next_ge
  have hhe := hW.heapEnd_le
  have hnx := hinv_3.2.1
  have hnm := hinv_3.1
  have hP : M.getMem (regs .x10 + 8#64) = m.getMem (regs .x10 + 8#64) := by
    refine hinv_3.getMem_above (by omega) (by rw [toNat_add_ofNat (by omega)]; omega) ?_
    simp only [Spec.Whir.FoldRow.Out, InRange, vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len, Layouts.E.byteSize,
      toNat_add_ofNat (show (regs .x10).toNat + 8 < 2 ^ 64 by omega)]
    rcases hb with h0 | ⟨-, h1, -⟩
    · omega
    · omega
  have hE0 : ∀ hl1 : 0 < (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values).length,
      M.getMem (m.getMem (regs .x10 + 8#64)) =
        (Model.limbs (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values)[0]).1 := fun hl1 => by
    have := Runtime.EBufW.get0 hE (k := 0) (by simpa using hl1) (b := m.getMem (regs .x10 + 8#64)) (by omega)
    simpa using this
  have hE8 : ∀ hl1 : 0 < (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values).length,
      M.getMem (m.getMem (regs .x10 + 8#64) + 8#64) =
        (Model.limbs (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values)[0]).2 := fun hl1 => by
    have h1 := hE.1
    simp only [List.length_map, Layouts.E.byteSize] at h1
    have := Runtime.EBufW.get1 hE (k := 0) (by simpa using hl1) (b := m.getMem (regs .x10 + 8#64) + 8#64)
      (by rw [toNat_add_ofNat (by omega)])
    simpa using this
  rv_symT hp with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [haf]
  all_goals try
    rw [hc, show (1#64 : Word).toNat = 1 from rfl] at hinv_2
    obtain ⟨hp0, hpl, hpa⟩ := hb.resolve_left (by omega)
    have hp8 : (m.getMem (regs .x10 + 8#64) + 8#64).toNat = (m.getMem (regs .x10 + 8#64)).toNat + 8 :=
      toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
    rw [hinv_6, hP]
    first | (rw [Rv64mc.inWindow_iff]; (try rw [hp8]); omega) | (simp only [hp8]; omega) | omega
  refine ⟨?_, hinv_3, hinv_5, fun v hv => ?_⟩
  · simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, hinv_8, hinv_9, hinv_10, hinv_11, hinv_12, hinv_13, hinv_14, hinv_15, hinv_16, hinv_17, hinv_18,
      hinv_19⟩
  · have hl1 : (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values).length = 1 := by
      rw [hlen, hc]; rfl
    rw [post_val hl1 hv]
    simp only [Tactic.rf, hinv_6, hP]
    exact ⟨hE0 (by omega), hE8 (by omega)⟩

end Rv64mc.Proof.Whir.FoldRowW
