/-
  Rv64mc.Proof.Bytecode.BytecodeNewPartsB

  The contract of `Bytecode::new` with no abort (`PreB`, `PostB`, `SpecB`, its heap `nbBudget`) and its tail
  (`tailB`), over `BytecodeNewPartsT`: the postcondition adds, in the `Ok` case, every block's positions below
  `min(len, 2^14)` and fresh since the entry (`BPos` from the entry's `NEXT`), which gives `Bytecode::evaluate`'s
  `PosW` (`ESumBlocksB`).

  ## Main definitions

  * `nbK`, `nbTail`, `nbBudget`, `PreB`, `PostB`, `SpecB`

  ## Main results

  * `BPos.mono_lo`, `BPos.posW`, `tailB`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewLoopB
import Rv64mc.Proof.Field.ESumBlocksB

namespace Rv64mc.Proof.Bytecode.BytecodeNewB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.BytecodeNewT (PreT PostT Common Mem slots)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The blocks' count for `len` words, `⌈len / 2^14⌉`. -/
def nbK (len : Nat) : Nat := (len + 16383) / 16384

/-- The heap from the hash on: the blocks' headers and `block_members`' budgets, `pot len (K - 1)`. -/
def nbTail (len : Nat) : Nat := 24 * nbK len + 7 + pot len (nbK len - 1)

/-- The heap `Bytecode::new` may use: the preimage's block (`8 len + 9` bytes, rounded) and `reserve`'s charge, then
    `nbTail`. -/
def nbBudget (regs : Reg → Word) (_m : MachineState) : Nat := 32 * (regs .x12).toNat + 58 + nbTail (regs .x12).toNat

/-- The precondition with no abort: `PreT` and `Fits` of `nbBudget`. -/
def PreB (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env ws regs m ∧ Fits env nbBudget regs m

/-- The postcondition with no abort: the total one, and with the `Bytecode` every block's positions below
    `min(len, 2^14)` and fresh since the entry, and its length word (`+ 0x18`) the slice's length. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ (m'.getMem (regs .x10) = 18446744073709551615#64 ∨
    (BPos env (env.next m).toNat (min (regs .x12).toNat (2 ^ 14)) m' (vecPtr m' (regs .x10))
      (vecLen m' (regs .x10)).toNat ∧ m'.getMem (regs .x10 + 24#64) = regs .x12))

/-- **`Bytecode::new` with no abort**, for every slice of words. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (PreB env ws) (PostB env) (Spec.Whir.SretOut 64)

/-- `BPos` from a lower start. -/
theorem BPos.mono_lo {env : Env} {lo lo' bound : Nat} {M : MachineState} {a : Word} {n : Nat}
    (h : BPos env lo' bound M a n) (hl : lo ≤ lo') : BPos env lo bound M a n := fun j hj e he => by
  rcases h j hj e he with h0 | ⟨p1, p2, p3⟩
  · exact .inl h0
  · exact .inr ⟨by omega, p2, p3⟩

/-- **`BPos` gives `ESumBlocksB.PosW`** (what `Bytecode::evaluate`'s `PreB` asks of the blocks) from any stack
    top, in the same memory. -/
theorem BPos.posW {env : Env} {lo bound : Nat} {M : MachineState} {a top : Word} {n : Nat}
    (h : BPos env lo bound M a n) : Field.ESumBlocksB.PosW env M top a 0 n bound := by
  intro j _ hj
  have := (env.next M).isLt
  have hE : ∀ e, e < (M.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat →
      EPos env lo bound M (M.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64) + BitVec.ofNat 64 (32 * e)) :=
    fun e he => h j hj e he
  refine ⟨fun e he t ht => ?_, fun e he => ?_⟩
  · rcases hE e he with ⟨h0, -⟩ | ⟨-, -, p3⟩
    · exact absurd ht (by rw [h0]; exact Nat.not_lt_zero _)
    · exact p3 t ht
  · rcases hE e he with ⟨h0, h1⟩ | ⟨-, p2, -⟩
    · exact ⟨.inl (by rw [h0]; omega), by rw [h0]; omega⟩
    · exact ⟨.inl p2, by omega⟩

attribute [local irreducible] PostT PostB in
set_option rv_sym.heap true in
/-- **The tail**, from instruction 238 (label 119): the IV copied, the header `(K, Bk, K)` and the length stored,
    the saved registers restored. -/
theorem tailB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hn : 128 ≤ need) (hnM : 128 + needM ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostB env) (Spec.Whir.SretOut 64) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 64) (hwin : InWin env (regs .x10) 64) (hal : (regs .x10).toNat % 8 = 0)
    {K Bk : Word} :
    ∀ R M, Common env m top ret regs R M → R .x21 = K → R .x19 = Bk → R .x18 = K → K.toNat * 24 < 2 ^ 63 →
      (K.toNat = 0 ∨ ((env.next m).toNat ≤ Bk.toNat ∧ Bk.toNat + 24 * K.toNat ≤ (env.next M).toNat ∧
        Bk.toNat % 8 = 0)) → BlocksT env M Bk K.toNat → BlocksReprT.After M Bk K.toNat K.toNat →
      BPos env (Bk.toNat + 24 * K.toNat) (min (regs .x12).toNat (2 ^ 14)) M Bk K.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h21 h19 h18 hK63 hBk hbl hfr hbp
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnM := hMem.1.2.1
  have hnm := hMem.1.1
  have hge := hW.next_ge
  have h64 := hown.2
  have e32 : (regs .x10 + 32#64).toNat = (regs .x10).toNat + 32 := toNat_add_ofNat (by omega)
  have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have hsep : (regs .x10).toNat + 64 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat := hown.1
  have hI := And.intro hcom (And.intro h21 (And.intro h19 h18))
  rv_introT hI
  rv_symT hp stop [276] with [hL] using [hcp]
  · -- `memcpy`'s ranges
    have c32 : (32#64 : Word).toNat = 32 := rfl
    rw [e32, c32]
    unfold InWin at hwin
    refine .inr ⟨?_, ?_, ?_, ?_⟩
    · omega
    · unfold OffStack; rw [t128, e32]; omega
    · have := hW.top_le; have := hW.nextAddr_ge; rw [inWindow_iff, t128]; omega
    · unfold OffStack; rw [t128]; omega
  · -- the header's stores and the return
    have hcout : ∀ b, CopyOut (updReg (Tactic.rf (R .x0) L.s8.hi (top + 18446744073709551488#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (regs .x10) (regs .x12) (regs .x10 + 32#64) (top + 18446744073709551488#64) (32#64)
        (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) K Bk (R .x20) K (R .x22) (R .x23) (regs .x24) (regs .x25)
        (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 496#64)) M b →
        (regs .x10).toNat + 32 ≤ b.toNat ∧ b.toNat < (regs .x10).toNat + 64 := fun b hb => by
      have := Runtime.VecHdrT.copyOut_in (P := regs .x10 + 32#64) (n := 32) (by exact rfl) (by exact rfl)
        (by rw [e32]; omega) hb
      rw [e32] at this; exact ⟨this.1, by have := this.2; omega⟩
    have hM1 := hMem.call (K := 72) slots (by omega) (by omega) hret1_14 hret1_19 hret1_15
      (fun a ha => .inr (.inr (.inr (by have := hcout a ha; exact ⟨by omega, by omega⟩))))
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by omega)) fun ho => by have := hcout a ho; omega)
    have hF1 := hM1.1
    rv_symT hp with [hL]
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
    have hne : ∀ a : Word, (regs .x10).toNat ≤ a.toNat → a.toNat < (regs .x10).toNat + 64 →
        a ≠ env.nextAddr := fun a h1 h2 he => by
      rw [he] at h1 h2; have := hW.nextAddr_ge; unfold InWin at hwin; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rv_closeT
    · refine Tactic.frame_out (Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF1 ?_
        (hne (regs .x10) (by omega) (by omega))) ?_ (hne (regs .x10 + 8#64) (by omega) (by omega))) ?_
        (hne (regs .x10 + 16#64) (by omega) (by omega))) ?_ (hne (regs .x10 + 24#64) (by omega) (by omega)) <;>
        exact ⟨by omega, by omega⟩
    · have hst : ∀ (X : MachineState) (a v : Word), env.Static X → (regs .x10).toNat ≤ a.toNat →
          a.toNat < (regs .x10).toNat + 64 → env.Static (X.setMem a v) := fun X a v hX h1 h2 =>
        Tactic.static_store hX (by unfold InWin at hwin; have := hW.nextAddr_ge; omega)
      exact hst _ _ _ (hst _ _ _ (hst _ _ _ (hst _ _ _ hret1_15 (by omega) (by omega)) (by omega) (by omega))
        (by omega) (by omega)) (by omega) (by omega)
    · have nx : ∀ (X : MachineState) (a v : Word), (regs .x10).toNat ≤ a.toNat → a.toNat < (regs .x10).toNat + 64 →
          env.next (X.setMem a v) = env.next X := fun X a v h1 h2 => Tactic.next_setMem (hne a h1 h2)
      have hn1 := hret1_14.1
      have hnx : (env.next M).toNat ≤ (env.next ((((m1.setMem (regs .x10) K).setMem (regs .x10 + 8#64) Bk).setMem
          (regs .x10 + 16#64) K).setMem (regs .x10 + 24#64) (regs .x12))).toNat := by
        rw [nx _ _ _ (by omega) (by omega), nx _ _ _ (by omega) (by omega), nx _ _ _ (by omega) (by omega),
          nx _ _ _ (by omega) (by omega)]; exact hn1
      have hkM : ∀ b : Word, (env.next m).toNat ≤ b.toNat → b.toNat < (env.next M).toNat →
          MachineState.getMem ((((m1.setMem (regs .x10) K).setMem (regs .x10 + 8#64) Bk).setMem
            (regs .x10 + 16#64) K).setMem (regs .x10 + 24#64) (regs .x12)) b = M.getMem b := fun b h1 h2 => by
        have := hW.nextAddr_ge
        have hb : b.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 64 ≤ b.toNat := by omega
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
          (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
        exact keep1_2 b (.inl h2) fun ho => by have := hcout b ho; omega
      have r0 : MachineState.getMem ((((m1.setMem (regs .x10) K).setMem (regs .x10 + 8#64) Bk).setMem
          (regs .x10 + 16#64) K).setMem (regs .x10 + 24#64) (regs .x12)) (regs .x10) = K := by
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
          (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
          MachineState.getMem_setMem_eq]
      have r8 : MachineState.getMem ((((m1.setMem (regs .x10) K).setMem (regs .x10 + 8#64) Bk).setMem
          (regs .x10 + 16#64) K).setMem (regs .x10 + 24#64) (regs .x12)) (regs .x10 + 8#64) = Bk := by
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
          (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      have r16 : MachineState.getMem ((((m1.setMem (regs .x10) K).setMem (regs .x10 + 8#64) Bk).setMem
          (regs .x10 + 16#64) K).setMem (regs .x10 + 24#64) (regs .x12)) (regs .x10 + 16#64) = K := by
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      have hBuf : BufT env ((((m1.setMem (regs .x10) K).setMem (regs .x10 + 8#64) Bk).setMem
          (regs .x10 + 16#64) K).setMem (regs .x10 + 24#64) (regs .x12)) K Bk 24 := by
        rcases hBk with h0 | ⟨b1, b2, b3⟩
        · exact .inl h0
        · exact .inr ⟨by omega, by unfold Env.Live; omega, b3⟩
      unfold PostB
      refine ⟨?_, .inr ⟨?_, ?_⟩⟩
      · unfold PostT
        right
        have ec : ∀ (X : MachineState), X.getMem (rvCapAt (regs .x10)) = X.getMem (regs .x10) :=
          fun X => congrArg X.getMem (BitVec.add_zero _)
        refine ⟨⟨Runtime.MemsetT.InWin.sub hwin (by omega) (by simp only [Layouts.Vec.byteSize]; omega),
          ⟨Runtime.MemsetT.InWin.sub hwin (by omega) (by simp only [Layouts.RawVecInner.byteSize]; omega), hal,
            by rw [ec, r0, show rvPtrAt (regs .x10) = regs .x10 + 8#64 from rfl, r8]; exact hBuf,
            by rw [ec, r0]; exact hK63⟩,
          by rw [Runtime.ReserveT.vecCap_eq, r0]; exact le_of_eq (congrArg BitVec.toNat r16)⟩, ?_, ?_⟩
        · change BlocksT env _ (MachineState.getMem _ (regs .x10 + 8#64))
            (MachineState.getMem _ (regs .x10 + 16#64)).toNat
          rw [r8, r16]
          rcases hBk with h0 | ⟨b1, b2, b3⟩
          · exact fun j hj => absurd hj (by omega)
          · exact hbl.keep_after hfr le_rfl (by omega) (fun b hb => hkM b (by omega) (by omega)) hnx
        · rw [Runtime.ReserveT.vecCap_eq, r0]
          change K.toNat = 0 ∨ env.Fresh m _ (MachineState.getMem _ (regs .x10 + 8#64)) _
          rw [r8]
          rcases hBk with h0 | ⟨b1, b2, b3⟩
          · exact .inl h0
          · exact .inr ⟨b1, by omega⟩
      · -- the blocks' positions, kept from the loop's end
        change BPos env _ _ _ (MachineState.getMem _ (regs .x10 + 8#64))
          (MachineState.getMem _ (regs .x10 + 16#64)).toNat
        rw [r8, r16]
        rcases hBk with h0 | ⟨b1, b2, b3⟩
        · rw [h0]; exact BPos.zero
        · exact (hbp.keep_after hbl hfr b3 le_rfl (by omega) (fun b hb => hkM b (by omega) (by omega)) hnx).mono_lo
            (by omega)
      · -- the length word
        exact MachineState.getMem_setMem_eq

end Rv64mc.Proof.Bytecode.BytecodeNewB
