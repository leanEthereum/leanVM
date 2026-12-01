/-
  Rv64mc.Proof.Bytecode.BytecodeNewPartsT

  The parts of `Bytecode::new`'s total proof (`BytecodeNewT`) from its blocks' loop on: the contract (`PreT`,
  `PostT`, `SpecT`), what every part keeps (`Mem`, `Common`), the tail (`tail`, from instruction 238, label 119: the
  Fiat-Shamir IV copied into the result by `memcpy`, the header stored, the return). An instruction is a template
  position, label `k` at `2 k`.

  ## Main definitions

  * `PreT`, `PostT`, `SpecT`, `Mem`, `Common`

  ## Main results

  * `tail`
-/

import Rv64mc.Proof.Bytecode.BlockMembersT
import Rv64mc.Proof.Bytecode.BlocksReprT
import Rv64mc.Proof.Bytecode.IsValidEncodingT
import Rv64mc.Proof.Hash.KeccakHashT
import Rv64mc.Proof.Runtime.MemcpyT
import Rv64mc.Spec.Whir.Basic
import Rv64mc.Proof.Runtime.VecHdrT
import Rv64mc.Gen.Tmpl.Verifier.Bytecode.Bytecode.New

namespace Rv64mc.Proof.Bytecode.BytecodeNewT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The total precondition, for the words `ws`: the result's `64` bytes a caller's, in a window and 8-byte aligned;
    the slice (`a1`, `a2`) holding `ws` (`IsValidEncoding.Pre`'s), allocated before, from the input and heap window's
    start and 8-byte aligned (what `is_valid_encoding_of_a_leanisa_program`'s `PreT` asks). -/
def PreT (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  env.Owned m (regs .x2) (regs .x10) 64 ∧ InWin env (regs .x10) 64 ∧ (regs .x10).toNat % 8 = 0 ∧
    SliceArgs WordsAt m (regs .x11) (regs .x12) ws ∧ env.Live m (regs .x11) (8 * ws.length) ∧
    0x10000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat % 8 = 0

/-- The total postcondition: the error (the result's first word `-1`, the capacity niche), or the `Bytecode`, whose
    blocks (its first `24` bytes) are a vector (`VecT`) of blocks each `MembersVecT` (`BlocksT`), its buffer fresh
    unless empty. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) = 18446744073709551615#64 ∨
    (VecT env m' (regs .x10) 24 ∧ BlocksT env m' (vecPtr m' (regs .x10)) (vecLen m' (regs .x10)).toNat ∧
      ((vecCap m' (regs .x10)).toNat = 0 ∨
        env.Fresh m m' (vecPtr m' (regs .x10)) ((vecCap m' (regs .x10)).toNat * 24)))

/-- **The total contract of `Bytecode::new`**, for every slice of words: the result written (at most its `64`
    bytes), or the guest's abort. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (PreT env ws) (PostT env) (Spec.Whir.SretOut 64) AbortStop

/-- What the parts keep of memory: `SavedT.MemOk` with the nine saved registers' slots, from `top - 8` down to
    `top - 72`, writing of the caller's at most the result's `64` bytes. -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (Spec.Whir.SretOut 64 regs m)
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
      18446744073709551544#64]
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23] m M

/-- The saved slots lie in the `72` bytes below `top`. -/
theorem slots : SlotsIn 72
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
      18446744073709551544#64] :=
  slots_le

/-- What every part keeps: the stack pointer, the result's slot in `s0`, the slice's length in `s1`, the callee-saved
    registers never saved, `Mem`. -/
def Common (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x12 ∧ R .x24 = regs .x24 ∧
    R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧ Mem env ret top regs m M

set_option rv_sym.heap true in
/-- **The tail**, from instruction 238 (label 119): the IV copied, the header `(K, Bk, K)` and the length stored,
    the saved registers restored. -/
theorem tail {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hn : 128 ≤ need) (hnM : 128 + needM ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) (Spec.Whir.SretOut 64) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 64) (hwin : InWin env (regs .x10) 64) (hal : (regs .x10).toNat % 8 = 0)
    {K Bk : Word} :
    ∀ R M, Common env m top ret regs R M → R .x21 = K → R .x19 = Bk → R .x18 = K → K.toNat * 24 < 2 ^ 63 →
      (K.toNat = 0 ∨ ((env.next m).toNat ≤ Bk.toNat ∧ Bk.toNat + 24 * K.toNat ≤ (env.next M).toNat ∧
        Bk.toNat % 8 = 0)) → BlocksT env M Bk K.toNat → BlocksReprT.After M Bk K.toNat K.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h21 h19 h18 hK63 hBk hbl hfr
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
      unfold PostT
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

end Rv64mc.Proof.Bytecode.BytecodeNewT
