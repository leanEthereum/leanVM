/-
  Rv64mc.Proof.Bytecode.BytecodeNewW.Pass

  One pass of `Bytecode::new`'s blocks loop, functionally (`pass_fn`, beside `BytecodeNewT.pass_ok`): across
  `block_members` (its result at `top - 96`) and the three stores of its header into block `i`'s slot `q`, the digest
  at `sp` kept and one block more `BlockW`, the new one `Model.blockMembersRust` of chunk `i`. Also the slice's words
  kept by everything the function does (`words_keep`), its result's slot being a caller's above the stack.

  ## Main results

  * `words_keep`, `BlockW.mono`, `pass_fn`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewW.Base

namespace Rv64mc.Proof.Bytecode.BytecodeNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.BytecodeNewT (Common Mem slots st3)

/-- **The slice's words kept** by `Mem`: below the entry's `NEXT`, apart from the stack, `NEXT`'s word and the result's
    slot (at or above `top`). -/
theorem words_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {S : Word}
    {ws : List Word} (hM : Mem env ret top regs m M) (hx : top.toNat ≤ (regs .x10).toNat) (hws : WordsAt m S ws)
    (hS : S.toNat + 8 * ws.length ≤ (env.next m).toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (htop : env.stackLimit.toNat ≤ top.toNat) : WordsAt M S ws := by
  have hlay := env.layout
  refine hws.keep fun b hb => hM.1.2.2 b fun hw => ?_
  unfold InRange at hb
  rcases hw with h | h | h | h
  · omega
  · omega
  · rw [h] at hb; omega
  · unfold Spec.Whir.SretOut InRange at h; omega

theorem BlockW.mono {env : Env} {lo lo' : Nat} {m : MachineState} {a : Word}
    {block : List (Word × List (BitVec 16))} (h : BlockW env lo' m a block) (hl : lo ≤ lo') : BlockW env lo m a block :=
  ⟨h.1, h.2.mono hl⟩

/-- **One pass, functionally**: the digest at `sp` kept, the `i` blocks made kept and the one `block_members`
    returned moved into block `i`. -/
theorem pass_fn {env : Env} {ws : List Word} {M m1 : MachineState} {top : Word} {out : Word → Prop}
    {K Bk q : Word} {i : Nat}
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hf : env.Frame (top + 18446744073709551488#64) out M m1)
    (hout : ∀ a, out a → InRange (top + 18446744073709551520#64) 24 a)
    (hk2 : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709551488#64).toNat ≤ a.toNat →
      ¬ out a → m1.getMem a = M.getMem a)
    (hmv : MembersVecT env m1 (top + 18446744073709551520#64))
    (hfr : (vecCap m1 (top + 18446744073709551520#64)).toNat = 0 ∨
      env.Fresh M m1 (vecPtr m1 (top + 18446744073709551520#64))
        ((vecCap m1 (top + 18446744073709551520#64)).toNat * 32))
    (hlen : (vecLen m1 (top + 18446744073709551520#64)).toNat = (Model.blockMembersRust (chunk ws i)).length)
    (hmf : GroupByWordW.MembersF m1 (vecPtr m1 (top + 18446744073709551520#64))
      (Model.blockMembersRust (chunk ws i)))
    (hpf : BlockMembersB.PosFresh env M m1 (vecPtr m1 (top + 18446744073709551520#64))
      (vecLen m1 (top + 18446744073709551520#64)).toNat)
    (hep : (vecCap m1 (top + 18446744073709551520#64)).toNat = 0 →
      (vecPtr m1 (top + 18446744073709551520#64)).toNat ≤ (env.next m1).toNat)
    (hBn : Bk.toNat + 24 * K.toNat ≤ (env.next M).toNat) (hB8 : Bk.toNat % 8 = 0) (hi : i < K.toNat)
    (hq : q.toNat = Bk.toNat + 24 * i) (h16 : top.toNat % 16 = 0)
    (hdg : BytesAt M (top + 18446744073709551488#64) (Model.fiatShamirIvRust ws))
    (hbw : ∀ j, j < i → BlockW env (Bk.toNat + 24 * K.toNat) M (Bk + BitVec.ofNat 64 (24 * j))
      (Model.blockMembersRust (chunk ws j))) :
    BytesAt (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
        (top + 18446744073709551536#64)) (top + 18446744073709551488#64) (Model.fiatShamirIvRust ws) ∧
      ∀ j, j < i + 1 → BlockW env (Bk.toNat + 24 * K.toNat) (st3 m1 q (top + 18446744073709551520#64)
        (top + 18446744073709551528#64) (top + 18446744073709551536#64)) (Bk + BitVec.ofNat 64 (24 * j))
        (Model.blockMembersRust (chunk ws j)) := by
  have hlay := env.layout
  have hn1 := hf.1
  have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have t96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have e8 : (q + 8#64).toNat = q.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (q + 16#64).toNat = q.toNat + 16 := toNat_add_ofNat (by omega)
  have rdX : ∀ b : Word, b.toNat < q.toNat ∨ q.toNat + 24 ≤ b.toNat →
      (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
        (top + 18446744073709551536#64)).getMem b = m1.getMem b := fun b hb => by
    unfold st3
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
  have hnx : env.next (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
      (top + 18446744073709551536#64)) = env.next m1 := by
    unfold st3
    rw [Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; omega),
      Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; omega),
      Tactic.next_setMem (fun h => by have := congrArg BitVec.toNat h; omega)]
  have a8 : (top + 18446744073709551520#64) + 8#64 = top + 18446744073709551528#64 := by
    rw [BitVec.add_assoc]; rfl
  have a16 : (top + 18446744073709551520#64) + 16#64 = top + 18446744073709551536#64 := by
    rw [BitVec.add_assoc]; rfl
  have r0 : (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
      (top + 18446744073709551536#64)).getMem q = m1.getMem (top + 18446744073709551520#64) := by
    unfold st3
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_eq]
  have r8 : (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
      (top + 18446744073709551536#64)).getMem (q + 8#64) =
        m1.getMem (top + 18446744073709551520#64 + 8#64) := by
    unfold st3
    rw [a8, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  have r16 : (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
      (top + 18446744073709551536#64)).getMem (q + 16#64) =
        m1.getMem (top + 18446744073709551520#64 + 16#64) := by
    unfold st3
    rw [a16, MachineState.getMem_setMem_eq]
  have rdM : ∀ b : Word, b.toNat < (env.next M).toNat → m1.getMem b = M.getMem b := fun b hb =>
    hk2 b (.inl hb) fun ho => by have := hout b ho; unfold InRange at this; omega
  have hq' : q = Bk + BitVec.ofNat 64 (24 * i) := BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
  refine ⟨bytes_keep hdg fun b h1 h2 => ?_, fun j hj => ?_⟩
  · have hl : (Model.fiatShamirIvRust ws).length = 32 := by
      simp [Model.fiatShamirIvRust, Model.keccakHashRust, List.length_flatMap, Model.length_toLeBytes]
    rw [hl, t128] at h2
    rw [t128] at h1
    rw [rdX b (.inr (by omega))]
    exact hk2 b (.inr (by rw [t128]; omega)) fun ho => by have := hout b ho; unfold InRange at this; omega
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · have ej : (Bk + BitVec.ofNat 64 (24 * j)).toNat = Bk.toNat + 24 * j := toNat_add_ofNat (by omega)
    have hh : ∀ c, c < 24 → (st3 m1 q (top + 18446744073709551520#64) (top + 18446744073709551528#64)
        (top + 18446744073709551536#64)).getMem (Bk + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 c) =
        M.getMem (Bk + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 c) := fun c hc => by
      have ec : (Bk + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 c).toNat = Bk.toNat + 24 * j + c := by
        rw [toNat_add_ofNat (by omega), ej]
      rw [rdX _ (.inl (by omega)), rdM _ (by omega)]
    exact block_move (hbw j hj) (by omega) (hh 0 (by decide)) (hh 8 (by decide)) (hh 16 (by decide))
      (fun b h1 h2 => by rw [rdX b (.inr (by omega)), rdM b h2]) (by rw [hnx]; exact hn1)
  · have hnew := blockW_of hmv hfr hlen hmf hpf hep hn1
    rw [← hq']
    refine block_move (hnew.mono hBn) (by omega) ?_ ?_ ?_ (fun b h1 h2 => rdX b (.inr (by omega))) (by rw [hnx])
    · rw [Runtime.ReserveT.vecCap_eq, Runtime.ReserveT.vecCap_eq, r0]
    · exact r8
    · exact r16

end Rv64mc.Proof.Bytecode.BytecodeNewW
