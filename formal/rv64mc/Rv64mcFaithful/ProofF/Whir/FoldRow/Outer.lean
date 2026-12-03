/-
  Rv64mcFaithful.ProofF.Whir.FoldRow.Outer

  **`fold_row`'s outer loop**: a round (`round`) is its head (`affine`), the planes' spill (`spread`), the inner
  loop (`inner`), its exit (label 919, `roundEnd`) and the outer test (`back`), from the head at round `k` to the head
  at round `k + 1` or to the assert; `outer` is `Total.loop` on the rounds left.

  ## Main results

  * `BufE.take`, `cur_length_le`, `roundEnd`, `round`, `outer`
-/

import Rv64mcFaithful.ProofF.Whir.FoldRow.Affine
import Rv64mcFaithful.ProofF.Whir.FoldRow.Spread
import Rv64mcFaithful.ProofF.Whir.FoldRow.Inner
import Rv64mcFaithful.ProofF.Whir.FoldRow.Back

namespace Rv64mc.ProofF.Whir.FoldRow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared Rv64mc.Spec.Field
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Whir.FoldRowW (cur cur_succ part round_eq round_length)
open Rv64mc.GenF.Verifier.Whir.FoldRow (Link tmpl)

theorem BufE.take {M : MachineState} {P : Word} {xs : List E} (h : BufE M P xs) (n : Nat) :
    BufE M P (xs.take n) := fun t ht => by
  rw [List.getElem_take]
  exact h t (by simp at ht; omega)

theorem cur_length_le (values : List E) (x : K) (rs : List FoldRound) (k : Nat) :
    (cur values x rs k).length ≤ values.length :=
  foldl_len_le x _ _

set_option rv_sym.heap true in
/-- **A round's end** (label 919): back to the outer test with the round's values, the first half of the folded
buffer. -/
theorem roundEnd {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top P : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {n0 : Nat} {values : List E} {rs : List FoldRound} {k : Nat}
    (hlim : env.stackLimit.toNat + 0x200 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (hrs : (regs .x12).toNat + 32 * rs.length < 2 ^ 64) (hk : k < rs.length)
    (hnext : ∀ R M, OutI env top ret P regs m n0 values rs (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 144, ret, top⟩ :: rest, R, M⟩)
    (hexit : ∀ R M, ExI env top ret P regs m n0 (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values)
      R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1844, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState}
    (hX : InX env top ret (regs .x12 + BitVec.ofNat 64 (32 * rs.length)) P (regs .x12 + BitVec.ofNat 64 (32 * k))
      regs m n0 (cur values (BF64.ofBitVec (regs .x11)) rs k)
      ((rs[k]'hk).alpha + Model.mulKE (rs[k]'hk).beta (BF64.ofBitVec (regs .x11))) R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1838, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨h2, ⟨m18, m23, m25, m19, m20, m22, m26⟩, hB, ⟨X, hmem⟩, hcode, hS, hFW⟩ := hX
  simp only [inL, saves, base, affL, List.cons_append, List.nil_append, wr] at hmem
  have hR := And.intro h2 (And.intro m18 (And.intro m23 (And.intro m25 (And.intro m19 (And.intro m20
    (And.intro m22 m26))))))
  rv_introT hR
  rv_symTH hp stop [136] with [hlim]
  refine back hp hlim hal hW hrs hnext hexit (by rv_mem; rfl) ⟨by rv_mem; rfl, by rv_mem; rfl, by rv_mem; rfl,
    by rv_mem; rfl, by rv_mem; rfl, by rv_mem; rfl, by rv_mem; rfl⟩ hk ?_ ?_ hcode hS hFW
  · rw [cur_succ hk, round_eq]
    exact hB.take _
  · rw [cur_succ hk, round_length]
    refine FrameAt.of ?_
    simp only [outL, saves, base, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (rv_mem; rfl)

/-- **One round**: from the outer loop's head at round `k` to its head at round `k + 1`, or to the assert. -/
theorem round {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needC need : Nat}
    (hC : HoldsTH env p L.clmul.idx needC (fun _ _ => True)
      (fun regs m r' m' => Clmul.Post regs m r' m' ∧ ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a))
    (hn : 0x200 + needC ≤ need) {Q : State rvIsa → Prop} {ret top P : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} {n0 : Nat} {values : List E} {rs : List FoldRound}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (hrs : (regs .x12).toNat + 32 * rs.length < 2 ^ 64)
    (hro : (regs .x12).toNat + 32 * rs.length ≤ env.stackLimit.toNat ∨ top.toNat ≤ (regs .x12).toNat)
    (hra : (regs .x12).toNat % 8 = 0) (hn0 : values.length ≤ n0)
    (hPv : 0 < values.length → P.toNat % 8 = 0 ∧ env.alloc.bottom ≤ P.toNat ∧ P.toNat + 16 * n0 ≤ env.alloc.top)
    (hwin : ∀ k, k < rs.length → ∀ o, o + 8 ≤ 32 →
      inWindow (regs .x12 + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 o) 8 = true)
    (hRd : ∀ k (hk : k < rs.length) (M : MachineState), FrameW (BW env top P n0) m M →
      M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k)) = (Model.limbs (rs[k]'hk).alpha).1 ∧
      M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k) + 8#64) = (Model.limbs (rs[k]'hk).alpha).2 ∧
      M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k) + 16#64) = (Model.limbs (rs[k]'hk).beta).1 ∧
      M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k) + 24#64) = (Model.limbs (rs[k]'hk).beta).2) {k : Nat}
    (hnext : ∀ R M, OutI env top ret P regs m n0 values rs (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 144, ret, top⟩ :: rest, R, M⟩)
    (hexit : ∀ R M, ExI env top ret P regs m n0 (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values)
      R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1844, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hI : OutI env top ret P regs m n0 values rs k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 144, ret, top⟩ :: rest, R, M⟩ := by
  have hk := hI.2.2.2.1
  obtain ⟨r0, r1, r2, r3⟩ := hRd k hk M hI.2.2.2.2.2.2.2.2
  have hcl := cur_length_le values (BF64.ofBitVec (regs .x11)) rs k
  have hlim : env.stackLimit.toNat + 0x200 ≤ top.toNat := by omega
  have hht := hW.heapEnd_le
  exact affine hp hL hC hn hstk hal hW hrs hro (by omega)
    (fun hpos => by have := (hPv (by omega)).2.2; omega)
    (fun R M h2 hm hB hF hc hs hfw => back hp hlim hal hW hrs hnext hexit h2 hm hk hB hF hc hs hfw) hk
    (fun R M h2 h10 h9 hm hj hB hF hc hs hfw => spread hp hlim hal hW (by omega) (hPv (by omega)).2.2
      (fun R M h => inner hp hlim hal hW (hPv (by omega)).1 (hPv (by omega)).2.1 (by omega) (hPv (by omega)).2.2
        (fun R M h => roundEnd hp hlim hal hW hrs hk hnext hexit h) _ R M ⟨0, Nat.zero_add _, h⟩)
      h2 h10 h9 hm hj hB hF hc hs hfw)
    hI hra (hwin k hk) r0 r1 r2 r3

/-- **The outer loop**, `Total.loop` on the rounds left. -/
theorem outer {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needC need : Nat}
    (hC : HoldsTH env p L.clmul.idx needC (fun _ _ => True)
      (fun regs m r' m' => Clmul.Post regs m r' m' ∧ ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a))
    (hn : 0x200 + needC ≤ need) {Q : State rvIsa → Prop} {ret top P : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} {n0 : Nat} {values : List E} {rs : List FoldRound}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (hrs : (regs .x12).toNat + 32 * rs.length < 2 ^ 64)
    (hro : (regs .x12).toNat + 32 * rs.length ≤ env.stackLimit.toNat ∨ top.toNat ≤ (regs .x12).toNat)
    (hra : (regs .x12).toNat % 8 = 0) (hn0 : values.length ≤ n0)
    (hPv : 0 < values.length → P.toNat % 8 = 0 ∧ env.alloc.bottom ≤ P.toNat ∧ P.toNat + 16 * n0 ≤ env.alloc.top)
    (hwin : ∀ k, k < rs.length → ∀ o, o + 8 ≤ 32 →
      inWindow (regs .x12 + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 o) 8 = true)
    (hRd : ∀ k (hk : k < rs.length) (M : MachineState), FrameW (BW env top P n0) m M →
      M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k)) = (Model.limbs (rs[k]'hk).alpha).1 ∧
      M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k) + 8#64) = (Model.limbs (rs[k]'hk).alpha).2 ∧
      M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k) + 16#64) = (Model.limbs (rs[k]'hk).beta).1 ∧
      M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k) + 24#64) = (Model.limbs (rs[k]'hk).beta).2)
    (hexit : ∀ R M, ExI env top ret P regs m n0 (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values)
      R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1844, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ k, k + d = rs.length ∧ OutI env top ret P regs m n0 values rs k R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 144, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun d R M hI ih => ?_
  obtain ⟨k, hkd, hI⟩ := hI
  have hk := hI.2.2.2.1
  exact round hp hL hC hn hstk hal hW hrs hro hra hn0 hPv hwin hRd
    (fun R' M' h => ih (d - 1) R' M' (by omega) ⟨k + 1, by omega, h⟩) hexit hI

end Rv64mc.ProofF.Whir.FoldRow
