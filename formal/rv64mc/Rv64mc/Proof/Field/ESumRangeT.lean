/-
  Rv64mc.Proof.Field.ESumRangeT

  `E::sum` over `(0..PRODUCT_BITS).map(|c| E::sum(RMFE_PROJECT's filter at c) * product[c])` (`verify_layer`'s
  projected term, index 32) is total (`SumSafeT`): passed the range's iterator by reference (the closure's reference
  to the claim, its reference to `product`'s header, the range's start and end), it returns, writing nothing of its
  caller's, or ends the run with `a0 = 2` (`panic_bounds_check` on an index past `product`, or the inner sum's).
  The precondition (`SumPreT`): the iterator's four words, the claim's first `24` bytes and `product`'s header in
  windows, 8-byte aligned and the caller's (`Owned`), `mu` and `product` `TabW`s. The sum is not stated: no caller's
  safety reads it. Each pass stores the inner sum's iterator (`ESumProjectT.SumPreT`) in the frame and calls it,
  then `E::mul`; the loop is `Total.loop` with the indices left as the measure, and an index reaches `product` only
  below its length (the code checks it against `max(start, len)`).

  ## Main definitions

  * `SumPreT`, `SumSafeT`, `Mem`, `LInv`

  ## Main results

  * `iter_ok`, `loop_ok`, `total`
-/

import Rv64mc.Proof.Field.ESumProjectT
import Rv64mc.Proof.Field.ESumFormT
import Rv64mc.Proof.Field.EMulT
import Rv64mc.Gen.Tmpl.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0

namespace Rv64mc.Proof.Field.ESumRangeT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Field.ESumWinT (TabW succ_shl8)
open Rv64mc.Proof.Field.KInvT (dropPost)
open Rv64mc.Proof.Field.ESumFormT (kept)
open Rv64mc.Gen.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0 (Link tmpl)

/-- The total precondition: the iterator at `x10` (the reference to the claim, the reference to `product`'s header,
    the range's start and end) 8-byte aligned, in a window and the caller's; the claim's first `24` bytes (`mu`:
    pointer at `8`, length at `16`) and `product`'s header the same; `mu` and `product` `TabW`s. -/
def SumPreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧ InWin env (regs .x10) 32 ∧ env.Owned m (regs .x2) (regs .x10) 32 ∧
    (m.getMem (regs .x10)).toNat % 8 = 0 ∧ InWin env (m.getMem (regs .x10)) 24 ∧
    env.Owned m (regs .x2) (m.getMem (regs .x10)) 24 ∧
    TabW env (m.getMem (m.getMem (regs .x10) + 8#64)) (m.getMem (m.getMem (regs .x10) + 16#64)) ∧
    (m.getMem (regs .x10 + 8#64)).toNat % 8 = 0 ∧ InWin env (m.getMem (regs .x10 + 8#64)) 24 ∧
    env.Owned m (regs .x2) (m.getMem (regs .x10 + 8#64)) 24 ∧
    TabW env (m.getMem (m.getMem (regs .x10 + 8#64) + 8#64)) (m.getMem (m.getMem (regs .x10 + 8#64) + 16#64))

/-- **The total contract**: it returns, writing nothing of its caller's, or ends the run with `a0 = 2`. It does not
    state the sum. -/
def SumSafeT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SumPreT env) (fun _ _ _ _ => True) (Stop := AbortStop)

/-- The saved slots' offsets from `top`: `top - 8` (the return address) down to `top - 88` (`s9`). -/
abbrev offs : List Word :=
  [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
    18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
    18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64]

/-- What the loop keeps of memory: `SavedT.MemOk` with the eleven saved registers' slots. -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (fun _ => False) offs
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24, regs .x25]
    m M

/-- The saved slots lie in the `88` bytes below `top`. -/
theorem slots : SlotsIn 88 offs := slots_le

/-- **`Mem` across a callee** writing nothing of the caller's, from the stack pointer `top - 128`. -/
theorem call_back {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}
    (hf : env.Frame (top + 18446744073709551488#64) (fun _ => False) M X)
    (hk : ∀ a : Word, top + 18446744073709551488#64 ≤ a → X.getMem a = M.getMem a) (hc : X.code = M.code)
    (hs : env.Static X) (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hM : Mem env ret top regs m M) :
    Mem env ret top regs m X :=
  (hM.call_below slots (by omega) hlim (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hf hk hc hs).1

/-- **`Mem` across the five stores** of the inner sum's iterator and the index, at `top - 128` to `top - 96`. -/
theorem iter_ok {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hM : Mem env ret top regs m M) (a b c d e : Word) :
    Mem env ret top regs m (((((M.setMem (top + 18446744073709551488#64) a).setMem (top + 18446744073709551496#64)
      b).setMem (top + 18446744073709551504#64) c).setMem (top + 18446744073709551512#64) d).setMem
      (top + 18446744073709551520#64) e) := by
  have e0 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e1 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e3 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e4 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1 := (hM.slot (F := 128) (a := top + 18446744073709551488#64) slots hlim (by omega) (by omega) (v := a)).1
  have h2 := (h1.slot (F := 128) (a := top + 18446744073709551496#64) slots hlim (by omega) (by omega) (v := b)).1
  have h3 := (h2.slot (F := 128) (a := top + 18446744073709551504#64) slots hlim (by omega) (by omega) (v := c)).1
  have h4 := (h3.slot (F := 128) (a := top + 18446744073709551512#64) slots hlim (by omega) (by omega) (v := d)).1
  exact (h4.slot (F := 128) (a := top + 18446744073709551520#64) slots hlim (by omega) (by omega) (v := e)).1

/-- A word apart from the five stores at `top - 128` to `top - 96`, read through them. -/
theorem rd5 {M : MachineState} {top a v0 v1 v2 v3 v4 : Word} (htop : 128 ≤ top.toNat)
    (ha : a.toNat + 8 ≤ top.toNat - 128 ∨ top.toNat - 88 ≤ a.toNat) :
    (((((M.setMem (top + 18446744073709551488#64) v0).setMem (top + 18446744073709551496#64) v1).setMem
      (top + 18446744073709551504#64) v2).setMem (top + 18446744073709551512#64) v3).setMem
      (top + 18446744073709551520#64) v4).getMem a = M.getMem a := by
  have e0 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e1 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e3 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e4 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

/-- The claim's reference, read back from the inner sum's iterator. -/
theorem rd5_ref {M : MachineState} {top v0 v1 v2 v3 v4 : Word} :
    (((((M.setMem (top + 18446744073709551488#64) v0).setMem (top + 18446744073709551496#64) v1).setMem
      (top + 18446744073709551504#64) v2).setMem (top + 18446744073709551512#64) v3).setMem
      (top + 18446744073709551520#64) v4).getMem (top + 18446744073709551496#64 + 24#64) = v4 := by
  rw [BitVec.add_assoc]; exact MachineState.getMem_setMem_eq

/-- `product`'s cursor after one more element. -/
theorem succ_shl24 (c q : Word) : c <<< 4 + q + 24#64 = (c + 1#64) <<< 4 + q + 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega

/-- The loop's head (instruction 58), `d` indices left before the end `e`: the stack pointer, `s10` and `s11` as at
    the entry, the index `x8`, the bound `x21` (`max(start, len)`: `len`, or the index itself), the claim's
    reference `x22`, `product`'s cursor `x23` (`8` past its element), `x24` the stack pointer, `x25 = 16`, `Mem`. -/
def LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P q lw e b : Word) (d : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551488#64 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧ R .x20 = e ∧ R .x21 = b ∧
    R .x22 = P ∧ R .x24 = top + 18446744073709551488#64 ∧ R .x25 = 16#64 ∧
    (R .x8).toNat < e.toNat ∧ e.toNat - (R .x8).toNat = d ∧ (R .x8).toNat ≤ b.toNat ∧
    (b.toNat = lw.toNat ∨ R .x8 = b) ∧ R .x23 = R .x8 <<< 4 + q + 8#64 ∧ Mem env ret top regs m M

set_option rv_sym.heap true in
/-- **The loop**, from its head: the inner sum's iterator stored and the inner sum called, the index checked, its
    `product` entry times the sum (`E::mul`), then back to the head (one index fewer) or the return. -/
theorem loop_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needM needP : Nat} (hnS : 128 + needS ≤ need) (hnM : 128 + needM ≤ need)
    (hnP : 128 + needP ≤ need)
    (hsum : ESumProjectT.SumSafeT env p L.sumMapFilterRangeUsizeVeHf05a01b5.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {P q lw e b : Word} (haP : P.toNat % 8 = 0) (hwP : InWin env P 24) (hoP : env.Owned m top P 24)
    (htP : TabW env (m.getMem (P + 8#64)) (m.getMem (P + 16#64))) (htq : TabW env q lw) :
    ∀ d R M, LInv env ret top regs m P q lw e b d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv env ret top regs m P q lw e b) fun d R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨-, -, -, h20, h21, h22, -, -, hlt, hd, hb, hb16, h23, hM⟩ := id hI
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have h8 := kept hM (by omega) (a := P + 8#64)
    (by have := hwP.lt; rw [toNat_add_ofNat (by omega)]; rcases hoP.1 with h | h <;> omega)
  have h16 := kept hM (by omega) (a := P + 16#64)
    (by have := hwP.lt; rw [toNat_add_ofNat (by omega)]; rcases hoP.1 with h | h <;> omega)
  have hcl : ∀ (hc : ¬b = R .x8), R .x8 < lw := fun hc => by
    have hne : (R .x8).toNat ≠ b.toNat := fun h => hc (BitVec.eq_of_toNat_eq h).symm
    rcases hb16 with h | h
    · exact BitVec.lt_def.mpr (by omega)
    · exact absurd h.symm hc
  rv_introT hI
  rv_symT hp stop [58] with [hL, hlim] using [hsum, dropPost hmul, hpanic]
  -- the inner sum's `mu`, read through the five stores
  · have hph : (P + 8#64).toNat + 8 ≤ top.toNat - 128 ∨ top.toNat - 88 ≤ (P + 8#64).toNat := by
      have := hM.1.1; have := hM.1.2.1; have := hwP.lt
      rw [toNat_add_ofNat (by omega)]; rcases hoP.1 with hh | hh <;> omega
    have hph' : (P + 16#64).toNat + 8 ≤ top.toNat - 128 ∨ top.toNat - 88 ≤ (P + 16#64).toNat := by
      have := hM.1.1; have := hM.1.2.1; have := hwP.lt
      rw [toNat_add_ofNat (by omega)]; rcases hoP.1 with hh | hh <;> omega
    tnorm; simp only [Tactic.rf]
    rw [rd5_ref, rd5 (by omega) hph, rd5 (by omega) hph', h8, h16]
    exact htP
  -- `product`'s entry, below its length
  · exact (htq.entry' hW (hcl hc)).1.1
  · exact (htq.entry' hW (hcl hc)).1.2
  · exact (htq.entry' hW (hcl hc)).2.1
  · exact (htq.entry' hW (hcl hc)).2.2
  all_goals
    have hM1 := call_back hret1_14 keep1_1 hret1_16 hret1_15 hlim (iter_ok hlim hM _ _ _ _ _)
    have hM2 := call_back hret3_14 keep3_1 hret3_16 hret3_15 hlim hM1
  -- back to the head, one index fewer
  · have hx : (R .x8 + 1#64).toNat = (R .x8).toNat + 1 := toNat_add_ofNat (by omega)
    have hne : (R .x8 + 1#64).toNat ≠ e.toNat := fun h => hc (BitVec.eq_of_toNat_eq h).symm
    have hcb := hcl hc_1
    rw [BitVec.lt_def] at hcb
    refine ih (d - 1) _ _ (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hM2⟩
    all_goals simp only [Tactic.rf]
    · omega
    · omega
    · have hne' : (R .x8).toNat ≠ b.toNat := fun h => hc_1 (BitVec.eq_of_toNat_eq h).symm
      omega
    · exact .inl (hb16.resolve_right fun h => hc_1 h.symm)
    · exact succ_shl24 _ _
  -- the return
  · obtain ⟨-, -, -, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, -⟩ := hM
    refine ⟨?_, hM2.1, hM2.2.2.1, trivial⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, trivial, trivial⟩

set_option rv_sym.heap true in
/-- The empty range: the return from instruction 100. -/
theorem ret_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m) :
    ∀ R M, R .x2 = top + 18446744073709551488#64 → R .x26 = regs .x26 → R .x27 = regs .x27 →
      Mem env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h26 h27 hM
  have hI : R .x2 = top + 18446744073709551488#64 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    Mem env ret top regs m M := ⟨h2, h26, h27, hM⟩
  rv_introT hI
  rv_symT hp with [hlim]

set_option rv_sym.heap true in
/-- **After the prologue** (instruction 24): the iterator's words and `product`'s header read, then the empty range's
    return or the loop from the start (the bound `max(start, len)` either way). -/
theorem entry_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needM needP : Nat} (hnS : 128 + needS ≤ need) (hnM : 128 + needM ≤ need)
    (hnP : 128 + needP ≤ need)
    (hsum : ESumProjectT.SumSafeT env p L.sumMapFilterRangeUsizeVeHf05a01b5.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {a : Word} (haa : a.toNat % 8 = 0) (hwa : InWin env a 32) (hoa : env.Owned m top a 32)
    (haP : (m.getMem a).toNat % 8 = 0) (hwP : InWin env (m.getMem a) 24) (hoP : env.Owned m top (m.getMem a) 24)
    (htP : TabW env (m.getMem (m.getMem a + 8#64)) (m.getMem (m.getMem a + 16#64)))
    (haQ : (m.getMem (a + 8#64)).toNat % 8 = 0) (hwQ : InWin env (m.getMem (a + 8#64)) 24)
    (hoQ : env.Owned m top (m.getMem (a + 8#64)) 24)
    (htQ : TabW env (m.getMem (m.getMem (a + 8#64) + 8#64)) (m.getMem (m.getMem (a + 8#64) + 16#64))) :
    ∀ R M, R .x2 = top + 18446744073709551488#64 → R .x10 = a → R .x26 = regs .x26 → R .x27 = regs .x27 →
      Mem env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 24, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h10 h26 h27 hM
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have hI : R .x2 = top + 18446744073709551488#64 ∧ R .x10 = a ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 :=
    ⟨h2, h10, h26, h27⟩
  have hpack : PLift (Mem env ret top regs m M ∧ env.Owned m top a 32 ∧ env.Owned m top (m.getMem a) 24 ∧
      env.Owned m top (m.getMem (a + 8#64)) 24 ∧ InWin env (m.getMem a) 24 ∧ InWin env (m.getMem (a + 8#64)) 24 ∧
      TabW env (m.getMem (m.getMem a + 8#64)) (m.getMem (m.getMem a + 16#64)) ∧
      TabW env (m.getMem (m.getMem (a + 8#64) + 8#64)) (m.getMem (m.getMem (a + 8#64) + 16#64))) :=
    ⟨⟨hM, hoa, hoP, hoQ, hwP, hwQ, htP, htQ⟩⟩
  clear hM hoa hoP hoQ hwP hwQ htP htQ
  rv_introT hI
  rv_symT hp stop [58, 100] with [hL, hlim]
  all_goals
    obtain ⟨hM, hoa, hoP, hoQ, hwP, hwQ, htP, htQ⟩ := hpack.down
    have hwl := hwa.lt
    have ko : ∀ o : Word, o.toNat + 8 ≤ 32 → M.getMem (a + o) = m.getMem (a + o) := fun o ho =>
      kept hM (by omega) (by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; rcases hoa.1 with h | h <;> omega)
    have k0 : M.getMem a = m.getMem a := by simpa using ko 0#64 (by decide)
    have kQ : ∀ o : Word, o.toNat + 8 ≤ 24 →
        M.getMem (m.getMem (a + 8#64) + o) = m.getMem (m.getMem (a + 8#64) + o) := fun o ho =>
      kept hM (by omega) (by
        have := hwQ.lt
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; rcases hoQ.1 with h | h <;> omega)
  -- the empty range
  · exact ret_ok env p i L hp hk hlim hal hW _ _ rfl rfl rfl hM
  -- `product`'s header
  all_goals try (rw [ko 8#64 (by decide)]; first
    | exact (hwQ.dword_add (x := m.getMem (a + 8#64)) (o := 0) (k := 8) hW haQ (by omega) (by omega) (by omega)).1
    | exact (hwQ.dword_add (x := m.getMem (a + 8#64)) (o := 0) (k := 8) hW haQ (by omega) (by omega) (by omega)).2
    | exact (hwQ.dword_add (x := m.getMem (a + 8#64)) (o := 0) (k := 16) hW haQ (by omega) (by omega) (by omega)).1
    | exact (hwQ.dword_add (x := m.getMem (a + 8#64)) (o := 0) (k := 16) hW haQ (by omega) (by omega) (by omega)).2)
  -- the loop from the start
  all_goals
    rw [ko 8#64 (by decide), kQ 8#64 (by decide), kQ 16#64 (by decide), ko 16#64 (by decide),
      ko 24#64 (by decide), k0] at *
    rw [BitVec.lt_def] at hc_1
  · refine loop_ok env p i L hp hL hnS hnM hnP hsum hmul hpanic hk hstop hstk hal hW haP hwP hoP htP htQ _ _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc_1, rfl, le_rfl, .inr rfl, rfl, hM⟩
  · refine loop_ok env p i L hp hL hnS hnM hnP hsum hmul hpanic hk hstop hstk hal hW haP hwP hoP htP htQ _ _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc_1, rfl, BitVec.le_def.mp hc, .inl rfl, rfl, hM⟩

set_option rv_sym.heap true in
/-- **`verify_layer`'s projected term is total**: the prologue, then `entry_ok`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needM needP : Nat} (hnS : 128 + needS ≤ need) (hnM : 128 + needM ≤ need)
    (hnP : 128 + needP ≤ need)
    (hsum : ESumProjectT.SumSafeT env p L.sumMapFilterRangeUsizeVeHf05a01b5.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP) :
    SumSafeT env p i need := by
  rv_autoT hp stop [24] with [hL]
  rw [hpre_2] at hpre_8 hpre_12 hpre_17
  refine entry_ok env p i L hp hL hnS hnM hnP hsum hmul hpanic hk hstop hpre_3 hpre_20 hpre_21 hpre_6 hpre_7
    ⟨hpre_8, hpre_9⟩ hpre_10 hpre_11 ⟨hpre_12, hpre_13⟩ hpre_14 hpre_15 hpre_16 ⟨hpre_17, hpre_18⟩ hpre_19 _ _ rfl rfl
    rfl rfl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT

end Rv64mc.Proof.Field.ESumRangeT

/-- info: 'Rv64mc.Proof.Field.ESumRangeT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ESumRangeT.total
