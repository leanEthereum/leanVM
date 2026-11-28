/-
  Rv64mc.Proof.Field.ESumRangeB

  `E::sum` over `(0..PRODUCT_BITS).map(|c| E::sum(RMFE_PROJECT's filter at c) * product[c])` (`verify_layer`'s
  projected term, 32) never aborts where the range ends within `product` and `mu` holds at least `16` entries
  (`SumSafeB`): `ESumRangeT.SumSafeT` with no stopping set, under `SumPreB`, `ESumRangeT.SumPreT`, those two
  bounds and the two buffers `Placed` (for `HoldsT.within`). The bound against `product` refutes its bounds check
  (the code compares the index with `max(start, len)`, which is `len` on a nonempty range within it); `mu`'s and the
  inner iterator's (`(0..16)`, the claim, `c` in the frame) give the inner sum's precondition with no abort
  (`ESumProjectB.SumPreB`, its part beyond `SumPreT` sealed as `Extra`). The proof is `ESumRangeT`'s, the loop's
  invariant with the bound `len` (`LInvB`). It does not allocate.

  ## Main definitions

  * `SumPreB`, `SumSafeB`, `Extra`, `LInvB`

  ## Main results

  * `loop_ok`, `entry_ok`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Field.ESumRangeT
import Rv64mc.Proof.Field.ESumProjectB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Field.ESumRangeB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Field.ESumWinT (TabW succ_shl8)
open Rv64mc.Proof.Field.KInvT (dropPost)
open Rv64mc.Proof.Field.ESumFormT (kept)
open Rv64mc.Proof.Field.ESumRangeT (SumPreT Mem LInv call_back iter_ok rd5 rd5_ref succ_shl24 ret_ok slots)
open Rv64mc.Gen.Verifier.Field.E.SumMapRangeUsizeVerifyLayerClosure0 (Link tmpl)

/-- The range's end within `product`, `mu` at least `16` long, both buffers `Placed`. -/
def Room (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  (m.getMem (regs .x10 + 24#64)).toNat ≤ (m.getMem (m.getMem (regs .x10 + 8#64) + 16#64)).toNat ∧
    16 ≤ (m.getMem (m.getMem (regs .x10) + 16#64)).toNat ∧
    Placed env m (m.getMem (m.getMem (regs .x10) + 8#64)) (16 * (m.getMem (m.getMem (regs .x10) + 16#64)).toNat) ∧
    ((m.getMem (m.getMem (regs .x10 + 8#64) + 16#64)).toNat = 0 ∨
      Placed env m (m.getMem (m.getMem (regs .x10 + 8#64) + 8#64))
        (16 * (m.getMem (m.getMem (regs .x10 + 8#64) + 16#64)).toNat))

/-- The precondition with no abort: `SumPreT` and `Room`. -/
def SumPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreT env regs m ∧ Room env regs m

/-- **The contract with no abort**: it returns, writing nothing of its caller's. -/
def SumSafeB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SumPreB env) (fun _ _ _ _ => True)

/-- The inner sum's precondition beyond `ESumProjectT.SumPreT`, sealed so that the executor leaves it as one goal. -/
@[irreducible] def Extra (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  ESumProjectB.Bound regs m ∧
    Placed env m (regs .x10) 32 ∧ Placed env m (m.getMem (regs .x10)) 8 ∧
    Placed env m (m.getMem (regs .x10 + 24#64)) 24 ∧
    ((m.getMem (m.getMem (regs .x10 + 24#64) + 16#64)).toNat = 0 ∨
      Placed env m (m.getMem (m.getMem (regs .x10 + 24#64) + 8#64))
        (16 * (m.getMem (m.getMem (regs .x10 + 24#64) + 16#64)).toNat))

/-- The inner sum with no abort, its precondition's part beyond `SumPreT` sealed. -/
theorem inner_sealed {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ESumProjectB.SumSafeB env p i need) :
    HoldsT env p i need (fun regs m => ESumProjectT.SumPreT env regs m ∧ Extra env regs m) (fun _ _ _ _ => True) := by
  unfold Extra; exact h

/-- `LInv` with the bound `len`. -/
def LInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P q lw e b : Word) (d : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env ret top regs m P q lw e b d R M ∧ b.toNat = lw.toNat

/-- The five stores of the inner sum's iterator keep `NEXT`, and its words read back. -/
theorem five {env : Env} {M : MachineState} {top v0 v1 v2 v3 v4 : Word}
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) :
    let M5 := ((((M.setMem (top + 18446744073709551488#64) v0).setMem (top + 18446744073709551496#64) v1).setMem
      (top + 18446744073709551504#64) v2).setMem (top + 18446744073709551512#64) v3).setMem
      (top + 18446744073709551520#64) v4
    env.next M5 = env.next M ∧ M5.getMem (top + 18446744073709551496#64) = v1 ∧
      M5.getMem (top + 18446744073709551496#64 + 16#64) = v3 := by
  intro M5
  have hlay := env.layout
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
  have s16 : top + 18446744073709551496#64 + 16#64 = top + 18446744073709551512#64 := by
    rw [BitVec.add_assoc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [M5]
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega),
      Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
  · simp only [M5]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · simp only [M5, s16]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

/-- `Placed` at a memory whose `NEXT` is no lower. -/
theorem placed_mono {env : Env} {m M : MachineState} {a : Word} {n : Nat} (h : Placed env m a n)
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : Placed env M a n :=
  h.imp (fun h => by omega) id

set_option rv_sym.heap true in
/-- **The loop**, from its head: the inner sum's iterator stored and the inner sum called, the index checked, its
    `product` entry times the sum (`E::mul`), then back to the head (one index fewer) or the return. -/
theorem loop_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needM needP : Nat} (hnS : 128 + needS ≤ need) (hnM : 128 + needM ≤ need)
    (hnP : 128 + needP ≤ need)
    (hsum : ESumProjectB.SumSafeB env p L.sumMapFilterRangeUsizeVeHf05a01b5.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {P q lw e b : Word} (haP : P.toNat % 8 = 0) (hwP : InWin env P 24) (hoP : env.Owned m top P 24)
    (htP : TabW env (m.getMem (P + 8#64)) (m.getMem (P + 16#64))) (htq : TabW env q lw)
    (hel : e.toNat ≤ lw.toNat) (hmu : 16 ≤ (m.getMem (P + 16#64)).toNat)
    (hmuP : Placed env m (m.getMem (P + 8#64)) (16 * (m.getMem (P + 16#64)).toNat)) :
    ∀ d R M, LInvB env ret top regs m P q lw e b d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvB env ret top regs m P q lw e b) fun d R M hI' ih => ?_
  obtain ⟨hI, hbl⟩ := hI'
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
  rv_symT hp stop [58] with [hL, hlim] using [inner_sealed hsum, dropPost hmul, hpanic]
  -- the inner sum's `mu`, read through the five stores
  all_goals
    have hph : (P + 8#64).toNat + 8 ≤ top.toNat - 128 ∨ top.toNat - 88 ≤ (P + 8#64).toNat := by
      have := hM.1.1; have := hM.1.2.1; have := hwP.lt
      rw [toNat_add_ofNat (by omega)]; rcases hoP.1 with hh | hh <;> omega
    have hph' : (P + 16#64).toNat + 8 ≤ top.toNat - 128 ∨ top.toNat - 88 ≤ (P + 16#64).toNat := by
      have := hM.1.1; have := hM.1.2.1; have := hwP.lt
      rw [toNat_add_ofNat (by omega)]; rcases hoP.1 with hh | hh <;> omega
  · tnorm; simp only [Tactic.rf]
    rw [rd5_ref, rd5 (by omega) hph, rd5 (by omega) hph', h8, h16]
    exact htP
  -- the inner sum's precondition beyond `SumPreT`: the range `(0..16)` within `mu`, the iterator and `c` in the
  -- frame, the claim and `mu` placed before
  · unfold Extra ESumProjectB.Bound
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    obtain ⟨hn5, r1, r3⟩ := five (env := env) (M := M) (v0 := R .x8) (v1 := top + 18446744073709551488#64)
      (v2 := 0#64) (v3 := 16#64) (v4 := P) hlim
    have hnm := hM.1.1
    rw [r1, r3, rd5_ref, rd5 (by omega) hph, rd5 (by omega) hph', h8, h16]
    have e0 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e1 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨⟨by simp, by simpa using hmu⟩, .of_stack (by omega), .of_stack (by omega), ?_, .inr ?_⟩
    · unfold Placed; rw [hn5]; rcases hoP.1 with h | h <;> omega
    · exact placed_mono hmuP (by rw [hn5]; exact hnm)
  -- `product`'s bounds check: the index is below the end, within `product`
  · intro _ _ _ _ _ _
    exfalso
    have := congrArg BitVec.toNat hc
    omega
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
    refine ih (d - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hM2⟩, hbl⟩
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
/-- **After the prologue** (instruction 24): the iterator's words and `product`'s header read, then the empty range's
    return or the loop from the start (the bound `max(start, len)` either way). -/
theorem entry_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needM needP : Nat} (hnS : 128 + needS ≤ need) (hnM : 128 + needM ≤ need)
    (hnP : 128 + needP ≤ need)
    (hsum : ESumProjectB.SumSafeB env p L.sumMapFilterRangeUsizeVeHf05a01b5.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {a : Word} (haa : a.toNat % 8 = 0) (hwa : InWin env a 32) (hoa : env.Owned m top a 32)
    (haP : (m.getMem a).toNat % 8 = 0) (hwP : InWin env (m.getMem a) 24) (hoP : env.Owned m top (m.getMem a) 24)
    (htP : TabW env (m.getMem (m.getMem a + 8#64)) (m.getMem (m.getMem a + 16#64)))
    (haQ : (m.getMem (a + 8#64)).toNat % 8 = 0) (hwQ : InWin env (m.getMem (a + 8#64)) 24)
    (hoQ : env.Owned m top (m.getMem (a + 8#64)) 24)
    (htQ : TabW env (m.getMem (m.getMem (a + 8#64) + 8#64)) (m.getMem (m.getMem (a + 8#64) + 16#64)))
    (hel : (m.getMem (a + 24#64)).toNat ≤ (m.getMem (m.getMem (a + 8#64) + 16#64)).toNat)
    (hmu : 16 ≤ (m.getMem (m.getMem a + 16#64)).toNat)
    (hmuP : Placed env m (m.getMem (m.getMem a + 8#64)) (16 * (m.getMem (m.getMem a + 16#64)).toNat)) :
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
  · -- the start at or past `product`'s length: refuted, the end is within it
    exfalso
    rw [BitVec.lt_def] at hc
    omega
  · refine loop_ok env p i L hp hL hnS hnM hnP hsum hmul hpanic hk hstk hal hW haP hwP hoP htP htQ hel hmu hmuP _ _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc_1, rfl, BitVec.le_def.mp hc, .inl rfl, rfl, hM⟩, rfl⟩


set_option rv_sym.heap true in
/-- **`verify_layer`'s projected term never aborts** under `Room`: the prologue, then `entry_ok`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needM needP : Nat} (hnS : 128 + needS ≤ need) (hnM : 128 + needM ≤ need)
    (hnP : 128 + needP ≤ need)
    (hsum : ESumProjectB.SumSafeB env p L.sumMapFilterRangeUsizeVeHf05a01b5.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP) :
    SumSafeB env p i need := by
  rv_autoT hp stop [24] with [hL]
  rw [hpre_2] at hpre_8 hpre_12 hpre_17
  refine entry_ok env p i L hp hL hnS hnM hnP hsum hmul hpanic hk hpre_3 hpre_24 hpre_25 hpre_6 hpre_7
    ⟨hpre_8, hpre_9⟩ hpre_10 hpre_11 ⟨hpre_12, hpre_13⟩ hpre_14 hpre_15 hpre_16 ⟨hpre_17, hpre_18⟩ hpre_19 hpre_20
    hpre_21 hpre_22 _ _ rfl rfl rfl rfl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT


/-- `SumPreB` at a heap end no lower than `NEXT`: the iterator, the claim and `product`'s header the caller's
    (`Owned`), both buffers `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (SumPreB env) ret top regs m)
    (hle : (env.next m).toNat + 0 = hE.toNat) : SumPreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨a1, w1, o1, a2, w2, o2, t2, a3, w3, o3, t3⟩, ⟨r1, r2, r3, r4⟩⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  have hle' : (env.next m).toNat ≤ hE.toNat := by omega
  have tl : ∀ {q l : Word}, TabW env q l → (l.toNat = 0 ∨ Placed env m q (16 * l.toNat)) →
      TabW (env.lowerHeap hE) q l := fun ht hp => by
    rcases ht with h0 | ⟨hw, ha⟩
    · exact .inl h0
    rcases hp with h0 | hp
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw hp hn hle', ha⟩
  exact ⟨⟨a1, Multilinear.OwnSliceB.inWin_lower w1 o1 hlim hn hle', o1, a2,
    Multilinear.OwnSliceB.inWin_lower w2 o2 hlim hn hle', o2, tl t2 (.inr r3), a3,
    Multilinear.OwnSliceB.inWin_lower w3 o3 hlim hn hle', o3, tl t3 r4⟩, ⟨r1, r2, r3, r4⟩⟩

end Rv64mc.Proof.Field.ESumRangeB

/-- info: 'Rv64mc.Proof.Field.ESumRangeB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ESumRangeB.total
