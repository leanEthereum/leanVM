/-
  Rv64mc.Proof.Field.ESumBlocksT

  `E::sum` over `self.blocks.iter().zip(&high_weights).map(|(block, &weight)| weight * block_value(block))`
  (`Bytecode::evaluate`'s sum, index 23) is total (`SumSafeT`): passed the iterator by reference (the blocks' and the
  weights' pointers at `+ 0` and `+ 16`, the zip's index and length at `+ 32` and `+ 40`, the reference to
  `block_value`'s capture at `+ 48`), it returns, writing nothing of its caller's, or ends the run with `a0 = 2` where
  the block value does (`ESumBlockT`, an index past `low_weights`). The precondition (`SumPreT`): the iterator's seven
  words 8-byte aligned, in a window and the caller's; the index at most the length; unless they are equal the blocks
  (`24`-byte `Vec` headers) and the weights (`16`-byte `E`s) of the length in windows, 8-byte aligned and the caller's;
  each block from the index on, unless empty, in a window, 8-byte aligned and the caller's, its elements `U16sW`
  (`BlocksW`); the capture's word and the `low_weights` header it names 8-byte aligned, in windows and the caller's,
  the weights a `TabW`. The sum is not stated: no caller's safety reads it.

  The loop is `Total.loop` with the pairs left as the measure. Each pass stores the block value's iterator (the
  block's pointer and end, the capture) at the stack pointer, below the saved registers, and calls the block value
  (`ESumBlockT`) and `E::mul` (its postcondition dropped). The frame (`96` bytes, nine saved registers, the iterator
  at `top - 96`) is `ESumBlockT`'s, whose `Mem`, `call_back`, `iter_ok`, `rd3` and `rd3_ref` it reuses.

  ## Main definitions

  * `BlocksW`, `SumPreT`, `SumSafeT`, `LInv`

  ## Main results

  * `u16sW_keep`, `blk_ok`, `loop_ok`, `total`
-/

import Rv64mc.Proof.Field.ESumBlockT
import Rv64mc.Gen.Tmpl.Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957

namespace Rv64mc.Proof.Field.ESumBlocksT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Proof.Field.KInvT (dropPost)
open Rv64mc.Proof.Field.ESumFormT (kept)
open Rv64mc.Proof.Field.ESumBlockT (U16sW Mem call_back iter_ok rd3 rd3_ref)
open Rv64mc.Gen.Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957 (Link tmpl)

/-- The blocks (`24`-byte `Vec` headers from `a`) from index `i` to `n`: each one's elements, unless none, in a window,
    8-byte aligned and the caller's (at `top`), each element's `u16`s `U16sW`. -/
def BlocksW (env : Env) (m : MachineState) (top a : Word) (i n : Nat) : Prop :=
  ∀ j, i ≤ j → j < n →
    ((m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat = 0 ∨
      InWin env (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64))
          (32 * (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat) ∧
        (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64)).toNat % 8 = 0 ∧
        env.Owned m top (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64))
          (32 * (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat)) ∧
      U16sW env m (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64))
        (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat

/-- The total precondition: the iterator at `x10` (`56` bytes) 8-byte aligned, in a window and the caller's; the
    index (`+ 32`) at most the length (`+ 40`); unless equal, the blocks (`+ 0`) and the weights (`+ 16`) of the length
    in windows, 8-byte aligned and the caller's; the blocks `BlocksW` from the index; the capture (`+ 48`) and the
    `low_weights` header it names 8-byte aligned, in windows and the caller's, the weights a `TabW`. -/
def SumPreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧ InWin env (regs .x10) 56 ∧ env.Owned m (regs .x2) (regs .x10) 56 ∧
    (m.getMem (regs .x10 + 32#64)).toNat ≤ (m.getMem (regs .x10 + 40#64)).toNat ∧
    (m.getMem (regs .x10 + 40#64) = m.getMem (regs .x10 + 32#64) ∨
      InWin env (m.getMem (regs .x10)) (24 * (m.getMem (regs .x10 + 40#64)).toNat) ∧
      (m.getMem (regs .x10)).toNat % 8 = 0 ∧
      env.Owned m (regs .x2) (m.getMem (regs .x10)) (24 * (m.getMem (regs .x10 + 40#64)).toNat) ∧
      InWin env (m.getMem (regs .x10 + 16#64)) (16 * (m.getMem (regs .x10 + 40#64)).toNat) ∧
      (m.getMem (regs .x10 + 16#64)).toNat % 8 = 0 ∧
      env.Owned m (regs .x2) (m.getMem (regs .x10 + 16#64)) (16 * (m.getMem (regs .x10 + 40#64)).toNat)) ∧
    BlocksW env m (regs .x2) (m.getMem (regs .x10)) (m.getMem (regs .x10 + 32#64)).toNat
      (m.getMem (regs .x10 + 40#64)).toNat ∧
    (m.getMem (regs .x10 + 48#64)).toNat % 8 = 0 ∧ InWin env (m.getMem (regs .x10 + 48#64)) 8 ∧
    env.Owned m (regs .x2) (m.getMem (regs .x10 + 48#64)) 8 ∧
    (m.getMem (m.getMem (regs .x10 + 48#64))).toNat % 8 = 0 ∧
    InWin env (m.getMem (m.getMem (regs .x10 + 48#64))) 24 ∧
    env.Owned m (regs .x2) (m.getMem (m.getMem (regs .x10 + 48#64))) 24 ∧
    TabW env (m.getMem (m.getMem (m.getMem (regs .x10 + 48#64)) + 8#64))
      (m.getMem (m.getMem (m.getMem (regs .x10 + 48#64)) + 16#64))

/-- **The total contract**: it returns, writing nothing of its caller's, or ends the run with `a0 = 2`. It does not
    state the sum. -/
def SumSafeT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SumPreT env) (fun _ _ _ _ => True) (Stop := AbortStop)

/-- `U16sW` of a memory agreeing on the elements' bytes. -/
theorem u16sW_keep {env : Env} {m M : MachineState} {q : Word} {n : Nat} (hq : q.toNat + 32 * n < 2 ^ 64)
    (hk : ∀ b : Word, q.toNat ≤ b.toNat → b.toNat + 8 ≤ q.toNat + 32 * n → M.getMem b = m.getMem b)
    (h : U16sW env m q n) : U16sW env M q n := by
  intro j hj
  have e : ∀ c : Nat, c < 32 → (q + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 c).toNat = q.toNat + 32 * j + c :=
    fun c hc => by rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e16 := e 16 (by omega)
  have e24 := e 24 (by omega)
  rw [hk _ (by omega) (by omega), hk _ (by omega) (by omega)]
  exact h j hj

/-- The loop's head (instruction 30), `d` pairs left, the pair `j = n - d` next: the stack pointer, `s8` to `s11` as
    at the entry, the `low_weights` header `x20`, the count `x21`, the weight's cursor `x22` (`8` past it) and the
    block's `x23` (`16` past it), `Mem`. -/
def LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (a w h : Word) (i n d : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551520#64 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧
    R .x27 = regs .x27 ∧ R .x20 = h ∧ (R .x21).toNat = d ∧ (R .x22).toNat = w.toNat + 8 + 16 * (n - d) ∧
    (R .x23).toNat = a.toNat + 16 + 24 * (n - d) ∧ 1 ≤ d ∧ d + i ≤ n ∧ Mem env ret top regs m M

/-- **Block `j`'s header**, read through `Mem` at its last word `x`: its pointer and length the entry's, their end as
    a number, and `BlocksW`'s facts. -/
theorem blk_ok {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {a x : Word} {i n j : Nat}
    (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hwa : InWin env a (24 * n))
    (hoa : env.Owned m top a (24 * n)) (hbs : BlocksW env m top a i n) (hij : i ≤ j) (hjn : j < n)
    (hx : x.toNat = a.toNat + 16 + 24 * j) :
    M.getMem (x + 18446744073709551608#64) = m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64) ∧
      M.getMem x = m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64) ∧
      (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64) +
        m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64) <<< 5).toNat =
        (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64)).toNat +
          32 * (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat ∧
      ((m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat = 0 ∨
        InWin env (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64))
            (32 * (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat) ∧
          (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64)).toNat % 8 = 0 ∧
          env.Owned m top (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64))
            (32 * (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat)) ∧
      U16sW env m (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64))
        (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat := by
  have hwl := hwa.lt
  have hlay := env.layout
  have ej : (a + BitVec.ofNat 64 (24 * j)).toNat = a.toNat + 24 * j := toNat_add_ofNat (by omega)
  have a8 : x + 18446744073709551608#64 = a + BitVec.ofNat 64 (24 * j) + 8#64 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_add, ej, hx]; simp only [BitVec.toNat_ofNat]; omega)
  have a16 : x = a + BitVec.ofNat 64 (24 * j) + 16#64 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, ej, hx]; simp only [BitVec.toNat_ofNat]; omega)
  obtain ⟨hlen, hus⟩ := hbs j hij hjn
  refine ⟨?_, ?_, ?_, hlen, hus⟩
  · rw [a8]; exact kept hM (by omega) (by rw [toNat_add_ofNat (by omega), ej]; rcases hoa.1 with h | h <;> omega)
  · rw [a16]; exact kept hM (by omega) (by rw [toNat_add_ofNat (by omega), ej]; rcases hoa.1 with h | h <;> omega)
  · rcases hlen with h0 | ⟨hw, -⟩
    · have : m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64) = 0#64 := BitVec.eq_of_toNat_eq h0
      rw [this]; simp
    · have := hw.lt
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- The block's pointer, read back from the block value's iterator. -/
theorem rd3_0 {M : MachineState} {top x y z : Word} :
    (((M.setMem (top + 18446744073709551520#64) x).setMem (top + 18446744073709551528#64) y).setMem
      (top + 18446744073709551536#64) z).getMem (top + 18446744073709551520#64) = x := by
  rw [MachineState.getMem_setMem_ne (by bv_omega),
    MachineState.getMem_setMem_ne (by bv_omega),
    MachineState.getMem_setMem_eq]

/-- The block's end, read back from the block value's iterator. -/
theorem rd3_8 {M : MachineState} {top x y z : Word} :
    (((M.setMem (top + 18446744073709551520#64) x).setMem (top + 18446744073709551528#64) y).setMem
      (top + 18446744073709551536#64) z).getMem (top + 18446744073709551520#64 + 8#64) = y := by
  have e : top + 18446744073709551520#64 + 8#64 = top + 18446744073709551528#64 := by rw [BitVec.add_assoc]; rfl
  rw [e, MachineState.getMem_setMem_ne (by bv_omega),
    MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **The loop**, from its head: block `j`'s pointer and end, the block value over it, the weight times it
    (`E::mul`), then back to the head (one pair fewer) or the return. -/
theorem loop_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needM : Nat} (hnS : 96 + needS ≤ need) (hnM : 96 + needM ≤ need)
    (hsum : ESumBlockT.SumSafeT env p L.sumMapIterTKVecU16EEvaluH09540813.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {a w h : Word} {i0 n : Nat} (hwa : InWin env a (24 * n)) (haa : a.toNat % 8 = 0) (hoa : env.Owned m top a (24 * n))
    (hww : InWin env w (16 * n)) (haw : w.toNat % 8 = 0) (how : env.Owned m top w (16 * n))
    (hbs : BlocksW env m top a i0 n) (hah : h.toNat % 8 = 0) (hwh : InWin env h 24) (hoh : env.Owned m top h 24)
    (htab : TabW env (m.getMem (h + 8#64)) (m.getMem (h + 16#64))) :
    ∀ d R M, LInv env ret top regs m a w h i0 n d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 60, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv env ret top regs m a w h i0 n) fun d R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, h20, h21, h22, h23, hd1, hdn, hM⟩ := id hI
  have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  have hwl := hwa.lt
  have hwwl := hww.lt
  have hnx := hM.1.2.1
  have hnm := hM.1.1
  have hhe := hW.heapEnd_le
  have k8 : M.getMem (R .x22 + 18446744073709551608#64) = m.getMem (R .x22 + 18446744073709551608#64) :=
    kept hM (by omega) (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; rcases how.1 with h | h <;> omega)
  have k0 : M.getMem (R .x22) = m.getMem (R .x22) :=
    kept hM (by omega) (by rcases how.1 with h | h <;> omega)
  have hj : i0 ≤ n - d ∧ n - d < n := ⟨by omega, by omega⟩
  obtain ⟨b8, b16, bE, bW, bU⟩ := blk_ok hM hlim hwa hoa hbs hj.1 hj.2 h23
  replace hoa : True → env.Owned m top a (24 * n) := fun _ => hoa
  replace how : True → env.Owned m top w (16 * n) := fun _ => how
  replace hbs : True → BlocksW env m top a i0 n := fun _ => hbs
  replace htab : True → TabW env (m.getMem (h + 8#64)) (m.getMem (h + 16#64)) := fun _ => htab
  replace bW := fun (_ : True) => bW
  replace bU := fun (_ : True) => bU
  rv_introT hI
  rv_symT hp stop [60] with [hL, hlim] using [hsum, dropPost hmul]
  all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try rw [rd3_0]
  all_goals try rw [rd3_8]
  all_goals try rw [b8, b16]
  -- the block value's precondition
  · rw [bE]; omega
  · rw [bE]; omega
  · rcases bW trivial with h0 | ⟨hw, ha8, ho8⟩
    · refine .inl ?_
      rw [BitVec.eq_of_toNat_eq (h0.trans (by rfl) : _ = (0#64).toNat)]; simp
    · refine .inr ⟨by rw [bE]; simpa using hw, ha8, ?_⟩
      have hn3 : env.next (((M.setMem (top + 18446744073709551520#64) (m.getMem (a + BitVec.ofNat 64 (24 * (n - d)) +
          8#64))).setMem (top + 18446744073709551528#64) (m.getMem (a + BitVec.ofNat 64 (24 * (n - d)) + 8#64) +
          m.getMem (a + BitVec.ofNat 64 (24 * (n - d)) + 16#64) <<< 5)).setMem (top + 18446744073709551536#64) h) =
          env.next M := rd3 (by omega) (.inl (by omega))
      have e520 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have := hw.lt
      refine ⟨?_, by rw [bE]; omega⟩
      rw [hn3, bE, e520]
      rcases ho8.1 with h' | h' <;> omega
  · rw [bE, show ((m.getMem (a + BitVec.ofNat 64 (24 * (n - d)) + 8#64)).toNat +
        32 * (m.getMem (a + BitVec.ofNat 64 (24 * (n - d)) + 16#64)).toNat -
        (m.getMem (a + BitVec.ofNat 64 (24 * (n - d)) + 8#64)).toNat) / 32 =
        (m.getMem (a + BitVec.ofNat 64 (24 * (n - d)) + 16#64)).toNat by omega]
    have hq : (m.getMem (a + BitVec.ofNat 64 (24 * (n - d)) + 8#64)).toNat +
        32 * (m.getMem (a + BitVec.ofNat 64 (24 * (n - d)) + 16#64)).toNat < 2 ^ 64 := by
      rcases bW trivial with h0 | ⟨hw, -⟩
      · rw [h0]; omega
      · exact hw.lt
    refine u16sW_keep hq (fun b hb1 hb2 => ?_) (bU trivial)
    rcases bW trivial with h0 | ⟨-, -, ho8⟩
    · omega
    · rw [rd3 (by omega) (by rcases ho8.1 with h' | h' <;> omega)]
      exact kept hM (by omega) (by rcases ho8.1 with h' | h' <;> omega)
  · have hph : h.toNat + 24 ≤ top.toNat - 96 ∨ top.toNat - 72 ≤ h.toNat := by
      rcases hoh.1 with hh | hh <;> omega
    have := hwh.lt
    rw [rd3_ref, rd3 (by omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      rd3 (by omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      kept hM (by omega) (a := h + 8#64) (by rw [toNat_add_ofNat (by omega)]; rcases hoh.1 with h | h <;> omega),
      kept hM (by omega) (a := h + 16#64) (by rw [toNat_add_ofNat (by omega)]; rcases hoh.1 with h | h <;> omega)]
    exact htab trivial
  all_goals
    have hM1 := call_back hret1_14 keep1_1 hret1_16 hret1_15 hlim (iter_ok hlim hM _ _ _)
    have hM2 := call_back hret2_14 keep2_1 hret2_16 hret2_15 hlim hM1
  -- back to the head, one pair fewer
  · have hd2 : 2 ≤ d := Nat.le_of_not_lt fun h' => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, h21]; simp only [BitVec.toNat_ofNat]; omega))
    refine ih (d - 1) _ _ (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, by omega, by omega, hM2⟩
    all_goals simp only [Tactic.rf]
    · rw [BitVec.toNat_add, h21]; simp only [BitVec.toNat_ofNat]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
  -- the return
  · obtain ⟨-, -, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, -⟩ := hM
    refine ⟨?_, hM2.1, hM2.2.2.1, trivial⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, trivial, trivial, trivial, trivial⟩

set_option rv_sym.heap true in
/-- **`Bytecode::evaluate`'s sum is total**: none when the zip is empty, else the loop from its index. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needM : Nat} (hnS : 96 + needS ≤ need) (hnM : 96 + needM ≤ need)
    (hsum : ESumBlockT.SumSafeT env p L.sumMapIterTKVecU16EEvaluH09540813.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM) :
    SumSafeT env p i need := by
  rv_autoT hp stop [2] with [hL]
  replace hpre_11 := fun (_ : True) => hpre_11
  replace hpre_12 := fun (_ : True) => hpre_12
  replace hpre_18 := fun (_ : True) => hpre_18
  replace hpre_19 := fun (_ : True) => hpre_19
  replace hpre_21 := fun (_ : True) => hpre_21
  rv_symT hp stop [60] with [hL, (by omega : env.stackLimit.toNat + 96 ≤ top.toNat)]
  have hlay := env.layout
  have hne : (m.getMem (regs .x10 + 32#64)).toNat ≠ (m.getMem (regs .x10 + 40#64)).toNat :=
    fun h => hc (BitVec.eq_of_toNat_eq h.symm)
  obtain ⟨hwa, haa, hoa, hww, haw, how⟩ := (hpre_11 trivial).resolve_left hc
  have hwal := hwa.lt
  have hwwl := hww.lt
  rw [hpre_2] at hoa how
  have hbs := hpre_12 trivial
  have hoh : env.Owned m (regs .x2) _ 24 := ⟨hpre_19 trivial, hpre_20⟩
  rw [hpre_2] at hbs hoh
  have s4 : ∀ x : Word, 16 * x.toNat < 2 ^ 64 → (x <<< 4).toNat = 16 * x.toNat := fun x hx => by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have s3 : ∀ x : Word, 8 * x.toNat < 2 ^ 64 → (x <<< 3).toNat = 8 * x.toNat := fun x hx => by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  refine loop_ok env p i L hp hL hnS hnM hsum hmul hk hstop hpre_3 hpre_22 hpre_23 hwa haa hoa hww haw how hbs
    hpre_17 (hpre_18 trivial) hoh (hpre_21 trivial) ((m.getMem (regs .x10 + 40#64)).toNat -
      (m.getMem (regs .x10 + 32#64)).toNat) _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, by omega, by omega, ?_⟩
  · simp only [Tactic.rf]; rw [BitVec.toNat_sub]; omega
  · simp only [Tactic.rf]
    rw [BitVec.toNat_add, BitVec.toNat_add, s4 _ (by omega)]; simp only [BitVec.toNat_ofNat]; omega
  · simp only [Tactic.rf]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, s4 _ (by omega), s3 _ (by omega)]
    simp only [BitVec.toNat_ofNat]; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT

end Rv64mc.Proof.Field.ESumBlocksT

/-- info: 'Rv64mc.Proof.Field.ESumBlocksT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ESumBlocksT.total
