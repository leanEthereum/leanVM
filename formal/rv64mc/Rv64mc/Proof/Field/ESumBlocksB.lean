/-
  Rv64mc.Proof.Field.ESumBlocksB

  `Bytecode::evaluate`'s sum over its blocks (23) never aborts where every position of every member of every block
  from the index on is below `low_weights`' length (`SumSafeB`): `ESumBlocksT.SumSafeT` with no stopping set, under
  `SumPreB`, `ESumBlocksT.SumPreT` and `PosW`: each block's members `BytecodeOkB.PositionsOk` below that length and
  their positions the caller's (`ESumBlockB.PosOwned`). The proof is `ESumBlocksT`'s, the block value taken with its
  contract with no abort (`ESumBlockB.SumSafeB`), whose precondition's new conjuncts are `PosW`'s at the block, read
  through the frame's stores (`posW_keep`). It does not allocate.

  ## Main definitions

  * `PosW`, `SumPreB`, `SumSafeB`

  ## Main results

  * `pos_keep`, `PosW.keep`, `blk_pos`, `loop_ok`, `total`
-/

import Rv64mc.Proof.Field.ESumBlockB

namespace Rv64mc.Proof.Field.ESumBlocksB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Proof.Field.KInvT (dropPost)
open Rv64mc.Proof.Field.ESumFormT (kept)
open Rv64mc.Proof.Field.ESumBlockT (U16sW Mem call_back iter_ok rd3 rd3_ref)
open Rv64mc.Proof.Field.ESumBlocksT (BlocksW SumPreT LInv blk_ok rd3_0 rd3_8 u16sW_keep)
open Rv64mc.Proof.Field.ESumBlockB (PosOwned kept_lt)
open Rv64mc.Proof.Bytecode.BytecodeOkB (PositionsOk)
open Rv64mc.Gen.Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957 (Link tmpl)

/-- The blocks (`24`-byte `Vec` headers from `a`) from index `i` to `n`: each one's members' positions below `bound`
    and the caller's (at `top`). -/
def PosW (env : Env) (m : MachineState) (top a : Word) (i n bound : Nat) : Prop :=
  ∀ j, i ≤ j → j < n →
    PositionsOk m (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64))
      (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat bound ∧
    PosOwned env m top (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64))
      (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat

/-- The precondition with no abort: `SumPreT` and `PosW` from the index, below `low_weights`' length. -/
def SumPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreT env regs m ∧
    PosW env m (regs .x2) (m.getMem (regs .x10)) (m.getMem (regs .x10 + 32#64)).toNat
      (m.getMem (regs .x10 + 40#64)).toNat (m.getMem (m.getMem (m.getMem (regs .x10 + 48#64)) + 16#64)).toNat

/-- **The contract with no abort**: it returns, writing nothing of its caller's. -/
def SumSafeB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SumPreB env) (fun _ _ _ _ => True)

/-- **`PositionsOk` and `PosOwned` of `n` members kept** by a memory agreeing on every word starting below `NEXT` at
    `m` or at or above `top`, `NEXT` no lower, for a stack pointer no higher. -/
theorem pos_keep {env : Env} {m M : MachineState} {top top' q : Word} {n bound : Nat} (hal : top.toNat % 8 = 0)
    (hk : ∀ b : Word, b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat → M.getMem b = m.getMem b)
    (hn : (env.next m).toNat ≤ (env.next M).toNat) (ht : top'.toNat ≤ top.toNat)
    (hoq : n = 0 ∨ env.Owned m top q (32 * n)) (hpo : PosOwned env m top q n) (h : PositionsOk m q n bound) :
    PositionsOk M q n bound ∧ PosOwned env M top' q n := by
  rcases hoq with h0 | hoq
  · subst h0; exact ⟨fun e he => absurd he (Nat.not_lt_zero _), fun e he => absurd he (Nat.not_lt_zero _)⟩
  have hl := hoq.2
  have w : ∀ e, e < n → ∀ c : Nat, c < 32 →
      M.getMem (q + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 c) =
        m.getMem (q + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 c) := fun e he c hc => by
    have : (q + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 c).toNat = q.toNat + 32 * e + c := by
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    exact hk _ (by rcases hoq.1 with h' | h' <;> omega)
  refine ⟨fun e he t ht' => ?_, fun e he => ?_⟩
  · have k16 := w e he 16 (by omega)
    have k24 := w e he 24 (by omega)
    rw [k24] at ht'
    rw [k16]
    have ho := hpo e he
    have hlt := ho.2
    have ea : (m.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64) + BitVec.ofNat 64 (2 * t)).toNat =
        (m.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64)).toNat + 2 * t := toNat_add_ofNat (by omega)
    have hal8 := toNat_alignToDword (m.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64) + BitVec.ofNat 64 (2 * t))
    rw [ea] at hal8
    rw [MachineState.getHalfword, hk _ (by rcases ho.1 with h' | h' <;> omega), ← MachineState.getHalfword]
    exact h e he t ht'
  · have k16 := w e he 16 (by omega)
    have k24 := w e he 24 (by omega)
    rw [k16, k24]
    have ho := hpo e he
    exact ⟨ho.1.imp (fun h' => by omega) (fun h' => by omega), ho.2⟩

/-- **`PosW` kept** by a memory agreeing on every word starting below `NEXT` at `m` or at or above `top`, `NEXT` no
    lower, for a stack pointer no higher. -/
theorem PosW.keep {env : Env} {m M : MachineState} {top top' a : Word} {i n bound : Nat} (hal : top.toNat % 8 = 0)
    (h : PosW env m top a i n bound) (hbs : BlocksW env m top a i n) (hoa : env.Owned m top a (24 * n))
    (hk : ∀ b : Word, b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat → M.getMem b = m.getMem b)
    (hn : (env.next m).toNat ≤ (env.next M).toNat) (ht : top'.toNat ≤ top.toNat) : PosW env M top' a i n bound := by
  intro j hij hjn
  have hl := hoa.2
  have e : ∀ c : Nat, c < 24 → (a + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 c).toNat = a.toNat + 24 * j + c :=
    fun c hc => by rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have k8 : M.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64) = m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64) :=
    hk _ (by have := e 8 (by omega); rcases hoa.1 with h' | h' <;> omega)
  have k16 : M.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64) = m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64) :=
    hk _ (by have := e 16 (by omega); rcases hoa.1 with h' | h' <;> omega)
  rw [k8, k16]
  obtain ⟨hp, ho⟩ := h j hij hjn
  refine pos_keep hal hk hn ht ?_ ho hp
  rcases (hbs j hij hjn).1 with h0 | ⟨-, -, h3⟩
  · exact .inl h0
  · exact .inr h3

/-- **The block value's new conjuncts at its call**: block `j`'s members (from `q`, `l` of them) through `Mem` and
    the block value's iterator's stores, below the length word of the weights' header `h`. -/
theorem blk_pos {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {h q l : Word}
    (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hwh : InWin env h 24) (hoh : env.Owned m top h 24) (h16 : M.getMem (h + 16#64) = m.getMem (h + 16#64))
    (hE : (q + l <<< 5).toNat = q.toNat + 32 * l.toNat) (hq : l.toNat = 0 ∨ env.Owned m top q (32 * l.toNat))
    (hp : PositionsOk m q l.toNat (m.getMem (h + 16#64)).toNat) (ho : PosOwned env m top q l.toNat) :
    PositionsOk (((M.setMem (top + 18446744073709551520#64) q).setMem (top + 18446744073709551528#64)
        (q + l <<< 5)).setMem (top + 18446744073709551536#64) h) q (((q + l <<< 5).toNat - q.toNat) / 32)
      ((((M.setMem (top + 18446744073709551520#64) q).setMem (top + 18446744073709551528#64)
        (q + l <<< 5)).setMem (top + 18446744073709551536#64) h).getMem
        ((((M.setMem (top + 18446744073709551520#64) q).setMem (top + 18446744073709551528#64)
          (q + l <<< 5)).setMem (top + 18446744073709551536#64) h).getMem
          (top + 18446744073709551520#64 + 16#64) + 16#64)).toNat ∧
    PosOwned env (((M.setMem (top + 18446744073709551520#64) q).setMem (top + 18446744073709551528#64)
        (q + l <<< 5)).setMem (top + 18446744073709551536#64) h) (top + 18446744073709551520#64) q
      (((q + l <<< 5).toNat - q.toNat) / 32) := by
  have hlay := env.layout
  have hnx := hM.1.2.1
  have hnm := hM.1.1
  have hph : h.toNat + 24 ≤ top.toNat - 96 ∨ top.toNat - 72 ≤ h.toNat := by
    rcases hoh.1 with hh | hh <;> omega
  have := hwh.lt
  have e520 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [rd3_ref, rd3 (a := h + 16#64) (by omega) (by rw [toNat_add_ofNat (by omega)]; omega), h16, hE,
    Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]
  refine pos_keep (by omega) (fun b hb => ?_) ?_ (by omega) hq ho hp
  · rw [rd3 (by omega) (by rcases hb with h' | h' <;> omega), kept_lt hM (by omega) hb]
  · have := rd3 (M := M) (x := q) (y := q + l <<< 5) (z := h) (top := top) (a := env.nextAddr)
      (by omega) (.inl (by omega))
    exact le_of_le_of_eq hnm (congrArg BitVec.toNat this).symm

set_option rv_sym.heap true in
/-- **The loop**, as `ESumBlocksT.loop_ok`, the block value's new conjuncts from `PosW`. -/
theorem loop_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needM : Nat} (hnS : 96 + needS ≤ need) (hnM : 96 + needM ≤ need)
    (hsum : ESumBlockB.SumSafeB env p L.sumMapIterTKVecU16EEvaluH09540813.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {a w h : Word} {i0 n : Nat} (hwa : InWin env a (24 * n)) (haa : a.toNat % 8 = 0) (hoa : env.Owned m top a (24 * n))
    (hww : InWin env w (16 * n)) (haw : w.toNat % 8 = 0) (how : env.Owned m top w (16 * n))
    (hbs : BlocksW env m top a i0 n) (hah : h.toNat % 8 = 0) (hwh : InWin env h 24) (hoh : env.Owned m top h 24)
    (htab : TabW env (m.getMem (h + 8#64)) (m.getMem (h + 16#64)))
    (hpw : PosW env m top a i0 n (m.getMem (h + 16#64)).toNat) :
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
  have hpb := fun (_ : True) => blk_pos hM hlim hal hwh hoh
    (kept hM (by omega) (a := h + 16#64)
      (by have := hwh.lt; rw [toNat_add_ofNat (by omega)]; rcases hoh.1 with h | h <;> omega)) bE
    (bW.imp_right fun x => x.2.2) (hpw (n - d) hj.1 hj.2).1 (hpw (n - d) hj.1 hj.2).2
  clear hpw
  replace bW := fun (_ : True) => bW
  replace bU := fun (_ : True) => bU
  rv_introT hI
  rv_symT hp stop [60] with [hL, hlim] using [hsum, dropPost hmul]
  all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try rw [rd3_0]
  all_goals try rw [rd3_8]
  all_goals try rw [b8, b16]
  -- the block value's precondition
  rotate_left 5
  · exact (hpb trivial).1
  · exact (hpb trivial).2
  rotate_right 5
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
/-- **`Bytecode::evaluate`'s sum never aborts**: none when the zip is empty, else the loop from its index. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needM : Nat} (hnS : 96 + needS ≤ need) (hnM : 96 + needM ≤ need)
    (hsum : ESumBlockB.SumSafeB env p L.sumMapIterTKVecU16EEvaluH09540813.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM) :
    SumSafeB env p i need := by
  rv_autoT hp stop [2] with [hL]
  replace hpre_22 := fun (_ : True) => hpre_22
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
  have hpw := hpre_22 trivial
  rw [hpre_2] at hbs hoh hpw
  have s4 : ∀ x : Word, 16 * x.toNat < 2 ^ 64 → (x <<< 4).toNat = 16 * x.toNat := fun x hx => by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have s3 : ∀ x : Word, 8 * x.toNat < 2 ^ 64 → (x <<< 3).toNat = 8 * x.toNat := fun x hx => by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  refine loop_ok env p i L hp hL hnS hnM hsum hmul hk hpre_3 hpre_23 hpre_24 hwa haa hoa hww haw how hbs
    hpre_17 (hpre_18 trivial) hoh (hpre_21 trivial) hpw ((m.getMem (regs .x10 + 40#64)).toNat -
      (m.getMem (regs .x10 + 32#64)).toNat) _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, by omega, by omega, ?_⟩
  · simp only [Tactic.rf]; rw [BitVec.toNat_sub]; omega
  · simp only [Tactic.rf]
    rw [BitVec.toNat_add, BitVec.toNat_add, s4 _ (by omega)]; simp only [BitVec.toNat_ofNat]; omega
  · simp only [Tactic.rf]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, s4 _ (by omega), s3 _ (by omega)]
    simp only [BitVec.toNat_ofNat]; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT

end Rv64mc.Proof.Field.ESumBlocksB

/-- info: 'Rv64mc.Proof.Field.ESumBlocksB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ESumBlocksB.total
