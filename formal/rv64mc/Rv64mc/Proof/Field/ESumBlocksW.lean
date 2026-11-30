/-
  Rv64mc.Proof.Field.ESumBlocksW

  `E::sum` over `self.blocks.iter().zip(&high_weights).map(|(block, &weight)| weight * block_value(block))`
  (`Bytecode::evaluate`'s sum, index 23) computes its sum: a total contract with the sum in its postcondition
  (`SumFnT`), from which the windowed partial contract follows (`specW`). Beside `ESumBlocksT`'s safety precondition
  it asks the zip's remaining pairs to hold `blocks` and `hw` (`ZipData`): block `idx + k` (a `24`-byte `Vec` header)
  `ESumBlockW.BlockData` of `blocks[k]` with its length, the high weights from the index `EListAt` of `hw`, and the low
  weights the capture names `EListAt` of `lw` (with their length word, owned by the caller), so that the calls keep
  them. The sum is `Model.eSum` of each pair's weight times its block value (`ESumBlockW`'s sum), in `Model.eMul`'s
  order (`terms`). The loop is `ESumBlocksT.loop_ok`'s, its invariant carrying the sum so far in `s1`, `s0`; the block
  value through `ESumBlockW`'s functional contract, `E::mul` through its total contract, whose postcondition is the
  product.

  ## Main definitions

  * `bval`, `terms`, `acc`, `ZipData`, `PreF`, `PostF`, `SumFnT`, `specW`, `LInv`

  ## Main results

  * `acc_succ`, `acc_len`, `blockData_keep`, `loop_ok`, `total`, `ofT`
-/

import Rv64mc.Proof.Field.ESumBlocksT
import Rv64mc.Proof.Field.ESumBlockW
import Rv64mc.Proof.Field.EMulT

namespace Rv64mc.Proof.Field.ESumBlocksW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Proof.Field.ESumFormT (kept)
open Rv64mc.Proof.Field.ESumNovelW (owned_keeps)
open Rv64mc.Proof.Field.ESumBlockT (U16sW Mem call_back iter_ok rd3 rd3_ref)
open Rv64mc.Proof.Field.ESumBlockW (BlockData bterm)
open Rv64mc.Proof.Field.ESumBlocksT (BlocksW SumPreT blk_ok rd3_0 u16sW_keep)
open Rv64mc.Gen.Verifier.Field.E.SumMapZipIterVecTKVecU16H3bc86957 (Link tmpl)

/-- A block: its members, each a word and its positions. -/
abbrev Block : Type := List (BitVec 64 × List (BitVec 16))

/-- A block's value: `ESumBlockW`'s sum. -/
def bval (lw : List Model.Limbs) (b : Block) : Model.Limbs := Model.eSum (b.map (bterm lw))

/-- The pairs' terms: each weight times its block's value. -/
def terms (blocks : List Block) (hw lw : List Model.Limbs) : List Model.Limbs :=
  List.zipWith (fun b w => Model.eMul w (bval lw b)) blocks hw

/-- The sum of the first `j` terms. -/
def acc (blocks : List Block) (hw lw : List Model.Limbs) (j : Nat) : Model.Limbs :=
  ((terms blocks hw lw).take j).foldl Model.eAdd Model.eZero

theorem acc_succ {blocks : List Block} {hw lw : List Model.Limbs} {j : Nat} {b : Block} {x : Model.Limbs}
    (hb : blocks[j]? = some b) (hx : hw[j]? = some x) :
    acc blocks hw lw (j + 1) = Model.eAdd (acc blocks hw lw j) (Model.eMul x (bval lw b)) := by
  have ht : (terms blocks hw lw)[j]? = some (Model.eMul x (bval lw b)) := by
    simp [terms, List.getElem?_zipWith, hb, hx]
  rw [acc, List.take_add_one, List.foldl_append, ht]
  rfl

theorem acc_len {blocks : List Block} {hw lw : List Model.Limbs} (h : hw.length = blocks.length) :
    acc blocks hw lw blocks.length = Model.eSum (terms blocks hw lw) := by
  rw [acc, List.take_of_length_le (by simp [terms, h])]; rfl

/-- **The zip's remaining pairs** (from the index at `it + 32` to the length at `it + 40`, of the iterator at `it`):
    `blocks` and `hw` of that many pairs, block `idx + k` (the `24`-byte header at `it`'s pointer) `BlockData` of
    `blocks[k]` with its length word, the high weights (at `it + 16`) from the index `hw`, and the low weights the
    capture (`it + 48`) names `lw`, with their length word, owned by the caller at `top`. -/
structure ZipData (env : Env) (top : Word) (m : MachineState) (it : Word) (blocks : List Block)
    (hw lw : List Model.Limbs) : Prop where
  len : blocks.length = (m.getMem (it + 40#64)).toNat - (m.getMem (it + 32#64)).toNat
  hlen : hw.length = blocks.length
  data : ∀ k (h : k < blocks.length), BlockData env top m
    (m.getMem (m.getMem it + BitVec.ofNat 64 (24 * ((m.getMem (it + 32#64)).toNat + k)) + 8#64)) blocks[k]
  blen : ∀ k (h : k < blocks.length),
    m.getMem (m.getMem it + BitVec.ofNat 64 (24 * ((m.getMem (it + 32#64)).toNat + k)) + 16#64) =
      BitVec.ofNat 64 blocks[k].length
  high : EListAt m (m.getMem (it + 16#64) + BitVec.ofNat 64 (16 * (m.getMem (it + 32#64)).toNat)) hw
  low : EListAt m (m.getMem (m.getMem (m.getMem (it + 48#64)) + 8#64)) lw
  lowLen : m.getMem (m.getMem (m.getMem (it + 48#64)) + 16#64) = BitVec.ofNat 64 lw.length
  lowOwn : env.Owned m top (m.getMem (m.getMem (m.getMem (it + 48#64)) + 8#64)) (16 * lw.length)

/-- The functional precondition: `ESumBlocksT`'s and `ZipData`. -/
def PreF (env : Env) (blocks : List Block) (hw lw : List Model.Limbs) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  SumPreT env regs m ∧ ZipData env (regs .x2) m (regs .x10) blocks hw lw

/-- The sum's limbs in `a0`, `a1`. -/
def PostF (blocks : List Block) (hw lw : List Model.Limbs) (_regs : Reg → Word) (_m : MachineState)
    (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = (Model.eSum (terms blocks hw lw)).1 ∧ r' .x11 = (Model.eSum (terms blocks hw lw)).2

/-- **The functional total contract.** -/
def SumFnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ blocks hw lw, HoldsT env p i need (PreF env blocks hw lw) (PostF blocks hw lw) (Stop := AbortStop)

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ blocks hw lw, HoldsW env p i need (PreF env blocks hw lw) (PostF blocks hw lw) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumFnT env p i need) : specW env p i need :=
  fun blocks hw lw => (h blocks hw lw).holds_abort_code

/-- **A block's data kept** by a frame from `top`, read from a stack top no higher, its members the caller's. -/
theorem blockData_keep {env : Env} {top top' q : Word} {m X : MachineState} {block : Block}
    (hf : env.Frame top (fun _ => False) m X) (hlim : env.stackLimit.toNat ≤ top.toNat) (hal : top.toNat % 8 = 0)
    (ht : top'.toNat ≤ top.toNat) (hb : BlockData env top m q block)
    (hq : block = [] ∨ env.Owned m top q (32 * block.length)) : BlockData env top' X q block := by
  have hbd := hb.bnd
  rcases hq with rfl | hq
  · exact ⟨hbd, fun j h => absurd h (by simp), fun j h => absurd h (by simp), fun j h => absurd h (by simp),
      fun j h => absurd h (by simp)⟩
  have hn := hf.1
  have kw : ∀ a : Word, q.toNat ≤ a.toNat → a.toNat + 8 ≤ q.toNat + 32 * block.length →
      X.getMem a = m.getMem a :=
    fun a h1 h2 => ESumBlockW.kept' hf (fun _ h => h) hlim (by rcases hq.1 with h | h <;> omega)
  have ej : ∀ j, j < block.length → (q + BitVec.ofNat 64 (32 * j)).toNat = q.toNat + 32 * j :=
    fun j hj => toNat_add_ofNat (by omega)
  have k16 : ∀ j, j < block.length → X.getMem (q + BitVec.ofNat 64 (32 * j) + 16#64) =
      m.getMem (q + BitVec.ofNat 64 (32 * j) + 16#64) := fun j hj =>
    kw _ (by have := ej j hj; rw [toNat_add_ofNat (by omega)]; omega)
      (by have := ej j hj; rw [toNat_add_ofNat (by omega)]; omega)
  refine ⟨hbd, fun j h => ?_, fun j h => ?_, fun j h => ?_, fun j h => ?_⟩
  · have := ej j h
    rw [kw _ (by omega) (by omega)]; exact hb.word j h
  · rw [k16 j h]
    exact ESumBlockW.HalvesAt.kept hf (fun _ h => h) hlim hal (hb.pos j h) (hb.pown j h)
  · have := ej j h
    rw [kw _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact hb.plen j h
  · rw [k16 j h]
    have ho := hb.pown j h
    exact ⟨by rcases ho.1 with h' | h' <;> [left; right] <;> omega, ho.2⟩

/-- `len <<< 5` of a length word. -/
theorem shl5 (L : Nat) : BitVec.ofNat 64 L <<< 5 = BitVec.ofNat 64 (32 * L) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **The pair's weight**, read at the loop's weight cursor `x22` (`8` past it). -/
theorem weight_ok {m M : MachineState} {x w : Word} {wt : Model.Limbs} {i0 n d : Nat}
    (h22 : x.toNat = w.toNat + 8 + 16 * (n - d)) (hwwl : w.toNat + 16 * n < 2 ^ 64) (hdn : d + i0 ≤ n)
    (hd1 : 1 ≤ d) (hwk : EAt m (w + BitVec.ofNat 64 (16 * i0) + BitVec.ofNat 64 (16 * (n - d - i0))) wt)
    (k8 : M.getMem (x + 18446744073709551608#64) = m.getMem (x + 18446744073709551608#64))
    (k0 : M.getMem x = m.getMem x) : M.getMem (x + 18446744073709551608#64) = wt.1 ∧ M.getMem x = wt.2 := by
  obtain ⟨B, hB⟩ : ∃ B, w + BitVec.ofNat 64 (16 * i0) + BitVec.ofNat 64 (16 * (n - d - i0)) = B := ⟨_, rfl⟩
  rw [hB] at hwk
  have e1 : (w + BitVec.ofNat 64 (16 * i0)).toNat = w.toNat + 16 * i0 := toNat_add_ofNat (by omega)
  have e2 : (w + BitVec.ofNat 64 (16 * i0) + BitVec.ofNat 64 (16 * (n - d - i0))).toNat =
      (w + BitVec.ofNat 64 (16 * i0)).toNat + 16 * (n - d - i0) := toNat_add_ofNat (by rw [e1]; omega)
  have eB : B.toNat = w.toNat + 16 * (n - d) := by rw [← hB, e2, e1]; omega
  have a0 : x + 18446744073709551608#64 = B + BitVec.ofNat 64 Layouts.E.c0 := by
    apply BitVec.eq_of_toNat_eq
    have e3 : (B + BitVec.ofNat 64 0).toNat = B.toNat + 0 := toNat_add_ofNat (by omega)
    rw [show Layouts.E.c0 = 0 from rfl, e3, eB, BitVec.toNat_add, h22]; simp only [BitVec.toNat_ofNat]; omega
  have a1 : x = B + BitVec.ofNat 64 Layouts.E.c1 := by
    apply BitVec.eq_of_toNat_eq
    have e3 : (B + BitVec.ofNat 64 8).toNat = B.toNat + 8 := toNat_add_ofNat (by omega)
    rw [show Layouts.E.c1 = 8 from rfl, e3, eB, h22]; omega
  exact ⟨by rw [k8, a0]; exact hwk.1, by rw [k0, a1]; exact hwk.2⟩

/-- The loop's head: `ESumBlocksT.LInv`, the sum of the first `n - d - i` terms in `s1`, `s0`. -/
def LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (blocks : List Block)
    (hw lw : List Model.Limbs) (a w h : Word) (i n d : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ESumBlocksT.LInv env ret top regs m a w h i n d R M ∧ R .x9 = (acc blocks hw lw (n - d - i)).1 ∧
    R .x8 = (acc blocks hw lw (n - d - i)).2

-- One symbolic run over the block value and `E::mul` with their functional pre- and postconditions exceeds the
-- default budget.
set_option maxHeartbeats 420000 in
set_option rv_sym.heap true in
/-- **The loop**, from its head: block `j`'s pointer and end, its value (`ESumBlockW`), the weight times it
    (`E::mul`), added, then back to the head (one pair fewer) or the return. -/
theorem loop_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needM : Nat} (hnS : 96 + needS ≤ need) (hnM : 96 + needM ≤ need)
    (hsum : ESumBlockW.SumFnT env p L.sumMapIterTKVecU16EEvaluH09540813.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM) {blocks : List Block} {hw lw : List Model.Limbs}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF blocks hw lw) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    {a w h : Word} {i0 n : Nat} (hwa : InWin env a (24 * n)) (haa : a.toNat % 8 = 0) (hoa : env.Owned m top a (24 * n))
    (hww : InWin env w (16 * n)) (haw : w.toNat % 8 = 0) (how : env.Owned m top w (16 * n))
    (hbs : BlocksW env m top a i0 n) (hah : h.toNat % 8 = 0) (hwh : InWin env h 24) (hoh : env.Owned m top h 24)
    (htab : TabW env (m.getMem (h + 8#64)) (m.getMem (h + 16#64)))
    (hbl : blocks.length = n - i0) (hhl : hw.length = blocks.length)
    (hdat : ∀ k (hk : k < blocks.length),
      BlockData env top m (m.getMem (a + BitVec.ofNat 64 (24 * (i0 + k)) + 8#64)) blocks[k])
    (hblen : ∀ k (hk : k < blocks.length),
      m.getMem (a + BitVec.ofNat 64 (24 * (i0 + k)) + 16#64) = BitVec.ofNat 64 blocks[k].length)
    (hhw : EListAt m (w + BitVec.ofNat 64 (16 * i0)) hw) (hlw : EListAt m (m.getMem (h + 8#64)) lw)
    (hll : m.getMem (h + 16#64) = BitVec.ofNat 64 lw.length)
    (hol : env.Owned m top (m.getMem (h + 8#64)) (16 * lw.length)) :
    ∀ d R M, LInv env ret top regs m blocks hw lw a w h i0 n d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 60, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv env ret top regs m blocks hw lw a w h i0 n) fun d R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, -, h20, h21, h22, h23, hd1, hdn, hM⟩, h9, h8⟩ := id hI
  have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  have hwl := hwa.lt
  have hwwl := hww.lt
  have hnm := hM.1.1
  have hhe := hW.heapEnd_le
  have k8 : M.getMem (R .x22 + 18446744073709551608#64) = m.getMem (R .x22 + 18446744073709551608#64) :=
    kept hM (by omega) (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; rcases how.1 with h | h <;> omega)
  have k0 : M.getMem (R .x22) = m.getMem (R .x22) :=
    kept hM (by omega) (by rcases how.1 with h | h <;> omega)
  have hj : i0 ≤ n - d ∧ n - d < n := ⟨by omega, by omega⟩
  obtain ⟨b8, b16, bE, bW, bU⟩ := blk_ok hM hlim hwa hoa hbs hj.1 hj.2 h23
  have hkb : n - d - i0 < blocks.length := by omega
  have hik : i0 + (n - d - i0) = n - d := by omega
  obtain ⟨blk, hblk⟩ : ∃ b, blocks[n - d - i0]? = some b := ⟨_, List.getElem?_eq_getElem hkb⟩
  obtain ⟨wt, hwt⟩ : ∃ x, hw[n - d - i0]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hbk := hdat _ hkb
  have hlk := hblen _ hkb
  rw [hik, (List.getElem?_eq_some_iff.1 hblk).2] at hbk hlk
  have hwk := hhw.2 (n - d - i0) (by omega)
  rw [(List.getElem?_eq_some_iff.1 hwt).2] at hwk
  have hs := acc_succ (lw := lw) hblk hwt
  have hsu := hsum blk lw
  clear hsum
  have ebl : (BitVec.ofNat 64 blk.length).toNat = blk.length := by
    have := hbk.bnd; rw [BitVec.toNat_ofNat]; omega
  have hqo : blk = [] ∨ env.Owned m top (m.getMem (a + BitVec.ofNat 64 (24 * (n - d)) + 8#64)) (32 * blk.length) := by
    rcases bW with h0 | ⟨-, -, ho⟩
    · left; rw [hlk, ebl] at h0; exact List.eq_nil_of_length_eq_zero h0
    · right; rwa [hlk, ebl] at ho
  obtain ⟨hw0, hw1⟩ := weight_ok h22 hwwl hdn hd1 hwk k8 k0
  have hpk : PLift (BlockData env top m (m.getMem (a + BitVec.ofNat 64 (24 * (n - d)) + 8#64)) blk ∧
      m.getMem (a + BitVec.ofNat 64 (24 * (n - d)) + 16#64) = BitVec.ofNat 64 blk.length ∧
      (blk = [] ∨ env.Owned m top (m.getMem (a + BitVec.ofNat 64 (24 * (n - d)) + 8#64)) (32 * blk.length)) ∧
      EListAt m (m.getMem (h + 8#64)) lw ∧ m.getMem (h + 16#64) = BitVec.ofNat 64 lw.length ∧
      env.Owned m top (m.getMem (h + 8#64)) (16 * lw.length) ∧
      acc blocks hw lw (n - d - i0 + 1) =
        Model.eAdd (acc blocks hw lw (n - d - i0))
          (Model.eMul (M.getMem (R .x22 + 18446744073709551608#64), M.getMem (R .x22))
            ((Model.eSum (blk.map (bterm lw))).1, (Model.eSum (blk.map (bterm lw))).2))) :=
    ⟨⟨hbk, hlk, hqo, hlw, hll, hol, by rw [hs, hw0, hw1]; rfl⟩⟩
  clear hbk hlk hqo hlw hll hol hs hw0 hw1 hwk hdat hblen hhw hblk hwt ebl
  replace hoa : True → env.Owned m top a (24 * n) := fun _ => hoa
  replace how : True → env.Owned m top w (16 * n) := fun _ => how
  replace hbs : True → BlocksW env m top a i0 n := fun _ => hbs
  replace htab : True → TabW env (m.getMem (h + 8#64)) (m.getMem (h + 16#64)) := fun _ => htab
  replace bW := fun (_ : True) => bW
  replace bU := fun (_ : True) => bU
  rv_introT hI
  rv_symT hp stop [60] with [hL, hlim] using [hsu, hmul]
  all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try rw [rd3_0]
  all_goals try rw [b8, b16]
  all_goals
    obtain ⟨hbk, hlk, hqo, hlw, hll, hol, hs⟩ := hpk.down
    have hph : h.toNat + 24 ≤ top.toNat - 96 ∨ top.toNat - 72 ≤ h.toNat := by
      rcases hoh.1 with hh | hh <;> omega
    have hwhl := hwh.lt
  -- the block value's precondition: `ESumBlockT`'s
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
  · rw [rd3_ref, rd3 (by omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      rd3 (by omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      kept hM (by omega) (a := h + 8#64) (by rw [toNat_add_ofNat (by omega)]; rcases hoh.1 with h | h <;> omega),
      kept hM (by omega) (a := h + 16#64) (by rw [toNat_add_ofNat (by omega)]; rcases hoh.1 with h | h <;> omega)]
    exact htab trivial
  -- `ESumBlockW`'s data: the end, the block, the low weights
  · rw [hlk, shl5]
  · exact blockData_keep (iter_ok hlim hM _ _ _).1 (by omega) (by omega)
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hbk hqo
  · rw [rd3_ref, rd3 (by omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      kept hM (by omega) (a := h + 8#64) (by rw [toNat_add_ofNat (by omega)]; rcases hoh.1 with h | h <;> omega)]
    exact hlw.keep (owned_keeps (iter_ok hlim hM _ _ _).1 hnx (by omega) hol)
  · rw [rd3_ref, rd3 (by omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      kept hM (by omega) (a := h + 16#64) (by rw [toNat_add_ofNat (by omega)]; rcases hoh.1 with h | h <;> omega),
      hll]
  · rw [rd3_ref, rd3 (by omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      kept hM (by omega) (a := h + 8#64) (by rw [toNat_add_ofNat (by omega)]; rcases hoh.1 with h | h <;> omega)]
    have e520 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [e520]
    rcases hol.1 with h' | h' <;> [left; right] <;> omega
  · rw [rd3_ref, rd3 (by omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      kept hM (by omega) (a := h + 8#64) (by rw [toNat_add_ofNat (by omega)]; rcases hoh.1 with h | h <;> omega)]
    exact hol.2
  all_goals
    have hM1 := call_back hret1_14 keep1_1 hret1_18 hret1_15 hlim (iter_ok hlim hM _ _ _)
    have hM2 := call_back hret2_14 keep2_1 hret2_18 hret2_15 hlim hM1
  -- back to the head, one pair fewer
  · have hd2 : 2 ≤ d := Nat.le_of_not_lt fun h' => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, h21]; simp only [BitVec.toNat_ofNat]; omega))
    refine ih (d - 1) _ _ (by omega)
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, by omega, by omega, hM2⟩, ?_, ?_⟩
    all_goals simp only [Tactic.rf]
    · rw [BitVec.toNat_add, h21]; simp only [BitVec.toNat_ofNat]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [show n - (d - 1) - i0 = n - d - i0 + 1 by omega, hs]; exact BitVec.xor_comm _ _
    · rw [show n - (d - 1) - i0 = n - d - i0 + 1 by omega, hs]; exact BitVec.xor_comm _ _
  -- the return
  · have hd1' : d = 1 := Nat.le_antisymm (Nat.le_of_not_lt fun h' => by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_add, h21] at this; simp at this; omega) hd1
    obtain ⟨-, -, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, -⟩ := hM
    refine ⟨?_, hM2.1, hM2.2.2.1, ?_, ?_⟩
    · simp only [AbiRegs, Tactic.rf]
      exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, trivial, trivial, trivial, trivial⟩
    all_goals simp only [Tactic.rf]
    all_goals rw [← acc_len hhl, show blocks.length = n - d - i0 + 1 by omega, hs]; exact BitVec.xor_comm _ _

set_option rv_sym.heap true in
/-- **`Bytecode::evaluate`'s sum computes its sum**: none when the zip is empty, else the loop from its index. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needM : Nat} (hnS : 96 + needS ≤ need) (hnM : 96 + needM ≤ need)
    (hsum : ESumBlockW.SumFnT env p L.sumMapIterTKVecU16EEvaluH09540813.idx needS)
    (hmul : EMulT.specT env p L.mul.idx needM) :
    SumFnT env p i need := by
  intro blocks hw lw
  rv_autoT hp stop [2] with [hL]
  rw [hpre_2] at hpre_22
  obtain ⟨hZl, hZh, hZd, hZb, hZw, hZo, hZn, hZr⟩ := hpre_22
  replace hpre_11 := fun (_ : True) => hpre_11
  replace hpre_12 := fun (_ : True) => hpre_12
  replace hpre_18 := fun (_ : True) => hpre_18
  replace hpre_19 := fun (_ : True) => hpre_19
  replace hpre_21 := fun (_ : True) => hpre_21
  rv_symT hp stop [60] with [hL, (by omega : env.stackLimit.toNat + 96 ≤ top.toNat)]
  all_goals try (obtain rfl : blocks = [] := List.eq_nil_of_length_eq_zero (by
    have := congrArg BitVec.toNat hc; omega); rfl)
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
  refine loop_ok env p i L hp hL hnS hnM hsum hmul hk hstop hpre_3 hpre_23 hpre_24 hpre_5 hwa haa hoa hww haw how hbs
    hpre_17 (hpre_18 trivial) hoh (hpre_21 trivial) hZl hZh hZd hZb hZw hZo hZn hZr
    ((m.getMem (regs .x10 + 40#64)).toNat - (m.getMem (regs .x10 + 32#64)).toNat) _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, by omega, by omega, ?_⟩, ?_, ?_⟩
  · simp only [Tactic.rf]; rw [BitVec.toNat_sub]; omega
  · simp only [Tactic.rf]
    rw [BitVec.toNat_add, BitVec.toNat_add, s4 _ (by omega)]; simp only [BitVec.toNat_ofNat]; omega
  · simp only [Tactic.rf]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, s4 _ (by omega), s3 _ (by omega)]
    simp only [BitVec.toNat_ofNat]; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
  all_goals simp only [Tactic.rf]
  all_goals rw [show (m.getMem (regs .x10 + 40#64)).toNat -
    ((m.getMem (regs .x10 + 40#64)).toNat - (m.getMem (regs .x10 + 32#64)).toNat) -
    (m.getMem (regs .x10 + 32#64)).toNat = 0 by omega]; rfl

end Rv64mc.Proof.Field.ESumBlocksW

/-- info: 'Rv64mc.Proof.Field.ESumBlocksW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ESumBlocksW.total
