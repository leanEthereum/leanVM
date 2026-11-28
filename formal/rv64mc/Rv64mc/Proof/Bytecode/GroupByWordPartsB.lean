/-
  Rv64mc.Proof.Bytecode.GroupByWordPartsB

  The parts of `group_by_word`'s proof with no abort (`GroupByWordB`) up to its grouping loop: `GroupByWordPartsT`'s
  parts with their invariants extended by what the no-abort contract and its postcondition need. The scans (`loopA`,
  `loopB`) carry the position register `x20` (the words scanned), every stored pair's position below the block's
  length `N` (`PosOk`, `N ≤ 2^14`, so the `u16` keeps it), the pairs' count at most the words scanned, the pairs'
  capacity at most `2 n + 8` and `NEXT` at most `71 + 199 C` above the entry's: `alloc(64)` and the doubling grows
  (`GroupByWordGrowB.DoReserveSpecD`), each of whose heap use (`gaBudget`, linear in the old capacity) the
  capacity's doubling pays. The sorts (`sorts1`, `sorts2`) carry `PosOk` through each sort's `ElemsFrom` and `NEXT`
  through each sort's heap use (`csBudget`).

  ## Main definitions

  * `gbBudget`, `PreB`, `PosOk`, `LInvAB`, `LInvBB`, `Inv132B`, `InvSB`

  ## Main results

  * `loopA`, `loopB`, `sorts1`, `sorts2`
-/

import Rv64mc.Proof.Bytecode.GroupByWordT
import Rv64mc.Proof.Bytecode.CountingSortPairsB
import Rv64mc.Proof.Bytecode.GroupByWordGrowB

namespace Rv64mc.Proof.Bytecode.GroupByWordB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.GrowAmortizedB (GrowPreB gaBudget)
open Rv64mc.Proof.Bytecode.GroupByWordGrowB (DoReserveSpecD DoReservePostD)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT (Slots saved saved_ok slots_keep store_ok out_store hdr3)
open Rv64mc.Proof.Bytecode.GroupByWordT
open Rv64mc.Gen.Verifier.Bytecode.GroupByWord (Link tmpl)

/-- The heap `group_by_word` may use, for a block of `N` words: the scans' pairs (`398 N + 1663`), the eight sorts'
    (`128 N + 16560`) and the grouping loop's (`1163 N + 3376`, and a grow's look-ahead), rounded up. -/
def gbBudget (regs : Reg → Word) (_m : MachineState) : Nat := 2000 * (regs .x12).toNat + 25000

/-- The precondition with no abort: `PreT`, the block at most `2^14` words, `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ (regs .x12).toNat ≤ 2 ^ 14 ∧ Fits env gbBudget regs m

/-- The `n` pairs from `P` in `M`: every one's position (its `u16` at `+ 8`) below `N`. -/
def PosOk (M : MachineState) (P : Word) (n N : Nat) : Prop :=
  ∀ c, c < n → (M.getHalfword (P + BitVec.ofNat 64 (16 * c) + 8#64)).toNat < N

/-- The first scan's head with `k` words left: `x20` the words scanned, `NEXT` as at the entry. -/
def LInvAB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInvA env m top ret regs k R M ∧ R .x20 = BitVec.ofNat 64 ((regs .x12).toNat - k) ∧
    (env.next M).toNat ≤ (env.next m).toNat

/-- What the second scan keeps beyond `LInvB`, with `k` words left: `x20` the words scanned, the `n` pairs at most
    those, their positions
    below the block's length, their capacity `C` at most `2 n + 8`, `NEXT` at most `71 + 199 C` above the entry's. -/
def ScanB (env : Env) (m : MachineState) (top : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x20 = BitVec.ofNat 64 ((regs .x12).toNat - k) ∧
    (R .x12).toNat + k ≤ (regs .x12).toNat ∧ PosOk M (R .x10) (R .x12).toNat (regs .x12).toNat ∧
    (M.getMem (top + 18446744073709551504#64)).toNat ≤ 2 * (R .x12).toNat + 8 ∧
    (env.next M).toNat ≤ (env.next m).toNat + 71 + 199 * (M.getMem (top + 18446744073709551504#64)).toNat

/-- The second scan's head with `k` words left: `LInvB` and `ScanB`. -/
def LInvBB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInvB env m top ret regs k R M ∧ ScanB env m top regs k R M

/-- The sorts' entry: the `n` pairs at most the block's length, their positions below it, `NEXT` at most the scans'
    share of the budget above the entry's. -/
def Inv132B (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Inv132 env m top ret regs R M ∧ (R .x12).toNat ≤ (regs .x12).toNat ∧
    PosOk M (R .x11) (R .x12).toNat (regs .x12).toNat ∧
    (env.next M).toNat ≤ (env.next m).toNat + 398 * (regs .x12).toNat + 1663

/-- Between the sorts: the pairs in the header at `sp + 0`, at most the block's length, their positions below it,
    `NEXT` at most `b` above the entry's, the pairs' buffer (unless empty) allocated since the entry. -/
def InvSB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (b : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  InvS env m top ret regs R M ∧ (M.getMem (top + 18446744073709551520#64)).toNat ≤ (regs .x12).toNat ∧
    PosOk M (M.getMem (top + 18446744073709551512#64)) (M.getMem (top + 18446744073709551520#64)).toNat
      (regs .x12).toNat ∧
    (env.next M).toNat ≤ (env.next m).toNat + b ∧
    ((M.getMem (top + 18446744073709551520#64)).toNat = 0 ∨
      (env.next m).toNat ≤ (M.getMem (top + 18446744073709551512#64)).toNat)

/-- A position below `2^16`, through its `u16`. -/
theorem trunc16 {x : Word} (h : x.toNat < 2 ^ 16) : (BitVec.truncate 16 x).toNat = x.toNat := by
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; omega

/-- A halfword at offset `0` of an aligned doubleword, read back after its store. -/
theorem half_store {M : MachineState} {a : Word} {h : BitVec 16} (ha : a.toNat % 8 = 0) :
    (M.setMem a (replaceHalfword (M.getMem a) 0 h)).getHalfword a = h := by
  simp only [MachineState.getHalfword, CountingSortPairsB.align_self ha, CountingSortPairsB.byteOffset_zero ha,
    MachineState.getMem_setMem_eq]
  exact CountingSortPairsB.extract_replace0 _ h

/-- A halfword at an aligned address, kept by a doubleword's store elsewhere. -/
theorem half_keep {M : MachineState} {a b v : Word} (hb : b.toNat % 8 = 0) (h : b ≠ a) :
    (M.setMem a v).getHalfword b = M.getHalfword b := by
  simp only [MachineState.getHalfword, CountingSortPairsB.align_self hb, MachineState.getMem_setMem_ne h]

/-- Pair `c`'s position's address. -/
theorem pos_addr {P : Word} {c : Nat} (h : P.toNat + 16 * c + 16 < 2 ^ 64) :
    (P + BitVec.ofNat 64 (16 * c) + 8#64).toNat = P.toNat + 16 * c + 8 := by
  rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]

/-- **A pair pushed at index `n`** (at `A = P + 16 n`): its word's and its position's stores keep the others'
    positions and add its own, below `N`. -/
theorem posOk_push {M : MachineState} {P A w : Word} {n N : Nat} {x : Word} (h : PosOk M P n N)
    (hP8 : P.toNat % 8 = 0) (hA : A.toNat = P.toNat + 16 * n) (hP : P.toNat + 16 * n + 16 < 2 ^ 64)
    (hx : x.toNat < N) (hN : N ≤ 2 ^ 14) :
    PosOk ((M.setMem A w).setMem (A + 8#64) (replaceHalfword ((M.setMem A w).getMem (A + 8#64)) 0
      (BitVec.truncate 16 x))) P (n + 1) N := by
  intro c hc
  have e8 : (A + 8#64).toNat = P.toNat + 16 * n + 8 := by rw [toNat_add_ofNat (by omega), hA]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
  · have ec := pos_addr (P := P) (c := c) (by omega)
    rw [half_keep (by rw [ec]; omega) (ne_of_toNat (by rw [ec, e8]; omega)),
      half_keep (by rw [ec]; omega) (ne_of_toNat (by rw [ec, hA]; omega))]
    exact h c hc
  · have eq : P + BitVec.ofNat 64 (16 * c) + 8#64 = A + 8#64 :=
      BitVec.eq_of_toNat_eq (by rw [pos_addr (by omega), e8])
    rw [eq, half_store (by rw [e8]; omega), trunc16 (by omega)]
    exact hx

/-- The positions kept by a doubleword's store apart from the pairs. -/
theorem posOk_setMem {M : MachineState} {P a v : Word} {n N : Nat} (h : PosOk M P n N) (hP8 : P.toNat % 8 = 0)
    (hP : P.toNat + 16 * n < 2 ^ 64) (ha : a.toNat + 8 ≤ P.toNat ∨ P.toNat + 16 * n ≤ a.toNat) :
    PosOk (M.setMem a v) P n N := fun c hc => by
  have ec := pos_addr (P := P) (c := c) (by omega)
  rw [half_keep (by rw [ec]; omega) (ne_of_toNat (by rw [ec]; omega))]
  exact h c hc

/-- **The pairs moved by a grow** of their buffer from `P` (capacity `C`) to `P'`, whose first `16 C` bytes are
    `P`'s: the positions kept. -/
theorem posOk_moved {M X : MachineState} {P P' : Word} {n C N : Nat} (h : PosOk M P n N) (hnC : n ≤ C)
    (hb : ∀ k, k < C * 16 → X.getByte (P' + BitVec.ofNat 64 k) = M.getByte (P + BitVec.ofNat 64 k))
    (hP8 : P.toNat % 8 = 0) (hP'8 : P'.toNat % 8 = 0) (hP : P.toNat + C * 16 < 2 ^ 64)
    (hP' : P'.toNat + C * 16 < 2 ^ 64) : PosOk X P' n N := fun c hc => by
  have e1 : P' + BitVec.ofNat 64 (16 * c) + 8#64 = P' + BitVec.ofNat 64 (16 * c + 8) := by
    rw [BitVec.add_assoc, StartsB.add_ofNat]
  have e2 : P + BitVec.ofNat 64 (16 * c) + 8#64 = P + BitVec.ofNat 64 (16 * c + 8) := by
    rw [BitVec.add_assoc, StartsB.add_ofNat]
  have hw := word_moved (N := C * 16) (o := 16 * c + 8) hb hP8 hP'8 hP hP' (by omega) (by omega)
  have := h c hc
  rw [e2] at this
  rw [e1, CountingSortPairsB.half_of_dword (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; omega) hw]
  exact this

set_option rv_sym.heap true in
/-- **The first scan**, from its head to the first nonzero word's store (then `loopB`) or, with none, to the
    sorts. -/
theorem loopA {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hn : 112 ≤ need) (hnA : 112 + needA ≤ need) (hnH : 112 + needH ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hB : Blk env m regs) (hN : (regs .x12).toNat ≤ 2 ^ 14)
    (hfit : (env.next m).toNat + 71 ≤ env.heapEnd.toNat)
    (h132 : ∀ R M, Inv132B env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩)
    (h74 : ∀ k R M, LInvBB env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvAB env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvAB env m top ret regs) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨⟨-, -, -, -, hsl, hF, hSt, hcode⟩, -, -, hx12, hx11, hge11⟩, hx20, hnxM⟩ := id hI
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  rcases k with _ | k
  · obtain ⟨⟨hC, h18, -, h12, -⟩, -, -⟩ := hI
    have hI0 : Common env m top ret regs R M ∧ R .x18 = 8#64 ∧ R .x12 = 0#64 := ⟨hC, h18, h12⟩
    rv_introT hI0
    rv_symT hp stop [34, 62, 132, 74] with [hL] using [hal, hhe]
    refine h132 _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, hsl, hF, hSt, hcode⟩, rfl, .inl rfl⟩, ?_, fun c hc => ?_, by omega⟩
    · exact Nat.zero_le _
    · exact absurd hc (Nat.not_lt_zero _)
  have hk0 : (regs .x12).toNat ≠ 0 := by omega
  obtain ⟨hb1, hb2, hb3⟩ := hB.resolve_left hk0
  rv_introT hI
  rv_symT hp stop [34, 62, 132, 74] with [hL] using [hal, hhe]
  · exact absurd hc (by rw [← BitVec.toNat_inj]; simp only [BitVec.toNat_ofNat]; omega)
  · -- a zero word: back to the head
    refine ih k _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, hsl, hF, hSt, hcode⟩, rfl, rfl, ?_, ?_, ?_⟩, ?_, hnxM⟩
    all_goals simp only [Tactic.rf]
    · exact pred8 (by omega)
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · -- `alloc`'s `Fits`
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    have e64 : (64#64 : Word).toNat = 64 := rfl
    rw [e64]; omega
  · -- `alloc` returns no null
    intro _ _ _ _ _ _
    have h0 := congrArg BitVec.toNat hc
    rw [show (0#64 : Word).toNat = 0 from rfl] at h0
    omega
  · -- the first nonzero word: the pairs' first store
    have e64 : (64#64 : Word).toNat = 64 := rfl
    have e8 : (r1 .x10 + 8#64).toNat = (r1 .x10).toNat + 8 := toNat_add_ofNat (by omega)
    rw [setHalfword_aligned (by omega)]
    rv_symT hp stop [74] through [70] with [hL]
    refine h74 k _ _ ?_
    have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
    have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
    have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
    have e4 : (4#64 : Word).toNat = 4 := rfl
    have e1 : (1#64 : Word).toNat = 1 := rfl
    unfold LInvBB ScanB LInvB Common PairsHdr
    rv_closeT
    · have hn1 := hret1_14.2.1
      refine slots_keep (by omega) (fun a h1 h2 => ?_) hsl
      repeat rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
      exact keep1_1 a (BitVec.le_def.2 (by omega))
    · exact ⟨_, rfl, rfl, rfl, by omega, by omega, by omega, by omega, by omega, hret1_17⟩
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · have hP := posOk_push (M := m1) (P := r1 .x10) (A := r1 .x10) (n := 0) (N := (regs .x12).toNat)
        (w := MachineState.getMem M (R .x11)) (x := BitVec.ofNat 64 ((regs .x12).toNat - (k + 1)))
        (fun c hc => absurd hc (Nat.not_lt_zero _)) hret1_17 (by omega) (by omega)
        (by rw [BitVec.toNat_ofNat]; omega) hN
      have hs : ∀ c : Word, ∀ q, c.toNat = 2 ^ 64 - q → q ≤ 112 → (r1 .x10).toNat + 16 * 1 ≤ (top + c).toNat :=
        fun c q hc hq => by
          have hn1 := hret1_14.2.1
          rw [toNat_neg (t := top) (c := c) (k := q) (by omega) (by omega)]; omega
      exact posOk_setMem (posOk_setMem (posOk_setMem hP hret1_17 (by omega) (.inr (hs _ 112 rfl (by omega))))
        hret1_17 (by omega) (.inr (hs _ 104 rfl (by omega)))) hret1_17 (by omega) (.inr (hs _ 96 rfl (by omega)))
    · have h19 := hret1_19
      simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e64] at h19
      rw [e4]; omega

-- The pair's two paths (with room, after `do_reserve_and_handle`) and their stores exceed the default budget.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The second scan**, from its head (instruction 74) to the sorts (instruction 132). -/
theorem loopB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hn : 112 ≤ need) (hnR : 112 + needR ≤ need)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (GrowPreB env)
      (fun regs m r' m' => DoReservePostD env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + gaBudget regs m) GrowOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hB : Blk env m regs)
    (hN : (regs .x12).toNat ≤ 2 ^ 14) (hfit : (env.next m).toNat + gbBudget regs m ≤ env.heapEnd.toNat)
    (h132 : ∀ R M, Inv132B env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvBB env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvBB env m top ret regs) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨hcom, h18, h19', h21, hx11, hge11, C, hC0, hC8, hC16, hnC, hC, hC63, hP1, hP2, hP8⟩, hX⟩ := hI
  obtain ⟨-, -, -, -, hsl, hF, hSt, hcode⟩ := id hcom
  have hI := And.intro hcom (And.intro h18 (And.intro h19' (And.intro h21 (And.intro hC0 (And.intro hC8 hC16)))))
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have hsh : (R .x12 <<< 4).toNat = 16 * (R .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hcap : rvCapAt (top + 18446744073709551504#64) = top + 18446744073709551504#64 :=
    (Runtime.SavedT.hdr_at top _ M).1
  have hptr : rvPtrAt (top + 18446744073709551504#64) = top + 18446744073709551512#64 :=
    (Runtime.SavedT.hdr_at top _ M).2.1
  have e16 : (16#64 : Word).toNat = 16 := rfl
  have e1 : (1#64 : Word).toNat = 1 := rfl
  have hP1' : 0x10000000 ≤ (R .x10).toNat := by omega
  have h19 : (regs .x11 + regs .x12 <<< 3).toNat = (regs .x11).toNat + 8 * (regs .x12).toNat := by
    rcases hB with h0 | ⟨-, h2, -⟩ <;> rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] <;> omega
  rcases k with _ | k
  · -- no words left: the sorts
    rv_introT hI
    rv_symT hp stop [74, 102, 132] through [92] with [hL] using [hdr]
    all_goals try (first
      | exact absurd (BitVec.eq_of_toNat_eq (by omega)) hc
      | exact absurd (BitVec.eq_of_toNat_eq (by omega)) hc_1)
    obtain ⟨-, hnk, hpos, hCb, hnxb⟩ := hX
    refine h132 _ _ ⟨?_, ?_, ?_, ?_⟩
    · unfold Inv132 Common
      rv_closeT
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; rw [hC8]; exact hpos
    · rw [hC0] at hnxb hCb; omega
  have hk0 : (regs .x12).toNat ≠ 0 := by omega
  obtain ⟨hb1, hb2, hb3⟩ := hB.resolve_left hk0
  rv_introT hI
  rv_symT hp stop [74, 102, 132] through [92] with [hL] using [hdr]
  all_goals simp only [hcap, hptr, e16, e1, Env.Live, Env.Fresh] at *
  · exact absurd (congrArg BitVec.toNat hc) (by rw [h19]; omega)
  · -- a zero word: back to the head
    obtain ⟨hx20, hnk, hpos, hCb, hnxb⟩ := hX
    refine ih k _ _ (by omega) ⟨?_, ?_, ?_, hpos, hCb, hnxb⟩
    · unfold LInvB Common PairsHdr
      rv_closeT
      exact ⟨C, hC0, hC8, hC16, hnC, hC, hC63, hP1, hP2, hP8⟩
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [hx20, toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · simp only [Tactic.rf]; omega
  · rw [hC0, hC8]; exact .inr (by omega)
  · rw [hC0]; omega
  · rw [hC0, hC8]; exact .inr ⟨by omega, by omega, hP8⟩
  · rw [hC0]; omega
  · obtain ⟨-, hnk, -, hCb, -⟩ := hX
    rw [hC0] at hCb ⊢; omega
  · obtain ⟨-, hnk, -, hCb, hnxb⟩ := hX
    have e16' : (16#64 : Word).toNat = 16 := rfl
    have e1' : (1#64 : Word).toNat = 1 := rfl
    simp only [gaBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e16', e1',
      (Runtime.SavedT.hdr_at top _ M).1]
    unfold gbBudget at hfit
    rw [hC0] at hCb hnxb ⊢; omega
  -- the pair's two stores' windows, after `do_reserve_and_handle` and with room
  all_goals try (
    have hn1 := hret1_14.2.1
    have hlt : (R .x12).toNat < (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := by omega
    have hw := pair_win (X := MachineState.getMem m1 (top + 18446744073709551512#64))
      (c := (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat) (by omega) (by omega) hW1 (by omega) hlt
    first | exact hw.2.1 | exact hw.2.2.1 | exact hw.2.2.2.2.1 | exact hw.2.2.2.2.2)
  all_goals try (
    have hlt : (R .x12).toNat < C.toNat :=
      Nat.lt_of_le_of_ne hnC fun h => hc (by rw [hC0]; exact BitVec.eq_of_toNat_eq h)
    have hw := pair_win (c := C.toNat) hP1' (by omega) hW1 hP8 hlt
    first | exact hw.2.1 | exact hw.2.2.1 | exact hw.2.2.2.2.1 | exact hw.2.2.2.2.2)
  · -- the pair stored after `do_reserve_and_handle`
    have hn1 := hret1_14.2.1
    have hlt : (R .x12).toNat < (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := by omega
    have hw := pair_win (X := MachineState.getMem m1 (top + 18446744073709551512#64))
      (c := (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat) (by omega) (by omega) hW1 (by omega) hlt
    have hgo : ∀ a, GrowOut (updReg (Tactic.rf (R .x0) L.s1.hi (top + 18446744073709551504#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (regs .x10) (R .x12) (top + 18446744073709551504#64) (R .x12) 1#64 8#64 16#64
        (R .x15) (R .x16) (R .x17) 8#64 (regs .x11 + regs .x12 <<< 3) (R .x20 + 1#64) (R .x11 + 8#64) (R .x20)
        (MachineState.getMem M (R .x11)) (R .x24) (R .x25) (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30)
        (R .x31)) .x1 (L.base + 240#64)) M a →
        a.toNat = top.toNat - 112 ∨ a.toNat = top.toNat - 104 := fun a ha => by
      rcases growOut_hdr rfl ha with e | e <;> rw [e] <;> omega
    have hF1 : env.Frame top (SretVecOut regs m) m m1 :=
      hF.trans hret1_14 (by omega) fun a ha => Or.inl (by rcases hgo a ha with e | e <;> omega)
    have hX0 := hw.1
    have hX8 := hw.2.2.2.1
    rw [setHalfword_aligned (by omega)]
    rv_symT hp stop [74] through [70] with [hL]
    refine ih k _ _ (by omega) ?_
    unfold LInvBB ScanB LInvB Common PairsHdr
    rv_closeT
    · refine slots_keep (by omega) (fun a h1 h2 => ?_) hsl
      repeat rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
      exact keep1_1 a (BitVec.le_def.2 (by omega)) fun hg => by rcases hgo a hg with e | e <;> omega
    · refine ⟨_, rfl, rfl, rfl, ?_, by omega, by omega, by omega, by omega, by omega⟩
      rw [toNat_add_ofNat (by omega)]; omega
    all_goals obtain ⟨hx20, hnk, hpos, hCb, hnxb⟩ := hX
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [hx20, toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · rw [toNat_add_ofNat (by omega)]
      obtain ⟨-, -, hQ8⟩ := hret1_21.resolve_left (by omega)
      have h18 := hret1_18
      rw [hC0, hC8] at h18
      have hm := posOk_moved (X := m1) (P' := MachineState.getMem m1 (top + 18446744073709551512#64)) hpos
        hnC h18 hP8 hQ8 (by omega) (by omega)
      have hp := posOk_push (A := MachineState.getMem m1 (top + 18446744073709551512#64) + R .x12 <<< 4)
        (w := MachineState.getMem M (R .x11)) (x := R .x20) hm hQ8 hX0 (by omega)
        (by rw [hx20, BitVec.toNat_ofNat]; omega) hN
      exact posOk_setMem hp hQ8 (by omega) (.inr (by omega))
    · have h25 := hret1_25
      simp only [gaBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        (Runtime.SavedT.hdr_at top _ M).1] at h25
      have e16' : (16#64 : Word).toNat = 16 := rfl
      have e1' : (1#64 : Word).toNat = 1 := rfl
      rw [e16', e1'] at h25
      have hc' : (MachineState.getMem M (top + 18446744073709551504#64)).toNat = C.toNat := by rw [hC0]
      have hcn := congrArg BitVec.toNat hc
      omega
  · -- the pair stored with room
    have hlt : (R .x12).toNat < C.toNat :=
      Nat.lt_of_le_of_ne hnC fun h => hc (by rw [hC0]; exact BitVec.eq_of_toNat_eq h)
    have hw := pair_win (c := C.toNat) hP1' (by omega) hW1 hP8 hlt
    rw [setHalfword_aligned (by rw [hw.2.2.2.1]; omega)]
    rv_symT hp stop [74] through [70] with [hL]
    refine ih k _ _ (by omega) ?_
    unfold LInvBB ScanB LInvB Common PairsHdr
    rv_closeT
    · refine ⟨C, hC0, hC8, rfl, ?_, hC, hC63, hP1, hP2, hP8⟩
      rw [toNat_add_ofNat (by omega)]; omega
    all_goals obtain ⟨hx20, hnk, hpos, hCb, hnxb⟩ := hX
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [hx20, toNat_add_ofNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · rw [toNat_add_ofNat (by omega)]
      have hp := posOk_push (A := R .x10 + R .x12 <<< 4) (w := MachineState.getMem M (R .x11)) (x := R .x20) hpos hP8
        hw.1 (by omega) (by rw [hx20, BitVec.toNat_ofNat]; omega) hN
      exact posOk_setMem hp hP8 (by omega) (.inr (by omega))
    · have hw0 := hw.1
      have hw8 := hw.2.2.2.1
      rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
        (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
      simp only [Tactic.rf]
      rw [toNat_add_ofNat (by omega)]; omega


/-- A sort's `Fits` from the bound on `NEXT` before it. -/
theorem lin_fit {a e b x n N H : Nat} (h1 : a ≤ e + b) (h2 : x = n) (h3 : n ≤ N) (h4 : e + (2000 * N + 25000) ≤ H)
    (h5 : b ≤ 526 * N + 16153) : a + (16 * x + 2070) ≤ H := by
  subst h2
  have h6 : e + (526 * N + 16153) + (16 * N + 2070) ≤ e + (2000 * N + 25000) := by clear h1 h3 h4 h5; omega
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans h1 (Nat.add_le_add_left h5 e))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 16 h3) _)) (Nat.le_trans h6 h4)

/-- **One sort's facts**: from the items' count `n`, their positions below `N` and `NEXT` at most `b` above the
    entry's, the sorted pairs' header at `top - 112` holds `n` pairs whose positions are below `N`, and `NEXT` is at
    most the sort's budget higher. -/
theorem sort_facts {env : Env} {m M M' : MachineState} {r : Reg → Word} {top : Word} {n N b : Nat}
    (hE : ∀ c < (r .x12).toNat, ∃ j < (r .x12).toNat,
      M'.getMem (vecPtr M' (top + 18446744073709551504#64) + BitVec.ofNat 64 (16 * c)) =
          CountingSortPairsB.itemW M r j ∧
        M'.getHalfword (vecPtr M' (top + 18446744073709551504#64) + BitVec.ofNat 64 (16 * c) + 8#64) =
          CountingSortPairsB.itemH M r j)
    (hlen : vecLen M' (top + 18446744073709551504#64) = r .x12)
    (hnx' : (env.next M').toNat ≤ (env.next M).toNat + CountingSortPairsB.csBudget r M)
    (hn : (r .x12).toNat = n) (hpos : PosOk M (r .x11) n N) (hnx : (env.next M).toNat ≤ (env.next m).toNat + b) :
    (M'.getMem (top + 18446744073709551520#64)).toNat = n ∧
      PosOk M' (M'.getMem (top + 18446744073709551512#64)) n N ∧
      (env.next M').toNat ≤ (env.next m).toNat + (b + (16 * n + 2070)) := by
  obtain ⟨-, -, -, c4, c5⟩ := Runtime.SavedT.hdr_at top 18446744073709551504#64 M'
  rw [c5] at hlen
  rw [c4] at hE
  unfold CountingSortPairsB.csBudget at hnx'
  rw [hn] at hnx'
  refine ⟨?_, fun c hc => ?_, Nat.le_trans hnx'
    (by clear * - hnx; omega)⟩
  · show (M'.getMem (top + (18446744073709551504#64 + 16#64))).toNat = n
    rw [hlen, hn]
  obtain ⟨j, hj, -, h2⟩ := hE c (by omega)
  rw [show top + 18446744073709551512#64 = top + (18446744073709551504#64 + 8#64) from rfl, h2]
  exact hpos j (by omega)

/-- A sort's result's buffer, unless empty, allocated since the entry. -/
theorem fresh_ptr {env : Env} {m M M' : MachineState} {x top : Word}
    (hlen : vecLen M' (top + 18446744073709551504#64) = x)
    (hfr : x.toNat = 0 ∨ env.Fresh M M' (vecPtr M' (top + 18446744073709551504#64)) (x.toNat * 16))
    (hm : (env.next m).toNat ≤ (env.next M).toNat) :
    (M'.getMem (top + 18446744073709551520#64)).toNat = 0 ∨
      (env.next m).toNat ≤ (M'.getMem (top + 18446744073709551512#64)).toNat := by
  obtain ⟨-, -, -, c4, c5⟩ := Runtime.SavedT.hdr_at top 18446744073709551504#64 M'
  rw [c5] at hlen
  rw [c4] at hfr
  rcases hfr with h | ⟨h1, -⟩
  · left; show (M'.getMem (top + (18446744073709551504#64 + 16#64))).toNat = 0
    rw [hlen]; exact h
  · right; exact Nat.le_trans hm h1

set_option hygiene false in
/-- The slots after four sorts. -/
local macro "slots4" : tactic => `(tactic| (
  refine slots_keep (by omega) (fun a h1 h2 => ?_) hsl
  have hle : top + 18446744073709551504#64 ≤ a := BitVec.le_def.2 (by omega)
  have hns : ∀ (R' : Reg → Word) (X : MachineState), R' .x10 = top + 18446744073709551504#64 →
      ¬SretVecOut R' X a := fun R' X hx hs => absurd (sret_hdr (by omega) hx hs) (by omega)
  rw [keep4_1 a hle (hns _ _ rfl), keep3_1 a hle (hns _ _ rfl), keep2_1 a hle (hns _ _ rfl),
    keep1_1 a hle (hns _ _ rfl)]))

-- Four calls, their frames, the slots kept across them and each sort's `Fits` exceed the default budget.
set_option maxHeartbeats 2000000 in
set_option rv_sym.heap true in
/-- **The first four sorts**, from instruction 132 to instruction 179. -/
theorem sorts1 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hn : 112 ≤ need) (hnS : 112 + needS ≤ need)
    (hcs : HoldsT env p L.countingSortTU64U16EGroupByWordClosure2.idx needS (CountingSortPairsB.PreB env)
      (fun r m r' m' => CountingSortPairsB.PostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + CountingSortPairsB.csBudget r m) SretVecOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + gbBudget regs m ≤ env.heapEnd.toNat)
    (h179 : ∀ R M, InvSB env m top ret regs (462 * (regs .x12).toNat + 9943) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 179, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv132B env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨hI, hX⟩ := hI
  obtain ⟨⟨-, -, -, -, hsl, hF, hSt, hcode⟩, -, hB⟩ := id hI
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  rv_introT hI
  rv_symT hp stop [179] with [hL] using [hcs]
  all_goals
    have hgb := hfit
    unfold gbBudget at hgb
    obtain ⟨hn0, hpos0, hnx0⟩ := hX
  · simp only [Fits, CountingSortPairsB.csBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact lin_fit (b := 398 * (regs .x12).toNat + 1663) (by rwa [Nat.add_assoc] at hnx0) rfl hn0 hgb
      (by clear * - hn0; omega)
  · show BufT env m1 (MachineState.getMem m1 (top + 18446744073709551520#64))
      (MachineState.getMem m1 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  · have s1 := sort_facts (m := m) (b := 398 * (regs .x12).toNat + 1663) hret1_24 hret1_22 hret1_25 rfl hpos0
      (by rwa [Nat.add_assoc] at hnx0)
    simp only [Fits, CountingSortPairsB.csBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact lin_fit s1.2.2 s1.1 hn0 hgb (by clear * - hn0; omega)
  · show BufT env m2 (MachineState.getMem m2 (top + 18446744073709551520#64))
      (MachineState.getMem m2 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩
  · have s1 := sort_facts (m := m) (b := 398 * (regs .x12).toNat + 1663) hret1_24 hret1_22 hret1_25 rfl hpos0
      (by rwa [Nat.add_assoc] at hnx0)
    have s2 := sort_facts (m := m) hret2_24 hret2_22 hret2_25 s1.1 s1.2.1 s1.2.2
    simp only [Fits, CountingSortPairsB.csBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact lin_fit s2.2.2 s2.1 hn0 hgb (by clear * - hn0; omega)
  · show BufT env m3 (MachineState.getMem m3 (top + 18446744073709551520#64))
      (MachineState.getMem m3 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret3_16, ⟨hret3_17, hret3_18, hret3_19, hret3_20⟩, hret3_21⟩
  · have s1 := sort_facts (m := m) (b := 398 * (regs .x12).toNat + 1663) hret1_24 hret1_22 hret1_25 rfl hpos0
      (by rwa [Nat.add_assoc] at hnx0)
    have s2 := sort_facts (m := m) hret2_24 hret2_22 hret2_25 s1.1 s1.2.1 s1.2.2
    have s3 := sort_facts (m := m) hret3_24 hret3_22 hret3_25 s2.1 s2.2.1 s2.2.2
    simp only [Fits, CountingSortPairsB.csBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact lin_fit s3.2.2 s3.1 hn0 hgb (by clear * - hn0; omega)
  have s1 := sort_facts (m := m) (b := 398 * (regs .x12).toNat + 1663) hret1_24 hret1_22 hret1_25 rfl hpos0
      (by rwa [Nat.add_assoc] at hnx0)
  have s2 := sort_facts (m := m) hret2_24 hret2_22 hret2_25 s1.1 s1.2.1 s1.2.2
  have s3 := sort_facts (m := m) hret3_24 hret3_22 hret3_25 s2.1 s2.2.1 s2.2.2
  have s4 := sort_facts (m := m) hret4_24 hret4_22 hret4_25 s3.1 s3.2.1 s3.2.2
  refine h179 _ _ ⟨⟨?_, rfl, rfl, ⟨hret4_16, ⟨hret4_17, hret4_18, hret4_19, hret4_20⟩, hret4_21⟩⟩,
    by rw [s4.1]; exact hn0, by rw [s4.1]; exact s4.2.1, Nat.le_trans s4.2.2 (by clear * - hn0; omega),
    fresh_ptr hret4_22 hret4_23 (Nat.le_trans hnm (Nat.le_trans hret1_14.1 (Nat.le_trans hret2_14.1
      hret3_14.1)))⟩
  unfold Common
  rv_closeT
  slots4

-- Four calls, their frames, the slots kept across them and each sort's `Fits` exceed the default budget.
set_option maxHeartbeats 2000000 in
set_option rv_sym.heap true in
/-- **The last four sorts**, from instruction 179 to instruction 227. -/
theorem sorts2 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hn : 112 ≤ need) (hnS : 112 + needS ≤ need)
    (hcs : HoldsT env p L.countingSortTU64U16EGroupByWordClosure2.idx needS (CountingSortPairsB.PreB env)
      (fun r m r' m' => CountingSortPairsB.PostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + CountingSortPairsB.csBudget r m) SretVecOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + gbBudget regs m ≤ env.heapEnd.toNat)
    (h227 : ∀ R M, InvSB env m top ret regs (526 * (regs .x12).toNat + 18223) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 227, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, InvSB env m top ret regs (462 * (regs .x12).toNat + 9943) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 179, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨hI, hX⟩ := hI
  obtain ⟨⟨-, -, -, -, hsl, hF, hSt, hcode⟩, -, -, hV⟩ := id hI
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  rv_introT hI
  have hB0 := pairs_buf hV
  rv_symT hp stop [227] with [hL] using [hcs]
  all_goals
    have hgb := hfit
    unfold gbBudget at hgb
    obtain ⟨hn0, hpos0, hnx0, -⟩ := hX
  · simp only [Fits, CountingSortPairsB.csBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact lin_fit (b := 462 * (regs .x12).toNat + 9943) hnx0 rfl hn0 hgb
      (by clear * - hn0; omega)
  · show BufT env m1 (MachineState.getMem m1 (top + 18446744073709551520#64))
      (MachineState.getMem m1 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  · have s1 := sort_facts (m := m) (b := 462 * (regs .x12).toNat + 9943)
      (n := (M.getMem (top + 18446744073709551520#64)).toNat) hret1_24 hret1_22 hret1_25 rfl hpos0
      hnx0
    simp only [Fits, CountingSortPairsB.csBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact lin_fit s1.2.2 s1.1 hn0 hgb (by clear * - hn0; omega)
  · show BufT env m2 (MachineState.getMem m2 (top + 18446744073709551520#64))
      (MachineState.getMem m2 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩
  · have s1 := sort_facts (m := m) (b := 462 * (regs .x12).toNat + 9943)
      (n := (M.getMem (top + 18446744073709551520#64)).toNat) hret1_24 hret1_22 hret1_25 rfl hpos0
      hnx0
    have s2 := sort_facts (m := m) hret2_24 hret2_22 hret2_25 s1.1 s1.2.1 s1.2.2
    simp only [Fits, CountingSortPairsB.csBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact lin_fit s2.2.2 s2.1 hn0 hgb (by clear * - hn0; omega)
  · show BufT env m3 (MachineState.getMem m3 (top + 18446744073709551520#64))
      (MachineState.getMem m3 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret3_16, ⟨hret3_17, hret3_18, hret3_19, hret3_20⟩, hret3_21⟩
  · have s1 := sort_facts (m := m) (b := 462 * (regs .x12).toNat + 9943)
      (n := (M.getMem (top + 18446744073709551520#64)).toNat) hret1_24 hret1_22 hret1_25 rfl hpos0
      hnx0
    have s2 := sort_facts (m := m) hret2_24 hret2_22 hret2_25 s1.1 s1.2.1 s1.2.2
    have s3 := sort_facts (m := m) hret3_24 hret3_22 hret3_25 s2.1 s2.2.1 s2.2.2
    simp only [Fits, CountingSortPairsB.csBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact lin_fit s3.2.2 s3.1 hn0 hgb (by clear * - hn0; omega)
  have s1 := sort_facts (m := m) (b := 462 * (regs .x12).toNat + 9943)
      (n := (M.getMem (top + 18446744073709551520#64)).toNat) hret1_24 hret1_22 hret1_25 rfl hpos0
      hnx0
  have s2 := sort_facts (m := m) hret2_24 hret2_22 hret2_25 s1.1 s1.2.1 s1.2.2
  have s3 := sort_facts (m := m) hret3_24 hret3_22 hret3_25 s2.1 s2.2.1 s2.2.2
  have s4 := sort_facts (m := m) hret4_24 hret4_22 hret4_25 s3.1 s3.2.1 s3.2.2
  refine h227 _ _ ⟨⟨?_, rfl, rfl, ⟨hret4_16, ⟨hret4_17, hret4_18, hret4_19, hret4_20⟩, hret4_21⟩⟩,
    by rw [s4.1]; exact hn0, by rw [s4.1]; exact s4.2.1, Nat.le_trans s4.2.2 (by clear * - hn0; omega),
    fresh_ptr hret4_22 hret4_23 (Nat.le_trans hnm (Nat.le_trans hret1_14.1 (Nat.le_trans hret2_14.1
      hret3_14.1)))⟩
  unfold Common
  rv_closeT
  slots4

end Rv64mc.Proof.Bytecode.GroupByWordB
