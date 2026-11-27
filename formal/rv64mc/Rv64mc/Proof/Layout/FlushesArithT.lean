/-
  Rv64mc.Proof.Layout.FlushesArithT

  **`flushes_arith(sret, opcode, flag)` (188) is total** (`total`) over `FlushesArithPartsT`'s contract: it stores
  `Flushes::default()` at `sp + 8` (`FlushesDefaultT.default`), `state_step`s it (`StateStepFootT`), allocates a block
  of five `Form`s, fills it with `col(2, 0)`, `col(3, 0)`, `col(4, 0)`, `constant(0)` twice, and passes it to
  `Flushes::bytecode(self, 12, opcode, ·)` (`BytecodeT`); then `prod(1, 2, 0)` and `memory_cols` over its first static
  column pair, `prod(1, 3, 0)` and `memory_cols` over its second (`MemoryColsFootT`); then on `flag` the two sums over
  the static triples (`sumA_ok`) or the two `add`s of `col`s (`addA_ok`, `addB_ok`); then `fin_ok`. Every `Flushes`
  step grows the `Flushes` only by fresh memory, so its whole footprint lies at or above `NEXT` at the entry, which
  `FlushesArithBaseT.Base` carries from part to part.

  The body is cut at instruction 38 (after the three `col`s), 82 (after `bytecode`), at the branch's two targets (111,
  155), 185 (between the two `add`s) and at the join (216).

  ## Main definitions

  * `MCPre`, `MCPost`

  ## Main results

  * `mc_pre`, `cols_ok`, `total`
-/

import Rv64mc.Proof.Layout.FlushesArithPartsT
import Rv64mc.Proof.Layout.StateStepFootT
import Rv64mc.Proof.Layout.BytecodeT

namespace Rv64mc.Proof.Layout.FlushesArithT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesArithBaseT (Base self base_call base_flush)
open Rv64mc.Proof.Layout.MemoryIfT (Fresh40)
open Rv64mc.Proof.Layout.FlushesArithPartsT
open Rv64mc.Gen.Verifier.Layout.FlushesArith (Link tmpl d_c48_d54022a9_words d_c72_414ecd3a_words
  d_c16_493630ab_words d_c16_1f281a4e_words)

variable {env : Env}

/-- `memory_cols`' precondition, sealed. -/
@[irreducible] def MCPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := MemoryColsT.PreT env regs m

/-- `memory_cols`' second postcondition, sealed. -/
@[irreducible] def MCPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  MemoryColsFootT.PostF env regs m r' m'

/-- **`memory_cols`' precondition** at a call from `top - 384`: `self`, `address` the `Form` at `top - 304`, the
    columns a static table of two words. -/
theorem mc_pre {ret top : Word} {regs R : Reg → Word} {m M : MachineState} {D : DataRef} {ws : List Word}
    (hB : Base env ret top regs m M) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (P : FormT env M (top + 18446744073709551312#64))
    (hd : DataRef.InData env [(D, ws)]) (hl : ws.length = 2)
    (s2 : R .x2 = top + 18446744073709551232#64) (s10 : R .x10 = self top)
    (s11 : R .x11 = top + 18446744073709551312#64) (s13 : R .x13 = D.hi + D.lo) (s14 : R .x14 = 2#64) :
    MCPre env R M := by
  have hlay := env.layout
  have htl := hW.top_le
  have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  obtain ⟨hw, ha⟩ := FlushesArithBaseT.tbl_win hd hW (by rw [hl]; decide) (by rw [hl]; decide)
  rw [hl] at hw
  obtain ⟨f1, f2, f3⟩ := flushesT_of hB hW hlim h16
  unfold MCPre MemoryColsT.PreT
  rw [s2, s10, s11, s13, s14]
  exact ⟨f1, f2, f3, ⟨by omega, by omega⟩, P, by decide, hw, ha⟩

/-- **`Base` after `memory_cols`**, from its second postcondition. -/
theorem mc_post {ret top : Word} {regs R r : Reg → Word} {m M m' : MachineState} (hB : Base env ret top regs m M)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551232#64) (PairT.OutT R M) M m') (hc : m'.code = M.code)
    (hs : env.Static m') (hP : MCPost env R M r m') (r10 : R .x10 = self top) : Base env ret top regs m m' := by
  unfold MCPost MemoryColsFootT.PostF at hP
  obtain ⟨⟨hF, -⟩, hG⟩ := hP
  rw [r10] at hF hG
  exact base_flush hB hW hlim hf hc hs r10 hF hG

/-- `bytecode`'s precondition, sealed. -/
@[irreducible] def BPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := BytecodeT.PreT env regs m

/-- `bytecode`'s postcondition, sealed. -/
@[irreducible] def BPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  BytecodeT.PostT env regs m r' m'

/-- The operands' stores: the four frame `Form`s' words into `B + 24 .. B + 120`, then the header `(5, B, 5)` at
    `sp + 0x38` (`top - 328`). -/
def cpB (M : MachineState) (top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Word) : MachineState :=
  ((((((((((((((M.setMem (B + 24#64) v0).setMem (B + 32#64) v1).setMem (B + 40#64) v2).setMem (B + 48#64) v3).setMem
    (B + 56#64) v4).setMem (B + 64#64) v5).setMem (B + 72#64) v6).setMem (B + 80#64) v7).setMem (B + 88#64) v8).setMem
    (B + 96#64) v9).setMem (B + 104#64) v10).setMem (B + 112#64) v11).setMem (top + 18446744073709551288#64)
    5#64).setMem (top + 18446744073709551296#64) B).setMem (top + 18446744073709551304#64) 5#64

set_option hygiene false in
/-- A read of `cpB` at one of its stores. -/
local macro "rdS" : tactic => `(tactic| (unfold cpB; (repeat (rw [get_ne (by omega)])); rw [MachineState.getMem_setMem_eq]))

/-- A `Form` whose terms lie from `B + 120` on. -/
def TAbove (M : MachineState) (a : Word) (B : Word) : Prop :=
  (vecLen M a).toNat = 0 ∨ B.toNat + 120 ≤ (vecPtr M a).toNat

/-- **The operands' stores**: `Base` kept, and `bytecode`'s precondition, the vector at `top - 328` of the five
    `Form`s (`B`'s own and the four whose words are stored), each with its terms from `B + 120` on. -/
theorem cpB_ok {ret top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : Base env ret top regs m M) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (hB8 : B.toNat % 8 = 0) (hBlo : (env.next m).toNat ≤ B.toNat)
    (hBhi : B.toNat + 120 ≤ (env.next M).toNat) (hFB : ∀ x, FlushesMoveT.FFoot M (self top) x → x.toNat < B.toNat)
    (G0 : FormT env M B) (T0 : TAbove M B B)
    (G1 : FormT env M (top + 18446744073709551504#64)) (T1 : TAbove M (top + 18446744073709551504#64) B)
    (G2 : FormT env M (top + 18446744073709551528#64)) (T2 : TAbove M (top + 18446744073709551528#64) B)
    (G3 : FormT env M (top + 18446744073709551552#64)) (T3 : TAbove M (top + 18446744073709551552#64) B)
    (G4 : FormT env M (top + 18446744073709551312#64)) (T4 : TAbove M (top + 18446744073709551312#64) B)
    (e0 : v0 = M.getMem (top + 18446744073709551504#64)) (e1 : v1 = M.getMem (top + 18446744073709551512#64))
    (e2 : v2 = M.getMem (top + 18446744073709551520#64)) (e3 : v3 = M.getMem (top + 18446744073709551528#64))
    (e4 : v4 = M.getMem (top + 18446744073709551536#64)) (e5 : v5 = M.getMem (top + 18446744073709551544#64))
    (e6 : v6 = M.getMem (top + 18446744073709551552#64)) (e7 : v7 = M.getMem (top + 18446744073709551560#64))
    (e8' : v8 = M.getMem (top + 18446744073709551568#64)) (e9 : v9 = M.getMem (top + 18446744073709551312#64))
    (e10 : v10 = M.getMem (top + 18446744073709551320#64)) (e11 : v11 = M.getMem (top + 18446744073709551328#64)) :
    Base env ret top regs m (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11) ∧
      ∀ R : Reg → Word, R .x2 = top + 18446744073709551232#64 → R .x10 = self top →
        R .x13 = top + 18446744073709551288#64 → BPre env R (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11) := by
  have hlay := env.layout
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have hnM := hB.1.1.2.1
  have hge := hW.next_ge
  have bk : ∀ k, k ≤ 120 → (B + BitVec.ofNat 64 k).toNat = B.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have b24 := bk 24 (by omega); have b32 := bk 32 (by omega); have b40 := bk 40 (by omega)
  have b48 := bk 48 (by omega); have b56 := bk 56 (by omega); have b64 := bk 64 (by omega)
  have b72 := bk 72 (by omega); have b80 := bk 80 (by omega); have b88 := bk 88 (by omega)
  have b96 := bk 96 (by omega); have b104 := bk 104 (by omega); have b112 := bk 112 (by omega)
  have t1 := top_sub (top := top) (c := 18446744073709551288#64) (k := 328) rfl (by omega)
  have t2 := top_sub (top := top) (c := 18446744073709551296#64) (k := 320) rfl (by omega)
  have t3 := top_sub (top := top) (c := 18446744073709551304#64) (k := 312) rfl (by omega)
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have rd : ∀ x : Word, (x.toNat < B.toNat + 24 ∨ B.toNat + 120 ≤ x.toNat) →
      (x.toNat ≠ top.toNat - 328 ∧ x.toNat ≠ top.toNat - 320 ∧ x.toNat ≠ top.toNat - 312) →
      (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11).getMem x = M.getMem x := fun x h1 h2 => by
    unfold cpB
    rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
      get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
      get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have hn : env.next (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11) = env.next M :=
    rd _ (.inr (by omega)) ⟨by omega, by omega, by omega⟩
  have hc : (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11).code = M.code := by
    unfold cpB; simp only [MachineState.code_setMem]
  have hs : env.Static (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11) := by
    unfold cpB
    refine Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store
      (Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store
      (Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store
      hB.1.2.2.1 ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> omega
  have hBS := FlushesArithBaseT.base_write (lo := B.toNat) (hi := B.toNat + 120) hB hW hlim h16 hBlo hBhi hFB hc hs
    fun x h1 h2 => rd x (by omega) ⟨by omega, by omega, by omega⟩
  refine ⟨hBS, fun R s2 s10 s13 => ?_⟩
  have hle : (env.next M).toNat ≤ (env.next (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11)).toNat := by rw [hn]
  have hb : ∀ (a : Word), FormT env M a → TAbove M a B → ∀ x : Word, (vecPtr M a).toNat ≤ x.toNat →
      x.toNat < (vecPtr M a).toNat + 40 * (vecLen M a).toNat →
      (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11).getMem x = M.getMem x := fun a G hT x l1 l2 => by
    have fa := G.foot
    rcases hT with h | h
    · rw [h] at l2; omega
    · rcases fa with h0 | ⟨-, h2, -⟩
      · rw [h0] at l2; omega
      exact rd x (.inr (by omega)) ⟨by omega, by omega, by omega⟩
  have mv : ∀ (a d : Word) (k : Nat), FormT env M a → TAbove M a B → (d.toNat = B.toNat + k) → k + 24 ≤ 120 →
      k % 8 = 0 → (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11).getMem d = M.getMem a →
      (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11).getMem (d + 8#64) = M.getMem (a + 8#64) →
      (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11).getMem (d + 16#64) = M.getMem (a + 16#64) →
      FormT env (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11) d := fun a d k G T hd hk hk8 h0 h8 h16' =>
    (StateDerivedT.FormT.move G hle (.inl ⟨by omega, by omega⟩) (by omega) h0 h8 h16' (hb a G T)).1
  have e8 : ∀ c d : Word, c + 8#64 = d → B + c + 8#64 = B + d := fun c d h => StateDerivedT.add_add h
  have hp : vecPtr (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11) (top + 18446744073709551288#64) = B := by
    rw [Runtime.VecHdrT.vecPtr_eq, StateDerivedT.add_add (d := 18446744073709551296#64) rfl]; rdS
  have hl : vecLen (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11) (top + 18446744073709551288#64) = 5#64 := by
    rw [Runtime.VecHdrT.vecLen_eq, StateDerivedT.add_add (d := 18446744073709551304#64) rfl]; rdS
  have hcap : (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11).getMem (top + 18446744073709551288#64) = 5#64 := by
    rdS
  obtain ⟨f1, f2, f3⟩ := flushesT_of hBS hW hlim h16
  unfold BPre BytecodeT.PreT FromElemVecFormT.VecFormT
  rw [s2, s10, s13, hp, hl]
  have r1 := Runtime.SavedT.hdr_at top 18446744073709551288#64
    (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11)
  refine ⟨f1, f2, f3, ⟨by omega, by omega⟩, ⟨.inr ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩,
    ⟨.inr ⟨by omega, by simp only [Layouts.RawVecInner.byteSize]; omega⟩, by omega, ?_, ?_⟩,
    ?_⟩, fun j hj => ?_⟩
  · have hpB : (cpB M top B v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11).getMem (top + 18446744073709551296#64) = B := by
      rdS
    rw [r1.1, r1.2.1, hcap, show (18446744073709551288#64 : Word) + 8#64 = 18446744073709551296#64 from rfl, hpB]
    exact .inr ⟨by omega, by unfold Env.Live; rw [hn, show (5#64 : Word).toNat = 5 from rfl]; omega, hB8⟩
  · rw [r1.1, hcap]; decide
  · rw [hl, Runtime.VecHdrT.vecCap_eq, hcap]
  · rw [show (5#64 : Word).toNat = 5 from rfl] at hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      refine FormReprT.FormT.keep G0 hle (fun x l1 l2 => rd x (.inl (by omega)) ⟨by omega, by omega, by omega⟩) (hb B G0 T0)
    · show FormT env _ (B + 24#64)
      exact mv _ _ 24 G1 T1 b24 (by omega) (by omega) (by rw [← e0]; rdS)
        (by rw [e8 24#64 32#64 rfl, StateDerivedT.add_add (d := 18446744073709551512#64) rfl, ← e1]; rdS)
        (by rw [StateDerivedT.add_add (t := B) (c := 24#64) (d := 40#64) rfl, StateDerivedT.add_add (d := 18446744073709551520#64) rfl, ← e2]; rdS)
    · show FormT env _ (B + 48#64)
      exact mv _ _ 48 G2 T2 b48 (by omega) (by omega) (by rw [← e3]; rdS)
        (by rw [e8 48#64 56#64 rfl, StateDerivedT.add_add (d := 18446744073709551536#64) rfl, ← e4]; rdS)
        (by rw [StateDerivedT.add_add (t := B) (c := 48#64) (d := 64#64) rfl, StateDerivedT.add_add (d := 18446744073709551544#64) rfl, ← e5]; rdS)
    · show FormT env _ (B + 72#64)
      exact mv _ _ 72 G3 T3 b72 (by omega) (by omega) (by rw [← e6]; rdS)
        (by rw [e8 72#64 80#64 rfl, StateDerivedT.add_add (d := 18446744073709551560#64) rfl, ← e7]; rdS)
        (by rw [StateDerivedT.add_add (t := B) (c := 72#64) (d := 88#64) rfl, StateDerivedT.add_add (d := 18446744073709551568#64) rfl, ← e8']; rdS)
    · show FormT env _ (B + 96#64)
      exact mv _ _ 96 G4 T4 b96 (by omega) (by omega) (by rw [← e9]; rdS)
        (by rw [e8 96#64 104#64 rfl, StateDerivedT.add_add (d := 18446744073709551320#64) rfl, ← e10]; rdS)
        (by rw [StateDerivedT.add_add (t := B) (c := 96#64) (d := 112#64) rfl, StateDerivedT.add_add (d := 18446744073709551328#64) rfl, ← e11]; rdS)

section Body

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
include hp hL hstop hneed hW h16

set_option rv_sym.heap true in
/-- **The two column pairs** (instruction 82): `prod(1, 2, 0)` at `sp + 0x50` and `memory_cols` over the first static
    pair, `prod(1, 3, 0)` and `memory_cols` over the second, then the branch on `flag` (`s1`). -/
theorem cols_ok {needP needM : Nat} (hnP : 384 + needP ≤ need) (hnM : 384 + needM ≤ need)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmc : HoldsT env p L.memoryCols.idx needM (MCPre env) (MCPost env) PairT.OutT AbortStop)
    (hd0 : DataRef.InData env [(L.d_c16_493630ab, d_c16_493630ab_words)])
    (hd1 : DataRef.InData env [(L.d_c16_1f281a4e, d_c16_1f281a4e_words)])
    (hA : ∀ R M, BRegs top regs R → Base env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩)
    (hB' : ∀ R M, BRegs top regs R → Base env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 310, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BRegs top regs R → R .x9 = regs .x12 → Base env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR h9 hB
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have hX := PLift.up hB
  clear hB
  rv_introT hR
  rv_symT hp stop [222, 310] with [hL, hlim] using [hprod, hmc]
  all_goals have hB := hX.down
  · exact hB.1.1.2.1
  all_goals
    have hlay := env.layout
    have htl := hW.top_le
    obtain ⟨hB1, P1, -, -, -⟩ := col_ok (k := 304) hB hW hlim h16 (top_sub rfl (by omega)) (by omega) (by omega)
      (by omega) hret1_14 hret1_19 hret1_15 rfl hret1_16 ⟨hret1_17, hret1_18⟩ rfl
  · exact mc_pre hB1 hW hlim h16 P1 hd0 rfl rfl rfl rfl rfl rfl
  all_goals
    have hB2 := mc_post hB1 hW hlim hret2_14 hret2_17 hret2_15 hret2_16 rfl
    obtain ⟨hB3, P3, -, -, -⟩ := col_ok (k := 304) hB2 hW hlim h16 (top_sub rfl (by omega)) (by omega) (by omega)
      (by omega) hret3_14 hret3_19 hret3_15 rfl hret3_16 ⟨hret3_17, hret3_18⟩ rfl
  · exact mc_pre hB3 hW hlim h16 P3 hd1 rfl rfl rfl rfl rfl rfl
  all_goals have hB4 := mc_post hB3 hW hlim hret4_14 hret4_17 hret4_15 hret4_16 rfl
  · exact hB' _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hB4
  · exact hA _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hB4

set_option rv_sym.heap true in
/-- **The operands and `bytecode`** (instruction 38): `constant(0)` at `sp + 0x140` and at `sp + 0x50`, the block `B`
    filled with the five `Form`s, its header `(5, B, 5)` at `sp + 0x38`, `Flushes::bytecode(self, 12, opcode, ·)`. -/
theorem bc_ok {needB : Nat} (hnK : 384 + Constant.need ≤ need) (hnB : 384 + needB ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx)
    (hbc : HoldsT env p L.bytecode.idx needB (BPre env) (BPost env) PairT.OutT AbortStop)
    (hnext : ∀ R M, BRegs top regs R → R .x9 = regs .x12 → Base env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M (B : Word), BRegs top regs R → R .x9 = regs .x12 → R .x18 = regs .x11 → R .x19 = B →
      Base env ret top regs m M → B.toNat % 8 = 0 → (env.next m).toNat ≤ B.toNat →
      B.toNat + 120 ≤ (env.next M).toNat → (∀ x, FlushesMoveT.FFoot M (self top) x → x.toNat < B.toNat) →
      FormT env M B → Fresh40 M B (B.toNat + 120) (env.next M).toNat →
      FormT env M (top + 18446744073709551504#64) →
      Fresh40 M (top + 18446744073709551504#64) (B.toNat + 120) (env.next M).toNat →
      FormT env M (top + 18446744073709551528#64) →
      Fresh40 M (top + 18446744073709551528#64) (B.toNat + 120) (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B hR h9 h18 h19 hB hB8 hBlo hBhi hFB G2 F2 G3 F3 G4 F4
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hFB (And.intro G2 (And.intro F2 (And.intro G3 (And.intro F3
    (And.intro G4 F4)))))))
  clear hB hFB G2 F2 G3 F3 G4 F4
  rv_introT hR
  rv_symT hp stop [164] with [hL, hlim] using [hconst (Model.ofLimbsW (0#64, 0#64)), hbc]
  all_goals (trace_state; sorry)

end Body

end Rv64mc.Proof.Layout.FlushesArithT
