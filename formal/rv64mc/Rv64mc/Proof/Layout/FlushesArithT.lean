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
local macro "rdS" : tactic => `(tactic| (unfold cpB; (repeat (rw [get_ne (by omega)])); rw
    [MachineState.getMem_setMem_eq]))

/-- A `Form` whose terms lie from `B + 120` on. -/
def TAbove (M : MachineState) (a : Word) (B : Word) : Prop :=
  (vecCap M a).toNat = 0 ∨ B.toNat + 120 ≤ (vecPtr M a).toNat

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
    have hlc := G.1.2.2
    rcases hT with h | h
    · rw [h] at hlc; omega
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
    · simp only [Nat.mul_zero, BitVec.add_zero]
      refine FormReprT.FormT.keep G0 hle (fun x l1 l2 => rd x (.inl (by omega)) ⟨by omega, by omega, by omega⟩) (hb B
          G0 T0)
    · show FormT env _ (B + 24#64)
      exact mv _ _ 24 G1 T1 b24 (by omega) (by omega) (by rw [← e0]; rdS)
        (by rw [e8 24#64 32#64 rfl, StateDerivedT.add_add (d := 18446744073709551512#64) rfl, ← e1]; rdS)
        (by rw [StateDerivedT.add_add (t := B) (c := 24#64) (d := 40#64) rfl, StateDerivedT.add_add (d :=
            18446744073709551520#64) rfl, ← e2]; rdS)
    · show FormT env _ (B + 48#64)
      exact mv _ _ 48 G2 T2 b48 (by omega) (by omega) (by rw [← e3]; rdS)
        (by rw [e8 48#64 56#64 rfl, StateDerivedT.add_add (d := 18446744073709551536#64) rfl, ← e4]; rdS)
        (by rw [StateDerivedT.add_add (t := B) (c := 48#64) (d := 64#64) rfl, StateDerivedT.add_add (d :=
            18446744073709551544#64) rfl, ← e5]; rdS)
    · show FormT env _ (B + 72#64)
      exact mv _ _ 72 G3 T3 b72 (by omega) (by omega) (by rw [← e6]; rdS)
        (by rw [e8 72#64 80#64 rfl, StateDerivedT.add_add (d := 18446744073709551560#64) rfl, ← e7]; rdS)
        (by rw [StateDerivedT.add_add (t := B) (c := 72#64) (d := 88#64) rfl, StateDerivedT.add_add (d :=
            18446744073709551568#64) rfl, ← e8']; rdS)
    · show FormT env _ (B + 96#64)
      exact mv _ _ 96 G4 T4 b96 (by omega) (by omega) (by rw [← e9]; rdS)
        (by rw [e8 96#64 104#64 rfl, StateDerivedT.add_add (d := 18446744073709551320#64) rfl, ← e10]; rdS)
        (by rw [StateDerivedT.add_add (t := B) (c := 96#64) (d := 112#64) rfl, StateDerivedT.add_add (d :=
            18446744073709551328#64) rfl, ← e11]; rdS)

/-- **A heap `Form` kept by a call** from `t` that writes nothing of the caller's below `t`'s stack. -/
theorem heap_keep {t a : Word} {out : Word → Prop} {M M' : MachineState} (hf : env.Frame t out M M')
    (G : FormT env M a) (ha : a.toNat + 24 ≤ (env.next M).toNat)
    (ho : ∀ x, out x → env.stackLimit.toNat ≤ x.toNat) :
    FormT env M' a ∧ vecPtr M' a = vecPtr M a ∧ vecCap M' a = vecCap M a := by
  have hlay := env.layout
  have hnM := hf.2.1
  have hn := hf.1
  have fb := G.foot
  have k : ∀ x : Word, x.toNat < (env.next M).toNat → M'.getMem x = M.getMem x := fun x hx =>
    fkeep hf (.inl (by omega)) (.inl hx) (fun e => by rw [e] at hx; omega) fun h => by have := ho x h; omega
  refine ⟨FormReprT.FormT.keep G hn (fun x l1 l2 => k x (by omega)) fun x l1 l2 => k x (by
    rcases fb with h | ⟨-, h, -⟩ <;> omega), ?_, ?_⟩
  · rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact k _ (by rw [toNat_add_ofNat (by omega)]; omega)
  · rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq]; exact k _ (by omega)

theorem termOut_stack {R : Reg → Word} {M : MachineState} {x c : Word} (hx : Spec.Layout.Term.Out R M x)
    (r : R .x10 = c) (hc : env.stackLimit.toNat ≤ c.toNat) : env.stackLimit.toNat ≤ x.toNat := by
  unfold Spec.Layout.Term.Out InRange at hx; rw [r] at hx; omega

theorem termOut_in {R : Reg → Word} {M : MachineState} {x c : Word} (hx : Spec.Layout.Term.Out R M x)
    (r : R .x10 = c) : c.toNat ≤ x.toNat ∧ x.toNat < c.toNat + 24 := by
  unfold Spec.Layout.Term.Out InRange at hx; rw [r] at hx; simp only [Layouts.Form.byteSize] at hx; omega

/-- **`Base` after `bytecode`**, from its postcondition. -/
theorem b_post {ret top : Word} {regs R r : Reg → Word} {m M m' : MachineState} (hB : Base env ret top regs m M)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551232#64) (PairT.OutT R M) M m') (hc : m'.code = M.code)
    (hs : env.Static m') (hP : BPost env R M r m') (r10 : R .x10 = self top) : Base env ret top regs m m' := by
  unfold BPost BytecodeT.PostT at hP
  obtain ⟨⟨hF, -⟩, hG⟩ := hP
  rw [r10] at hF hG
  exact base_flush hB hW hlim hf hc hs r10 hF hG

/-- **After the two `constant`s** (`top - 64`, `top - 304`): the operands' stores give `Base` and `bytecode`'s
    precondition. -/
theorem bc_fin {ret top B : Word} {regs R1 R2 : Reg → Word} {m M m1 m2 : MachineState}
    {f1 f2 : LeanVM.Protocol.Verifier.Form}
    (hB : Base env ret top regs m M) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (hB8 : B.toNat % 8 = 0) (hBlo : (env.next m).toNat ≤ B.toNat)
    (hBhi : B.toNat + 120 ≤ (env.next M).toNat) (hFB : ∀ x, FlushesMoveT.FFoot M (self top) x → x.toNat < B.toNat)
    (G2 : FormT env M B) (F2 : Fresh40 M B (B.toNat + 120) (env.next M).toNat)
    (G3 : FormT env M (top + 18446744073709551504#64))
    (F3 : Fresh40 M (top + 18446744073709551504#64) (B.toNat + 120) (env.next M).toNat)
    (G4 : FormT env M (top + 18446744073709551528#64))
    (F4 : Fresh40 M (top + 18446744073709551528#64) (B.toNat + 120) (env.next M).toNat)
    (hret1_14 : env.Frame (top + 18446744073709551232#64) (Spec.Layout.Term.Out R1 M) M m1)
    (hret1_19 : m1.code = M.code) (hret1_15 : env.Static m1)
    (hret1_16 : FormIn (env.next M) (env.next m1) m1 (top + 18446744073709551552#64) f1)
    (a1 : TermAlT.FormAl m1 (top + 18446744073709551552#64)) (r1 : R1 .x10 = top + 18446744073709551552#64)
    (hret2_14 : env.Frame (top + 18446744073709551232#64) (Spec.Layout.Term.Out R2 m1) m1 m2)
    (hret2_19 : m2.code = m1.code) (hret2_15 : env.Static m2)
    (hret2_16 : FormIn (env.next m1) (env.next m2) m2 (top + 18446744073709551312#64) f2)
    (a2 : TermAlT.FormAl m2 (top + 18446744073709551312#64)) (r2' : R2 .x10 = top + 18446744073709551312#64) :
    Base env ret top regs m (cpB m2 top B (M.getMem (top + 18446744073709551504#64))
      (M.getMem (top + 18446744073709551512#64)) (M.getMem (top + 18446744073709551520#64))
      (M.getMem (top + 18446744073709551528#64)) (M.getMem (top + 18446744073709551536#64))
      (M.getMem (top + 18446744073709551544#64)) (m1.getMem (top + 18446744073709551552#64))
      (m1.getMem (top + 18446744073709551560#64)) (m1.getMem (top + 18446744073709551568#64))
      (m2.getMem (top + 18446744073709551312#64)) (m2.getMem (top + 18446744073709551320#64))
      (m2.getMem (top + 18446744073709551328#64))) ∧
    ∀ R : Reg → Word, R .x2 = top + 18446744073709551232#64 → R .x10 = self top →
      R .x13 = top + 18446744073709551288#64 → BPre env R (cpB m2 top B (M.getMem (top + 18446744073709551504#64))
      (M.getMem (top + 18446744073709551512#64)) (M.getMem (top + 18446744073709551520#64))
      (M.getMem (top + 18446744073709551528#64)) (M.getMem (top + 18446744073709551536#64))
      (M.getMem (top + 18446744073709551544#64)) (m1.getMem (top + 18446744073709551552#64))
      (m1.getMem (top + 18446744073709551560#64)) (m1.getMem (top + 18446744073709551568#64))
      (m2.getMem (top + 18446744073709551312#64)) (m2.getMem (top + 18446744073709551320#64))
      (m2.getMem (top + 18446744073709551328#64))) := by
  have hlay := env.layout
  have htl := hW.top_le
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have t304 := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t88 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  obtain ⟨hB1, C1, FC1, sub1, keep1⟩ := col_ok (k := 64) hB hW hlim h16 (top_sub rfl (by omega)) (by omega)
    (by omega) (by omega) hret1_14 hret1_19 hret1_15 rfl hret1_16 a1 r1
  obtain ⟨hB2, C2, FC2, sub2, keep2⟩ := col_ok (k := 304) hB1 hW hlim h16 (top_sub rfl (by omega)) (by omega)
    (by omega) (by omega) hret2_14 hret2_19 hret2_15 rfl hret2_16 a2 r2'
  have n1 := hret1_14.1
  have n2 := hret2_14.1
  have ab : ∀ (X : MachineState) (a : Word) (lo : Nat), Fresh40 X a lo (env.next X).toNat → B.toNat + 120 ≤ lo →
      TAbove X a B := fun X a lo h hl => h.imp id fun h => by omega
  have ab' : ∀ (X Y : MachineState) (a : Word), TAbove X a B → vecPtr Y a = vecPtr X a → vecCap Y a = vecCap X a →
      TAbove Y a B := fun X Y a h e1 e2 => by unfold TAbove; rw [e1, e2]; exact h
  obtain ⟨G3a, p3a, c3a⟩ := keep1 (top + 18446744073709551504#64) (by omega) (.inl (by omega)) (by omega) G3
  obtain ⟨G3b, p3b, c3b⟩ := keep2 (top + 18446744073709551504#64) (by omega) (.inr (by omega)) (by omega) G3a
  obtain ⟨G4a, p4a, c4a⟩ := keep1 (top + 18446744073709551528#64) (by omega) (.inl (by omega)) (by omega) G4
  obtain ⟨G4b, p4b, c4b⟩ := keep2 (top + 18446744073709551528#64) (by omega) (.inr (by omega)) (by omega) G4a
  obtain ⟨C1b, pC, cC⟩ := keep2 (top + 18446744073709551552#64) (by omega) (.inr (by omega)) (by omega) C1
  obtain ⟨G2a, p2a, c2a⟩ := heap_keep hret1_14 G2 (by have := G2.1.1; omega)
    fun x hx => termOut_stack (c := top + 18446744073709551552#64) hx r1 (by omega)
  obtain ⟨G2b, p2b, c2b⟩ := heap_keep hret2_14 G2a (by have := G2.1.1; omega)
    fun x hx => termOut_stack (c := top + 18446744073709551312#64) hx r2' (by omega)
  have r1 : ∀ x : Word, top.toNat - 384 ≤ x.toNat → x.toNat + 40 < top.toNat →
      ¬ (top.toNat - 64 ≤ x.toNat ∧ x.toNat < top.toNat - 40) → m1.getMem x = M.getMem x := fun x h1 h2 h3 =>
    fkeep hret1_14 (.inr (by omega)) (.inr (by have := hret1_14.2.1; omega))
      (fun e => by have := congrArg BitVec.toNat e; omega) fun ho => by
        have := termOut_in (c := top + 18446744073709551552#64) ho r1; omega
  have r2 : ∀ x : Word, top.toNat - 384 ≤ x.toNat → x.toNat + 40 < top.toNat →
      ¬ (top.toNat - 304 ≤ x.toNat ∧ x.toNat < top.toNat - 280) → m2.getMem x = m1.getMem x := fun x h1 h2 h3 =>
    fkeep hret2_14 (.inr (by omega)) (.inr (by have := hret2_14.2.1; omega))
      (fun e => by have := congrArg BitVec.toNat e; omega) fun ho => by
        have := termOut_in (c := top + 18446744073709551312#64) ho r2'; omega
  have u104 := top_sub (top := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have u96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have u80 := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
  have u72 := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  have u56 := top_sub (top := top) (c := 18446744073709551560#64) (k := 56) rfl (by omega)
  have u48 := top_sub (top := top) (c := 18446744073709551568#64) (k := 48) rfl (by omega)
  have e : ∀ x : Word, top.toNat - 120 ≤ x.toNat → x.toNat + 64 < top.toNat → M.getMem x = m2.getMem x :=
    fun x h1 h2 => ((r2 x (by omega) (by omega) (by omega)).trans (r1 x (by omega) (by omega) (by omega))).symm
  have e' : ∀ x : Word, top.toNat - 64 ≤ x.toNat → x.toNat + 40 < top.toNat → m1.getMem x = m2.getMem x :=
    fun x h1 h2 => (r2 x (by omega) (by omega) (by omega)).symm
  have T0 := ab' _ _ _ (ab' _ _ _ (ab M B _ F2 (Nat.le_refl _)) p2a c2a) p2b c2b
  have T1 := ab' _ _ _ (ab' _ _ _ (ab M _ _ F3 (Nat.le_refl _)) p3a c3a) p3b c3b
  have T2 := ab' _ _ _ (ab' _ _ _ (ab M _ _ F4 (Nat.le_refl _)) p4a c4a) p4b c4b
  have T3 := ab' _ _ _ (ab m1 _ _ FC1 hBhi) pC cC
  have T4 := ab m2 _ _ FC2 (by omega)
  have CB := cpB_ok hB2 hW hlim h16 hB8 hBlo (by omega) (fun x hx => hFB x (sub1 x (sub2 x hx))) G2b T0 G3b T1
    G4b T2 C1b T3 C2 T4 (e _ (by omega) (by omega)) (e _ (by omega) (by omega)) (e _ (by omega) (by omega))
    (e _ (by omega) (by omega)) (e _ (by omega) (by omega)) (e _ (by omega) (by omega))
    (e' _ (by omega) (by omega)) (e' _ (by omega) (by omega)) (e' _ (by omega) (by omega)) rfl rfl rfl
  exact CB

/-- `state_step`'s precondition, sealed. -/
@[irreducible] def SSPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := StateStepT.PreT env regs m

/-- `state_step`'s second postcondition, sealed. -/
@[irreducible] def SSPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  StateStepFootT.PostF env regs m r' m'

/-- The prologue's saved words and `Flushes::default()` at `sp + 8`. -/
def st0 (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551240#64) 0#64).setMem
    (top + 18446744073709551248#64) 8#64).setMem (top + 18446744073709551256#64) 0#64).setMem
    (top + 18446744073709551264#64) 0#64).setMem (top + 18446744073709551272#64) 8#64).setMem
    (top + 18446744073709551280#64) 0#64

/-- **The prologue**: `Base` at its stores, the `Flushes` at `sp + 8` empty, `state_step`'s precondition. -/
theorem st0_ok {ret top : Word} {regs : Reg → Word} {m : MachineState} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    Base env ret top regs m (st0 m top ret regs) ∧
      ∀ R : Reg → Word, R .x2 = top + 18446744073709551232#64 → R .x10 = self top → SSPre env R (st0 m top ret
          regs) := by
  have hlay := env.layout
  have htl := hW.top_le
  have t8 := top_sub (top := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have t16 := top_sub (top := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
  have t24 := top_sub (top := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
  have t32 := top_sub (top := top) (c := 18446744073709551584#64) (k := 32) rfl (by omega)
  have t40 := top_sub (top := top) (c := 18446744073709551576#64) (k := 40) rfl (by omega)
  have s0 := top_sub (top := top) (c := 18446744073709551240#64) (k := 376) rfl (by omega)
  have s8 := top_sub (top := top) (c := 18446744073709551248#64) (k := 368) rfl (by omega)
  have s16 := top_sub (top := top) (c := 18446744073709551256#64) (k := 360) rfl (by omega)
  have s24 := top_sub (top := top) (c := 18446744073709551264#64) (k := 352) rfl (by omega)
  have s32 := top_sub (top := top) (c := 18446744073709551272#64) (k := 344) rfl (by omega)
  have s40 := top_sub (top := top) (c := 18446744073709551280#64) (k := 336) rfl (by omega)
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have e := FlushesArithBaseT.self_toNat (top := top) (by omega)
  have hF : env.Frame top Tactic.F m (st0 m top ret regs) := by
    unfold st0
    refine Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
      (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
      (Tactic.frame_store (Tactic.frame_refl hnx) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_)
      ?_ ?_) ?_ ?_ <;> omega
  have hS : env.Static (st0 m top ret regs) := by
    unfold st0
    refine Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store
      (Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store
      (Tactic.static_store hst ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> omega
  have hD := FlushesDefaultT.default (env := env) (m := st0 m top ret regs) (a := self top) (.inr ⟨by omega, by
      omega⟩) (by omega)
    (by unfold st0; rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
      get_ne (by omega), MachineState.getMem_setMem_eq])
    (by rw [StateDerivedT.add_add (d := 18446744073709551256#64) rfl]; unfold st0
        rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq])
    (by rw [StateDerivedT.add_add (d := 18446744073709551264#64) rfl]; unfold st0
        rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq])
    (by rw [StateDerivedT.add_add (d := 18446744073709551280#64) rfl]; unfold st0
        rw [MachineState.getMem_setMem_eq])
  have hB : Base env ret top regs m (st0 m top ret regs) := by
    refine ⟨⟨hF, by unfold st0; simp only [MachineState.code_setMem], hS, ?_⟩, hD.1, fun x hx => absurd hx (hD.2 x)⟩
    simp only [Runtime.SavedT.Saved]
    unfold st0
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
        get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
        MachineState.getMem_setMem_eq]
    · rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
        get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
    · rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
        get_ne (by omega), get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
    · rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
        get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
    · rw [get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega),
        get_ne (by omega), MachineState.getMem_setMem_eq]
  refine ⟨hB, fun R s2 s10 => ?_⟩
  obtain ⟨f1, f2, f3⟩ := flushesT_of hB hW hlim h16
  unfold SSPre StateStepT.PreT
  rw [s2, s10]
  exact ⟨f1, f2, f3⟩

/-- A block fresh between two bounds, moved to a memory with the same pointer and capacity, within wider bounds. -/
theorem fresh_mv {X Y : MachineState} {a : Word} {lo hi lo' hi' : Nat} (h : Fresh40 X a lo hi)
    (ep : vecPtr Y a = vecPtr X a) (ec : vecCap Y a = vecCap X a) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    Fresh40 Y a lo' hi' := by
  unfold Fresh40 at h ⊢; rw [ep, ec]; exact h.imp id fun h => ⟨by omega, by omega⟩

/-- **From the prologue to the three `col`s**: `state_step`, the block `B` of five `Form`s (`alloc`), `col(2, 0)` into
    it, `col(3, 0)` at `top - 112`, `col(4, 0)` at `top - 88`: what `bc_ok` asks. -/
theorem en_fin {ret top B : Word} {regs R1 r1 R4 R5 R6 : Reg → Word} {m M0 m1 m2 m4 m5 m6 : MachineState}
    {f4 f5 f6 : LeanVM.Protocol.Verifier.Form}
    (hB0 : Base env ret top regs m M0) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    (d1 : env.Frame (top + 18446744073709551232#64) (PairT.OutT R1 M0) M0 m1) (c1 : m1.code = M0.code)
    (s1 : env.Static m1) (P1 : SSPost env R1 M0 r1 m1) (q1 : R1 .x10 = self top)
    (d2 : env.Frame (top + 18446744073709551232#64) (fun _ => False) m1 m2) (s2 : env.Static m2)
    (a1 : (env.next m1).toNat ≤ B.toNat) (a2 : B.toNat % 8 = 0) (a3 : B.toNat + (120#64).toNat = (env.next m2).toNat)
    (c2 : m2.code = m1.code)
    (d4 : env.Frame (top + 18446744073709551232#64) (Spec.Layout.Term.Out R4 m2) m2 m4) (s4 : env.Static m4)
    (e4 : FormIn (env.next m2) (env.next m4) m4 B f4) (l4 : TermAlT.FormAl m4 B) (c4 : m4.code = m2.code)
    (q4 : R4 .x10 = B)
    (d5 : env.Frame (top + 18446744073709551232#64) (Spec.Layout.Term.Out R5 m4) m4 m5) (s5 : env.Static m5)
    (e5 : FormIn (env.next m4) (env.next m5) m5 (top + 18446744073709551504#64) f5)
    (l5 : TermAlT.FormAl m5 (top + 18446744073709551504#64)) (c5 : m5.code = m4.code)
    (q5 : R5 .x10 = top + 18446744073709551504#64)
    (d6 : env.Frame (top + 18446744073709551232#64) (Spec.Layout.Term.Out R6 m5) m5 m6) (s6 : env.Static m6)
    (e6 : FormIn (env.next m5) (env.next m6) m6 (top + 18446744073709551528#64) f6)
    (l6 : TermAlT.FormAl m6 (top + 18446744073709551528#64)) (c6 : m6.code = m5.code)
    (q6 : R6 .x10 = top + 18446744073709551528#64) :
    Base env ret top regs m m6 ∧ (env.next m).toNat ≤ B.toNat ∧ B.toNat + 120 ≤ (env.next m6).toNat ∧
      (∀ x, FlushesMoveT.FFoot m6 (self top) x → x.toNat < B.toNat) ∧
      FormT env m6 B ∧ Fresh40 m6 B (B.toNat + 120) (env.next m6).toNat ∧
      FormT env m6 (top + 18446744073709551504#64) ∧
      Fresh40 m6 (top + 18446744073709551504#64) (B.toNat + 120) (env.next m6).toNat ∧
      FormT env m6 (top + 18446744073709551528#64) ∧
      Fresh40 m6 (top + 18446744073709551528#64) (B.toNat + 120) (env.next m6).toNat := by
  have hlay := env.layout
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have hge := hW.next_ge
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t88 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have n0 := hB0.1.1.1
  have n1 := d1.1
  have n2 := d2.1
  have n4 := d4.1
  have n5 := d5.1
  have n6 := d6.1
  have x6 := d6.2.1
  have x2 := d2.2.1
  rw [show (120#64 : Word).toNat = 120 from rfl] at a3
  have hB1 : Base env ret top regs m m1 := by
    unfold SSPost StateStepFootT.PostF at P1
    obtain ⟨⟨hF, -⟩, hG⟩ := P1
    rw [q1] at hF hG
    exact base_flush hB0 hW hlim d1 c1 s1 q1 hF hG
  have hF1 := hB1.2.1
  obtain ⟨hB2, sub2, -⟩ := base_call hB1 hW hlim h16 d2 c2 s2 fun _ h => h.elim
  have o4 : ∀ x, Spec.Layout.Term.Out R4 m2 x → B.toNat ≤ x.toNat ∧ x.toNat < B.toNat + 24 := fun x hx => by
    unfold Spec.Layout.Term.Out InRange at hx; rw [q4] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  obtain ⟨hB4, sub4, -⟩ := base_call hB2 hW hlim h16 d4 c4 s4 fun b hb => .inr ⟨by have := o4 b hb; omega,
    by have := o4 b hb; omega, fun hx => by
      have := FlushesMoveT.FFoot.lt hF1 (sub2 b hx); have := o4 b hb; omega⟩
  have G4 : FormT env m4 B := TermAlT.formT_of e4 l4 (by omega) (Nat.le_refl _) d4.2.1 hE
    (.inl ⟨by omega, by omega⟩) a2
  have F4 : Fresh40 m4 B (B.toNat + 120) (env.next m4).toNat := by
    unfold Fresh40; rcases MemoryIfT.blk_of e4 with h | h
    · exact .inl h
    · exact .inr ⟨by omega, h.2⟩
  obtain ⟨hB5, G5, F5, sub5, keep5⟩ := col_ok (k := 112) hB4 hW hlim h16 t112 (by omega) (by omega) (by omega) d5 c5
    s5 rfl e5 l5 q5
  obtain ⟨hB6, G6, F6, sub6, keep6⟩ := col_ok (k := 88) hB5 hW hlim h16 t88 (by omega) (by omega) (by omega) d6 c6
    s6 rfl e6 l6 q6
  obtain ⟨G4a, p4a, c4a⟩ := heap_keep d5 G4 (by have := G4.1.1; omega)
    fun x hx => termOut_stack (c := top + 18446744073709551504#64) hx q5 (by omega)
  obtain ⟨G4b, p4b, c4b⟩ := heap_keep d6 G4a (by have := G4.1.1; omega)
    fun x hx => termOut_stack (c := top + 18446744073709551528#64) hx q6 (by omega)
  obtain ⟨G5b, p5b, c5b⟩ := keep6 (top + 18446744073709551504#64) (by omega) (.inl (by omega)) (by omega) G5
  refine ⟨hB6, by omega, by omega, fun x hx => ?_, G4b, ?_, G5b, ?_, G6, ?_⟩
  · have := FlushesMoveT.FFoot.lt hF1 (sub2 x (sub4 x (sub5 x (sub6 x hx)))); omega
  · exact fresh_mv (fresh_mv F4 p4a c4a (Nat.le_refl _) n5) p4b c4b (Nat.le_refl _) n6
  · exact fresh_mv F5 p5b c5b (by omega) n6
  · exact fresh_mv F6 rfl rfl (by omega) (Nat.le_refl _)

/-- The precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := PreT env regs m

theorem preS_eq : PreS env = PreT env := by unfold PreS; rfl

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
  subst h19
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
  all_goals
    obtain ⟨hB, hFB, G2, F2, G3, F3, G4, F4⟩ := hX.down
    have CB := bc_fin hB hW hlim h16 hB8 hBlo hBhi hFB G2 F2 G3 F3 G4 F4 hret1_14 hret1_19 hret1_15 hret1_16
      ⟨hret1_17, hret1_18⟩ rfl hret2_14 hret2_19 hret2_15 hret2_16 ⟨hret2_17, hret2_18⟩ rfl
  · exact CB.2 _ rfl rfl rfl
  · exact hnext _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h9
      (b_post CB.1 hW hlim hret3_14 hret3_17 hret3_15 hret3_16 rfl)

end Body


set_option rv_sym.heap true in
/-- **`flushes_arith` is total**, with 384 bytes of stack beyond its callees', given the static columns and triples
    in the data. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd0 : DataRef.InData env [(L.d_c16_493630ab, d_c16_493630ab_words)])
    (hd1 : DataRef.InData env [(L.d_c16_1f281a4e, d_c16_1f281a4e_words)])
    (hd2 : DataRef.InData env [(L.d_c48_d54022a9, d_c48_d54022a9_words)])
    (hd3 : DataRef.InData env [(L.d_c72_414ecd3a, d_c72_414ecd3a_words)])
    {need needS needA needC needB needP needM needSM needD needY : Nat} (hnS : 384 + needS ≤ need)
    (hnA : 384 + needA ≤ need) (hnC : 384 + needC ≤ need) (hnK : 384 + Constant.need ≤ need)
    (hnB : 384 + needB ≤ need) (hnP : 384 + needP ≤ need) (hnM : 384 + needM ≤ need) (hnSM : 384 + needSM ≤ need)
    (hnD : 384 + needD ≤ need) (hnY : 384 + needY ≤ need)
    (hss : StateStepFootT.SpecF env p L.stateStep.idx needS) (hal : AllocSpecT env p L.alloc.idx needA)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hconst : ConstantAlT.specT env p L.constant.idx)
    (hbc : BytecodeT.SpecT env p L.bytecode.idx needB) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmc : MemoryColsFootT.SpecF env p L.memoryCols.idx needM)
    (hsm : SumMapT.SpecT env p L.sumMapIterTUsizeUsizeU64H42051e64.idx needSM)
    (hadd : FormAddT.SpecT env p L.add.idx needD) (hmem : MemoryFootT.SpecF env p L.memory.idx needY)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) :
    SpecT env p i need := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hss' : HoldsT env p L.stateStep.idx needS (SSPre env) (SSPost env) PairT.OutT AbortStop := by
    unfold SSPre SSPost; exact hss
  have hadd' : HoldsT env p L.add.idx needD (MemoryIfT.APre env) (MemoryIfT.APost env) FormAddT.OutT AbortStop := by
    unfold MemoryIfT.APre MemoryIfT.APost; exact hadd
  have hmem' : HoldsT env p L.memory.idx needY (MPre env) (MPostF env) PairT.OutT AbortStop := by
    unfold MPre MPostF; exact hmem
  have hmc' : HoldsT env p L.memoryCols.idx needM (MCPre env) (MCPost env) PairT.OutT AbortStop := by
    unfold MCPre MCPost; exact hmc
  have hbc' : HoldsT env p L.bytecode.idx needB (BPre env) (BPost env) PairT.OutT AbortStop := by
    unfold BPre BPost; exact hbc
  suffices h : HoldsT env p i need (PreS env) (PostT env) OutT AbortStop by rwa [preS_eq] at h
  rv_autoT hp stop [76] with [hL] using [hss', hal', hcol, hpanic]
  all_goals
    have hP : PreT env regs m := by rw [← preS_eq]; exact hpre_6
    have hlim : env.stackLimit.toNat + 384 ≤ top.toNat := by omega
    obtain ⟨hB0, hS0⟩ := st0_ok (ret := ret) (regs := regs) hpre_8 hlim hpre_7 hpre_4 hpre_5
  · exact hS0 _ rfl rfl
  · obtain ⟨hB6, hBlo, hBhi, hFB, G2, F2, G3, F3, G4, F4⟩ := en_fin hB0 hpre_8 hlim hpre_7 hret1_14 hret1_17
      hret1_15 hret1_16 rfl hret2_14 hret2_15 hret2_16 hret2_17 hret2_18 hret2_19 hret4_14 hret4_15 hret4_16
      ⟨hret4_17, hret4_18⟩ hret4_19 rfl hret5_14 hret5_15 hret5_16 ⟨hret5_17, hret5_18⟩ hret5_19 rfl hret6_14
      hret6_15 hret6_16 ⟨hret6_17, hret6_18⟩ hret6_19 rfl
    have Cf := fin_ok hp hL hnP hnY hprod hmem' hk hstop hpre_3 hpre_8 hpre_7 hpre_2 hP
    have Cs := sumA_ok hp hL hstop hpre_3 hpre_8 hpre_7 Cf hnSM hsm hd2 hd3
    have Cb := addB_ok hp hL hstop hpre_3 hpre_8 hpre_7 Cf hnC hnD hcol hadd'
    have Ca := addA_ok hp hL hstop hpre_3 hpre_8 hpre_7 hnC hnD hcol hadd' Cb
    have Cc := cols_ok hp hL hstop hpre_3 hpre_8 hpre_7 hnP hnM hprod hmc' hd0 hd1 Cs Ca
    exact bc_ok hp hL hstop hpre_3 hpre_8 hpre_7 hnK hnB hconst hbc' Cc _ _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hB6 hret2_17 hBlo hBhi hFB G2 F2 G3 F3 G4 F4

end Rv64mc.Proof.Layout.FlushesArithT

/-- info: 'Rv64mc.Proof.Layout.FlushesArithT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesArithT.total
