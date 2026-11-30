/-
  Rv64mc.Proof.WalkW.S5WDefs

  What `walk`'s functional part `S5W` (template labels 285 to 524) needs beyond `Defs.lean`'s joins, fixed before its
  sub-parts. `WalkT`'s part `S5` is proved from `I285s` (`I285` with the separation `H5` of the column claims'
  buffer, `WalkT.S5Defs`) to `I524a` (`I524` with the claims' length nonzero and `H5` at the end, which `S6`/`S7`
  ask), so `S5W` runs from `I285s` to `I524a`.

  The column claims' loop pushes claims into the spare capacity of the claims' buffer (capacity `c0`, pointer `q0`,
  the first one; or one grown since, above every object read). Its functional run reads, after such pushes, the
  bus claims' points, `table_sumcheck`'s rows (their points and values), the `Layout`, the out-of-domain point and
  the root; none of `F285`'s facts places those apart from `[q0, q0 + 48 c0)`, and neither `verify_bus_balance`'s
  nor `table_sumcheck`'s contracts state it (`ClaimsFresh` places the buffer apart from the bus forms only;
  `RowsT` makes the rows' array fresh, not their buffers). `Sep5` is that separation in `H5`'s form: every memory
  `Rl` to `M` outside the buffer and keeping the frame words `FrF` reads beyond `W5` (`W5F`) keeps `FrF`, the rows,
  and, keeping the buffer's first claims too, the bus claims. `F285s` is `F285` with `Sep5` in its `Ok` case.

  ## Main definitions

  * `W5F`, `Sep5`, `F285s`, `I285Ws`, `I524Wa`, `S5Ws`
  * the column claims' loop's cuts: `PtsAway`, `FCw`, `FC`, `OInvW` (its head),
    `N321W` (a row done), `I382W` (its end)

  ## Main results

  * `F285s.toF285`, `I524Wa.toW`
-/

import Rv64mc.Proof.WalkW.Defs
import Rv64mc.Proof.WalkT.S5J
import Rv64mc.Proof.WalkT.S5L

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Spec.Bus (ResultEvaluationsAt EvaluationsAt)

/-- The frame words `FrF` reads that `W5` does not: the out-of-domain value's limbs (`sp + 0x40`, `sp + 0x48`) and
    the root (`sp + 0x380` to `sp + 0x3a0`). -/
def W5F (top b : Word) : Prop :=
  (top.toNat - 1200 ≤ b.toNat ∧ b.toNat < top.toNat - 1184) ∨
    (top.toNat - 368 ≤ b.toNat ∧ b.toNat < top.toNat - 336)

/-- **The separation `S5W` needs** at `M`, of the claims' first buffer (capacity `c0`, pointer `q0`): every memory
    `Rl` to `M` outside the buffer, keeping the words `W5F`, keeps `FrF` and the rows (pointer `rq`, count `rn`);
    keeping also the buffer's first `bus.claims.length` claims, it keeps the bus claims. -/
def Sep5 (env : Env) (bc : Model.BytecodeRust) (top : Word) (M : MachineState) (c0 q0 rq rn : Word) (g : Gh)
    (bus : Model.BusResultRust) (evs : List (List E × List E)) : Prop :=
  ∀ X, Rl env top M X q0.toNat (q0.toNat + 48 * c0.toNat) → (∀ b, W5F top b → X.getMem b = M.getMem b) →
    FrF env bc top X g ∧ SliceArgs (ArrayAt Layouts.VecEVecE.byteSize (EvaluationsAt env)) X rq rn evs ∧
    ((∀ b : Word, q0.toNat ≤ b.toNat → b.toNat < q0.toNat + 48 * bus.claims.length → X.getMem b = M.getMem b) →
      CCs env X q0 (BitVec.ofNat 64 bus.claims.length) bus.claims)

section Facts

variable (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word) (M : MachineState)

/-- **`F285` with `Sep5`** in its `Ok` case, of the claims' first buffer (capacity `c0`, pointer `q0`) and the rows
    at the result slot. -/
def F285s (c0 q0 : Word) : Prop :=
  ∃ (g : Gh) (bus : Model.BusResultRust) (xiPowers : List E) (target : E) (tk : Model.TState),
    RunEq bc pi pf (kTS pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus xiPowers target) tk ∧
      GhOk bc g ∧ FrF env bc top M g ∧ BusOk g.layout bc bus ∧
      CCs env M (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550464#64)) bus.claims ∧
      let nC := (g.layout.tables.map Model.TableRust.nConstraints).sum
      match (Model.tableSumcheckRust g.layout.tables g.layout.tableLogHeights bus.forms (xiPowers.take nC)
          (xiPowers.drop nC) bus.point target).run tk with
      | some (evs, t') => ResultEvaluationsAt env M (slot top) (some evs) ∧ TranscriptAt env M (tr top) t' ∧
          Sep5 env bc top M c0 q0 (vecPtr M (slot top)) (vecLen M (slot top)) g bus evs
      | none => ResultEvaluationsAt env M (slot top) none

end Facts

/-- `F285s` gives `F285`. -/
theorem F285s.toF285 {env : Env} {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word}
    {M : MachineState} {c0 q0 : Word} (h : F285s env bc pi pf top M c0 q0) : F285 env bc pi pf top M := by
  obtain ⟨g, bus, xp, tg, tk, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨g, bus, xp, tg, tk, h1, h2, h3, h4, h5, ?_⟩
  simp only at h6 ⊢
  revert h6
  rcases (Model.tableSumcheckRust g.layout.tables g.layout.tableLogHeights bus.forms
    (xp.take (g.layout.tables.map Model.TableRust.nConstraints).sum)
    (xp.drop (g.layout.tables.map Model.TableRust.nConstraints).sum) bus.point tg).run tk with _ | ⟨evs, t'⟩
  · exact id
  · exact fun h => ⟨h.1, h.2.1⟩

/-- **`S5W`'s entry**: `I285s` (`WalkT`'s, with `H5`) with `F285s` of the claims' buffer (capacity `s7`, pointer
    `sp + 0x90`). -/
def I285Ws : InvW := fun bc pi pf env ret top regs m R M =>
  I285s env ret top regs m R M ∧ F285s env bc pi pf top M (R .x23) (M.getMem (top + 18446744073709550496#64))

/-- **`S5W`'s end**: `I524a` (`WalkT`'s, which `S6`/`S7` ask) with `F524`. -/
def I524Wa : InvW := fun bc pi pf env ret top regs m R M => I524a env ret top regs m R M ∧ F524 env bc pi pf top M

/-- `I524Wa` gives `I524W`. -/
theorem I524Wa.toW {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {env : Env} {ret top : Word}
    {regs : Reg → Word} {m : MachineState} {R : Reg → Word} {M : MachineState}
    (h : I524Wa bc pi pf env ret top regs m R M) : I524W bc pi pf env ret top regs m R M :=
  ⟨h.1.1, h.2⟩

/-! ## The column claims' loop's cuts -/

/-- **The tables' claims' points apart from the claims' buffer** (capacity `c`, pointer `q`): every claim from the
    `nb`-th on has its point allocated since `Ms` (at or above `NEXT Ms`) and apart from `[q, q + 48 c)`. The bus
    claims' points (the first `nb`) are `Sep5`'s. -/
def PtsAway (env : Env) (Ms M : MachineState) (nb : Nat) (c q : Word) (cs : List ColumnClaim) : Prop :=
  ∀ j (hj : j < cs.length), nb ≤ j →
    (env.next Ms).toNat ≤ (vecPtr M (q + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 Layouts.ColumnClaim.point)).toNat ∧
      ((vecPtr M (q + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 Layouts.ColumnClaim.point)).toNat +
          Layouts.E.byteSize * cs[j].point.length ≤ q.toNat ∨
        q.toNat + 48 * c.toNat ≤
          (vecPtr M (q + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 Layouts.ColumnClaim.point)).toNat)

section Loop

variable (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word)

/-- **The column claims' functional fact**, from the first state `Ms` (claims' first buffer `c0`, `q0`; rows `rq`,
    `rn`), the claims (capacity `c`, pointer `q`, length `l`) `cs`: the rest is `kPub` of the rows `evs`, `Sep5` at
    `Ms` (with `St5`'s `Rl` it keeps `FrF`, the rows and the bus claims), the rows fewer than `2^63`, the words `W5F`
    kept, the claims the bus claims and `cs evs`, the tables' claims' points apart from the buffer. -/
def FCw (Ms : MachineState) (c0 q0 rq rn : Word) (cs : List (List E × List E) → List ColumnClaim) (c q l : Word)
    (M : MachineState) : Prop :=
  ∃ (g : Gh) (bus : Model.BusResultRust) (evs : List (List E × List E)) (tk : Model.TState),
    Rest env bc pi pf top M (kPub pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus evs) tk ∧ GhOk bc g ∧
      BusOk g.layout bc bus ∧ Sep5 env bc top Ms c0 q0 rq rn g bus evs ∧ evs.length < 2 ^ 63 ∧
      (∀ b, W5F top b → M.getMem b = Ms.getMem b) ∧ CCs env M q l (bus.claims ++ cs evs) ∧
      PtsAway env Ms M bus.claims.length c q (bus.claims ++ cs evs)

/-- **`FCw` of the claims' header** at `sp + 0x3c8` (capacity, pointer, length). -/
def FC (Ms : MachineState) (c0 q0 rq rn : Word) (cs : List (List E × List E) → List ColumnClaim) (M : MachineState) :
    Prop :=
  FCw env bc pi pf top Ms c0 q0 rq rn cs (M.getMem (top + 18446744073709551320#64))
    (M.getMem (top + 18446744073709551328#64)) (M.getMem (top + 18446744073709551336#64)) M

end Loop

/-- **The column claims' loop head with its functional fact** (label 326), `k` rows done: `OInv` with `FC` of the
    first `k` rows' claims. -/
def OInvW (Ms : MachineState) (c0 q0 rq rn : Word) (k : Nat) : InvW := fun bc pi pf env ret top regs m R M =>
  OInv Ms c0 q0 rq rn k env ret top regs m R M ∧
    FC env bc pi pf top Ms c0 q0 rq rn (fun evs => Model.tableClaimsRust (evs.take k)) M

/-- **Row `k` done with its functional fact** (label 321): `N321` with `FCw` of the first `k + 1` rows' claims, the
    claims' length in `s2`. -/
def N321W (Ms : MachineState) (c0 q0 rq rn : Word) (k : Nat) : InvW := fun bc pi pf env ret top regs m R M =>
  N321 Ms c0 q0 rq rn k env ret top regs m R M ∧
    FCw env bc pi pf top Ms c0 q0 rq rn (fun evs => Model.tableClaimsRust (evs.take (k + 1)))
      (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64)) (R .x18) M

/-- **The column claims done with their functional fact** (label 382): `I382` with `FC` of every row's claims. -/
def I382W (Ms : MachineState) (c0 q0 rq rn : Word) : InvW := fun bc pi pf env ret top regs m R M =>
  I382 Ms c0 q0 rq rn env ret top regs m R M ∧ FC env bc pi pf top Ms c0 q0 rq rn Model.tableClaimsRust M

/-- **`S5W` as it is provable**: from `I285Ws` to `I524Wa` or `X192W`. -/
def S5Ws (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 570 I285Ws [(1048, I524Wa), (384, X192W)]

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.F285s.toF285' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.F285s.toF285
