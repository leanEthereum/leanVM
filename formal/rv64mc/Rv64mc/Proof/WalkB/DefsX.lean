/-
  Rv64mc.Proof.WalkB.DefsX

  `walk`'s no-abort cuts from `verify_bus_balance` (48) to `S7`'s end, strengthened as `WalkT`'s are (`CutsA`,
  `S5J`, `CutsB`), and the two callee contracts `walk` needs and their tracks prove in parallel, as named statements.

  **Why.** `S5` and `S7` store into the column claims' buffer, which keeps `walk`'s objects only when that buffer is
  apart from them: `WalkT` proves `S5` from `I285s` and `S7` from `I541s`, which add `H5` (the `Layout`, `W3`, the
  openings kept by every memory agreeing outside the buffer). The no-abort parts need the same of the Model layout:
  `H5B`, a Model layout `l` at `sp + 0x200` kept by every memory agreeing with the state below `NEXT` outside the
  buffer, at and above `top` and on the `Layout`'s 192 bytes (`RelB`, which `Rl` implies). `H5B` carries its own `l`;
  `relink` equates its `stack_log` and heights with those of any other Model layout at the same address, which is all
  the cuts' shape facts read of `l` after `S4`. `P48` needs `s3 = -1` (`I129a`) and gives the claims fresh (`CF`).

  **The cuts.** `I129X` (`I129B`, `s3 = -1`), `I138X` (`I138B`, `CF`, `H5B` of the result's claims), `I252X`,
  `I285X` (with `H5` and `H5B` of the claims at `s7`, `sp + 0x90`), `I524X`, `I541X` (the column claims nonzero, `H5`
  and `H5B` of their buffer at `sp + 0x3c8`). The parts `S2X` to `S7X` run between them.

  **The callees' contracts, owed by their tracks** (exactly what `P48X` and `S4X` read):

  * `H48X`: `verify_bus_balance` with no abort (`BusBalB.PreB` to `BusBalB.PostB`), and unless `Err` the point of
    the push layout's depth and three totals; `NEXT` within `bbB` (track B2c7's `verifyBusBalanceWX`).
  * `H48C`: under the same precondition, unless `Err`, at most four claims each `ClaimOk` in the layout at `a1`.
  * `H54Pt`: `table_sumcheck` with no abort (`TableSumcheckB.PostB`) and, unless `Err`, `min(tables, heights)` rows,
    row `j`'s values `TABLE_WIDTHS[opcode]` long and its point the `j`-th height word long, both `Placed`; `NEXT`
    within `tsBudget` (track B3e's `tableSumcheckPW`).

  ## Main definitions

  * `RelB`, `H5B`, `I129X`, `I138X`, `I252X`, `I285X`, `I524X`, `I541X`, `S2X`, `P48X`, `S3X`, `S4X`, `S5X`, `S6X`,
    `S7X`, `PostXX48`, `H48X`, `Claims48`, `H48C`, `PtX54`, `RowsLenP54`, `H54Pt`

  ## Main results

  * `RelB.of_rl`, `RelB.trans`, `H5B.keep`, `H5B.reloc`, `H5B.layM`, `H5B.of_fresh`, `relink`
-/

import Rv64mc.Proof.WalkB.S8
import Rv64mc.Proof.WalkT.CutsA
import Rv64mc.Proof.WalkT.CutsB
import Rv64mc.Proof.Bus.TableSumcheckBL

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Ctx Rl H5 CF I129a W5 fw)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI)
open Rv64mc.Proof.Runtime.ExtendDesugaredB (ClaimOk)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)

variable {env : Env}

/-! ## The `Layout` apart from the column claims' buffer -/

/-- **`X` agrees with `M` outside the column claims' buffer** (capacity `c`, pointer `q`): below `NEXT`, at and above
    `top` and on the `Layout`'s 192 bytes, `NEXT` no lower. -/
def RelB (env : Env) (top : Word) (M X : MachineState) (c q : Word) : Prop :=
  (env.next M).toNat ≤ (env.next X).toNat ∧
    (∀ b : Word, b.toNat < (env.next M).toNat → (b.toNat < q.toNat ∨ q.toNat + 48 * c.toNat ≤ b.toNat) →
      X.getMem b = M.getMem b) ∧
    (∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b) ∧ Keeps M X (lay top) 192

/-- **The Model layout kept apart from the column claims' buffer** (capacity `c`, pointer `q`) at `M`: a layout `l`
    (`LayoutOkI`, `RowsOk`) at `sp + 0x200`, kept by every memory `RelB` to `M`. -/
def H5B (env : Env) (top : Word) (M : MachineState) (c q : Word) : Prop :=
  ∃ l bc, LayoutOkI l ∧ Bus.BusBalB.RowsOk l ∧ BuiltLayoutAt env M (lay top) l bc ∧
    ∀ X, RelB env top M X c q → BuiltLayoutAt env X (lay top) l bc

/-- The `Layout`'s address as a number. -/
theorem lay_toNat {top : Word} (h : 1264 ≤ top.toNat) : (lay top).toNat = top.toNat - 752 := fw (by omega) rfl

/-- **`Rl` gives `RelB`**: the `Layout`'s bytes are words `W5` reads. -/
theorem RelB.of_rl {top : Word} {M X : MachineState} {c q : Word} (hlim : 1264 ≤ top.toNat)
    (h : Rl env top M X q.toNat (q.toNat + 48 * c.toNat)) : RelB env top M X c q := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun b hb => h4 b ?_⟩
  unfold InRange at hb
  rw [lay_toNat hlim] at hb
  unfold W5
  omega

/-- `RelB` composes. -/
theorem RelB.trans {top : Word} {M X Y : MachineState} {c q : Word} (h1 : RelB env top M X c q)
    (h2 : RelB env top X Y c q) : RelB env top M Y c q :=
  ⟨h1.1.trans h2.1, fun b hb ho => (h2.2.1 b (by have := h1.1; omega) ho).trans (h1.2.1 b hb ho),
    fun b hb => (h2.2.2.1 b hb).trans (h1.2.2.1 b hb), h1.2.2.2.trans h2.2.2.2⟩

/-- **`H5B` kept** by a memory `RelB` to the state. -/
theorem H5B.keep {top : Word} {M X : MachineState} {c q : Word} (h : H5B env top M c q)
    (hr : RelB env top M X c q) : H5B env top X c q := by
  obtain ⟨l, bc, hOk, hR, hB, hK⟩ := h
  exact ⟨l, bc, hOk, hR, hK X hr, fun Y hY => hK Y (hr.trans hY)⟩

/-- **`H5B` moved to another buffer**: from `Ms`'s buffer to `X`'s, empty, the same, or allocated since `Ms`. -/
theorem H5B.reloc {top : Word} {Ms X : MachineState} {c0 q0 c q : Word} (h : H5B env top Ms c0 q0)
    (hr : RelB env top Ms X c0 q0) (hb : c.toNat = 0 ∨ (q = q0 ∧ c = c0) ∨ (env.next Ms).toNat ≤ q.toNat) :
    H5B env top X c q := by
  obtain ⟨l, bc, hOk, hR, hB, hK⟩ := h
  refine ⟨l, bc, hOk, hR, hK X hr, fun Y hY => hK Y ⟨hr.1.trans hY.1,
    fun b b1 b2 => (hY.2.1 b (by have := hr.1; omega) ?_).trans (hr.2.1 b b1 b2),
    fun b hb' => (hY.2.2.1 b hb').trans (hr.2.2.1 b hb'), hr.2.2.2.trans hY.2.2.2⟩⟩
  rcases hb with h0 | ⟨rfl, rfl⟩ | h0
  · omega
  · exact b2
  · omega

/-- `H5B` gives the Model layout at the state. -/
theorem H5B.layM {top : Word} {M : MachineState} {c q : Word} (h : H5B env top M c q) :
    LayM env M (lay top) fun _ => True := by
  obtain ⟨l, bc, hOk, hR, hB, -⟩ := h
  exact ⟨l, bc, hB, hOk, hR, trivial⟩

/-- **`H5B` from a Model layout at an earlier memory `M1`** whose heap lies below the buffer: `M` agrees with `M1`
    below its `NEXT`, at and above `top` and on the `Layout`'s bytes, and the buffer is empty or at or above
    `NEXT M1`; the `Layout`'s bytecode is the entry's (owned by it). -/
theorem H5B.of_fresh {top : Word} {regs : Reg → Word} {m M1 M : MachineState} {c q : Word} {l : Model.LayoutRust}
    {bc : Model.BytecodeRust} (hC : Ctx env top regs m) (hlim : 1264 ≤ top.toNat)
    (hB : BuiltLayoutAt env M1 (lay top) l bc) (hOk : LayoutOkI l) (hR : Bus.BusBalB.RowsOk l)
    (hbc : M1.getMem (lay top + 144#64) = regs .x11) (hnm : (env.next m).toNat ≤ (env.next M1).toNat)
    (hA : WalkT.Agree env top M1 M) (hk : Keeps M1 M (lay top) 192)
    (hq : c.toNat = 0 ∨ (env.next M1).toNat ≤ q.toNat) : H5B env top M c q := by
  have ea := lay_toNat hlim
  have hb := hC.bc
  have hbo := hb.2.2.1.2
  simp only [Layouts.Bytecode.byteSize] at hbo
  have hbO := hb.2.2.1
  have keep1 : ∀ X : MachineState, HeapKept env M1 X → Keeps M1 X (lay top) 192 →
      (∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M1.getMem b) → BuiltLayoutAt env X (lay top) l bc :=
    fun X hK hkX hab => by
      refine builtLayoutAt_keep hB hK (by rw [ea]; omega) hkX ?_ ?_ ?_
      · show (M1.getMem (lay top + 144#64)).toNat % 8 = 0
        rw [hbc]; exact hb.2.1
      · show (M1.getMem (lay top + 144#64)).toNat + 64 < 2 ^ 64
        rw [hbc]; exact hbo
      · show Keeps M1 X (M1.getMem (lay top + 144#64)) 64
        rw [hbc]
        intro b hb'
        unfold InRange at hb'
        rcases hbO.1 with h | h
        · exact hK.2 b (by simp only [Layouts.Bytecode.byteSize] at h; omega)
        · exact hab b (by omega)
  refine ⟨l, bc, hOk, hR, keep1 M ⟨hA.next, hA.below⟩ hk hA.above, fun X hX => ?_⟩
  obtain ⟨x1, x2, x3, x4⟩ := hX
  refine keep1 X ⟨hA.next.trans x1, fun b hb' => (x2 b (by have := hA.next; omega) ?_).trans (hA.below b hb')⟩
    (hk.trans x4) fun b hb' => (x3 b hb').trans (hA.above b hb')
  rcases hq with h | h
  · omega
  · omega

/-- **Two Model layouts at one address agree on `stack_log` and the heights.** -/
theorem relink {M : MachineState} {a : Word} {l l' : Model.LayoutRust} {bc bc' : Model.BytecodeRust}
    (h : BuiltLayoutAt env M a l bc) (h' : BuiltLayoutAt env M a l' bc') (hOk : LayoutOkI l)
    (hOk' : LayoutOkI l') : l.stackLog = l'.stackLog ∧ l.tableLogHeights = l'.tableLogHeights := by
  have hs := h.stackLog.symm.trans h'.stackLog
  have s1 := hOk.ok.stackLog.2
  have s2 := hOk'.ok.stackLog.2
  refine ⟨?_, ?_⟩
  · have := congrArg BitVec.toNat hs
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · have hb : ∀ {l : Model.LayoutRust}, LayoutOkI l → ∀ k (hk : k < l.tableLogHeights.length),
        l.tableLogHeights[k] ≤ 30 := fun {l} hO k hk => by
      obtain ⟨b, hbm, -, hb⟩ := hO.heights k hk
      rw [← hb]
      exact (hO.ok.bounds.blocks b (List.mem_append_left _ (List.mem_append_left _ hbm))).1
    obtain ⟨p1, c1, v1, -⟩ := h.heights
    obtain ⟨p2, c2, v2, -⟩ := h'.heights
    have hn1 := hOk.ok.bounds.heights
    have hn2 := hOk'.ok.bounds.heights
    have ep : p1 = p2 := v1.ptr_eq.symm.trans v2.ptr_eq
    subst ep
    obtain ⟨-, w1⟩ := v1.elems
    obtain ⟨-, w2⟩ := v2.elems
    apply List.ext_getElem (by rw [hn1, hn2])
    intro k k1 k2
    have e1 := w1 k (by rw [List.length_map]; exact k1)
    have e2 := w2 k (by rw [List.length_map]; exact k2)
    rw [e1, List.getElem_map, List.getElem_map] at e2
    have := congrArg BitVec.toNat e2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    have b1 := hb hOk k k1
    have b2 := hb hOk' k k2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this

/-! ## The strengthened cuts -/

/-- **Step 129 with `s3 = -1`** (`I129a`'s addition), the niche `P48` compares 48's tag with. -/
def I129X : Inv := fun env ret top regs m R M =>
  I129B env ret top regs m R M ∧ R .x19 = 18446744073709551615#64

/-- **Step 138 with the claims fresh**: `I138B`, `CF`, and `H5B` of the result's claims (capacity at the slot,
    pointer at `slot + 8`). -/
def I138X : Inv := fun env ret top regs m R M =>
  I138B env ret top regs m R M ∧ CF env top regs m M ∧
    H5B env top M (M.getMem (top + 18446744073709551056#64)) (M.getMem (top + 18446744073709551064#64))

/-- **Step 252 with the separations**: `I252B`, `H5` and `H5B` of the claims (capacity `s7`, pointer `sp + 0x90`). -/
def I252X : Inv := fun env ret top regs m R M =>
  I252B env ret top regs m R M ∧ H5 env top regs m M (R .x23) (M.getMem (top + 18446744073709550496#64)) ∧
    H5B env top M (R .x23) (M.getMem (top + 18446744073709550496#64))

/-- **Step 285 with the separations** (as `I252X`). -/
def I285X : Inv := fun env ret top regs m R M =>
  I285B env ret top regs m R M ∧ H5 env top regs m M (R .x23) (M.getMem (top + 18446744073709550496#64)) ∧
    H5B env top M (R .x23) (M.getMem (top + 18446744073709550496#64))

/-- **Step 524 with the column claims nonzero and separated** (`I524a`'s additions, `H5B`), their header at
    `sp + 0x3c8`. -/
def I524X : Inv := fun env ret top regs m R M =>
  I524B env ret top regs m R M ∧ M.getMem (top + 18446744073709551336#64) ≠ 0#64 ∧
    H5 env top regs m M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64)) ∧
    H5B env top M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))

/-- **Step 541 with the column claims nonzero and separated** (`I541s`'s additions, `H5B`). -/
def I541X : Inv := fun env ret top regs m R M =>
  I541B env ret top regs m R M ∧ M.getMem (top + 18446744073709551336#64) ≠ 0#64 ∧
    H5 env top regs m M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64)) ∧
    H5B env top M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))

/-- `S2` to `I129X`. -/
def S2X (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 170 I85B [(258, I129X), (472, WalkT.X236)]

/-- `P48` from `I129X` to `I138X`. -/
def P48X (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 258 I129X [(276, I138X), (472, WalkT.X236)]

/-- `S3` from `I138X` to `I252X`. -/
def S3X (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 276 I138X [(504, I252X), (384, WalkT.X192)]

/-- `S4` from `I252X` to `I285X`. -/
def S4X (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 504 I252X [(570, I285X), (384, WalkT.X192)]

/-- `S5` from `I285X` to `I524X`. -/
def S5X (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 570 I285X [(1048, I524X), (384, WalkT.X192)]

/-- `S6` from `I524X` to `I541X`. -/
def S6X (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 1048 I524X [(1082, I541X), (384, WalkT.X192)]

/-- `S7` from `I541X` to `I661B`. -/
def S7X (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 1082 I541X [(1322, I661B), (384, WalkT.X192)]

/-! ## The callees' contracts owed by their tracks -/

/-- `verify_bus_balance`'s point and totals, unless `Err` (verbatim `BusBalBX.PostXX` of track B2c7): the point
    (`+ 48`) of the push layout's depth for every Model layout at `a1`, three totals (`+ 96`). -/
def PostXX48 (env : Env) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    (∀ l bc, Spec.Bus.LayoutAt env m (regs .x11) l bc → (vecLen m' (regs .x10 + 48#64)).toNat = pDepth l) ∧
      (vecLen m' (regs .x10 + 96#64)).toNat = 3

/-- **`h48X`'s statement** (`Table/BoolB2c7.verifyBusBalanceWX`'s, `BusBalBX.PostBX` unfolded): `verify_bus_balance`
    (48) with no abort, its point's and totals' lengths, `NEXT` within `bbB`. -/
def H48X (env : Env) (p : Lprog (Op Reg) Reg) (j need : Nat) : Prop :=
  HoldsT env p j need (Bus.BusBalB.PreB env)
    (fun regs m r' m' => (Bus.BusBalB.PostB env regs m r' m' ∧ PostXX48 env regs m m') ∧
      (env.next m').toNat ≤ (env.next m).toNat + Bus.BusBalB.bbB)
    Bus.BusBalT.Out

/-- `verify_bus_balance`'s claims, unless `Err`: at most four (`+ 0`), each `ClaimOk` in the layout at `a1`. -/
def Claims48 (regs : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    (vecLen m' (regs .x10)).toNat ≤ 4 ∧
      ∀ j, j < (vecLen m' (regs .x10)).toNat →
        ClaimOk (vecPtr m' (regs .x10) + BitVec.ofNat 64 (48 * j)) (regs .x11) m'

/-- **`h48C`'s statement**: `verify_bus_balance` (48)'s run under its no-abort precondition gives `Claims48` (owed by
    48's functional contract, track P6, combined with the no-abort one). -/
def H48C (env : Env) (p : Lprog (Op Reg) Reg) (j need : Nat) : Prop :=
  HoldsT env p j need (Bus.BusBalB.PreB env) (fun regs _ _ m' => Claims48 regs m') Bus.BusBalT.Out

/-- The first `n` rows' points (verbatim `TableSumcheckB.PtX` of track B3e): row `j`'s point (`+ 0`) the `j`-th
    height word long, its buffer `Placed`. -/
def PtX54 (env : Env) (regs : Reg → Word) (m M : MachineState) (RP : Word) (n : Nat) : Prop :=
  ∀ j, j < n →
    (vecLen M (RP + BitVec.ofNat 64 (48 * j))).toNat = Bus.TableSumcheckB.hN regs m j ∧
      Runtime.WinB.Placed env M (vecPtr M (RP + BitVec.ofNat 64 (48 * j))) (16 * Bus.TableSumcheckB.hN regs m j)

/-- The rows' shape with their points (verbatim `TableSumcheckB.RowsLenP`, `RowsXP` unfolded): unless `Err`,
    `min(tables, heights)` rows, their values `RowsX`, their points `PtX54`. -/
def RowsLenP54 (env : Env) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    (vecLen m' (regs .x10)).toNat = min (Bus.TableSumcheckB.nT regs) (Bus.TableSumcheckB.nH regs) ∧
      (Bus.TableSumcheckB.RowsX env regs m m' (vecPtr m' (regs .x10))
          (min (Bus.TableSumcheckB.nT regs) (Bus.TableSumcheckB.nH regs)) ∧
        PtX54 env regs m m' (vecPtr m' (regs .x10)) (min (Bus.TableSumcheckB.nT regs) (Bus.TableSumcheckB.nH regs)))

/-- **`h54Pt`'s statement** (`Table/BoolB3e.tableSumcheckPW`'s, `TableSumcheckB.PostP` unfolded): `table_sumcheck`
    (54) with no abort, the rows' values and points, `NEXT` within `tsBudget`. -/
def H54Pt (env : Env) (p : Lprog (Op Reg) Reg) (j need : Nat) : Prop :=
  HoldsT env p j need (Bus.TableSumcheckB.PreB env)
    (fun regs m r' m' => (Bus.TableSumcheckB.PostB env regs m r' m' ∧ RowsLenP54 env regs m m') ∧
      (env.next m').toNat ≤ (env.next m).toNat + Bus.TableSumcheckB.tsBudget regs m)
    Bus.TableSumcheckT.Out

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.H5B.of_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.H5B.of_fresh

/-- info: 'Rv64mc.Proof.WalkB.relink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.relink
