/-
  Rv64mc.Proof.Layout.BusCols

  The bus's four columns in a layout `build_layout` returns: `MEMORY_0`, `MEMORY_1`, `MEMORY_FINAL_COUNTERS` and
  `BYTECODE_FINAL_COUNTERS` (columns `0` to `3`, `layout.rs:75-78`) are committed, with `log_memory`,
  `log_memory`, `log_memory` and `log_bytecode` variables (`column_kappas`' first four entries), each at most
  `stack_log` (`BusColsOk`, `buildLayoutRust_busCols`). `BusColsOk` stands beside `LayoutOkI`, whose statement
  stays as it is.

  Read in memory (`plFitM_of_built`): where the `Layout` at `la` is `l` (`BuiltLayoutAt`, at the memory `M`) and its
  `log_memory` and `log_bytecode` words are `l`'s at `m` (`Spec.Bus.LayoutAt`), the four placements fit the four
  claims `verify_bus_balance` returns (`PlFitM m M la`), and stay so at every memory agreeing with `M` on the words
  it reads (`PlFitM.keep`), as `verify_bus_balance`'s return memory does where `walk` carries its frame. `PlFitM`
  is track B2c batch 8's `BusBalBC.PlFit` word for word, its `clLog` unfolded: it is stated here because that
  branch's `Defs` is not on this one; once both are merged, `PlFit m M la` is `PlFitM m M la` by `Iff.rfl`.

  ## Main definitions

  * `busColLog`, `BusColsOk`, `PlFitM`, `PlWord`

  ## Main results

  * `buildLayoutRust_committed`, `buildLayoutRust_busCols`, `plFitM_of_built`, `PlFitM.keep`,
    `buildLayoutRust_plFitM`
-/

import Rv64mc.Proof.Layout.LayoutOkModel
import Rv64mc.Spec.Layout.BuildLayout

namespace Rv64mc.Proof.Layout.LayoutOkB

open RiscvZkvm.Rv64 Rv64mc.Model LeanVM.Protocol.Verifier Rv64mc.Spec.Layout.BuildLayout

/-! ## The Model lemma -/

/-- Column `j`'s variables among the bus's four: `log_bytecode` for `3`, `log_memory` for the others. -/
def busColLog (l : LayoutRust) (j : ℕ) : ℕ := if j = 3 then l.logBytecode else l.logMemory

/-- **The bus's four columns are committed**: more than three placements, `stack_log` below `64`, and each of
    columns `0` to `3` placed with `busColLog` variables, at most `stack_log`. -/
structure BusColsOk (l : LayoutRust) : Prop where
  length : 3 < l.placements.length
  stackLog : l.stackLog < 64
  committed : ∀ j, j < 4 → ∃ q, l.placements[j]? = some (some q) ∧ q.variableCount = busColLog l j ∧
    q.variableCount ≤ l.stackLog

/-- An element of a successful `mapM`. -/
theorem mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r →
      ∀ i (hi : i < l.length), ∃ x, r[i]? = some x ∧ f l[i] = some x
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | a :: l, r, h, i, hi => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, r', hr', rfl⟩ := h
    rcases i with _ | i
    · exact ⟨b, rfl, hb⟩
    · obtain ⟨x, hx, hf⟩ := mapM_getElem? hr' i (by simpa using hi)
      exact ⟨x, by simpa using hx, by simpa using hf⟩

/-- Columns `0` to `3` have no Keccak slot and are no output lane. -/
theorem busCols_plain : ∀ j, j < 4 → qkeccakSlotRust j = none ∧ isOutputLaneRust j = false := by
  decide +kernel

/-- A plain column of a successful placements' `mapM` is placed. -/
theorem placements_some {kappas : List ℕ} {offs : List (Option (BitVec 64))} {ps : List (Option PlacementRust)}
    (hps : kappas.zipIdx.mapM (placementRust offs) = some ps) {j : ℕ} (hj : j < kappas.length)
    (hp : qkeccakSlotRust j = none ∧ isOutputLaneRust j = false) : ∃ q, ps[j]? = some (some q) := by
  obtain ⟨x, hx, hf⟩ := mapM_getElem? hps j (by rw [List.length_zipIdx]; exact hj)
  rw [List.getElem_zipIdx, zero_add] at hf
  unfold placementRust at hf
  rw [hp.1] at hf
  simp only [hp.2, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hf
  obtain ⟨o, -, rfl⟩ := hf
  exact ⟨_, hx⟩

/-- **`build_layout` places columns `0` to `3`**: their placements are `Some` (no `CommittedSize`). -/
theorem buildLayoutRust_committed {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : LayoutRust}
    (h : buildLayoutRust len lm rows = some l) : ∀ j, j < 4 → ∃ q, l.placements[j]? = some (some q) := by
  intro j hj
  unfold buildLayoutRust at h
  cases hs : log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, hps, rfl⟩ := h
    exact placements_some hps (by rw [columnKappasRust_eq, columnKappas_length]; omega) (busCols_plain j hj)

/-- **Every layout `build_layout` returns places the bus's four columns** (`BusColsOk`). -/
theorem buildLayoutRust_busCols {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : LayoutRust}
    (h : buildLayoutRust len lm rows = some l) (hrows : rows.length = 6) : BusColsOk l := by
  have hok := LayoutOkModel.buildLayoutRust_ok h hrows
  have hk : ∀ j, j < 4 → (kappasOf l)[j]? = some (busColLog l j) := by
    intro j hj
    rw [kappasOf, columnKappasRust_eq, columnKappas, List.getElem?_append_left (by simp; omega)]
    unfold busColLog
    interval_cases j <;> rfl
  refine ⟨?_, hok.stackLog.2, fun j hj => ?_⟩
  · rw [hok.columns, kappasOf, columnKappasRust_eq, columnKappas_length]; omega
  · obtain ⟨q, hq⟩ := buildLayoutRust_committed h j hj
    refine ⟨q, hq, ?_, hok.vars j q hq⟩
    have := hok.kappa j q hq
    rw [hk j hj, Option.some.injEq] at this
    exact this.symm

/-! ## In memory: the placements fit `verify_bus_balance`'s claims -/

/-- **The `Layout` at `la` places columns `0` to `3` as their claims' points** (at `M`; the logarithms read at
    `m`): more than three placements, each of the four either off the stack (its tag's low bit clear) or of
    `variables` at most `stack_log` and equal to `log_memory` (`j < 3`) or `log_bytecode` (`j = 3`). Track B2c
    batch 8's `BusBalBC.PlFit`, its `clLog` unfolded. -/
def PlFitM (m M : MachineState) (la : Word) : Prop :=
  3#64 < M.getMem (la + 112#64) ∧ ∀ j, j < 4 →
    (M.getMem (M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * j)) &&& 1#64 ≠ 0#64 →
      (M.getMem (M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * j) + 8#64)).toNat ≤
          (M.getMem (la + 168#64)).toNat ∧
        M.getMem (M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * j) + 8#64) =
          m.getMem (la + BitVec.ofNat 64
            (if j = 3 then Layouts.Layout.log_bytecode else Layouts.Layout.log_memory)))

/-- **The bridge**: a layout `l` with `BusColsOk`, at `la` in `M` (`BuiltLayoutAt`) and with its `log_memory` and
    `log_bytecode` words at `m` (`Spec.Bus.LayoutAt`), fits the claims: `PlFitM m M la`. -/
theorem plFitM_of_built {env : Env} {m M : MachineState} {la : Word} {l : LayoutRust} {bc bc' : BytecodeRust}
    (hl : BusColsOk l) (hm : Spec.Bus.LayoutAt env m la l bc) (hM : BuiltLayoutAt env M la l bc') :
    PlFitM m M la := by
  obtain ⟨ptr, cap, hv, -⟩ := hM.placements
  have hp : M.getMem (la + 104#64) = ptr := by
    have := hv.ptr_eq
    rw [vecPtr, BitVec.add_assoc] at this
    exact this
  have hn : M.getMem (la + 112#64) = BitVec.ofNat 64 l.placements.length := by
    have := hv.len_eq
    rw [vecLen, BitVec.add_assoc] at this
    exact this
  have hs : M.getMem (la + 168#64) = BitVec.ofNat 64 l.stackLog := hM.stackLog
  have hcap := hv.cap_lt
  have hlen := hv.len_le
  have hL := hl.length
  refine ⟨?_, fun j hj _ => ?_⟩
  · rw [hn, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · obtain ⟨q, hq, hqv, hqs⟩ := hl.committed j hj
    have hjl : j < l.placements.length := by omega
    have he := hv.elems j hjl
    rw [List.getElem?_eq_getElem hjl, Option.some.injEq] at hq
    rw [hq] at he
    obtain ⟨-, hvar, -⟩ := he
    have hvar' : M.getMem (ptr + BitVec.ofNat 64 (24 * j) + 8#64) = BitVec.ofNat 64 q.variableCount := hvar
    have hsl := hl.stackLog
    rw [hp, hvar', hs, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    refine ⟨hqs, ?_⟩
    rw [hqv]
    unfold busColLog
    by_cases h3 : j = 3
    · simp only [h3, ↓reduceIte]; exact hm.logBytecode.symm
    · simp only [h3, ↓reduceIte]; exact hm.logMemory.symm

/-- The words `PlFitM` reads at its second memory: the placements' pointer and count, `stack_log`, and the first four
    placements' tags and `variables`. -/
def PlWord (M : MachineState) (la a : Word) : Prop :=
  a = la + 104#64 ∨ a = la + 112#64 ∨ a = la + 168#64 ∨ ∃ j, j < 4 ∧
    (a = M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * j) ∨
      a = M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * j) + 8#64)

/-- **`PlFitM` kept** by a memory agreeing on the words it reads (`PlWord`): from `build_layout`'s return to
    `verify_bus_balance`'s, through the frames of the calls between. -/
theorem PlFitM.keep {m M M' : MachineState} {la : Word} (h : PlFitM m M la)
    (hk : ∀ a, PlWord M la a → M'.getMem a = M.getMem a) : PlFitM m M' la := by
  have hp : M'.getMem (la + 104#64) = M.getMem (la + 104#64) := hk _ (.inl rfl)
  obtain ⟨hn, hf⟩ := h
  refine ⟨by rw [hk _ (.inr (.inl rfl))]; exact hn, fun j hj ht => ?_⟩
  rw [hp] at ht ⊢
  rw [hk _ (.inr (.inr (.inr ⟨j, hj, .inl rfl⟩)))] at ht
  rw [hk _ (.inr (.inr (.inr ⟨j, hj, .inr rfl⟩))), hk _ (.inr (.inr (.inl rfl)))]
  exact hf j hj ht

/-- **`PlFitM` of a `build_layout` layout**, at its `BuiltLayoutAt` memory `M` and the `LayoutAt` memory `m`. -/
theorem buildLayoutRust_plFitM {env : Env} {m M : MachineState} {la : Word} {len : ℕ} {lm : BitVec 64}
    {rows : List (BitVec 64)} {l : LayoutRust} {bc bc' : BytecodeRust} (h : buildLayoutRust len lm rows = some l)
    (hrows : rows.length = 6) (hm : Spec.Bus.LayoutAt env m la l bc) (hM : BuiltLayoutAt env M la l bc') :
    PlFitM m M la :=
  plFitM_of_built (buildLayoutRust_busCols h hrows) hm hM

end Rv64mc.Proof.Layout.LayoutOkB

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.buildLayoutRust_busCols' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.buildLayoutRust_busCols

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.plFitM_of_built' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.plFitM_of_built

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.PlFitM.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.PlFitM.keep

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.buildLayoutRust_plFitM' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.buildLayoutRust_plFitM
