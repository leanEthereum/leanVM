/-
  Rv64mc.Proof.WalkW.S4Model

  The Model's side of `walk`'s functional part `S4` (template labels 252 to 285, `dot` and `table_sumcheck`): `kDot`
  at `build_layout`'s tables, where `dot` of the powers past `n_constraints = 2` and the totals has a value, is `kTS`
  at that value (`kDot_run`, `RunEq.kDot`); `kTS`'s split of the powers at `2` (`kTS_eq`); and `table_sumcheck`'s
  `Bounds` on the heights, which hold of every `build_layout` result (`heights_lt`). The forms' monomial indices
  below `2^64` (the other half of `Bounds`) are `FormsIdxOk`, a Model fact about `verify_bus_balance`'s mirror not
  proved here. `dot`'s functional contract at its call (`dotW`): on slices of one length its value, on two lengths
  the run ends.

  ## Main definitions

  * `FormsIdxOk`, `DotPreW`, `DotQ`

  ## Main results

  * `kDot_run`, `RunEq.kDot`, `kTS_eq`, `heights_lt`, `dotW`
-/

import Rv64mc.Proof.WalkW.S3Call
import Rv64mc.Proof.Multilinear.DotOwnT
import Rv64mc.Proof.Keccak.VerifyKeccakT.DotNe

namespace Rv64mc.Proof.WalkW

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- **`kDot` at a value of `dot`** is `kTS` at it. -/
theorem kDot_run {pi : List (BitVec 8)} {l : Model.LayoutRust} {rows : List (BitVec 64)} {rate : BitVec 64}
    {root : List (BitVec 8)} {z : List E} {v : E} {bus : Model.BusResultRust} {xs : List E} {target : E}
    (ht : l.tables = Model.tablesRust) (hd : Model.dotRust (xs.drop 2) bus.totals = some target)
    (t : Model.TState) :
    (kDot pi l rows rate root z v bus xs).run t = (kTS pi l rows rate root z v bus xs target).run t := by
  unfold kDot
  rw [ht, tablesRust_nc]
  dsimp only
  rw [hd]
  rfl

/-- `kDot_run` as a `RunEq`. -/
theorem RunEq.kDot {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {l : Model.LayoutRust}
    {rows : List (BitVec 64)} {rate : BitVec 64} {root : List (BitVec 8)} {z : List E} {v : E}
    {bus : Model.BusResultRust} {xs : List E} {target : E} (ht : l.tables = Model.tablesRust)
    (hd : Model.dotRust (xs.drop 2) bus.totals = some target) {t : Model.TState}
    (h : RunEq bc pi pf (kDot pi l rows rate root z v bus xs) t) :
    RunEq bc pi pf (kTS pi l rows rate root z v bus xs target) t := by
  unfold RunEq at h ⊢
  rw [h, kDot_run ht hd]

/-- **`kTS` at `build_layout`'s tables** splits the powers at `2`. -/
theorem kTS_eq {pi : List (BitVec 8)} {l : Model.LayoutRust} {rows : List (BitVec 64)} {rate : BitVec 64}
    {root : List (BitVec 8)} {z : List E} {v : E} {bus : Model.BusResultRust} {xs : List E} {target : E}
    (ht : l.tables = Model.tablesRust) :
    kTS pi l rows rate root z v bus xs target = (do
      let evaluations ← Model.tableSumcheckRust l.tables l.tableLogHeights bus.forms (xs.take 2) (xs.drop 2)
        bus.point target
      kPub pi l rows rate root z v bus evaluations) := by
  unfold kTS
  rw [ht, tablesRust_nc]

/-- **`build_layout`'s heights are below `2^64`**: each is at most `64` or its table's floor. -/
theorem heights_lt {len : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) : ∀ x ∈ l.tableLogHeights, x < 2 ^ 64 := by
  unfold Model.buildLayoutRust at h
  cases hs : Model.log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, -, rfl⟩ := h
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨⟨r, f⟩, hm, rfl⟩ := hx
    have hf : f ≤ 9 := by
      have := (List.of_mem_zip hm).2
      simp only [Model.tableLogFloorsRust, List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    have hr : Model.log2CeilRust r ≤ 64 := by unfold Model.log2CeilRust; omega
    show max (Model.log2CeilRust r) f < 2 ^ 64
    omega

/-- **The Model fact `S4` owes `table_sumcheck`'s `Bounds`** (not proved): `verify_bus_balance`'s mirror, on a
    `build_layout` result, returns forms whose monomial indices are below `2^64` (they are its blocks' coordinates'
    indices, below their tables' widths). -/
def FormsIdxOk : Prop :=
  ∀ (len : Nat) (lm : BitVec 64) (rows : List (BitVec 64)) (l : Model.LayoutRust) (bc : Model.BytecodeRust)
    (bus : Model.BusResultRust) (t t' : Model.TState), Model.buildLayoutRust len lm rows = some l →
    (Model.verifyBusBalanceRust l bc).run t = some (bus, t') →
    ∀ fs ∈ bus.forms, ∀ f ∈ fs, ∀ tm ∈ f.terms, ∀ k ∈ tm.1, k < 2 ^ 64

/-! ## `dot` -/

section Dot

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- `dot`'s arguments, sealed: slices of different lengths, or `DotOwnT.PreT` of `xs` and `ys`. -/
@[irreducible] def DotPreW (env : Env) (xs ys : List E) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x13 ≠ r .x11 ∨ Multilinear.DotOwnT.PreT env xs ys r M'

/-- `dot`'s value, sealed. -/
@[irreducible] def DotQ (xs ys : List E) (r : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  Spec.Multilinear.Dot.Post xs ys r m r' m'

/-- **`dot`'s functional contract at `walk`'s call**: its value on slices of one length; on two lengths the run
    ends. -/
theorem dotW {env : Env} {p : Lprog (Op Reg) Reg} {j needD : Nat} (hdt : Multilinear.DotOwnT.specT env p j needD)
    (hne : Keccak.VerifyKeccakT.NeSpecT env p j needD) (xs ys : List E) :
    HoldsT env p j needD (DotPreW env xs ys) (DotQ xs ys) (Stop := AbortStop) := by
  intro Q ret' top' rest r M' ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk
  unfold DotPreW at hP
  rcases hP with hP | hP
  · exact hne Q ret' top' rest r M' ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨_, _, _, h⟩, _⟩ => h.elim
  · exact hdt xs ys Q ret' top' rest r M' ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha, hf, hs', h⟩, hc⟩ => hk r' m' ⟨⟨ha, hf, hs', by unfold DotQ; exact h⟩, hc⟩

end Dot

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.heights_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.heights_lt

/-- info: 'Rv64mc.Proof.WalkW.dotW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.dotW
