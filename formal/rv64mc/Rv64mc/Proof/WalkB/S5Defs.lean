/-
  Rv64mc.Proof.WalkB.S5Defs

  What `walk`'s part `S5X` (template labels 285 to 524) with no abort adds to `WalkT`'s `S5` (`WalkT.S5Defs`):

  * **The table columns' claims fit the Model layout.** The column claims' loop pushes, for table `k` and its value
    `t`, a claim of column `cb5 k + t` (the frame's six column offsets, `5` and the widths' prefix sums) and of the
    point of row `k` (`table_log_heights[k]` long, `RowsW`). `kappas_tab` reads `columnKappasRust`: the column's
    kappa is the height, so a committed placement's `variables` is the point's length (`tabFit`). A claim fits a Model
    layout `L` as `ColFit5` (its column below the placements' count, its point as long as a committed placement's
    `variables`), which reads only the claim's two words: `claimOk_of` gives `ClaimOk` at every memory holding `L`
    (`H5B`), `colFit_of` the converse for the bus's claims.
  * **The loop's state** `XL5` beside `St5`: no ground challenge waiting, `NEXT` at most a running bound, the claims
    `ColFit5`, the six column offsets in the frame; kept by the loop's steps (`XL5.keep`, `XL5.push`), the grow
    (`XL5.grow`).
  * **The static facts at the part's first state** `SB5`: the Model layout `L` kept apart from the claims' first
    buffer (`H5B`'s), the rows `RowsW` of `L`'s heights, `OodW`, the ground state, the stream `Placed`, `NEXT`
    within `k4`.
  * **The budget**: `cL5`, the loop's charge per claim (a clone of at most `30` coordinates) and per row (a reserve at
    a length at most `157`), and `cS5_loop`, the loop's total within `cS5`.

  ## Main definitions

  * `cb5`, `wPre5`, `ColFit5`, `XL5`, `SB5`, `cbA`

  ## Main results

  * `kappas_eq`, `kappas_tab`, `kappas_len`, `claimOk_of`, `colFit_of`, `tabFit`, `XL5.keep`, `XL5.push`,
    `XL5.grow`, `cS5_loop`
-/

import Rv64mc.Proof.WalkB.DefsX
import Rv64mc.Proof.WalkB.S6
import Rv64mc.Proof.WalkT.S5S

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Runtime.ExtendDesugaredB (ClaimOk nOf)
open Rv64mc.Proof.Bus.OnStackBL (plAt)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOk LayoutOkI kappasOf)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.WalkT (tr sp St5 Rl H5)
open Rv64mc.Model (TableRust tablesRust columnKappasRust keccakShapeOf)

variable {env : Env}

/-! ## The table columns' kappas -/

/-- **Table `k`'s first column**: `5`, then the widths' prefix sums (the frame's offsets at `sp + 0x2e0`). -/
def cb5 (k : Nat) : Nat := [5, 18, 31, 38, 52, 66, 158].getD k 0

/-- The widths before table `k`. -/
def wPre5 (k : Nat) : Nat := cb5 k - 5

theorem wOf_vals : Bus.BusBalB.wOf 0 = 13 ∧ Bus.BusBalB.wOf 1 = 13 ∧ Bus.BusBalB.wOf 2 = 7 ∧
    Bus.BusBalB.wOf 3 = 14 ∧ Bus.BusBalB.wOf 4 = 14 ∧ Bus.BusBalB.wOf 5 = 92 := by decide

/-- The prefix sums step by the widths. -/
theorem wPre5_succ {k : Nat} (hk : k < 6) : wPre5 (k + 1) = wPre5 k + Bus.BusBalB.wOf k := by
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := wOf_vals
  interval_cases k <;> simp only [w0, w1, w2, w3, w4, w5] <;> decide

theorem wPre5_le {k : Nat} (hk : k ≤ 6) : wPre5 k ≤ 153 := by interval_cases k <;> decide

theorem wOf_pos {k : Nat} (hk : k < 6) : 0 < Bus.BusBalB.wOf k := by
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := wOf_vals
  interval_cases k <;> simp only [w0, w1, w2, w3, w4, w5] <;> decide

private theorem kfold (hs : List Nat) : ∀ (ts : List TableRust) (init : List Nat),
    ts.foldl (fun ks t => ks ++ List.replicate t.width (hs.getD t.opcode 0)) init =
      init ++ ((ts.map fun t => (t.width, t.opcode)).map fun p => List.replicate p.1 (hs.getD p.2 0)).flatten
  | [], init => by simp
  | t :: ts, init => by rw [List.foldl_cons, kfold hs ts]; simp

private theorem tw_eq : tablesRust.map (fun t => (t.width, t.opcode)) =
    [(13, 0), (13, 1), (7, 2), (14, 3), (14, 4), (92, 5)] := by
  decide +kernel

/-- **The column kappas**: the five fixed columns, then each table's width columns of its height. -/
theorem kappas_eq (a b : Nat) (hs : List Nat) : columnKappasRust tablesRust a b hs =
    [a, a, a, b, (keccakShapeOf hs).logSteps + (keccakShapeOf hs).slotBits] ++
      (List.replicate 13 (hs.getD 0 0) ++ (List.replicate 13 (hs.getD 1 0) ++ (List.replicate 7 (hs.getD 2 0) ++
        (List.replicate 14 (hs.getD 3 0) ++ (List.replicate 14 (hs.getD 4 0) ++
          List.replicate 92 (hs.getD 5 0)))))) := by
  unfold columnKappasRust
  rw [kfold, tw_eq]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- **Table `k`'s column `t`'s kappa is its height.** -/
theorem kappas_tab {a b : Nat} {hs : List Nat} {k t : Nat} (hk : k < 6) (ht : t < Bus.BusBalB.wOf k) :
    (columnKappasRust tablesRust a b hs)[cb5 k + t]? = some (hs.getD k 0) := by
  rw [kappas_eq]
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := wOf_vals
  simp only [← List.append_assoc]
  interval_cases k <;> simp only [w0, w1, w2, w3, w4, w5] at ht <;> simp only [cb5, List.getD_cons_zero,
    List.getD_cons_succ] <;>
  simp (disch := (simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega))
    only [List.getElem?_append_left, List.getElem?_append_right, List.getElem?_replicate, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil] <;> simp <;> omega

/-- `158` columns. -/
theorem kappas_len (a b : Nat) (hs : List Nat) : (columnKappasRust tablesRust a b hs).length = 158 := by
  rw [kappas_eq]; simp

/-! ## A claim fitting a Model layout -/

/-- **The claim at `a` fits the Model layout `L`**: its column (`a + 24`) below the placements' count, and its point
    (length at `a + 16`) as long as the column's placement's `variables` where it has one. -/
def ColFit5 (L : Model.LayoutRust) (M : MachineState) (a : Word) : Prop :=
  (M.getMem (a + 24#64)).toNat < L.placements.length ∧
    ∀ q, L.placements[(M.getMem (a + 24#64)).toNat]? = some (some q) →
      (M.getMem (a + 16#64)).toNat = q.variableCount

/-- The placements' words of a Model layout at `la`. -/
theorem pl_words {M : MachineState} {la : Word} {L : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M la L bc) :
    M.getMem (la + 112#64) = BitVec.ofNat 64 L.placements.length ∧ L.placements.length < 2 ^ 63 ∧
      ∀ k (h : k < L.placements.length),
        Spec.Layout.OptPlacementAt M (M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * k)) L.placements[k] := by
  obtain ⟨ptr, cap, hV, -⟩ := hB.placements
  have e104 : M.getMem (la + 104#64) = ptr := by
    have := hV.ptr_eq
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at this
    exact this
  have e112 : M.getMem (la + 112#64) = BitVec.ofNat 64 L.placements.length := by
    have := hV.len_eq
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
    exact this
  refine ⟨e112, by have := hV.len_le; have := hV.cap_lt; omega, fun k hk => ?_⟩
  rw [e104]
  exact hV.elems k hk

/-- `24 x` as the code computes it. -/
theorem sh24 (x : Word) : x <<< 4 + x <<< 3 = BitVec.ofNat 64 (24 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  omega

private theorem pl_eq {M : MachineState} {a la : Word} :
    plAt a la M = M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * (M.getMem (a + 24#64)).toNat) := by
  unfold plAt; rw [sh24]

/-- **`ColFit5` gives `ClaimOk`** at a memory holding the Model layout. -/
theorem claimOk_of {M : MachineState} {a la : Word} {L : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M la L bc) (hOk : LayoutOk L) (h : ColFit5 L M a) : ClaimOk a la M := by
  obtain ⟨e112, hlt, hel⟩ := pl_words hB
  obtain ⟨hc, hv⟩ := h
  have hcol := hel _ hc
  refine ⟨?_, fun ht => ?_⟩
  · rw [e112, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hc
  · rw [pl_eq] at ht ⊢
    have hsl : (M.getMem (la + 168#64)).toNat = L.stackLog := by
      have := hB.stackLog
      rw [show la + BitVec.ofNat 64 Layouts.Layout.stack_log = la + 168#64 from rfl] at this
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hOk.stackLog; omega)]
    unfold nOf
    rw [hsl]
    generalize hq : L.placements[(M.getMem (a + 24#64)).toNat] = o at hcol
    cases o with
    | none =>
      simp only [Spec.Layout.OptPlacementAt] at hcol
      exfalso; apply ht
      rw [show M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * (M.getMem (a + 24#64)).toNat) =
        M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * (M.getMem (a + 24#64)).toNat) +
          BitVec.ofNat 64 Layouts.OptionPlacement.tagOffset by simp [Layouts.OptionPlacement.tagOffset], hcol]
      decide
    | some q =>
      simp only [Spec.Layout.OptPlacementAt] at hcol
      obtain ⟨-, h2, -⟩ := hcol
      rw [show M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * (M.getMem (a + 24#64)).toNat) + 8#64 =
        M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * (M.getMem (a + 24#64)).toNat) +
          BitVec.ofNat 64 (Layouts.OptionPlacement.Some.f0 + Layouts.Placement.variables) from rfl, h2]
      have hq' : L.placements[(M.getMem (a + 24#64)).toNat]? = some (some q) := by
        rw [List.getElem?_eq_getElem hc, hq]
      have hvar := hOk.vars _ q hq'
      have hs := hOk.stackLog
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨hvar, hv q hq'⟩

/-- **`ClaimOk` gives `ColFit5`** at a memory holding the Model layout. -/
theorem colFit_of {M : MachineState} {a la : Word} {L : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M la L bc) (hOk : LayoutOk L) (h : ClaimOk a la M) : ColFit5 L M a := by
  obtain ⟨e112, hlt, hel⟩ := pl_words hB
  obtain ⟨hc, hv⟩ := h
  rw [e112, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
  refine ⟨hc, fun q hq => ?_⟩
  have hcol := hel _ hc
  rw [List.getElem?_eq_getElem hc] at hq
  have hq' := Option.some.inj hq
  rw [hq'] at hcol
  simp only [Spec.Layout.OptPlacementAt] at hcol
  obtain ⟨h1, h2, -⟩ := hcol
  have := hv (by
    rw [pl_eq, show M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * (M.getMem (a + 24#64)).toNat) =
      M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * (M.getMem (a + 24#64)).toNat) +
        BitVec.ofNat 64 Layouts.OptionPlacement.tagOffset by simp [Layouts.OptionPlacement.tagOffset], h1]
    decide)
  rw [pl_eq, show M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * (M.getMem (a + 24#64)).toNat) + 8#64 =
    M.getMem (la + 104#64) + BitVec.ofNat 64 (24 * (M.getMem (a + 24#64)).toNat) +
      BitVec.ofNat 64 (Layouts.OptionPlacement.Some.f0 + Layouts.Placement.variables) from rfl, h2] at this
  have hs := hOk.stackLog
  have hvar := hOk.vars _ q (by rw [List.getElem?_eq_getElem hc, hq'])
  rw [this.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **A table column's claim fits**: table `k`'s column `t`, of a point `table_log_heights[k]` long. -/
theorem tabFit {M : MachineState} {a : Word} {L : Model.LayoutRust} {k t : Nat} (hOk : LayoutOk L) (hk : k < 6)
    (ht : t < Bus.BusBalB.wOf k) (hc : (M.getMem (a + 24#64)).toNat = cb5 k + t)
    (hl : (M.getMem (a + 16#64)).toNat = L.tableLogHeights.getD k 0) : ColFit5 L M a := by
  have hlen : L.placements.length = 158 := by rw [hOk.columns]; exact kappas_len _ _ _
  have hlt : cb5 k + t < 158 := by
    obtain ⟨w0, w1, w2, w3, w4, w5⟩ := wOf_vals
    interval_cases k <;> simp only [w0, w1, w2, w3, w4, w5] at ht <;> simp only [cb5, List.getD_cons_zero,
      List.getD_cons_succ] <;> omega
  refine ⟨by rw [hc, hlen]; exact hlt, fun q hq => ?_⟩
  rw [hc] at hq
  have h1 := hOk.kappa _ q hq
  unfold kappasOf at h1
  rw [kappas_tab hk ht] at h1
  rw [hl, Option.some.inj h1]

/-! ## The loop's state -/

/-- The frame word of table `k`'s first column: `sp + 0x2e0 + 8 k`. -/
abbrev cbA (top : Word) (k : Nat) : Word := top + 18446744073709551088#64 + BitVec.ofNat 64 (8 * k)

/-- **What `S5`'s loop carries beside `St5`**, at `M` with the claims (pointer `q`, length `l`): no ground challenge
    waiting, `NEXT` at most `n`, the claims fitting the Model layout `L`, the six column offsets in the frame. -/
structure XL5 (env : Env) (top : Word) (L : Model.LayoutRust) (q l : Word) (n : Nat) (M : MachineState) : Prop where
  gr : Ground M (tr top) false
  nx : (env.next M).toNat ≤ n
  fit : ∀ j, j < l.toNat → ColFit5 L M (q + BitVec.ofNat 64 (48 * j))
  cb : ∀ k, k < 6 → M.getMem (cbA top k) = BitVec.ofNat 64 (cb5 k)

/-- **`XL5` kept** by a memory agreeing on the ground word, the column offsets and the claims' words. -/
theorem XL5.keep {top q l : Word} {L : Model.LayoutRust} {n n' : Nat} {M X : MachineState}
    (h : XL5 env top L q l n M) (hn : (env.next X).toNat ≤ n') (hg : X.getMem (tr top) = M.getMem (tr top))
    (hcb : ∀ k, k < 6 → X.getMem (cbA top k) = M.getMem (cbA top k))
    (hc : ∀ j, j < l.toNat → X.getMem (q + BitVec.ofNat 64 (48 * j) + 16#64) =
      M.getMem (q + BitVec.ofNat 64 (48 * j) + 16#64) ∧
      X.getMem (q + BitVec.ofNat 64 (48 * j) + 24#64) = M.getMem (q + BitVec.ofNat 64 (48 * j) + 24#64)) :
    XL5 env top L q l n' X := by
  refine ⟨?_, hn, fun j hj => ?_, fun k hk => (hcb k hk).trans (h.cb k hk)⟩
  · have := h.gr; unfold Ground at this ⊢; rw [hg]; exact this
  · obtain ⟨e16, e24⟩ := hc j hj
    obtain ⟨f1, f2⟩ := h.fit j hj
    exact ⟨by rw [e24]; exact f1, fun q' hq => by rw [e16]; rw [e24] at hq; exact f2 q' hq⟩

/-- **A claim pushed**: `XL5` with one more claim fitting. -/
theorem XL5.push {top q l : Word} {L : Model.LayoutRust} {n : Nat} {M : MachineState} (h : XL5 env top L q l n M)
    (hl : l.toNat + 1 < 2 ^ 64) (hf : ColFit5 L M (q + BitVec.ofNat 64 (48 * l.toNat))) :
    XL5 env top L q (l + 1#64) n M := by
  have e : (l + 1#64).toNat = l.toNat + 1 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨h.gr, h.nx, fun j hj => ?_, h.cb⟩
  rw [e] at hj
  rcases Nat.lt_or_ge j l.toNat with h1 | h1
  · exact h.fit j h1
  · obtain rfl : j = l.toNat := by omega
    exact hf

/-- **`XL5` across a grow** of the claims into a buffer at `q'` whose words are the old buffer's. -/
theorem XL5.grow {top q q' l : Word} {L : Model.LayoutRust} {n n' : Nat} {M X : MachineState}
    (h : XL5 env top L q l n M) (hn : (env.next X).toNat ≤ n') (hg : X.getMem (tr top) = M.getMem (tr top))
    (hcb : ∀ k, k < 6 → X.getMem (cbA top k) = M.getMem (cbA top k))
    (hc : ∀ j, j < l.toNat → X.getMem (q' + BitVec.ofNat 64 (48 * j) + 16#64) =
      M.getMem (q + BitVec.ofNat 64 (48 * j) + 16#64) ∧
      X.getMem (q' + BitVec.ofNat 64 (48 * j) + 24#64) = M.getMem (q + BitVec.ofNat 64 (48 * j) + 24#64)) :
    XL5 env top L q' l n' X := by
  refine ⟨?_, hn, fun j hj => ?_, fun k hk => (hcb k hk).trans (h.cb k hk)⟩
  · have := h.gr; unfold Ground at this ⊢; rw [hg]; exact this
  · obtain ⟨e16, e24⟩ := hc j hj
    obtain ⟨f1, f2⟩ := h.fit j hj
    exact ⟨by rw [e24]; exact f1, fun q'' hq => by rw [e16]; rw [e24] at hq; exact f2 q'' hq⟩

/-- `XL5` with a larger bound. -/
theorem XL5.mono {top q l : Word} {L : Model.LayoutRust} {n n' : Nat} {M : MachineState}
    (h : XL5 env top L q l n M) (hn : n ≤ n') : XL5 env top L q l n' M :=
  ⟨h.gr, h.nx.trans hn, h.fit, h.cb⟩

/-! ## The static facts -/

/-- **`S5`'s first state's facts with no abort** (`Ms`, the claims' first buffer `c0`, `q0`, the rows `rq`, `rn`):
    the Model layout `L` at `sp + 0x200` (`LayoutOkI`, `RowsOk`) kept apart from the buffer, the rows `RowsW` of
    `L`'s heights, `OodW`, no ground challenge waiting, the stream `Placed` and the transcript's proof the argument
    `a3`, `NEXT` within `k4` of the entry's and no lower. -/
structure SB5 (env : Env) (top : Word) (regs : Reg → Word) (m Ms : MachineState) (c0 q0 rq rn : Word)
    (L : Model.LayoutRust) (bc : Model.BytecodeRust) : Prop where
  ok : LayoutOkI L
  rok : Bus.BusBalB.RowsOk L
  lay : ∀ X, RelB env top Ms X c0 q0 → BuiltLayoutAt env X (lay top) L bc
  rows : RowsW env Ms rq rn.toNat L
  ood : OodW top Ms L
  gr : Ground Ms (tr top) false
  st : StreamPlaced env Ms (tr top)
  p328 : Ms.getMem (tr top + 328#64) = regs .x13
  nx : (env.next Ms).toNat ≤ (env.next m).toNat + k4
  nm : (env.next m).toNat ≤ (env.next Ms).toNat

/-! ## The budget -/

/-- The loop's charge per claim: one clone of a point of at most `30` coordinates (`16 * 30 + 7`). -/
def cC5 : Nat := 487

/-- The loop's charge per row: one reserve at a length and count at most `157` (`(3 * 157 + 8) * 48 + 7`). -/
def cR5 : Nat := 25000

/-- **The loop's total within `cS5`**, with room left for the public claims. -/
theorem cS5_loop {l k : Nat} (hl : l ≤ 157) (hk : k ≤ 6) : cC5 * l + cR5 * k + 1000000 ≤ cS5 := by
  unfold cC5 cR5 cS5; omega

/-- `wB` from `k4`. -/
theorem wB_k4 : wB = k4 + cS5 + cS6 + cS7 + cS8 + cS9 + cP66 := rfl

/-- **The room at a state of the loop**: `NEXT` within the loop's bound leaves `1000000` below the heap's end. -/
theorem room5 {nM nMs nm he l k : Nat} (h1 : nM ≤ nMs + (cC5 * l + cR5 * k)) (h2 : nMs ≤ nm + k4)
    (h3 : nm + wB ≤ he) (hl : l ≤ 157) (hk : k ≤ 6) : nM + 1000000 ≤ he := by
  have h4 := cS5_loop hl hk
  rw [wB_k4] at h3
  generalize cC5 * l + cR5 * k = x at h1 h4
  generalize k4 = a at h2 h3
  generalize cS5 = b at h3 h4
  generalize cS6 = c6 at h3
  generalize cS7 = c7 at h3
  generalize cS8 = c8 at h3
  generalize cS9 = c9 at h3
  generalize cP66 = c66 at h3
  omega

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.tabFit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.tabFit

/-- info: 'Rv64mc.Proof.WalkB.claimOk_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.claimOk_of

/-- info: 'Rv64mc.Proof.WalkB.colFit_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.colFit_of

/-- info: 'Rv64mc.Proof.WalkB.room5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.room5
