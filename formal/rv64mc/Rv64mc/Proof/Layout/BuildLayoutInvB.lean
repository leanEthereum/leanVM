/-
  Rv64mc.Proof.Layout.BuildLayoutInvB

  The join invariants of `build_layout` (45)'s outer loop (one pass per table `k`) and inner loop (one pass per count
  column `j` of table `k`) with no abort, beside `BuildLayoutT`'s `OIn`, `S484`, `TB`, `II`, `P208`, `MS`.

  Each `…B` invariant is the `BuildLayoutT` one, its tables' values (`TMod`: each `Table`'s `Flushes` the Model's at
  `tables`' return `MT`, from `BoolB1e18.tablesBF`) and the heap's state (`XS`): `NEXT` at most `N1` (`NEXT` at the
  outer loop's entry, bounded) plus the budget's prefix spent so far, the three `BusBlock` vectors' capacities at most
  `capB k` before table `k`'s `reserve` on them and `capB (k + 1)` after it (`BuildLayoutBudB.capB_step` from
  `extend_trusted`'s `CapStep` or `reserve`'s `CapBound`), their lengths at most the Model's prefix sums (`pre`).
  The prefix grows with the passes: `outerB k` at table `k`'s head, then `pA k`, `pB k` after the two
  `extend_trusted`s, `pC k` after `count`'s `reserve`, `pC k + j * cntCol` after `j` count columns, and
  `pC k + countN[k] * cntCol = outerB (k + 1)` (`pC_add`).

  `srcs_budget`: at a table's `push` or `pull` coordinates, `extend_trusted`'s sources' clones (`srcsB`, read at the
  call) are `pushC[k]` or `pullC[k]`. `et_le`, `rs_le`: `extend_trusted`'s and `reserve`'s charges at most `rsvK k`
  plus the sources'.

  ## Main definitions

  * `pre`, `pushL`, `pullL`, `pA`, `pB`, `pC`, `XS`, `TMod`, `OInB`, `S484B`, `TBB`, `IIB`, `P208B`, `MSB`

  ## Main results

  * `pre_succ`, `pre_le`, `outerB_succ`, `pC_add`, `outerB_mono`, `fitsX`, `XS.slot`, `XS.mono`, `srcs_budget`,
    `push_budget`, `pull_budget`, `cc_len`, `col_cost`, `et_le`, `rs_le`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.OuterE
import Rv64mc.Proof.Layout.BuildLayoutBudB
import Rv64mc.Proof.Layout.CloneFormsBudB
import Rv64mc.Proof.Layout.ExtendTrustedB
import Rv64mc.Proof.Layout.PairW
import Rv64mc.Proof.Runtime.ReserveB

namespace Rv64mc.Proof.Layout.BuildLayoutInvB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open LeanVM.Protocol.Verifier (Form)
open Rv64mc.Proof.Layout.BuildLayoutT
open Rv64mc.Proof.Layout.BuildLayoutBudB
open Rv64mc.Proof.Layout.PairW (FlushesIn HeldIn)
open Rv64mc.Proof.Layout.FormInKeep (CoordsIn KeepsIn coordsIn_move)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)

/-! ## The Model's counts and the budget's prefixes -/

/-- The sum of the first `k` entries. -/
def pre (l : List Nat) (k : Nat) : Nat := (l.take k).sum

/-- Each table's `push` coordinates' count. -/
def pushL : List Nat := [5, 5, 3, 5, 5, 28]

/-- Each table's `pull` coordinates' count. -/
def pullL : List Nat := [5, 5, 3, 5, 5, 28]

theorem pushL_eq : Model.tablesRust.map (fun t => t.flushes.push.length) = pushL := by decide +kernel

theorem pullL_eq : Model.tablesRust.map (fun t => t.flushes.pull.length) = pullL := by decide +kernel

theorem cc_eq : Model.countColumnsRust.map List.length = countN := by decide +kernel

theorem tables_len : Model.tablesRust.length = 6 := by decide +kernel

theorem pre_zero (l : List Nat) : pre l 0 = 0 := by simp [pre]

theorem pre_succ (l : List Nat) (k : Nat) : pre l (k + 1) = pre l k + l.getD k 0 := by
  unfold pre
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k => simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ, ih k]; omega

/-- **The lengths stay within `56`**: each vector's length after table `k` and before it with table `k`'s count. -/
theorem pre_le : ∀ k, k < 6 → pre pushL (k + 1) ≤ 51 ∧ pre pullL (k + 1) ≤ 51 ∧ pre countN (k + 1) ≤ 45 := by
  decide

/-- The prefix after `push`'s `extend_trusted` of table `k`. -/
def pA (k : Nat) : Nat := outerB k + (rsvK k + pushC.getD k 0)

/-- The prefix after `pull`'s `extend_trusted` of table `k`. -/
def pB (k : Nat) : Nat := pA k + (rsvK k + pullC.getD k 0)

/-- The prefix after `count`'s `reserve` of table `k`. -/
def pC (k : Nat) : Nat := pB k + rsvK k

theorem outerB_succ (k : Nat) : outerB (k + 1) = outerB k + tabK k := by
  simp [outerB, List.range_succ]

/-- **A table's pass closes its prefix**: `count`'s `reserve` and the table's count columns. -/
theorem pC_add (k : Nat) : pC k + countN.getD k 0 * cntCol = outerB (k + 1) := by
  rw [outerB_succ]; unfold pC pB pA tabK
  generalize outerB k = a; generalize rsvK k = r; generalize countN.getD k 0 * cntCol = c
  omega

theorem pA_le (k : Nat) : outerB k + (rsvK k + pushC.getD k 0) ≤ outerB (k + 1) := by
  rw [← pC_add]; unfold pC pB pA; omega

theorem pB_le (k : Nat) : pA k + (rsvK k + pullC.getD k 0) ≤ outerB (k + 1) := by
  rw [← pC_add]; unfold pC pB; omega

theorem pC_le (k : Nat) : pB k + rsvK k ≤ outerB (k + 1) := by
  rw [← pC_add]; unfold pC; omega

/-- **The `j`-th count column fits**: `pC k + (j + 1) cntCol` within table `k`'s pass. -/
theorem col_le {k j : Nat} (hj : j < countN.getD k 0) : pC k + j * cntCol + cntCol ≤ outerB (k + 1) := by
  rw [← pC_add]
  have : (j + 1) * cntCol ≤ countN.getD k 0 * cntCol := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at this
  omega

theorem outerB_mono {k k' : Nat} (h : k ≤ k') : outerB k ≤ outerB k' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [outerB_succ]; omega

/-- **A callee's `Fits`** from `NEXT ≤ N + a`, its charge `b` with `a + b ≤ T`, and `N + T` within the heap. -/
theorem fitsX {n N a b T H : Nat} (hn : n ≤ N + a) (hb : a + b ≤ T) (hT : N + T ≤ H) : n + b ≤ H := by omega

/-- `NEXT` after a callee charging at most `b`. -/
theorem nextX {n' n N a b c : Nat} (h' : n' ≤ n + c) (hc : c ≤ b) (hn : n ≤ N + a) : n' ≤ N + (a + b) := by omega

/-! ## The heap's state across the outer loop -/

/-- **The heap at a pass's point**: `NEXT` at most `N`, `push`'s, `pull`'s and `count`'s capacities at most `cP`,
    `cQ`, `cC`, their lengths at most `lP`, `lQ`, `lC`. -/
def XS (env : Env) (top : Word) (N cP cQ cC lP lQ lC : Nat) (M : MachineState) : Prop :=
  (env.next M).toNat ≤ N ∧ (vecCap M (hP top)).toNat ≤ cP ∧ (vecCap M (hQ top)).toNat ≤ cQ ∧
    (vecCap M (hC top)).toNat ≤ cC ∧ (vecLen M (hP top)).toNat ≤ lP ∧ (vecLen M (hQ top)).toNat ≤ lQ ∧
    (vecLen M (hC top)).toNat ≤ lC

variable {env : Env}

theorem XS.mono {top : Word} {N cP cQ cC lP lQ lC N' cP' cQ' cC' lP' lQ' lC' : Nat} {M : MachineState}
    (h : XS env top N cP cQ cC lP lQ lC M) (h1 : N ≤ N') (h2 : cP ≤ cP') (h3 : cQ ≤ cQ') (h4 : cC ≤ cC')
    (h5 : lP ≤ lP') (h6 : lQ ≤ lQ') (h7 : lC ≤ lC') : XS env top N' cP' cQ' cC' lP' lQ' lC' M := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- `XS` read from a memory with the same `NEXT` and the same three headers' capacities and lengths. -/
theorem XS.congr {top : Word} {N cP cQ cC lP lQ lC : Nat} {M M' : MachineState}
    (h : XS env top N cP cQ cC lP lQ lC M) (hn : env.next M' = env.next M)
    (gP : M'.getMem (hP top) = M.getMem (hP top)) (gQ : M'.getMem (hQ top) = M.getMem (hQ top))
    (gC : M'.getMem (hC top) = M.getMem (hC top))
    (lP' : M'.getMem (hP top + 16#64) = M.getMem (hP top + 16#64))
    (lQ' : M'.getMem (hQ top + 16#64) = M.getMem (hQ top + 16#64))
    (lC' : M'.getMem (hC top + 16#64) = M.getMem (hC top + 16#64)) : XS env top N cP cQ cC lP lQ lC M' := by
  unfold XS at h ⊢
  simp only [vecCap_eq, vecLen_eq] at h ⊢
  rw [hn, gP, gQ, gC, lP', lQ', lC']
  exact h

/-- **`XS` across a store into the frame** above `sp + 0xa0`: the three headers lie below it. -/
theorem XS.slot {top : Word} {N cP cQ cC lP lQ lC : Nat} {M : MachineState}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) {c v : Word}
    (hc1 : 18446744073709551232 ≤ c.toNat) (hc2 : c.toNat ≤ 18446744073709551504)
    (h : XS env top N cP cQ cC lP lQ lC M) : XS env top N cP cQ cC lP lQ lC (M.setMem (top + c) v) := by
  have := c.isLt
  have hlay := env.layout
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  have g : ∀ d : Word, 18446744073709551072 ≤ d.toNat → d.toNat < 18446744073709551216 →
      (M.setMem (top + c) v).getMem (top + d) = M.getMem (top + d) ∧
      (M.setMem (top + c) v).getMem (top + d + 16#64) = M.getMem (top + d + 16#64) := fun d h1 h2 => by
    have := d.isLt
    have ed : (top + d).toNat = top.toNat - (2 ^ 64 - d.toNat) := by rw [BitVec.toNat_add]; omega
    exact ⟨get_ne (by rw [e, ed]; omega), get_ne (by rw [e, toNat_add_ofNat (by omega), ed]; omega)⟩
  exact h.congr (next_slot hlim (by omega)) (g _ (by decide) (by decide)).1 (g _ (by decide) (by decide)).1
    (g _ (by decide) (by decide)).1 (g _ (by decide) (by decide)).2 (g _ (by decide) (by decide)).2
    (g _ (by decide) (by decide)).2

/-! ## The tables' values -/

/-- **The tables' `Flushes` the Model's** at `tables`' return `MT`, the tables' buffer `B`. -/
def TMod (env : Env) (MT : MachineState) (B : Word) : Prop :=
  ∀ i, i < 6 → FlushesIn env MT (B + BitVec.ofNat 64 (80 * i + 24)) (Model.tablesRust.getD i default).flushes

/-- A `Vec<Form>` held at `MT` below `NEXT` there, read at a memory agreeing below it: `srcB` is its `vfCost`. -/
theorem src_one {MT M : MachineState} {a s : Word} {fs : List Form} (h : HeldIn env MT a s fs)
    (hK : Kb (env.next MT).toNat MT M) (hs : s.toNat + 24 ≤ (env.next MT).toNat) :
    ExtendTrustedBParts.srcB M s = vfCost fs := by
  obtain ⟨lo, hi, hc, hhi, -, -⟩ := h
  have hk : KeepsIn MT M lo hi := fun b _ h2 => hK b (by omega)
  have hc' : CoordsIn lo hi M s fs := coordsIn_move hc (fun j hj => hK _ (by
    rw [toNat_add_ofNat (by omega)]; omega)) hk
  obtain ⟨q, cap, hv, -⟩ := hc'
  refine CloneFormsBudB.srcB_eq (lo := lo) (hi := hi) ?_ ?_
  · rw [hv.ptr_eq]; exact hv.elems
  · rw [hv.len_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hv.len_le; have := hv.cap_lt; omega)

/-- **The clones of a `Vec<Vec<Form>>`'s elements** held at `MT`, its header and buffer below `NEXT` there, read at a
    memory agreeing below it: `srcsB` is the sum of their `vfCost`s. -/
theorem srcs_budget {MT M : MachineState} {a s : Word} {vs : List (List Form)}
    (hl : (vecLen MT s).toNat = vs.length)
    (h : ∀ i (hi : i < vs.length), HeldIn env MT a (vecPtr MT s + BitVec.ofNat 64 (24 * i)) vs[i])
    (hbuf : vs.length = 0 ∨ (vecPtr MT s).toNat + 24 * vs.length ≤ (env.next MT).toNat)
    (hs : s.toNat + 24 ≤ (env.next MT).toNat) (hK : Kb (env.next MT).toNat MT M) :
    ExtendTrustedBParts.srcsB M (vecPtr M s) (vecLen M s).toNat = (vs.map vfCost).sum := by
  have ep : vecPtr M s = vecPtr MT s := by
    rw [vecPtr_eq, vecPtr_eq]; exact hK _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have el : vecLen M s = vecLen MT s := by
    rw [vecLen_eq, vecLen_eq]; exact hK _ (by rw [toNat_add_ofNat (by omega)]; omega)
  rw [ep, el, hl]
  unfold ExtendTrustedBParts.srcsB
  refine CloneFormsBudB.sum_range_eq rfl fun i hi => src_one (h i hi) hK ?_
  rcases hbuf with h0 | hb
  · omega
  · have : 24 * (i + 1) ≤ 24 * vs.length := Nat.mul_le_mul_left 24 hi
    rw [toNat_add_ofNat (by omega)]; omega

theorem push_sum (k : Nat) :
    ((Model.tablesRust.getD k default).flushes.push.map vfCost).sum = pushC.getD k 0 := by
  rw [← pushC_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Model.tablesRust[k]? <;> rfl

theorem pull_sum (k : Nat) :
    ((Model.tablesRust.getD k default).flushes.pull.map vfCost).sum = pullC.getD k 0 := by
  rw [← pullC_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Model.tablesRust[k]? <;> rfl

theorem push_len (k : Nat) : (Model.tablesRust.getD k default).flushes.push.length = pushL.getD k 0 := by
  rw [← pushL_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Model.tablesRust[k]? <;> rfl

theorem pull_len (k : Nat) : (Model.tablesRust.getD k default).flushes.pull.length = pullL.getD k 0 := by
  rw [← pullL_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Model.tablesRust[k]? <;> rfl

/-- **A table's `push` or `pull` coordinates at `extend_trusted`'s call**: frozen at `tables`' return (`TF`), the
    Model's (`TMod`), their clones (`srcsB`, read at `M`) are the table's `pushC` or `pullC`, their count its `pushL`
    or `pullL`. -/
theorem tab_src {MT M : MachineState} {B : Word} {k : Nat} (hk : k < 6) (hTF : TF env MT B M) (hTM : TMod env MT B) :
    (ExtendTrustedBParts.srcsB M (vecPtr M (B + BitVec.ofNat 64 (80 * k + 24)))
        (vecLen M (B + BitVec.ofNat 64 (80 * k + 24))).toNat = pushC.getD k 0 ∧
      (vecLen M (B + BitVec.ofNat 64 (80 * k + 24))).toNat = pushL.getD k 0) ∧
    (ExtendTrustedBParts.srcsB M (vecPtr M (B + BitVec.ofNat 64 (80 * k + 24) + 24#64))
        (vecLen M (B + BitVec.ofNat 64 (80 * k + 24) + 24#64)).toNat = pullC.getD k 0 ∧
      (vecLen M (B + BitVec.ofNat 64 (80 * k + 24) + 24#64)).toNat = pullL.getD k 0) := by
  obtain ⟨hT, hw, -, hBn, -, hK⟩ := hTF
  have hBl := hw.lt
  obtain ⟨-, hF, -⟩ := hT k hk
  obtain ⟨hl1, hl2, hh1, hh2⟩ := hTM k hk
  have hlay := env.layout
  have e0 : (B + BitVec.ofNat 64 (80 * k + 24)).toNat = B.toNat + 80 * k + 24 := toNat_add_ofNat (by omega)
  have e1 : (B + BitVec.ofNat 64 (80 * k + 24) + 24#64).toNat = B.toNat + 80 * k + 48 := by
    rw [toNat_add_ofNat (by omega), e0]
  have rdK : ∀ x : Word, x.toNat + 24 ≤ (env.next MT).toNat → M.getMem x = MT.getMem x ∧
      M.getMem (x + 16#64) = MT.getMem (x + 16#64) := fun x hx =>
    ⟨hK x (by omega), hK _ (by rw [toNat_add_ofNat (by omega)]; omega)⟩
  have hbuf : ∀ {s : Word}, Runtime.VecReprT.VecT env MT s 24 → (vecLen MT s).toNat = 0 ∨
      (vecPtr MT s).toNat + 24 * (vecLen MT s).toNat ≤ (env.next MT).toNat := fun hv => by
    rcases (FormReprT.vecT_buf hv).1 with h0 | ⟨-, h, -⟩
    · exact .inl (by rw [h0])
    · unfold Env.Live at h; exact .inr (by rw [Nat.mul_comm]; exact h)
  have lenK : ∀ {s : Word}, s.toNat + 24 ≤ (env.next MT).toNat → vecLen M s = vecLen MT s := fun hs => by
    rw [vecLen_eq, vecLen_eq]; exact (rdK _ hs).2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← push_sum]
    exact srcs_budget hl1 hh1 (by rw [← hl1]; exact hbuf hF.1) (by omega) hK
  · rw [lenK (by omega), hl1, push_len]
  · rw [← pull_sum]
    exact srcs_budget hl2 hh2 (by rw [← hl2]; exact hbuf hF.2.1) (by omega) hK
  · rw [lenK (by omega), hl2, pull_len]

/-- **`count_columns`' slice for table `k`** has `countN[k]` columns. -/
theorem cc_len (k : Nat) : (Model.countColumnsRust.getD k []).length = countN.getD k 0 := by
  rw [← cc_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Model.countColumnsRust[k]? <;> rfl

/-- **`col`'s `Form` costs as `col(0, 0)`'s** to clone: one term, one column. -/
theorem col_cost (c e : Nat) : vfCost [Model.colRust c e] = vfCost [Form.col 0 0] := by
  simp [vfCost, formCost, Model.colRust, Form.col]

/-! ## The charges at the outer loop's calls -/

theorem rsv_arith {c l n C : Nat} (hc : c ≤ C) (hl : l + n ≤ 56) :
    (2 * c + l + n + 8) * 48 + 7 ≤ (2 * C + 56 + 56 + 8) * 48 + 7 := by
  have h : 2 * c + l + n + 8 ≤ 2 * C + 56 + 56 + 8 := by omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_right 48 h) 7

/-- **`extend_trusted`'s budget at table `k`**: `reserve`'s charge at most `rsvK k`, the sources' clones `S`. -/
theorem et_le {regs : Reg → Word} {m : MachineState} {k S : Nat}
    (hc : (vecCap m (regs .x10)).toNat ≤ capB k)
    (hl : (vecLen m (regs .x10)).toNat + ExtendTrustedT.cnt regs m ≤ 56)
    (hs : ExtendTrustedBParts.srcsB m (m.getMem (regs .x11)) (ExtendTrustedT.cnt regs m) = S) :
    ExtendTrustedBParts.etBudget regs m ≤ rsvK k + S := by
  unfold ExtendTrustedBParts.etBudget ExtendTrustedBParts.rsvE
  rw [hs]
  exact Nat.add_le_add_right (rsv_arith hc hl) S

/-- **`reserve`'s budget on `count` at table `k`**: at most `rsvK k`. -/
theorem rs_le {regs : Reg → Word} {m : MachineState} {k : Nat} (hc : (vecCap m (regs .x10)).toNat ≤ capB k)
    (hl : (vecLen m (regs .x10)).toNat + (regs .x11).toNat ≤ 56) :
    Runtime.ReserveB.reserveBudget 48 regs m ≤ rsvK k := by
  unfold Runtime.ReserveB.reserveBudget
  exact rsv_arith hc hl

/-! ## The invariants -/

/-- **The outer loop's head with no abort** before table `k`: `OIn`, the tables' values (`TMod`), the heap at the
    prefix `outerB k`, the capacities at most `capB k`, the lengths the Model's prefix sums. -/
def OInB (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (N1 k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x19 = hp ∧ R .x20 = regs .x13 ∧ k < hl.toNat ∧ SF env top ret regs m MT B hc hp hl M ∧
    (env.next m).toNat ≤ (env.next MT).toNat ∧ TMod env MT B ∧
    XS env top (N1 + outerB k) (capB k) (capB k) (capB k) (pre pushL k) (pre pullL k) (pre countN k) M

/-- **After `push`'s `extend_trusted`** of table `k` (label 242): `S484`, `TMod`, the heap at `pA k`, `push` past
    table `k`. -/
def S484B (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (N1 k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (∃ MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x9 = hp ∧ R .x20 = regs .x13 ∧ R .x22 = B + BitVec.ofNat 64 (80 * k) ∧ k < hl.toNat ∧
    SF env top ret regs m MT B hc hp hl M ∧ (env.next m).toNat ≤ (env.next MT).toNat ∧ TMod env MT B ∧
    XS env top (N1 + pA k) (capB (k + 1)) (capB k) (capB k) (pre pushL (k + 1)) (pre pullL k) (pre countN k) M) ∧
    R .x8 = top + 18446744073709551488#64 ∧ R .x18 = top + 18446744073709551400#64

/-- **After `pull`'s `extend_trusted`** of table `k` (label 257): `TB`, `TMod`, the heap at `pB k`, `push` and
    `pull` past table `k`. -/
def TBB (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (N1 k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x9 = hp ∧ R .x20 = regs .x13 ∧ R .x22 = B + BitVec.ofNat 64 (80 * k) ∧ k < hl.toNat ∧
    SF env top ret regs m MT B hc hp hl M ∧ (env.next m).toNat ≤ (env.next MT).toNat ∧ TMod env MT B ∧
    XS env top (N1 + pB k) (capB (k + 1)) (capB (k + 1)) (capB k) (pre pushL (k + 1)) (pre pullL (k + 1))
      (pre countN k) M

/-- **The inner loop's head with no abort** (label 272) for table `k`'s `n = countN[k]` count columns, `j` done:
    `II`, `TMod`, the heap at `pC k + j cntCol`, every capacity at most `capB (k + 1)`, `count`'s length word `L0`
    at most `count`'s prefix before table `k`. -/
def IIB (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (N1 k n j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ MT B hc hp hl cols L0, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x9 = hp ∧ R .x20 = regs .x13 ∧ R .x22 = B + BitVec.ofNat 64 (80 * k) ∧ k < hl.toNat ∧
    (env.next m).toNat ≤ (env.next MT).toNat ∧ SFc env top ret regs m MT B hc hp hl (L0 + j) M ∧
    (vecLen M (hC top)).toNat = L0 ∧ L0 + n ≤ (vecCap M (hC top)).toNat ∧ j < n ∧
    R .x18 = BitVec.ofNat 64 (L0 + j) ∧ R .x8 = vecPtr M (hC top) + BitVec.ofNat 64 (48 * (L0 + j)) ∧
    R .x24 = BitVec.ofNat 64 (n - j) ∧ R .x23 = cols + BitVec.ofNat 64 (8 * j) ∧
    (∀ i, i < n → inWindow (cols + BitVec.ofNat 64 (8 * i)) 8 = true ∧
      (cols + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0) ∧
    TMod env MT B ∧ n = countN.getD k 0 ∧
    XS env top (N1 + (pC k + j * cntCol)) (capB (k + 1)) (capB (k + 1)) (capB (k + 1)) (pre pushL (k + 1))
      (pre pullL (k + 1)) (pre countN k) M

/-- **At label 208 with no abort** after table `k`'s blocks: `P208`, `TMod`, the heap at `outerB (k + 1)`, every
    capacity at most `capB (k + 1)`, `count`'s `nC` blocks at most its prefix after table `k`. -/
def P208B (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (N1 k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ MT B hc hp hl nC, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x9 = hp ∧ R .x20 = regs .x13 ∧ k < hl.toNat ∧ (env.next m).toNat ≤ (env.next MT).toNat ∧
    R .x18 = BitVec.ofNat 64 nC ∧ (vecLen M (hC top)).toNat ≤ nC ∧ nC ≤ (vecCap M (hC top)).toNat ∧
    SFc env top ret regs m MT B hc hp hl nC M ∧ TMod env MT B ∧ nC ≤ pre countN (k + 1) ∧
    XS env top (N1 + outerB (k + 1)) (capB (k + 1)) (capB (k + 1)) (capB (k + 1)) (pre pushL (k + 1))
      (pre pullL (k + 1)) (pre countN (k + 1)) M

/-- **After the outer loop with no abort** (label 315): `MS`, `TMod`, the heap at `outerB 6`. -/
def MSB (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (N1 : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x19 = hp ∧ SF env top ret regs m MT B hc hp hl M ∧
    TMod env MT B ∧ (env.next M).toNat ≤ N1 + outerB 6

theorem OInB.oIn {top ret : Word} {regs : Reg → Word} {m : MachineState} {N1 k : Nat} {R : Reg → Word}
    {M : MachineState} (h : OInB env top ret regs m N1 k R M) : OIn env top ret regs m k R M := by
  obtain ⟨MT, B, hc, hp, hl, r2, r27, r21, r19, r20, hk, hS, hn, -, -⟩ := h
  exact ⟨MT, B, hc, hp, hl, r2, r27, r21, r19, r20, hk, hS, hn⟩

theorem MSB.mS {top ret : Word} {regs : Reg → Word} {m : MachineState} {N1 : Nat} {R : Reg → Word}
    {M : MachineState} (h : MSB env top ret regs m N1 R M) : MS env top ret regs m R M := by
  obtain ⟨MT, B, hc, hp, hl, r2, r19, hS, -, -⟩ := h
  exact ⟨MT, B, hc, hp, hl, r2, r19, hS⟩

/-- **The outer loop's statement with no abort**: from `OInB 0` at its head (pc 424) to the continuation at its exit
    (pc 630) with `MSB`, the heap at entry `N1` with room for `outerB 6`. -/
def OuterTnB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (need : Nat) : Prop :=
  ∀ (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) (N1 : Nat),
    env.stackLimit.toNat + need ≤ top.toNat → Windows env top m → top.toNat % 16 = 0 → PreT env regs m →
    N1 + outerB 6 ≤ env.heapEnd.toNat →
    (∀ R M, MSB env top ret regs m N1 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, OInB env top ret regs m N1 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩

end Rv64mc.Proof.Layout.BuildLayoutInvB

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutInvB.srcs_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutInvB.srcs_budget
