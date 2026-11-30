/-
  Rv64mc.Proof.WalkB.S4XA

  What `walk`'s part `S4X` (template labels 252 to 285) needs at `table_sumcheck`'s (54) call besides its run: the
  call's arguments (`TsPreX`: `WalkT.TsPreH`, `NEXT` no higher than before `dot`, the heap holding `cS4`, no ground
  challenge waiting, the stream `Placed`, `n_constraints` the Model's, the `Layout` a Model layout with `S4X`'s shape
  facts, `H5B`) and the no-abort precondition they give (`preB_of`, `TableSumcheckB.PreB`):

  * `Shape` (`shape_of`): the tables (`tablesRust`, six, opcode `k` at the `k`-th, `tabOps_of`) and the heights (six,
    each `l.tableLogHeights[k]`, at most the push layout's depth, the equality point's length, `hts_of`) lie below
    `NEXT`; the zipped tables' `n_constraints` sum to the Model's (`ncSum_eq`); the forms are `FormsQ`'s; the bus point
    `Placed`. Every word is read in the memory before `dot`, which neither `dot` nor the four stack stores change below
    `NEXT` (`WalkT.Agree`).
  * `Fits tsBudget`: the equality point below `64` (`BusSideOk.depth`), six tables, three form powers, so `cS4_ok`.

  The heap words `S4X` reads are copied from `WalkT.S4Defs`'s private helpers (`pw_buf`, `lay_words`, `buf_win`) and
  `WalkB.S3`'s (`streamPlaced_keepA`).

  ## Main definitions

  * `TsPreX`, `TsPostX`

  ## Main results

  * `ofNat_addS4`, `pw_bufX`, `streamPlaced_keepX`, `st4_next`, `tabLen_of`, `hts_of`, `opN_eq`, `ncSum_eq`,
    `shape_of`, `preT_of`, `tsBudget_le`, `preB_of`
-/

import Rv64mc.Proof.WalkB.DefsX
import Rv64mc.Proof.WalkB.S3
import Rv64mc.Proof.WalkB.S6
import Rv64mc.Proof.WalkT.S4s

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr BaseM LayS Agree B4 H5 I252 I285 X192)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Layout.FormReprT (vecT_buf)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## Copies of private helpers -/

/-- Two `ofNat` words added. -/
theorem ofNat_addS4 (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod])

private theorem pw_wordsX {top : Word} (M : MachineState) :
    vecPtr M (top + 18446744073709551296#64) = M.getMem (top + 18446744073709551304#64) ∧
      vecLen M (top + 18446744073709551296#64) = M.getMem (top + 18446744073709551312#64) := by
  simp only [vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len, BitVec.add_assoc]
  exact ⟨rfl, rfl⟩

/-- The powers' buffer when `n ≤ len` and `len = n + 3` (`WalkT.S4Defs.pw_buf`). -/
theorem pw_bufX {top n : Word} {M : MachineState} (hp : VecT env M (top + 18446744073709551296#64) 16)
    (hlen : M.getMem (top + 18446744073709551312#64) = n + 3#64)
    (hc : n ≤ M.getMem (top + 18446744073709551312#64)) :
    0x10000000 ≤ (M.getMem (top + 18446744073709551304#64)).toNat ∧
      (M.getMem (top + 18446744073709551304#64)).toNat + 16 * (n.toNat + 3) ≤ (env.next M).toNat ∧
      (M.getMem (top + 18446744073709551304#64)).toNat % 8 = 0 ∧
      (M.getMem (top + 18446744073709551304#64) + n <<< 4).toNat =
        (M.getMem (top + 18446744073709551304#64)).toNat + 16 * n.toNat ∧
      (M.getMem (top + 18446744073709551312#64) - n).toNat = 3 := by
  have hb := (vecT_buf hp).1
  rw [(pw_wordsX M).1, (pw_wordsX M).2] at hb
  have hc' := BitVec.le_def.1 hc
  have e : (M.getMem (top + 18446744073709551312#64)).toNat = n.toNat + 3 := by
    rw [hlen, BitVec.toNat_add] at hc' ⊢
    simp only [BitVec.toNat_ofNat] at hc' ⊢
    omega
  have hnl := (env.next M).isLt
  rcases hb with hb | ⟨h1, h2, h3⟩
  · omega
  unfold Env.Live at h2
  rw [e] at h2
  have hs : (n <<< 4).toNat = n.toNat * 16 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨h1, by omega, h3, ?_, by rw [BitVec.toNat_sub_of_le hc, e]; omega⟩
  rw [BitVec.toNat_add, hs, Nat.mod_eq_of_lt (by omega)]; omega

private theorem lay_wordsX {top : Word} (M : MachineState) :
    vecPtr M (top + 18446744073709550864#64) = M.getMem (top + 18446744073709550872#64) ∧
      vecLen M (top + 18446744073709550864#64) = M.getMem (top + 18446744073709550880#64) ∧
      vecPtr M (top + 18446744073709550864#64 + 120#64) = M.getMem (top + 18446744073709550992#64) ∧
      vecLen M (top + 18446744073709550864#64 + 120#64) = M.getMem (top + 18446744073709551000#64) := by
  simp only [vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem buf_winX {c q : Word} {s : Nat} {M : MachineState} (h : BufT env M c q s)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    c = 0#64 ∨ InWin env q (s * c.toNat) ∧ q.toNat % 8 = 0 := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact .inl (BitVec.eq_of_toNat_eq (by simpa using h))
  · unfold Env.Live at h2
    exact .inr ⟨.inl ⟨h1, by rw [Nat.mul_comm]; omega⟩, h3⟩

/-- `StreamPlaced` kept by an agreeing memory keeping the proof's address (`WalkB.S3`'s). -/
theorem streamPlaced_keepX {ret top : Word} {regs : Reg → Word} {m M X : MachineState}
    (hS : StreamPlaced env M (tr top)) (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hA : Agree env top M X) (h328 : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64)) :
    StreamPlaced env X (tr top) := by
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  unfold StreamPlaced at hS ⊢
  rw [h328, hB.2.2.2]
  rw [hB.2.2.2] at hS
  rw [hA.word hpO (o := 16) (by decide), hA.word hpO (o := 8) (by decide)]
  rcases hS with h | h
  · exact .inl h
  · right; unfold Placed at h ⊢; have := hA.next; omega

/-! ## The words `S4X` reads -/

/-- **The four stack arguments' stores keep `NEXT`.** -/
theorem st4_next {top : Word} {m2 : MachineState} {v0 v1 v2 v3 : Word}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    env.next ((((m2.setMem (top + 18446744073709550352#64) v0).setMem (top + 18446744073709550360#64) v1).setMem
      (top + 18446744073709550368#64) v2).setMem (top + 18446744073709550376#64) v3) = env.next m2 := by
  have hlay := env.layout
  have h4 : ∀ c : Word, 2 ^ 64 - 1264 ≤ c.toNat → env.nextAddr ≠ top + c := fun c hc => by
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
      have := c.isLt; rw [BitVec.toNat_add]; omega
    exact Tactic.ne_of_toNat (by omega)
  unfold Env.next
  rw [MachineState.getMem_setMem_ne (h4 _ (by decide)), MachineState.getMem_setMem_ne (h4 _ (by decide)),
    MachineState.getMem_setMem_ne (h4 _ (by decide)), MachineState.getMem_setMem_ne (h4 _ (by decide))]

/-- **The tables' count word** (`sp + 0x210`) of a Model `Layout` at `sp + 0x200`: six. -/
theorem tabLen_of {top : Word} {M : MachineState} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M (lay top) l bc) (hOk : LayoutOkI l) :
    (M.getMem (top + 18446744073709550880#64)).toNat = 6 := by
  obtain ⟨ptr, cap, hV, -⟩ := hB.bus.tables
  have h : M.getMem (top + 18446744073709550880#64) = BitVec.ofNat 64 l.tables.length := by
    have := hV.len_eq
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.add_assoc] at this
    exact this
  have htl : Model.tablesRust.length = 6 := by decide +kernel
  rw [h, hOk.ok.tables, htl]
  rfl

/-- **The heights' words** of a Model `Layout` at `sp + 0x200`: six (`sp + 0x288`), below `NEXT`, the `k`-th
    `l.tableLogHeights[k]`, at most the push layout's depth, which is below `64`. -/
theorem hts_of {top : Word} {M : MachineState} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M (lay top) l bc) (hOk : LayoutOkI l) :
    (M.getMem (top + 18446744073709551000#64)).toNat = 6 ∧
      (M.getMem (top + 18446744073709550992#64)).toNat + 48 ≤ (env.next M).toNat ∧ pDepth l < 64 ∧
      ∀ k, k < 6 → M.getMem (M.getMem (top + 18446744073709550992#64) + BitVec.ofNat 64 (8 * k)) =
        BitVec.ofNat 64 (l.tableLogHeights.getD k 0) ∧ l.tableLogHeights.getD k 0 ≤ pDepth l := by
  obtain ⟨ptr, cap, hV, hL⟩ := hB.heights
  have hn := hOk.ok.bounds.heights
  have hp : M.getMem (top + 18446744073709550992#64) = ptr := by
    have := hV.ptr_eq
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc, BitVec.add_assoc] at this
    exact this
  have hlw : M.getMem (top + 18446744073709551000#64) = BitVec.ofNat 64 l.tableLogHeights.length := by
    have := hV.len_eq
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.add_assoc] at this
    exact this
  have hd := (Layout.LayoutOkModel.LayoutBounds.busLayoutOk hOk.ok.bounds).push.depth
  rw [hn] at hL hlw
  unfold Env.Live at hL
  rw [hp, hlw]
  refine ⟨rfl, by omega, hd, fun k hk => ?_⟩
  have hk' : k < l.tableLogHeights.length := by omega
  obtain ⟨-, w⟩ := hV.elems
  have e := w k (by rw [List.length_map]; exact hk')
  rw [List.getElem_map] at e
  rw [List.getD_eq_getElem _ _ hk']
  exact ⟨e, hOk.height_le_depth hk'⟩

/-- **The `k`-th table's opcode** at the tables' pointer `a1`: `k`. -/
theorem opN_eq {r : Reg → Word} {M : MachineState} (h : TabOps env (r .x11) M) {k : Nat} (hk : k < 6) :
    Bus.TableSumcheckB.opN r M k = k := by
  show (M.getMem (r .x11 + BitVec.ofNat 64 (80 * k + 72))).toNat = k
  rw [Nat.add_comm (80 * k) 72, h.2 k hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The first `t` tables' `n_constraints`** when the `k`-th table's opcode is `k`. -/
theorem ncSum_eq {r : Reg → Word} {M : MachineState} (h : ∀ k, k < 6 → Bus.TableSumcheckB.opN r M k = k) :
    ∀ t, t ≤ 6 → Bus.TableSumcheckB.ncSum r M t = ncPart t
  | 0, _ => rfl
  | t + 1, ht => by
    simp only [Bus.TableSumcheckB.ncSum, ncPart]
    rw [ncSum_eq h t (by omega), h t (by omega)]
    exact Nat.add_comm _ _

/-- **`table_sumcheck`'s arguments' `Shape`**, at the call's memory `M'`, from the memory `M` before `dot`: `M'`
    agrees with `M` below `NEXT`, the `Layout` at `sp + 0x200` a Model layout, the bus point's length its push depth,
    the forms `FormsQ`, the bus point a `VecOk`. -/
theorem shape_of {top n c c18 : Word} {r : Reg → Word} {M M' : MachineState} {l : Model.LayoutRust}
    {bc : Model.BytecodeRust} (hA : Agree env top M M') (hBL : BuiltLayoutAt env M (lay top) l bc)
    (hOk : LayoutOkI l) (hpd : (M.getMem (top + 18446744073709550488#64)).toNat = pDepth l)
    (hFQ : FormsQ env M (M.getMem (top + 18446744073709550472#64)) (M.getMem (top + 18446744073709550480#64)).toNat)
    (hFL : (M.getMem (top + 18446744073709550480#64)).toNat = 0 ∨ (M.getMem (top + 18446744073709550472#64)).toNat +
      24 * (M.getMem (top + 18446744073709550480#64)).toNat ≤ (env.next M).toNat)
    (hv : Bus.GkrT.VecOk env M c c18 (M.getMem (top + 18446744073709550488#64)))
    (hn : n.toNat = Model.nConstraintsRust.sum)
    (e11 : r .x11 = M.getMem (top + 18446744073709550872#64)) (e12 : r .x12 = M.getMem (top + 18446744073709550880#64))
    (e13 : r .x13 = M.getMem (top + 18446744073709550992#64)) (e14 : r .x14 = M.getMem (top + 18446744073709551000#64))
    (e15 : r .x15 = M.getMem (top + 18446744073709550472#64)) (e16 : r .x16 = M.getMem (top + 18446744073709550480#64))
    (e28 : r .x28 = n) (e30 : (r .x30).toNat = 3) (e31 : r .x31 = c18)
    (e0 : M'.getMem (r .x2) = M.getMem (top + 18446744073709550488#64)) :
    Bus.TableSumcheckB.Shape env r M' := by
  have hN := (env.next M).isLt
  have hnn := hA.next
  have t6 := tabLen_of hBL hOk
  obtain ⟨h6, hH, -, hHk⟩ := hts_of hBL hOk
  have hTO := tabOps_of hBL hOk
  have hTO' : TabOps env (r .x11) M' := by rw [e11]; exact hTO.keep hA
  have hop : ∀ k, k < 6 → Bus.TableSumcheckB.opN r M' k = k := fun k hk => opN_eq hTO' hk
  have x12 : (r .x12).toNat = 6 := by rw [e12]; exact t6
  have x14 : (r .x14).toNat = 6 := by rw [e14]; exact h6
  have x16 : (r .x16).toNat = 6 := by rw [e16]; exact hFQ.1
  have hz : Bus.TableSumcheckB.zN r = 6 := by
    show min (min (r .x12).toNat (r .x14).toNat) (r .x16).toNat = 6
    rw [x12, x14, x16]; rfl
  have heq : Bus.TableSumcheckB.eqN r M' = pDepth l := by
    show (M'.getMem (r .x2)).toNat = _
    rw [e0, hpd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · right
    show (r .x11).toNat + 80 * (r .x12).toNat ≤ _
    rw [x12, e11]; have := hTO.1; omega
  · right
    show (r .x13).toNat + 8 * (r .x14).toNat ≤ _
    rw [x14, e13]; omega
  · show (r .x14).toNat ≤ (r .x12).toNat
    omega
  · intro k hk
    have hk6 : k < 6 := by have : k < (r .x14).toNat := hk; omega
    rw [heq]
    show (M'.getMem (r .x13 + BitVec.ofNat 64 (8 * k))).toNat ≤ _
    obtain ⟨e1, e2⟩ := hHk k hk6
    have hd : l.tableLogHeights.getD k 0 < 2 ^ 64 := by have := (hts_of hBL hOk).2.2.1; omega
    rw [e13, hA.below _ (by rw [toNat_add_ofNat (by omega)]; omega), e1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hd]
    exact e2
  · intro k hk
    have hk6 : k < 6 := by have : k < (r .x14).toNat := hk; omega
    rw [hop k hk6]; exact hk6
  · rw [hz]
    show Bus.TableSumcheckB.ncSum r M' 6 ≤ (r .x28).toNat
    rw [ncSum_eq hop 6 le_rfl, ncPart_six, e28, hn]
  · intro k hk
    rw [hz] at hk
    obtain ⟨fs, hfs, h3, hi⟩ := hFQ.2 k hk
    refine ⟨fs, ?_, by rw [h3]; exact e30.symm, ?_⟩
    · rw [e15]
      refine formsAt_keepH ⟨hA.next, hA.below⟩ hfs ?_
      rcases hFL with h0 | hL
      · rw [hFQ.1] at h0; omega
      · unfold Env.Live
        rw [hFQ.1] at hL
        rw [toNat_add_ofNat (by omega)]
        simp only [Layouts.Vec.byteSize]
        omega
    · rw [hop k hk]; exact hi
  · show (M'.getMem (r .x2)).toNat = 0 ∨ Placed env M' (r .x31) (16 * (M'.getMem (r .x2)).toNat)
    rw [e0, e31]
    obtain ⟨vb, vl, -⟩ := hv
    rcases vb with h0 | ⟨-, hL, -⟩
    · left; omega
    · right; left
      unfold Env.Live at hL
      have := Nat.mul_le_mul_left 16 vl
      omega

/-! ## The call's arguments -/

/-- `table_sumcheck`'s arguments at its call (label 284) with no abort, sealed, in terms of the memory `M` before
    `dot`: `WalkT.TsPreH`, `NEXT` no higher than at `M`, the heap holding `cS4` at `M`, no ground challenge waiting,
    the stream `Placed`, `n` the Model's `n_constraints`, the `Layout` a Model layout with `I252B`'s shape facts, and
    `H5B` of the column claims (capacity `c23`, pointer `sp + 0x90`). -/
@[irreducible] def TsPreX (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) (c18 c23 n : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  WalkT.TsPreH env ret top regs m M c18 c23 n r M' ∧ (env.next M').toNat ≤ (env.next M).toNat ∧
    (env.next M).toNat + cS4 ≤ env.heapEnd.toNat ∧ Ground M (tr top) false ∧ StreamPlaced env M (tr top) ∧
    n.toNat = Model.nConstraintsRust.sum ∧
    LayM env M (lay top) (fun l => OodW top M l ∧
      ClaimsFit (M.getMem (top + 18446744073709550496#64)) (lay top)
        (M.getMem (top + 18446744073709550464#64)).toNat 4 M ∧
      (M.getMem (top + 18446744073709550488#64)).toNat = pDepth l ∧
      FormsQ env M (M.getMem (top + 18446744073709550472#64)) (M.getMem (top + 18446744073709550480#64)).toNat) ∧
    H5B env top M c23 (M.getMem (top + 18446744073709550496#64))

/-- After `table_sumcheck` with no abort, sealed: `WalkT.TsPostH`, the stream `Placed`, `NEXT` within `cS4` of `M`'s,
    `I285B`'s `LayM` (unless `Err`, no ground challenge waiting and the rows `RowsW`), `H5B` of the column claims. -/
@[irreducible] def TsPostX (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) (c23 : Word)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  WalkT.TsPostH env ret top regs m c23 r M' r' m' ∧ StreamPlaced env m' (tr top) ∧
    (env.next m').toNat ≤ (env.next M).toNat + cS4 ∧
    LayM env m' (lay top) (fun l => OodW top m' l ∧
      ClaimsFit (m'.getMem (top + 18446744073709550496#64)) (lay top)
        (m'.getMem (top + 18446744073709550464#64)).toNat 4 m' ∧
      (m'.getMem (slot top) ≠ 18446744073709551615#64 →
        Ground m' (tr top) false ∧ RowsW env m' (vecPtr m' (slot top)) (vecLen m' (slot top)).toNat l)) ∧
    H5B env top m' c23 (m'.getMem (top + 18446744073709550496#64))

/-- **`table_sumcheck`'s total precondition** (`WalkT.ts_sealed`'s first half). -/
theorem preT_of {ret top : Word} {regs : Reg → Word} {m M : MachineState} {c18 c23 n : Word} {r : Reg → Word}
    {M' : MachineState} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hcp : WalkT.TsPre env ret top regs m M c18 c23 n r M') : Bus.TableSumcheckT.PreT env r M' := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr' : (tr top).toNat = top.toNat - 1112 := by tn
  have et : sp top + 24#64 = top + 18446744073709550376#64 := by simp only [sp, BitVec.add_assoc]; rfl
  obtain ⟨hB4', kw⟩ := WalkT.ts_mid hC hlim hcp
  unfold WalkT.TsPre at hcp
  obtain ⟨e2, e10, e11, e12, e13, e14, e15, e16, e17, e28, e29, e30, e31, hc, e0, e24, hf0, -, -, -, hB4⟩ := hcp
  obtain ⟨hB, -, ⟨⟨lm, hLW⟩, -⟩, -, -, ⟨c, hv⟩, hp, hlen⟩ := hB4
  obtain ⟨hB', -, -, h3', -⟩ := hB4'
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
  have hn' := hf0.1
  have etr : Bus.TableSumcheckT.tr M' (sp top) = tr top := by unfold Bus.TableSumcheckT.tr; rw [et, e24]
  obtain ⟨p1, p2, p3, ea, e3⟩ := pw_bufX hp hlen hc
  obtain ⟨⟨hTv, -, -, -⟩, hLog⟩ := And.intro hLW.1 hLW.2.2.2.2.2.1
  have lw := lay_wordsX (top := top) M
  have bT := buf_winX (vecT_buf hTv).1 hnM
  have bL := buf_winX (vecT_buf hLog.1).1 hnM
  rw [lw.1, lw.2.1] at bT
  rw [lw.2.2.1, lw.2.2.2] at bL
  have hP1 := hC.pO.1
  simp only [Layouts.Proof.byteSize] at hP1
  have hnl := (env.next M').isLt
  unfold Bus.TableSumcheckT.PreT
  rw [e2]
  refine ⟨by rw [e10]; exact .inr ⟨by omega, by omega⟩, by rw [e10, es]; omega, by rw [e10, es, hsp]; omega,
    by rw [etr]; exact hB'.2.1, by rw [etr]; exact hB'.2.2.1, by rw [etr, etr', hsp]; omega,
    by rw [etr, e10]; unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Transcript.byteSize]
       rw [es, etr']; omega,
    by rw [etr, hB'.2.2.2, e10]; unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Proof.byteSize]
       rw [es]; rcases hP1 with h | h <;> omega,
    by rw [e11, e12]; exact bT, by rw [e13, e14]; exact bL, ?_, ?_, ?_, ?_⟩
  · rw [e15, e16, ← kw _ (by tn), ← kw _ (by tn)]; exact h3'.2.2.2.1
  · rw [e17, e28]; exact ⟨⟨.inl (by omega), by omega⟩, .inr ⟨.inl ⟨p1, by omega⟩, p3⟩⟩
  · rw [e29, e30, e3]; unfold Bus.TableSumcheckT.ESl; rw [ea]
    exact ⟨⟨.inl (by omega), by omega⟩, .inr ⟨.inl ⟨by omega, by omega⟩, by omega⟩⟩
  · rw [e0, e31]
    obtain ⟨vb, vl, -⟩ := hv
    rcases buf_winX vb hnM with h | ⟨h1, h2⟩
    · left; rw [h] at vl; exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat] at vl ⊢; omega)
    · right; refine ⟨?_, h2⟩
      rcases h1 with h1 | h1
      · exact .inl ⟨h1.1, by have := Nat.mul_le_mul_left 16 vl; omega⟩
      · exact .inr ⟨h1.1, by have := Nat.mul_le_mul_left 16 vl; omega⟩

/-- **The budget at the call**: `tsBudget` at most `cS4` (an equality point below `64`, six tables, three form
    powers). -/
theorem tsBudget_le {ret top : Word} {regs : Reg → Word} {m M : MachineState} {c18 c23 n : Word} {r : Reg → Word}
    {M' : MachineState} (hcp : TsPreX env ret top regs m M c18 c23 n r M') :
    Bus.TableSumcheckB.tsBudget r M' ≤ cS4 := by
  unfold TsPreX at hcp
  obtain ⟨hT, -, -, -, -, -, ⟨l, bc, hBL, hOk, -, -, -, hpd, -⟩, -⟩ := hcp
  unfold WalkT.TsPreH WalkT.TsPre at hT
  obtain ⟨⟨e2, -, -, e12, -, -, -, -, -, -, -, e30, -, hc, e0, -, -, -, -, -, hB4⟩, -⟩ := hT
  obtain ⟨-, -, -, -, -, -, hp, hlen⟩ := hB4
  obtain ⟨-, -, -, -, e3⟩ := pw_bufX hp hlen hc
  have hd := (hts_of hBL hOk).2.2.1
  have t6 := tabLen_of hBL hOk
  unfold Bus.TableSumcheckB.tsBudget
  have ee : Bus.TableSumcheckB.eqN r M' = pDepth l := by
    show (M'.getMem (r .x2)).toNat = _
    rw [e2, e0, hpd]
  have et : Bus.TableSumcheckB.nT r = 6 := by show (r .x12).toNat = 6; rw [e12]; exact t6
  have ef : Bus.TableSumcheckB.nF r = 3 := by show (r .x30).toNat = 3; rw [e30]; exact e3
  rw [ee, et, ef]
  exact cS4_ok hd

/-- **`table_sumcheck`'s no-abort precondition at its call**, from `TsPreX`. -/
theorem preB_of {ret top : Word} {regs : Reg → Word} {m M : MachineState} {c18 c23 n : Word} {r : Reg → Word}
    {M' : MachineState} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hcp : TsPreX env ret top regs m M c18 c23 n r M') :
    Bus.TableSumcheckB.PreB env r M' := by
  have hbud := tsBudget_le hcp
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have et : sp top + 24#64 = top + 18446744073709550376#64 := by simp only [sp, BitVec.add_assoc]; rfl
  unfold TsPreX at hcp
  obtain ⟨hTH, hnx, hfit, hG, hS, hn, ⟨l, bc, hBL, hOk, -, -, -, hpd, hFQ⟩, -⟩ := hcp
  unfold WalkT.TsPreH at hTH
  obtain ⟨hT, -⟩ := hTH
  have hPT := preT_of hC hlim htop hal hT
  obtain ⟨-, kw⟩ := WalkT.ts_mid hC hlim hT
  unfold WalkT.TsPre at hT
  obtain ⟨e2, -, e11, e12, e13, e14, e15, e16, -, e28, -, e30, e31, hc, e0, e24, hf0, -, -, -, hB4⟩ := hT
  obtain ⟨hB, -, -, hW3, -, ⟨c, hv⟩, hp, hlen⟩ := hB4
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hA : Agree env top M M' := WalkT.Agree.of_frame hf0 (by omega) (by omega) hnM fun a ha => by
    unfold InRange at ha; omega
  obtain ⟨-, -, -, -, e3⟩ := pw_bufX hp hlen hc
  have hFL := hW3.2.2.2.1.1
  have hFL' : (M.getMem (top + 18446744073709550480#64)).toNat = 0 ∨ (M.getMem (top + 18446744073709550472#64)).toNat
      + 24 * (M.getMem (top + 18446744073709550480#64)).toNat ≤ (env.next M).toNat :=
    hFL.imp id fun h => h.2.2
  have etr : Bus.TableSumcheckT.tr M' (r .x2) = tr top := by unfold Bus.TableSumcheckT.tr; rw [e2, et, e24]
  refine ⟨hPT, shape_of hA hBL hOk hpd hFQ hFL' hv hn e11 e12 e13 e14 e15 e16 e28 (by rw [e30]; exact e3) e31
    (by rw [e2]; exact e0), ?_, ?_, ?_⟩
  · rw [etr]
    show M'.getMem (tr top) = 0#64
    rw [kw _ (by tn)]; exact hG
  · rw [etr]
    have e : (tr top).toNat = top.toNat - 1112 := by tn
    exact streamPlaced_keepX hS hB hC hA (kw _ (by rw [toNat_add_ofNat (by omega)]; omega))
  · unfold Fits
    omega

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.preB_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.preB_of
