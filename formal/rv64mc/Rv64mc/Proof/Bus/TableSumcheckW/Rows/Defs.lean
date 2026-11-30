/-
  Rv64mc.Proof.Bus.TableSumcheckW.Rows.Defs

  What `rows` in `table_sumcheck`'s functional proof carries beside `TableSumcheckT`'s invariants (instructions 203
  to 312 and 473 to 481): the mirror's rest of the run at the pair `j` (`rowsFrom`), the transcript at its state
  (`TrF`), the claim (`ClaimF`), and the heap's values (`HeapW`): the point and the weights before the rows' buffer,
  the rows so far, each row's vectors empty or past the rows' buffer (`RowsS`), so that a row's push keeps them.

  The transcript is rebuilt after a step from its own `360` bytes and the entry's proof (`trF_re`, through `anchor`:
  every word below the entry's `NEXT` and the proof's header are kept by a memory `BaseM` reaches). The heap's values
  are kept by a memory agreeing below `NEXT` but on the rows' buffer's unfilled part (`HeapW.keep`).

  ## Main definitions

  * `SepAt`, `RowsS`, `HeapW`, `RowsW`, `PassW`

  ## Main results

  * `claim_saved`, `anchor`, `trF_re`, `lens`, `height_at`, `opcode_at`, `width_lt`, `width_pos`, `ns_length`,
    `evec_keep`, `HeapW.keep`, `HeapW.push`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.FDefs
import Rv64mc.Proof.Bus.TableSumcheckT.RL
import Rv64mc.Proof.Runtime.EBufW
import Rv64mc.Proof.Transcript.SumcheckW.Calls

namespace Rv64mc.Proof.Bus.TableSumcheckW.Rows

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx BaseM tr out_ge keep_low RowsOk push6 push6_ne push6_get
  push6_next)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Spec.Bus

variable {env : Env}

/-- The claim's two words, as the frame's saved words. -/
theorem claim_saved {top : Word} {M : MachineState} {c : E} :
    ClaimF top M c ↔
      Saved top [18446744073709551288#64, 18446744073709551280#64] [(Model.limbs c).1, (Model.limbs c).2] M := by
  simp only [ClaimF, Saved, and_true]

/-- The entry's transcript address is `tr`. -/
theorem transcript_eq {regs : Reg → Word} {m : MachineState} {top : Word} (hx2 : regs .x2 = top) :
    TableSumcheck.transcript regs m = tr m top := by
  simp only [TableSumcheck.transcript, TableSumcheck.arg, hx2]

/-- **The entry's heap and proof kept** by a memory `BaseM` reaches. -/
theorem anchor {a : Arg} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hA : PreA env a regs m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : BaseM env ret top regs m M) :
    HeapKept env m M ∧ Keeps m M (proofAddr m (tr m top)) Layouts.Proof.byteSize := by
  have hlay := env.layout
  have hf := hB.1.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hf.1 hf.2.1
  have hh : HeapKept env m M := HeapKept.of_frame hf hnx fun b hb => by have := out_ge hC hlim hx2 hb; omega
  refine ⟨hh, ?_⟩
  obtain ⟨⟨hP, hq, hA2, -, -⟩, -⟩ := hA
  have hT := hP.2.2.2.2.2.2.2.2.2.2.2.1
  rw [transcript_eq hx2] at hq hA2 hT
  rw [hx2] at hq
  have hap := hT.proof_apart
  have hTt := hC.hT
  have := hC.lts hlim
  rcases hq with hq | hq
  · exact hh.keeps hq
  · refine Env.Frame.keeps_above hf hlim hq fun b hb hout => ?_
    unfold Apart at hA2 hap
    unfold InRange at hb
    unfold proofAddr at hA2 hb
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize, Layouts.ResultTableEvaluations.byteSize]
      at hA2 hap hb
    unfold TableSumcheckT.Out at hout
    rw [hx2] at hout
    rcases hout with ho | ho | ho
    · unfold InRange at ho; omega
    · unfold InRange at ho; simp only [Layouts.Sponge.byteSize] at ho; omega
    · rw [ho, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at hb
      simp only [Layouts.Transcript.stream_offset] at hb
      omega

/-- **The transcript at `tc` rebuilt in `M`** from its `360` bytes in `M1` and the entry's proof: `M` with
    `BaseM`. -/
theorem trF_re {a : Arg} {ret top : Word} {regs : Reg → Word} {m M M1 : MachineState} {tc : Model.TState}
    (hA : PreA env a regs m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hB : BaseM env ret top regs m M) (hT : TrF env a top m M1 tc)
    (hk : Keeps M1 M (tr m top) Layouts.Transcript.byteSize) : TrF env a top m M tc := by
  obtain ⟨hh, hq⟩ := anchor hA hC hx2 hlim hB
  have hT0 := hA.1.1.2.2.2.2.2.2.2.2.2.2.2.1
  rw [transcript_eq hx2] at hT0
  have := hC.lts hlim
  refine ⟨hT.1.reproof (by simp only [Layouts.Transcript.byteSize]; omega) hk ?_, hT.2⟩
  have e : M.getMem (tr m top + BitVec.ofNat 64 Layouts.Transcript.proof) = proofAddr m (tr m top) := hB.2.2
  rw [e, hT.2]
  exact hT0.proof.keep hh hq

/-- A frame step keeps the transcript: its `360` bytes lie at or above `top + 32`. -/
theorem keeps_tr {top : Word} {regs : Reg → Word} {m M X : MachineState} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hk : ∀ b : Word, top.toNat + 32 ≤ b.toNat → b.toNat < 0xc0000000 → X.getMem b = M.getMem b) :
    Keeps M X (tr m top) Layouts.Transcript.byteSize := fun b hb => by
  have := hC.hT
  have := hC.lts hlim
  unfold InRange at hb
  simp only [Layouts.Transcript.byteSize] at hb
  exact hk b (by omega) (by omega)

/-! ### The arguments read from the entry's memory -/

/-- The tables' and the heights' counts. -/
theorem lens {a : Arg} {regs : Reg → Word} {m : MachineState} (hA : PreA env a regs m) :
    (regs .x12).toNat = a.tables.length ∧ (regs .x14).toNat = a.heights.length := by
  obtain ⟨⟨⟨⟨h12, -⟩, l1, ⟨h14, -⟩, l2, -⟩, -⟩, -⟩ := hA
  have := (env.next m).isLt
  unfold Env.Live at l1 l2
  simp only [Layouts.Table.byteSize] at l1
  rw [h12, h14, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **The height `k`** read from a memory `BaseM` reaches, below the entry's `NEXT`. -/
theorem height_at {a : Arg} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hA : PreA env a regs m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : BaseM env ret top regs m M) {k : Nat} (hk : k < a.heights.length) {b : Word}
    (hb : b.toNat = (regs .x13).toNat + 8 * k) : (M.getMem b).toNat = a.heights.getD k 0 := by
  obtain ⟨⟨⟨-, -, ⟨-, hw⟩, l2, -⟩, -⟩, hbd⟩ := hA
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  have := (env.next m).isLt
  unfold Env.Live at l2
  have e : b = regs .x13 + BitVec.ofNat 64 (8 * k) :=
    BitVec.eq_of_toNat_eq (by rw [hb, toNat_add_ofNat (by omega)])
  rw [keep_low hC hx2 hB hnx hlim (by rw [hb]; omega), e]
  have h1 := hw.2 k (by simpa using hk)
  simp only [List.getElem_map] at h1
  rw [h1, BitVec.toNat_ofNat, List.getD_eq_getElem _ _ hk]
  exact Nat.mod_eq_of_lt (hbd.1 _ (List.getElem_mem hk))

/-- **The table `k`'s opcode** read from a memory `BaseM` reaches, below the entry's `NEXT`. -/
theorem opcode_at {a : Arg} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hA : PreA env a regs m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : BaseM env ret top regs m M) {k : Nat} (hk : k < a.tables.length) {b : Word}
    (hb : b.toNat = (regs .x11).toNat + 80 * k + 72) :
    (M.getMem b).toNat = (a.tables.getD k default).opcode := by
  obtain ⟨⟨⟨⟨-, hw⟩, l1, -⟩, -⟩, -⟩ := hA
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  have := (env.next m).isLt
  unfold Env.Live at l1
  simp only [Layouts.Table.byteSize] at l1
  have hk80 : 80 * k + 80 ≤ 80 * a.tables.length := by omega
  have e : b = regs .x11 + BitVec.ofNat 64 (Layouts.Table.byteSize * k) + BitVec.ofNat 64 Layouts.Table.opcode :=
    BitVec.eq_of_toNat_eq (by
      simp only [Layouts.Table.byteSize, Layouts.Table.opcode]
      rw [hb, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)])
  rw [keep_low hC hx2 hB hnx hlim (by rw [hb]; omega), e]
  obtain ⟨h1, h2, -⟩ := hw k hk
  rw [h1, BitVec.toNat_ofNat, List.getD_eq_getElem _ _ hk]
  exact Nat.mod_eq_of_lt h2

/-- A width below `2^64`. -/
theorem width_lt {t : Model.TableRust} (h : t.opcode < 6) : (BitVec.ofNat 64 t.width).toNat = t.width := by
  rw [Model.TableRust.width]
  obtain ⟨o, ho⟩ : ∃ o, t.opcode = o := ⟨_, rfl⟩
  rw [ho] at h ⊢
  interval_cases o <;> rfl

/-- Every width is positive. -/
theorem width_pos {t : Model.TableRust} (h : t.opcode < 6) : 1 ≤ t.width := by
  rw [Model.TableRust.width]
  obtain ⟨o, ho⟩ : ∃ o, t.opcode = o := ⟨_, rfl⟩
  rw [ho] at h ⊢
  interval_cases o <;> decide

/-- `next_scalars(n)` returns `n` scalars. -/
theorem ns_length : ∀ (n : ℕ) {t t' : Model.TState} {xs : List E},
    (Model.TM.nextScalars n).run t = some (xs, t') → xs.length = n
  | 0, t, t', xs, h => by
    simp only [Model.TM.nextScalars, StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, t, t', xs, h => by
    simp only [Model.TM.nextScalars, StateT.run, bind, StateT.bind] at h
    cases h1 : Model.TM.nextScalar t with
    | none => rw [h1] at h; cases h
    | some r =>
      rw [h1] at h
      cases h2 : Model.TM.nextScalars n r.2 with
      | none => simp only [Option.bind, h2] at h; cases h
      | some s =>
        simp only [Option.bind, h2, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, ns_length n (t := r.2) h2]

/-! ### The heap's values -/

/-- **A row's vector at `p`**: empty, or its buffer past the rows' buffer of `L` rows at `RP`. -/
def SepAt (M : MachineState) (RP L p : Word) : Prop :=
  (vecLen M p).toNat = 0 ∨ RP.toNat + 48 * L.toNat ≤ (vecPtr M p).toNat

/-- The first `k` rows' vectors `SepAt`. -/
def RowsS (M : MachineState) (RP L : Word) (k : Nat) : Prop :=
  ∀ j, j < k → SepAt M RP L (RP + BitVec.ofNat 64 (48 * j)) ∧ SepAt M RP L (RP + BitVec.ofNat 64 (48 * j) + 24#64)

/-- **The heap's values**: the point `pt` at `P` (`N` of them), the weights `ws` at `W` (`L`), both before the rows'
    buffer at `RP`; the rows `rs` there (`RowsF`), their vectors `RowsS`. -/
def HeapW (env : Env) (M : MachineState) (P N W L RP : Word) (pt ws : List E) (rs : List (List E × List E)) : Prop :=
  SliceArgs EListAt M P N (pt.map Model.limbs) ∧ SliceArgs EListAt M W L (ws.map Model.limbs) ∧
    RowsF env M RP rs ∧ RowsS M RP L rs.length ∧ (N.toNat = 0 ∨ P.toNat + 16 * N.toNat ≤ RP.toNat) ∧
    W.toNat + 16 * L.toNat ≤ RP.toNat

/-- **A live `Vec<E>` kept** by a memory agreeing on its header and its buffer, `NEXT` no lower. -/
theorem evec_keep {M X : MachineState} {p : Word} {xs : List E} (h : EVecAt env M p xs)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hp : p.toNat + 24 < 2 ^ 64)
    (hk : ∀ b, InRange p 24 b → X.getMem b = M.getMem b)
    (hb : ∀ b, InRange (vecPtr M p) (16 * xs.length) b → X.getMem b = M.getMem b) : EVecAt env X p xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  have e := hv.ptr_eq
  refine ⟨ptr, cap, hv.keep hp hk fun he => he.keep fun b h' => hb b ?_, ?_⟩
  · rw [e]; simpa [Layouts.E.byteSize] using h'
  · unfold Env.Live at hl ⊢; omega

/-- An empty-or-past vector's buffer avoids the unfilled rows `[RP + 48 k, RP + 48 L)` and lies below `NEXT`. -/
theorem sep_buf {M : MachineState} {RP L p : Word} {xs : List E} (hs : SepAt M RP L p) (h : EVecAt env M p xs)
    {b : Word} (hb : InRange (vecPtr M p) (16 * xs.length) b) :
    RP.toNat + 48 * L.toNat ≤ b.toNat ∧ b.toNat < (env.next M).toNat := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  have e1 := hv.ptr_eq
  have e2 := hv.len_eq
  have hlt := hv.elems.1
  unfold InRange at hb
  unfold Env.Live at hl
  simp only [Layouts.E.byteSize, List.length_map] at hl hlt
  rcases hs with h0 | h0
  · rw [e2, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by omega)] at h0
    omega
  · rw [e1] at h0 hb; omega

theorem evals_iff {M : MachineState} {p : Word} {r : List E × List E} :
    EvaluationsAt env M p r ↔ EVecAt env M p r.1 ∧ EVecAt env M (p + 24#64) r.2 := by
  simp only [EvaluationsAt, Layouts.VecEVecE.f0, Layouts.VecEVecE.f1, BitVec.add_zero]

/-- **The heap's values kept** by a memory agreeing below `NEXT` but on the unfilled rows, `NEXT` no lower. -/
theorem HeapW.keep {M X : MachineState} {P N W L RP : Word} {pt ws : List E} {rs : List (List E × List E)}
    {m : MachineState} (h : HeapW env M P N W L RP pt ws rs) (hRo : RowsOk env m M RP L rs.length)
    (hL0 : L.toNat ≠ 0) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat →
      (b.toNat < RP.toNat + 48 * rs.length ∨ RP.toNat + 48 * L.toNat ≤ b.toNat) → X.getMem b = M.getMem b) :
    HeapW env X P N W L RP pt ws rs := by
  obtain ⟨⟨hN, hPe⟩, ⟨hL, hWe⟩, hR, hS, hP, hW⟩ := h
  obtain ⟨h1, -, hkL, -⟩ := hRo
  rcases h1 with h0 | ⟨hw, -, -, hR1⟩
  · exact absurd h0 hL0
  have hlt := hw.lt
  have hPl := hPe.1
  have hWl := hWe.1
  simp only [Layouts.E.byteSize, List.length_map] at hPl hWl
  refine ⟨⟨hN, hPe.keep fun b hb => ?_⟩, ⟨hL, hWe.keep fun b hb => ?_⟩, fun j hj => ?_, fun j hj => ?_, hP,
    hW⟩
  · unfold InRange at hb
    simp only [Layouts.E.byteSize, List.length_map] at hb
    have : pt.length = N.toNat := by rw [hN, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by omega)]
    exact hk b (by omega) (.inl (by omega))
  · unfold InRange at hb
    simp only [Layouts.E.byteSize, List.length_map] at hb
    have : ws.length = L.toNat := by rw [hL, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by omega)]
    exact hk b (by omega) (.inl (by omega))
  · have ej : (RP + BitVec.ofNat 64 (48 * j)).toNat = RP.toNat + 48 * j := toNat_add_ofNat (by omega)
    obtain ⟨s1, s2⟩ := hS j hj
    have hRj : EvaluationsAt env M (RP + BitVec.ofNat 64 (48 * j)) rs[j] := hR j hj
    obtain ⟨v1, v2⟩ := evals_iff.1 hRj
    show EvaluationsAt env X (RP + BitVec.ofNat 64 (48 * j)) rs[j]
    have e24 : (RP + BitVec.ofNat 64 (48 * j) + 24#64).toNat = RP.toNat + 48 * j + 24 := by
      rw [toNat_add_ofNat (by omega), ej]
    refine evals_iff.2 ⟨evec_keep v1 hn (by omega) (fun b hb => hk b (by unfold InRange at hb; omega)
      (.inl (by unfold InRange at hb; omega))) fun b hb => ?_, evec_keep v2 hn (by omega)
      (fun b hb => hk b (by unfold InRange at hb; omega) (.inl (by unfold InRange at hb; omega))) fun b hb => ?_⟩
    · have := sep_buf s1 v1 hb; exact hk b this.2 (.inr this.1)
    · have := sep_buf s2 v2 hb; exact hk b this.2 (.inr this.1)
  · have ej : (RP + BitVec.ofNat 64 (48 * j)).toNat = RP.toNat + 48 * j := toNat_add_ofNat (by omega)
    have e24 : (RP + BitVec.ofNat 64 (48 * j) + 24#64).toNat = RP.toNat + 48 * j + 24 := by
      rw [toNat_add_ofNat (by omega), ej]
    have rd : ∀ (p : Word) (o : Nat), p.toNat = RP.toNat + 48 * j + o → o ≤ 24 →
        vecLen X p = vecLen M p ∧ vecPtr X p = vecPtr M p := fun p o hp ho => by
      unfold vecLen vecPtr
      simp only [Layouts.Vec.len, Layouts.Vec.ptr]
      exact ⟨hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (.inl (by rw [toNat_add_ofNat (by omega)]; omega)),
        hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (.inl (by rw [toNat_add_ofNat (by omega)]; omega))⟩
    obtain ⟨s1, s2⟩ := hS j hj
    obtain ⟨a1, b1⟩ := rd _ 0 ej (by omega)
    obtain ⟨a2, b2⟩ := rd _ 24 e24 (le_refl _)
    unfold SepAt at s1 s2 ⊢
    rw [a1, b1, a2, b2]
    exact ⟨s1, s2⟩

/-- **A row pushed** (`push6` at row `k = rs.length`): its point the copy at `Qp` of the point's first `hn` (header
    `w0, Qp, w2`, both `hn`), its values the vector `xs` at the slot `s` (header copied), give the heap's values with
    the row `(pt.take hn, xs)` appended. -/
theorem HeapW.push {X : MachineState} {P N W L RP Qp s a w0 w2 ptr : Word} {pt ws xs : List E}
    {rs : List (List E × List E)} {m : MachineState} {hn cap : Nat} (h : HeapW env X P N W L RP pt ws rs)
    (hRo : RowsOk env m X RP L rs.length) (hkL : rs.length < L.toNat)
    (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) (ha : a.toNat = RP.toNat + 48 * rs.length)
    (hw0 : w0.toNat = hn) (hw2 : w2.toNat = hn) (hnp : hn ≤ pt.length) (h63 : 16 * hn < 2 ^ 63)
    (hq : EListAt X Qp ((pt.take hn).map Model.limbs)) (hql : Qp.toNat + 16 * hn ≤ (env.next X).toNat)
    (hqs : hn = 0 ∨ RP.toNat + 48 * L.toNat ≤ Qp.toNat)
    (hv : VecAt EListAt X s ptr cap (xs.map Model.limbs)) (hvl : ptr.toNat + 16 * cap ≤ (env.next X).toNat)
    (hvs : xs.length = 0 ∨ RP.toNat + 48 * L.toNat ≤ ptr.toNat) :
    HeapW env (push6 X a w0 Qp w2 (X.getMem s) (X.getMem (s + 8#64)) (X.getMem (s + 16#64))) P N W L RP pt ws
      (rs ++ [(pt.take hn, xs)]) := by
  have hR1 := hRo.1
  rcases hR1 with h0 | ⟨hw, -, -, hR⟩
  · omega
  have hlt := hw.lt
  have ha48 : a.toNat + 48 < 2 ^ 64 := by omega
  have hY := push6_next (env := env) (X := X) (w0 := w0) (w1 := Qp) (w2 := w2) (w3 := X.getMem s)
    (w4 := X.getMem (s + 8#64)) (w5 := X.getMem (s + 16#64)) ha48 (by omega) hnx
  have hkp : ∀ b : Word, b.toNat < (env.next X).toNat →
      (b.toNat < RP.toNat + 48 * rs.length ∨ RP.toNat + 48 * L.toNat ≤ b.toNat) →
      (push6 X a w0 Qp w2 (X.getMem s) (X.getMem (s + 8#64)) (X.getMem (s + 16#64))).getMem b = X.getMem b :=
    fun b _ hb => push6_ne ha48 (by omega)
  obtain ⟨hP, hW, hRF, hS, hsP, hsW⟩ := h.keep hRo (by omega) (by rw [hY]) hkp
  obtain ⟨g0, g8, g16, g24, g32, g40⟩ := push6_get (X := X) (w0 := w0) (w1 := Qp) (w2 := w2) (w3 := X.getMem s)
    (w4 := X.getMem (s + 8#64)) (w5 := X.getMem (s + 16#64)) ha48
  generalize push6 X a w0 Qp w2 (X.getMem s) (X.getMem (s + 8#64)) (X.getMem (s + 16#64)) = Y at *
  have ea : a = RP + BitVec.ofNat 64 (48 * rs.length) :=
    BitVec.eq_of_toNat_eq (by rw [ha, toNat_add_ofNat (by omega)])
  have a32 : a + 24#64 + 8#64 = a + 32#64 := by rw [BitVec.add_assoc]; rfl
  have a40 : a + 24#64 + 16#64 = a + 40#64 := by rw [BitVec.add_assoc]; rfl
  have hlen : (pt.take hn).length = hn := by rw [List.length_take]; omega
  have hxl := hv.len_le
  have hxs := hv.elems.1
  simp only [Layouts.E.byteSize, List.length_map] at hxl hxs
  have e0 : w0 = BitVec.ofNat 64 hn := BitVec.eq_of_toNat_eq (by rw [hw0, BitVec.toNat_ofNat]; omega)
  have e2 : w2 = BitVec.ofNat 64 hn := BitVec.eq_of_toNat_eq (by rw [hw2, BitVec.toNat_ofNat]; omega)
  have v1 : EVecAt env Y a (pt.take hn) := by
    refine ⟨Qp, hn, ⟨by rw [Runtime.VecHdrT.vecPtr_eq, g8], by rw [Runtime.VecHdrT.vecCap_eq, g0, e0],
      by rw [Runtime.VecHdrT.vecLen_eq, g16, e2, List.length_map, hlen], by rw [List.length_map, hlen],
      by omega, hq.keep fun b hb => ?_⟩, ?_⟩
    · unfold InRange at hb
      simp only [Layouts.E.byteSize, List.length_map, hlen] at hb
      exact hkp b (by omega) (.inr (by rcases hqs with h0 | h0 <;> omega))
    · unfold Env.Live; rw [hY, List.length_map, hlen]; exact hql
  have v2 : EVecAt env Y (a + 24#64) xs := by
    refine ⟨ptr, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, hv.elems.keep fun b hb => ?_⟩, ?_⟩
    · rw [Runtime.VecHdrT.vecPtr_eq, a32, g32, ← Runtime.VecHdrT.vecPtr_eq]; exact hv.ptr_eq
    · rw [Runtime.VecHdrT.vecCap_eq, g24, ← Runtime.VecHdrT.vecCap_eq]; exact hv.cap_eq
    · rw [Runtime.VecHdrT.vecLen_eq, a40, g40, ← Runtime.VecHdrT.vecLen_eq]; exact hv.len_eq
    · unfold InRange at hb
      simp only [Layouts.E.byteSize, List.length_map] at hb
      exact hkp b (by omega) (.inr (by rcases hvs with h0 | h0 <;> omega))
    · unfold Env.Live; rw [hY, List.length_map]
      simp only [Layouts.E.byteSize]
      have : 16 * xs.length ≤ 16 * cap := Nat.mul_le_mul_left _ hxl
      omega
  refine ⟨hP, hW, fun j hj => ?_, fun j hj => ?_, hsP, hsW⟩
  · simp only [List.length_append, List.length_singleton] at hj
    show EvaluationsAt env Y (RP + BitVec.ofNat 64 (48 * j)) (rs ++ [(pt.take hn, xs)])[j]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [List.getElem_append_left hj]; exact hRF j hj
    · subst hj
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
      rw [← ea]
      exact evals_iff.2 ⟨v1, v2⟩
  · simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact hS j hj
    · subst hj
      rw [← ea]
      refine ⟨?_, ?_⟩ <;> unfold SepAt
      · rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, g16, g8, hw2]
        exact hqs.imp id id
      · rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, a32, a40, g32, g40,
          ← Runtime.VecHdrT.vecLen_eq, ← Runtime.VecHdrT.vecPtr_eq, hv.len_eq, hv.ptr_eq, BitVec.toNat_ofNat,
          List.length_map, Nat.mod_eq_of_lt (by omega)]
        exact hvs

/-! ### The carried invariants -/

/-- **The rows' loop at the pair `j`**: the rest of the run from there (`rowsFrom`), the transcript at `tc`, the claim,
    the heap's values with the `j` rows `rs`. -/
def RowsW (env : Env) (a : Arg) (top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (j : Nat)
    (M : MachineState) : Prop :=
  ∃ pt claim tc rs,
    a.G = (rowsFrom a.tables a.forms a.cps a.fps (wts a pt) claim pt ((a.tables.zip a.heights).drop j) rs).run tc ∧
    TrF env a top m M tc ∧ ClaimF top M claim ∧ rs.length = j ∧
    HeapW env M P N W (regs .x12) RP pt (wts a pt) rs

/-- **A pass at the pair `k`, the height `hw` read and the point's first `hw` copied to `Qp`**: as `RowsW`, `hw` the
    height `k`, at most the point's length. -/
def PassW (env : Env) (a : Arg) (top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP Qp hw : Word)
    (k : Nat) (M : MachineState) : Prop :=
  ∃ pt claim tc rs,
    a.G = (rowsFrom a.tables a.forms a.cps a.fps (wts a pt) claim pt ((a.tables.zip a.heights).drop k) rs).run tc ∧
    TrF env a top m M tc ∧ ClaimF top M claim ∧ rs.length = k ∧
    HeapW env M P N W (regs .x12) RP pt (wts a pt) rs ∧
    hw.toNat = a.heights.getD k 0 ∧ hw.toNat ≤ pt.length ∧ EListAt M Qp ((pt.take hw.toNat).map Model.limbs)

end Rv64mc.Proof.Bus.TableSumcheckW.Rows
