/-
  Rv64mc.Proof.Bus.TableSumcheckW.Rows.RBDefs

  What the second half of a pass of `rows`' loop with values (instructions 264 to 301) reads its callee and the
  mirror through: `next_scalars`' total and partial contracts combined and sealed (`NsPreF`, `NsPostF`), its
  precondition at the call from `BaseM` and the transcript at `tc` (`nsPreF_of`), its two outcomes against the slot's
  tag (`ns_err`, `ns_ok`), the mirror's run at the pair `k` when `next_scalars` fails (`err_G`), and the pass's
  values after the row's push (`rowsW_step`).

  ## Main definitions

  * `S270F`, `E473F`, `NsPreF`, `NsPostF`

  ## Main results

  * `ns_sealF`, `nsPreF_of`, `ns_err`, `ns_ok`, `err_G`, `rowsW_step`, `s481_of`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Rows.RA

namespace Rv64mc.Proof.Bus.TableSumcheckW.Rows

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx BaseM tr RowsOk S270 E473 push6 push6_ne push6_next nspre_of slot_apart
  keep_args4)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env}

/-- **Instruction 270 with values**: `S270`, `PassW`, the copy below `NEXT`, the width's word (at `x10`) the
    table `k`'s width, its opcode below `6`. -/
def S270F (env : Env) (a : Arg) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (P N W RP Qp : Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  S270 env L ret top regs m P N W RP Qp k R M ∧ PassW env a top regs m P N W RP Qp (R .x20) k M ∧
    Qp.toNat + 16 * (R .x20).toNat ≤ (env.next M).toNat ∧
    M.getMem (R .x10) = BitVec.ofNat 64 (a.tables.getD k default).width ∧ (a.tables.getD k default).opcode < 6

/-- **Instruction 473 with values** (`next_scalars` returned `Err`): `E473`, the run `none`. -/
def E473F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  E473 env ret top regs m R M ∧ a.G = none

/-- `next_scalars`' combined precondition at the transcript state `t`, sealed. -/
@[irreducible] def NsPreF (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  Transcript.NextScalarsT.PreT env regs m ∧ NextScalars.Pre env t regs m

/-- `next_scalars`' combined postcondition at the transcript state `t`, sealed. -/
@[irreducible] def NsPostF (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Transcript.NextScalarsT.PostT env regs m r' m' ∧ NextScalars.Post env t regs m r' m'

theorem ns_sealF {p : Lprog (Op Reg) Reg} {j n : Nat} (h : Transcript.NextScalarsT.specT env p j n)
    (hp : NextScalars.spec env p j n) (t : Model.TState) :
    HoldsT env p j n (NsPreF env t) (NsPostF env t) (NextScalar.Out Layouts.ResultVecE.byteSize)
      (Stop := AbortStop) := by
  unfold NsPreF NsPostF; exact h.of_holds_out (hp t)

/-- **`next_scalars`' combined precondition at the call**: `sp + 0x90` the result, the transcript `tr m top` at
    `tc`. -/
theorem nsPreF_of {a : Arg} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {tc : Model.TState}
    (hA : PreA env a regs m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hT : TrF env a top m M tc) {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551280#64)
    (h10 : r .x10 = top + 18446744073709551424#64) (h11 : r .x11 = tr m top) : NsPreF env tc r M := by
  unfold NsPreF
  refine ⟨nspre_of hC hB hlim hW h16 h2 h10 h11, ?_⟩
  have e : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  obtain ⟨a1, a2⟩ := slot_apart (a := top + 18446744073709551424#64) (n := 24) hC hB hlim (by omega) (by omega)
  have hq := hA.1.2.1
  rw [transcript_eq hx2, hx2] at hq
  have := hC.hT
  have := hC.lts (by omega)
  unfold NextScalars.Pre NextScalar.SlotArgs
  rw [h2, h10, h11]
  have ep : proofAddr M (tr m top) = proofAddr m (tr m top) := hB.2.2
  refine ⟨hT.1, ⟨by omega, by simp only [Layouts.Transcript.byteSize]; omega⟩,
    ⟨by omega, by simp only [Layouts.ResultVecE.byteSize]; omega⟩, ?_, a1, a2⟩
  unfold ProofSafe at hq ⊢
  rw [ep]
  have := hB.1.1.1
  rcases hq with hq | hq
  · exact .inl (by unfold Env.Live at hq ⊢; omega)
  · exact .inr (by omega)

/-- **`next_scalars` failed**: the slot's tag is `Err`'s niche. -/
theorem ns_err {t : Model.TState} {r r1 : Reg → Word} {M m1 : MachineState}
    (h : NextScalars.Post env t r M r1 m1) (ht : m1.getMem (r .x10) = 18446744073709551615#64) :
    (Model.TM.nextScalars (r .x12).toNat).run t = none := by
  unfold NextScalars.Post at h
  split at h
  · next xs t' _ =>
    obtain ⟨⟨ptr, cap, hv, -⟩, -⟩ := h
    have e := hv.cap_eq
    have hc := hv.cap_lt
    rw [Runtime.VecHdrT.vecCap_eq, ht] at e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
  · next e => exact e

/-- **`next_scalars` returned `Ok`**: the mirror's scalars, fresh at the slot, and the transcript at the next
    state. -/
theorem ns_ok {t : Model.TState} {r r1 : Reg → Word} {M m1 : MachineState} (h : NextScalars.Post env t r M r1 m1)
    (ht : m1.getMem (r .x10) ≠ 18446744073709551615#64) :
    ∃ xs t', (Model.TM.nextScalars (r .x12).toNat).run t = some (xs, t') ∧
      Rv64mc.Spec.Multilinear.FreshVecE env M m1 (r .x10) xs ∧ TranscriptAt env m1 (r .x11) t' := by
  unfold NextScalars.Post at h
  split at h
  · next xs t' e => exact ⟨xs, t', e, h⟩
  · exfalso
    rw [show r .x10 + BitVec.ofNat 64 Layouts.ResultVecE.tagOffset = r .x10 from BitVec.add_zero _] at h
    exact ht h

/-- **The run at the pair `k` when `next_scalars(width)` fails**: none. -/
theorem err_G {a : Arg} {pt : List E} {claim : E} {tc : Model.TState} {rs : List (List E × List E)} {k : Nat}
    (hG : a.G = (rowsFrom a.tables a.forms a.cps a.fps (wts a pt) claim pt ((a.tables.zip a.heights).drop k) rs).run
      tc)
    (hk : k < (a.tables.zip a.heights).length)
    (hn : (Model.TM.nextScalars (a.tables.getD k default).width).run tc = none) : a.G = none := by
  have hk1 : k < a.tables.length := by simp only [List.length_zip] at hk; omega
  rw [hG, rowsFrom_drop (hk := hk), List.getElem_zip, rowOf_run, ← List.getD_eq_getElem _ default hk1, hn]
  rfl

/-- **The rows' run after the last pair**: `afterRows`. -/
theorem s481_of {a : Arg} {top : Word} {regs : Reg → Word} {m M : MachineState} {P N W RP : Word} {n : Nat}
    (h : RowsW env a top regs m P N W RP n M) (hz : (a.tables.zip a.heights).length = n) :
    ∃ pt claim tc rs,
      a.G = (afterRows a.tables a.forms a.cps a.fps (wts a pt) claim rs).run tc ∧
      TrF env a top m M tc ∧ ClaimF top M claim ∧
      SliceArgs EListAt M W (regs .x12) ((wts a pt).map Model.limbs) ∧ rs.length = n ∧ RowsF env M RP rs := by
  obtain ⟨pt, claim, tc, rs, hG, hT, hCl, hl, hH⟩ := h
  exact ⟨pt, claim, tc, rs, by rw [hG, ← hz, rowsFrom_end], hT, hCl, hH.2.1, hl, hH.2.2.1⟩

/-- **A pass's values after the row's push** (instructions 289 to 296): `next_scalars(width)` returned `xs` at the
    slot `s` with the transcript at `t'`, the row `(point[..h], xs)` pushed at row `k`, the rows' length stored into
    the frame; the run from the pair `k + 1`. -/
theorem rowsW_step {a : Arg} {ret top : Word} {regs : Reg → Word} {m M m1 Y : MachineState} {P N W RP Qp hw : Word}
    {k : Nat} {pt : List E} {claim : E} {tc t' : Model.TState} {rs : List (List E × List E)} {xs : List E}
    {s ptr : Word} {cap : Nat} {a' w0 w2 w3 w4 w5 c v : Word}
    (hA : PreA env a regs m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hG : a.G = (rowsFrom a.tables a.forms a.cps a.fps (wts a pt) claim pt ((a.tables.zip a.heights).drop k) rs).run
      tc)
    (hl : rs.length = k) (hH : HeapW env M P N W (regs .x12) RP pt (wts a pt) rs)
    (hh : hw.toNat = a.heights.getD k 0) (hle : hw.toNat ≤ pt.length)
    (hq : EListAt M Qp ((pt.take hw.toNat).map Model.limbs)) (hql : Qp.toNat + 16 * hw.toNat ≤ (env.next M).toNat)
    (hqs : hw.toNat = 0 ∨ RP.toNat + 48 * (regs .x12).toNat ≤ Qp.toNat)
    (hkz : k < (a.tables.zip a.heights).length) (hop : (a.tables.getD k default).opcode < 6)
    (hns : (Model.TM.nextScalars (a.tables.getD k default).width).run tc = some (xs, t'))
    (hT1 : TranscriptAt env m1 (tr m top) t') (hpf : tc.proof = a.t.proof)
    (hv : VecAt EListAt m1 s ptr cap (xs.map Model.limbs)) (hfr : cap = 0 ∨ env.Fresh M m1 ptr (16 * cap))
    (hcl1 : ClaimF top m1 claim)
    (hkM : ∀ b : Word, b.toNat < (env.next M).toNat → m1.getMem b = M.getMem b)
    (hn1 : (env.next M).toNat ≤ (env.next m1).toNat) (hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat)
    (hRo : RowsOk env m M RP (regs .x12) k) (hRo1 : RowsOk env m m1 RP (regs .x12) k)
    (hkL : k < (regs .x12).toNat) (ha : a'.toNat = RP.toNat + 48 * k) (hw0 : w0.toNat = hw.toNat)
    (hw2 : w2 = hw) (h63 : 16 * hw.toNat < 2 ^ 63) (e3 : w3 = m1.getMem s) (e4 : w4 = m1.getMem (s + 8#64))
    (e5 : w5 = m1.getMem (s + 16#64)) (hYY : push6 m1 a' w0 Qp w2 w3 w4 w5 = Y)
    (hRoY : RowsOk env m Y RP (regs .x12) (k + 1)) (hc1 : top.toNat - 320 ≤ c.toNat) (hc2 : c.toNat < top.toNat)
    (hBY : BaseM env ret top regs m (Y.setMem c v)) :
    RowsW env a top regs m P N W RP (k + 1) (Y.setMem c v) := by
  subst e3 e4 e5 w2 hl
  have hL0 : (regs .x12).toNat ≠ 0 := by omega
  have hlay := env.layout
  have hH1 := hH.keep hRo hL0 hn1 fun b hb _ => hkM b hb
  have hq1 : EListAt m1 Qp ((pt.take hw.toNat).map Model.limbs) := hq.keep fun b hb => hkM b (by
    unfold InRange at hb
    simp only [Layouts.E.byteSize, List.length_map, List.length_take] at hb
    omega)
  have hxl := ns_length _ hns
  have hw1 := width_pos hop
  have hcap := hv.len_le
  simp only [List.length_map] at hcap
  obtain h0 | hfr := hfr
  · omega
  obtain ⟨hRo1a, -, -, -⟩ := hRo
  rcases hRo1a with h0 | ⟨-, -, -, hRM⟩
  · exact absurd h0 hL0
  have hY := HeapW.push (X := m1) hH1 hRo1 hkL hnx1 ha hw0 rfl hle h63 hq1 (by omega) hqs hv hfr.2 (.inr (by
    unfold Env.Fresh at hfr; omega))
  have hYn := push6_next (env := env) (X := m1) (w0 := w0) (w1 := Qp) (w2 := hw) (w3 := m1.getMem s)
    (w4 := m1.getMem (s + 8#64)) (w5 := m1.getMem (s + 16#64)) (a := a') (by omega) (by omega) hnx1
  rw [hYY] at hY hYn
  have := congrArg BitVec.toNat hYn
  have hcN : (env.next Y).toNat < c.toNat := by omega
  have hYc : env.next (Y.setMem c v) = env.next Y :=
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have hY' := hY.keep (by simpa using hRoY) hL0 (by rw [hYc]) fun b hb _ =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have hkY : ∀ b : Word, top.toNat - 336 ≤ b.toNat → (Y.setMem c v).getMem b = m1.getMem b ∨ b = c := by
    intro b hb
    by_cases hbc : b = c
    · exact .inr hbc
    · left
      rw [MachineState.getMem_setMem_ne hbc, ← hYY]
      exact push6_ne (by omega) (.inr (by omega))
  have hk1 : rs.length < a.tables.length := by simp only [List.length_zip] at hkz; omega
  have hk2 : rs.length < a.heights.length := by simp only [List.length_zip] at hkz; omega
  refine ⟨pt, claim, t', rs ++ [(pt.take hw.toNat, xs)], ?_, ?_, ?_, by simp, hY'⟩
  · rw [hG, rowsFrom_drop (hk := hkz), List.getElem_zip, rowOf_run, ← List.getD_eq_getElem _ default hk1, hns, hh,
      List.getD_eq_getElem _ 0 hk2]
    rfl
  · refine trF_re hA hC hx2 (by omega) hBY
      ⟨hT1, (Rv64mc.Proof.Transcript.SumcheckW.nextScalars_proof _ hns).trans hpf⟩ fun b hb => ?_
    have := hC.hT
    unfold InRange at hb
    have hb' : top.toNat ≤ b.toNat := by omega
    rcases hkY b ((Nat.sub_le _ _).trans hb') with h | h
    · exact h
    · subst h; omega
  · obtain ⟨c1, c2⟩ := hcl1
    have e1 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by tn
    have e2 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    refine ⟨?_, ?_⟩
    · rcases hkY _ (by rw [e1]; exact Nat.sub_le_sub_left (by decide) _) with h | h
      · exact h.trans c1
      · have := congrArg BitVec.toNat h; omega
    · rcases hkY _ (by rw [e2]) with h | h
      · exact h.trans c2
      · have := congrArg BitVec.toNat h; omega

end Rv64mc.Proof.Bus.TableSumcheckW.Rows
