/-
  Rv64mc.Proof.Bus.TableSumcheckW.Term.Base

  What the terminal's functional parts of `table_sumcheck` (instructions 312 to 348 and 427 to 488) share: the values
  they carry beside the total parts' invariants (`VF`: the transcript at `tc`, the claim, the weights, the rows), kept
  by a call or a store into the frame (`KeepV`); the joins at instruction 315 (`S315F`), at the loop's head
  (`L6F`), at the terminal check (`FinF`) and at the `Ok`'s stores (`OkF`); `dot` as the forms' pass calls it
  (`dotV`: on return the mirror's value, for every pair of slices the arguments hold); and the mirror's run at the
  terminal's cuts.

  ## Main definitions

  * `VF`, `KeepV`, `S315F`, `L6F`, `FinF`, `OkF`, `DotPost`

  ## Main results

  * `VF.keep`, `keepV_call`, `keepV_set`, `dotV`, `preA_lens`, `termRest_end`, `afterRows_checked`,
    `afterRows_unchecked`, `termTail_some`, `limbs_inj`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.FDefs
import Rv64mc.Proof.Multilinear.DotLenT
import Rv64mc.Proof.Multilinear.DotSafe2T

namespace Rv64mc.Proof.Bus.TableSumcheckW.Term

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (tr Ctx BaseM L6 SF S315 RowsOk PointOk)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Spec.Bus

/-! ### The mirror -/

theorem limbs_inj {x z : E} (h : Model.limbs x = Model.limbs z) : x = z := by
  rw [← Model.ofLimbsW_limbs x, h, Model.ofLimbsW_limbs]

theorem limbs_ne {x z : E} (h : x ≠ z) : Model.limbs x ≠ Model.limbs z := fun e => h (limbs_inj e)

/-- **The checked terminal past the last table**: the accumulator against the claim. -/
theorem termRest_end (a : Arg) (ws : List E) (claim : E) (rs : List (List E × List E)) (tc : Model.TState)
    {k : Nat} (acc : E × Nat) (hk : (zip4 a.tables rs a.forms ws).length ≤ k) :
    termRest a ws claim rs tc k acc = if acc.1 = claim then some (rs, tc) else none := by
  simp only [termRest, List.drop_eq_nil_of_le hk]
  rfl

/-- After the rows, checked: the terminal from the first table with the accumulator `0`. -/
theorem afterRows_checked (a : Arg) (ws : List E) (claim : E) (rs : List (List E × List E)) {tc : Model.TState}
    (h : tc.checked = true) :
    (afterRows a.tables a.forms a.cps a.fps ws claim rs).run tc = termRest a ws claim rs tc 0 (0, 0) := by
  rw [afterRows_run, termsRust_eq]
  simp only [h, ↓reduceIte]
  rfl

/-- After the rows, unchecked: `Ok(rows)`. -/
theorem afterRows_unchecked (a : Arg) (ws : List E) (claim : E) (rs : List (List E × List E)) {tc : Model.TState}
    (h : tc.checked = false) :
    (afterRows a.tables a.forms a.cps a.fps ws claim rs).run tc = some (rs, tc) := by
  rw [afterRows_run]
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- The pass `t`'s rest once the forms' `dot` gave `v`. -/
theorem termTail_some (a : Arg) (ws : List E) (claim : E) (rs : List (List E × List E)) (tc : Model.TState)
    (t : Nat) (acc : E × Nat) (s : E) {v : E}
    (h : Model.dotRust a.fps ((a.forms.getD t []).map fun f => Model.formEvaluateRust f (rs.getD t default).2) =
      some v) :
    termTail a ws claim rs tc t acc s =
      termRest a ws claim rs tc (t + 1) (acc.1 + ws.getD t 0 * (s + v), acc.2 + (a.tables.getD t default).nConstraints)
    := by
  rw [termTail, h]
  rfl

/-- The tables' and the forms' counts, as the code reads them. -/
theorem preA_lens {env : Env} {a : Arg} {regs : Reg → Word} {m : MachineState} (h : PreA env a regs m) :
    (regs .x12).toNat = a.tables.length ∧ (regs .x16).toNat = a.forms.length := by
  obtain ⟨⟨⟨⟨h12, -⟩, hl1, -, -, ⟨h16, -⟩, hl2, -⟩, -⟩, -⟩ := h
  have := (env.next m).isLt
  unfold Env.Live at hl1 hl2
  simp only [Layouts.Table.byteSize, Layouts.Vec.byteSize] at hl1 hl2
  rw [h12, h16, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, rfl⟩

/-- A slice's length word is its length. -/
theorem sliceArgs_len {M : MachineState} {q len : Word} {xs : List E}
    (h : SliceArgs EListAt M q len (xs.map Model.limbs)) : len.toNat = xs.length := by
  obtain ⟨h1, h2, -⟩ := h
  simp only [List.length_map, Layouts.E.byteSize] at h2
  rw [h1, List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The elements a slice holds are its `E`s. -/
theorem elemsAt_eq {M : MachineState} {q : Word} {xs : List E} (h : EListAt M q (xs.map Model.limbs)) :
    Multilinear.DotSafeT.elemsAt M q xs.length = xs := by
  apply List.ext_getElem (by simp [Multilinear.DotSafeT.elemsAt])
  intro k h1 h2
  obtain ⟨e0, e8⟩ := h.2 k (by simpa using h2)
  simp only [Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1, List.getElem_map, BitVec.add_zero] at e0 e8
  simp only [Multilinear.DotSafeT.elemsAt, List.getElem_ofFn, e0, e8, Prod.mk.eta, Model.ofLimbsW_limbs]

/-! ### `dot` with values -/

/-- `dot`'s value for every pair of slices its arguments hold. -/
def DotPost (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  ∀ xs ys : List E, SliceArgs EListAt m (regs .x10) (regs .x11) (xs.map Model.limbs) →
    SliceArgs EListAt m (regs .x12) (regs .x13) (ys.map Model.limbs) →
    ∃ v, Model.dotRust xs ys = some v ∧ r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2

/-- **`dot` with values**, from `DotSafe2T.PreS2`: on return, the mirror's value of the slices held. -/
theorem dotV {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Multilinear.DotLenT.specT env p i need) :
    HoldsT env p i need (Multilinear.DotSafe2T.PreS2 env) DotPost (Stop := AbortStop) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk =>
    h _ _ Q ret top rest regs m ⟨⟨he, hs, hst, hn, Multilinear.DotSafe2T.preT_of_preS2 hP, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha', hf, hs', hpost⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', fun xs ys hx hy => by
        obtain ⟨v, hv, h10, h11⟩ := Multilinear.DotLenT.dotRust_some hpost
        rw [sliceArgs_len hx, elemsAt_eq hx.2, sliceArgs_len hy, elemsAt_eq hy.2] at hv
        exact ⟨v, hv, h10, h11⟩⟩, hc⟩

/-! ### The values carried -/

/-- **The values the terminal's parts carry**: the transcript at `tc`, the claim, the weights `ws` at `W`, the rows
    `rs` (`n` of them) at `RP`. -/
def VF (env : Env) (a : Arg) (top : Word) (regs : Reg → Word) (m M : MachineState) (W RP : Word) (n : Nat)
    (ws : List E) (claim : E) (tc : Model.TState) (rs : List (List E × List E)) : Prop :=
  TrF env a top m M tc ∧ ClaimF top M claim ∧ SliceArgs EListAt M W (regs .x12) (ws.map Model.limbs) ∧
    rs.length = n ∧ RowsF env M RP rs

/-- **`X` keeps what `VF` reads of `M`**: the heap below `NEXT`, the caller's frames, the claim's words. -/
def KeepV (env : Env) (top : Word) (M X : MachineState) : Prop :=
  HeapKept env M X ∧ (∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b) ∧
    X.getMem (top + 18446744073709551288#64) = M.getMem (top + 18446744073709551288#64) ∧
    X.getMem (top + 18446744073709551280#64) = M.getMem (top + 18446744073709551280#64)

theorem KeepV.trans {env : Env} {top : Word} {M X Y : MachineState} (h1 : KeepV env top M X)
    (h2 : KeepV env top X Y) : KeepV env top M Y :=
  ⟨⟨by have := h1.1.1; have := h2.1.1; omega,
    fun b hb => (h2.1.2 b (by have := h1.1.1; omega)).trans (h1.1.2 b hb)⟩,
    fun b hb => (h2.2.1 b hb).trans (h1.2.1 b hb), h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A call from `sp` writing nothing of its caller's keeps the values.** -/
theorem keepV_call {env : Env} {top : Word} {M X : MachineState} {out' : Word → Prop}
    (hf : env.Frame (top + 18446744073709551280#64) out' M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hout : ∀ b, ¬ out' b)
    (hk : ∀ b : Word, top + 18446744073709551280#64 ≤ b → ¬ out' b → X.getMem b = M.getMem b) :
    KeepV env top M X := by
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  refine ⟨HeapKept.of_frame hf hnx fun b h => absurd h (hout b), fun b hb => hk b (Tactic.le_of_toNat (by omega))
    (hout b), hk _ (Tactic.le_of_toNat (by rw [hsp]; tn)) (hout _), hk _ (Tactic.le_of_toNat (by omega)) (hout _)⟩

/-- **A store into the frame above the claim keeps the values**, and `NEXT`. -/
theorem keepV_set {env : Env} {top a v : Word} {M : MachineState} (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hlo : top.toNat - 320 ≤ a.toNat) (hhi : a.toNat < top.toNat) :
    KeepV env top M (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hl := env.layout
  have ne : ∀ b : Word, b.toNat ≠ a.toNat → (M.setMem a v).getMem b = M.getMem b :=
    fun b h => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat h)
  have hn : env.next (M.setMem a v) = env.next M := ne _ (by omega)
  exact ⟨⟨⟨by rw [hn], fun b hb => ne b (by omega)⟩, fun b hb => ne b (by omega), ne _ (by tn), ne _ (by tn)⟩,
    hn⟩

/-- A read past three stores elsewhere. -/
theorem get3 {M : MachineState} {a1 a2 a3 b v1 v2 v3 : Word} (h1 : b.toNat ≠ a1.toNat) (h2 : b.toNat ≠ a2.toNat)
    (h3 : b.toNat ≠ a3.toNat) : (((M.setMem a1 v1).setMem a2 v2).setMem a3 v3).getMem b = M.getMem b := by
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat h3), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat h2),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat h1)]

/-- `Table::n_constraints` is at most `2`. -/
theorem nc_le (k : Nat) : Model.nConstraintsRust.getD k 0 ≤ 2 := by
  unfold Model.nConstraintsRust
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | k + 6 => simp

/-- A footprint empty or below `NEXT` is kept. -/
theorem keeps_low {env : Env} {M X : MachineState} {q : Word} {k : Nat} (hh : HeapKept env M X)
    (h : k = 0 ∨ q.toNat + k ≤ (env.next M).toNat) : Keeps M X q k := fun b hb => by
  unfold InRange at hb
  exact hh.2 b (by omega)

/-- **The rows kept.** -/
theorem rowsF_keep {env : Env} {m M X : MachineState} {RP L : Word} {rs : List (List E × List E)}
    (h : RowsF env M RP rs) (hh : HeapKept env M X) (hR : RowsOk env m M RP L rs.length) : RowsF env X RP rs := by
  intro k hk
  obtain ⟨h1, h2⟩ := h k hk
  show EvaluationsAt env X _ _
  unfold EvaluationsAt
  simp only [Layouts.VecEVecE.byteSize, Layouts.VecEVecE.f0, Layouts.VecEVecE.f1, EVecAt] at h1 h2 ⊢
  obtain ⟨hR1, -, hn, -⟩ := hR
  obtain h0 | ⟨hw, -, -, hhi⟩ := hR1
  · omega
  have hlt := hw.lt
  have hle : 48 * k + 48 ≤ 48 * L.toNat := by omega
  have e : (RP + BitVec.ofNat 64 (48 * k)).toNat = RP.toNat + 48 * k := toNat_add_ofNat (by omega)
  refine ⟨h1.keep' hh (by rw [toNat_add_ofNat (by omega), e]; simp only [Layouts.Vec.byteSize]; omega)
      (keeps_low hh (.inr ?_)) fun _ _ he => keepEList hh he (by assumption),
    h2.keep' hh (by rw [toNat_add_ofNat (by omega), e]; simp only [Layouts.Vec.byteSize]; omega)
      (keeps_low hh (.inr ?_)) fun _ _ he => keepEList hh he (by assumption)⟩ <;>
  · rw [toNat_add_ofNat (by omega), e]; simp only [Layouts.Vec.byteSize]; omega

/-- **The transcript kept**, its proof allocated before or in a caller's frame. -/
theorem trF_keep {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}
    {tc : Model.TState} (h : TrF env a top m M tc) (hk : KeepV env top M X) (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) : TrF env a top m X tc := by
  have hlt := hC.lts (by omega)
  have hT := hC.hT
  refine ⟨h.1.keep (by simp only [Layouts.Transcript.byteSize]; omega) (fun b hb => hk.2.1 b (by
    unfold InRange at hb; omega)) ?_ hk.1, h.2⟩
  have e : M.getMem (tr m top + BitVec.ofNat 64 Layouts.Transcript.proof) = m.getMem (tr m top + 328#64) := hB.2.2
  rw [e]
  rcases hC.tO.2.1 with h1 | h1
  · exact keeps_low hk.1 (.inr (by have := hB.1.1.1; omega))
  · exact fun b hb => hk.2.1 b (by unfold InRange at hb; omega)

/-- **The values kept.** -/
theorem VF.keep {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {W RP : Word}
    {n : Nat} {ws : List E} {claim : E} {tc : Model.TState} {rs : List (List E × List E)}
    (h : VF env a top regs m M W RP n ws claim tc rs) (hk : KeepV env top M X) (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hWt : PointOk env m M W (regs .x12)) (hR : RowsOk env m M RP (regs .x12) n) :
    VF env a top regs m X W RP n ws claim tc rs := by
  obtain ⟨hT, ⟨c1, c2⟩, ⟨hwl, hwe⟩, hn, hRs⟩ := h
  subst hn
  refine ⟨trF_keep hT hk hC hB hlim, ⟨hk.2.2.1.trans c1, hk.2.2.2.trans c2⟩, ⟨hwl, hwe.keep ?_⟩, rfl,
    rowsF_keep hRs hk.1 hR⟩
  have hl := sliceArgs_len ⟨hwl, hwe⟩
  simp only [List.length_map, Layouts.E.byteSize]
  rcases hWt with h0 | ⟨-, -, -, hhi⟩
  · exact keeps_low hk.1 (.inl (by omega))
  · exact keeps_low hk.1 (.inr (by omega))

/-! ### The joins -/

/-- **Instruction 315 with values**: `S315`, the zip's length `min(tables.len(), n, bus_forms.len())` in `x27`, the
    rows' pointer below `NEXT` where there is no table, and the run from there `afterRows`. -/
def S315F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S315 env ret top regs m P N W RP n R M ∧ (R .x27).toNat = min (min (regs .x12).toNat n) (regs .x16).toNat ∧
    (regs .x12 = 0#64 → RP.toNat ≤ (env.next M).toNat) ∧ ∃ ws claim tc rs,
    a.G = (afterRows a.tables a.forms a.cps a.fps ws claim rs).run tc ∧ VF env a top regs m M W RP n ws claim tc rs

/-- **The terminal loop's head with values** (instruction 330), the table `t`: `L6`; checked, the run from there
    `termRest` at the accumulator `acc`, its limbs in `(x13, x14)`, its cursor in `x20`. -/
def L6F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L6 env ret top regs m W RP n Z t R M ∧ ∃ ws claim tc rs acc,
    tc.checked = true ∧ a.G = termRest a ws claim rs tc t acc ∧ VF env a top regs m M W RP n ws claim tc rs ∧
    (R .x20).toNat = acc.2 ∧ R .x13 = (Model.limbs acc.1).1 ∧ R .x14 = (Model.limbs acc.1).2

/-- **The terminal check with values** (instruction 457): `SF`; the terminal `term` in `(x13, x14)`, and the run
    `Ok(rows)` where it is the claim, else `Err`. -/
def FinF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (RP : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  SF env ret top regs m RP n R M ∧ env.Live M RP (48 * n) ∧ ∃ claim tc rs term,
    TrF env a top m M tc ∧ ClaimF top M claim ∧ rs.length = n ∧ RowsF env M RP rs ∧
    R .x13 = (Model.limbs term).1 ∧ R .x14 = (Model.limbs term).2 ∧
    a.G = if term = claim then some (rs, tc) else none

/-- **The `Ok`'s stores with values** (instruction 464): `SF`, `sret` in `x13`; the run `Ok(rows)` with the
    transcript at `tc`. -/
def OkF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (RP : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  SF env ret top regs m RP n R M ∧ R .x13 = regs .x10 ∧ env.Live M RP (48 * n) ∧ ∃ tc rs,
    a.G = some (rs, tc) ∧ TrF env a top m M tc ∧ rs.length = n ∧ RowsF env M RP rs

end Rv64mc.Proof.Bus.TableSumcheckW.Term

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Term.VF.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Term.VF.keep

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Term.dotV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Term.dotV
