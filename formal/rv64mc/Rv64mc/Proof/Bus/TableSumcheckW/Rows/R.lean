/-
  Rv64mc.Proof.Bus.TableSumcheckW.Rows.R

  `rows` in `table_sumcheck` with values, its set-up (instructions 203 to 240): `TableSumcheckT.r0_ok` carrying
  `S203F`'s values. `Vec::with_capacity(tables.len())` allocates past the point and the weights and writes only the
  frame, so the run from there is `rowsFrom` at the pair `0` with no rows (`afterWeights_eq`), the transcript and the
  claim kept (`Agree`); with no pairs the run is `afterRows` with no rows (`S312F`).

  ## Main definitions

  * `Agree`, `L5F`

  ## Main results

  * `Agree.trans`, `agree_set`, `agree_call`, `rowsW0`, `s312F_of`, `r0_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Rows.Defs

namespace Rv64mc.Proof.Bus.TableSumcheckW.Rows

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx BaseM tr RowsOk PointOk S203 S312 L5 FR fr_of hdr3 mul48 base_callF
  base_slot)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env}

/-- **`X` agrees with `M`** below `NEXT` in `M`, on the claim's words `[top - 336, top - 320)`, and at or above
    `top + 32` (the transcript). -/
def Agree (env : Env) (top : Word) (M X : MachineState) : Prop :=
  ∀ b : Word, (b.toNat < (env.next M).toNat ∨ (top.toNat - 336 ≤ b.toNat ∧ b.toNat < top.toNat - 320) ∨
    top.toNat + 32 ≤ b.toNat) → X.getMem b = M.getMem b

theorem Agree.trans {top : Word} {M X Y : MachineState} (h1 : Agree env top M X) (h2 : Agree env top X Y)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : Agree env top M Y :=
  fun b hb => (h2 b (hb.imp_left fun h => by omega)).trans (h1 b hb)

/-- A store into the frame above the claim. -/
theorem agree_set {top : Word} {M X : MachineState} {a v : Word} (h : Agree env top M X)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (ha1 : top.toNat - 320 ≤ a.toNat) (ha2 : a.toNat < top.toNat) : Agree env top M (X.setMem a v) :=
  fun b hb => by
    have := env.layout
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact h b hb

/-- A call from `sp = top - 336` keeping what lies at or above `sp` and below `NEXT`. -/
theorem agree_call {top : Word} {M X : MachineState} (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (k1 : ∀ a : Word, top + 18446744073709551280#64 ≤ a → X.getMem a = M.getMem a)
    (k2 : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : Agree env top M X := fun b hb => by
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  rcases hb with hb | hb | hb
  · exact k2 b hb
  · exact k1 b (Tactic.le_of_toNat (by omega))
  · exact k1 b (Tactic.le_of_toNat (by omega))

/-- The transcript's words from an agreement. -/
theorem Agree.keeps_tr {top : Word} {regs : Reg → Word} {m M X : MachineState} (h : Agree env top M X)
    (hC : Ctx env top regs m) : Keeps M X (tr m top) Layouts.Transcript.byteSize := fun b hb => by
  have := hC.hT
  unfold InRange at hb
  exact h b (.inr (.inr (by omega)))

/-- The claim from an agreement. -/
theorem Agree.claim {top : Word} {M X : MachineState} {c : E} (h : Agree env top M X)
    (hlim : 336 ≤ top.toNat) (hc : ClaimF top M c) : ClaimF top X c := by
  obtain ⟨h1, h2⟩ := hc
  refine ⟨(h _ (.inr (.inl ⟨by tn, by tn⟩))).trans h1, (h _ (.inr (.inl ⟨by tn, by tn⟩))).trans h2⟩

/-- An `E` slice below `NEXT`, or empty, from an agreement. -/
theorem Agree.slice {top : Word} {M X : MachineState} {q n : Word} {xs : List E} (h : Agree env top M X)
    (hs : SliceArgs EListAt M q n (xs.map Model.limbs))
    (hl : n.toNat = 0 ∨ q.toNat + 16 * n.toNat ≤ (env.next M).toNat) :
    SliceArgs EListAt X q n (xs.map Model.limbs) := by
  obtain ⟨hn, he⟩ := hs
  have := he.1
  simp only [Layouts.E.byteSize, List.length_map] at this
  have e : xs.length = n.toNat := by rw [hn, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hn, he.keep fun b hb => h b (.inl ?_)⟩
  unfold InRange at hb
  simp only [Layouts.E.byteSize, List.length_map] at hb
  omega

/-- **The rows' loop head with values** (instruction 241), `j` rows collected: `L5` and `RowsW`. -/
def L5F (env : Env) (a : Arg) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (P N W RP : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  L5 env L ret top regs m P N W RP j R M ∧ RowsW env a top regs m P N W RP j M

/-- **`RowsW` with no rows** after the rows' buffer's allocation past `NEXT` in `M`. -/
theorem rowsW0 {a : Arg} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {P N W RP : Word}
    {pt : List E} {claim : E} {tc : Model.TState} (hA : PreA env a regs m) (hC : Ctx env top regs m)
    (hx2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hG : a.G = (afterWeights a.tables a.heights a.forms a.cps a.fps claim pt (wts a pt)).run tc)
    (hT : TrF env a top m M tc) (hCl : ClaimF top M claim) (hP : SliceArgs EListAt M P N (pt.map Model.limbs))
    (hWs : SliceArgs EListAt M W (regs .x12) ((wts a pt).map Model.limbs)) (hPt : PointOk env m M P N)
    (hWt : PointOk env m M W (regs .x12)) (hBX : BaseM env ret top regs m X) (hag : Agree env top M X)
    (hRP : (env.next M).toNat ≤ RP.toNat) (hL0 : (regs .x12).toNat ≠ 0) :
    RowsW env a top regs m P N W RP 0 X := by
  have hPl : N.toNat = 0 ∨ P.toNat + 16 * N.toNat ≤ (env.next M).toNat :=
    hPt.imp id fun ⟨_, _, _, h⟩ => h
  have hWl : W.toNat + 16 * (regs .x12).toNat ≤ (env.next M).toNat := by
    rcases hWt with h | ⟨_, _, _, h⟩
    · exact absurd h hL0
    · exact h
  refine ⟨pt, claim, tc, [], by rw [hG, afterWeights_eq, List.drop_zero],
    trF_re hA hC hx2 (by omega) hBX hT (hag.keeps_tr hC), hag.claim (by omega) hCl, rfl,
    hag.slice hP hPl, hag.slice hWs (.inr hWl), fun j hj => absurd hj (Nat.not_lt_zero _),
    fun j hj => absurd hj (Nat.not_lt_zero _), hPl.imp id (fun h => by omega), by omega⟩

/-- **`S312F`'s values with no pairs**: the run `afterRows` with no rows. -/
theorem s312F_of {a : Arg} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {W RP : Word}
    {pt : List E} {claim : E} {tc : Model.TState} (hA : PreA env a regs m) (hC : Ctx env top regs m)
    (hx2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hG : a.G = (afterWeights a.tables a.heights a.forms a.cps a.fps claim pt (wts a pt)).run tc)
    (hT : TrF env a top m M tc) (hCl : ClaimF top M claim)
    (hWs : SliceArgs EListAt M W (regs .x12) ((wts a pt).map Model.limbs)) (hWt : PointOk env m M W (regs .x12))
    (hBX : BaseM env ret top regs m X) (hag : Agree env top M X) (hz : a.tables.zip a.heights = []) :
    ∃ pt claim tc rs,
      a.G = (afterRows a.tables a.forms a.cps a.fps (wts a pt) claim rs).run tc ∧
      TrF env a top m X tc ∧ ClaimF top X claim ∧
      SliceArgs EListAt X W (regs .x12) ((wts a pt).map Model.limbs) ∧ rs.length = 0 ∧ RowsF env X RP rs := by
  refine ⟨pt, claim, tc, [], by rw [hG, afterWeights_eq, hz, rowsFrom_nil],
    trF_re hA hC hx2 (by omega) hBX hT (hag.keeps_tr hC), hag.claim (by omega) hCl,
    hag.slice hWs (hWt.imp id fun ⟨_, _, _, h⟩ => h), rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

/-- No pairs when the tables or the heights are none. -/
theorem zip_nil {a : Arg} {regs : Reg → Word} {m : MachineState} (hA : PreA env a regs m)
    (h : (regs .x12).toNat = 0 ∨ (regs .x14).toNat = 0) : a.tables.zip a.heights = [] := by
  obtain ⟨l1, l2⟩ := lens hA
  rcases h with h | h
  · rw [List.eq_nil_of_length_eq_zero (by omega : a.tables.length = 0), List.zip_nil_left]
  · rw [List.eq_nil_of_length_eq_zero (by omega : a.heights.length = 0), List.zip_nil_right]

set_option hygiene false in
/-- The rows' buffer allocated (`alloc(48 L)`, `L ≠ 0`), then its header stored. -/
local macro "alloc_rows" : tactic => `(tactic| (
    have hL0 : (regs .x12).toNat ≠ 0 := fun h => hc_1 (by rw [hL]; exact BitVec.eq_of_toNat_eq h)
    rw [hL, mul48 h48L] at hret1_18
    obtain ⟨hB1, -⟩ := base_callF hC hB hlim hret1_14 hret1_19 hret1_15 (fun _ h => h.elim)
      (fun a h _ => keep1_1 a h) hx2
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have hF1 : FR top regs P N W m1 :=
      TableSumcheckT.FR.keep hFR (by omega) fun a h1 _ => keep1_1 a (Tactic.le_of_toNat (by omega))
    have hn1 := hret1_14.1
    have hnx1 := hret1_14.2.1
    have := hW.next_ge
    have hag1 : Agree env top M m1 := agree_call hlim (fun a h => keep1_1 a h) fun b hb => keep1_2 b (.inl hb)
    obtain ⟨b, F, Pt, Wt, rh, ro⟩ := hdr3 (X := m1) (c := M.getMem (top + 18446744073709551360#64))
      (RP := r1 .x10) hC hlim hB1 hF1 (hPt.mono hn1) (hWt.mono hn1)
      ⟨.inr ⟨.inl ⟨by omega, by omega⟩, hret1_17, by omega, by omega⟩, h48L, Nat.zero_le _,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hL))

set_option hygiene false in
/-- The widths table's address stored, then the rows' loop head with no rows. -/
local macro "to_loop" : tactic => `(tactic| (
    obtain ⟨b4, n4⟩ := base_slot (a := top + 18446744073709551416#64)
      (v := L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) hC b hlim (by tn) (by tn)
    obtain h0 | ⟨hTw, -⟩ := hC.tab
    · exact absurd (congrArg BitVec.toNat h0) hL0
    have hlT := hTw.lt
    refine hloop _ _ _ ⟨⟨⟨rfl, rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, b4,
      TableSumcheckT.Saved.store F (by decide),
      Pt.mono (by rw [n4]), Wt.mono (by rw [n4]), TableSumcheckT.Saved.store rh (by decide),
      ro.mono0 (by rw [n4]), MachineState.getMem_setMem_eq⟩,
      rowsW0 hA.down hC hx2 hlim hG hTr hCl hPs hWs hPt hWt b4 ?_ ?_ hL0⟩
    all_goals try simp only [Tactic.rf]))

set_option hygiene false in
/-- `Agree` across the stores after the call: the header's three words, the widths' address. -/
local macro "agree_stores" : tactic => `(tactic| (
    repeat (first
      | exact hag1
      | exact Agree.refl
      | refine agree_set ?_ hlim hnM (by tn) (by tn))))

theorem Agree.refl {top : Word} {M : MachineState} : Agree env top M M := fun _ _ => rfl

set_option rv_sym.heap true in
/-- **`Vec::with_capacity(tables.len())` and the zip's set-up with values** (instructions 203 to 240): to the rows'
    loop head with no rows (`L5F`), or with no pairs to instruction 312 (`S312F`). -/
theorem r0_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 336 + needA ≤ need) (hnH : 336 + needH ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top) {P N W : Word}
    (hloop : ∀ RP R M, L5F env a L ret top regs m P N W RP 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ RP R M, S312F env a ret top regs m P N W RP 0 R M ∧
      (regs .x12 = 0#64 → RP.toNat ≤ (env.next M).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 624, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S203F env a ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hF, hWW, hPt, hWt⟩, pt, claim, tc, hG, hTr, hCl, hPs, hWs⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWW (And.intro hPt hWt))))
  have hY := PLift.up (And.intro hG (And.intro hTr (And.intro hCl (And.intro hPs hWs))))
  have hA := PLift.up hA
  clear hB hF hWW hPt hWt hG hTr hCl hPs hWs
  rv_introT hR
  rv_symT hp stop [482, 624] with [hL, hlim] using [hal', hhe]
  all_goals obtain ⟨hB, hF, hWW, hPt, hWt⟩ := hX.down
  all_goals obtain ⟨hG, hTr, hCl, hPs, hWs⟩ := hY.down
  all_goals
    have hL := hWW.1
    have h78 : M.getMem (top + 18446744073709551400#64) = regs .x13 := hF.2.2.2.1
    have h88 : M.getMem (top + 18446744073709551416#64) = regs .x14 := hF.2.2.2.2.1
    have h48 : M.getMem (top + 18446744073709551352#64) = regs .x11 := hF.2.2.2.2.2.1
    have hFR := fr_of hF hWW
    have h48L : 48 * (regs .x12).toNat < 2 ^ 63 := by
      rcases hC.tab with h | ⟨h, -⟩
      · rw [h]; decide
      · have := h.lt; unfold InWin at h; have := hW.heapEnd_le; omega
  · rw [hL] at hc
    obtain ⟨b, F, Pt, Wt, rh, ro⟩ := hdr3 (X := M) (c := 0#64) (RP := 8#64) hC hlim hB hFR hPt hWt
      ⟨.inl (by rw [hc]; rfl), by omega, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hc.symm
    refine hok _ _ _ ⟨⟨⟨rfl, b, F, Pt, Wt, rh, ro⟩, s312F_of hA.down hC hx2 hlim hG hTr hCl hWs hWt b ?_
      (zip_nil hA.down (.inl (by rw [hc]; rfl)))⟩, fun _ => by
        have := b.1.1.1; have := hW.next_ge; simp only [BitVec.toNat_ofNat]; omega⟩
    have hag1 : Agree env top M M := Agree.refl
    agree_stores
  · exact absurd hc_1 hc
  · rw [hL] at hc_1
    obtain ⟨b, F, Pt, Wt, rh, ro⟩ := hdr3 (X := M) (c := 0#64) (RP := 8#64) hC hlim hB hFR hPt hWt
      ⟨.inl (by rw [hc_1]; rfl), by omega, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hc_1.symm
    refine hok _ _ _ ⟨⟨⟨rfl, b, F, Pt, Wt, rh, ro⟩, s312F_of hA.down hC hx2 hlim hG hTr hCl hWs hWt b ?_
      (zip_nil hA.down (.inl (by rw [hc_1]; rfl)))⟩, fun _ => by
        have := b.1.1.1; have := hW.next_ge; simp only [BitVec.toNat_ofNat]; omega⟩
    have hag1 : Agree env top M M := Agree.refl
    agree_stores
  · rw [BitVec.le_def, hc_1] at hc_2
    exact absurd (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat] at hc_2 ⊢; omega)) hc
  · rw [hL, mul48 h48L]; omega
  · exact absurd hc hc_1
  · alloc_rows
    to_loop
    · rw [hL]; rw [BitVec.lt_def, hL, h88] at hc_3; omega
    · rw [h78]; omega
    · rw [h48, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [BitVec.lt_def, hL, h88] at hc_3; omega
    · refine agree_set ?_ hlim hnM (by tn) (by tn)
      agree_stores
    · omega
  · alloc_rows
    refine hok _ _ _ ⟨⟨⟨rfl, b, F, Pt, Wt, rh, ro⟩, s312F_of hA.down hC hx2 hlim hG hTr hCl hWs hWt b ?_
      (zip_nil hA.down (.inr ?_))⟩, fun h => absurd (by rw [h]; rfl) hL0⟩
    · agree_stores
    · have := congrArg BitVec.toNat hc
      rw [h88] at this
      simpa using this
  · alloc_rows
    to_loop
    · rw [h88]; rw [BitVec.le_def, hL, h88] at hc_3; omega
    · rw [h78]; omega
    · rw [h48, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · have : (regs .x14).toNat ≠ 0 := fun h => hc (by rw [h88]; exact BitVec.eq_of_toNat_eq h)
      rw [BitVec.le_def, hL, h88] at hc_3; omega
    · refine agree_set ?_ hlim hnM (by tn) (by tn)
      agree_stores
    · omega

end Rv64mc.Proof.Bus.TableSumcheckW.Rows

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Rows.r0_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Rows.r0_okF
