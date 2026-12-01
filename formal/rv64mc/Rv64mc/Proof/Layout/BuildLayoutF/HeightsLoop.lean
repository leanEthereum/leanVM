/-
  Rv64mc.Proof.Layout.BuildLayoutF.HeightsLoop

  `build_layout` (function 45) from `reserve`'s call (label 110) to `tables`' call (label 179), with the values:
  `reserve` keeps the frame (`rsOkF`), then the heights loop stores, for each of the first `min(rows, 6)` rows `r`,
  `max(log2_ceil(r), floor)` (`hlLoopF`): the inline `log2_ceil` is `64 - popc(!smear(r - 1))`
  (`Multilinear.StackOffsetsW.log_pos`, `log_zero`), the floor the minimum height at `sp + 0xf8`. At the end the
  heights' buffer holds `hsOf rows`.

  ## Main definitions

  * `LHF`, `TSF`

  ## Main results

  * `hsOf_getD`, `pre_step`, `rsOkF`, `hlLoopF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.Heights
import Rv64mc.Proof.Multilinear.StackOffsetsW.Vals

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT
open Rv64mc.Proof.Layout.StateDerivedT (get_ne)
open Rv64mc.Spec.Layout (UsizesAt)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- Height `j`: the row's `log2_ceil` or the floor. -/
theorem hsOf_getD {rows : List Word} {j : Nat} (hj : j < (hsOf rows).length) :
    (hsOf rows).getD j 0 = max (log2CeilRust (rows.getD j 0#64)) (tableLogFloorsRust.getD j 0) := by
  have hl := hsOf_length rows
  have h1 : j < rows.length := by omega
  have h2 : j < tableLogFloorsRust.length := by simp [tableLogFloorsRust]; omega
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
  simp [hsOf]

/-- **One more height stored** at `P + 8 j`, the ones before kept. -/
theorem pre_step {M : MachineState} {P j : Nat} {V : Word} {hs : List Nat} (hP : P + 8 * (j + 1) < 2 ^ 64)
    (hpre : ∀ t, t < j → M.getMem (BitVec.ofNat 64 P + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 (hs.getD t 0))
    (hV : V = BitVec.ofNat 64 (hs.getD j 0)) :
    ∀ t, t < j + 1 → (M.setMem (BitVec.ofNat 64 (P + 8 * j)) V).getMem (BitVec.ofNat 64 P + BitVec.ofNat 64 (8 * t)) =
      BitVec.ofNat 64 (hs.getD t 0) := by
  intro t ht
  have e : BitVec.ofNat 64 P + BitVec.ofNat 64 (8 * t) = BitVec.ofNat 64 (P + 8 * t) := by
    rw [BitVec.ofNat_add_ofNat]
  rw [e]
  rcases Nat.lt_or_ge t j with h | h
  · rw [get_ne (by simp only [BitVec.toNat_ofNat]; omega), ← e]; exact hpre t h
  · have : t = j := by omega
    subst this
    rw [MachineState.getMem_setMem_eq, hV]

/-- The value stored: the larger of `log2_ceil` and the floor, by the code's unsigned comparison. -/
theorem max_val {f lc : Nat} (hf : f < 2 ^ 64) (hlc : lc < 2 ^ 64) :
    (BitVec.ofNat 64 f < BitVec.ofNat 64 lc → BitVec.ofNat 64 lc = BitVec.ofNat 64 (max lc f)) ∧
      (¬ BitVec.ofNat 64 f < BitVec.ofNat 64 lc → BitVec.ofNat 64 f = BitVec.ofNat 64 (max lc f)) := by
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hlc]
  exact ⟨fun h => by rw [Nat.max_eq_left (by omega)], fun h => by rw [Nat.max_eq_right (by omega)]⟩

theorem log2Ceil_lt (x : Word) : log2CeilRust x < 2 ^ 64 := by unfold log2CeilRust; omega

/-- **The heights loop's head** (label 144) after `j` heights: `LH`, `log_bytecode` in `x9`, the minimum heights,
    the heights stored so far `hsOf rows`'. -/
def LHF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust) (rows : List Word)
    (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  LH env top ret regs m j R M ∧ R .x9 = BitVec.ofNat 64 (lbOf bc.len) ∧ FL top M ∧
    (∀ t, t < j → M.getMem (R .x19 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 ((hsOf rows).getD t 0)) ∧
    R .x13 = 64#64 ∧ R .x14 = 0x5555555555555555#64 ∧ R .x15 = 0x3333333333333333#64 ∧
    R .x16 = 0x0F0F0F0F0F0F0F0F#64 ∧ R .x17 = 0x0101010101010101#64

/-- **At `tables`' call** (label 179) with the values: `TS`, `log_bytecode` in `x9`, the heights' buffer holding
    `hsOf rows`. -/
def TSF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust) (rows : List Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  TS env top ret regs m R M ∧ R .x9 = BitVec.ofNat 64 (lbOf bc.len) ∧ UsizesAt M (R .x19) (hsOf rows)

set_option rv_sym.heap true in
/-- **From `reserve`'s call** (pc 218), with the values (`BuildLayoutT.rs_ok`): `reserve(c)`, then the heights loop's
    head (pc 288) or, with no rows, `tables`' call (pc 358), no heights. -/
theorem rsOkF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 544 + needR ≤ need)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 8 p L.vecUsize_Reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List Word} (hrl : regs .x14 = BitVec.ofNat 64 rows.length)
    (hrn : rows.length < 2 ^ 64)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h288 : ∀ R M, LHF env top ret regs m bc rows 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩)
    (h358 : ∀ R M, TSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 358, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PAF env top ret regs m bc R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 218, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨c, P, r2, r10, r11, r21, r22, r20, r8, hH, hM, hF, g0, g8, g16, hcm, hP, hb⟩, r9, hFL⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hru := ru_sealed (ret := ret) (regs := regs) (m := m) hres hlim (by omega) h16
  have hc6 : c ≤ 6 := by omega
  have hn14 : (regs .x14).toNat = rows.length := by rw [hrl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hrn
  have hpre : RuPre env ret top regs m R M := by
    unfold RuPre
    refine ⟨r2, r10, by rw [g0, r11], g16, ?_, by rw [r11, BitVec.toNat_ofNat]; omega, hM⟩
    rw [r11, g8]
    rcases hb with h0 | ⟨h1, h2, h3⟩
    · exact .inl (by rw [h0]; rfl)
    · have e : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP]
      have e' : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
      refine .inr ⟨?_, ?_, ?_⟩
      · rw [e]; have := hW.next_ge; omega
      · unfold Env.Live; rw [e, e']; omega
      · rw [e]; exact h3
  have hS := hM.2.2.1
  have hn := hM.1.2.1
  have hnm := hM.next_le
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  replace hF : True → FV top regs M := fun _ => hF
  replace hFL : True → FL top M := fun _ => hFL
  replace hpre : True → RuPre env ret top regs m R M := fun _ => hpre
  have r2' := r2
  rv_introT r2
  rv_symT hp stop [288, 358] with [hL, hnR] using [hru]
  · exact (hpre trivial).upd (by rw [up1, Tactic.rf_get_x2, r2']) (by rw [up1, Tactic.rf_get_x10])
      (by rw [up1, Tactic.rf_get_x11])
  all_goals
    unfold RuPost at hret1_16
    obtain ⟨hM1, hfk⟩ := hret1_16
    obtain ⟨f1, f2, f3⟩ := hF trivial
    have hF1 : FV top regs m1 := ⟨by rw [fk (by omega) hfk (by decide)]; exact f1,
      by rw [fk (by omega) hfk (by decide)]; exact f2, by rw [fk (by omega) hfk (by decide)]; exact f3⟩
    have hFL1 : FL top m1 := (hFL trivial).of fun c h1 _ => fk (by omega) hfk (by omega)
    have k0 : m1.getMem (top + 18446744073709551400#64) = BitVec.ofNat 64 c := by
      rw [fk (by omega) hfk (by decide)]; exact g0
    have k8 : m1.getMem (top + 18446744073709551408#64) = BitVec.ofNat 64 P := by
      rw [fk (by omega) hfk (by decide)]; exact g8
    have k16 : m1.getMem (top + 18446744073709551416#64) = 0#64 := by
      rw [fk (by omega) hfk (by decide)]; exact g16
    have hn1 := hM1.next_le
    have hn1' := hret1_14.1
  · have hc0 : c = 0 := by
      have : (regs .x14).toNat = 0 := by rw [← r8, ‹R .x8 = 0#64›]; rfl
      omega
    subst hc0
    have hr0 : hsOf rows = [] := by
      rw [← List.length_eq_zero_iff, hsOf_length]; omega
    refine h358 _ _ ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x8, r8],
      hH.of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24]) (by rw [Tactic.rf_get_x25])
        (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]), hM1, hF1, by rw [k0]; exact .inl rfl, ?_, ?_, ?_⟩,
      by rw [Tactic.rf_get_x9]; exact r9, ?_⟩
    · rw [Tactic.rf_get_x18, k16]; simp; omega
    · rw [Tactic.rf_get_x18, k16]; simp
    · rw [k0]; decide
    · rw [hr0]; exact ⟨by simp; exact BitVec.isLt _, fun k hk => by simp at hk⟩
  · have hc0 : c ≠ 0 := by
      intro h0
      have : (regs .x14).toNat ≠ 0 := fun h => ‹¬R .x8 = 0#64› (by
        apply BitVec.eq_of_toNat_eq; rw [r8, h]; rfl)
      omega
    obtain ⟨b1, b2, b3⟩ := hb.resolve_left hc0
    refine h288 _ _ ⟨⟨c, P, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x8, r8],
      hH.of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24]) (by rw [Tactic.rf_get_x25])
        (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]), hM1, hF1, k0, hcm, by omega, by omega,
      by rw [Tactic.rf_get_x19, k8], ?_, b1, by omega, b3, ?_, ?_, by rw [Tactic.rf_get_x10]; rfl, ?_⟩,
      by rw [Tactic.rf_get_x9]; exact r9, hFL1, fun t ht => absurd ht (Nat.not_lt_zero _),
      by rw [Tactic.rf_get_x13], by rw [Tactic.rf_get_x14], by rw [Tactic.rf_get_x15],
      by rw [Tactic.rf_get_x16], by rw [Tactic.rf_get_x17]⟩
    · rw [Tactic.rf_get_x18, k16, r21]; simp
    · rw [Tactic.rf_get_x11, k8, k16]; simp
    · rw [Tactic.rf_get_x12, k8, k16, r22]
      apply BitVec.eq_of_toNat_eq; simp
    · rw [Tactic.rf_get_x5, r20]; simp

set_option hygiene false in
/-- The height the loop stores: `max(log2_ceil(row), floor)`, by the branches taken. -/
local macro "hvt" : tactic => `(tactic| first
  | (rw [hval, ← g5, ← (max_val hf64 (log2Ceil_lt _)).1
      (by rw [← Multilinear.StackOffsetsW.log_pos (M.getMem (R .x5)), ← g10]; exact hc_2)]
     exact Multilinear.StackOffsetsW.log_pos _)
  | (rw [g10, hval, ← g5]
     exact (max_val hf64 (log2Ceil_lt _)).2
      (BitVec.not_lt.2 (by rw [← Multilinear.StackOffsetsW.log_pos (M.getMem (R .x5)), ← g10]; exact hc_2)))
  | (rw [hval, ← g5, ← (max_val hf64 (log2Ceil_lt _)).1
      (by rw [← Multilinear.StackOffsetsW.log_zero hc_1, ← g10]; exact hc_2)]
     exact Multilinear.StackOffsetsW.log_zero hc_1)
  | (rw [g10, hval, ← g5]
     exact (max_val hf64 (log2Ceil_lt _)).2
      (BitVec.not_lt.2 (by rw [← Multilinear.StackOffsetsW.log_zero hc_1, ← g10]; exact hc_2))))

set_option hygiene false in
/-- The heights loop's exit to `tables`' call, with the values. -/
local macro "d358" : tactic => `(tactic| (
  have hj1 : j + 1 = c := by
    have := congrArg BitVec.toNat ‹R .x11 + 8#64 = R .x12›
    rw [toNat_add_ofNat (by omega), e11, r12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8] at this
    omega
  refine h358 _ _ ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x8, r8],
    (hH trivial).of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24]) (by rw [Tactic.rf_get_x25])
      (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]), (hs _).1, (hs _).2.1, ?_, ?_, ?_, ?_⟩,
    by rw [Tactic.rf_get_x9]; exact r9, ?_⟩
  · rw [g0', Tactic.rf_get_x19, r19]
    refine .inr ⟨by rw [eP]; omega, ?_, by rw [eP]; exact hP8⟩
    unfold Env.Live; rw [(hs _).2.2.1, eP, ec]; omega
  · rw [Tactic.rf_get_x18, r18, ec]; exact hcm
  · rw [Tactic.rf_get_x18, r18, g0']
  · rw [g0', ec]; omega
  · rw [Tactic.rf_get_x19, r19]
    refine ⟨by simp only [List.length_map, eP, hsl]; omega, fun t ht => ?_⟩
    simp only [List.length_map, hsl] at ht
    rw [r11]
    refine (pre_step (by omega) (fun t ht => by rw [← r19]; exact hpre trivial t ht) ?_ t (by omega)).trans ?_
    · hvt
    · rw [List.getElem_map, List.getD_eq_getElem]))

set_option hygiene false in
/-- The heights loop's back edge, with the values. -/
local macro "d288" : tactic => `(tactic| (
  have hj1 : j + 1 ≠ c := by
    intro h1
    apply ‹¬R .x11 + 8#64 = R .x12›
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (by omega), e11, r12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8]; omega
  refine ih (j + 1) (by omega) _ _ ⟨⟨c, P, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x20, r20],
    by rw [Tactic.rf_get_x8, r8], (hH trivial).of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24])
      (by rw [Tactic.rf_get_x25]) (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]), (hs _).1, (hs _).2.1,
    g0' _, hcm, hc0, by omega, by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x18, r18], hPm,
    by rw [(hs _).2.2.1]; exact hPM, hP8, ?_, by rw [Tactic.rf_get_x12, r12], ?_, ?_⟩,
    by rw [Tactic.rf_get_x9]; exact r9, (hFL trivial).of fun c' h1 _ => (hs _).2.2.2 c' (by omega), ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [Tactic.rf_get_x11, r11, BitVec.ofNat_add_ofNat]; congr 1
  · rw [Tactic.rf_get_x10, r10, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  · rw [Tactic.rf_get_x5, r5, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  · rw [Tactic.rf_get_x19, r19, r11]
    exact pre_step (by omega) (fun t ht => by rw [← r19]; exact hpre trivial t ht) (by hvt)
  · rw [Tactic.rf_get_x13]
  · rw [Tactic.rf_get_x14]
  · rw [Tactic.rf_get_x15]
  · rw [Tactic.rf_get_x16]
  · rw [Tactic.rf_get_x17]))

set_option rv_sym.heap true in
/-- **The heights loop** with the values, from its head (pc 288) to `tables`' call (pc 358) (`BuildLayoutT.hl_loop`):
    height `j` is `max(log2_ceil(row j), floor j)`. -/
theorem hlLoopF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre0 : PreT env regs m) (hrl : regs .x14 = BitVec.ofNat 64 rows.length)
    (hrw : WordsAt m (regs .x13) rows) (hlv : env.Live m (regs .x13) (8 * rows.length))
    (h358 : ∀ R M, TSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 358, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, LHF env top ret regs m bc rows j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩ := by
  intro j
  induction h : 6 - j generalizing j with
  | zero => intro R M hI; obtain ⟨⟨c, P, -, -, -, -, -, -, -, hcm, -, hj, -⟩, -⟩ := hI; omega
  | succ n ih =>
  intro R M ⟨⟨c, P, r2, r20, r8, hH, hM, hF, g0, hcm, hc0, hj, r19, r18, hPm, hPM, hP8, r11, r12, r10, r5⟩, r9,
    hFL, hpre, r13, r14, r15, r16, r17⟩
  have htl := hW.top_le
  have hlay := env.layout
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hnm := hM.next_le
  have hnx := hM.1.2.1
  have hge := hW.next_ge
  have hrows := hpre0.2.2.2.2
  have hn0 : (regs .x14).toNat ≠ 0 := by omega
  obtain ⟨hwr, har⟩ := hrows.resolve_left hn0
  have hlt := hwr.lt
  have e5 : (R .x5).toNat = (regs .x13).toNat + 8 * j := by rw [r5, toNat_add_ofNat (by omega)]
  have w5 := hwr.dword hWM har e5 (by omega) (by omega)
  have e10 : (R .x10).toNat = top.toNat - 296 + 8 * j := by
    rw [r10, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e11 : (R .x11).toNat = P + 8 * j := by rw [r11, BitVec.toNat_ofNat]; omega
  have hn14 : (regs .x14).toNat = rows.length := by
    rw [hrl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := hrw.1; omega)
  have hsl : (hsOf rows).length = c := by rw [hsOf_length]; omega
  have hjr : j < rows.length := by omega
  have g5 : M.getMem (R .x5) = rows.getD j 0#64 := by
    rw [r5, List.getD_eq_getElem _ _ hjr]; exact row_get h2 hlim hpre0 hM hrw hlv hjr
  have g10 : M.getMem (R .x10) = BitVec.ofNat 64 (tableLogFloorsRust.getD j 0) := by
    rw [r10]; exact hFL.get (by omega)
  have hval := hsOf_getD (rows := rows) (j := j) (by omega)
  have hf64 : tableLogFloorsRust.getD j 0 < 2 ^ 64 := by
    have : tableLogFloorsRust.getD j 0 ≤ 9 := by
      simp only [tableLogFloorsRust, List.getD_eq_getElem?_getD]
      have : j < 6 := by omega
      interval_cases j <;> simp
    omega
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  replace hF : True → FV top regs M := fun _ => hF
  replace hH : True → HiT regs R := fun _ => hH
  replace hFL : True → FL top M := fun _ => hFL
  replace hpre : True → ∀ t, t < j →
      M.getMem (R .x19 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 ((hsOf rows).getD t 0) := fun _ => hpre
  have hregs := And.intro r2 (And.intro r13 (And.intro r14 (And.intro r15 (And.intro r16 r17))))
  rv_introT hregs
  rv_symT hp stop [288, 358] with [_hL]
  all_goals rv_symT hp stop [288, 358] with [_hL]
  all_goals
    have hs := fun v => hst (v := v) hlim (hM trivial) (hF trivial) (a := R .x11) (by omega) (by omega)
    have g0' : ∀ v, (M.setMem (R .x11) v).getMem (top + 18446744073709551400#64) = BitVec.ofNat 64 c := fun v => by
      rw [(hs v).2.2.2 _ (by decide)]; exact g0
    have hlt8 : P + 8 * c < 2 ^ 64 := by omega
    have eP : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ec : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · d358
  · d288
  · d358
  · d288
  · d358
  · d288
  · d358
  · d288

end Rv64mc.Proof.Layout.BuildLayoutF
