/-
  Rv64mc.Proof.Layout.BuildLayoutF.Heights

  `build_layout` (function 45) from label 48 to `reserve`'s call (label 110), with the values: `log_bytecode`'s check
  (`Err` with the guard false past `30`, else the guard), `log_bytecode` kept in `x9`, the minimum heights
  `[0, 0, 0, 0, 0, 9]` stored at `sp + 0xf8` (`FL`), then the heights' allocation (`alOkF`), each a total part
  (`BuildLayoutT.hd_ok`, `al_ok`) with the values added.

  ## Main definitions

  * `FL`, `PBF`, `PAF`

  ## Main results

  * `lb_val`, `FL.get`, `hdOkF`, `alOkF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.Entry

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **The minimum heights** `[0, 0, 0, 0, 0, 9]` at `sp + 0xf8`. -/
def FL (top : Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551320#64) = 0#64 ∧ M.getMem (top + 18446744073709551328#64) = 0#64 ∧
    M.getMem (top + 18446744073709551336#64) = 0#64 ∧ M.getMem (top + 18446744073709551344#64) = 0#64 ∧
    M.getMem (top + 18446744073709551352#64) = 0#64 ∧ M.getMem (top + 18446744073709551360#64) = 9#64

/-- Minimum height `j`, at the heights loop's cursor. -/
theorem FL.get {top : Word} {M : MachineState} (h : FL top M) {j : Nat} (hj : j < 6) :
    M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - 296 + 8 * j)) = BitVec.ofNat 64 (tableLogFloorsRust.getD j 0) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- `FL` from words equal to it. -/
theorem FL.of {top : Word} {M M' : MachineState} (h : FL top M)
    (hk : ∀ c : Word, 18446744073709551320 ≤ c.toNat → c.toNat ≤ 18446744073709551360 →
      M'.getMem (top + c) = M.getMem (top + c)) : FL top M' := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨(hk _ (by decide) (by decide)).trans h0, (hk _ (by decide) (by decide)).trans h1,
    (hk _ (by decide) (by decide)).trans h2, (hk _ (by decide) (by decide)).trans h3,
    (hk _ (by decide) (by decide)).trans h4, (hk _ (by decide) (by decide)).trans h5⟩

/-- `log_bytecode` as the code computes it, `log - 4`. -/
theorem lb_val {len ll : Nat} (hll : log2StrictRust (BitVec.ofNat 64 len) = some ll) (hl : ll < 64) (h4 : 4 ≤ ll) :
    BitVec.ofNat 64 ll + 18446744073709551612#64 = BitVec.ofNat 64 (lbOf len) := by
  unfold lbOf
  rw [hll, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  have e1 : (BitVec.ofNat 64 ll).toNat = ll := by rw [BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 (ll - 4)).toNat = ll - 4 := by rw [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_add, e1, e2, show (18446744073709551612#64 : Word).toNat = 18446744073709551612 from rfl,
    show ll + 18446744073709551612 = (ll - 4) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- **At label 71** with the values: `PB`, `log_bytecode` in `x9`, the minimum heights. -/
def PBF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PB env top ret regs m R M ∧ R .x9 = BitVec.ofNat 64 (lbOf bc.len) ∧ FL top M

/-- **At `reserve`'s call** with the values: `PA`, `log_bytecode` in `x9`, the minimum heights. -/
def PAF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PA env top ret regs m R M ∧ R .x9 = BitVec.ofNat 64 (lbOf bc.len) ∧ FL top M

set_option rv_sym.heap true in
/-- **From label 48** (pc 96) to label 71 (pc 142): `log_bytecode` checked (`Err(15)` past `30`, the guard false),
    else the guard, `log_bytecode` in `x9`, the minimum heights stored. -/
theorem hdOkF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List Word} {ll : Nat}
    (hk : ∀ r' m', HoldsT.post env (PostF env bc rows) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m)
    (hll : log2StrictRust (BitVec.ofNat 64 bc.len) = some ll) (hl64 : ll < 64)
    (hlm : 1#64 ≤ regs .x12 ∧ regs .x12 ≤ 30#64)
    (h142 : Guard bc.len (regs .x12) rows → ∀ R M, PBF env top ret regs m bc R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709551072#64 → ER regs R → R .x13 = BitVec.ofNat 64 ll →
      Mem env ret top regs m M → (rows.all fun r ↦ r ≤ 1#64 <<< 30) = true →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 hE r13 hM hall
  have htl := hW.top_le
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  obtain ⟨e10, e11, e12, e14, e20, hE⟩ := hE
  replace hE := fun _ : True => hE
  rv_introT r2
  rv_symT hp stop [142, 174] with [hL]
  all_goals
    obtain ⟨e8, e9, e18, e19, e21, e22, e23, e24, e25, e26, e27⟩ := hE trivial
    have hH : HiT regs R := ⟨e23, e24, e25, e26, e27⟩
  · have hc : ¬ R .x13 + 18446744073709551612#64 < 31#64 := BitVec.not_lt.2 hc
    rw [r13] at hc
    have hng : ¬ Guard bc.len (regs .x12) rows := by
      rintro ⟨ll', hl', -, -, -, h4, h5⟩
      rw [hll, Option.some.injEq] at hl'
      subst hl'
      exact hc ((lb_iff hl64).2 ⟨h4, h5⟩)
    obtain ⟨hM', hP⟩ := errPostF (v := 15#64) h2 hlim hpre (hM trivial) hng
    rw [← e10] at hM' hP
    exact retOkG hp hL hk hW hlim h16 _ _ (by rw [Tactic.rf_get_x2]) hM' hP
  all_goals
    have hb := (lb_iff hl64).1 (by rw [← r13]; exact hc_1)
    refine h142 ⟨ll, hll, hlm.1, hlm.2, hall, hb.1, hb.2⟩ _ _ ⟨⟨by rw [Tactic.rf_get_x2], ?_,
      by rw [Tactic.rf_get_x14, e14], by rw [Tactic.rf_get_x20, e20],
      hH.of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24]) (by rw [Tactic.rf_get_x25])
        (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]),
      by bmf; exact hM trivial, ⟨by rdf; exact e11, by rdf; exact e10, by rdf; exact e12⟩⟩,
      by rw [Tactic.rf_get_x9, r13]; exact lb_val hll hl64 hb.1,
      ⟨by rdf, by rdf, by rdf, by rdf, by rdf, by rdf⟩⟩
    rw [Tactic.rf_get_x21, ← e14]
  · have := BitVec.lt_def.1 hc
    rw [show (6#64 : Word).toNat = 6 from rfl] at this
    rw [Nat.min_eq_left (by omega)]; simp
  · have := BitVec.le_def.1 hc
    rw [show (6#64 : Word).toNat = 6 from rfl] at this
    rw [Nat.min_eq_right (by omega)]

set_option rv_sym.heap true in
/-- **From label 71** (pc 142) to `reserve`'s call (pc 218), with the values (`BuildLayoutT.al_ok`). -/
theorem alOkF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH : Nat} (hnA : 544 + needA ≤ need) (hnH : 544 + needH ≤ need)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h218 : ∀ R M, PAF env top ret regs m bc R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 218, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PBF env top ret regs m bc R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨r2, r21, r14, r20, hH, hM, hF⟩, r9, hFL⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hn0 := hM.1.2.1
  have hc6 : min (regs .x14).toNat 6 ≤ 6 := Nat.min_le_right _ _
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  replace hF : True → FV top regs M := fun _ => hF
  replace hH : True → HiT regs R := fun _ => hH
  replace hFL : True → FL top M := fun _ => hFL
  rv_introT r2
  rv_symT hp stop [218] with [hL, hnA, hnH] using [halloc, hhe]
  all_goals
    have hcn : (BitVec.ofNat 64 (min (regs .x14).toNat 6)).toNat = min (regs .x14).toNat 6 := by
      rw [BitVec.toNat_ofNat]; omega
    have es : (R .x21 <<< 3).toNat = 8 * min (regs .x14).toNat 6 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, r21, hcn]; omega
  · have h0 : R .x14 = 0#64 := ‹_›
    have hc0 : min (regs .x14).toNat 6 = 0 := by rw [← r14, h0]; rfl
    obtain ⟨f1, f2, f3⟩ := hF trivial
    refine h218 _ _ ⟨⟨0, 8, rfl, rfl, by rw [Tactic.rf_get_x11, r21, hc0], by rw [Tactic.rf_get_x21, r21, hc0], by
      rw [Tactic.rf_get_x22]; apply BitVec.eq_of_toNat_eq; rw [es, hc0]; rfl, by rw [Tactic.rf_get_x20, r20],
      by rw [Tactic.rf_get_x8, r14], (hH trivial).of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24])
        (by rw [Tactic.rf_get_x25]) (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]),
      by bmf; exact hM trivial, ⟨by rdf; exact f1, by rdf; exact f2, by rdf; exact f3⟩, by rdf, by rdf,
      by rdf, hc0.symm, by decide, .inl rfl⟩, by rw [Tactic.rf_get_x9]; exact r9, ?_⟩
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hFL trivial
    exact ⟨by rdf; exact g0, by rdf; exact g1, by rdf; exact g2, by rdf; exact g3, by rdf; exact g4, by rdf; exact g5⟩
  · rw [es]; omega
  · have hm1 := Mem.callF hlim (hM trivial) hret1_14 hret1_19 hret1_15
    have hnm := (hM trivial).next_le
    obtain ⟨f1, f2, f3⟩ := hF trivial
    refine h218 _ _ ⟨⟨min (regs .x14).toNat 6, (r1 .x10).toNat, rfl, rfl, by rw [Tactic.rf_get_x11, r21],
      by rw [Tactic.rf_get_x21, r21], by
      rw [Tactic.rf_get_x22]; apply BitVec.eq_of_toNat_eq; rw [es, BitVec.toNat_ofNat]; omega,
      by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x8, r14],
      (hH trivial).of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24])
        (by rw [Tactic.rf_get_x25]) (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]),
      by bmf; exact hm1.1, ⟨?_, ?_, ?_⟩, by rdf; rw [r21], by rdf; simp, by rdf, rfl, (r1 .x10).isLt,
      .inr ⟨by omega, by nxf; omega, hret1_17⟩⟩, by rw [Tactic.rf_get_x9]; exact r9, ?_⟩
    · rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact f1
    · rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact f2
    · rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact f3
    · obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hFL trivial
      exact ⟨by rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact g0,
        by rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact g1,
        by rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact g2,
        by rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact g3,
        by rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact g4,
        by rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact g5⟩

end Rv64mc.Proof.Layout.BuildLayoutF
