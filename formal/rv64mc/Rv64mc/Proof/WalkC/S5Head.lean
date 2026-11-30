/-
  Rv64mc.Proof.WalkC.S5Head

  The head of `walk`'s combined part `S5C` (template labels 285 to 337), `WalkB.s5aB`, `WalkB.hdB` and `WalkB.nxB`
  re-run with the functional fact carried (`WalkW.s5aW`, `WalkW.nxW`): from `I285C`, `table_sumcheck`'s `Err` to
  `X192C` (the whole run fails, `f285s_err`), else the frame's stores to the loop head with no row done (`OInvC`,
  `FL` from `F285s`: the claims robust to the spare capacity by `Sep5`, `CCsS.ofSep`); the loop head (which stores
  nothing) to label 382 (`I382C`: every row read, `tableClaims_take`), the reserve or the inner loop's setup
  (`RowIC`); the next row (one frame store) to the loop head or label 382.

  ## Main results

  * `FLw.ks`, `foC`, `s5aC`, `hdC`, `nxC`
-/

import Rv64mc.Proof.WalkC.S5Defs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 Rl H5 RowsS OInv N321 RowI I382 X192 sh48)
open Rv64mc.Proof.WalkW (InvW Gh GhOk BusOk Rest RunEq Sep5 W5F CCs kPub KS f285s_ok f285s_err X192W)
open Rv64mc.Proof.WalkW.S5P (PW)
open Rv64mc.Proof.WalkB (OInvB N321B RowIB I382B SB5 XL5 cb5 wPre5 ColFit5 cbA colFit_of colFit_keep claimW
  rowsW_words wOf_pos wPre5_le relink)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`FLw` kept** by a memory `KS` to the state (no store below `NEXT`, at or above `top`, on `PW`). -/
theorem FLw.ks {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word} {Ms M X : MachineState}
    {c0 q0 rq rn c q l : Word} {cs : List (List E × List E) → List ColumnClaim}
    (h : FLw env bc pi pf top Ms c0 q0 rq rn cs c q l M) (hks : KS env top M X) :
    FLw env bc pi pf top Ms c0 q0 rq rn cs c q l X := by
  obtain ⟨g, bus, evs, tk, hR, hgo, hbo, hsep, hel, hw, hcc⟩ := h
  exact ⟨g, bus, evs, tk, hR, hgo, hbo, hsep, hel, fun b hb => (hks.fw b hb).trans (hw b hb),
    hcc.keep ⟨hks.ag.next, fun b hb _ => hks.ag.below b hb, hks.ag.above, hks.fw⟩⟩

/-- **`FL` with no row done**, at a state `KS` to the first, holding the claims' header. -/
theorem foC {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word} {Ms F : MachineState}
    {c0 q0 rq rn l : Word} {g : Gh} {bus : Model.BusResultRust} {evs : List (List E × List E)}
    {t' : Model.TState}
    (hR : RunEq bc pi pf (kPub pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus evs) t')
    (hT : TranscriptAt env Ms (tr top) t') (hgo : GhOk bc g) (hbo : BusOk g.layout bc bus)
    (hcc : CCs env Ms q0 l bus.claims) (hsep : Sep5 env bc top Ms c0 q0 rq rn g bus evs) (hel : evs.length < 2 ^ 63)
    (hks : KS env top Ms F) (w0 : F.getMem (top + 18446744073709551320#64) = c0)
    (w1 : F.getMem (top + 18446744073709551328#64) = q0) (w2 : F.getMem (top + 18446744073709551336#64) = l) :
    FL env bc pi pf top Ms c0 q0 rq rn (fun evs => Model.tableClaimsRust (evs.take 0)) F := by
  unfold FL
  rw [w0, w1, w2]
  refine FLw.ks ⟨g, bus, evs, t', ⟨hR, hT⟩, hgo, hbo, hsep, hel, fun _ _ => rfl, ?_⟩ hks
  simp only [List.take_zero]
  simpa [Model.tableClaimsRust] using CCsS.ofSep hsep hcc

set_option hygiene false in
/-- One frame store of `St5.frame`, its side goals closed. -/
local macro "s5f" : tactic => `(tactic| refine WalkT.St5.frame ?_ hC hH hlim (by tn) (by tn)
  (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  (by unfold WalkT.W5; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- One frame store of `KS.st`, its side goals closed. -/
local macro "ksf" : tactic => `(tactic| refine WalkW.KS.st ?_ hnx hlim (by tn) (by tn)
  (by unfold PW; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- Two addresses apart, as numbers. -/
local macro "nea" : tactic => `(tactic| (apply Tactic.ne_of_toNat; first
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | omega))

/-- **The head of `S5C`**: from `I285C` at label 285 to the error exit (`X192C`) or the loop head with no row done,
    the first state's facts `SB5` given. -/
theorem s5aC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (g192 : Goes env p i Q ret top rest regs m 384 (X192C bc pi pf))
    (gL : ∀ (c0 q0 rq rn : Word) (Ms : MachineState) (La : Model.LayoutRust) (bcL : Model.BytecodeRust),
      H5 env top regs m Ms c0 q0 → RowsS env Ms c0 q0 rq rn → SB5 env top regs m Ms c0 q0 rq rn La bcL →
      Goes env p i Q ret top rest regs m 652 (OInvC Ms c0 q0 rq rn La 0 bc pi pf)) :
    Goes env p i Q ret top rest regs m 570 (I285C bc pi pf) := by
  intro R M ⟨⟨⟨⟨⟨hR, h8, hB, hO⟩, h22, hLS, hW3, hCl, hRows⟩, hSP, hNX, hLM⟩, hH, hHB⟩, hF⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  have htl := top.isLt
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hS := hC.hS
  have hx8 : env.stackLimit.toNat ≤ (R .x8).toNat ∧ (R .x8).toNat + 80 ≤ 0xc0000000 := by
    rw [h8]; rcases hC.wS with ⟨-, h⟩ | h <;> simp only [Layouts.ResultSummary.byteSize] at h <;>
      exact ⟨by omega, by omega⟩
  have hx8a : (R .x8).toNat % 8 = 0 := by rw [h8]; exact hC.aS
  clear hS
  have hS5 : St5 env ret top regs m M (R .x23) (M.getMem (top + 18446744073709550496#64)) M (R .x23)
      (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550464#64)) :=
    ⟨hB, WalkT.Rl.refl, hCl, .inr (.inl ⟨rfl, rfl⟩), hH.1⟩
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hnx := hnM
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have h328 : M.getMem (tr top + 328#64) = regs .x13 := hB.2.2.2
  have hX := PLift.up (And.intro hS5 (And.intro hRows (And.intro hH (And.intro hSP (And.intro hNX
    (And.intro hLM hHB))))))
  have hY := PLift.up (And.intro hF (And.intro hpO h328))
  clear hB hO hLS hW3 hCl hRows hS5 hSP hNX hLM hHB hF hpO h328
  rv_introT hR'
  rv_symT hp stop [652, 384] with [hlim]
  · obtain ⟨hS5, -, hH, -⟩ := hX.down
    refine g192 _ _ ⟨?_, ?_⟩
    · rw [h8]
      exact WalkT.x192_err hS5 hH hC hlim rfl
    · rw [h8]
      exact WalkW.S2P.retW_err3 (f285s_err hY.down.1 hc)
  · obtain ⟨hS5, hRw, hH, hSP, hNX, hLM, hHB⟩ := hX.down
    obtain ⟨hF, -, -⟩ := hY.down
    obtain ⟨M0, hb0, hr⟩ := hRw hc
    have hRS := WalkT.rowsS_of hb0 hr
    have e1 : vecPtr M (top + 18446744073709551056#64) = M.getMem (top + 18446744073709551064#64) := by
      simp only [vecPtr, Layouts.Vec.ptr, BitVec.add_assoc]; rfl
    have e2 : vecLen M (top + 18446744073709551056#64) = M.getMem (top + 18446744073709551072#64) := by
      simp only [vecLen, Layouts.Vec.len, BitVec.add_assoc]; rfl
    rw [e1, e2] at hRS
    obtain ⟨g, bus, evs, t', hRun, hT, hgo, hbo, hcc, hsep, hel⟩ := f285s_ok hF hc
    rw [e1, e2] at hsep
    obtain ⟨La, bcL, hOk, hRk, hBL, hK⟩ := hHB
    obtain ⟨l', bc', hB', hOk', -, hood, hcf, hrw⟩ := hLM
    obtain ⟨hG, hRW⟩ := hrw hc
    obtain ⟨es, eh⟩ := WalkB.relink hBL hB' hOk hOk'
    have hSB : SB5 env top regs m M (R .x23) (M.getMem (top + 18446744073709550496#64))
        (M.getMem (top + 18446744073709551064#64)) (M.getMem (top + 18446744073709551072#64)) La bcL := by
      refine ⟨hOk, hRk, hK, ?_, ?_, hG, hSP, hS5.base.2.2.2, hNX, hS5.base.1.1.1⟩
      · unfold WalkB.RowsW at hRW ⊢
        rw [e1, e2, ← eh] at hRW
        exact hRW
      · unfold WalkB.OodW at hood ⊢; rw [es]; exact hood
    have hfit : ∀ j, j < (M.getMem (top + 18446744073709550464#64)).toNat →
        ColFit5 La M (M.getMem (top + 18446744073709550496#64) + BitVec.ofNat 64 (48 * j)) :=
      fun j hj => colFit_of hBL hOk.ok (hcf.2 j hj)
    have hl4 := hcf.1
    have hbelow : ∀ j, j < (M.getMem (top + 18446744073709550464#64)).toNat → ∀ o, o + 8 ≤ 48 →
        (M.getMem (top + 18446744073709550496#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o).toNat + 8 ≤
          (env.next M).toNat := fun j hj o ho => by
      obtain ⟨e, b⟩ := claimW hS5 hj ho
      rw [e]; exact b
    refine gL _ _ _ _ M La bcL hH hRS hSB _ _ ⟨⟨⟨rfl, h8, h22, rfl,
      by rw [Nat.mul_zero]; exact (BitVec.add_zero _).symm, by decide, Nat.zero_le _, ?_, ?_, ?_, R .x23,
      M.getMem (top + 18446744073709550496#64), M.getMem (top + 18446744073709550464#64), ?_,
      rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, foC hRun hT hgo hbo hcc hsep hel ?ks ?_ ?_ ?_⟩
    case ks =>
      repeat ksf
      exact WalkW.KS.refl
    all_goals simp (config := { decide := true }) only [MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true, sh48]
    · repeat s5f
      exact hS5
    · exact hl4
    · refine ⟨?_, ?_, fun j hj => ?_, fun k hk => ?_⟩
      · have := hG
        unfold Ground at this ⊢
        simp (config := { decide := true }) only [tr, MachineState.getMem_setMem_ne, ne_eq,
          BitVec.add_right_inj, not_false_eq_true]
        exact this
      · unfold Env.next
        simp (disch := nea) only [MachineState.getMem_setMem_ne]
        omega
      · refine colFit_keep (hfit j hj) ?_ ?_
        · have hb := hbelow j hj 16 (by omega)
          generalize M.getMem (top + 18446744073709550496#64) + BitVec.ofNat 64 (48 * j) + 16#64 = b at hb ⊢
          simp (disch := nea) only [MachineState.getMem_setMem_ne]
        · have hb := hbelow j hj 24 (by omega)
          generalize M.getMem (top + 18446744073709550496#64) + BitVec.ofNat 64 (48 * j) + 24#64 = b at hb ⊢
          simp (disch := nea) only [MachineState.getMem_setMem_ne]
      · interval_cases k <;>
        simp (config := { decide := true }) only [cbA, cb5, List.getD_cons_zero, List.getD_cons_succ,
          Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, MachineState.getMem_setMem_eq,
          MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true]

/-- **The loop head's exit row**: the rows' end reached after `k` rows means `k` is the rows' count. -/
theorem k_eq {Ms : MachineState} {c0 q0 rq rn : Word} (hRS : RowsS env Ms c0 q0 rq rn) {k : Nat}
    (hkn : k ≤ rn.toNat) (hk6 : k < 6)
    (h : rq + BitVec.ofNat 64 (48 * k) = rq + BitVec.ofNat 64 (48 * rn.toNat)) : k = rn.toNat := by
  have hnl := (env.next Ms).isLt
  rcases hRS.2 with h0 | ⟨-, -, h2, -⟩
  · omega
  · have e := congrArg BitVec.toNat h
    rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at e
    omega

/-- **Every row's claims** where the rows done are the rows' count. -/
theorem fl_all {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word} {Ms M : MachineState}
    {c0 q0 rq rn : Word} {k : Nat}
    (h : FL env bc pi pf top Ms c0 q0 rq rn (fun evs => Model.tableClaimsRust (evs.take k)) M)
    (hk : k = rn.toNat) : FL env bc pi pf top Ms c0 q0 rq rn Model.tableClaimsRust M := by
  obtain ⟨g, bus, evs, tk, hR, hgo, hbo, hsep, hel, hw, hcc⟩ := h
  have hrows := (hsep Ms WalkT.Rl.refl fun _ _ => rfl).2.1
  have e : rn.toNat = evs.length := by
    rw [hrows.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨g, bus, evs, tk, hR, hgo, hbo, hsep, hel, hw, ?_⟩
  have et := WalkW.tableClaims_take (evs := evs) (k := k) (.inr (by omega))
  simp only at hcc
  rw [et] at hcc
  exact hcc

/-- **The loop head** (label 326): the rows done to label 382; else row `k`'s values read, to the reserve (label
    372) when the claims' spare capacity is short, or on to label 338. The head stores nothing. -/
theorem hdC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {Ms : MachineState}
    {c0 q0 rq rn : Word} {La : Model.LayoutRust} {bcL : Model.BytecodeRust} (hRS : RowsS env Ms c0 q0 rq rn)
    (hSB : SB5 env top regs m Ms c0 q0 rq rn La bcL) {k : Nat}
    (gX : Goes env p i Q ret top rest regs m 764 (I382C Ms c0 q0 rq rn La bc pi pf))
    (gR : Goes env p i Q ret top rest regs m 744
      (RowIC Ms c0 q0 rq rn La k k (fun c l v => c.toNat < l.toNat + v.toNat) bc pi pf))
    (gP : Goes env p i Q ret top rest regs m 676
      (RowIC Ms c0 q0 rq rn La k (k + 1) (fun c l v => l.toNat + v.toNat ≤ c.toNat) bc pi pf)) :
    Goes env p i Q ret top rest regs m 652 (OInvC Ms c0 q0 rq rn La k bc pi pf) := by
  intro R M ⟨⟨⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, c, q, l, hS, h18, h25, hc8, hd0, hd8, h90⟩, hlb,
    hXL⟩, hF⟩
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have hsh : (BitVec.ofNat 64 k <<< 3).toNat = 8 * k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have kr : ¬ R .x27 = M.getMem (top + 18446744073709550488#64) → k < rn.toNat := fun h =>
    Nat.lt_of_le_of_ne hkn fun e => h (by rw [h27, h88, e])
  have kx : R .x27 = M.getMem (top + 18446744073709550488#64) → k = rn.toNat := fun h =>
    k_eq hRS hkn hk6 (by rw [← h27, ← h88]; exact h)
  have e40 : R .x27 + 40#64 = rq + BitVec.ofNat 64 (48 * k + 40) := by
    rw [h27, BitVec.add_assoc, BitVec.ofNat_add]
  have e32 : R .x27 + 32#64 = rq + BitVec.ofNat 64 (48 * k + 32) := by
    rw [h27, BitVec.add_assoc, BitVec.ofNat_add]
  have hend := hW.heapEnd_le
  have hna : 0xa0000000 + 8 ≤ env.stackLimit.toNat := by have := hW.nextAddr_ge; have := hlay.2.2.2; omega
  have hnMs := hS.rel.1
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  have hlc := hS.cl.2.1
  have hwk : ∀ o, o + 8 ≤ 48 → k < rn.toNat → _ := fun o ho hk => WalkT.RowsS.word (k := k) (o := o) hRS hS.rel hk ho
  have hvn := (rowsW_words hSB.rows hk6).2
  have e8k : BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := by
    apply BitVec.eq_of_toNat_eq; rw [hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcbk := hXL.cb k hk6
  have hX := PLift.up (And.intro hS hXL)
  have hY := PLift.up hF
  clear hS hXL hF
  rv_introT hR'
  rv_symT hp stop [764, 642, 744, 676] with [hlim]
  all_goals try (
    have hkr : k < rn.toNat := by first | exact kr hc | exact kr hc_1
    obtain ⟨w1, w2, w3, w4, -⟩ := hwk 40 (by omega) hkr
    obtain ⟨v1, -, -, -, -⟩ := hwk 32 (by omega) hkr
    first
      | (rw [e40, inWindow_iff]; omega)
      | (rw [e40]; omega)
      | (rw [e32, inWindow_iff]; omega)
      | (rw [e32]; omega)
      | (rw [h19, BitVec.toNat_add, BitVec.toNat_add, hsh, BitVec.toNat_ofNat]; omega))
  on_goal 2 => (rw [h19, inWindow_iff, BitVec.toNat_add, BitVec.toNat_add, hsh, BitVec.toNat_ofNat]; omega)
  · obtain ⟨hS, hXL⟩ := hX.down
    refine gX _ _ ⟨⟨⟨rfl, h8, h22, h28, h30, c, q, l, hS, h18, h25, hc8, hd0, hd8⟩, ?_,
      hXL.mono (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) _)⟩,
      fl_all hY.down (kx hc)⟩
    have := wPre5_le (k := k) (by omega)
    omega
  all_goals
    have hkr : k < rn.toNat := kr hc_1
    obtain ⟨-, -, -, -, k40⟩ := hwk 40 (by omega) hkr
    obtain ⟨-, -, -, -, k32⟩ := hwk 32 (by omega) hkr
  · obtain ⟨hS, hXL⟩ := hX.down
    refine gR _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, hk6, hkr, h88, h28, h30, ?_, ?_, ?_, c, q, l, hS, ?_, ?_, hc8, hd0, hd8,
      ?_⟩, ?_, hlb, hXL⟩, hY.down⟩
    all_goals simp only [Tactic.rf]
    on_goal 10 =>
      have := BitVec.lt_def.1 hc
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [hc8, h18]; exact hlc)), hc8, h18] at this
      omega
    exacts [h8, h22, h19, h27, by rw [e40]; exact k40, by rw [e32]; exact k32,
      Nat.lt_of_le_of_lt (Nat.zero_le _) (BitVec.lt_def.1 hc), h18, h25, by rw [h19, e8k]; exact hcbk]
  · rw [e40, k40] at hc
    rw [hc] at hvn
    have := wOf_pos hk6
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hvn
    omega
  · obtain ⟨hS, hXL⟩ := hX.down
    refine gP _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, hk6, hkr, h88, h28, h30, ?_, ?_, ?_, c, q, l, hS, ?_, ?_, hc8, hd0, hd8,
      ?_⟩, ?_, hlb, hXL.mono (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) _)⟩,
      hY.down⟩
    all_goals simp only [Tactic.rf]
    on_goal 10 =>
      have := BitVec.le_def.1 hc_2
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [hc8, h18]; exact hlc)), hc8, h18] at this
      omega
    exacts [h8, h22, h19, h27, by rw [e40]; exact k40, by rw [e32]; exact k32,
      Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h), h18, h25, by rw [h19, e8k]; exact hcbk]

/-- **`FL` after the next row's length stored** (`sp + 0x3d8`). -/
theorem fl_len {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word} {Ms M : MachineState}
    {c0 q0 rq rn l : Word} {cs : List (List E × List E) → List ColumnClaim}
    (h : FLw env bc pi pf top Ms c0 q0 rq rn cs (M.getMem (top + 18446744073709551320#64))
      (M.getMem (top + 18446744073709551328#64)) l M)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    FL env bc pi pf top Ms c0 q0 rq rn cs (M.setMem (top + 18446744073709551336#64) l) := by
  have htl := top.isLt
  have hks : KS env top M (M.setMem (top + 18446744073709551336#64) l) :=
    WalkW.KS.st WalkW.KS.refl hnx hlim (by tn) (by tn) (by unfold PW; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have h' := h.ks hks
  unfold FL
  have w1 : (M.setMem (top + 18446744073709551336#64) l).getMem (top + 18446744073709551320#64) =
      M.getMem (top + 18446744073709551320#64) := by
    simp (config := { decide := true }) only [MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj,
      not_false_eq_true]
  have w2 : (M.setMem (top + 18446744073709551336#64) l).getMem (top + 18446744073709551328#64) =
      M.getMem (top + 18446744073709551328#64) := by
    simp (config := { decide := true }) only [MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj,
      not_false_eq_true]
  rw [w1, w2, MachineState.getMem_setMem_eq]
  exact h'

/-- **The next row** (labels 321 to 325): from `N321C` at `k` to the loop head at `k + 1`, or after the sixth row to
    label 382. -/
theorem nxC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) {Ms : MachineState}
    {c0 q0 rq rn : Word} {La : Model.LayoutRust} (hH : H5 env top regs m Ms c0 q0) {k : Nat}
    (gL : Goes env p i Q ret top rest regs m 652 (OInvC Ms c0 q0 rq rn La (k + 1) bc pi pf))
    (gX : Goes env p i Q ret top rest regs m 764 (I382C Ms c0 q0 rq rn La bc pi pf)) :
    Goes env p i Q ret top rest regs m 642 (N321C Ms c0 q0 rq rn La k bc pi pf) := by
  intro R M ⟨⟨⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, c, q, l, hS, h18, h25, hc8, hd0, h90⟩, hlb, hXL⟩,
    hF⟩
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  have hF' := fl_len hF hnx hlim
  clear hF
  have hXq := hXL
  rw [hd0, h18] at hXq
  have hXL' := WalkB.XL5.frame (a := top + 18446744073709551336#64) (v := R .x18) hXq hS hlim (by tn) (by tn)
    (.inr (by tn))
  clear hXq
  have hX := PLift.up (And.intro hS (And.intro hXL' hF'))
  clear hS hXL hXL' hF'
  rv_introT hR'
  rv_symT hp stop [652, 764] with [hlim]
  · obtain ⟨hS, hXL, hF⟩ := hX.down
    have hk5 : k = 5 := by
      have := congrArg BitVec.toNat hc
      rw [h19] at this
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    subst hk5
    have et : (fun evs : List (List E × List E) => Model.tableClaimsRust (evs.take (5 + 1))) =
        Model.tableClaimsRust := funext fun _ => WalkW.tableClaims_take (.inl (by omega))
    rw [et] at hF
    refine gX _ _ ⟨⟨⟨rfl, h8, h22, ?_, ?_, c, q, l, ?_, h18, h25, ?_, ?_, ?_⟩, ?_, ?_⟩, hF⟩
    on_goal 3 => s5f; exact hS
    all_goals simp (config := { decide := true }) only [MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true]
    · exact h28
    · exact h30
    · exact hc8
    · exact hd0
    · exact h18
    · have := hlb; rw [show wPre5 (5 + 1) = 153 from rfl] at this; omega
    · rw [← h18] at hXL; rw [hd0]; exact hXL
  · obtain ⟨hS, hXL, hF⟩ := hX.down
    have hk5 : k + 1 < 6 := by
      refine Nat.lt_of_le_of_ne hk6 fun h => hc ?_
      obtain rfl : k = 5 := by omega
      rw [h19]; rfl
    refine gL _ _ ⟨⟨⟨rfl, h8, h22, ?_, ?_, hk5, hkn, ?_, ?_, ?_, c, q, l, ?_, h18, h25, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩,
      hF⟩
    on_goal 6 => s5f; exact hS
    all_goals simp (config := { decide := true }) only [Tactic.rf, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true]
    · rw [h19]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [h27, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exacts [h88, h28, h30, hc8, hd0, h18, h90, hlb, by rw [← h18] at hXL; rw [hd0]; exact hXL]

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.s5aC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s5aC

/-- info: 'Rv64mc.Proof.WalkC.hdC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.hdC

/-- info: 'Rv64mc.Proof.WalkC.nxC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.nxC
