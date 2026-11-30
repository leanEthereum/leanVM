/-
  Rv64mc.Proof.WalkB.S5Head

  The head of `walk`'s part `S5X` with no abort (template labels 285 to 337), `WalkT.s5a`, `WalkT.hd` and `WalkT.nx`
  re-run with `XL5` and the claims' count carried: from `I285X`, `table_sumcheck`'s `Err` to `X192`, else the frame's
  stores (the six column offsets among them) to the loop head with no row done (`OInvB`); the loop head to label 382
  (`I382B`), the reserve (label 372) or the inner loop's setup (label 338) with row `k`'s first column in `s4`, the
  branch to the next row on a row with no values refuted (`RowsW`: row `k` has `TABLE_WIDTHS[k]` values); the next
  row (labels 321 to 325) to the loop head or label 382.

  ## Main definitions

  * `OInvB`, `N321B`, `RowIB`, `I382B`

  ## Main results

  * `XL5.frame`, `XL5.heap`, `rowsW_words`, `s5aB`, `hdB`, `nxB`
-/

import Rv64mc.Proof.WalkB.S5Defs

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 Rl H5 RowsS OInv N321 RowI I382 X192 I285 sh48)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The cuts -/

/-- **The loop head with no abort**, `k` rows done: `OInv`, the claims' length (`sp + 0x3d8`) at most `4` and the
    widths before row `k`, `XL5` of the claims (pointer `sp + 0x3d0`) within a clone per claim and a reserve per
    row. -/
def OInvB (Ms : MachineState) (c0 q0 rq rn : Word) (L : Model.LayoutRust) (k : Nat) : Inv :=
  fun env ret top regs m R M =>
  OInv Ms c0 q0 rq rn k env ret top regs m R M ∧
    (M.getMem (top + 18446744073709551336#64)).toNat ≤ 4 + wPre5 k ∧
    XL5 env top L (M.getMem (top + 18446744073709551328#64)) (M.getMem (top + 18446744073709551336#64))
      ((env.next Ms).toNat + (cC5 * (M.getMem (top + 18446744073709551336#64)).toNat + cR5 * k)) M

/-- **Row `k` done with no abort**: `N321`, the claims' length (`s2`) at most `4` and the widths to row `k`'s end,
    `XL5` within `k + 1` reserves. -/
def N321B (Ms : MachineState) (c0 q0 rq rn : Word) (L : Model.LayoutRust) (k : Nat) : Inv :=
  fun env ret top regs m R M =>
  N321 Ms c0 q0 rq rn k env ret top regs m R M ∧ (R .x18).toNat ≤ 4 + wPre5 (k + 1) ∧
    XL5 env top L (M.getMem (top + 18446744073709551328#64)) (R .x18)
      ((env.next Ms).toNat + (cC5 * (R .x18).toNat + cR5 * (k + 1))) M

/-- **Row `k` started with no abort**: `RowI`, row `k`'s first column in `s4`, the claims' length at most `4` and the
    widths before row `k`, `XL5` within `r` reserves. -/
def RowIB (Ms : MachineState) (c0 q0 rq rn : Word) (L : Model.LayoutRust) (k r : Nat)
    (P : Word → Word → Word → Prop) : Inv := fun env ret top regs m R M =>
  RowI Ms c0 q0 rq rn k P env ret top regs m R M ∧ R .x20 = BitVec.ofNat 64 (cb5 k) ∧
    (M.getMem (top + 18446744073709551336#64)).toNat ≤ 4 + wPre5 k ∧
    XL5 env top L (M.getMem (top + 18446744073709551328#64)) (M.getMem (top + 18446744073709551336#64))
      ((env.next Ms).toNat + (cC5 * (M.getMem (top + 18446744073709551336#64)).toNat + cR5 * r)) M

/-- **The column claims done with no abort** (label 382): `I382`, at most `157` claims, `XL5` within six reserves. -/
def I382B (Ms : MachineState) (c0 q0 rq rn : Word) (L : Model.LayoutRust) : Inv := fun env ret top regs m R M =>
  I382 Ms c0 q0 rq rn env ret top regs m R M ∧ (M.getMem (top + 18446744073709551336#64)).toNat ≤ 157 ∧
    XL5 env top L (M.getMem (top + 18446744073709551328#64)) (M.getMem (top + 18446744073709551336#64))
      ((env.next Ms).toNat + (cC5 * (M.getMem (top + 18446744073709551336#64)).toNat + cR5 * 6)) M

/-! ## `XL5` across stores -/

/-- The claims' words lie below `NEXT`. -/
theorem claimW {ret top : Word} {regs : Reg → Word} {m Ms M : MachineState} {c0 q0 c q l : Word}
    (h : St5 env ret top regs m Ms c0 q0 M c q l) {j o : Nat} (hj : j < l.toNat) (ho : o + 8 ≤ 48) :
    (q + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o).toNat = q.toNat + 48 * j + o ∧
      q.toNat + 48 * j + o + 8 ≤ (env.next M).toNat := by
  have hl := h.cl.2.1
  obtain ⟨ea, -, h2, -⟩ := h.win (j := j) (o := o) (by omega) ho
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨ea, ?_⟩
  have : 48 * j + o + 8 ≤ 48 * c.toNat := by omega
  omega

/-- **`XL5` across a store into the frame** apart from the ground word and the column offsets. -/
theorem XL5.frame {ret top : Word} {regs : Reg → Word} {m Ms M : MachineState} {c0 q0 c q l a v : Word}
    {L : Model.LayoutRust} {n : Nat} (h : XL5 env top L q l n M) (hS : St5 env ret top regs m Ms c0 q0 M c q l)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hlo : top.toNat - 1264 ≤ a.toNat)
    (htr : a.toNat ≠ top.toNat - 1112) (hcb : a.toNat + 8 ≤ top.toNat - 528 ∨ top.toNat - 480 ≤ a.toNat) :
    XL5 env top L q l n (M.setMem a v) := by
  have hlay := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  have ne : ∀ b : Word, b.toNat ≠ a.toNat → (M.setMem a v).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hb)
  refine h.keep (by unfold Env.next; rw [ne _ (by omega)]; exact h.nx) (ne _ (by
    rw [show (tr top).toNat = top.toNat - 1112 by tn]; omega)) (fun k hk => ne _ (by
      rw [BitVec.toNat_add, show (top + 18446744073709551088#64).toNat = top.toNat - 528 by tn, BitVec.toNat_ofNat]
      omega)) fun j hj => ⟨ne _ ?_, ne _ ?_⟩
  · obtain ⟨e, b⟩ := claimW hS (o := 16) hj (by omega)
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e]; omega
  · obtain ⟨e, b⟩ := claimW hS (o := 24) hj (by omega)
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, e]; omega

/-- **`XL5` across a store into the claims' buffer** at element `j` (not below the length) and offset `o`. -/
theorem XL5.heap {ret top : Word} {regs : Reg → Word} {m Ms M : MachineState} {c0 q0 c q l v : Word}
    {L : Model.LayoutRust} {n : Nat} (h : XL5 env top L q l n M) (hS : St5 env ret top regs m Ms c0 q0 M c q l)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) {j o : Nat} (hj : j < c.toNat) (hl : l.toNat ≤ j)
    (ho : o + 8 ≤ 48) : XL5 env top L q l n (M.setMem (q + BitVec.ofNat 64 (48 * j + o)) v) := by
  have hlay := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  obtain ⟨ea, h1, h2, h3⟩ := hS.win hj ho
  have ne : ∀ b : Word, b.toNat ≠ q.toNat + 48 * j + o →
      (M.setMem (q + BitVec.ofNat 64 (48 * j + o)) v).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ea]; exact hb))
  refine h.keep (by unfold Env.next; rw [ne _ (by omega)]; exact h.nx) (ne _ (by
    rw [show (tr top).toNat = top.toNat - 1112 by tn]; omega)) (fun k hk => ne _ (by
      rw [BitVec.toNat_add, show (top + 18446744073709551088#64).toNat = top.toNat - 528 by tn, BitVec.toNat_ofNat]
      omega)) fun j' hj' => ⟨ne _ ?_, ne _ ?_⟩
  · obtain ⟨e, -⟩ := claimW hS (o := 16) hj' (by omega)
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e]; omega
  · obtain ⟨e, -⟩ := claimW hS (o := 24) hj' (by omega)
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, e]; omega

/-- `ColFit5` kept by a memory agreeing on the claim's two words. -/
theorem colFit_keep {L : Model.LayoutRust} {M X : MachineState} {a : Word} (h : ColFit5 L M a)
    (h16 : X.getMem (a + 16#64) = M.getMem (a + 16#64)) (h24 : X.getMem (a + 24#64) = M.getMem (a + 24#64)) :
    ColFit5 L X a :=
  ⟨by rw [h24]; exact h.1, fun q hq => by rw [h16]; rw [h24] at hq; exact h.2 q hq⟩

/-! ## The rows' words -/

/-- **Row `k`'s point length and values' count**, at the first state: `table_log_heights[k]` and
    `TABLE_WIDTHS[k]`. -/
theorem rowsW_words {Ms : MachineState} {rq : Word} {n : Nat} {L : Model.LayoutRust} (h : RowsW env Ms rq n L)
    {k : Nat} (hk : k < 6) :
    (Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 16))).toNat = L.tableLogHeights.getD k 0 ∧
      (Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 40))).toNat = Bus.BusBalB.wOf k := by
  obtain ⟨h1, h2, -⟩ := h.2 k hk
  rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, ← BitVec.ofNat_add] at h1 h2
  exact ⟨h1, h2⟩

set_option hygiene false in
/-- One frame store of `St5.frame`, its side goals closed. -/
local macro "s5f" : tactic => `(tactic| refine WalkT.St5.frame ?_ hC hH hlim (by tn) (by tn)
  (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  (by unfold WalkT.W5; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- Two addresses apart, as numbers. -/
local macro "nea" : tactic => `(tactic| (apply Tactic.ne_of_toNat; first
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | omega))

/-- **The head of `S5X`**: from `I285X` at label 285 to the error exit (`X192`) or the loop head with no row done,
    the first state's facts `SB5` given. -/
theorem s5aB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (g192 : Goes env p i Q ret top rest regs m 384 X192)
    (gL : ∀ (c0 q0 rq rn : Word) (Ms : MachineState) (La : Model.LayoutRust) (bc : Model.BytecodeRust),
      H5 env top regs m Ms c0 q0 → RowsS env Ms c0 q0 rq rn → SB5 env top regs m Ms c0 q0 rq rn La bc →
      Goes env p i Q ret top rest regs m 652 (OInvB Ms c0 q0 rq rn La 0)) :
    Goes env p i Q ret top rest regs m 570 I285X := by
  intro R M ⟨⟨⟨⟨hR, h8, hB, hO⟩, h22, hLS, hW3, hCl, hRows⟩, hSP, hNX, hLM⟩, hH, hHB⟩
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
  have hX := PLift.up (And.intro hS5 (And.intro hRows (And.intro hH (And.intro hSP (And.intro hNX
    (And.intro hLM hHB))))))
  clear hB hO hLS hW3 hCl hRows hS5 hSP hNX hLM hHB
  rv_introT hR'
  rv_symT hp stop [652, 384] with [hlim]
  · obtain ⟨hS5, -, hH, -⟩ := hX.down
    refine g192 _ _ ?_
    rw [h8]
    exact WalkT.x192_err hS5 hH hC hlim rfl
  · obtain ⟨hS5, hRw, hH, hSP, hNX, hLM, hHB⟩ := hX.down
    obtain ⟨M0, hb0, hr⟩ := hRw hc
    have hRS := WalkT.rowsS_of hb0 hr
    have e1 : vecPtr M (top + 18446744073709551056#64) = M.getMem (top + 18446744073709551064#64) := by
      simp only [vecPtr, Layouts.Vec.ptr, BitVec.add_assoc]; rfl
    have e2 : vecLen M (top + 18446744073709551056#64) = M.getMem (top + 18446744073709551072#64) := by
      simp only [vecLen, Layouts.Vec.len, BitVec.add_assoc]; rfl
    rw [e1, e2] at hRS
    obtain ⟨La, bc, hOk, hRk, hBL, hK⟩ := hHB
    obtain ⟨l', bc', hB', hOk', -, hood, hcf, hrw⟩ := hLM
    obtain ⟨hG, hRW⟩ := hrw hc
    obtain ⟨es, eh⟩ := relink hBL hB' hOk hOk'
    have hSB : SB5 env top regs m M (R .x23) (M.getMem (top + 18446744073709550496#64))
        (M.getMem (top + 18446744073709551064#64)) (M.getMem (top + 18446744073709551072#64)) La bc := by
      refine ⟨hOk, hRk, hK, ?_, ?_, hG, hSP, hS5.base.2.2.2, hNX, hS5.base.1.1.1⟩
      · unfold RowsW at hRW ⊢
        rw [e1, e2, ← eh] at hRW
        exact hRW
      · unfold OodW at hood ⊢; rw [es]; exact hood
    have hfit : ∀ j, j < (M.getMem (top + 18446744073709550464#64)).toNat →
        ColFit5 La M (M.getMem (top + 18446744073709550496#64) + BitVec.ofNat 64 (48 * j)) :=
      fun j hj => colFit_of hBL hOk.ok (hcf.2 j hj)
    have hl4 := hcf.1
    have hbelow : ∀ j, j < (M.getMem (top + 18446744073709550464#64)).toNat → ∀ o, o + 8 ≤ 48 →
        (M.getMem (top + 18446744073709550496#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o).toNat + 8 ≤
          (env.next M).toNat := fun j hj o ho => by
      obtain ⟨e, b⟩ := claimW hS5 hj ho
      rw [e]; exact b
    refine gL _ _ _ _ M La bc hH hRS hSB _ _ ⟨⟨rfl, h8, h22, rfl, by rw [Nat.mul_zero]; exact (BitVec.add_zero _).symm,
      by decide, Nat.zero_le _, ?_, ?_, ?_, R .x23,
      M.getMem (top + 18446744073709550496#64), M.getMem (top + 18446744073709550464#64), ?_,
      rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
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

/-- **The loop head with no abort** (label 326): the rows done to label 382; else row `k`'s values read, to the
    reserve (label 372) when the claims' spare capacity is short, or on to label 338; a row has values. -/
theorem hdB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {Ms : MachineState}
    {c0 q0 rq rn : Word} {La : Model.LayoutRust} {bc : Model.BytecodeRust} (hRS : RowsS env Ms c0 q0 rq rn)
    (hSB : SB5 env top regs m Ms c0 q0 rq rn La bc) {k : Nat}
    (gX : Goes env p i Q ret top rest regs m 764 (I382B Ms c0 q0 rq rn La))
    (gR : Goes env p i Q ret top rest regs m 744
      (RowIB Ms c0 q0 rq rn La k k fun c l v => c.toNat < l.toNat + v.toNat))
    (gP : Goes env p i Q ret top rest regs m 676
      (RowIB Ms c0 q0 rq rn La k (k + 1) fun c l v => l.toNat + v.toNat ≤ c.toNat)) :
    Goes env p i Q ret top rest regs m 652 (OInvB Ms c0 q0 rq rn La k) := by
  intro R M ⟨⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, c, q, l, hS, h18, h25, hc8, hd0, hd8, h90⟩, hlb,
    hXL⟩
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
  clear hS hXL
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
    refine gX _ _ ⟨⟨rfl, h8, h22, h28, h30, c, q, l, hS, h18, h25, hc8, hd0, hd8⟩, ?_,
      hXL.mono (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) _)⟩
    have := wPre5_le (k := k) (by omega)
    omega
  all_goals
    have hkr : k < rn.toNat := kr hc_1
    obtain ⟨-, -, -, -, k40⟩ := hwk 40 (by omega) hkr
    obtain ⟨-, -, -, -, k32⟩ := hwk 32 (by omega) hkr
  · obtain ⟨hS, hXL⟩ := hX.down
    refine gR _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, hk6, hkr, h88, h28, h30, ?_, ?_, ?_, c, q, l, hS, ?_, ?_, hc8, hd0, hd8,
      ?_⟩, ?_, hlb, hXL⟩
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
    refine gP _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, hk6, hkr, h88, h28, h30, ?_, ?_, ?_, c, q, l, hS, ?_, ?_, hc8, hd0, hd8,
      ?_⟩, ?_, hlb, hXL.mono (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) _)⟩
    all_goals simp only [Tactic.rf]
    on_goal 10 =>
      have := BitVec.le_def.1 hc_2
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [hc8, h18]; exact hlc)), hc8, h18] at this
      omega
    exacts [h8, h22, h19, h27, by rw [e40]; exact k40, by rw [e32]; exact k32,
      Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h), h18, h25, by rw [h19, e8k]; exact hcbk]

/-- **The next row with no abort** (labels 321 to 325): from `N321B` at `k` to the loop head at `k + 1`, or after the
    sixth row to label 382. -/
theorem nxB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) {Ms : MachineState}
    {c0 q0 rq rn : Word} {La : Model.LayoutRust} (hH : H5 env top regs m Ms c0 q0) {k : Nat}
    (gL : Goes env p i Q ret top rest regs m 652 (OInvB Ms c0 q0 rq rn La (k + 1)))
    (gX : Goes env p i Q ret top rest regs m 764 (I382B Ms c0 q0 rq rn La)) :
    Goes env p i Q ret top rest regs m 642 (N321B Ms c0 q0 rq rn La k) := by
  intro R M ⟨⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, c, q, l, hS, h18, h25, hc8, hd0, h90⟩, hlb, hXL⟩
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have hXq := hXL
  rw [hd0, h18] at hXq
  have hXL' := XL5.frame (a := top + 18446744073709551336#64) (v := R .x18) hXq hS hlim (by tn) (by tn)
    (.inr (by tn))
  clear hXq
  have hX := PLift.up (And.intro hS hXL')
  clear hS hXL hXL'
  rv_introT hR'
  rv_symT hp stop [652, 764] with [hlim]
  · obtain ⟨hS, hXL⟩ := hX.down
    have hk5 : k = 5 := by
      have := congrArg BitVec.toNat hc
      rw [h19] at this
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    subst hk5
    refine gX _ _ ⟨⟨rfl, h8, h22, ?_, ?_, c, q, l, ?_, h18, h25, ?_, ?_, ?_⟩, ?_, ?_⟩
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
  · obtain ⟨hS, hXL⟩ := hX.down
    have hk5 : k + 1 < 6 := by
      refine Nat.lt_of_le_of_ne hk6 fun h => hc ?_
      obtain rfl : k = 5 := by omega
      rw [h19]; rfl
    refine gL _ _ ⟨⟨rfl, h8, h22, ?_, ?_, hk5, hkn, ?_, ?_, ?_, c, q, l, ?_, h18, h25, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    on_goal 6 => s5f; exact hS
    all_goals simp (config := { decide := true }) only [Tactic.rf, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true]
    · rw [h19]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [h27, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exacts [h88, h28, h30, hc8, hd0, h18, h90, hlb, by rw [← h18] at hXL; rw [hd0]; exact hXL]

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s5aB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s5aB

/-- info: 'Rv64mc.Proof.WalkB.hdB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.hdB

/-- info: 'Rv64mc.Proof.WalkB.nxB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.nxB
