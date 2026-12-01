/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidW

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6c4: the second glued claim pushed (template steps 574
  to 607, program counters 1148 to 1216): the spill at `sp + 0x128`, the `Queries` claim's ten words at
  `ptr + 80 len` (its tag the queries' capacity at `sp + 0x30`, its queries the slice at `sp + 0x18`, `sp + 0x10`,
  its weights `WS`), `glued`'s length bumped (`push2_mem`).

  ## Main definitions

  * `KD`

  ## Main results

  * `gelem_q`, `push2_mem`, `p3_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidV

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A `Queries` glued claim at `g`: its tag not the niche, its queries' and weights' slices `SliceN`. -/
theorem gelem_q {env : Env} {X : MachineState} {top g t a1 n1 a2 n2 : Word} (hw : InWin env g 80)
    (ha : g.toNat % 8 = 0) (h0 : X.getMem g = t) (ht : t ≠ 18446744073709551615#64)
    (h8 : X.getMem (g + BitVec.ofNat 64 8) = a1) (h16 : X.getMem (g + BitVec.ofNat 64 16) = n1)
    (h32 : X.getMem (g + BitVec.ofNat 64 32) = a2) (h40 : X.getMem (g + BitVec.ofNat 64 40) = n2)
    (hq : InducedWeightT.SliceN env a1 n1 8) (hw2 : InducedWeightT.SliceN env a2 n2 16) : GElemT env X top g :=
  ⟨hw, ha, fun e => (ht (h0 ▸ e)).elim, fun _ => by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
      show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, show (40#64 : Word) = BitVec.ofNat 64 40 from rfl,
      h8, h16, h32, h40]
    exact ⟨hq, hw2⟩⟩

/-- **The second glued claim pushed** (the `Queries` claim): ten words of the element at `g = ptr + 80 len`, its tag
    the queries' capacity, its queries and weights the spilled slices, then the length bumped. -/
theorem push2_mem {env : Env} {ret top : Word} {regs : Reg → Word} {m N X : MachineState} {lv : Nat}
    {g l v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word}
    (hK : KM env ret top regs m lv N) (hG : GM env top m N) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (hlt : (vecLen N (top + 18446744073709551320#64)).toNat < (vecCap N (top + 18446744073709551320#64)).toNat)
    (hg : g.toNat = (vecPtr N (top + 18446744073709551320#64)).toNat +
      80 * (vecLen N (top + 18446744073709551320#64)).toNat)
    (hv0 : v0 = N.getMem (top + 18446744073709550960#64)) (hv1 : v1 = N.getMem (top + 18446744073709550936#64))
    (hv2 : v2 = N.getMem (top + 18446744073709550928#64)) (hv4 : v4 = N.getMem (top + 18446744073709551496#64))
    (hv5 : v5 = N.getMem (top + 18446744073709551504#64)) (hl : l = vecLen N (top + 18446744073709551320#64) + 1#64)
    (hX : X = ((((((((((N.setMem g v0).setMem (g + 8#64) v1).setMem (g + 16#64) v2).setMem (g + 24#64) v3).setMem
      (g + 32#64) v4).setMem (g + 40#64) v5).setMem (g + 48#64) v6).setMem (g + 56#64) v7).setMem (g + 64#64)
        v8).setMem (g + 72#64) v9).setMem (top + 18446744073709551336#64) l) :
    KM env ret top regs m lv X ∧ GM env top m X := by
  have hlay := env.layout
  obtain ⟨b1, b2, b3, b4, b5⟩ := gm_buf hG hlt
  have eo : ∀ c : Nat, c < 80 → (g + BitVec.ofNat 64 c).toNat = g.toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
    show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl,
    show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, show (48#64 : Word) = BitVec.ofNat 64 48 from rfl,
    show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl,
    show (72#64 : Word) = BitVec.ofNat 64 72 from rfl] at hX
  have step : ∀ {N' : MachineState} (c : Nat) (w : Word), c + 8 ≤ 80 → KM env ret top regs m lv N' →
      GM env top m N' →
      (∀ c' : Word, 18446744073709550912 ≤ c'.toNat → N'.getMem (top + c') = N.getMem (top + c')) →
      KM env ret top regs m lv (N'.setMem (g + BitVec.ofNat 64 c) w) ∧
        GM env top m (N'.setMem (g + BitVec.ofNat 64 c) w) ∧
        ∀ c' : Word, 18446744073709550912 ≤ c'.toNat →
          (N'.setMem (g + BitVec.ofNat 64 c) w).getMem (top + c') = N.getMem (top + c') := by
    intro N' c w hc hKN hGN hfN
    obtain ⟨p1, l1, c1⟩ := ghdr_eq hfN
    obtain ⟨k1, g1, f1⟩ := kg_heap (a := g + BitVec.ofNat 64 c) (v := w) hKN hGN hO0 hlim
      (by rw [p1, l1, eo c (by omega)]; omega) (by rw [p1, c1, eo c (by omega)]; omega)
    exact ⟨k1, g1, fun c' h => (f1 c' h).trans (hfN c' h)⟩
  have S0 := step (N' := N) 0 v0 (by omega) hK hG fun _ _ => rfl
  rw [show g + BitVec.ofNat 64 0 = g from BitVec.add_zero g] at S0
  have S1 := step 8 v1 (by omega) S0.1 S0.2.1 S0.2.2
  have S2 := step 16 v2 (by omega) S1.1 S1.2.1 S1.2.2
  have S3 := step 24 v3 (by omega) S2.1 S2.2.1 S2.2.2
  have S4 := step 32 v4 (by omega) S3.1 S3.2.1 S3.2.2
  have S5 := step 40 v5 (by omega) S4.1 S4.2.1 S4.2.2
  have S6 := step 48 v6 (by omega) S5.1 S5.2.1 S5.2.2
  have S7 := step 56 v7 (by omega) S6.1 S6.2.1 S6.2.2
  have S8 := step 64 v8 (by omega) S7.1 S7.2.1 S7.2.2
  have S9 := step 72 v9 (by omega) S8.1 S8.2.1 S8.2.2
  obtain ⟨p9, l9, c9⟩ := ghdr_eq S9.2.2
  have hnM := hK.1.1.1.2.1
  have e8 := eo 8 (by omega)
  have e16 := eo 16 (by omega)
  have e24 := eo 24 (by omega)
  have e32 := eo 32 (by omega)
  have e40 := eo 40 (by omega)
  have e48 := eo 48 (by omega)
  have e56 := eo 56 (by omega)
  have e64 := eo 64 (by omega)
  have e72 := eo 72 (by omega)
  refine (fun L => ?_) (kg_len S9.1 S9.2.1 hO0 hlim (by rw [l9, c9]; exact hlt) ?_)
  · rw [l9, ← hl] at L
    subst hX
    exact ⟨L.1, L.2.1⟩
  rw [p9, l9]
  have hgg : vecPtr N (top + 18446744073709551320#64) +
      BitVec.ofNat 64 (80 * (vecLen N (top + 18446744073709551320#64)).toNat) = g :=
    BitVec.eq_of_toNat_eq (by rw [hg]; exact toNat_add_ofNat (by omega))
  rw [hgg]
  obtain ⟨-, -, -, -, -, -, hWS, h30, hq, -⟩ := hK
  unfold WS at hWS
  refine gelem_q (t := N.getMem (top + 18446744073709550960#64)) (.inl ⟨by omega, by omega⟩) (by omega) ?_ h30 ?_ ?_
    ?_ ?_ hq hWS
  all_goals simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne,
    MachineState.getMem_setMem_eq]
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv4
  · exact hv5

/-- **After the second push** (step 608): the stack pointer, the next level `x21`, `x27` read from `sp + 0x130`,
    `KM`, `GM`. -/
def KD (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x21 = X.getMem (top + 18446744073709551152#64) + 1#64 ∧
    R .x27 = X.getMem (top + 18446744073709551216#64) ∧ KM env ret top regs m lv X ∧ GM env top m X

set_option rv_sym.heap true in
/-- **The `Queries` claim pushed** (steps 574 to 607). -/
theorem p3_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hok : ∀ R X, KD env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1216, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, KC env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1148, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨h2, h25, h259, h20, h27, hlt, hK, hG⟩
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h25 h20)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hX := PLift.up (And.intro hK (And.intro hG (And.intro h259 h27)))
  clear hK hG h259 h27
  rv_symT hp stop [1216] with [hlim]
  all_goals
    obtain ⟨hK, hG, h259, h27⟩ := hX.down
    have hlay := env.layout
    obtain ⟨-, b2, -, -, b5⟩ := gm_buf hG hlt
    have eg : (vecPtr M (top + 18446744073709551320#64) + (vecLen M (top + 18446744073709551320#64) <<< 6 +
        vecLen M (top + 18446744073709551320#64) <<< 4)).toNat =
        (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * (vecLen M (top + 18446744073709551320#64)).toNat := by
      rw [shl_m, shl_m, BitVec.ofNat_add_ofNat,
        show 2 ^ 6 * (vecLen M (top + 18446744073709551320#64)).toNat +
          2 ^ 4 * (vecLen M (top + 18446744073709551320#64)).toNat =
          80 * (vecLen M (top + 18446744073709551320#64)).toNat by omega]
      exact toNat_add_ofNat (by omega)
    have W := el_win hG hW hlt hnM eg
    have h9 : vecLen M (top + 18446744073709551320#64) = R .x9 + 1#64 := h25 ▸ h259
    have w0 := W 0 (by omega) (by omega)
    rw [BitVec.add_zero] at w0
  · exact w0.1
  · exact w0.2
  · exact (W 8 (by omega) (by omega)).1
  · exact (W 8 (by omega) (by omega)).2
  · exact (W 16 (by omega) (by omega)).1
  · exact (W 16 (by omega) (by omega)).2
  · exact (W 24 (by omega) (by omega)).1
  · exact (W 24 (by omega) (by omega)).2
  · exact (W 32 (by omega) (by omega)).1
  · exact (W 32 (by omega) (by omega)).2
  · exact (W 40 (by omega) (by omega)).1
  · exact (W 40 (by omega) (by omega)).2
  · exact (W 48 (by omega) (by omega)).1
  · exact (W 48 (by omega) (by omega)).2
  · exact (W 56 (by omega) (by omega)).1
  · exact (W 56 (by omega) (by omega)).2
  · exact (W 64 (by omega) (by omega)).1
  · exact (W 64 (by omega) (by omega)).2
  · exact (W 72 (by omega) (by omega)).1
  · exact (W 72 (by omega) (by omega)).2
  set g := vecPtr M (top + 18446744073709551320#64) + (vecLen M (top + 18446744073709551320#64) <<< 6 +
    vecLen M (top + 18446744073709551320#64) <<< 4) with hgd
  gen_mem
  obtain ⟨K1, G1⟩ := kg_st (c := 18446744073709551208#64)
    (v := M.getMem (top + 18446744073709551192#64) ^^^ M.getMem (top + 18446744073709551208#64) ^^^ R .x19)
    hK hG hO0 hlim (.inr rfl)
  obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  obtain ⟨-, -, cN, pN, lN⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64
    (M.setMem (top + 18446744073709551208#64)
      (M.getMem (top + 18446744073709551192#64) ^^^ M.getMem (top + 18446744073709551208#64) ^^^ R .x19))
  simp only [BitVec.reduceAdd] at cM pM lM cN pN lN
  have kN : ∀ c : Word, c ≠ 18446744073709551208#64 →
      (M.setMem (top + 18446744073709551208#64)
        (M.getMem (top + 18446744073709551192#64) ^^^ M.getMem (top + 18446744073709551208#64) ^^^ R .x19)).getMem
        (top + c) = M.getMem (top + c) := fun c hc => getMem_setMem_off hc
  have ec : vecCap (M.setMem (top + 18446744073709551208#64)
      (M.getMem (top + 18446744073709551192#64) ^^^ M.getMem (top + 18446744073709551208#64) ^^^ R .x19))
      (top + 18446744073709551320#64) = vecCap M (top + 18446744073709551320#64) := by
    rw [cN, cM, kN _ (by decide)]
  have ep : vecPtr (M.setMem (top + 18446744073709551208#64)
      (M.getMem (top + 18446744073709551192#64) ^^^ M.getMem (top + 18446744073709551208#64) ^^^ R .x19))
      (top + 18446744073709551320#64) = vecPtr M (top + 18446744073709551320#64) := by
    rw [pN, pM, kN _ (by decide)]
  have el : vecLen (M.setMem (top + 18446744073709551208#64)
      (M.getMem (top + 18446744073709551192#64) ^^^ M.getMem (top + 18446744073709551208#64) ^^^ R .x19))
      (top + 18446744073709551320#64) = vecLen M (top + 18446744073709551320#64) := by
    rw [lN, lM, kN _ (by decide)]
  have e936 : (top + 18446744073709550936#64).toNat = top.toNat - 680 := by tn
  have e928 : (top + 18446744073709550928#64).toNat = top.toNat - 688 := by tn
  have hb : ∀ c : Word, c.toNat ≤ 72 → (g + c).toNat < env.stackLimit.toNat := fun c hc =>
    lt_of_le_of_lt (b := g.toNat + c.toNat) (by rw [BitVec.toNat_add]; exact Nat.mod_le _ _) (by omega)
  have hg0 : g.toNat < env.stackLimit.toNat := by omega
  have K2 := push2_mem K1 G1 hO0 hlim (by rw [el, ec]; exact hlt) (by rw [ep, el]; exact eg)
    (kN _ (by decide)).symm
    (by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))])
    (by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hb 8#64 (by decide); omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))])
    (kN _ (by decide)).symm (kN _ (by decide)).symm
    (by rw [el, h9, BitVec.add_assoc]; rfl) hXe.symm
  have e1216 : (top + 18446744073709551216#64).toNat = top.toNat - 400 := by tn
  have e1208 : (top + 18446744073709551208#64).toNat = top.toNat - 408 := by tn
  have e1336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have hb8 := hb 8#64 (by decide)
  have hb16 := hb 16#64 (by decide)
  have hb24 := hb 24#64 (by decide)
  have hb32 := hb 32#64 (by decide)
  have hb40 := hb 40#64 (by decide)
  have hb48 := hb 48#64 (by decide)
  have hb56 := hb 56#64 (by decide)
  have hb64 := hb 64#64 (by decide)
  have hb72 := hb 72#64 (by decide)
  refine hok _ _ ⟨rfl, ?_, ?_, K2.1, K2.2⟩
  · show M.getMem (top + 18446744073709551152#64) + 1#64 = _
    rw [K2.1.2.1.1, hK.2.1.1]
  · show R .x27 = _
    rw [h27, ← hXe]
    simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne]

end Rv64mc.Proof.Whir.VerifyWhirT
