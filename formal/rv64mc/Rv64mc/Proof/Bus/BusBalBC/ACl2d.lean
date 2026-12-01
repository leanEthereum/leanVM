/-
  Rv64mc.Proof.Bus.BusBalBC.ACl2d

  Part A of `verify_bus_balance`'s fourth no-abort proof, the fourth claim's stores (instructions 234 to 253):
  `BusBalB.PA.pd_okB` with the claims: the stores copy the fourth claim's words from its temporary (`ClT`) into the
  buffer at `+ 144` and set the length `4`, missing the first three claims' words, so the four claims `JCl`.

  ## Main definitions

  * `St4`

  ## Main results

  * `jCl_st`, `pd_okC`
-/

import Rv64mc.Proof.Bus.BusBalBC.ACl2c
import Rv64mc.Proof.Bus.BusBalB.PACl2d

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PA
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Two addresses apart, through their values as numbers (`eA`). -/
local macro "nd" : tactic => `(tactic| (apply Tactic.ne_of_toNat <;>
  (try simp only [eA3, eA4, eA5, e144, e152, e160, e168, e176, e184]) <;> omega))

set_option hygiene false in
/-- `NEXT` through the stores. -/
local macro "nx2" : tactic => `(tactic| (simp (disch := decide) only [next_slot hlim, GkrT.next_q hQ] <;>
  exact le_rfl))

set_option hygiene false in
/-- A read through the stores, each store apart (`nd`) or at the address read. -/
local macro "rd2" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := nd) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]))

/-- The memory after the fourth claim's stores: the claim's six words at `+ 144` (its point's length and its column
    from the temporary's `+ 16` and `+ 24`), the length `4`. -/
def St4 (M : MachineState) (top v0 v1 v4 v5 : Word) : MachineState :=
  ((((((M.setMem (M.getMem (top + 18446744073709550976#64) + 184#64) v5).setMem
    (M.getMem (top + 18446744073709550976#64) + 176#64) v4).setMem (M.getMem (top + 18446744073709550976#64) + 168#64)
    (M.getMem (top + 18446744073709551200#64))).setMem (M.getMem (top + 18446744073709550976#64) + 160#64)
    (M.getMem (top + 18446744073709551192#64))).setMem (M.getMem (top + 18446744073709550976#64) + 152#64) v1).setMem
    (M.getMem (top + 18446744073709550976#64) + 144#64) v0).setMem (top + 18446744073709550984#64) 4#64

section St4

variable {M : MachineState} {top v0 v1 v4 v5 : Word}

theorem st4_eA (ht : 1152 ≤ top.toNat)
    (hP : (M.getMem (top + 18446744073709550976#64)).toNat + 192 ≤ top.toNat - 1152) :
    ((top + 18446744073709550984#64).toNat = top.toNat - 632) ∧
      ((top + 18446744073709550976#64).toNat = top.toNat - 640) ∧
      (M.getMem (top + 18446744073709550976#64) + 144#64).toNat =
        (M.getMem (top + 18446744073709550976#64)).toNat + 144 ∧
      (M.getMem (top + 18446744073709550976#64) + 152#64).toNat =
        (M.getMem (top + 18446744073709550976#64)).toNat + 152 ∧
      (M.getMem (top + 18446744073709550976#64) + 160#64).toNat =
        (M.getMem (top + 18446744073709550976#64)).toNat + 160 ∧
      (M.getMem (top + 18446744073709550976#64) + 168#64).toNat =
        (M.getMem (top + 18446744073709550976#64)).toNat + 168 ∧
      (M.getMem (top + 18446744073709550976#64) + 176#64).toNat =
        (M.getMem (top + 18446744073709550976#64)).toNat + 176 ∧
      (M.getMem (top + 18446744073709550976#64) + 184#64).toNat =
        (M.getMem (top + 18446744073709550976#64)).toNat + 184 := by
  have := top.isLt
  exact ⟨by tn, by tn, toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), toNat_add_ofNat (by omega),
    toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)⟩

set_option hygiene false in
/-- Two addresses of `St4` apart. -/
local macro "nd4" : tactic => `(tactic| (apply Tactic.ne_of_toNat <;>
  (try simp only [eA3, eA5, e144, e152, e160, e168, e176, e184]) <;> omega))

theorem st4_ptr (ht : 1152 ≤ top.toNat)
    (hP : (M.getMem (top + 18446744073709550976#64)).toNat + 192 ≤ top.toNat - 1152) :
    (St4 M top v0 v1 v4 v5).getMem (top + 18446744073709550976#64) = M.getMem (top + 18446744073709550976#64) := by
  obtain ⟨eA3, eA5, e144, e152, e160, e168, e176, e184⟩ := st4_eA (M := M) ht hP
  unfold St4
  simp (disch := nd4) only [MachineState.getMem_setMem_ne]

theorem st4_len : (St4 M top v0 v1 v4 v5).getMem (top + 18446744073709550984#64) = 4#64 := by
  unfold St4; exact MachineState.getMem_setMem_eq

theorem st4_lo (ht : 1152 ≤ top.toNat)
    (hP : (M.getMem (top + 18446744073709550976#64)).toNat + 192 ≤ top.toNat - 1152) {a : Word}
    (h1 : (M.getMem (top + 18446744073709550976#64)).toNat ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ (M.getMem (top + 18446744073709550976#64)).toNat + 144) :
    (St4 M top v0 v1 v4 v5).getMem a = M.getMem a := by
  obtain ⟨eA3, eA5, e144, e152, e160, e168, e176, e184⟩ := st4_eA (M := M) ht hP
  unfold St4
  simp (disch := nd4) only [MachineState.getMem_setMem_ne]

theorem st4_160 (ht : 1152 ≤ top.toNat)
    (hP : (M.getMem (top + 18446744073709550976#64)).toNat + 192 ≤ top.toNat - 1152) :
    (St4 M top v0 v1 v4 v5).getMem (M.getMem (top + 18446744073709550976#64) + 160#64) =
      M.getMem (top + 18446744073709551192#64) := by
  obtain ⟨eA3, eA5, e144, e152, e160, e168, e176, e184⟩ := st4_eA (M := M) ht hP
  unfold St4
  simp (disch := nd4) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

theorem st4_168 (ht : 1152 ≤ top.toNat)
    (hP : (M.getMem (top + 18446744073709550976#64)).toNat + 192 ≤ top.toNat - 1152) :
    (St4 M top v0 v1 v4 v5).getMem (M.getMem (top + 18446744073709550976#64) + 168#64) =
      M.getMem (top + 18446744073709551200#64) := by
  obtain ⟨eA3, eA5, e144, e152, e160, e168, e176, e184⟩ := st4_eA (M := M) ht hP
  unfold St4
  simp (disch := nd4) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

end St4

/-- **The four claims after the fourth claim's stores**: the first three kept, the fourth's words from the temporary
    (`ClT`), the length `4`. -/
theorem jCl_st {m M : MachineState} {la top v0 v1 v4 v5 : Word} (ht : 1152 ≤ top.toNat)
    (hP : (M.getMem (top + 18446744073709550976#64)).toNat + 192 ≤ top.toNat - 1152)
    (hJ : ClP m la top 3 M) (hJT : ClT m la top 3 M) : JCl m la top (St4 M top v0 v1 v4 v5) := by
  obtain ⟨-, -, hJc⟩ := hJ
  obtain ⟨hT1, hT2⟩ := hJT
  have hlt := top.isLt
  unfold JCl ClaimsV
  rw [clH_len, clH_ptr, st4_len, st4_ptr ht hP]
  refine ⟨rfl, by omega, fun j hj => ?_⟩
  unfold ClaimV
  rcases (show j < 3 ∨ j = 3 by omega) with hj | rfl
  · obtain ⟨c1, c2⟩ := hJc j hj
    rw [clH_ptr] at c1 c2
    have e : ∀ c, c < 48 → (M.getMem (top + 18446744073709550976#64) + BitVec.ofNat 64 (48 * j) +
        BitVec.ofNat 64 c).toNat = (M.getMem (top + 18446744073709550976#64)).toNat + 48 * j + c := fun c hc => by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    exact ⟨(st4_lo ht hP (by rw [e 24 (by omega)]; omega) (by rw [e 24 (by omega)]; omega)).trans c1,
      (st4_lo ht hP (by rw [e 16 (by omega)]; omega) (by rw [e 16 (by omega)]; omega)).trans c2⟩
  · rw [BitVec.add_assoc] at hT1 hT2
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact ⟨(st4_168 ht hP).trans hT1, (st4_160 ht hP).trans hT2⟩

set_option rv_sym.heap true in
/-- **The fourth claim's stores with no abort, with the claims**, from `PCInvB`, three claims `ClP` and the fourth in
    its temporary to `C2InvM` and the four claims `JCl` at instruction 253. -/
theorem pd_okC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {l : Model.LayoutRust}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hnext : ∀ R M, C2InvM env ret top regs m l R M ∧ JCl m (regs .x11) top M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 506, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PCInvB env ret top regs m l R M ∧ ClP m (regs .x11) top 3 M ∧ ClT m (regs .x11) top 3 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 468, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h9, h13, hB, hCm, hCl, hCll, hCc, hClf,
    hS⟩, W, hXC, hWp⟩, hJ, hJT⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlt := Layout.FormReprT.vecT_lt hCl.1
  have ePC : vecPtr M (top + 18446744073709550968#64) = M.getMem (top + 18446744073709550976#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
  rw [ePC] at h13 hClf hWp
  have hP : 0x10000000 ≤ (M.getMem (top + 18446744073709550976#64)).toNat ∧
      (M.getMem (top + 18446744073709550976#64)).toNat + 192 ≤ (env.next M).toNat ∧
      (M.getMem (top + 18446744073709550976#64)).toNat % 8 = 0 := by
    obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hCl.1
    rw [Runtime.GrowAmortized.rvCapAt_eq, Runtime.GrowAmortized.rvPtrAt_eq] at hb
    rw [Runtime.VecHdrT.vecCap_eq] at hCc
    have e : top + 18446744073709550976#64 = top + 18446744073709550968#64 + 8#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [e]
    rcases hb with h | ⟨h1, h2, h3⟩
    · omega
    · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
  obtain ⟨hP1, hP2, hP3⟩ := hP
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x18 = m.getMem (regs .x11 + 160#64) ∧
      R .x9 = 2#64 ∧ R .x13 = M.getMem (top + 18446744073709550976#64) := ⟨h2, h8, h22, h23, h19, h18, h9, h13⟩
  have hX := PLift.up (And.intro hB (And.intro hCm (And.intro hCl (And.intro hCll (And.intro hClf (And.intro hS
    hCc))))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20 (And.intro h21 h25)))))
  have hZ := PLift.up (And.intro hXC hWp)
  have hJX := PLift.up (And.intro hJ hJT)
  clear hB h2 h8 h22 h23 hC h19 h18 h24 h26 h27 h20 h21 h25 h9 h13 hCm hCl hCll hCc hClf hS hXC hWp hJ hJT
  rv_introT hR
  rv_symT hp stop [506] with [hlim]
  obtain ⟨hB, ⟨hL3, hWv, hWl, hPt, hVa, hMe⟩, hCl, hCll, hClf, hS, hCc⟩ := hX.down
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hY.down
  have hlay := env.layout
  have hhe := env.heapEnd.isLt
  have eA : ((top + 18446744073709550984#64).toNat = top.toNat - 632) ∧
      ((top + 18446744073709550968#64).toNat = top.toNat - 648) ∧
      ((top + 18446744073709550976#64).toNat = top.toNat - 640) ∧
      (∀ k, k ≤ 184 → (M.getMem (top + 18446744073709550976#64) + BitVec.ofNat 64 k).toNat =
        (M.getMem (top + 18446744073709550976#64)).toNat + k) := by
    refine ⟨by tn, by tn, by tn, fun k hk => toNat_add_ofNat (by omega)⟩
  obtain ⟨eA3, eA4, eA5, eA6⟩ := eA
  have e144 := eA6 144 (by omega)
  have e152 := eA6 152 (by omega)
  have e160 := eA6 160 (by omega)
  have e168 := eA6 168 (by omega)
  have e176 := eA6 176 (by omega)
  have e184 := eA6 184 (by omega)
  have hQ : (M.getMem (top + 18446744073709550976#64)).toNat + 192 ≤ env.heapEnd.toNat := by omega
  have hO := hCX.down.tO
  have e144' : (M.getMem (top + 18446744073709550976#64) + BitVec.ofNat 64 (48 * 3)).toNat =
      (M.getMem (top + 18446744073709550976#64)).toNat + 144 := eA6 144 (by omega)
  obtain ⟨hXC, hWp⟩ := hZ.down
  have hWn := hXC.2.2.1
  have hT := hCX.down.hT
  refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, ?_,
    (fun (h : CMem env top m _ (regs .x11)) (hc : ClaimsC env m _ _) =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hc⟩) ?_ ?_⟩, W,
    XC.keepW hXC hlim hW.top_le ⟨fun x h1 h2 => by rd2, fun x h1 h2 => by rd2, fun x h1 h2 => by rd2,
      fun x h1 h2 => by rd2⟩ (fun x hx => by rd2) (by nx2)
      (by simp (disch := decide) only [next_slot hlim, GkrT.next_q hQ]; exact hXC.1.2) (by rd2)⟩, ?_⟩
  · refine (?_ : BQ env ret top regs m (M.getMem (top + 18446744073709550976#64)) 192 _).1
    refine bq_slot hO hlim (c := 18446744073709550984#64) (by decide) (by decide) ?_
    refine bq_fresh hO hlim 144 (by decide) ?_
    refine bq_fresh hO hlim 152 (by decide) ?_
    refine bq_fresh hO hlim 160 (by decide) ?_
    refine bq_fresh hO hlim 168 (by decide) ?_
    refine bq_fresh hO hlim 176 (by decide) ?_
    refine bq_fresh hO hlim 184 (by decide) ?_
    exact ⟨hB, hClf, hP2⟩
  · exact cmem_keep ⟨hL3, hWv, hWl, hPt, hVa, hMe⟩ hlim (fun x h1 h2 => by rd2) (fun x h1 h2 => by rd2)
      (fun x h1 h2 => by rd2) (by nx2)
  · refine ⟨?_, by rw [Runtime.VecHdrT.vecPtr_eq]; rd2; exact hClf⟩
    refine ⟨vecT_len hCl.1 (by rd2) (by rd2) ?_ (by nx2), fun j hj => ?_⟩
    · rd2
      rw [Runtime.VecHdrT.vecCap_eq] at hCc
      exact hCc
    rw [Runtime.VecHdrT.vecLen_eq] at hj
    rw [Runtime.VecHdrT.vecPtr_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj ⊢
    simp (disch := nd) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne] at hj ⊢
    have h3 : j < 3 ∨ j = 3 := by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hj; omega
    rcases h3 with h3 | rfl
    · have hV := hCl.2 j (by rw [hCll]; exact h3)
      rw [ePC] at hV
      have ej := eA6 (48 * j) (by omega)
      refine Layout.FormReprT.vecT_keep hV (by nx2) fun b h4 h5 => ?_
      rw [ej] at h4 h5
      simp (disch := (apply Tactic.ne_of_toNat <;> (try simp only [eA3, eA4, eA5, e144, e152, e160, e168, e176,
        e184]) <;> omega)) only [MachineState.getMem_setMem_ne]
    · have hv := GkrT.vecOk_of hS
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
      simp only [Nat.reduceMul] at e144' ⊢
      refine GkrT.vecT_of (.inl ⟨by rw [e144']; omega, by rw [e144']; omega⟩) (by rw [e144']; omega) (by rd2)
        (by rd2) (by rd2) (hv.mono (by nx2))


  · obtain ⟨hJ, hJT⟩ := hJX.down
    exact jCl_st (by omega) (by omega) hJ hJT
end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.pd_okC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.pd_okC
