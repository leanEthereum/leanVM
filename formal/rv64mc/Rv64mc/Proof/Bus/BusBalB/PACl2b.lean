/-
  Rv64mc.Proof.Bus.BusBalB.PACl2b

  Part A of `verify_bus_balance`'s no-abort proof, the third claim's stores (instructions 197 to 218):
  `BusBalT.pb_ok`, with `XC` kept across the stores (`XC.keepW`): the frame's stores miss `FX`'s words, the claim's
  stores into the buffer lie at or above the watermark, none reaches the transcript's tag, and `NEXT` is kept.

  ## Main definitions

  * `PSInvB`

  ## Main results

  * `XC.keepW`, `pb_okB`
-/

import Rv64mc.Proof.Bus.BusBalB.PACl2a

namespace Rv64mc.Proof.Bus.BusBalB.PA

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Two addresses apart, through their values as numbers (`eA`). -/
local macro "nd" : tactic => `(tactic| (apply Tactic.ne_of_toNat <;>
  (try simp only [eA1, eA2, eA3, eA4, eA5, e96, e104, e112, e120, e128, e136]) <;> omega))

set_option hygiene false in
/-- A read through the stores, each store apart (`nd`) or at the address read. -/
local macro "rd2" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := nd) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]))

/-- **`XC` kept** across a step keeping `FX`, the heap below the watermark and the tag, `NEXT` no lower and within
    `c'`. -/
theorem XC.keepW {env : Env} {top : Word} {regs : Reg → Word} {m M X : MachineState} {l : Model.LayoutRust}
    {W c c' : Nat} (h : XC env top regs m l W c M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hF : FX top M X) (hk : HKW W M X)
    (hn1 : (env.next M).toNat ≤ (env.next X).toNat) (hn : (env.next X).toNat ≤ (env.next m).toNat + c')
    (hg : X.getMem (regs .x12) = M.getMem (regs .x12)) : XC env top regs m l W c' X := by
  obtain ⟨⟨hG, -⟩, hB, hW, hV, hP, hL⟩ := h
  obtain ⟨f1, f2, f3, f4⟩ := hF
  have hl := env.layout
  refine ⟨⟨by show _ = _; rw [hg]; exact hG, hn⟩, hB.keep hlim htop f3 hk, by omega, ?_, ?_, ?_⟩
  · unfold ValLenW at hV ⊢; rw [f1 _ (by tn) (by tn)]; exact hV
  · unfold PtLenW at hP ⊢; rw [f2 _ (by tn) (by tn), f3 _ (by tn) (by tn)]; exact hP
  · rw [Runtime.VecHdrT.vecLen_eq] at hL ⊢
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hL ⊢
    rw [f4 _ (by tn) (by tn)]; exact hL

/-- The third claim's stores done (instruction 218): `PSInv`, `XC` within `cPa`, the claims' buffer at or above the
    watermark. -/
def PSInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (l : Model.LayoutRust)
    (R : Reg → Word) (M : MachineState) : Prop :=
  PSInv env ret top regs m R M ∧ ∃ W, XC env top regs m l W cPa M ∧
    W ≤ (vecPtr M (top + 18446744073709550968#64)).toNat

set_option rv_sym.heap true in
/-- **The third claim's stores with no abort**, from `PAInvB` to `PSInvB`. -/
theorem pb_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {l : Model.LayoutRust}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hnext : ∀ R M, PSInvB env ret top regs m l R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 436, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PAInvB env ret top regs m l R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 394, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h9, h10, hB, hCm, hCl, hCll, hCc, hClf,
    hS⟩, W, hXC, hWp⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlt := Layout.FormReprT.vecT_lt hCl.1
  have hbuf := Layout.FormReprT.vecT_buf hCl.1
  have hP : 0x10000000 ≤ (M.getMem (top + 18446744073709550976#64)).toNat ∧
      (M.getMem (top + 18446744073709550976#64)).toNat + 144 ≤ (env.next M).toNat ∧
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
      R .x23 = regs .x11 ∧ R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x9 = 2#64 ∧
      R .x10 = M.getMem (top + 18446744073709550968#64) := ⟨h2, h8, h22, h23, h19, h9, h10⟩
  have hX := PLift.up (And.intro hB (And.intro hCm (And.intro hCl (And.intro hCll (And.intro hCc
    (And.intro hClf hS))))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27
    (And.intro h20 (And.intro h21 h25))))))
  have hZ := PLift.up (And.intro hXC hWp)
  clear hB h2 h8 h22 h23 hC h19 h18 h24 h26 h27 h20 h21 h25 h9 h10 hCm hCl hCll hCc hClf hS hXC hWp
  rv_introT hR
  rv_symT hp stop [436] with [hlim]
  obtain ⟨hB, hCm, hCl, hCll, hCc, hClf, hS⟩ := hX.down
  obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := hY.down
  have hlay := env.layout
  have hhe := env.heapEnd.isLt
  have ePC : vecPtr M (top + 18446744073709550968#64) = M.getMem (top + 18446744073709550976#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
  have eA : ((top + 18446744073709550640#64).toNat = top.toNat - 976) ∧
      ((top + 18446744073709550632#64).toNat = top.toNat - 984) ∧
      ((top + 18446744073709550984#64).toNat = top.toNat - 632) ∧
      ((top + 18446744073709550968#64).toNat = top.toNat - 648) ∧
      ((top + 18446744073709550976#64).toNat = top.toNat - 640) ∧
      (∀ k, k ≤ 136 → (M.getMem (top + 18446744073709550976#64) + BitVec.ofNat 64 k).toNat =
        (M.getMem (top + 18446744073709550976#64)).toNat + k) := by
    refine ⟨by tn, by tn, by tn, by tn, by tn, fun k hk => toNat_add_ofNat (by omega)⟩
  obtain ⟨eA1, eA2, eA3, eA4, eA5, eA6⟩ := eA
  have e96 := eA6 96 (by omega)
  have e104 := eA6 104 (by omega)
  have e112 := eA6 112 (by omega)
  have e120 := eA6 120 (by omega)
  have e128 := eA6 128 (by omega)
  have e136 := eA6 136 (by omega)
  have hQ : (M.getMem (top + 18446744073709550976#64)).toNat + 144 ≤ env.heapEnd.toNat := by omega
  have hO := hCX.down.tO
  have e96' : (M.getMem (top + 18446744073709550976#64) + BitVec.ofNat 64 (48 * 2)).toNat =
      (M.getMem (top + 18446744073709550976#64)).toNat + 96 := eA6 96 (by omega)
  have hn2 : (env.next M).toNat ≤ (env.next ((((((((((M.setMem (top + 18446744073709550640#64)
      (M.getMem (top + 18446744073709550968#64))).setMem (top + 18446744073709550632#64)
      (M.getMem (top + 18446744073709550976#64))).setMem (M.getMem (top + 18446744073709550976#64) + 96#64)
      (M.getMem (top + 18446744073709551176#64))).setMem (M.getMem (top + 18446744073709550976#64) + 104#64)
      (M.getMem (top + 18446744073709551184#64))).setMem (M.getMem (top + 18446744073709550976#64) + 112#64)
      (M.getMem (top + 18446744073709551192#64))).setMem (M.getMem (top + 18446744073709550976#64) + 120#64)
      (M.getMem (top + 18446744073709551200#64))).setMem (M.getMem (top + 18446744073709550976#64) + 128#64)
      (M.getMem (top + 18446744073709551208#64))).setMem (M.getMem (top + 18446744073709550976#64) + 136#64)
      (M.getMem (top + 18446744073709551216#64))).setMem (top + 18446744073709550984#64) 3#64))).toNat := by
    simp (disch := decide) only [next_slot hlim, GkrT.next_q hQ]; exact Nat.le_refl _
  obtain ⟨hXC, hWp⟩ := hZ.down
  rw [ePC] at hWp
  have hWn := hXC.2.2.1
  have hT := hCX.down.hT
  refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, W,
    XC.keepW hXC hlim hW.top_le ⟨fun x h1 h2 => by rd2, fun x h1 h2 => by rd2, fun x h1 h2 => by rd2,
      fun x h1 h2 => by rd2⟩
      (fun x hx => by rd2) hn2 (by simp (disch := decide) only [next_slot hlim, GkrT.next_q hQ]; exact hXC.1.2)
      (by rd2), ?_⟩
  · refine (?_ : BQ env ret top regs m (M.getMem (top + 18446744073709550976#64)) 144 _).1
    refine bq_slot hO hlim (c := 18446744073709550984#64) (by decide) (by decide) ?_
    refine bq_fresh hO hlim 136 (by decide) ?_
    refine bq_fresh hO hlim 128 (by decide) ?_
    refine bq_fresh hO hlim 120 (by decide) ?_
    refine bq_fresh hO hlim 112 (by decide) ?_
    refine bq_fresh hO hlim 104 (by decide) ?_
    refine bq_fresh hO hlim 96 (by decide) ?_
    refine bq_slot hO hlim (c := 18446744073709550632#64) (by decide) (by decide) ?_
    refine bq_slot hO hlim (c := 18446744073709550640#64) (by decide) (by decide) ?_
    exact ⟨hB, by rw [← ePC]; exact hClf, hP2⟩
  · exact cmem_keep hCm hlim (fun x h1 h2 => by rd2) (fun x h1 h2 => by rd2) (fun x h1 h2 => by rd2) hn2
  · refine ⟨vecT_len hCl.1 (by rd2) (by rd2) (by rd2; rw [Runtime.VecHdrT.vecCap_eq] at hCc; exact hCc) hn2,
      fun j hj => ?_⟩
    rw [Runtime.VecHdrT.vecLen_eq] at hj
    rw [Runtime.VecHdrT.vecPtr_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj ⊢
    simp (disch := nd) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne] at hj ⊢
    have h3 : j < 2 ∨ j = 2 := by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hj; omega
    rcases h3 with h3 | rfl
    · have hV := hCl.2 j (by rw [hCll]; exact h3)
      rw [ePC] at hV
      have ej := eA6 (48 * j) (by omega)
      refine Layout.FormReprT.vecT_keep hV hn2.ge fun b h4 h5 => ?_
      rw [ej] at h4 h5
      simp (disch := (apply Tactic.ne_of_toNat <;> (try simp only [eA1, eA2, eA3, eA4, eA5, e96, e104, e112, e120,
        e128, e136]) <;> omega)) only [MachineState.getMem_setMem_ne]
    · have hv := GkrT.vecOk_of hS
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
      simp only [Nat.reduceMul] at e96' ⊢
      refine GkrT.vecT_of (.inl ⟨by rw [e96']; omega, by rw [e96']; omega⟩) (by rw [e96']; omega) (by rd2)
        (by rd2) (by rd2) (hv.mono hn2.ge)
  · rw [Runtime.VecHdrT.vecLen_eq]; rd2
  · rw [Runtime.VecHdrT.vecCap_eq]; rd2; rw [Runtime.VecHdrT.vecCap_eq] at hCc; exact hCc
  · rw [Runtime.VecHdrT.vecPtr_eq]; rd2; rw [← ePC]; exact hClf
  · rw [Runtime.VecHdrT.vecCap_eq]; rd2
  · rw [Runtime.VecHdrT.vecPtr_eq]; rd2
  · rw [Runtime.VecHdrT.vecPtr_eq]; rd2; omega

end Rv64mc.Proof.Bus.BusBalB.PA
