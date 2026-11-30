/-
  Rv64mc.Proof.Bus.BusBalB.PBF3

  The framework and forms part's stores (instructions 428 to 477) of `verify_bus_balance` with no abort: `BusBalT`'s
  `fw3_ok` run (no call), to `LInvB0` at the side loop's head: `LInv 0` by `fw3_inv`; `XB`, `FI` and `LayMW` kept
  through the 31 frame stores (`fw3_mem`); the forms' pieces `FSep` and the empty totals `TotOk` at the `W` the bus
  layouts' placements end below (`LayM0`); the sides' records' lengths `SideX` (sides 0 and 1's fingerprints `FL`,
  the weights' sixteen, side 2's empty fingerprints and static one weight).

  ## Main results

  * `nx_cB`, `fw3B_ok`
-/

import Rv64mc.Proof.Bus.BusBalB.PBF2

namespace Rv64mc.Proof.Bus.BusBalB.PB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- `KR` through a chain of stores into the frame outside it. -/
local macro "krs" : tactic => `(tactic|
  ((repeat (refine KR.setT ?_ ht (by decide) (by decide) (by decide))); exact KR.refl))

set_option hygiene false in
/-- `HK` through a chain of stores into the frame. -/
local macro "hks" : tactic => `(tactic|
  ((repeat (refine HK.setT ?_ hlim hnM (by decide))); exact fun _ _ => rfl))

set_option hygiene false in
/-- `FR` over `[top - a, top - b)` through a chain of stores into the frame outside it. -/
local macro "frs" : tactic => `(tactic|
  ((repeat (refine FR.setT ?_ ht (by decide) (by decide))); exact FR.refl))

set_option hygiene false in
/-- The ground tag through a chain of stores into the frame. -/
local macro "grs" : tactic => `(tactic|
  ((repeat (refine gr_set hC hlim (by decide) ?_)); exact hG))

set_option hygiene false in
/-- Reads through the part's stores. -/
local macro "rdw" : tactic => `(tactic| (unfold FwMem W23; rdf))

/-- The allowance holds the share's and the forms' charges. -/
theorem nx_cB {N0 N : Nat} (h : N ≤ N0 + (cA + kF2)) : N ≤ N0 + (cA + cB) := by
  have : kF2 ≤ cB := by unfold kF2 kFw kBs kSc kCat kEk kEv kFev cB; omega
  omega

/-- **`LInvB0` after the part's stores**, from `F2InvB`'s memory facts. -/
theorem fw3_invB {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) {d : Word}
    (hst : inWindow d 16 = true ∧ d.toNat % 8 = 0) {R : Reg → Word} (r2 : R .x2 = top + 18446744073709550464#64)
    (r8 : R .x8 = regs .x10) (r9 : R .x9 = top + 18446744073709551192#64) (r23 : R .x23 = 0#64)
    (r24 : R .x24 = 9223372036854775800#64) (hB : BaseM env ret top regs m M) (hCm : CMem env top m M (regs .x11))
    (hV : VecT env M (top + 18446744073709551040#64) 16) (hV0 : VecT env M (top + 18446744073709551192#64) 16)
    (hV1 : VecT env M (top + 18446744073709551272#64) 16)
    (hb0 : M.getMem (top + 18446744073709550640#64) = M.getMem (top + 18446744073709550928#64))
    (ha8 : M.getMem (top + 18446744073709550632#64) = M.getMem (top + 18446744073709550936#64))
    (t0 : M.getMem (top + 18446744073709551104#64) = 0#64) (t8 : M.getMem (top + 18446744073709551112#64) = 8#64)
    (t16 : M.getMem (top + 18446744073709551120#64) = 0#64)
    (hc0' : M.getMem (top + 18446744073709550656#64) = m.getMem (regs .x11 + 16#64))
    (hF : VecT env M (top + 18446744073709551128#64) 24)
    (hFl : vecLen M (top + 18446744073709551128#64) = m.getMem (regs .x11 + 16#64)) {M0 : MachineState}
    (hm0 : (env.next m).toNat ≤ (env.next M0).toNat) (hS : Since env m M0 M)
    (hCl0 : ClaimsC env m M0 (top + 18446744073709550968#64))
    (hFR0 : FR (top.toNat - 648) (top.toNat - 624) M0 M)
    (hFo : FormsOk env (env.next M0) M (vecPtr M (top + 18446744073709551128#64))
      (vecLen M (top + 18446744073709551128#64)).toNat)
    (hXB : XB env top regs m (cA + kF2) M) (hFI : FI env top M) (hFL : FL top M) {W : Word}
    (hLW : LayMW env top regs m W.toNat M)
    (hFoW : FormsOk env W M (vecPtr M (top + 18446744073709551128#64))
      (vecLen M (top + 18446744073709551128#64)).toNat) :
    LInvB0 env ret top regs m R (FwMem top M m (regs .x11) d) := by
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hO := hC.tO
  have hnM := hB.1.1.2.1
  have hn0 := hB.1.1.1
  have hK : KR top M (FwMem top M m (regs .x11) d) := by unfold FwMem W23; krs
  have hH : HK env M (FwMem top M m (regs .x11) d) := by unfold FwMem W23; hks
  have hN : env.next (FwMem top M m (regs .x11) d) = env.next M := by unfold FwMem W23; nxf
  have hG : Ground M (regs .x12) false := hXB.1.1
  have hGX : Ground (FwMem top M m (regs .x11) d) (regs .x12) false := by unfold FwMem W23; grs
  obtain ⟨f1, f2, -⟩ := kr3 hK
  obtain ⟨hTX, hv, hd, hp, -⟩ := xb_keep hXB hCm.1 hlim f1 f2 hH hGX (by rw [hN]; exact nx_cB hXB.1.2)
  have hLI := fw3_inv hC hlim h16 hW hst r2 r8 r9 r23 r24 hB hCm hV hV0 hV1 hb0 ha8 t0 t8 t16 hc0' hF hFl hm0 hS
    hCl0 hFR0 hFo (d := d)
  -- the forms
  have eF : (top + 18446744073709551128#64).toNat = top.toNat - 488 := by tn
  have hG4 : FR (top.toNat - 488) (top.toNat - 464) M (FwMem top M m (regs .x11) d) := by unfold FwMem W23; frs
  have hFW := hG4.vecT hF (by rw [hN]) (by rw [eF]) (by rw [eF]; omega)
  have hlt := Layout.FormReprT.vecT_lt hF
  obtain ⟨eP, eL⟩ := Layout.FromElemVecFormT.hdr_keep (M := M) (M' := FwMem top M m (regs .x11) d)
    (a := top + 18446744073709551128#64) hlt fun b h1 h2 => hG4 b (by rw [eF] at h1; omega) (by rw [eF] at h2; omega)
  have hPb : (vecLen M (top + 18446744073709551128#64)).toNat = 0 ∨
      (vecPtr M (top + 18446744073709551128#64)).toNat + 24 * (vecLen M (top + 18446744073709551128#64)).toNat
        ≤ (env.next M).toNat := by
    rcases (Layout.FormReprT.vecT_buf hF).1 with h0 | ⟨-, h2, -⟩
    · exact .inl h0
    · unfold Env.Live at h2; exact .inr (by omega)
  have hFo' : FormsOk env W (FwMem top M m (regs .x11) d)
      (vecPtr (FwMem top M m (regs .x11) d) (top + 18446744073709551128#64))
      (vecLen (FwMem top M m (regs .x11) d) (top + 18446744073709551128#64)).toNat := by
    rw [eP, eL]; exact hFoW.keep hPb (by rw [hN]) hH
  obtain ⟨hFS, -⟩ := fsep_of hFW hFo' (by rw [hN]; exact hnM)
  -- the totals
  have e3 : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  have hBW : BaseM env ret top regs m (FwMem top M m (regs .x11) d) := hLI.2.2.2.2.2.2.1
  have hw3 : InWin env (top + 18446744073709551104#64) 24 :=
    (frs hO hBW hlim hW.top_le (a := top + 18446744073709551104#64) (n := 24) (by rw [e3]; omega)
      (by rw [e3]; omega)).1
  have hT : VecT env (FwMem top M m (regs .x11) d) (top + 18446744073709551104#64) 16 :=
    vecT_e hw3 (slot_al h16 (by decide)) (by rdw; exact t0) (by rdw; exact t16)
  -- the sides
  have hwl : M.getMem (top + 18446744073709550936#64) = 16#64 := by
    have := hCm.2.2.1
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
    exact this
  have hQ0 : FR (top.toNat - 424) (top.toNat - 400) M (FwMem top M m (regs .x11) d) := by unfold FwMem W23; frs
  have hQ1 : FR (top.toNat - 344) (top.toNat - 320) M (FwMem top M m (regs .x11) d) := by unfold FwMem W23; frs
  have e0 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
  have e1 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by tn
  refine ⟨hLI, hTX, hv, hd, hp, ?_, (fi_keep hFI hlim hG4 hH (by rw [hN])).1, fun j hj => ?_⟩
  · obtain ⟨l, bc, hA, hI, hRo, hb, hpl⟩ := layMW_keep hLW hCm.1 hlim f2 hH
    refine ⟨l, bc, W, hA, hI, hRo, hb, hpl, hFS, hT, ?_, ?_, .inl ?_⟩
    · rw [Runtime.VecHdrT.vecLen_eq]; rdw; rw [t16]; rfl
    · rw [Runtime.VecHdrT.vecPtr_eq]; rdw; exact t8.symm
    · rw [Runtime.VecHdrT.vecCap_eq]; rdw; rw [t0]; rfl
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [show top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * 0) = top + 18446744073709551192#64 from
          BitVec.add_zero _, hQ0.len (by omega) (by rw [e0]) (by rw [e0]; omega)]
        exact hFL.1
      · rw [show top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * 0 + 56) = top + 18446744073709551248#64 by
          rw [BitVec.add_assoc]; rfl]
        have r : (FwMem top M m (regs .x11) d).getMem (top + 18446744073709551248#64) =
            M.getMem (top + 18446744073709550632#64) := by rdw
        rw [r, ha8, hwl]; decide
    · refine ⟨?_, ?_⟩
      · rw [show top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * 1) = top + 18446744073709551272#64 by
          rw [BitVec.add_assoc]; rfl, hQ1.len (by omega) (by rw [e1]) (by rw [e1]; omega)]
        exact hFL.2
      · rw [show top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * 1 + 56) = top + 18446744073709551328#64 by
          rw [BitVec.add_assoc]; rfl]
        have r : (FwMem top M m (regs .x11) d).getMem (top + 18446744073709551328#64) =
            M.getMem (top + 18446744073709550936#64) := by rdw
        rw [r, hwl]; decide
    · refine ⟨?_, ?_⟩
      · rw [show top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * 2) = top + 18446744073709551352#64 by
          rw [BitVec.add_assoc]; rfl, Runtime.VecHdrT.vecLen_eq]
        rdw
        rfl
      · rw [show top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * 2 + 56) = top + 18446744073709551408#64 by
          rw [BitVec.add_assoc]; rfl]
        have r : (FwMem top M m (regs .x11) d).getMem (top + 18446744073709551408#64) = 1#64 := by rdw
        rw [r]; decide

set_option rv_sym.heap true in
/-- **The sides' records with no abort**: from `F2InvB` (instruction 428) to `LInvB0` (477). -/
theorem fw3B_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hst : inWindow L.d_c16_4cbbd8ca.addr 16 = true ∧ L.d_c16_4cbbd8ca.addr.toNat % 8 = 0)
    {need : Nat} (hn : 1152 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hnext : ∀ R M, LInvB0 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, F2InvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, h23, h24, h26, h27, h20, h21, h25, h18, h19, h22, hRest⟩, hExt⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hwL : InWin env (regs .x11) 192 := hC.lay.1
  have haL : (regs .x11).toNat % 8 = 0 := hC.lay.2.1
  have hc0 := hRest.1.1.2.1
  have hX := PLift.up (And.intro hRest hExt)
  have hCX := PLift.up hC
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551192#64 ∧
    R .x23 = regs .x11 ∧ R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧
    R .x18 = M.getMem (top + 18446744073709550928#64) ∧ R .x19 = M.getMem (top + 18446744073709550936#64) ∧
    R .x22 = 8#64 := ⟨h2, h8, h9, h23, h24, h26, h27, h20, h21, h25, h18, h19, h22⟩
  clear hRest hExt hC h2 h8 h9 h23 h24 h26 h27 h20 h21 h25 h18 h19 h22
  rv_introT hR
  rv_symT hp stop [954] with [hL, hlim, hwL, haL]
  obtain ⟨⟨hB, hCm, hV, hV0, hV1, hb0, ha8, t0, t8, t16, hc0', hF, hFl, M0, hm0, ⟨hS1, hS2⟩, hCl0, hFR0, hFo⟩,
    hXB, hFI, hFL, W, hLW, hFoW⟩ := hX.down
  exact hnext _ (FwMem top M m (regs .x11) (L.d_c16_4cbbd8ca.hi + L.d_c16_4cbbd8ca.lo))
    (fw3_invB hCX.down hlim h16 hW (by rw [hL.d_c16_4cbbd8ca]; exact hst) rfl rfl rfl rfl rfl hB hCm hV hV0 hV1 hb0
      ha8 t0 t8 t16 hc0' hF hFl hm0 ⟨hS1, hS2⟩ hCl0 hFR0 hFo hXB hFI hFL hLW hFoW)

end Rv64mc.Proof.Bus.BusBalB.PB
