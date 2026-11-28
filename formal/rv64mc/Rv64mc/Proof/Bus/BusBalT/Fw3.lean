/-
  Rv64mc.Proof.Bus.BusBalT.Fw3

  The framework and forms part's stores (instructions 428 to 477) of `verify_bus_balance`: the three sides' records
  at `sp + 0x2d8` (fingerprints, blocks, bus layout, weights: side 2's the static `[ONE]` at `d_c16_4cbbd8ca`), the
  totals' pointer at `sp + 0x68`, the forms' pointer and length at `sp + 0xc8`, `sp + 0xd0`, the tables' pointer at
  `sp + 0xb8`, side `0` in `x23`; then `LInv 0` at the side loop's head. No call: `LInv`'s facts come from `F2Inv`'s
  through the 32 stores into the frame (`KR`, `HK`, `FR`), the forms' `FSep` from `FormsOk` (`fsep_of`).

  Side 2's weights are a static slice: `fw3_ok` takes its window and alignment as a static-data hypothesis (`hst`),
  as `bs1_ok` does for `eq_factors`.

  ## Main results

  * `lay_set`, `fw3_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.Fw2

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

/-- **A read of the `Layout` through a store into the frame**: the `Layout` lies below `NEXT` at the entry or at or
    above `top`. -/
theorem lay_set (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) {c v : Word} {k : Nat} (hc : 18446744073709550464 ≤ c.toNat)
    (hk : k < 192) :
    (X.setMem (top + c) v).getMem (regs .x11 + BitVec.ofNat 64 k) = X.getMem (regs .x11 + BitVec.ofNat 64 k) := by
  have hl := env.layout
  have hw := hC.lay.1.lt
  have hO := hC.lay.2.2.1
  have := c.isLt
  refine GkrT.rd_set ?_
  rw [toNat_add_ofNat (by omega), BitVec.toNat_add]
  rcases hO.1 with h | h <;> omega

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
/-- `BaseM` through a chain of stores into the frame. -/
local macro "bss" : tactic => `(tactic|
  ((repeat (refine bs_slot hO hlim (by decide) (by decide) ?_)); exact hB))

set_option hygiene false in
/-- `NEXT` through a chain of stores into the frame. -/
local macro "nxs" : tactic => `(tactic|
  repeat (first | rfl | (rw [next_slot hlim (by decide)])))

/-- The memory after the first 23 of the part's stores (instructions 429 to 463). -/
abbrev W23 (top : Word) (M m : MachineState) (a : Word) : MachineState :=
  ((((((((((((((((((((((M.setMem (top + 18446744073709551176#64) 0#64).setMem (top + 18446744073709551184#64)
    3#64).setMem (top + 18446744073709551216#64) (m.getMem (a + 32#64))).setMem (top + 18446744073709551224#64)
    (m.getMem (a + 40#64))).setMem (top + 18446744073709551232#64) (top + 18446744073709550752#64)).setMem
    (top + 18446744073709551240#64) (M.getMem (top + 18446744073709550640#64))).setMem
    (top + 18446744073709551248#64) (M.getMem (top + 18446744073709550632#64))).setMem
    (top + 18446744073709551256#64) (M.getMem (top + 18446744073709550720#64))).setMem
    (top + 18446744073709551264#64) (M.getMem (top + 18446744073709550712#64))).setMem
    (top + 18446744073709551296#64) (m.getMem (a + 56#64))).setMem (top + 18446744073709551304#64)
    (m.getMem (a + 64#64))).setMem (top + 18446744073709551312#64) (top + 18446744073709550808#64)).setMem
    (top + 18446744073709551320#64) (M.getMem (top + 18446744073709550928#64))).setMem
    (top + 18446744073709551328#64) (M.getMem (top + 18446744073709550936#64))).setMem
    (top + 18446744073709551336#64) (M.getMem (top + 18446744073709550720#64))).setMem
    (top + 18446744073709551344#64) (M.getMem (top + 18446744073709550712#64))).setMem
    (top + 18446744073709551352#64) 0#64).setMem (top + 18446744073709550568#64) 8#64).setMem
    (top + 18446744073709551360#64) 8#64).setMem (top + 18446744073709551368#64) 0#64).setMem
    (top + 18446744073709551376#64) (m.getMem (a + 80#64))).setMem (top + 18446744073709550664#64)
    (M.getMem (top + 18446744073709551136#64))).setMem (top + 18446744073709550672#64)
    (M.getMem (top + 18446744073709551144#64))

/-- The memory after the part's 31 stores (instructions 429 to 475), side 2's weights at `d`. -/
abbrev FwMem (top : Word) (M m : MachineState) (a d : Word) : MachineState :=
  (((((((((W23 top M m a).setMem (top + 18446744073709550648#64) ((W23 top M m a).getMem (a + 8#64))).setMem
    (top + 18446744073709551384#64) (m.getMem (a + 88#64))).setMem (top + 18446744073709551392#64)
    (top + 18446744073709550864#64)).setMem (top + 18446744073709551400#64) d).setMem
    (top + 18446744073709551408#64) 1#64).setMem (top + 18446744073709551416#64) 0#64).setMem
    (top + 18446744073709551424#64) 0#64).setMem (top + 18446744073709551432#64) 0#64)

set_option hygiene false in
/-- Reads through the part's stores. -/
local macro "rdw" : tactic => `(tactic| (unfold FwMem W23; rdf))

/-- **`LInv 0` after the part's stores**, from `F2Inv`'s memory facts. -/
theorem fw3_inv (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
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
      (vecLen M (top + 18446744073709551128#64)).toNat) :
    LInv env ret top regs m 0 R (FwMem top M m (regs .x11) d) := by
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hO := hC.tO
  have hnM := hB.1.1.2.1
  have hn0 := hB.1.1.1
  have hnm : (env.next m).toNat ≤ env.heapEnd.toNat := by omega
  have htop := hW.top_le
  have hK : KR top M (FwMem top M m (regs .x11) d) := by unfold FwMem W23; krs
  have hH : HK env M (FwMem top M m (regs .x11) d) := by unfold FwMem W23; hks
  have hN : env.next (FwMem top M m (regs .x11) d) = env.next M := by unfold FwMem W23; nxf
  have hBW : BaseM env ret top regs m (FwMem top M m (regs .x11) d) := by unfold FwMem W23; bss
  have a := ar_km ht
  have eT : (top + 18446744073709551040#64).toNat = top.toNat - 576 := by tn
  have hCm' : CMem env top m (FwMem top M m (regs .x11) d) (regs .x11) :=
    cmem_keep hCm hlim hK.1 (fun x h1 h2 => hK.2 x h1 (a.1 _ h2)) (fun x h1 h2 => hK.2 x (a.2.1 _ h1) (a.2.2.1 _ h2))
      (by rw [hN])
  have hV' := hK.2.vecT hV (by rw [hN]) (by rw [eT]; exact a.2.2.2.2.2.1) (by rw [eT]; exact a.2.2.2.2.2.2)
  -- the forms' header and `FormsOk`, kept
  have eF : (top + 18446744073709551128#64).toNat = top.toNat - 488 := by tn
  have hG : FR (top.toNat - 488) (top.toNat - 464) M (FwMem top M m (regs .x11) d) := by unfold FwMem W23; frs
  have hFW := hG.vecT hF (by rw [hN]) (by rw [eF]) (by rw [eF]; omega)
  have hlt := Layout.FormReprT.vecT_lt hF
  obtain ⟨eP, eL⟩ := Layout.FromElemVecFormT.hdr_keep (M := M) (M' := FwMem top M m (regs .x11) d)
    (a := top + 18446744073709551128#64) hlt fun b h1 h2 => hG b (by rw [eF] at h1; omega) (by rw [eF] at h2; omega)
  have hPb : (vecLen M (top + 18446744073709551128#64)).toNat = 0 ∨
      (vecPtr M (top + 18446744073709551128#64)).toNat + 24 * (vecLen M (top + 18446744073709551128#64)).toNat
        ≤ (env.next M).toNat := by
    rcases (Layout.FormReprT.vecT_buf hF).1 with h0 | ⟨-, h2, -⟩
    · exact .inl h0
    · unfold Env.Live at h2; exact .inr (by omega)
  have hFo' : FormsOk env (env.next M0) (FwMem top M m (regs .x11) d)
      (vecPtr (FwMem top M m (regs .x11) d) (top + 18446744073709551128#64))
      (vecLen (FwMem top M m (regs .x11) d) (top + 18446744073709551128#64)).toNat := by
    rw [eP, eL]; exact hFo.keep hPb (by rw [hN]) hH
  obtain ⟨hFS, hBF⟩ := fsep_of hFW hFo' (by rw [hN]; exact hnM)
  -- the sides
  have hSide : ∀ j, j < 3 → SideOk env top m (FwMem top M m (regs .x11) d) (regs .x11)
      (top + 18446744073709551192#64) j := by
    have hwl : M.getMem (top + 18446744073709550936#64) = 16#64 := by
      have := hCm.2.2.1
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
      exact this
    have hww : inWindow (M.getMem (top + 18446744073709550928#64))
        (16 * (M.getMem (top + 18446744073709550936#64)).toNat) = true ∧
        (M.getMem (top + 18446744073709550928#64)).toNat % 8 = 0 := by
      have q := bufw hCm.2.1 hnM
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at q
      rcases q with h0 | ⟨-, hw, hal⟩
      · rw [hwl] at h0; exact absurd h0 (by decide)
      · exact ⟨hw.inWindow hW, hal⟩
    intro j hj
    unfold SideOk
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
      have hQ : FR (top.toNat - 424) (top.toNat - 400) M (FwMem top M m (regs .x11) d) := by unfold FwMem W23; frs
      have e0 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
      refine ⟨hQ.vecT hV0 (by rw [hN]) (by rw [e0]) (by rw [e0]; omega), by rdw, by rdw, by rdw, ?_, ?_⟩
      · have r1 : (FwMem top M m (regs .x11) d).getMem (top + 18446744073709551240#64) =
            M.getMem (top + 18446744073709550928#64) := by rdw; exact hb0
        have r2 : (FwMem top M m (regs .x11) d).getMem (top + 18446744073709551248#64) =
            M.getMem (top + 18446744073709550936#64) := by rdw; exact ha8
        rw [r1, r2]; exact hww.1
      · have r1 : (FwMem top M m (regs .x11) d).getMem (top + 18446744073709551240#64) =
            M.getMem (top + 18446744073709550928#64) := by rdw; exact hb0
        rw [r1]; exact hww.2
    · simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
      have hQ : FR (top.toNat - 344) (top.toNat - 320) M (FwMem top M m (regs .x11) d) := by unfold FwMem W23; frs
      have e1 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by tn
      refine ⟨hQ.vecT hV1 (by rw [hN]) (by rw [e1]) (by rw [e1]; omega), by rdw, by rdw, by rdw, ?_, ?_⟩
      · have r1 : (FwMem top M m (regs .x11) d).getMem (top + 18446744073709551320#64) =
            M.getMem (top + 18446744073709550928#64) := by rdw
        have r2 : (FwMem top M m (regs .x11) d).getMem (top + 18446744073709551328#64) =
            M.getMem (top + 18446744073709550936#64) := by rdw
        rw [r1, r2]; exact hww.1
      · have r1 : (FwMem top M m (regs .x11) d).getMem (top + 18446744073709551320#64) =
            M.getMem (top + 18446744073709550928#64) := by rdw
        rw [r1]; exact hww.2
    · simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
      have e2 : (top + 18446744073709551352#64).toNat = top.toNat - 264 := by tn
      have hw2 : InWin env (top + 18446744073709551352#64) 24 :=
        (frs hO hBW hlim htop (a := top + 18446744073709551352#64) (n := 24) (by rw [e2]; omega)
          (by rw [e2]; omega)).1
      refine ⟨vecT_e hw2 (slot_al h16 (by decide)) (by rdw) (by rdw), by rdw, by rdw, by rdw, ?_, ?_⟩
      · have r1 : (FwMem top M m (regs .x11) d).getMem (top + 18446744073709551400#64) = d := by rdw
        have r2 : (FwMem top M m (regs .x11) d).getMem (top + 18446744073709551408#64) = 1#64 := by rdw
        rw [r1, r2]; exact hst.1
      · have r1 : (FwMem top M m (regs .x11) d).getMem (top + 18446744073709551400#64) = d := by rdw
        rw [r1]; exact hst.2
  -- the totals
  have e3 : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  have hw3 : InWin env (top + 18446744073709551104#64) 24 :=
    (frs hO hBW hlim htop (a := top + 18446744073709551104#64) (n := 24) (by rw [e3]; omega) (by rw [e3]; omega)).1
  have hT : VecT env (FwMem top M m (regs .x11) d) (top + 18446744073709551104#64) 16 :=
    vecT_e hw3 (slot_al h16 (by decide)) (by rdw; exact t0) (by rdw; exact t16)
  have hCp : (env.next m).toNat ≤ (vecPtr (FwMem top M m (regs .x11) d) (top + 18446744073709550968#64)).toNat := by
    have eC : (top + 18446744073709550968#64 + 8#64).toNat = top.toNat - 640 := by tn
    rw [Runtime.VecHdrT.vecPtr_eq, hK.2 _ (by rw [eC]; omega) (by rw [eC]; omega),
      hFR0 _ (by rw [eC]; omega) (by rw [eC]; omega), ← Runtime.VecHdrT.vecPtr_eq]
    exact hCl0.2
  refine ⟨r2, r8, r9, r23, r24, by decide, hBW, hCm'.1, hCm'.2.2.2.1, hCm'.2.2.2.2.1, hV', hSide, ?_, ?_, hFW, ?_,
    hBF, ?_, ?_, Nat.zero_le _, hCp, M0, hm0, ⟨by rw [hN]; exact hS.1, fun a ha => (hH a (by have := hS.1; omega)).trans
      (hS.2 a ha)⟩, hCl0.1, ?_, hFS,
    ⟨hT, ?_, ?_, .inl ?_⟩⟩
  · unfold FwMem
    rdf
    unfold W23
    simp (disch := decide) only [lay_set hC hlim hnm]
    exact keep_lay hC (by omega) hB (k := 8) (by decide)
  · rdw; exact hc0'
  · rw [eL]; exact hFl
  · rw [eP, Runtime.VecHdrT.vecPtr_eq]; rdw
  · rw [eL, Runtime.VecHdrT.vecLen_eq]; rdw
  · exact hFR0.trans (by unfold FwMem W23; frs)
  · rw [Runtime.VecHdrT.vecLen_eq]; rdw; rw [t16]; rfl
  · rw [Runtime.VecHdrT.vecPtr_eq]; rdw; exact t8.symm
  · rw [Runtime.VecHdrT.vecCap_eq]; rdw; rw [t0]; rfl

set_option rv_sym.heap true in
/-- **The sides' records**: from `F2Inv` (instruction 428) to `LInv 0` (477). -/
theorem fw3_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hst : inWindow L.d_c16_4cbbd8ca.addr 16 = true ∧ L.d_c16_4cbbd8ca.addr.toNat % 8 = 0)
    {need : Nat} (hn : 1152 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hnext : ∀ R M, LInv env ret top regs m 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, F2Inv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h9, h23, h24, h26, h27, h20, h21, h25, h18, h19, h22, hRest⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hwL : InWin env (regs .x11) 192 := hC.lay.1
  have haL : (regs .x11).toNat % 8 = 0 := hC.lay.2.1
  have hc0 := hRest.1.1.2.1
  have hX := PLift.up hRest
  have hCX := PLift.up hC
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551192#64 ∧
    R .x23 = regs .x11 ∧ R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧
    R .x18 = M.getMem (top + 18446744073709550928#64) ∧ R .x19 = M.getMem (top + 18446744073709550936#64) ∧
    R .x22 = 8#64 := ⟨h2, h8, h9, h23, h24, h26, h27, h20, h21, h25, h18, h19, h22⟩
  clear hRest hC h2 h8 h9 h23 h24 h26 h27 h20 h21 h25 h18 h19 h22
  rv_introT hR
  rv_symT hp stop [954] with [hL, hlim, hwL, haL]
  obtain ⟨hB, hCm, hV, hV0, hV1, hb0, ha8, t0, t8, t16, hc0', hF, hFl, M0, hm0, ⟨hS1, hS2⟩, hCl0, hFR0, hFo⟩ :=
    hX.down
  have hCx := hCX.down
  have hO := hCx.tO
  have hnM := hB.1.1.2.1
  have hn0 := hB.1.1.1
  exact hnext _ (FwMem top M m (regs .x11) (L.d_c16_4cbbd8ca.hi + L.d_c16_4cbbd8ca.lo))
    (fw3_inv hCx hlim h16 hW (by rw [hL.d_c16_4cbbd8ca]; exact hst) rfl rfl rfl rfl rfl hB hCm hV hV0 hV1 hb0 ha8 t0
      t8 t16 hc0' hF hFl hm0 ⟨hS1, hS2⟩ hCl0 hFR0 hFo)

end Rv64mc.Proof.Bus.BusBalT
