/-
  Rv64mc.Proof.Bus.BusBalB.PCH2

  The side loop's head with no abort, its first table's setup (template labels 502 to 535 or 548):
  `BusBalT.SideT1a`'s `t1a_ok` with `alloc`'s and `reserve`'s no-abort contracts with heap use, `HX` carried. The
  table has `3` or `0` elements (`sizes_at`), so its bytes' size check (`handle_error`) passes; `alloc` charges at most
  `16 * 3 + 7`, `reserve` at the temporary header at most `rsB 3` (`rs_sealedB`: no growth, the capacity being the
  additional count).

  ## Main definitions

  * `AllocW`, `rsB`, `tabB`, `c1B`, `RsPreB`, `RsPostB`

  ## Main results

  * `head_fit`, `rs_sealedB`, `hx_st7`, `t1aB`
-/

import Rv64mc.Proof.Bus.BusBalB.PCH1
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.AllocB

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Bus.GkrT (VecOk)
open Rv64mc.Proof.Bus.BusBalT (Ctx LInv BodyK RInv1 RW BLA SlA SlB T1Sl T1LInv T1Inv St7 RsPre RsPost bodyK_none
  bodyK_slot linv_lframe next_slot sh4w end_eq' z4 kpf pre_rs post_rs fin_rs frs base_post sponge_keep fkeep_of
  hkeep_of)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

/-- `alloc` with no abort and its heap use (`BoolB1a.allocW`). -/
def AllocW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => AllocPre regs m ∧ Fits env Runtime.AllocB.allocBudget regs m)
    (fun regs m r' m' => AllocPost env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m)

/-- `reserve`'s charge at the temporary header of `n` elements, capacity `n`, length `0`. -/
abbrev rsB (n : Nat) : Nat := (3 * n + 8) * 16 + 7

/-- A table of at most `n` elements' setup: `alloc` and `reserve`. -/
abbrev tabB (n : Nat) : Nat := (16 * n + 7) + rsB n

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **The head's charges fit**: `NEXT` within `c` of the iteration's start and `c + d` within `headB`. -/
theorem head_fit {k c d : Nat} {M1 M : MachineState} (hCB : CtxB env top regs m) (hk : k < 3)
    (h : HX env top regs m k M1 c M) (hd : c + d ≤ headB) : (env.next M).toNat + d ≤ env.heapEnd.toNat := by
  have h1 := h.1.1.2
  have h2 := h.2.2
  have h3 := hCB.fit
  have h4 := side_fit
  have h5 : k * cS + cS ≤ 3 * cS := by
    have := Nat.mul_le_mul_right cS (show k + 1 ≤ 3 by omega); rw [Nat.add_mul] at this; omega
  unfold bbB at h3
  omega

/-- `reserve`'s arguments with no abort, sealed: `RsPre`, at most `51` elements, the heap holding `rsB n`. -/
@[irreducible] def RsPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (n : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  RsPre env ret top regs m n r M' ∧ n.toNat ≤ 51 ∧ (env.next M').toNat + rsB n.toNat ≤ env.heapEnd.toNat

/-- After `reserve` with no abort, sealed: `RsPost`, the ground word kept, `NEXT` within `rsB n`. -/
@[irreducible] def RsPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (n : Word)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  RsPost env ret top regs m r M' r' m' ∧ m'.getMem (regs .x12) = M'.getMem (regs .x12) ∧
    (env.next m').toNat ≤ (env.next M').toNat + rsB n.toNat

/-- **`reserve`'s no-abort contract at the temporary header** (`sp + 0x3d0`), from `RsPreB` to `RsPostB`. -/
theorem rs_sealedB {p : Lprog (Op Reg) Reg} {j needR : Nat}
    (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p j needR) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (n : Word) :
    HoldsT env p j needR (RsPreB env ret top regs m n) (RsPostB env ret top regs m n) GrowOut := by
  have hO := hC.tO
  have hgT := hC.hT
  have hsl : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  have ec : rvCapAt (top + 18446744073709551440#64) = top + 18446744073709551440#64 := by
    simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have ep : rvPtrAt (top + 18446744073709551440#64) = top + 18446744073709551448#64 := by
    simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
  have el : top + 18446744073709551440#64 + 16#64 = top + 18446744073709551456#64 := by
    rw [BitVec.add_assoc]; rfl
  have ep8 : top + 18446744073709551440#64 + 8#64 = top + 18446744073709551448#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hrs (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold RsPreB RsPre at hcp
    obtain ⟨⟨e2, e10, e11, h0, h16, hb, hk, hB⟩, h51, hfit⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551440#64) (n := 24) (by omega)
      (by omega)
    have h24 : Layouts.Vec.byteSize = 24 := rfl
    have h16' : Layouts.RawVecInner.byteSize = 16 := rfl
    have own16 : env.Owned M' (top + 18446744073709550464#64) (top + 18446744073709551440#64) 16 :=
      ⟨ho.1.imp (fun h => by omega) id, by have := ho.2; omega⟩
    have hvt := GkrT.vecT_of hw (by rw [hsl]; omega) h0 (by rw [ep8]) (by rw [el, h16])
      (⟨hb, by simp, by omega⟩ : VecOk env M' _ _ _)
    have ecap : (vecCap M' (r .x10)).toNat = n.toNat := by rw [e10, Runtime.VecHdrT.vecCap_eq, h0]
    have elen : (vecLen M' (r .x10)).toNat = 0 := by rw [e10, Runtime.VecHdrT.vecLen_eq, el, h16]; rfl
    have ex : (r .x11).toNat = n.toNat := by rw [e11]
    refine ⟨?_, by rw [e10]; exact hvt, ?_, ?_⟩
    · unfold ReservePre GrowPre
      rw [e2, e10, ec, ep, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16]
      rw [h24, h16']
      refine ⟨ho, ⟨own16, by decide, by decide, by decide, ?_, by omega⟩, by simp⟩
      rcases hb with hb | hb
      · exact .inl hb
      · exact .inr hb.2.1
    · rw [ecap, elen, ex]; omega
    · unfold Fits Runtime.ReserveB.reserveBudget
      rw [ecap, elen, ex]
      have e : rsB n.toNat = (3 * n.toNat + 8) * 16 + 7 := rfl
      rw [e] at hfit
      rw [show 2 * n.toNat + 0 + n.toNat + 8 = 3 * n.toNat + 8 by ring]
      exact hfit
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold RsPreB RsPre at hcp
    obtain ⟨⟨e2, e10, e11, h0, h16, -, hk, hB⟩, h51, -⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    obtain ⟨⟨hPT, -, -⟩, hbud⟩ := hP
    have ecap : (vecCap M' (r .x10)).toNat = n.toNat := by rw [e10, Runtime.VecHdrT.vecCap_eq, h0]
    have elen : (vecLen M' (r .x10)).toNat = 0 := by rw [e10, Runtime.VecHdrT.vecLen_eq, el, h16]; rfl
    have ex : (r .x11).toNat = n.toNat := by rw [e11]
    have ho : ∀ a, GrowOut r M' a → top.toNat - 176 ≤ a.toNat ∧ a.toNat < top.toNat - 160 := fun a h => by
      unfold GrowOut at h
      rw [e10, ec, ep] at h
      rcases h with h | h <;> rw [h]
      · rw [hsl]; omega
      · have : (top + 18446744073709551448#64).toNat = top.toNat - 168 := by tn
        rw [this]; omega
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold RsPostB RsPost
    obtain ⟨-, hkp, -⟩ := hPT
    rw [e10, e11, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16] at hkp
    obtain ⟨k1, k2⟩ := hkp (by simp)
    simp only [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, ep8] at k1 k2
    have esp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    refine ⟨⟨base_post hO hB hlim hf hc hst
      (fun a h => .inl ⟨(ho a h).1.trans' (by omega), by have := ho a h; omega⟩)
      (sponge_keep hB hlim (fun a h1 h2 => ?_) fun a h => .inl ⟨(ho a h).1.trans' (by omega),
        by have := ho a h; omega⟩),
      fkeep_of (lo := top.toNat - 176) (hi := top.toNat - 160) hO hB hlim hf (fun a h => .inl (ho a h)),
      hkeep_of hO hB hlim hf (fun a h => .inl ((ho a h).1.trans' (by omega))), ?_, ?_⟩,
      hf.getMem_above (by rw [esp]; omega) (by rw [esp]; omega) (fun h => by have := ho _ h; omega), ?_⟩
    · rcases h1 with h1 | h1
      · exact hf.getMem_below_next hB.1.1.2.1 h1 h2
      · exact hf.getMem_above (by tn) h1 h2
    · rw [k1, h0]
    · exact k2
    · unfold Runtime.ReserveB.reserveBudget at hbud
      rw [ecap, elen, ex] at hbud
      have e : rsB n.toNat = (3 * n.toNat + 8) * 16 + 7 := rfl
      rw [e, ← show 2 * n.toNat + 0 + n.toNat + 8 = 3 * n.toNat + 8 by ring]
      exact hbud

/-- `HX` across the stores before `reserve` (`St7`). -/
theorem hx_st7 {k c : Nat} {M1 X : MachineState} {c' t : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : HX env top regs m k M1 c X) :
    HX env top regs m k M1 c (St7 top k M1 X c' t) :=
  hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) (hx_slot hC hlim
    (by decide) (hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) h))))))

/-- The first table's stage: its setup. -/
abbrev c1B : Nat := tabB 3

set_option rv_sym.heap true in
/-- **The first table's setup** (labels 502 to 535 or 548), `HX` carried: `alloc` within `16 n1 + 7`, `reserve`
    within `rsB n1`, `n1 ≤ 3`. -/
theorem t1aB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR : Nat} (hnA : 1152 + needA ≤ need) (hnR : 1152 + needR ≤ need)
    (hal : AllocW env p L.alloc.idx needA) (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat) (M1 : MachineState)
    (hloop : ∀ t R M, T1LInv env ret top regs m k M1 t 0 R M ∧ HX env top regs m k M1 c1B M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1070, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ t R M, T1Inv env ret top regs m k M1 t R M ∧ HX env top regs m k M1 c1B M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1096, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInv1 env ret top regs m k M1 R M ∧ HX env top regs m k M1 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1004, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, h24, hk3, h18, h22, h27, h9, h21, h25, h20, h19, h26, hK, hSA⟩, hH⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hrs' := rs_sealedB (ret := ret) hrs hC hlim htop h16 (vecLen M1 (BLA top k))
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = 9223372036854775800#64 ∧ R .x18 = BLA top k ∧ R .x22 = vecLen M1 (BLA top k) ∧
      R .x27 = vecLen M1 (BLA top k) <<< 4 ∧ R .x9 = vecPtr M1 (BLA top k) ∧ R .x21 = RW top k 8 M1 ∧
      R .x25 = RW top k 16 M1 ∧ R .x20 = RW top k 32 M1 ∧ R .x19 = RW top k 48 M1 ∧ R .x26 = RW top k 64 M1 :=
    ⟨h2, h8, h23, h24, h18, h22, h27, h9, h21, h25, h20, h19, h26⟩
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  obtain ⟨R1, hI⟩ := hK.2.1
  have hn3 : (vecLen M1 (BLA top k)).toNat ≤ 3 := by
    rw [(sizes_at hk3 hI hH.1).1]; split <;> omega
  have hfit := head_fit (d := c1B) hCB hk3 hH (by unfold headB c1B tabB rsB; omega)
  have hn16 : (vecLen M1 (BLA top k)).toNat * 16 < 2 ^ 63 := by omega
  have e4 := sh4w hn16
  have hX := PLift.up (And.intro hK (And.intro hSA hH))
  clear hB h2 h8 h23 h24 h18 h22 h27 h9 h21 h25 h20 h19 h26 hK hSA hI hH
  rv_introT hR
  rv_symT hp stop [1070, 1096] with [hL, hlim, hn3] using [hal, hrs']
  · -- `reserve`'s arguments, the table empty
    have hz := (z4 hn16).1 hc
    obtain ⟨hK, hA, -⟩ := hX.down
    unfold RsPreB RsPre
    refine ⟨⟨rfl, rfl, rfl, by rds; exact hz.symm, by rds, .inl (by rw [hz]; rfl), hn16,
      (pre_rs (c := 0#64) (t := 8#64) hC.tO hlim hK hA).1.1⟩, by omega, ?_⟩
    have : c1B = 334 := rfl
    have : rsB (vecLen M1 (BLA top k)).toNat ≤ 279 := by unfold rsB; omega
    nxf; omega
  · -- the table empty, past its loop
    have hz := (z4 hn16).1 hc_1
    obtain ⟨hK, hA, hH⟩ := hX.down
    unfold RsPostB at hret1_16
    obtain ⟨hP1, hg1, hb1⟩ := hret1_16
    obtain ⟨k3, a3, b3⟩ := pre_rs (c := 0#64) (t := 8#64) hC.tO hlim hK hA
    obtain ⟨k4, a4, b4, e1, e2, e3⟩ := post_rs hlim k3 a3 b3 hP1 hret1_14.1
    have x4 := hx_step (hx_st7 (c' := 0#64) (t := 8#64) hC hlim hH) hg1 hb1
    have el : MachineState.getMem m1 (top + 18446744073709551456#64) = 0#64 := by rw [e3]; rds
    have ep : MachineState.getMem m1 (top + 18446744073709551448#64) = 8#64 := by rw [e2]; rds
    rw [el, ep]
    obtain ⟨k5, a5, b5⟩ := fin_rs (u := 8#64) (v := 0#64) hC.tO hlim k4 a4 b4
    refine hnext 8#64 _ _ ⟨⟨rfl, rfl, rfl, rfl, hk3, rfl, rfl, rfl, k5, a5, b5,
      ⟨by rds, by rds; exact hz.symm, ?_⟩, .inl (by rw [hz]; rfl)⟩,
      hx_mono (hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) x4)) ?_⟩
    · rds; rw [e1]; rds; exact hz.symm
    · have : rsB (vecLen M1 (BLA top k)).toNat ≤ rsB 3 := by unfold rsB; omega
      unfold c1B tabB; omega
  · exact absurd ((z4 hn16).1 hc_1) hc
  · rw [e4]; omega
  · show (env.next M).toNat + ((vecLen M1 (BLA top k) <<< 4).toNat + 7) ≤ env.heapEnd.toNat
    have : c1B = 334 := rfl
    rw [e4]; omega
  · exact absurd hret2_16 (by rw [hc]; simp only [BitVec.toNat_ofNat]; omega)
  · -- `reserve`'s arguments after `alloc`
    obtain ⟨hK, hA, -⟩ := hX.down
    obtain ⟨k2, -⟩ := bodyK_none hC.tO hlim hK hret2_14 hret2_20 hret2_15 keep2_1
    have hA2 : SlA top k M1 m2 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [kpf keep2_1 hlim (by decide)]
      exacts [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2]
    have g18 := hret2_18
    rw [e4] at g18
    unfold RsPreB RsPre
    refine ⟨⟨rfl, rfl, rfl, by rds, by rds, ?_, hn16, (pre_rs hC.tO hlim k2 hA2).1.1⟩, by omega, ?_⟩
    · rds
      refine .inr ⟨by omega, ?_, hret2_17⟩
      unfold Env.Live; nxf; omega
    · have : c1B = 334 := rfl
      have : rsB (vecLen M1 (BLA top k)).toNat ≤ 279 := by unfold rsB; omega
      have b2 : (env.next m2).toNat ≤ (env.next M).toNat + (16 * (vecLen M1 (BLA top k)).toNat + 7) := by
        have h := hret2_19
        rw [show Runtime.AllocB.allocBudget _ M = (vecLen M1 (BLA top k) <<< 4).toNat + 7 from rfl, e4] at h
        exact h
      nxf; omega
  · exact absurd ((z4 hn16).2 hc) hc_1
  · -- the table nonempty, to its loop
    obtain ⟨hK, hA, hH⟩ := hX.down
    have hn1 := hK.2.2.2.2.2.2
    obtain ⟨k2, -⟩ := bodyK_none hC.tO hlim hK hret2_14 hret2_20 hret2_15 keep2_1
    have hA2 : SlA top k M1 m2 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [kpf keep2_1 hlim (by decide)]
      exacts [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2]
    have g18 := hret2_18
    rw [e4] at g18
    have b2 : (env.next m2).toNat ≤ (env.next M).toNat + (16 * (vecLen M1 (BLA top k)).toNat + 7) := by
      have h := hret2_19
      rw [show Runtime.AllocB.allocBudget _ M = (vecLen M1 (BLA top k) <<< 4).toNat + 7 from rfl, e4] at h
      exact h
    have x2 := hx_call hC hlim hH keep2_1 b2
    unfold RsPostB at hret4_16
    obtain ⟨hP4, hg4, hb4⟩ := hret4_16
    obtain ⟨k3, a3, b3⟩ := pre_rs (c := vecLen M1 (BLA top k)) (t := r2 .x10) hC.tO hlim k2 hA2
    obtain ⟨k4, a4, b4, e1, e2, e3⟩ := post_rs hlim k3 a3 b3 hP4 hret4_14.1
    have x4 := hx_step (hx_st7 (c' := vecLen M1 (BLA top k)) (t := r2 .x10) hC hlim x2) hg4 hb4
    have n4 := hret4_14.1
    simp (disch := decide) only [next_slot hlim] at n4
    have el : MachineState.getMem m4 (top + 18446744073709551456#64) = 0#64 := by rw [e3]; rds
    have ep : MachineState.getMem m4 (top + 18446744073709551448#64) = r2 .x10 := by rw [e2]; rds
    have w1 := k4.2.2.1.2.1 (top + 18446744073709550696#64) (by tn) (by tn)
    have w2 := k4.2.2.1.2.1 (top + 18446744073709550704#64) (by tn) (by tn)
    rw [el, ep, w1, w2]
    simp only [BitVec.zero_shiftLeft, BitVec.add_zero]
    obtain ⟨k5, a5, b5⟩ := fin_rs (u := r2 .x10) (v := vecLen M1 (BLA top k)) hC.tO hlim k4 a4 b4
    have hpos : 0 < (vecLen M1 (BLA top k)).toNat :=
      Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    refine hloop (r2 .x10) _ _ ⟨⟨rfl, rfl, rfl, rfl, hk3, rfl, rfl, end_eq' _ _, rfl, rfl, rfl, rfl, rfl, hpos,
      k5, a5, b5, ⟨by rds, by rds, ?_⟩, by omega, ?_, hret2_17⟩,
      hx_mono (hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) x4)) ?_⟩
    · rds; rw [e1]; rds
    · nxf; omega
    · have : c1B = 334 := rfl
      unfold rsB; omega
end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.rs_sealedB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.rs_sealedB

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.t1aB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.t1aB
