/-
  Rv64mc.Proof.Bus.BusBalT.SideT3

  The side loop's body of `verify_bus_balance`, its third table's setup (template labels 600 to 640 or 649): the
  fingerprints' `n3` elements' bytes checked (`handle_error` on overflow), `beta`'s low word, the size bound and the
  two tables' capacities saved (`sp + 0x90`, `0x20`, `0x30`, `0x28`), `alloc(16 n3)` (`handle_error` on null), the
  header at `sp + 0x3d0`, `reserve` (`rs_sealed`), to the xor loop's head (`T3LInv`, label 640) or, with no
  fingerprints, `dot` (`T3Inv`, label 649).

  ## Main definitions

  * `T3Sl`, `T3Mem`, `T3LInv`, `T3Inv`, `Pre4`, `Sh4b`

  ## Main results

  * `fp_buf`, `t3sl_keep`, `pre4`, `sh4b_bodyK`, `mid_rs`, `t3a_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.SideT2L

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

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

/-- The frame words the third table's setup leaves: `beta`'s low word at `sp + 0x90`, the size bound at `sp + 0x20`,
    the two tables' capacities at `sp + 0x30` and `sp + 0x28`, the second table's pointer (`sp + 0x98`) and length
    (`sp + 0x40`). -/
def T3Sl (top : Word) (k : Nat) (M1 M : MachineState) (t2 : Word) : Prop :=
  M.getMem (top + 18446744073709550608#64) = RW top k 64 M1 ∧
    M.getMem (top + 18446744073709550496#64) = 9223372036854775800#64 ∧
    M.getMem (top + 18446744073709550512#64) = vecLen M1 (BLA top k) ∧
    M.getMem (top + 18446744073709550504#64) = M1.getMem (BLA top k + 40#64) ∧
    M.getMem (top + 18446744073709550616#64) = t2 ∧
    M.getMem (top + 18446744073709550528#64) = M1.getMem (BLA top k + 40#64)

/-- What the three tables leave: `BodyK`, the frame words, the first two tables' buffers. -/
def T3Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 : Word) (M : MachineState) : Prop :=
  BodyK env ret top regs m k M1 M ∧ SlC top k M1 M t1 ∧ T3Sl top k M1 M t2 ∧
    TabOk env M1 M t1 (vecLen M1 (BLA top k)).toNat ∧ TabOk env M1 M t2 (M1.getMem (BLA top k + 40#64)).toNat

/-- At the xor loop's head (label 640), `j` of the `n3` fingerprints shifted into the third table `t`: the source
    cursor `x10` and end `x22` in the fingerprints, the store cursor `x11`, the table `x12` and its length `x13`,
    `beta` in `(x16, x17)`; `T3Mem`, the table allocated since `M1`, nonempty. -/
def T3LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧ k < 3 ∧
    R .x10 = RW top k 8 M1 + BitVec.ofNat 64 (16 * j + 8) ∧
    R .x22 = RW top k 8 M1 + BitVec.ofNat 64 (16 * (RW top k 16 M1).toNat + 8) ∧
    R .x11 = t + BitVec.ofNat 64 (16 * j + 8) ∧ R .x12 = t ∧ R .x13 = RW top k 16 M1 ∧
    R .x16 = RW top k 64 M1 ∧ R .x17 = RW top k 72 M1 ∧ j < (RW top k 16 M1).toNat ∧
    T3Mem env ret top regs m k M1 t1 t2 M ∧ (env.next M1).toNat ≤ t.toNat ∧
    t.toNat + 16 * (RW top k 16 M1).toNat ≤ (env.next M).toNat ∧ t.toNat % 8 = 0

/-- Before `dot` (label 649): the third table `x12` and its length `x13`; `T3Mem`, the table allocated since `M1`
    unless empty. -/
def T3Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧ k < 3 ∧
    R .x13 = RW top k 16 M1 ∧ T3Mem env ret top regs m k M1 t1 t2 M ∧
    TabOk env M1 M (R .x12) (RW top k 16 M1).toNat

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **The fingerprints**: side `k`'s record's vector of `E`s, its length's bytes below `2^63`, its buffer, unless
    empty, in the heap's window, below `NEXT` at `M1`, aligned. -/
theorem fp_buf {k : Nat} {M1 : MachineState}
    (h : SideOk env top m M1 (regs .x11) (top + 18446744073709551192#64) k) :
    (RW top k 16 M1).toNat * 16 < 2 ^ 63 ∧ (0 < (RW top k 16 M1).toNat →
      0x10000000 ≤ (RW top k 8 M1).toNat ∧ (RW top k 8 M1).toNat + 16 * (RW top k 16 M1).toNat ≤
        (env.next M1).toNat ∧ (RW top k 8 M1).toNat % 8 = 0) := by
  have hV := h.1
  have e8 : vecPtr M1 (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k)) = RW top k 8 M1 := by
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc (top + _), ← BitVec.ofNat_add]
  have e16 : vecLen M1 (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k)) = RW top k 16 M1 := by
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc (top + _), ← BitVec.ofNat_add]
  have l := vec_len16 hV
  rw [e16] at l
  refine ⟨l, fun hp => ?_⟩
  have b := vec_buf hV (by rw [e16]; exact hp)
  rw [e8, e16] at b
  exact b

/-- The stores before the third table (labels 607 to 610): `beta`'s low word, the size bound, the two capacities. -/
abbrev Pre4 (top : Word) (k : Nat) (M1 X : MachineState) (v : Word) : MachineState :=
  (((X.setMem (top + 18446744073709550608#64) (RW top k 64 M1)).setMem (top + 18446744073709550496#64)
    9223372036854775800#64).setMem (top + 18446744073709550512#64) (vecLen M1 (BLA top k))).setMem
    (top + 18446744073709550504#64) v

/-- The stores before `reserve` (labels 620 to 623): the header `(c, t, 0)` at `sp + 0x3d0`, `t` to `sp + 0x38`. -/
abbrev Sh4b (top : Word) (X : MachineState) (c t : Word) : MachineState :=
  (((X.setMem (top + 18446744073709551440#64) c).setMem (top + 18446744073709550520#64) t).setMem
    (top + 18446744073709551448#64) t).setMem (top + 18446744073709551456#64) 0#64

/-- **`T3Sl` kept** by a memory agreeing on its six words. -/
theorem t3sl_keep {k : Nat} {M1 X Y : MachineState} {t2 : Word}
    (h : ∀ c : Word, c = 18446744073709550608#64 ∨ c = 18446744073709550496#64 ∨ c = 18446744073709550512#64 ∨
      c = 18446744073709550504#64 ∨ c = 18446744073709550616#64 ∨ c = 18446744073709550528#64 →
      Y.getMem (top + c) = X.getMem (top + c)) (hT : T3Sl top k M1 X t2) : T3Sl top k M1 Y t2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h _ (.inl rfl)]; exact a1
  · rw [h _ (.inr (.inl rfl))]; exact a2
  · rw [h _ (.inr (.inr (.inl rfl)))]; exact a3
  · rw [h _ (.inr (.inr (.inr (.inl rfl))))]; exact a4
  · rw [h _ (.inr (.inr (.inr (.inr (.inl rfl)))))]; exact a5
  · rw [h _ (.inr (.inr (.inr (.inr (.inr rfl)))))]; exact a6

/-- **The memory facts after the stores before the third table.** -/
theorem pre4 {k : Nat} {M1 X : MachineState} {t1 t2 v : Word} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : BodyK env ret top regs m k M1 X)
    (hS : SlC top k M1 X t1) (s1 : X.getMem (top + 18446744073709550616#64) = t2)
    (s2 : X.getMem (top + 18446744073709550528#64) = M1.getMem (BLA top k + 40#64))
    (hv : v = M1.getMem (BLA top k + 40#64)) :
    BodyK env ret top regs m k M1 (Pre4 top k M1 X v) ∧ SlC top k M1 (Pre4 top k M1 X v) t1 ∧
      T3Sl top k M1 (Pre4 top k M1 X v) t2 := by
  refine ⟨?_, ?_, by rds, by rds, by rds, by rds; exact hv, by rds; exact s1, by rds; exact s2⟩
  · refine bodyK_slot (c := 18446744073709550504#64) hO hlim (by decide) (by decide) (by decide) ?_
    refine bodyK_slot (c := 18446744073709550512#64) hO hlim (by decide) (by decide) (by decide) ?_
    refine bodyK_slot (c := 18446744073709550496#64) hO hlim (by decide) (by decide) (by decide) ?_
    exact bodyK_slot (c := 18446744073709550608#64) hO hlim (by decide) (by decide) (by decide) h
  · have q := ((((FRC.refl (top := top) (X := X)).slot (c := 18446744073709550608#64) (v := RW top k 64 M1)
      (by omega) (by decide) (by decide)).slot (c := 18446744073709550496#64) (v := 9223372036854775800#64)
      (by omega) (by decide) (by decide)).slot (c := 18446744073709550512#64) (v := vecLen M1 (BLA top k))
      (by omega) (by decide) (by decide)).slot (c := 18446744073709550504#64)
      (v := v) (by omega) (by decide) (by decide)
    exact slC_keep (by omega) q.1 q.2 hS

/-- **`BodyK` across the header's stores.** -/
theorem sh4b_bodyK {k : Nat} {M1 X : MachineState} {c t : Word} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : BodyK env ret top regs m k M1 X) :
    BodyK env ret top regs m k M1 (Sh4b top X c t) := by
  refine bodyK_slot (c := 18446744073709551456#64) hO hlim (by decide) (by decide) (by decide) ?_
  refine bodyK_slot (c := 18446744073709551448#64) hO hlim (by decide) (by decide) (by decide) ?_
  refine bodyK_slot (c := 18446744073709550520#64) hO hlim (by decide) (by decide) (by decide) ?_
  exact bodyK_slot (c := 18446744073709551440#64) hO hlim (by decide) (by decide) (by decide) h

/-- **The memory facts across the header's stores and `reserve`.** -/
theorem mid_rs {k : Nat} {M1 X m5 : MachineState} {t1 t2 c t : Word} {r r' : Reg → Word}
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (h : BodyK env ret top regs m k M1 X) (hS : SlC top k M1 X t1) (hT : T3Sl top k M1 X t2)
    (hP : RsPost env ret top regs m r (Sh4b top X c t) r' m5)
    (hn : (env.next (Sh4b top X c t)).toNat ≤ (env.next m5).toNat) :
    BodyK env ret top regs m k M1 m5 ∧ SlC top k M1 m5 t1 ∧ T3Sl top k M1 m5 t2 ∧
      m5.getMem (top + 18446744073709551448#64) = t ∧ m5.getMem (top + 18446744073709551456#64) = 0#64 := by
  have k4 : BodyK env ret top regs m k M1 (Sh4b top X c t) := sh4b_bodyK hO hlim h
  have q := ((((FRC.refl (top := top) (X := X)).slot (c := 18446744073709551440#64) (v := c) (by omega)
    (by decide) (by decide)).slot (c := 18446744073709550520#64) (v := t) (by omega) (by decide) (by decide)).slot
    (c := 18446744073709551448#64) (v := t) (by omega) (by decide) (by decide)).slot
    (c := 18446744073709551456#64) (v := 0#64) (by omega) (by decide) (by decide)
  obtain ⟨k5, a5, -, e2, e3⟩ := post_rs2 hlim k4 (slC_keep (by omega) q.1 q.2 hS) hP hn
  unfold RsPost at hP
  have f := hP.2.1
  refine ⟨k5, a5, t3sl_keep (fun c' hc => ?_) hT, by rw [e2]; rds, by rw [e3]; rds⟩
  have e : ∀ d : Word, 18446744073709550464 ≤ d.toNat → d.toNat ≤ 18446744073709550616 →
      m5.getMem (top + d) = (Sh4b top X c t).getMem (top + d) := fun d h1 h2 => by
    have := d.isLt
    have e : (top + d).toNat = top.toNat - (2 ^ 64 - d.toNat) := by rw [BitVec.toNat_add]; omega
    exact f _ (by omega) (by omega) (by omega)
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [e _ (by decide) (by decide)]; rds)

set_option rv_sym.heap true in
/-- **The third table's setup** (labels 600 to 640 or 649). -/
theorem t3a_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR : Nat} (hnA : 1152 + needA ≤ need) (hnH : 1152 + needH ≤ need)
    (hnR : 1152 + needR ≤ need) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 : Word)
    (hloop : ∀ t R M, T3LInv env ret top regs m k M1 t1 t2 t 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1280, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, T3Inv env ret top regs m k M1 t1 t2 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, T2Inv env ret top regs m k M1 t1 t2 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1200, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, h24, hk3, h27, h25, h26, hK, hS, hT1, ⟨s1, s2, s3⟩, hT2⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hrs' := rs_sealed (ret := ret) hrs hC.tO hlim htop h16 (RW top k 16 M1)
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = 9223372036854775800#64 ∧ R .x27 = vecLen M1 (BLA top k) ∧ R .x25 = RW top k 16 M1 ∧
      R .x26 = RW top k 64 M1 := ⟨h2, h8, h23, h24, h27, h25, h26⟩
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  obtain ⟨R1, hI⟩ := hK.2.1
  obtain ⟨hn16, -⟩ := fp_buf ((linv_lframe hI).2.2.2.2.1 k hk3)
  have e4 := sh4w hn16
  have hX := PLift.up (And.intro hK (And.intro hS (And.intro hT1 (And.intro s1 (And.intro s2 hT2)))))
  clear hB h2 h8 h23 h24 h27 h25 h26 hK hS hT1 s1 s2 hT2 hI
  rv_introT hR
  rv_symT hp stop [1280, 1298] with [hL, hlim] using [hac, hhe, hrs']
  · -- `reserve`'s arguments, no fingerprints
    have hz := (z4 hn16).1 hc
    obtain ⟨hK, hS, hT1, s1, s2, hT2⟩ := hX.down
    obtain ⟨k1, -, -⟩ := pre4 hC.tO hlim hK hS s1 s2 s3
    unfold RsPre
    exact ⟨rfl, rfl, rfl, by rds; exact hz.symm, by rds, .inl (by rw [hz]; rfl), hn16,
      (sh4b_bodyK (c := 0#64) (t := 8#64) hC.tO hlim k1).1⟩
  · -- no fingerprints, to `dot`
    obtain ⟨hK, hS, hT1, s1, s2, hT2⟩ := hX.down
    obtain ⟨k1, a1, b1⟩ := pre4 hC.tO hlim hK hS s1 s2 s3
    obtain ⟨k5, a5, b5, -, e3⟩ := mid_rs hC.tO hlim k1 a1 b1 hret2_16 hret2_14.1
    have n5 := hret2_14.1
    simp (disch := decide) only [next_slot hlim] at n5
    have hn1 := hK.2.2.2.2.2.2
    rw [e3]
    exact hnext _ _ ⟨rfl, rfl, rfl, hk3, hc.symm,
      ⟨k5, a5, b5, TabOk.mono hT1 (by omega), TabOk.mono hT2 (by omega)⟩, .inl (by rw [hc]; rfl)⟩
  · exact absurd ((z4 hn16).1 hc_2) hc
  · rw [e4]; omega
  · -- `reserve`'s arguments after `alloc`
    obtain ⟨hK, hS, hT1, s1, s2, hT2⟩ := hX.down
    obtain ⟨k1, -, -⟩ := pre4 hC.tO hlim hK hS s1 s2 s3
    obtain ⟨k2, -⟩ := bodyK_none hC.tO hlim k1 hret3_14 hret3_19 hret3_15 keep3_1
    have g18 := hret3_18
    rw [e4] at g18
    unfold RsPre
    refine ⟨rfl, rfl, rfl, by rds, by rds, ?_, hn16, ?_⟩
    · rds
      refine .inr ⟨by omega, ?_, hret3_17⟩
      unfold Env.Live; nxf; omega
    · exact (sh4b_bodyK (c := RW top k 16 M1) (t := r3 .x10) hC.tO hlim k2).1
  · exact absurd ((z4 hn16).2 hc) hc_2
  · -- fingerprints, to the xor loop
    obtain ⟨hK, hS, hT1, s1, s2, hT2⟩ := hX.down
    have hn1 := hK.2.2.2.2.2.2
    obtain ⟨k1, a1, b1⟩ := pre4 hC.tO hlim hK hS s1 s2 s3
    obtain ⟨k2, -⟩ := bodyK_none hC.tO hlim k1 hret3_14 hret3_19 hret3_15 keep3_1
    have q2 := frc_call keep3_1 (by omega)
    have b2 := t3sl_keep (fun c hc => by
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact kpf keep3_1 hlim (by decide)) b1
    obtain ⟨k5, a5, b5, e2, e3⟩ := mid_rs hC.tO hlim k2 (slC_keep (by omega) q2.1 q2.2 a1) b2 hret5_16
      hret5_14.1
    have n5 := hret5_14.1
    simp (disch := decide) only [next_slot hlim] at n5
    have g18 := hret3_18
    rw [e4] at g18
    have n3 := hret3_14.1
    simp (disch := decide) only [next_slot hlim] at n3 g18
    rw [e2, e3, a5.2.1.1, a5.1.2.2.2, b5.1]
    simp only [BitVec.zero_shiftLeft, BitVec.add_zero]
    have hpos : 0 < (RW top k 16 M1).toNat :=
      Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    refine hloop (r3 .x10) _ _ ⟨rfl, rfl, rfl, hk3, rfl, end_eq' _ _, rfl, rfl, rfl, rfl, rfl, hpos,
      ⟨k5, a5, b5, TabOk.mono hT1 (by omega), TabOk.mono hT2 (by omega)⟩, by omega, by omega, hret3_17⟩

end Rv64mc.Proof.Bus.BusBalT
