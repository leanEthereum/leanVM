/-
  Rv64mc.Proof.Bus.BusBalT.SideT1a

  The side loop's body of `verify_bus_balance`, its first table's setup (template labels 502 to 535 or 548):
  `alloc(16 n1)` (none when `n1 = 0`), the temporary header `(n1, T1, 0)` at `sp + 0x3d0`, `reserve(n1)`
  (`rs_sealed`, no growth), to the table's loop head (`T1LInv`, label 535) or, for an empty table, past it (`T1Inv`,
  label 548). An allocation returning null ends in `handle_error`.

  ## Main definitions

  * `SlB`, `T1Sl`, `T1LInv`, `T1Inv`, `St7`

  ## Main results

  * `sh4w`, `end_eq'`, `z4`, `kpf`, `pre_rs`, `post_rs`, `fin_rs`
  * `t1a_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.SideT1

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

/-- The frame words the first table's setup stores for later: the fingerprints' pointer at `sp + 0x88`, the blocks'
    length at `sp + 0x100`, the weights' pointer at `sp + 0x78`. -/
def SlB (top : Word) (k : Nat) (M1 M : MachineState) : Prop :=
  M.getMem (top + 18446744073709550600#64) = RW top k 8 M1 ∧
    M.getMem (top + 18446744073709550720#64) = RW top k 32 M1 ∧
    M.getMem (top + 18446744073709550584#64) = RW top k 48 M1

/-- The first table `t` of `n1` elements (side `k`'s first bus layout vector's length) in the frame: its pointer at
    `sp + 0x58`, its length at `sp + 0x50`, its capacity in the temporary header (`sp + 0x3d0`). -/
def T1Sl (top : Word) (k : Nat) (M1 M : MachineState) (t : Word) : Prop :=
  M.getMem (top + 18446744073709550552#64) = t ∧
    M.getMem (top + 18446744073709550544#64) = vecLen M1 (BLA top k) ∧
    M.getMem (top + 18446744073709551440#64) = vecLen M1 (BLA top k)

/-- At the first table's loop head (label 535), `j` of its `n1` elements written: the registers (the bus layout
    `x18`, the source cursor `x9` and end `x27` in its first vector, the store cursor `x19` in the table `t`, the
    point's length `x20` and pointer `x21`, the fingerprints' length `x25`, `beta`'s low word `x26`); `BodyK`, the
    frame words, the table allocated since `M1`, nonempty. -/
def T1LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
    R .x24 = 9223372036854775800#64 ∧ k < 3 ∧ R .x18 = BLA top k ∧
    R .x9 = vecPtr M1 (BLA top k) + BitVec.ofNat 64 (16 * j + 8) ∧
    R .x27 = vecPtr M1 (BLA top k) + BitVec.ofNat 64 (16 * (vecLen M1 (BLA top k)).toNat + 8) ∧
    R .x19 = t + BitVec.ofNat 64 (16 * j + 8) ∧ R .x20 = M1.getMem (top + 18446744073709550696#64) ∧
    R .x21 = M1.getMem (top + 18446744073709550704#64) ∧ R .x25 = RW top k 16 M1 ∧ R .x26 = RW top k 64 M1 ∧
    j < (vecLen M1 (BLA top k)).toNat ∧ BodyK env ret top regs m k M1 M ∧ SlA top k M1 M ∧ SlB top k M1 M ∧
    T1Sl top k M1 M t ∧ (env.next M1).toNat ≤ t.toNat ∧
    t.toNat + 16 * (vecLen M1 (BLA top k)).toNat ≤ (env.next M).toNat ∧ t.toNat % 8 = 0

/-- After the first table (label 548): the registers (the bus layout `x18`, the fingerprints' length `x25`, `beta`'s
    low word `x26`); `BodyK`, the frame words, the table `t` allocated since `M1` unless empty. -/
def T1Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
    R .x24 = 9223372036854775800#64 ∧ k < 3 ∧ R .x18 = BLA top k ∧ R .x25 = RW top k 16 M1 ∧
    R .x26 = RW top k 64 M1 ∧ BodyK env ret top regs m k M1 M ∧ SlA top k M1 M ∧ SlB top k M1 M ∧
    T1Sl top k M1 M t ∧ ((vecLen M1 (BLA top k)).toNat = 0 ∨ (env.next M1).toNat ≤ t.toNat ∧
      t.toNat + 16 * (vecLen M1 (BLA top k)).toNat ≤ (env.next M).toNat ∧ t.toNat % 8 = 0)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- A length's bytes, `n << 4`, for fewer than `2^59` elements. -/
theorem sh4w {n : Word} (h : n.toNat * 16 < 2 ^ 63) : (n <<< 4).toNat = 16 * n.toNat := by
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- A cursor's end, `b + 8 + (l << 4)`. -/
theorem end_eq' (b l : Word) : b + 8#64 + l <<< 4 = b + BitVec.ofNat 64 (16 * l.toNat + 8) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- No bytes exactly when no elements. -/
theorem z4 {n : Word} (h : n.toNat * 16 < 2 ^ 63) : n <<< 4 = 0#64 ↔ n = 0#64 := by
  have := sh4w h
  constructor <;> intro e
  · apply BitVec.eq_of_toNat_eq; rw [e] at this; simp only [BitVec.toNat_ofNat] at this ⊢; omega
  · rw [e]; rfl

/-- A frame word kept by a call whose frame keeps what is at or above the frame's stack pointer. -/
theorem kpf {X Y : MachineState} (h : ∀ a : Word, top + 18446744073709550464#64 ≤ a → X.getMem a = Y.getMem a)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {c : Word} (hc1 : 18446744073709550464 ≤ c.toNat) :
    X.getMem (top + c) = Y.getMem (top + c) := by
  have := c.isLt
  refine h _ (Tactic.le_of_toNat ?_)
  rw [BitVec.toNat_add, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The stores before `reserve` (labels 511 to 517): the record words to `sp + 0x88`, `sp + 0x100`, `sp + 0x78`,
    the header `(c, t, 0)` at `sp + 0x3d0`, `t` to `sp + 0x60`. -/
abbrev St7 (top : Word) (k : Nat) (M1 X : MachineState) (c t : Word) : MachineState :=
  ((((((X.setMem (top + 18446744073709550600#64) (RW top k 8 M1)).setMem (top + 18446744073709550720#64)
    (RW top k 32 M1)).setMem (top + 18446744073709550584#64) (RW top k 48 M1)).setMem
    (top + 18446744073709551440#64) c).setMem (top + 18446744073709550560#64) t).setMem
    (top + 18446744073709551448#64) t).setMem (top + 18446744073709551456#64) 0#64

/-- **`BodyK` and the frame words across the stores before `reserve`.** -/
theorem pre_rs {k : Nat} {M1 X : MachineState} {c t : Word} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : BodyK env ret top regs m k M1 X) (hA : SlA top k M1 X) :
    BodyK env ret top regs m k M1 (St7 top k M1 X c t) ∧ SlA top k M1 (St7 top k M1 X c t) ∧
      SlB top k M1 (St7 top k M1 X c t) := by
  refine ⟨?_, ⟨by rds; exact hA.1, by rds; exact hA.2.1, by rds; exact hA.2.2.1, by rds; exact hA.2.2.2⟩,
    by rds, by rds, by rds⟩
  refine bodyK_slot (c := 18446744073709551456#64) hO hlim (by decide) (by decide) (by decide) ?_
  refine bodyK_slot (c := 18446744073709551448#64) hO hlim (by decide) (by decide) (by decide) ?_
  refine bodyK_slot (c := 18446744073709550560#64) hO hlim (by decide) (by decide) (by decide) ?_
  refine bodyK_slot (c := 18446744073709551440#64) hO hlim (by decide) (by decide) (by decide) ?_
  refine bodyK_slot (c := 18446744073709550584#64) hO hlim (by decide) (by decide) (by decide) ?_
  refine bodyK_slot (c := 18446744073709550720#64) hO hlim (by decide) (by decide) (by decide) ?_
  exact bodyK_slot (c := 18446744073709550600#64) hO hlim (by decide) (by decide) (by decide) h

/-- **`BodyK` and the frame words across `reserve`** at the temporary header. -/
theorem post_rs {k : Nat} {M1 Ms m4 : MachineState} {r r' : Reg → Word}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : BodyK env ret top regs m k M1 Ms) (hA : SlA top k M1 Ms)
    (hB : SlB top k M1 Ms) (hP : RsPost env ret top regs m r Ms r' m4)
    (hn : (env.next Ms).toNat ≤ (env.next m4).toNat) :
    BodyK env ret top regs m k M1 m4 ∧ SlA top k M1 m4 ∧ SlB top k M1 m4 ∧
      m4.getMem (top + 18446744073709551440#64) = Ms.getMem (top + 18446744073709551440#64) ∧
      m4.getMem (top + 18446744073709551448#64) = Ms.getMem (top + 18446744073709551448#64) ∧
      m4.getMem (top + 18446744073709551456#64) = Ms.getMem (top + 18446744073709551456#64) := by
  unfold RsPost at hP
  obtain ⟨b, f, hh, e1, e2⟩ := hP
  obtain ⟨-, hI, ⟨k1, k2, k3, k4⟩, k5, k6, hH, hn1⟩ := h
  have g : ∀ c : Word, 18446744073709550464 ≤ c.toNat → 2 ^ 64 - c.toNat ≥ 184 →
      m4.getMem (top + c) = Ms.getMem (top + c) := fun c h1 h2 => by
    have := c.isLt
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
    exact f _ (by omega) (by omega) (by omega)
  refine ⟨⟨b, hI, ⟨k1.fk f (by omega) (by omega) (by omega), k2.fk f (by omega) (by omega) (by omega),
      k3.fk f (by omega) (by omega) (by omega), k4.fk f (by omega) (by omega) (by omega)⟩,
      k5.fk f (by omega) (by omega) (by omega), k6.fk f (by omega) (by omega) (by omega),
      fun a h1 h2 => (hh a h1 (by omega)).trans (hH a h1 h2), by omega⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, e1, e2, ?_⟩
  · rw [g _ (by decide) (by decide)]; exact hA.1
  · rw [g _ (by decide) (by decide)]; exact hA.2.1
  · rw [g _ (by decide) (by decide)]; exact hA.2.2.1
  · rw [g _ (by decide) (by decide)]; exact hA.2.2.2
  · rw [g _ (by decide) (by decide)]; exact hB.1
  · rw [g _ (by decide) (by decide)]; exact hB.2.1
  · rw [g _ (by decide) (by decide)]; exact hB.2.2
  · have e : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
    exact f _ (by omega) (by omega) (by omega)

/-- **`BodyK` and the frame words across the stores after `reserve`** (`sp + 0x58`, `sp + 0x50`). -/
theorem fin_rs {k : Nat} {M1 X : MachineState} {u v : Word} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : BodyK env ret top regs m k M1 X) (hA : SlA top k M1 X)
    (hB : SlB top k M1 X) :
    BodyK env ret top regs m k M1 ((X.setMem (top + 18446744073709550552#64) u).setMem
      (top + 18446744073709550544#64) v) ∧
    SlA top k M1 ((X.setMem (top + 18446744073709550552#64) u).setMem (top + 18446744073709550544#64) v) ∧
    SlB top k M1 ((X.setMem (top + 18446744073709550552#64) u).setMem (top + 18446744073709550544#64) v) :=
  ⟨bodyK_slot hO hlim (by decide) (by decide) (by decide) (bodyK_slot hO hlim (by decide) (by decide) (by decide) h),
    ⟨by rds; exact hA.1, by rds; exact hA.2.1, by rds; exact hA.2.2.1, by rds; exact hA.2.2.2⟩,
    ⟨by rds; exact hB.1, by rds; exact hB.2.1, by rds; exact hB.2.2⟩⟩

set_option rv_sym.heap true in
/-- **The first table's setup** (labels 502 to 535 or 548). -/
theorem t1a_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR : Nat} (hnA : 1152 + needA ≤ need) (hnH : 1152 + needH ≤ need)
    (hnR : 1152 + needR ≤ need) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState)
    (hloop : ∀ t R M, T1LInv env ret top regs m k M1 t 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1070, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ t R M, T1Inv env ret top regs m k M1 t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1096, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInv1 env ret top regs m k M1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1004, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, h24, hk3, h18, h22, h27, h9, h21, h25, h20, h19, h26, hK, hSA⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hrs' := rs_sealed (ret := ret) hrs hC.tO hlim htop h16 (vecLen M1 (BLA top k))
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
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
  have hBL := ((linv_lframe hI).1)
  have hV : VecT env M1 (BLA top k) 16 := by
    obtain ⟨b1, b2, b3⟩ := hBL
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · have e : BLA top 0 = top + 18446744073709550752#64 := BitVec.add_zero _
      rw [e]; exact b1.1
    · have e : BLA top 1 = top + 18446744073709550808#64 := by
        simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
      rw [e]; exact b2.1
    · have e : BLA top 2 = top + 18446744073709550864#64 := by
        simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
      rw [e]; exact b3.1
  have hn16 : (vecLen M1 (BLA top k)).toNat * 16 < 2 ^ 63 := by
    have h1 := hV.2.1.2.2.2
    have h2 := hV.2.2
    rw [Runtime.VecHdrT.vecCap_eq] at h2
    simp only [rvCapAt, Layouts.RawVecInner.cap, BitVec.add_zero] at h1
    omega
  have e4 := sh4w hn16
  have hX := PLift.up (And.intro hK hSA)
  clear hB h2 h8 h23 h24 h18 h22 h27 h9 h21 h25 h20 h19 h26 hK hSA hI hBL hV
  rv_introT hR
  rv_symT hp stop [1070, 1096] with [hL, hlim] using [hac, hhe, hrs']
  · -- `reserve`'s arguments, the table empty
    have hz := (z4 hn16).1 hc
    obtain ⟨hK, hA⟩ := hX.down
    unfold RsPre
    refine ⟨rfl, rfl, rfl, by rds; exact hz.symm, by rds, .inl (by rw [hz]; rfl), hn16,
      (pre_rs (c := 0#64) (t := 8#64) hC.tO hlim hK hA).1.1⟩
  · -- the table empty, past its loop
    have hz := (z4 hn16).1 hc_1
    obtain ⟨hK, hA⟩ := hX.down
    obtain ⟨k3, a3, b3⟩ := pre_rs (c := 0#64) (t := 8#64) hC.tO hlim hK hA
    obtain ⟨k4, a4, b4, e1, e2, e3⟩ := post_rs hlim k3 a3 b3 hret1_16 hret1_14.1
    have el : MachineState.getMem m1 (top + 18446744073709551456#64) = 0#64 := by rw [e3]; rds
    have ep : MachineState.getMem m1 (top + 18446744073709551448#64) = 8#64 := by rw [e2]; rds
    rw [el, ep]
    obtain ⟨k5, a5, b5⟩ := fin_rs (u := 8#64) (v := 0#64) hC.tO hlim k4 a4 b4
    refine hnext 8#64 _ _ ⟨rfl, rfl, rfl, rfl, hk3, rfl, rfl, rfl, k5, a5, b5,
      ⟨by rds, by rds; exact hz.symm, ?_⟩, .inl (by rw [hz]; rfl)⟩
    rds; rw [e1]; rds; exact hz.symm
  · exact absurd ((z4 hn16).1 hc_1) hc
  · rw [e4]; omega
  · -- `reserve`'s arguments after `alloc`
    obtain ⟨hK, hA⟩ := hX.down
    obtain ⟨k2, -⟩ := bodyK_none hC.tO hlim hK hret2_14 hret2_19 hret2_15 keep2_1
    have hA2 : SlA top k M1 m2 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [kpf keep2_1 hlim (by decide)]
      exacts [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2]
    have g18 := hret2_18
    rw [e4] at g18
    unfold RsPre
    refine ⟨rfl, rfl, rfl, by rds, by rds, ?_, hn16, (pre_rs hC.tO hlim k2 hA2).1.1⟩
    rds
    refine .inr ⟨by omega, ?_, hret2_17⟩
    unfold Env.Live; nxf; omega
  · exact absurd ((z4 hn16).2 hc) hc_1
  · -- the table nonempty, to its loop
    obtain ⟨hK, hA⟩ := hX.down
    have hn1 := hK.2.2.2.2.2.2
    obtain ⟨k2, -⟩ := bodyK_none hC.tO hlim hK hret2_14 hret2_19 hret2_15 keep2_1
    have hA2 : SlA top k M1 m2 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [kpf keep2_1 hlim (by decide)]
      exacts [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2]
    have g18 := hret2_18
    rw [e4] at g18
    obtain ⟨k3, a3, b3⟩ := pre_rs (c := vecLen M1 (BLA top k)) (t := r2 .x10) hC.tO hlim k2 hA2
    obtain ⟨k4, a4, b4, e1, e2, e3⟩ := post_rs hlim k3 a3 b3 hret4_16 hret4_14.1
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
    refine hloop (r2 .x10) _ _ ⟨rfl, rfl, rfl, rfl, hk3, rfl, rfl, end_eq' _ _, rfl, rfl, rfl, rfl, rfl, hpos,
      k5, a5, b5, ⟨by rds, by rds, ?_⟩, by omega, ?_, hret2_17⟩
    · rds; rw [e1]; rds
    · nxf; omega

end Rv64mc.Proof.Bus.BusBalT
