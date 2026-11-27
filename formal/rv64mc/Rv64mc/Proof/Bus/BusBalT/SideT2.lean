/-
  Rv64mc.Proof.Bus.BusBalT.SideT2

  The side loop's body of `verify_bus_balance`, its second table (template labels 548 to 600): as the first
  (`SideT1a`, `SideT1L`), over side `k`'s bus layout's second vector (`BLA + 24`), the table `T2` stored through `x18`;
  `alloc` (`handle_error` on null), the header at `sp + 0x3d0`, `reserve` (`rs_sealed`), the `eq_above` loop
  (`SideT2L`).

  ## Main definitions

  * `TabOk`, `SlC`, `FRC`, `Sh4`, `T2Sl`, `T2LInv`, `T2Inv`

  ## Main results

  * `TabOk.mono`, `slC_keep`, `FRC.slot`, `frc_call`, `frc_fk`, `pre_rs2`, `post_rs2`, `bl_vecs`, `vec_buf`,
    `vec_len16`
  * `t2a_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.SideT1L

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

/-- A table `t` of `n` elements, unless empty, allocated since `M1`, below `NEXT`, aligned. -/
def TabOk (env : Env) (M1 M : MachineState) (t : Word) (n : Nat) : Prop :=
  n = 0 ∨ (env.next M1).toNat ≤ t.toNat ∧ t.toNat + 16 * n ≤ (env.next M).toNat ∧ t.toNat % 8 = 0

theorem TabOk.mono {env : Env} {M1 M X : MachineState} {t : Word} {n : Nat} (h : TabOk env M1 M t n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : TabOk env M1 X t n :=
  h.imp_right fun ⟨a, b, c⟩ => ⟨a, by omega, c⟩

/-- The frame words the first table leaves: `SlA`, `SlB`, the table's pointer (`sp + 0x58`) and length
    (`sp + 0x50`); all in `[sp + 0x50, sp + 0x90)` and `[sp + 0xa8, sp + 0x108)`. -/
def SlC (top : Word) (k : Nat) (M1 M : MachineState) (t : Word) : Prop :=
  SlA top k M1 M ∧ SlB top k M1 M ∧ M.getMem (top + 18446744073709550552#64) = t ∧
    M.getMem (top + 18446744073709550544#64) = vecLen M1 (BLA top k)

/-- **`SlC` kept** by a memory agreeing on its two ranges. -/
theorem slC_keep {top : Word} {k : Nat} {M1 X Y : MachineState} {t : Word}
    (hlim : 1152 ≤ top.toNat) (h1 : FR (top.toNat - 1072) (top.toNat - 1008) X Y)
    (h2 : FR (top.toNat - 984) (top.toNat - 888) X Y) (h : SlC top k M1 X t) : SlC top k M1 Y t := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, c1, c2⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [h2 _ (by tn) (by tn)]; exact a1
  · rw [h2 _ (by tn) (by tn)]; exact a2
  · rw [h1 _ (by tn) (by tn)]; exact a3
  · rw [h2 _ (by tn) (by tn)]; exact a4
  · rw [h1 _ (by tn) (by tn)]; exact b1
  · rw [h2 _ (by tn) (by tn)]; exact b2
  · rw [h1 _ (by tn) (by tn)]; exact b3
  · rw [h1 _ (by tn) (by tn)]; exact c1
  · rw [h1 _ (by tn) (by tn)]; exact c2

/-- The second table `t` in the frame: its pointer at `sp + 0x98`, its length at `sp + 0x40`, its capacity in the
    temporary header (`sp + 0x3d0`). -/
def T2Sl (top : Word) (k : Nat) (M1 M : MachineState) (t : Word) : Prop :=
  M.getMem (top + 18446744073709550616#64) = t ∧
    M.getMem (top + 18446744073709550528#64) = M1.getMem (BLA top k + 40#64) ∧
    M.getMem (top + 18446744073709551440#64) = M1.getMem (BLA top k + 40#64)

/-- At the second table's loop head (label 587), `j` of its `n2` elements written. -/
def T2LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
    R .x24 = 9223372036854775800#64 ∧ k < 3 ∧ R .x27 = vecLen M1 (BLA top k) ∧
    R .x9 = M1.getMem (BLA top k + 32#64) + BitVec.ofNat 64 (16 * j + 8) ∧
    R .x22 = M1.getMem (BLA top k + 32#64) + BitVec.ofNat 64 (16 * (M1.getMem (BLA top k + 40#64)).toNat + 8) ∧
    R .x18 = t + BitVec.ofNat 64 (16 * j + 8) ∧ R .x19 = M1.getMem (top + 18446744073709550696#64) ∧
    R .x20 = M1.getMem (top + 18446744073709550704#64) ∧ R .x25 = RW top k 16 M1 ∧ R .x26 = RW top k 64 M1 ∧
    j < (M1.getMem (BLA top k + 40#64)).toNat ∧ BodyK env ret top regs m k M1 M ∧ SlC top k M1 M t1 ∧
    TabOk env M1 M t1 (vecLen M1 (BLA top k)).toNat ∧ T2Sl top k M1 M t ∧ (env.next M1).toNat ≤ t.toNat ∧
    t.toNat + 16 * (M1.getMem (BLA top k + 40#64)).toNat ≤ (env.next M).toNat ∧ t.toNat % 8 = 0

/-- After the second table (label 600): the registers (the first table's capacity `x27`, the fingerprints' length
    `x25`, `beta`'s low word `x26`); `BodyK`, the frame words, the two tables. -/
def T2Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
    R .x24 = 9223372036854775800#64 ∧ k < 3 ∧ R .x27 = vecLen M1 (BLA top k) ∧ R .x25 = RW top k 16 M1 ∧
    R .x26 = RW top k 64 M1 ∧ BodyK env ret top regs m k M1 M ∧ SlC top k M1 M t1 ∧
    TabOk env M1 M t1 (vecLen M1 (BLA top k)).toNat ∧ T2Sl top k M1 M t ∧
    TabOk env M1 M t (M1.getMem (BLA top k + 40#64)).toNat

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- A header's word at `24 + c`. -/
theorem add_cc (x : Word) : x + 24#64 + 16#64 = x + 40#64 := by rw [BitVec.add_assoc]; rfl

theorem add_cc8 (x : Word) : x + 24#64 + 8#64 = x + 32#64 := by rw [BitVec.add_assoc]; rfl

/-- Side `k`'s bus layout's two vectors. -/
theorem bl_vecs {k : Nat} {M1 : MachineState} (hk : k < 3) (h : BL3 env top m M1 (regs .x11)) :
    VecT env M1 (BLA top k) 16 ∧ VecT env M1 (BLA top k + 24#64) 16 := by
  obtain ⟨b1, b2, b3⟩ := h
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · have e : BLA top 0 = top + 18446744073709550752#64 := BitVec.add_zero _
    rw [e]; exact ⟨b1.1, b1.2.2.1⟩
  · have e : BLA top 1 = top + 18446744073709550808#64 := by
      simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
    rw [e]; exact ⟨b2.1, b2.2.2.1⟩
  · have e : BLA top 2 = top + 18446744073709550864#64 := by
      simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
    rw [e]; exact ⟨b3.1, b3.2.2.1⟩

/-- A vector of `E`s' buffer, nonempty: in the heap's window, below `NEXT`, aligned. -/
theorem vec_buf {M1 : MachineState} {S : Word} (hV : VecT env M1 S 16) (hn : 0 < (vecLen M1 S).toNat) :
    0x10000000 ≤ (vecPtr M1 S).toNat ∧ (vecPtr M1 S).toNat + 16 * (vecLen M1 S).toNat ≤ (env.next M1).toNat ∧
      (vecPtr M1 S).toNat % 8 = 0 := by
  rw [Runtime.VecHdrT.vecPtr_eq]
  have h1 := hV.2.1.2.2.1
  have h2 := hV.2.2
  simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero] at h1
  rw [Runtime.VecHdrT.vecCap_eq] at h2
  rcases h1 with h1 | ⟨h1, h3, h4⟩
  · omega
  · unfold Env.Live at h3
    have := Nat.mul_le_mul_right 16 h2
    exact ⟨h1, by omega, h4⟩

/-- A vector of `E`s' length bytes below `2^63`. -/
theorem vec_len16 {M1 : MachineState} {S : Word} (hV : VecT env M1 S 16) : (vecLen M1 S).toNat * 16 < 2 ^ 63 := by
  have h1 := hV.2.1.2.2.2
  have h2 := hV.2.2
  rw [Runtime.VecHdrT.vecCap_eq] at h2
  simp only [rvCapAt, Layouts.RawVecInner.cap, BitVec.add_zero] at h1
  omega

/-- The frame words of `SlC` agree. -/
def FRC (top : Word) (X Y : MachineState) : Prop :=
  FR (top.toNat - 1072) (top.toNat - 1008) X Y ∧ FR (top.toNat - 984) (top.toNat - 888) X Y

theorem FRC.refl {top : Word} {X : MachineState} : FRC top X X := ⟨FR.refl, FR.refl⟩

theorem FRC.trans {top : Word} {X Y Z : MachineState} (h1 : FRC top X Y) (h2 : FRC top Y Z) : FRC top X Z :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem FRC.set {top : Word} {X Y : MachineState} {a v : Word} (h : FRC top X Y)
    (hd : (a.toNat + 8 ≤ top.toNat - 1072 ∨ top.toNat - 1008 ≤ a.toNat) ∧
      (a.toNat + 8 ≤ top.toNat - 984 ∨ top.toNat - 888 ≤ a.toNat)) : FRC top X (Y.setMem a v) :=
  ⟨h.1.set (by omega), h.2.set (by omega)⟩

/-- `FRC` across a store into a frame slot `top + c` apart from its ranges. -/
theorem FRC.slot {top : Word} {X Y : MachineState} {c v : Word} (h : FRC top X Y) (hlim : 1152 ≤ top.toNat)
    (hc1 : 18446744073709550464 ≤ c.toNat)
    (hd : (2 ^ 64 - c.toNat ≥ 1080 ∨ 2 ^ 64 - c.toNat ≤ 1008) ∧
      (2 ^ 64 - c.toNat ≥ 992 ∨ 2 ^ 64 - c.toNat ≤ 888)) :
    FRC top X (Y.setMem (top + c) v) := by
  have := c.isLt
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  exact h.set (by rw [e]; omega)

/-- `FRC` across a call keeping what is at or above the frame's stack pointer. -/
theorem frc_call {top : Word} {X Y : MachineState}
    (h : ∀ a : Word, top + 18446744073709550464#64 ≤ a → Y.getMem a = X.getMem a) (hlim : 1152 ≤ top.toNat) :
    FRC top X Y := by
  have e : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  exact ⟨fun x h1 _ => h x (Tactic.le_of_toNat (by omega)), fun x h1 _ => h x (Tactic.le_of_toNat (by omega))⟩

/-- `FRC` across `reserve` at the temporary header. -/
theorem frc_fk {top : Word} {X Y : MachineState} (h : FKeep top (top.toNat - 176) (top.toNat - 160) X Y) :
    FRC top X Y :=
  ⟨FR.refl.fk h (by omega) (by omega) (by omega), FR.refl.fk h (by omega) (by omega) (by omega)⟩

/-- The stores before `reserve` (labels 566 to 569): the header `(c, t, 0)` at `sp + 0x3d0`, `t` to `sp + 0x48`. -/
abbrev Sh4 (top : Word) (X : MachineState) (c t : Word) : MachineState :=
  (((X.setMem (top + 18446744073709551440#64) c).setMem (top + 18446744073709550536#64) t).setMem
    (top + 18446744073709551448#64) t).setMem (top + 18446744073709551456#64) 0#64

/-- **`BodyK` and `SlC` across the stores before `reserve`.** -/
theorem pre_rs2 {k : Nat} {M1 X : MachineState} {c t t1 : Word} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : BodyK env ret top regs m k M1 X)
    (hS : SlC top k M1 X t1) :
    BodyK env ret top regs m k M1 (Sh4 top X c t) ∧ SlC top k M1 (Sh4 top X c t) t1 := by
  refine ⟨?_, slC_keep (by omega) (X := X) ?_ ?_ hS⟩
  · refine bodyK_slot (c := 18446744073709551456#64) hO hlim (by decide) (by decide) (by decide) ?_
    refine bodyK_slot (c := 18446744073709551448#64) hO hlim (by decide) (by decide) (by decide) ?_
    refine bodyK_slot (c := 18446744073709550536#64) hO hlim (by decide) (by decide) (by decide) ?_
    exact bodyK_slot (c := 18446744073709551440#64) hO hlim (by decide) (by decide) (by decide) h
  all_goals
    have q : FRC top X (Sh4 top X c t) :=
      ((((FRC.refl (top := top) (X := X)).slot (by omega) (by decide) (by decide)).slot (by omega) (by decide)
        (by decide)).slot (by omega) (by decide) (by decide)).slot (by omega) (by decide) (by decide)
  · exact q.1
  · exact q.2

/-- **`BodyK`, `SlC` and the header across `reserve`.** -/
theorem post_rs2 {k : Nat} {M1 Ms m4 : MachineState} {r r' : Reg → Word} {t1 : Word}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : BodyK env ret top regs m k M1 Ms)
    (hS : SlC top k M1 Ms t1) (hP : RsPost env ret top regs m r Ms r' m4)
    (hn : (env.next Ms).toNat ≤ (env.next m4).toNat) :
    BodyK env ret top regs m k M1 m4 ∧ SlC top k M1 m4 t1 ∧
      m4.getMem (top + 18446744073709551440#64) = Ms.getMem (top + 18446744073709551440#64) ∧
      m4.getMem (top + 18446744073709551448#64) = Ms.getMem (top + 18446744073709551448#64) ∧
      m4.getMem (top + 18446744073709551456#64) = Ms.getMem (top + 18446744073709551456#64) := by
  obtain ⟨k4, -, -, e1, e2, e3⟩ := post_rs hlim h hS.1 hS.2.1 hP hn
  unfold RsPost at hP
  have q := frc_fk hP.2.1
  exact ⟨k4, slC_keep (by omega) q.1 q.2 hS, e1, e2, e3⟩

set_option rv_sym.heap true in
/-- **The second table's setup** (labels 548 to 587 or 600). -/
theorem t2a_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR : Nat} (hnA : 1152 + needA ≤ need) (hnH : 1152 + needH ≤ need)
    (hnR : 1152 + needR ≤ need) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 : Word)
    (hloop : ∀ t R M, T2LInv env ret top regs m k M1 t1 t 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1174, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ t R M, T2Inv env ret top regs m k M1 t1 t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1200, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, T1Inv env ret top regs m k M1 t1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1096, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, h24, hk3, h18, h25, h26, hK, hSA, hSB, ⟨s1, s2, s3⟩, hT1⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hlay := env.layout
  have hna := hW.nextAddr_ge
  have hrs' := rs_sealed (ret := ret) hrs hC.tO hlim htop h16 (M1.getMem (BLA top k + 40#64))
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = 9223372036854775800#64 ∧ R .x18 = BLA top k ∧ R .x25 = RW top k 16 M1 ∧ R .x26 = RW top k 64 M1 :=
    ⟨h2, h8, h23, h24, h18, h25, h26⟩
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  obtain ⟨R1, hI⟩ := hK.2.1
  have hV := (bl_vecs hk3 (linv_lframe hI).1).2
  have hn16 := vec_len16 hV
  rw [Runtime.VecHdrT.vecLen_eq, add_cc] at hn16
  have e4 := sh4w hn16
  have r40 : M.getMem (BLA top k + 40#64) = M1.getMem (BLA top k + 40#64) :=
    bl_rd hK hk3 hlim htop (c := 40) (by omega)
  have r32 : M.getMem (BLA top k + 32#64) = M1.getMem (BLA top k + 32#64) :=
    bl_rd hK hk3 hlim htop (c := 32) (by omega)
  have hblN : (BLA top k).toNat = top.toNat - 864 + 56 * k := by rw [toNat_add_ofNat (by tn)]; tn
  have hX := PLift.up (And.intro hK (And.intro hSA (And.intro hSB (And.intro s1 (And.intro s2 hT1)))))
  clear hB h2 h8 h23 h24 h18 h25 h26 hK hSA hSB s1 s2 hT1 hI
  generalize hbl : BLA top k = bl at hR r40 r32 hblN
  have hbw : 0xa0000000 ≤ bl.toNat ∧ bl.toNat + 56 ≤ 0xc0000000 := by omega
  have hba : bl.toNat % 8 = 0 := by omega
  clear hblN
  rv_introT hR
  rv_symT hp stop [1174, 1200] with [hL, hlim] using [hac, hhe, hrs']
  all_goals subst hbl
  · -- `reserve`'s arguments, the table empty
    rw [r40] at hc
    have hz := (z4 hn16).1 hc
    obtain ⟨hK, hSA, hSB, c1, c2, hT1⟩ := hX.down
    unfold RsPre
    refine ⟨rfl, rfl, r40, by rds; exact hz.symm, by rds, .inl (by rw [hz]; rfl), hn16,
      (pre_rs2 (c := 0#64) (t := 8#64) hC.tO hlim hK ⟨hSA, hSB, c1, c2⟩).1.1⟩
  · -- the table empty, past its loop
    rw [r40] at hc
    obtain ⟨hK, hSA, hSB, c1, c2, hT1⟩ := hX.down
    obtain ⟨k3, a3⟩ := pre_rs2 (c := 0#64) (t := 8#64) hC.tO hlim hK ⟨hSA, hSB, c1, c2⟩
    obtain ⟨k4, a4, e1, e2, e3⟩ := post_rs2 hlim k3 a3 hret2_16 hret2_14.1
    have n4 := hret2_14.1
    have el : MachineState.getMem m2 (top + 18446744073709551456#64) = 0#64 := by rw [e3]; rds
    have ep : MachineState.getMem m2 (top + 18446744073709551448#64) = 8#64 := by rw [e2]; rds
    rw [el, ep]
    have k5 := bodyK_slot (c := 18446744073709550528#64) (v := 0#64) hC.tO hlim (by decide) (by decide)
      (by decide) (bodyK_slot (c := 18446744073709550616#64) (v := 8#64) hC.tO hlim (by decide) (by decide)
        (by decide) k4)
    have q := ((FRC.refl (top := top) (X := m2)).slot (c := 18446744073709550616#64) (v := 8#64) (by omega)
      (by decide) (by decide)).slot
      (c := 18446744073709550528#64) (v := 0#64) (by omega) (by decide) (by decide)
    simp (disch := decide) only [next_slot hlim] at n4
    have hn5 := k5.2.2.2.2.2.2
    have hn1 := hK.2.2.2.2.2.2
    refine hnext 8#64 _ _ ⟨rfl, rfl, rfl, rfl, hk3, s3, rfl, rfl, k5, slC_keep (by omega) q.1 q.2 a4,
      TabOk.mono hT1 (by nxf; omega), ⟨by rds, by rds; exact hc.symm, ?_⟩, .inl (by rw [hc]; rfl)⟩
    rds; rw [e1]; rds; exact hc.symm
  · rw [r40] at hc hc_2
    exact absurd ((z4 hn16).1 hc_2) hc
  · rw [r40, e4]; omega
  · -- `reserve`'s arguments after `alloc`
    rw [r40] at hret3_18
    obtain ⟨hK, hSA, hSB, c1, c2, hT1⟩ := hX.down
    obtain ⟨k2, -⟩ := bodyK_none hC.tO hlim hK hret3_14 hret3_19 hret3_15 keep3_1
    have q2 := frc_call keep3_1 (by omega)
    have g18 := hret3_18
    rw [e4] at g18
    unfold RsPre
    refine ⟨rfl, rfl, r40, by rds; exact r40, by rds, ?_, hn16,
      (pre_rs2 hC.tO hlim k2 (slC_keep (by omega) q2.1 q2.2 ⟨hSA, hSB, c1, c2⟩)).1.1⟩
    rds
    refine .inr ⟨by omega, ?_, hret3_17⟩
    unfold Env.Live; nxf; omega
  · rw [r40] at hc hc_2
    exact absurd ((z4 hn16).2 hc) hc_2
  · -- the table nonempty, to its loop
    rw [r40] at hret3_18 hc
    obtain ⟨hK, hSA, hSB, c1, c2, hT1⟩ := hX.down
    have hn1 := hK.2.2.2.2.2.2
    obtain ⟨k2, -⟩ := bodyK_none hC.tO hlim hK hret3_14 hret3_19 hret3_15 keep3_1
    have q2 := frc_call keep3_1 (by omega)
    have g18 := hret3_18
    rw [e4] at g18
    obtain ⟨k3, a3⟩ := pre_rs2 (c := M.getMem (BLA top k + 40#64)) (t := r3 .x10) hC.tO hlim k2
      (slC_keep (by omega) q2.1 q2.2 ⟨hSA, hSB, c1, c2⟩)
    obtain ⟨k4, a4, e1, e2, e3⟩ := post_rs2 hlim k3 a3 hret5_16 hret5_14.1
    have n4 := hret5_14.1
    simp (disch := decide) only [next_slot hlim] at n4
    have el : MachineState.getMem m5 (top + 18446744073709551456#64) = 0#64 := by rw [e3]; rds
    have ep : MachineState.getMem m5 (top + 18446744073709551448#64) = r3 .x10 := by rw [e2]; rds
    have w1 := k4.2.2.1.2.1 (top + 18446744073709550696#64) (by tn) (by tn)
    have w2 := k4.2.2.1.2.1 (top + 18446744073709550704#64) (by tn) (by tn)
    rw [el, ep, w1, w2, r40, r32]
    simp only [BitVec.zero_shiftLeft, BitVec.add_zero]
    have k5 := bodyK_slot (c := 18446744073709550528#64) (v := M1.getMem (BLA top k + 40#64)) hC.tO hlim
      (by decide) (by decide) (by decide) (bodyK_slot (c := 18446744073709550616#64) (v := r3 .x10) hC.tO hlim
        (by decide) (by decide) (by decide) k4)
    have q := ((FRC.refl (top := top) (X := m5)).slot (c := 18446744073709550616#64) (v := r3 .x10) (by omega)
      (by decide) (by decide)).slot
      (c := 18446744073709550528#64) (v := M1.getMem (BLA top k + 40#64)) (by omega)
      (by decide) (by decide)
    have hpos : 0 < (M1.getMem (BLA top k + 40#64)).toNat :=
      Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    refine hloop (r3 .x10) _ _ ⟨rfl, rfl, rfl, rfl, hk3, s3, rfl, end_eq' _ _, rfl, rfl, rfl, rfl, rfl, hpos,
      k5, slC_keep (by omega) q.1 q.2 a4, TabOk.mono hT1 (by have := hret3_14.1; nxf; omega),
      ⟨by rds, by rds, ?_⟩, by omega, ?_, hret3_17⟩
    · rds; rw [e1]; rds; exact r40
    · nxf; omega

end Rv64mc.Proof.Bus.BusBalT
