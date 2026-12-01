/-
  Rv64mc.Proof.Bus.BusBalB.PCH1

  The side loop's head with no abort (template labels 477 to 674), its start: `BusBalT.SideT1`'s `t1e_ok` and
  `t1r_ok` with `HX` carried. Each step of the head carries `BusBalT`'s invariant and `HX`: `BXJ` at the iteration's
  start `M1` (from `LInvB k`, `bxj_of_linvB`), the transcript's ground word kept since `M1` (it lies at or above the
  frame, the head writes the frame, its fresh heap and its callees' frames) and `NEXT` within the head's charges so
  far of `M1`'s. At the block loop's head `bxj_keep` turns them into `BXJ` at the current memory. The record's sizes
  are the Model's (`sizes_at`): the framework's placements `3`, `3`, `0`, the fingerprints as many, the tables' at
  most `51`; so the record's size check (`handle_error`) passes (`ovf_ok16`).

  ## Main definitions

  * `HX`

  ## Main results

  * `bxj_of_linvB`, `hx_step`, `hx_mono`, `hx_set`, `hx_slot`, `hx_call`, `ovf_ok16`, `sizes_at`, `t1eB`, `t1rB`
-/

import Rv64mc.Proof.Bus.BusBalB.PCB10

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx LInv BodyK EInv1 RInv1 RW BLA SlA bodyK_slot rec_eq rec_bl rec_rd bl_rd
  linv_lframe next_slot)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

/-- **What the head carries beside `BusBalT`'s invariants**, from the iteration's start `M1`: `BXJ` there, the
    transcript's ground word kept, `NEXT` within `c` of `M1`'s. -/
def HX (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState) (c : Nat)
    (M : MachineState) : Prop :=
  BXJ env top regs m (cA + cB + k * cS) k 0 M1 ∧ M.getMem (regs .x12) = M1.getMem (regs .x12) ∧
    (env.next M).toNat ≤ (env.next M1).toNat + c

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`BXJ` at block `0` from `LInvB k`.** -/
theorem bxj_of_linvB {k : Nat} {R : Reg → Word} {M : MachineState} (h : LInvB env ret top regs m k R M) :
    BXJ env top regs m (cA + cB + k * cS) k 0 M := by
  obtain ⟨-, hT, hV, hD, hP, hL, hX, h6, hF⟩ := h
  exact ⟨hT, hV, hD, hP, hL, hX, h6, env.next M, le_refl _, hF⟩

/-- `HX` across a step keeping the ground word, `NEXT` within `d`. -/
theorem hx_step {k c d : Nat} {M1 M X : MachineState} (h : HX env top regs m k M1 c M)
    (hg : X.getMem (regs .x12) = M.getMem (regs .x12)) (hb : (env.next X).toNat ≤ (env.next M).toNat + d) :
    HX env top regs m k M1 (c + d) X :=
  ⟨h.1, hg.trans h.2.1, by have := h.2.2; omega⟩

theorem hx_mono {k c c' : Nat} {M1 M : MachineState} (h : HX env top regs m k M1 c M) (hc : c ≤ c') :
    HX env top regs m k M1 c' M :=
  ⟨h.1, h.2.1, by have := h.2.2; omega⟩

/-- **`HX` across a store below the frame's top** with `NEXT` kept. -/
theorem hx_set {k c : Nat} {M1 M : MachineState} {a v : Word} (hC : Ctx env top regs m)
    (h : HX env top regs m k M1 c M) (ha : a.toNat < top.toNat) (hn : env.next (M.setMem a v) = env.next M) :
    HX env top regs m k M1 c (M.setMem a v) := by
  have hT := hC.hT
  refine ⟨h.1, ?_, by rw [hn]; exact h.2.2⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact h.2.1

/-- **`HX` across a store into a frame slot.** -/
theorem hx_slot {k c : Nat} {M1 M : MachineState} {c' v : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hc1 : 18446744073709550464 ≤ c'.toNat)
    (h : HX env top regs m k M1 c M) : HX env top regs m k M1 c (M.setMem (top + c') v) :=
  hx_set hC h (by have := c'.isLt; rw [BitVec.toNat_add]; omega) (next_slot hlim hc1)

/-- **`HX` across a call** keeping what is at or above the frame's stack pointer, `NEXT` within `d`. -/
theorem hx_call {k c d : Nat} {M1 M X : MachineState} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : HX env top regs m k M1 c M)
    (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → X.getMem a = M.getMem a)
    (hb : (env.next X).toNat ≤ (env.next M).toNat + d) : HX env top regs m k M1 (c + d) X := by
  have hT := hC.hT
  refine hx_step h (hk _ (Tactic.le_of_toNat ?_)) hb
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

/-- The size check of `16 x` bytes passes for a small `x`. -/
theorem ovf_ok16 {x : Word} (hx : x.toNat < 2 ^ 58) :
    BinOp.ult.eval 0#64 (x >>> 60) ||| BinOp.ult.eval 9223372036854775800#64 (x <<< 4) = 0#64 := by
  have h1 : BitVec.ult 0#64 (x >>> 60) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    omega
  have h2 : BitVec.ult 9223372036854775800#64 (x <<< 4) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp [BinOp.eval, h1, h2]

/-- **The record's sizes at the iteration's start**: the framework's placements (`BLA`'s first vector) `3`, `3`,
    `0`, the fingerprints (`RW 16`) as many, the tables' placements (`BLA + 40`) the side's blocks, at most `51`. -/
theorem sizes_at {k : Nat} {R1 : Reg → Word} {M1 : MachineState} (hk : k < 3)
    (hI : LInv env ret top regs m k R1 M1) (hX : BXJ env top regs m (cA + cB + k * cS) k 0 M1) :
    (vecLen M1 (BLA top k)).toNat = (if k = 2 then 0 else 3) ∧ (RW top k 16 M1).toNat = (if k = 2 then 0 else 3) ∧
      (M1.getMem (BLA top k + 40#64)).toNat ≤ 51 := by
  have hF := linv_lframe hI
  obtain ⟨-, -, -, -, ⟨l, bc, -, hL, hOk, -⟩, hSX, -⟩ := hX
  obtain ⟨b1, b2, b3⟩ := hF.1
  have hs := hSX k hk
  have e16 : vecLen M1 (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k)) = RW top k 16 M1 := by
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc (top + _), ← BitVec.ofNat_add]
  rw [e16] at hs
  have hlen := (blk_at_model hL hk).1
  have h51 : (sideBl l k).length ≤ 51 := by rw [sideBl_length hOk]; exact shp_len k
  refine ⟨?_, by rw [hs.1]; split <;> rfl, ?_⟩
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · have e : BLA top 0 = top + 18446744073709550752#64 := BitVec.add_zero _
      rw [e, b1.2.1]; rfl
    · have e : BLA top 1 = top + 18446744073709550808#64 := by
        simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
      rw [e, b2.2.1]; rfl
    · have e : BLA top 2 = top + 18446744073709550864#64 := by
        simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
      rw [e, b3.2.1]; rfl
  · have e40 : M1.getMem (BLA top k + 40#64) = vecLen M1 (BLA top k + 24#64) := by
      rw [Runtime.VecHdrT.vecLen_eq, BusBalT.add_cc]
    rw [e40]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · have e : BLA top 0 = top + 18446744073709550752#64 := BitVec.add_zero _
      rw [e, b1.2.2.2]; exact hlen.trans_le h51
    · have e : BLA top 1 = top + 18446744073709550808#64 := by
        simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
      rw [e, b2.2.2.2]; exact hlen.trans_le h51
    · have e : BLA top 2 = top + 18446744073709550864#64 := by
        simp only [BLA, BitVec.add_assoc, Nat.reduceMul, BitVec.reduceAdd]
      rw [e, b3.2.2.2]; exact hlen.trans_le h51

set_option rv_sym.heap true in
/-- **The record's address** (labels 477 to 482), `HX` from `LInvB k`. -/
theorem t1eB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (k : Nat)
    (hnext : ∀ M1 R M, EInv1 env ret top regs m k M1 R M ∧ HX env top regs m k M1 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 964, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInvB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hIB
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hH : HX env top regs m k M 0 M := ⟨bxj_of_linvB hIB, rfl, by omega⟩
  have hI := hIB.1
  obtain ⟨h2, h8, h9, h23, h24, hk3, hB, -⟩ := id hI
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551192#64 ∧
    R .x23 = BitVec.ofNat 64 k ∧ R .x24 = 9223372036854775800#64 := ⟨h2, h8, h9, h23, h24⟩
  have hK : BodyK env ret top regs m k M M :=
    ⟨hB, ⟨R, hI⟩, BusBalT.BKeep.refl, BusBalT.FR.refl, BusBalT.FR.refl, fun _ _ _ => rfl, le_refl _⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hK hH)
  clear hB h2 h8 h9 h23 h24 hI hK hIB hH
  generalize hkw : BitVec.ofNat 64 k = kw at hR
  rv_introT hR
  rv_symT hp stop [964] with [hlim]
  subst hkw
  refine hnext M _ _ ⟨⟨rfl, rfl, rfl, rfl, rec_eq top k, hk3,
    bodyK_slot (c := 18446744073709550712#64) hC.tO hlim (by decide) (by decide) (by decide) hX.down.1, by rdf⟩,
    hx_slot hC hlim (by decide) hX.down.2⟩

set_option rv_sym.heap true in
/-- **The record's reads** (labels 482 to 502), `HX` carried: the framework's placements are `3` or `0`, so the
    size overflow (`handle_error`) is not reached. -/
theorem t1rB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1152 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState)
    (hnext : ∀ R M, RInv1 env ret top regs m k M1 R M ∧ HX env top regs m k M1 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1004, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInv1 env ret top regs m k M1 R M ∧ HX env top regs m k M1 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 964, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, h24, h10, hk3, hK, hf8⟩, hH⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hlay := env.layout
  have hna := hW.nextAddr_ge
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
    R .x24 = 9223372036854775800#64 ∧ R .x10 = top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k) :=
    ⟨h2, h8, h23, h24, h10⟩
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hbl := rec_bl hK hk3 hlim htop
  obtain ⟨R1, hI1⟩ := hK.2.1
  have hsz := (sizes_at hk3 hI1 hH.1).1
  have hn3 : (M.getMem (BLA top k + 16#64)).toNat ≤ 3 := by
    rw [bl_rd hK hk3 hlim htop (c := 16) (by omega), ← Runtime.VecHdrT.vecLen_eq, hsz]; split <;> omega
  have hblN : (BLA top k).toNat = top.toNat - 864 + 56 * k := by
    rw [toNat_add_ofNat (by tn)]; tn
  have hrN : (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k)).toNat = top.toNat - 424 + 80 * k := by
    rw [toNat_add_ofNat (by tn)]; tn
  have hX := PLift.up (And.intro hK (And.intro hf8 hH))
  clear hB h2 h8 h23 h24 h10 hK hf8 hH hI1 hsz
  rw [← hbl] at hn3
  generalize hrec : top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k) = rec at hR hbl hrN hn3
  have hrw : 0xa0000000 ≤ rec.toNat ∧ rec.toNat + 80 ≤ 0xc0000000 := by omega
  have hra : rec.toNat % 8 = 0 := by omega
  have hbw : 0xa0000000 ≤ (M.getMem (rec + 40#64)).toNat ∧ (M.getMem (rec + 40#64)).toNat + 56 ≤ 0xc0000000 := by
    rw [hbl]; omega
  have hba : (M.getMem (rec + 40#64)).toNat % 8 = 0 := by rw [hbl]; omega
  have rr : ∀ (X : MachineState) (c v : Word) (d : Nat), d ≤ 72 → 2 ^ 64 - 1152 ≤ c.toNat →
      c.toNat ≤ 2 ^ 64 - 904 → (X.setMem (top + c) v).getMem (rec + BitVec.ofNat 64 d) =
        X.getMem (rec + BitVec.ofNat 64 d) := fun X c v d hd h1 h2 => by
    have := c.isLt
    refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
    rw [toNat_add_ofNat (by omega), BitVec.toNat_add]; omega
  have rb : ∀ (X : MachineState) (c v : Word) (d : Nat), d ≤ 48 → 2 ^ 64 - 1152 ≤ c.toNat →
      c.toNat ≤ 2 ^ 64 - 904 → (X.setMem (top + c) v).getMem (BLA top k + BitVec.ofNat 64 d) =
        X.getMem (BLA top k + BitVec.ofNat 64 d) := fun X c v d hd h1 h2 => by
    have := c.isLt
    have e1 : (BLA top k + BitVec.ofNat 64 d).toNat = top.toNat - 864 + 56 * k + d := by
      rw [toNat_add_ofNat (by omega), hblN]
    have e2 : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1, e2]; omega))
  have hX' := PLift.up (And.intro hblN rb)
  clear hblN hrN rb
  rv_introT hR
  rv_symT hp stop [1004] with [hlim, hn3]
  · exact absurd (ovf_ok16 (by omega)) hc
  obtain ⟨hK, hf8, hH⟩ := hX.down
  simp (disch := decide) only [rr]
  rw [hbl]
  simp (disch := decide) only [hX'.down.2]
  subst hrec
  refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, hk3, rfl, bl_rd hK hk3 hlim htop (c := 16) (by omega),
    by rw [bl_rd hK hk3 hlim htop (c := 16) (by omega)]; rfl, bl_rd hK hk3 hlim htop (c := 8) (by omega),
    rec_rd hK hk3 hlim htop (c := 8) (by omega), rec_rd hK hk3 hlim htop (c := 16) (by omega),
    rec_rd hK hk3 hlim htop (c := 32) (by omega), rec_rd hK hk3 hlim htop (c := 48) (by omega),
    rec_rd hK hk3 hlim htop (c := 64) (by omega), ?_, by rdf; exact hf8,
    by rds; exact rec_rd hK hk3 hlim htop (c := 24) (by omega),
    by rds; exact rec_rd hK hk3 hlim htop (c := 56) (by omega),
    by rds; exact rec_rd hK hk3 hlim htop (c := 72) (by omega)⟩, ?_⟩
  · refine bodyK_slot (c := 18446744073709550640#64) hC.tO hlim (by decide) (by decide) (by decide) ?_
    refine bodyK_slot (c := 18446744073709550592#64) hC.tO hlim (by decide) (by decide) (by decide) ?_
    exact bodyK_slot (c := 18446744073709550632#64) hC.tO hlim (by decide) (by decide) (by decide) hK
  · exact hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) (hx_slot hC hlim (by decide) hH))

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.t1eB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.t1eB

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.t1rB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.t1rB
