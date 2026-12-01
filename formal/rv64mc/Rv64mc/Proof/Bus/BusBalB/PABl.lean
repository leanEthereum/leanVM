/-
  Rv64mc.Proof.Bus.BusBalB.PABl

  Part A of `verify_bus_balance`'s no-abort proof, from the prologue (instruction 14) to the depth's check
  (instruction 52): `BusBalT.bl_ok` with `bus_layout`'s no-abort contract with its value (`bl_sealedB`), at each of
  its three calls the Model layout's sizes and blocks (`ent_side`); to `AInvB`: `AInv`, `NEXT` within three
  `bus_layout` charges, and the three bus layouts the Model's (`BLK`).

  ## Main definitions

  * `AInvB`

  ## Main results

  * `lm_word`, `lb_word`, `ent_side`, `bloneK_of`, `bl_okB`
-/

import Rv64mc.Proof.Bus.BusBalB.PADefs

namespace Rv64mc.Proof.Bus.BusBalB.PA

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep)
open Rv64mc.Proof.Bus.BusBalT
open LeanVM.Protocol.Verifier (BusBlock)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {l : Model.LayoutRust}
  {bc : Model.BytecodeRust}

/-- At the depth's check with no abort (instruction 52): `AInv`, `NEXT` within three `bus_layout` charges, no ground
    challenge waiting, the three bus layouts the Model's (`BLK`). -/
def AInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (l : Model.LayoutRust)
    (R : Reg → Word) (M : MachineState) : Prop :=
  AInv env ret top regs m R M ∧ TXB env regs m cBl M ∧ BLK env top l M

/-- `log_memory` read at a memory with `BaseM`. -/
theorem lm_word (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : BaseM env ret top regs m M) (hl : Spec.Bus.LayoutAt env m (regs .x11) l bc) :
    M.getMem (regs .x11 + 152#64) = BitVec.ofNat 64 l.logMemory :=
  (keep_lay hC hlim hB (k := 152) (by decide)).trans hl.logMemory

/-- `log_bytecode` read at a memory with `BaseM`. -/
theorem lb_word (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : BaseM env ret top regs m M) (hl : Spec.Bus.LayoutAt env m (regs .x11) l bc) :
    M.getMem (regs .x11 + 160#64) = BitVec.ofNat 64 l.logBytecode :=
  (keep_lay hC hlim hB (k := 160) (by decide)).trans hl.logBytecode

/-- The `k`-th side's blocks in the `Layout`. -/
theorem side_at (hl : Spec.Bus.LayoutAt env m (regs .x11) l bc) {k : Nat} (hk : k < 3) :
    Spec.Bus.BlocksAt env m (regs .x11 + BitVec.ofNat 64 (24 + 24 * k)) (bsOf l k) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact hl.push
  · exact hl.pull
  · exact hl.count

/-- **`bus_layout`'s `Ent` at its `k`-th call**: the sizes `[0, log_memory, log_bytecode]` at `sp + 0x108` (or none,
    at the count's call), the side's blocks by their header's words read at a memory `M0` with `BaseM`. -/
theorem ent_side {k : Nat} (hk : k < 3) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {M0 M' : MachineState} (hB0 : BaseM env ret top regs m M0) (hB : BaseM env ret top regs m M')
    (hl : Spec.Bus.LayoutAt env m (regs .x11) l bc) {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709550464#64)
    (h13 : r .x13 = M0.getMem (regs .x11 + BitVec.ofNat 64 (24 + 24 * k + 8)))
    (h14 : r .x14 = M0.getMem (regs .x11 + BitVec.ofNat 64 (24 + 24 * k + 16)))
    (hfw : k < 2 → r .x11 = top + 18446744073709550728#64 ∧ r .x12 = 3#64 ∧ FwW top l M')
    (hct : k = 2 → r .x12 = 0#64 ∧ r .x11 = 8#64) :
    BusLayoutW.Ent env M' r (fwOf l k) (bsOf l k) := by
  have hb := blocks_ent hC (by omega) hB (side_at hl hk)
  rw [← keep_lay hC (by omega) hB0 (by omega)] at hb
  rw [← keep_lay hC (by omega) hB0 (by omega)] at hb
  rw [← h13, ← h14] at hb
  obtain ⟨b1, b2, b3⟩ := hb
  have hs : env.stackLimit.toNat + 1152 ≤ top.toNat := hlim
  rcases (show k < 2 ∨ k = 2 by omega) with hk2 | rfl
  · obtain ⟨e11, e12, hF⟩ := hfw hk2
    have hfl : fwOf l k = [0, l.logMemory, l.logBytecode] := by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rfl
    rw [hfl]
    refine ⟨by rw [e12]; rfl, .inr ⟨by rw [e11]; exact slot_al h16 (by decide), .inl ?_⟩, ?_, ?_, b1, b2, b3⟩
    · rw [e11, h2]; tn
    · rw [e11]; exact hF
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · decide
      · exact hl.logMemory_lt
      · exact hl.logBytecode_lt
  · obtain ⟨e12, e11⟩ := hct rfl
    refine ⟨by rw [e12]; rfl, .inl rfl, ⟨by rw [e11]; simp [fwOf], fun k h => absurd h (by simp [fwOf])⟩,
      fun x hx => absurd hx (by simp [fwOf]), b1, b2, b3⟩

/-- **`busLayoutRust`'s lengths**: the framework's placements as many as its sizes, the tables' as the blocks. -/
theorem bl_lengths (fw : List Nat) (bs : List BusBlock) :
    (Model.busLayoutRust fw bs).framework.length = fw.length ∧
      (Model.busLayoutRust fw bs).tables.length = bs.length := by
  rw [BusLayoutW.busLayout_eq]
  simp only [List.length_take, List.length_drop, BusLayoutW.plc_length]
  omega

/-- A vector's buffer live, its length at most its capacity: its first `len` elements below `NEXT`. -/
theorem plLive_of {M : MachineState} {S : Word} {n : Nat} (hV : VecT env M S 16) (hn : (vecLen M S).toNat = n) :
    PlLive env M (vecPtr M S) n := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hle⟩ := hV
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq] at hle
  rw [Runtime.VecHdrT.vecLen_eq] at hn
  rw [Runtime.VecHdrT.vecPtr_eq]
  simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at hb
  rcases hb with hb | ⟨-, hb, -⟩
  · exact .inl (by omega)
  · unfold Env.Live at hb
    refine .inr ?_
    have := Nat.mul_le_mul_left 16 (show n ≤ _ from hn ▸ hle)
    omega

/-- **One bus layout kept**, from `bus_layout`'s result: `BlOk` with the sizes' and the blocks' counts, and the
    value `PostV`. -/
theorem bloneK_of {M M' : MachineState} {r r' : Reg → Word} {S n1 n2 : Word} {fw : List Nat}
    {bs : List BusBlock} (hO : BlOk env M' S n1 n2) (h1 : n1.toNat = fw.length) (h2 : n2.toNat = bs.length)
    (hS : r .x10 = S) (hV : BusLayoutBF.PostV fw bs r M r' M') : BLOneK env M' S fw bs := by
  obtain ⟨v1, l1, v2, l2⟩ := hO
  obtain ⟨p1, p2, p3⟩ := hV
  rw [hS] at p1 p2 p3
  have hb := bl_lengths fw bs
  exact ⟨⟨p1, p2, p3⟩, plLive_of v1 (by rw [l1, h1, hb.1]), plLive_of v2 (by rw [l2, h2, hb.2])⟩

/-- The `k`-th side's blocks' count, read at a memory with `BaseM`. -/
theorem len_side (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : BaseM env ret top regs m M) (hl : Spec.Bus.LayoutAt env m (regs .x11) l bc) {k : Nat} (hk : k < 3) :
    (M.getMem (regs .x11 + BitVec.ofNat 64 (24 + 24 * k + 16))).toNat = (bsOf l k).length := by
  rw [keep_lay hC hlim hB (by omega)]
  exact (blocks_ent hC hlim hB (side_at hl hk)).1.symm

/-- The push layout's slot as a number. -/
theorem s752 (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    (top + 18446744073709550752#64).toNat = top.toNat - 864 := by tn

/-- The pull layout's slot as a number. -/
theorem s808 (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    (top + 18446744073709550808#64).toNat = top.toNat - 808 := by tn

/-- The count layout's slot as a number. -/
theorem s864 (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn

/-- The framework sizes' words kept by a call's `FKeep` from a slot above them. -/
theorem fw_fr {M X : MachineState} {lo hi : Nat} (h : FKeep top lo hi M X) (hlo : top.toNat - 864 ≤ lo) :
    FR (top.toNat - 888) (top.toNat - 864) M X :=
  fun b h1 h2 => h b ((Nat.sub_le_sub_left (by decide : 888 ≤ 1152) _).trans h1)
    (Nat.lt_of_lt_of_le h2 (Nat.sub_le _ _)) (.inl (Nat.lt_of_lt_of_le h2 hlo))

/-- The transcript's tag read through a store into the frame. -/
theorem tag_set (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {X : MachineState}
    {c v : Word} (hc : 18446744073709550464 ≤ c.toNat) :
    (X.setMem (top + c) v).getMem (regs .x12) = X.getMem (regs .x12) := by
  have hT := hC.hT
  have := c.isLt
  refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
  rw [BitVec.toNat_add]
  omega

/-- A slot's 56 bytes in the frame, below two later slots. -/
theorem slots_nat {t x a : Nat} (ht : 1152 ≤ t) (h1 : t - a ≤ x) (h2 : x < t - a + 56) (ha : 808 ≤ a)
    (ha' : a ≤ 864) : t - 1152 ≤ x ∧ x < t ∧ (a = 864 → x < t - 808) ∧ x < t - 752 := by omega

/-- **A bus layout's 56 header bytes kept** by the later calls' `FKeep`s, their slots above it. -/
theorem bl_hh {M X : MachineState} {lo hi : Nat} {S : Word} {a : Nat}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hS : S.toNat = top.toNat - a) (ha : 808 ≤ a) (ha' : a ≤ 864)
    (hlo : lo = top.toNat - 752 ∨ (lo = top.toNat - 808 ∧ a = 864)) (h : FKeep top lo hi M X) :
    ∀ b : Word, S.toNat ≤ b.toNat → b.toNat < S.toNat + 56 → X.getMem b = M.getMem b := by
  intro b h1 h2
  rw [hS] at h1 h2
  have := slots_nat (Nat.le_trans (Nat.le_add_left _ _) hlim) h1 h2 ha ha'
  refine h b this.1 this.2.1 (.inl ?_)
  rcases hlo with h' | ⟨h', h''⟩
  · rw [h']; exact this.2.2.2
  · rw [h']; exact this.2.2.1 h''

/-- The room for the `k`-th `bus_layout` (`k < 3`). -/
theorem fit_bl {a b c k : Nat} (hk : k < 3) (h1 : a ≤ b + k * blN) (h2 : b + bbB ≤ c) : a + blN ≤ c := by
  have := c_valsA.1
  have := c_vals.2.2.2
  have : k * blN ≤ 2 * blN := Nat.mul_le_mul_right _ (by omega)
  omega

/-- `NEXT` after the three `bus_layout`s. -/
theorem next_bl {a0 a1 a2 a3 b : Nat} (h0 : a0 ≤ b + 0) (h1 : a1 ≤ a0 + blN) (h2 : a2 ≤ a1 + blN)
    (h3 : a3 ≤ a2 + blN) : a3 ≤ b + cBl := by
  unfold cBl; omega

set_option hygiene false in
/-- `bus_layout`'s `BlPre` at a call, `BaseM` given (`T`'s `bl_ok`). -/
local macro "blpre" hb:term : tactic => `(tactic| (
  unfold BlPre
  simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
    Tactic.rf_get_x13, Tactic.rf_get_x14, reduceCtorEq, ite_false]
  refine ⟨trivial, by tn, by tn, slot_al h16 (by decide), ?_, ?_, $hb⟩))

set_option rv_sym.heap true in
/-- **From the prologue to the depth's check with no abort**: the three `bus_layout`s, then `AInvB` or the
    error. -/
theorem bl_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 1152 + needB ≤ need) (hbl : BlW env p L.busLayout.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hl : Spec.Bus.LayoutAt env m (regs .x11) l bc)
    (hok : Layout.LayoutOkB.LayoutOkI l) (herr : ErrCont env p i Q ret top rest regs m)
    (hnext : ∀ R M, AInvB env ret top regs m l R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInv env ret top regs m R M → TXB env regs m 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h10, h11, h12, hB⟩ hTX
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hcnt : ∀ k, k < 3 → (bsOf l k).length ≤ 1024 := fun k hk => by
    obtain ⟨c1, c2, c3⟩ := hok.ok.bounds.counts
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact c1
    · exact c2
    · exact c3
  have hbl' := bl_sealedB (ret := ret) (l := l) hbl hC hlim hW.top_le hcnt
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 := ⟨h2, h10, h11, h12⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwL : InWin env (regs .x11) 192 := hC.lay.1
  have haL : (regs .x11).toNat % 8 = 0 := hC.lay.2.1
  have hX := PLift.up hB
  have hCX := PLift.up hC
  have hZ := PLift.up (And.intro hTX (And.intro hCB hl))
  clear hB h2 h10 h11 h12 hC hTX hCB hl hok
  rv_introT hR
  rv_symT hp stop [104, 130] with [hL, hlim] using [hbl']
  · have hb := lay_vec hCX.down (by omega) hX.down (c := 24) (by omega) hCX.down.lay.2.2.2.2.1.1
    simp only [Nat.reduceAdd] at hb
    have hB1 : BaseM env ret top regs m (((M.setMem (top + 18446744073709550728#64) 0#64).setMem
        (top + 18446744073709550736#64) (M.getMem (regs .x11 + 152#64))).setMem
        (top + 18446744073709550744#64) (M.getMem (regs .x11 + 160#64))) :=
      bs_slot hCX.down.tO hlim (by decide) (by decide) (bs_slot hCX.down.tO hlim (by decide) (by decide)
        (bs_slot hCX.down.tO hlim (by decide) (by decide) hX.down))
    have hF1 : FwW top l (((M.setMem (top + 18446744073709550728#64) 0#64).setMem
        (top + 18446744073709550736#64) (M.getMem (regs .x11 + 152#64))).setMem
        (top + 18446744073709550744#64) (M.getMem (regs .x11 + 160#64))) := by
      refine fwW_of (by omega) ?_ ?_ ?_ <;>
        simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]
      · exact lm_word hCX.down (by omega) hX.down hZ.down.2.2
      · exact lb_word hCX.down (by omega) hX.down hZ.down.2.2
    unfold BlPreB
    refine ⟨?_, ?_, 0, by decide, rfl, ?_⟩
    · blpre hB1
      · refine .inr ⟨?_, .inr (by tn), .inr ?_⟩
        · exact (frs hCX.down.tO hX.down hlim hW.top_le (a := top + 18446744073709550728#64) (n := 24) (by tn)
            (by tn)).1.inWindow hW
        · have := env.layout; have := env.heapEnd.isLt; tn
      · rw [hb.1, hb.2.1]
        refine hb.2.2.mono ?_
        nxf
        exact Nat.le_refl _
    · nxf
      exact fit_bl (k := 0) (by decide) (by have := hZ.down.1.2; omega) hZ.down.2.1.fit
    · refine ent_side (k := 0) (by decide) hCX.down hlim h16 hX.down hB1 hZ.down.2.2 ?_ ?_ ?_ ?_ ?_ <;>
        simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13,
          Tactic.rf_get_x14, reduceCtorEq, ite_false]
      · exact fun _ => ⟨trivial, trivial, hF1⟩
      · exact fun h => h.elim
  · unfold BlPostB at hret1_16
    obtain ⟨hP1, hN1, -, -, -⟩ := hret1_16
    unfold BlPost at hP1
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false] at hP1
    have hb := lay_vec hCX.down (by omega) hP1.1 (c := 48) (by omega) hCX.down.lay.2.2.2.2.2.1.1
    simp only [Nat.reduceAdd] at hb
    have hF1 : FwW top l (((M.setMem (top + 18446744073709550728#64) 0#64).setMem
        (top + 18446744073709550736#64) (M.getMem (regs .x11 + 152#64))).setMem
        (top + 18446744073709550744#64) (M.getMem (regs .x11 + 160#64))) := by
      refine fwW_of (by omega) ?_ ?_ ?_ <;>
        simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]
      · exact lm_word hCX.down (by omega) hX.down hZ.down.2.2
      · exact lb_word hCX.down (by omega) hX.down hZ.down.2.2
    have hF2 := hF1.keep (fw_fr hP1.2.1 (s752 hlim).ge) (by omega)
    simp (disch := decide) only [next_slot hlim] at hN1
    unfold BlPreB
    refine ⟨?_, ?_, 1, by decide, rfl, ?_⟩
    · blpre hP1.1
      · refine .inr ⟨?_, .inr (by tn), .inr ?_⟩
        · exact (frs hCX.down.tO hX.down hlim hW.top_le (a := top + 18446744073709550728#64) (n := 24) (by tn)
            (by tn)).1.inWindow hW
        · have := env.layout; have := env.heapEnd.isLt; tn
      · rw [hb.1, hb.2.1]; exact hb.2.2
    · exact fit_bl (k := 1) (by decide) (by have := hZ.down.1.2; omega) hZ.down.2.1.fit
    · refine ent_side (k := 1) (by decide) hCX.down hlim h16 hP1.1 hP1.1 hZ.down.2.2 ?_ ?_ ?_ ?_ ?_ <;>
        simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13,
          Tactic.rf_get_x14, reduceCtorEq, ite_false]
      · exact fun _ => ⟨trivial, trivial, hF2⟩
      · exact fun h => absurd h (by decide)
  · unfold BlPostB at hret1_16 hret2_16
    obtain ⟨-, hN1, -, -, -⟩ := hret1_16
    obtain ⟨hP2, hN2, -, -, -⟩ := hret2_16
    unfold BlPost at hP2
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false] at hP2
    have hb := lay_vec hCX.down (by omega) hP2.1 (c := 72) (by omega) hCX.down.lay.2.2.2.2.2.2.1.1
    simp only [Nat.reduceAdd] at hb
    simp (disch := decide) only [next_slot hlim] at hN1
    unfold BlPreB
    refine ⟨?_, ?_, 2, by decide, rfl, ?_⟩
    · blpre hP2.1
      · exact .inl rfl
      · rw [hb.1, hb.2.1]; exact hb.2.2
    · exact fit_bl (k := 2) (by decide) (by have := hZ.down.1.2; omega) hZ.down.2.1.fit
    · refine ent_side (k := 2) (by decide) hCX.down hlim h16 hP2.1 hP2.1 hZ.down.2.2 ?_ ?_ ?_ ?_ ?_ <;>
        simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13,
          Tactic.rf_get_x14, reduceCtorEq, ite_false]
      all_goals first | exact fun h => absurd h (by decide) | exact fun _ => ⟨trivial, trivial⟩
  · unfold BlPostB BlPost at hret3_16
    exact herr 130 (by unfold ErrPc; decide) _ _
      ⟨rfl, rfl, hret3_16.1.1, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · unfold BlPostB at hret1_16 hret2_16 hret3_16
    obtain ⟨hP1, hN1, hK1, hT1, hV1⟩ := hret1_16
    obtain ⟨hP2, hN2, hK2, hT2, hV2⟩ := hret2_16
    obtain ⟨hP3, hN3, hK3, hT3, hV3⟩ := hret3_16
    unfold BlPost at hP1 hP2 hP3
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false]
      at hP1 hP2 hP3
    obtain ⟨hB1, -, -, hL1⟩ := hP1
    obtain ⟨hB2, hF2, -, hL2⟩ := hP2
    obtain ⟨hB3, hF3, -, hL3⟩ := hP3
    have hC := hCX.down
    have hl := hZ.down.2.2
    have k := fun {k : Nat} (hk : k < 192) => keep_lay hC (by omega) hX.down hk
    have k1 := fun {k : Nat} (hk : k < 192) => keep_lay hC (by omega) hB1 hk
    have k2 := fun {k : Nat} (hk : k < 192) => keep_lay hC (by omega) hB2 hk
    simp (disch := decide) only [next_slot hlim] at hN1
    rw [tag_set hC hlim (by decide), tag_set hC hlim (by decide), tag_set hC hlim (by decide)] at hT1
    have b1 := bloneK_of hL1 (by simp [fwOf]) (len_side hC (by omega) hX.down hl (k := 0) (by decide))
      (by simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false]) (hV1 0 (by decide) rfl)
    have b2 := bloneK_of hL2 (by simp [fwOf]) (len_side hC (by omega) hB1 hl (k := 1) (by decide))
      (by simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false]) (hV2 1 (by decide) rfl)
    have b3 := bloneK_of hL3 (by simp [fwOf]) (len_side hC (by omega) hB2 hl (k := 2) (by decide))
      (by simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false]) (hV3 2 (by decide) rfl)
    have e1 := s752 hlim
    have e2 := s808 hlim
    have e3 := s864 hlim
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, k (by decide), k (by decide), k (by decide), k (by decide),
      k1 (by decide), k1 (by decide), k2 (by decide), k2 (by decide),
      by rw [Tactic.rf_get_x10]; exact BitVec.lt_def.1 hc, hB3, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, b3⟩
    · rw [← k (k := 40) (by decide)]
      exact blOk_keep (blOk_keep hL1 hret2_14.1 (fk_blk hF2 (by tn) (by tn) (.inl (by tn)))) hret3_14.1
        (fk_blk hF3 (by tn) (by tn) (.inl (by tn)))
    · rw [← k1 (k := 64) (by decide)]
      exact blOk_keep hL2 hret3_14.1 (fk_blk hF3 (by tn) (by tn) (.inl (by tn)))
    · rw [← k2 (k := 88) (by decide)]
      exact hL3
    · show m3.getMem (regs .x12) = 0#64
      rw [hT3, hT2, hT1]
      exact hZ.down.1.1
    · exact next_bl hZ.down.1.2 hN1 hN2 hN3
    · refine b1.keep (by rw [e1]; omega) (fun b h1 h2 => ?_) (hK2.trans hK3)
      rw [bl_hh hlim e1 (by decide) (by decide) (.inl e3) hF3 b h1 h2]
      exact bl_hh hlim e1 (by decide) (by decide) (.inr ⟨e2, rfl⟩) hF2 b h1 h2
    · exact b2.keep (by rw [e2]; omega) (bl_hh hlim e2 (by decide) (by decide) (.inl e3) hF3) hK3

end Rv64mc.Proof.Bus.BusBalB.PA
