/-
  Rv64mc.Proof.Bus.BusBalB.PBBase

  What part B of `verify_bus_balance`'s no-abort proof (from `C2InvB` at instruction 266 to `LInvB0` at 477) carries
  besides `BusBalT`'s invariants: `XB`, the join's extras (`TXB`, `ValLenW`, `DepthW`, `PtLenW`, `LayM`), kept by a
  memory agreeing on the frame's words `[sp + 0xa0, sp + 0xa8)` and `[sp + 0xd8, sp + 0x1c8)` and below `NEXT`
  (`xb_keep`: the bus layouts' placements lie in their vectors' buffers, `BL3`'s, below `NEXT`, `blOne_keep`); the
  stream `Placed` at every memory `BaseM` reaches (`sp_at`); the ground tag through the frame's stores (`gr_set`).

  ## Main definitions

  * `XB`, `MemLen`, `LayMW`

  ## Main results

  * `plW_keepH`, `blOne_keep`, `blocks_len`, `bl3_lens`, `blm_keep`, `layM_keep`, `layMW_of`, `layMW_keep`,
    `xb_keep`, `sp_at`, `gr_set`, `memLen_keep`
-/

import Rv64mc.Proof.Bus.BusBalB.Defs
import Rv64mc.Proof.Bus.BusBalT.Fw3

namespace Rv64mc.Proof.Bus.BusBalB.PB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI)
open Rv64mc.Proof.Bus.BusBalT (Ctx BaseM BL3 BlOk FR Out)
open Rv64mc.Proof.Bus.BusLayoutW (PlW)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

/-- **What part B's joins carry besides `BusBalT`'s invariants**: `TXB` within `c`, the values' length, the push
    layout's depth, the point's length and the bus layouts (`LayM`). -/
def XB (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (c : Nat) (M : MachineState) : Prop :=
  TXB env regs m c M ∧ ValLenW top M ∧ DepthW top M ∧ PtLenW top M ∧ LayM env top regs m M

/-- **Placements kept** by a memory agreeing below `NEXT`, where a buffer of at least their count lies. -/
theorem plW_keepH {Q : Word} {ps : List Model.PlacementRust} {n : Nat} (h : PlW M Q ps)
    (hb : n = 0 ∨ Q.toNat + 16 * n ≤ (env.next M).toNat) (hl : ps.length ≤ n)
    (hH : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : PlW X Q ps := by
  refine ⟨h.1, fun j hj => ?_⟩
  have hnx := (env.next M).isLt
  rcases hb with h0 | hb
  · omega
  have e0 : (Q + BitVec.ofNat 64 (16 * j)).toNat = Q.toNat + 16 * j := toNat_add_ofNat (by omega)
  have e8 : (Q + BitVec.ofNat 64 (16 * j + 8)).toNat = Q.toNat + 16 * j + 8 := toNat_add_ofNat (by omega)
  rw [hH _ (by omega), hH _ (by omega)]
  exact h.2 j hj

/-- A vector of `16`-byte elements' buffer: empty, or below `NEXT`. -/
theorem buf16 {a : Word} (h : VecT env M a 16) :
    (vecLen M a).toNat = 0 ∨ (vecPtr M a).toNat + 16 * (vecLen M a).toNat ≤ (env.next M).toNat := by
  rcases (Layout.FormReprT.vecT_buf h).1 with h0 | ⟨-, h2, -⟩
  · exact .inl h0
  · unfold Env.Live at h2; exact .inr (by omega)

/-- **One bus layout kept** by a memory agreeing on its 56 bytes and below `NEXT`, its two vectors at least as long
    as the placements. -/
theorem blOne_keep {S : Word} {fw : List Nat} {bs : List LeanVM.Protocol.Verifier.BusBlock} (h : BLOne M S fw bs)
    (hV1 : VecT env M S 16) (hV2 : VecT env M (S + 24#64) 16)
    (hl1 : (Model.busLayoutRust fw bs).framework.length ≤ (vecLen M S).toNat)
    (hl2 : (Model.busLayoutRust fw bs).tables.length ≤ (vecLen M (S + 24#64)).toNat)
    (hS : S.toNat + 56 < 2 ^ 64)
    (hF : ∀ b : Word, S.toNat ≤ b.toNat → b.toNat < S.toNat + 56 → X.getMem b = M.getMem b)
    (hH : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : BLOne X S fw bs := by
  obtain ⟨p1, p2, p3⟩ := h
  have e8 : (S + 8#64).toNat = S.toNat + 8 := toNat_add_ofNat (by omega)
  have e32 : (S + 24#64 + 8#64).toNat = S.toNat + 32 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e48 : (S + 48#64).toNat = S.toNat + 48 := toNat_add_ofNat (by omega)
  have q1 : vecPtr X S = vecPtr M S := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact hF _ (by omega) (by omega)
  have q2 : vecPtr X (S + 24#64) = vecPtr M (S + 24#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact hF _ (by omega) (by omega)
  refine ⟨?_, ?_, by rw [hF _ (by omega) (by omega)]; exact p3⟩
  · rw [q1]; exact plW_keepH p1 (buf16 hV1) hl1 hH
  · rw [q2]; exact plW_keepH p2 (buf16 hV2) hl2 hH

/-- **A side's blocks' length word** (`+ 16` of the vector at `a + k`) is the Model's count. -/
theorem blocks_len {a : Word} {k : Nat} {bs : List LeanVM.Protocol.Verifier.BusBlock}
    (h : Spec.Bus.BlocksAt env m (a + BitVec.ofNat 64 k) bs) :
    (vecLen m (a + BitVec.ofNat 64 k)).toNat = bs.length := by
  obtain ⟨ptr, cap, hv, -⟩ := h
  rw [hv.len_eq, BitVec.toNat_ofNat]
  have := hv.len_le
  have := hv.cap_lt
  omega

/-- `bus_layout`'s framework placements: at most the framework's sizes. -/
theorem fw_len (fw : List Nat) (bs : List LeanVM.Protocol.Verifier.BusBlock) :
    (Model.busLayoutRust fw bs).framework.length ≤ fw.length := by
  rw [BusLayoutW.busLayout_eq]; exact List.length_take_le _ _

/-- `bus_layout`'s table placements: one per block. -/
theorem tb_len (fw : List Nat) (bs : List LeanVM.Protocol.Verifier.BusBlock) :
    (Model.busLayoutRust fw bs).tables.length = bs.length := by
  rw [BusLayoutW.busLayout_eq, List.length_drop, BusLayoutW.plc_length]; omega

/-- **The placements' counts against `BL3`'s vectors**: each layout's framework and tables placements at most its
    vectors' lengths. -/
theorem bl3_lens {l : Model.LayoutRust} {bc : Model.BytecodeRust} (hA : Spec.Bus.LayoutAt env m (regs .x11) l bc)
    (hL3 : BL3 env top m M (regs .x11)) :
    (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).framework.length ≤
        (vecLen M (top + 18446744073709550752#64)).toNat ∧
      (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).tables.length ≤
        (vecLen M (top + 18446744073709550752#64 + 24#64)).toNat ∧
      (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.pull).framework.length ≤
        (vecLen M (top + 18446744073709550808#64)).toNat ∧
      (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.pull).tables.length ≤
        (vecLen M (top + 18446744073709550808#64 + 24#64)).toNat ∧
      (Model.busLayoutRust [] l.count).framework.length ≤ (vecLen M (top + 18446744073709550864#64)).toNat ∧
      (Model.busLayoutRust [] l.count).tables.length ≤ (vecLen M (top + 18446744073709550864#64 + 24#64)).toNat := by
  obtain ⟨⟨-, l1, -, l2⟩, ⟨-, k1, -, k2⟩, ⟨-, j1, -, j2⟩⟩ := hL3
  have lp : (m.getMem (regs .x11 + 40#64)).toNat = l.push.length := by
    have := blocks_len hA.push
    rwa [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
  have lq : (m.getMem (regs .x11 + 64#64)).toNat = l.pull.length := by
    have := blocks_len hA.pull
    rwa [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
  have lc : (m.getMem (regs .x11 + 88#64)).toNat = l.count.length := by
    have := blocks_len hA.count
    rwa [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [l1]; exact fw_len _ _
  · rw [l2, tb_len, lp]
  · rw [k1]; exact fw_len _ _
  · rw [k2, tb_len, lq]
  · exact Nat.le_trans (fw_len _ _) (Nat.zero_le _)
  · rw [j2, tb_len, lc]

/-- **`BLM` kept** by a memory agreeing on the bus layouts' headers (`[sp + 0x120, sp + 0x1c8)`) and below `NEXT`,
    `BL3`'s vectors holding the placements. -/
theorem blm_keep {l : Model.LayoutRust} {bc : Model.BytecodeRust} (hA : Spec.Bus.LayoutAt env m (regs .x11) l bc)
    (hb : BLM top l M) (hL3 : BL3 env top m M (regs .x11)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hF : FR (top.toNat - 936) (top.toNat - 696) M X)
    (hH : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : BLM top l X := by
  obtain ⟨b1, b2, b3⟩ := hb
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := bl3_lens hA hL3
  obtain ⟨⟨v1, -, v2, -⟩, ⟨w1, -, w2, -⟩, ⟨u1, -, u2, -⟩⟩ := hL3
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have kF : ∀ S : Word, top.toNat - 936 ≤ S.toNat → S.toNat + 56 ≤ top.toNat - 696 → ∀ b : Word,
      S.toNat ≤ b.toNat → b.toNat < S.toNat + 56 → X.getMem b = M.getMem b := fun S c1 c2 b h1 h2 =>
    hF b (by omega) (by omega)
  have e1 : (top + 18446744073709550752#64).toNat = top.toNat - 864 := by tn
  have e2 : (top + 18446744073709550808#64).toNat = top.toNat - 808 := by tn
  have e3 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have := top.isLt
  exact ⟨blOne_keep b1 v1 v2 q1 q2 (by omega) (kF _ (by omega) (by omega)) hH,
    blOne_keep b2 w1 w2 q3 q4 (by omega) (kF _ (by omega) (by omega)) hH,
    blOne_keep b3 u1 u2 q5 q6 (by omega) (kF _ (by omega) (by omega)) hH⟩

/-- **`LayM` kept** by a memory agreeing on the bus layouts' headers and below `NEXT`. -/
theorem layM_keep (hL : LayM env top regs m M) (hL3 : BL3 env top m M (regs .x11))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hF : FR (top.toNat - 936) (top.toNat - 696) M X)
    (hH : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : LayM env top regs m X :=
  let ⟨l, bc, hA, hI, hRo, hb⟩ := hL
  ⟨l, bc, hA, hI, hRo, blm_keep hA hb hL3 hlim hF hH⟩

/-- **`LayM` with the placements' buffers ending at or below `W`** (`PLW`), for one Model layout. -/
def LayMW (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (W : Nat) (M : MachineState) : Prop :=
  ∃ l bc, Spec.Bus.LayoutAt env m (regs .x11) l bc ∧ LayoutOkI l ∧ RowsOk l ∧ BLM top l M ∧ PLW top l M W

/-- One layout's placements' buffers below `NEXT`, from its two vectors. -/
theorem plOne_of {S : Word} {fw : List Nat} {bs : List LeanVM.Protocol.Verifier.BusBlock}
    (hV1 : VecT env M S 16) (hV2 : VecT env M (S + 24#64) 16)
    (hl1 : (Model.busLayoutRust fw bs).framework.length ≤ (vecLen M S).toNat)
    (hl2 : (Model.busLayoutRust fw bs).tables.length ≤ (vecLen M (S + 24#64)).toNat) :
    PlOneW M S fw bs (env.next M).toNat := by
  refine ⟨?_, ?_⟩
  · rcases buf16 hV1 with h | h
    · exact .inl (by omega)
    · exact .inr (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hl1) _) h)
  · rcases buf16 hV2 with h | h
    · exact .inl (by omega)
    · exact .inr (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hl2) _) h)

/-- **`LayMW` at `NEXT`**, from `LayM` and `BL3`. -/
theorem layMW_of (hL : LayM env top regs m M) (hL3 : BL3 env top m M (regs .x11)) :
    LayMW env top regs m (env.next M).toNat M := by
  obtain ⟨l, bc, hA, hI, hRo, hb⟩ := hL
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := bl3_lens hA hL3
  obtain ⟨⟨v1, -, v2, -⟩, ⟨w1, -, w2, -⟩, ⟨u1, -, u2, -⟩⟩ := hL3
  exact ⟨l, bc, hA, hI, hRo, hb, plOne_of v1 v2 q1 q2, plOne_of w1 w2 q3 q4, plOne_of u1 u2 q5 q6⟩

/-- `PlOneW` kept by a memory agreeing on the layout's two pointer words. -/
theorem plOne_keep {S : Word} {fw : List Nat} {bs : List LeanVM.Protocol.Verifier.BusBlock} {W : Nat}
    (h : PlOneW M S fw bs W) (hS : S.toNat + 56 < 2 ^ 64)
    (hF : ∀ b : Word, S.toNat ≤ b.toNat → b.toNat < S.toNat + 56 → X.getMem b = M.getMem b) :
    PlOneW X S fw bs W := by
  have e8 : (S + 8#64).toNat = S.toNat + 8 := toNat_add_ofNat (by omega)
  have e32 : (S + 24#64 + 8#64).toNat = S.toNat + 32 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have q1 : vecPtr X S = vecPtr M S := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact hF _ (by omega) (by omega)
  have q2 : vecPtr X (S + 24#64) = vecPtr M (S + 24#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact hF _ (by omega) (by omega)
  unfold PlOneW at h ⊢
  rw [q1, q2]; exact h

/-- **`LayMW` kept** by a memory agreeing on the bus layouts' headers and below `NEXT`. -/
theorem layMW_keep {W : Nat} (hL : LayMW env top regs m W M) (hL3 : BL3 env top m M (regs .x11))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hF : FR (top.toNat - 936) (top.toNat - 696) M X)
    (hH : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : LayMW env top regs m W X := by
  obtain ⟨l, bc, hA, hI, hRo, hb, p1, p2, p3⟩ := hL
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have kF : ∀ S : Word, top.toNat - 936 ≤ S.toNat → S.toNat + 56 ≤ top.toNat - 696 → ∀ b : Word,
      S.toNat ≤ b.toNat → b.toNat < S.toNat + 56 → X.getMem b = M.getMem b := fun S c1 c2 b h1 h2 =>
    hF b (by omega) (by omega)
  have e1 : (top + 18446744073709550752#64).toNat = top.toNat - 864 := by tn
  have e2 : (top + 18446744073709550808#64).toNat = top.toNat - 808 := by tn
  have e3 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have := top.isLt
  exact ⟨l, bc, hA, hI, hRo, blm_keep hA hb hL3 hlim hF hH,
    plOne_keep p1 (by omega) (kF _ (by omega) (by omega)), plOne_keep p2 (by omega) (kF _ (by omega) (by omega)),
    plOne_keep p3 (by omega) (kF _ (by omega) (by omega))⟩

/-- **`XB` kept** by a memory agreeing on `[sp + 0xa0, sp + 0xa8)`, `[sp + 0xd8, sp + 0x1c8)` and below `NEXT`,
    `NEXT` no lower, the ground tag `0` and `NEXT` within `c'`. -/
theorem xb_keep {c c' : Nat} (hX : XB env top regs m c M) (hL3 : BL3 env top m M (regs .x11))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hF1 : FR (top.toNat - 992) (top.toNat - 984) M X)
    (hF2 : FR (top.toNat - 936) (top.toNat - 696) M X)
    (hH : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hG : Ground X (regs .x12) false) (hN : (env.next X).toNat ≤ (env.next m).toNat + c') :
    XB env top regs m c' X := by
  obtain ⟨-, hv, hd, hp, hl⟩ := hX
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have e1 : (top + 18446744073709550624#64).toNat = top.toNat - 992 := by tn
  have e2 : (top + 18446744073709550800#64).toNat = top.toNat - 816 := by tn
  have e3 : (top + 18446744073709550696#64).toNat = top.toNat - 920 := by tn
  refine ⟨⟨hG, hN⟩, ?_, ?_, ?_, layM_keep hl hL3 hlim hF2 hH⟩
  · unfold ValLenW at hv ⊢; rw [hF1 _ (by omega) (by omega)]; exact hv
  · unfold DepthW at hd ⊢; rw [hF2 _ (by omega) (by omega)]; exact hd
  · unfold PtLenW at hp ⊢; rw [hF2 _ (by omega) (by omega), hF2 _ (by omega) (by omega)]; exact hp

/-- **The stream `Placed` at every memory `BaseM` reaches**, from the entry's: the function writes only `Out`, its
    frame and above the entry's `NEXT`. -/
theorem sp_at (hCB : CtxB env top regs m) (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) : StreamPlaced env M (regs .x12) := by
  have hlay := env.layout
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  obtain ⟨⟨hO1, hO2⟩, ⟨hP1, hP2⟩⟩ := id hC.tO
  have hA := hC.tT.2.2.1
  have hS := hC.apST
  have hSP := hC.apSP
  have ha := hC.tT.2.1.lt
  have hq := hC.tT.2.2.2.2.1.lt
  have hlt := hC.lts (by omega)
  have hTt := hC.hT
  have hSt := hC.hS
  unfold Apart at hA hS hSP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hA hS hSP hO1 hO2 hP1 hP2 ha hq
  have h336 : (regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x12).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  refine Transcript.TranscriptOkB.StreamPlaced.frame hCB.sp hC.tO hB.1.1 hnx (by omega) ?_ fun k hk => ?_
  · simp only [Out, InRange, Layouts.Sponge.byteSize, not_or]
    rw [toNat_add_ofNat (by omega)]
    refine ⟨by omega, by omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    rw [h336, toNat_add_ofNat (by omega)] at this
    omega
  · simp only [Out, InRange, Layouts.Sponge.byteSize, not_or]
    rw [toNat_add_ofNat (by omega)]
    refine ⟨by omega, by omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    rw [h336, toNat_add_ofNat (by omega)] at this
    omega

/-- **The ground tag through a store into the frame**: the transcript lies at or above `top`. -/
theorem gr_set (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {c v : Word}
    (hc : 18446744073709550464 ≤ c.toNat) (h : Ground M (regs .x12) false) :
    Ground (M.setMem (top + c) v) (regs .x12) false := by
  have hT := hC.hT
  have := c.isLt
  unfold Ground at h ⊢
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; omega))]
  exact h


/-- `MemLen` kept by a memory agreeing on `memory`'s header. -/
theorem memLen_keep (h : MemLen top M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hF : FR (top.toNat - 672) (top.toNat - 648) M X) : MemLen top X := by
  have e : (top + 18446744073709550944#64).toNat = top.toNat - 672 := by tn
  unfold MemLen at h ⊢
  rwa [hF.len (by omega) (by omega) (by omega)]

end Rv64mc.Proof.Bus.BusBalB.PB
