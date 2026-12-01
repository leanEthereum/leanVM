/-
  Rv64mc.Proof.Bus.BusLayoutW.Front

  `BusLayoutT`'s parts from the label 37 to the label 73 re-run with the sizes' words: the framework's copied
  (`at74F`), each block's `log_rows` pushed (`loop1F`, `at90F`), then `stack_offsets`' functional contract
  (`at118F`): the offsets and the log of `Model.stackOffsetsRust` of the sizes.

  ## Main definitions

  * `Ent`, `Inv45F`, `L1F`, `Inv59F`, `sz`, `Inv73F`

  ## Main results

  * `fw_keep`, `at74F`, `lr_take`, `loop1F`, `at90F`, `at118F`
-/

import Rv64mc.Proof.Bus.BusLayoutT
import Rv64mc.Proof.Bus.BusLayoutW.Vals
import Rv64mc.Proof.Multilinear.StackOffsetsW

namespace Rv64mc.Proof.Bus.BusLayoutW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Protocol.Verifier
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Bus.BusLayoutT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Bus.BusLayout (Link tmpl)

/-- **What the entry's memory holds**: the framework's sizes `fw` at `a1` (`a2` of them; unless none, aligned and
    on the stack at or above `sp` or below `NEXT`), the blocks `bs`' `log_rows` at word `3` of each 48-byte block at
    `a3` (`a4` of them), each below `2^64`. -/
def Ent (env : Env) (m : MachineState) (regs : Reg → Word) (fw : List Nat) (bs : List BusBlock) : Prop :=
  fw.length = (regs .x12).toNat ∧ (fw.length = 0 ∨ ((regs .x11).toNat % 8 = 0 ∧
    ((regs .x2).toNat ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 8 * fw.length ≤ (env.next m).toNat))) ∧
    WordsAt m (regs .x11) (fwW fw) ∧
    (∀ x ∈ fw, x < 2 ^ 64) ∧ bs.length = (regs .x14).toNat ∧ (∀ b ∈ bs, b.logRows < 2 ^ 64) ∧
    ∀ j (h : j < bs.length), m.getMem (regs .x13 + BitVec.ofNat 64 (48 * j + 24)) = BitVec.ofNat 64 bs[j].logRows

/-- The framework's sizes kept by a memory that frames the entry's from `top` with nothing out. -/
theorem fw_keep {env : Env} {m M : MachineState} {top : Word} {regs : Reg → Word} {fw : List Nat}
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hF : env.Frame top Tactic.F m M) (h2 : regs .x2 = top)
    (hp : fw.length = 0 ∨ ((regs .x11).toNat % 8 = 0 ∧
      ((regs .x2).toNat ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 8 * fw.length ≤ (env.next m).toNat)))
    (h : WordsAt m (regs .x11) (fwW fw)) : WordsAt M (regs .x11) (fwW fw) := by
  refine ⟨h.1, fun k hk => ?_⟩
  have h1 : (regs .x11).toNat + 8 * fw.length < 2 ^ 64 := by simpa using h.1
  have hk' : k < fw.length := by simpa using hk
  have e : (regs .x11 + BitVec.ofNat 64 (8 * k)).toNat = (regs .x11).toNat + 8 * k := toNat_add_ofNat (by omega)
  rw [h2] at hp
  rcases hp with h0 | ⟨-, hb | hb⟩
  · omega
  · rw [hF.getMem_above hlim (by rw [e]; omega) id]; exact h.2 k hk
  · rw [hF.getMem_below_next hnx (by rw [e]; omega) id]; exact h.2 k hk

/-- The label 45 with the framework's sizes in the sizes' buffer. -/
def Inv45F (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (fw : List Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Inv45 env m top ret regs R M ∧ WordsAt M (R .x19) (fwW fw)

set_option rv_sym.heap true in
/-- **From the label 37**: the framework's sizes copied into the sizes' buffer (`memcpy`), as words. -/
theorem at74F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needM : Nat} (hcp : MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fw : List Nat} {bs : List BusBlock}
    (hnM : env.stackLimit.toNat + 112 + needM ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (h2 : regs .x2 = top)
    (hF : WordsT env m (regs .x2) (regs .x11) (regs .x12)) (hE : Ent env m regs fw bs)
    (h90 : ∀ R M, Inv45F env m top ret regs fw R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv37 env m top ret regs R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨hR2, hR8, hR9, hR20, hR21, hR22, hR23, hR18, hsv, hn30, hP, hM⟩ := hI
  obtain ⟨hlen, hal, hfw, -, -, -, -⟩ := hE
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  have e112 := Runtime.CloneT.toNat_add_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  obtain ⟨hsl, hF0, hS0, hc0⟩ := id hM
  have hnm := hF0.1
  have hnM := hF0.2.1
  rw [h2] at hF
  have hfM := fw_keep (by omega) hnx hF0 h2 hal hfw
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR20 (And.intro hR21 (And.intro hR22
    (And.intro hR23 (And.intro hR18 hsv)))))))
  rv_introT hR
  rv_symT hp stop [90] with [hL] using [hcp]
  · have h0 : fw = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hc]; rfl)
    exact h90 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, hc.symm, ⟨rfl, rfl, rfl⟩, hn30, hP, hM⟩,
      by rw [h0]; exact ⟨by simpa using BitVec.isLt _, fun k hk => absurd hk (by simp)⟩⟩
  all_goals
    have hnf : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    have hs : (regs .x12 <<< 3).toNat = 8 * (regs .x12).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    obtain ⟨hP1, hP2, hP3, hP4⟩ := hP.resolve_left (by omega)
    obtain ⟨hs1, hs2, hs3⟩ := hF.resolve_left hnf
    rw [inWindow_iff] at hs1
    unfold OffStack at hs2
  · rw [hs]; omega
  · rw [hs]; omega
  · intro _ b hb1 hb2
    unfold InRange at hb1 hb2
    rw [hs] at hb1 hb2
    omega
  · rw [hs]
    refine .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), by rw [inWindow_iff]; omega, ?_⟩
    unfold OffStack
    exact hs2.imp_right fun h => by rw [e112]; omega
  · have hM1 := memOk_call hlim hM hret1_14 hret1_15 hret1_19 fun b hb => .inl (by
      have := Runtime.VecHdrT.copyOut_in (P := R .x19) (by exact rfl) (by exact hs) hP3 hb
      have := hret1_14.1
      omega)
    have hn1 := hret1_14.1
    refine h90 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, hn30, .inr ⟨hP1, hP2, hP3, ?_⟩, hM1⟩, ?_⟩
    · simp only [Tactic.rf]
      omega
    · simp only [Tactic.rf]
      have hl : (fwW fw).length = (regs .x12).toNat := by simpa using hlen
      exact wordsAt_copy hP3 (hal.resolve_left (by omega)).1 (by rw [hl]; omega) hfM
        fun k hk => hret1_17 k (by rw [hs]; omega)

/-- The first loop's head with the framework's sizes and the first blocks' `log_rows` in the sizes' buffer. -/
def L1F (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (fw : List Nat) (bs : List BusBlock)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  L1 env m top ret regs k R M ∧ WordsAt M (R .x19) (fwW fw ++ (lrW bs).take ((regs .x14).toNat - 1 - k))

/-- The label 59 with every size in the sizes' buffer. -/
def Inv59F (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (fw : List Nat) (bs : List BusBlock)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Inv59 env m top ret regs R M ∧ WordsAt M (R .x19) (sizesW fw bs)

theorem lr_take (bs : List BusBlock) {j : Nat} (h : j < bs.length) :
    (lrW bs).take (j + 1) = (lrW bs).take j ++ [BitVec.ofNat 64 bs[j].logRows] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h)]
  simp

set_option rv_sym.heap true in
/-- **The first loop**, from its head: each block's `log_rows` pushed to the sizes, as words. -/
theorem loop1F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fw : List Nat} {bs : List BusBlock} (hlim : env.stackLimit.toNat + 112 ≤ top.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hE : Ent env m regs fw bs)
    (h118 : ∀ R M, Inv59F env m top ret regs fw bs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L1F env m top ret regs fw bs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (L1F env m top ret regs fw bs) fun k R M hIF ih => ?_
  obtain ⟨hI, hWs⟩ := hIF
  obtain ⟨hR2, hR8, hR9, hsv, h18, hn30, hk, hP1, hP2, hP3, hP4, hB1, hB8, hB2, h11, h10, h20, hM⟩ := hI
  obtain ⟨hlf, -, -, -, hlb, -, hlr⟩ := hE
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  obtain ⟨hsl, hF0, hS0, hc0⟩ := id hM
  have hnm := hF0.1
  have hnM := hF0.2.1
  have hst := fun v => heap_store (a := R .x10) (v := v) hlim hM (by omega) (by omega)
  have x8 : (R .x10 + 8#64).toNat = (R .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have x48 : (R .x20 + 48#64).toNat = (R .x20).toNat + 48 := toNat_add_ofNat (by omega)
  have hv : M.getMem (R .x20) = BitVec.ofNat 64 (bs[(regs .x14).toNat - 1 - k]'(by omega)).logRows := by
    rw [hF0.getMem_below_next hnx (by omega) id, ← hlr _ (by omega)]
    congr 1
    exact BitVec.eq_of_toNat_eq (by rw [h20, toNat_add_ofNat (by omega)]; omega)
  have hl : (fwW fw ++ (lrW bs).take ((regs .x14).toNat - 1 - k)).length =
      (regs .x12).toNat + ((regs .x14).toNat - 1 - k) := by simp [hlf]; omega
  have hW' := wordsAt_push (v := M.getMem (R .x20)) hWs (by rw [hl]; omega) (by rw [hl]; omega)
  rw [hv, List.append_assoc, ← lr_take bs (by omega)] at hW'
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 hsv))
  clear hsl hF0 hS0
  rv_introT hR
  rv_symT hp stop [108, 118] with [_hL]
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [x8]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, h18, hn30, by omega, hP1, hP2, hP3, ?_, hB1,
      hB8, hB2, h11, ?_, ?_, (hst _).1⟩, ?_⟩ <;> simp only [Tactic.rf]
    · rw [(hst _).2]; omega
    · rw [x8]; omega
    · rw [x48]; omega
    · rw [show (regs .x14).toNat - 1 - (k - 1) = (regs .x14).toNat - 1 - k + 1 by omega, hv]; exact hW'
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [x8] at this; omega
    refine h118 _ _ ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, h18, hn30, .inr ⟨hP1, hP2, hP3, ?_⟩, (hst _).1⟩, ?_⟩ <;>
      simp only [Tactic.rf]
    · rw [(hst _).2]; omega
    · rw [hv]
      rw [show (regs .x14).toNat - 1 - k + 1 = (lrW bs).length by simp [hlb]; omega, List.take_length] at hW'
      exact hW'

set_option rv_sym.heap true in
/-- **From the label 45**: the blocks' sizes pushed (`loop1F`), or none. -/
theorem at90F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fw : List Nat} {bs : List BusBlock} (hW : Windows env top m)
    (hB : BufT env m (regs .x14) (regs .x13) 48) (hE : Ent env m regs fw bs)
    (h118 : ∀ R M, Inv59F env m top ret regs fw bs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩)
    (hl1 : ∀ k R M, L1F env m top ret regs fw bs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv45F env m top ret regs fw R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hIF
  obtain ⟨hI, hWs⟩ := hIF
  obtain ⟨hR2, hR8, hR9, hR20, hR21, hR23, hR18, hsv, hn30, hP, hM⟩ := hI
  have hlb := hE.2.2.2.2.1
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  obtain ⟨hsl, hF0, hS0, hc0⟩ := id hM
  have hnm := hF0.1
  have hnM := hF0.2.1
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR20 (And.intro hR21 (And.intro hR23
    (And.intro hR18 hsv))))))
  rv_introT hR
  rv_symT hp stop [108, 118] with [_hL]
  · have h0 : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hlb, hc]; rfl)
    refine h118 _ _ ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_, hn30, hP, hM⟩, ?_⟩
    · simp only [Tactic.rf]
      rw [hc]; simp
    · simp only [Tactic.rf]; rw [h0]; show WordsAt M (R .x19) (fwW fw ++ lrW []); simpa using hWs
  · have hnb : (regs .x14).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hP1, hP2, hP3, hP4⟩ := hP.resolve_left (by omega)
    obtain ⟨hB1, hB2, hB8⟩ := hB.resolve_left hnb
    unfold Env.Live at hB2
    have e12 : (regs .x12 <<< 3).toNat = 8 * (regs .x12).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have e14 : (regs .x14 <<< 3).toNat = 8 * (regs .x14).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    refine hl1 ((regs .x14).toNat - 1) _ _ ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_, hn30, by omega, hP1, hP2, hP3, hP4,
      hB1, hB8, by omega, ?_, ?_, ?_, hM⟩, ?_⟩
    rotate_left 4
    · simp only [Tactic.rf]
      rw [show (regs .x14).toNat - 1 - ((regs .x14).toNat - 1) = 0 by omega, List.take_zero, List.append_nil]
      exact hWs
    all_goals simp only [Tactic.rf, BitVec.toNat_add, e12, e14, BitVec.toNat_ofNat]; omega

/-- The sizes as numbers. -/
abbrev sz (fw : List Nat) (bs : List BusBlock) : List Nat := fw ++ bs.map (·.logRows)

/-- The label 73 with the sizes, their offsets (the vector at `sp`) and the log (at `sp + 24`). -/
def Inv73F (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (fw : List Nat) (bs : List BusBlock)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Inv73 env m top ret regs R M ∧ WordsAt M (R .x19) (sizesW fw bs) ∧
    WordsAt M (M.getMem (top + 18446744073709551512#64)) (Model.stackOffsetsRust (sz fw bs)).1 ∧
    M.getMem (top + 18446744073709551528#64) = BitVec.ofNat 64 (Model.stackOffsetsRust (sz fw bs)).2

set_option rv_sym.heap true in
/-- **From the label 59**: the offsets (`stack_offsets`' functional contract), the count checked. -/
theorem at118F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needO needH : Nat} (hso : Multilinear.StackOffsetsW.SpecF env p L.stackOffsets.idx needO)
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fw : List Nat} {bs : List BusBlock} (hE : Ent env m regs fw bs)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hnO : env.stackLimit.toNat + 112 + needO ≤ top.toNat) (hnH : env.stackLimit.toNat + 112 + needH ≤ top.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h146 : ∀ R M, Inv73F env m top ret regs fw bs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv59F env m top ret regs fw bs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hIF
  obtain ⟨hI, hWs⟩ := hIF
  obtain ⟨hR2, hR8, hR9, hsv, h18, hn30, hP, hM⟩ := hI
  obtain ⟨hlf, -, -, hfb, hlb, hbb, -⟩ := hE
  have hns : List.map BitVec.toNat (sizesW fw bs) = sz fw bs := ns_sizesW hfb hbb
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  have e112 := Runtime.CloneT.toNat_add_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  obtain ⟨hsl, hF0, hS0, hc0⟩ := id hM
  have hnm := hF0.1
  have hnM := hF0.2.1
  have hbuf : BufT env M (R .x18) (R .x19) 8 := by
    rcases hP with h0 | ⟨h1, -, h3, h4⟩
    · exact .inl (by omega)
    · exact .inr ⟨h1, by unfold Env.Live; omega, h3⟩
  have hwl : (sizesW fw bs).length = (R .x18).toNat := by simp [hlf, hlb]; omega
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 hsv))
  rv_introT hR
  rv_symT hp stop [146] with [hL] using [hso (sizesW fw bs), hhe]
  all_goals
    have p8 : top + 18446744073709551504#64 + 8#64 = top + 18446744073709551512#64 := by rw [BitVec.add_assoc]; rfl
    have p16 : top + 18446744073709551504#64 + 16#64 = top + 18446744073709551520#64 := by
      rw [BitVec.add_assoc]; rfl
    have p24 : top + 18446744073709551504#64 + BitVec.ofNat 64 Spec.Multilinear.StackOffsets.logOffset =
        top + 18446744073709551528#64 := by rw [BitVec.add_assoc]; rfl
    have hl : m1.getMem (top + 18446744073709551520#64) = R .x18 := by rw [← hret1_22, vecLen_eq, p16]
    have hM1 := memOk_call hlim hM hret1_14 hret1_15 hret1_26 fun b hb => .inr (by
      change InRange (top + 18446744073709551504#64) 32 b at hb
      unfold InRange at hb; rw [e112] at hb; omega)
    have hn1 := hret1_14.1
    have hle := hret1_21
    rw [vecLen_eq, vecCap_eq, p16, hl] at hle
    have hb := hret1_19
    rw [rvCapAt_eq, rvPtrAt_eq, p8] at hb
    have hP' : (regs .x14).toNat + (regs .x12).toNat = 0 ∨ (0x10000000 ≤ (R .x19).toNat ∧ (R .x19).toNat % 8 = 0 ∧
        (R .x19).toNat + 8 * ((regs .x14).toNat + (regs .x12).toNat) ≤ (env.next m1).toNat ∧
        0x10000000 ≤ (m1.getMem (top + 18446744073709551512#64)).toNat ∧
        (m1.getMem (top + 18446744073709551512#64)).toNat % 8 = 0 ∧
        (m1.getMem (top + 18446744073709551512#64)).toNat + 8 * ((regs .x14).toNat + (regs .x12).toNat) ≤
          (env.next m1).toNat) := by
      rcases hP with h0 | ⟨h1, -, h3, h4⟩
      · exact .inl h0
      · rcases hb with hb | ⟨hb1, hb2, hb3⟩
        · exact .inl (by omega)
        · unfold Env.Live at hb2
          exact .inr ⟨h1, h3, by omega, hb1, hb3, by omega⟩
    have hWs1 : WordsAt m1 (R .x19) (sizesW fw bs) := by
      refine ⟨hWs.1, fun k hk => ?_⟩
      have h1 := hWs.1
      rw [hret1_14.getMem_below_next (by omega) ?_ fun hb => ?_]
      · exact hWs.2 k hk
      · rcases hP with h0 | ⟨-, -, -, h4⟩
        · omega
        · rw [toNat_add_ofNat (by omega)]; omega
      · change InRange (top + 18446744073709551504#64) 32 _ at hb
        unfold InRange at hb; rw [e112] at hb
        rcases hP with h0 | ⟨-, -, -, h4⟩
        · omega
        · rw [toNat_add_ofNat (by omega)] at hb; omega
    obtain ⟨ptr, cap, hV, -⟩ := hret1_24
    have hO : WordsAt m1 (m1.getMem (top + 18446744073709551512#64)) (Model.stackOffsetsRust (sz fw bs)).1 := by
      rw [← p8, ← vecPtr_eq, hV.ptr_eq, ← hns]; exact hV.elems
    have hlog : m1.getMem (top + 18446744073709551528#64) =
        BitVec.ofNat 64 (Model.stackOffsetsRust (sz fw bs)).2 := by rw [← p24, hret1_25, hns]
    clear hb hle hP keep1_1 keep1_2 hret1_14 hret1_16 hret1_17 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23 hret1_25
      hV
  · exact h146 _ _ ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, h18, hn30, hP', hM1⟩, hWs1, hO, hlog⟩
  · refine h146 _ _ ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_, hn30, hP', hM1⟩, hWs1, hO, hlog⟩
    simp only [Tactic.rf]
    rw [hl]; exact h18

end Rv64mc.Proof.Bus.BusLayoutW
