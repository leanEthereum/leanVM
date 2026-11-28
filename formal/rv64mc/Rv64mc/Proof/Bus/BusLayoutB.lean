/-
  Rv64mc.Proof.Bus.BusLayoutB

  `bus_layout` (150) never aborts where the heap at entry holds its budget (`SpecB`, `blBudget = 72 n + 106` for
  `n = nb + nf` sizes): the sizes' block (`8 n + 7`), `reserve`'s stated charge for them (`24 n + 71`), the
  offsets (`stack_offsets`, `8 n + 7`), the placements' block (`16 n + 7`) and the blocks' placements' block after
  the split (`16 nb + 7`). Each allocating callee is called under its second contract, so `handle_error` is reached
  on no path, and the split's check (`split_off`'s `at ≤ len`) holds by construction (`nf ≤ nb + nf`). The parts are
  `BusLayoutT`'s, each from a cut carrying `NB c`, `NEXT` within the charges `c` made before it (`at54B`, `at74B`,
  `loop1B`, `at90B`, `at118B`, `at146B`, `loop2B`, `at190B`); from the label 107 on nothing allocates and the
  total proof's `at214` and `fin` serve unchanged.

  ## Main definitions

  * `blBudget`, `PreB`, `SpecB`, `NB`, `c27`, `c37`, `c73`, `c95`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Bus.BusLayoutT
import Rv64mc.Proof.Multilinear.StackOffsetsB
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Bus.BusLayoutB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecBW reserveBudget)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Bus.BusLayoutT
open Rv64mc.Gen.Verifier.Bus.BusLayout (Link tmpl)

/-- The sizes' count `n = nb + nf`. -/
abbrev nOf (regs : Reg → Word) : Nat := (regs .x14).toNat + (regs .x12).toNat

/-- `bus_layout`'s budget. -/
def blBudget (regs : Reg → Word) (_m : MachineState) : Nat := 72 * nOf regs + 106

/-- The charges made before each cut: the sizes' block; its `reserve`; the offsets; the placements. -/
def c27 (regs : Reg → Word) : Nat := 8 * nOf regs + 7
def c37 (regs : Reg → Word) : Nat := 32 * nOf regs + 85
def c73 (regs : Reg → Word) : Nat := 40 * nOf regs + 92
def c95 (regs : Reg → Word) : Nat := 56 * nOf regs + 99

/-- `NEXT` within `c` bytes of the entry's. -/
def NB (env : Env) (m : MachineState) (c : Nat) (M : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next m).toNat + c

/-- The precondition with no abort: `PreT` and `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env blBudget regs m

/-- **`bus_layout` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (Spec.Whir.SretOut 56)

/-- `reserve`'s charge at `x10 = a`, `x11 = b`. -/
theorem rb_gen {regs : Reg → Word} {m : MachineState} {a b : Word} (h10 : regs .x10 = a) (h11 : regs .x11 = b) :
    reserveBudget 8 regs m = (2 * (vecCap m a).toNat + (vecLen m a).toNat + b.toNat + 8) * 8 + 7 := by
  unfold reserveBudget; rw [h10, h11]

/-- A word below `2^59` shifted right by `59` is `0`. -/
theorem shr59 {x : Word} (h : x.toNat < 2 ^ 59) : x >>> 59 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  exact Nat.div_eq_of_lt h

/-- The prologue's stores keep `NEXT`. -/
theorem saved_next {env : Env} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) : env.next (saved m top ret regs) = env.next m := by
  have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 112 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  simp only [saved]
  rw [Env.next_setMem_stack (by rw [g _ 80 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 72 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 64 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 56 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 48 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 40 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 32 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 24 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 16 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 8 rfl (by omega)]; omega)]

set_option rv_sym.heap true in
/-- **From the label 27**: the sizes' header built and `reserve`d. -/
theorem at54B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needR : Nat} (hre : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hnR : env.stackLimit.toNat + 112 + needR ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : Fits env blBudget regs m)
    (h74 : ∀ R M, Inv37 env m top ret regs R M → NB env m (c37 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv27 env m top ret regs R M → NB env m (c27 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hN
  obtain ⟨hR2, hR8, hR9, hR20, hR21, hR22, hR18, hR11, hsv, hn, hn30, hP, hM⟩ := hI
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hM.2.1.1
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 112 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e112 := g 18446744073709551504#64 112 rfl (by omega)
  have e104 := g 18446744073709551512#64 104 rfl (by omega)
  have e96 := g 18446744073709551520#64 96 rfl (by omega)
  rw [hR18] at hn hn30 hP
  have hP0 : (regs .x14 + regs .x12).toNat = 0 ∨ (0x10000000 ≤ (R .x10).toNat ∧ (R .x10).toNat % 8 = 0 ∧
      (R .x10).toNat + 8 * (regs .x14 + regs .x12).toNat ≤ (env.next M).toNat) :=
    hP.imp_right fun ⟨h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩
  obtain ⟨hV3, hlv3, hcap3, hptr3, hlen3, hM3, hN3⟩ :=
    hdr_ok (ret := ret) (regs := regs) hlim h16 hW hM (by omega) hP0
  simp only [hdr] at hV3 hlv3 hcap3 hptr3 hlen3 hM3 hN3
  clear hP0
  have hle3 := hV3.2.2
  obtain ⟨hsl3, hF3, hS3, hc3⟩ := hM3
  obtain ⟨-, hF0, -, hc0⟩ := hM
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR20 (And.intro hR21 (And.intro hR22
    (And.intro hR18 (And.intro hR11 hsv)))))))
  rv_introT hR
  rv_symT hp stop [74] with [hL] using [hre]
  · unfold Fits
    rw [rb_gen (a := top + 18446744073709551504#64) (b := regs .x14 + regs .x12)
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte])
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]), hcap3, hlen3, hN3]
    unfold NB c27 nOf at hN
    unfold Fits blBudget nOf at hfit
    simp only [BitVec.toNat_ofNat]
    omega
  have p8 : top + 18446744073709551504#64 + 8#64 = top + 18446744073709551512#64 := by rw [BitVec.add_assoc]; rfl
  have p16 : top + 18446744073709551504#64 + 16#64 = top + 18446744073709551520#64 := by rw [BitVec.add_assoc]; rfl
  obtain ⟨-, hp1⟩ := hret1_17 (by rw [hcap3, hlen3]; simp only [BitVec.toNat_ofNat]; omega)
  have p1 : m1.getMem (top + 18446744073709551512#64) = R .x10 := by rw [← p8, ← vecPtr_eq, hp1, hptr3]
  have l1 : m1.getMem (top + 18446744073709551520#64) = 0#64 := by rw [← p16, ← vecLen_eq, hret1_16, hlen3]
  have hM1 := memOk_call hlim ⟨hsl3, hF3, hS3, hc3⟩ hret1_14 hret1_15 hret1_27 fun b hb => by
    change b = rvCapAt (top + 18446744073709551504#64) ∨ b = rvPtrAt (top + 18446744073709551504#64) at hb
    rw [rvCapAt_eq, rvPtrAt_eq, p8] at hb
    right
    rcases hb with hb | hb <;> rw [hb] <;> omega
  have hn1 := hret1_14.1
  rw [hN3] at hn1
  have hN1 : NB env m (c37 regs) m1 := by
    have h26 := hret1_26
    rw [rb_gen (a := top + 18446744073709551504#64) (b := regs .x14 + regs .x12)
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte])
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]), hcap3, hlen3] at h26
    unfold NB c27 nOf at hN
    unfold NB c37 nOf
    simp only [BitVec.toNat_ofNat] at h26
    omega
  refine h74 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, l1, l1, ⟨rfl, rfl, rfl⟩, by omega, ?_, hM1⟩ hN1
  simp only [Tactic.rf]
  rw [p1]
  rcases hP with h0 | ⟨h1, h2, h3, h4⟩
  · exact .inl (by omega)
  · exact .inr ⟨h1, h2, h3, by omega⟩

set_option rv_sym.heap true in
/-- **From the label 37**: the framework's sizes copied into the sizes' buffer (`memcpy`). -/
theorem at74B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needM : Nat} (hcp : HoldsT env p L.memcpy.idx needM (CopyPreT false env)
      (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hnM : env.stackLimit.toNat + 112 + needM ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hF : WordsT env m (regs .x2) (regs .x11) (regs .x12))
    (h90 : ∀ R M, Inv45 env m top ret regs R M → NB env m (c37 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv37 env m top ret regs R M → NB env m (c37 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hN
  obtain ⟨hR2, hR8, hR9, hR20, hR21, hR22, hR23, hR18, hsv, hn30, hP, hM⟩ := hI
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
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR20 (And.intro hR21 (And.intro hR22
    (And.intro hR23 (And.intro hR18 hsv)))))))
  rv_introT hR
  rv_symT hp stop [90] with [hL] using [hcp]
  · exact h90 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, hc.symm, ⟨rfl, rfl, rfl⟩, hn30, hP, hM⟩ hN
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
  · have hM1 := memOk_call hlim hM hret1_14 hret1_15 hret1_20 fun b hb => .inl (by
      have := Runtime.VecHdrT.copyOut_in (P := R .x19) (by exact rfl) (by exact hs) hP3 hb
      have := hret1_14.1
      omega)
    have hn1 := hret1_14.1
    refine h90 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, hn30, .inr ⟨hP1, hP2, hP3, ?_⟩, hM1⟩
      (by unfold NB at hN ⊢; have := hret1_19; omega)
    simp only [Tactic.rf]
    omega

set_option rv_sym.heap true in
/-- **The first loop**, from its head: each block's `log_rows` pushed to the sizes. -/
theorem loop1B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0)
    (h118 : ∀ R M, Inv59 env m top ret regs R M → NB env m (c37 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (L1 env m top ret regs k R M ∧ NB env m (c37 regs) M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => L1 env m top ret regs k R M ∧ NB env m (c37 regs) M)
    fun k R M ⟨hI, hN⟩ ih => ?_
  obtain ⟨hR2, hR8, hR9, hsv, h18, hn30, hk, hP1, hP2, hP3, hP4, hB1, hB8, hB2, h11, h10, h20, hM⟩ := hI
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
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 hsv))
  clear hsl hF0 hS0
  rv_introT hR
  rv_symT hp stop [108, 118] with [_hL]
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [x8]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, h18, hn30, by omega, hP1, hP2, hP3, ?_, hB1, hB8,
      hB2, h11, ?_, ?_, (hst _).1⟩, by unfold NB at hN ⊢; rw [(hst _).2]; exact hN⟩ <;> simp only [Tactic.rf]
    · rw [(hst _).2]; omega
    · rw [x8]; omega
    · rw [x48]; omega
  · refine h118 _ _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, h18, hn30, .inr ⟨hP1, hP2, hP3, ?_⟩, (hst _).1⟩
      (by unfold NB at hN ⊢; rw [(hst _).2]; exact hN)
    simp only [Tactic.rf]
    rw [(hst _).2]; omega

set_option rv_sym.heap true in
/-- **From the label 45**: the blocks' sizes pushed (`loop1`), or none. -/
theorem at90B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hW : Windows env top m) (hB : BufT env m (regs .x14) (regs .x13) 48)
    (h118 : ∀ R M, Inv59 env m top ret regs R M → NB env m (c37 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩)
    (hl1 : ∀ k R M, (L1 env m top ret regs k R M ∧ NB env m (c37 regs) M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv45 env m top ret regs R M → NB env m (c37 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hN
  obtain ⟨hR2, hR8, hR9, hR20, hR21, hR23, hR18, hsv, hn30, hP, hM⟩ := hI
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
  · refine h118 _ _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_, hn30, hP, hM⟩ hN
    simp only [Tactic.rf]
    rw [hc]; simp
  · have hnb : (regs .x14).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hP1, hP2, hP3, hP4⟩ := hP.resolve_left (by omega)
    obtain ⟨hB1, hB2, hB8⟩ := hB.resolve_left hnb
    unfold Env.Live at hB2
    have e12 : (regs .x12 <<< 3).toNat = 8 * (regs .x12).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have e14 : (regs .x14 <<< 3).toNat = 8 * (regs .x14).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    refine hl1 ((regs .x14).toNat - 1) _ _ ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_, hn30, by omega, hP1, hP2, hP3, hP4,
      hB1, hB8, by omega, ?_, ?_, ?_, hM⟩, hN⟩ <;>
      simp only [Tactic.rf, BitVec.toNat_add, e12, e14, BitVec.toNat_ofNat] <;>
      omega

set_option rv_sym.heap true in
/-- **From the label 59**: the offsets (`stack_offsets`), the count checked. -/
theorem at118B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needO needH : Nat} (hso : HoldsT env p L.stackOffsets.idx needO (Multilinear.StackOffsetsB.PreB env)
      (fun regs m r' m' => ClonePostT env 8 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Multilinear.StackOffsetsB.soBudget regs m) (Spec.Whir.SretOut 32))
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
(hfit : Fits env blBudget regs m)
    (hnO : env.stackLimit.toNat + 112 + needO ≤ top.toNat) (hnH : env.stackLimit.toNat + 112 + needH ≤ top.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h146 : ∀ R M, Inv73 env m top ret regs R M → NB env m (c73 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv59 env m top ret regs R M → NB env m (c37 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hN
  obtain ⟨hR2, hR8, hR9, hsv, h18, hn30, hP, hM⟩ := hI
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
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 hsv))
  rv_introT hR
  rv_symT hp stop [146] with [hL] using [hso, hhe]
  · unfold Multilinear.StackOffsetsB.soBudget
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    unfold NB c37 nOf at hN
    unfold Fits blBudget nOf at hfit
    omega
  all_goals
    have p8 : top + 18446744073709551504#64 + 8#64 = top + 18446744073709551512#64 := by rw [BitVec.add_assoc]; rfl
    have p16 : top + 18446744073709551504#64 + 16#64 = top + 18446744073709551520#64 := by
      rw [BitVec.add_assoc]; rfl
    have hl : m1.getMem (top + 18446744073709551520#64) = R .x18 := by rw [← hret1_22, vecLen_eq, p16]
    have hM1 := memOk_call hlim hM hret1_14 hret1_15 hret1_25 fun b hb => .inr (by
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
    have hN1 : NB env m (c73 regs) m1 := by
      have h24 := hret1_24
      unfold Multilinear.StackOffsetsB.soBudget at h24
      simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at h24
      unfold NB c37 nOf at hN
      unfold NB c73 nOf
      omega
    clear hb hle hP keep1_1 keep1_2 hret1_14 hret1_16 hret1_17 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23
  · exact h146 _ _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, h18, hn30, hP', hM1⟩ hN1
  -- the offsets' capacity check: `n < 2^30`
  · intro _ _ _ _ _ _
    exact absurd (shr59 (by omega)) hc
  · refine h146 _ _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_, hn30, hP', hM1⟩ hN1
    simp only [Tactic.rf]
    rw [hl]; exact h18
  · intro _ _ _ _ _ _
    rw [hl] at hc
    exact absurd (shr59 (by omega)) hc

set_option rv_sym.heap true in
/-- **The second loop**, from its head: each placement `(size, offset)` written, then the split's check. -/
theorem loop2B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needS : Nat} (hass : Aborts env p L.assertFailed.idx needS)
    {Q : State rvIsa → Prop} {ret top P O : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hnS : env.stackLimit.toNat + 112 + needS ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h190 : ∀ R M, Inv95 env m top ret regs R M → NB env m (c95 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 190, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (L2 env m top ret regs P O k R M ∧ NB env m (c95 regs) M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 170, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => L2 env m top ret regs P O k R M ∧ NB env m (c95 regs) M)
    fun k R M ⟨hI, hN⟩ ih => ?_
  obtain ⟨hR2, hR8, hR9, hsv, h18, hn30, hk, hP1, hP8, hP2, hO1, hO8, hO2, hQ1, hQ2, hQ8, hQ3, h11, h10, h19, h23,
    hM⟩ := hI
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨hsl, hF0, hS0, hc0⟩ := id hM
  have hnm := hF0.1
  have hnM := hF0.2.1
  have x16 : (R .x10 + 16#64).toNat = (R .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have x8 : (R .x19 + 8#64).toNat = (R .x19).toNat + 8 := toNat_add_ofNat (by omega)
  have x8' : (R .x23 + 8#64).toNat = (R .x23).toNat + 8 := toNat_add_ofNat (by omega)
  have xm8 := Runtime.CloneT.toNat_add_neg (t := R .x10) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have hs1 := heap_store (a := R .x10 + 18446744073709551608#64) (v := M.getMem (R .x19)) hlim hM
    (by rw [xm8]; omega) (by rw [xm8]; omega)
  have hs2 := heap_store (a := R .x10) (v := M.getMem (R .x23)) hlim hs1.1 (by omega) (by rw [hs1.2]; omega)
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 hsv))
  clear hsl hF0
  rv_introT hR
  rv_symT hp stop [170, 190] with [hL] using [hass]
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [x16]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, h18, hn30, by omega, hP1, hP8, ?_, hO1, hO8, ?_,
      hQ1, hQ2, hQ8, ?_, h11, ?_, ?_, ?_, hs2.1⟩, by unfold NB at hN ⊢; rw [hs2.2, hs1.2]; exact hN⟩ <;>
      try simp only [Tactic.rf]
    · rw [hs2.2, hs1.2]; exact hP2
    · rw [hs2.2, hs1.2]; exact hO2
    · rw [hs2.2, hs1.2]; exact hQ3
    · rw [x16]; omega
    · rw [x8]; omega
    · rw [x8']; omega
  -- the split's check: `nf ≤ nb + nf`
  · intro _ _ _ _ _ _
    exact absurd (BitVec.lt_def.1 hc) (by omega)
  · have hk0 : k = 0 := by
      have := congrArg BitVec.toNat hc_1; rw [x16] at this; omega
    have hle := BitVec.le_def.1 hc
    refine h190 _ _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, h18, h18, hn30, hle, .inr ⟨hQ1, hQ2, hQ8, ?_⟩, hs2.1⟩
      (by unfold NB at hN ⊢; rw [hs2.2, hs1.2]; exact hN)
    simp only [Tactic.rf]
    rw [hs2.2, hs1.2]; exact hQ3

set_option rv_sym.heap true in
/-- **From the label 73**: the placements' block (`alloc`), then the second loop, or none. -/
theorem at146B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needA needH needS : Nat}
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) (hass : Aborts env p L.assertFailed.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hfit : Fits env blBudget regs m)
    (hnA : env.stackLimit.toNat + 112 + needA ≤ top.toNat) (hnH : env.stackLimit.toNat + 112 + needH ≤ top.toNat)
    (_hnS : env.stackLimit.toNat + 112 + needS ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h190 : ∀ R M, Inv95 env m top ret regs R M → NB env m (c95 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 190, ret, top⟩ :: rest, R, M⟩)
    (hl2 : ∀ P O k R M, (L2 env m top ret regs P O k R M ∧ NB env m (c95 regs) M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 170, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv73 env m top ret regs R M → NB env m (c73 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hN
  obtain ⟨hR2, hR8, hR9, hsv, h18, hn30, hP, hM⟩ := hI
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨hsl, hF0, hS0, hc0⟩ := id hM
  have hnm := hF0.1
  have hnM := hF0.2.1
  have hs4 : (R .x18 <<< 4).toNat = 16 * (R .x18).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 hsv))
  rv_introT hR
  rv_symT hp stop [170, 190] with [hL] using [hal, hhe, hass]
  · have hn0 : (regs .x14).toNat + (regs .x12).toNat = 0 := by rw [← h18, hc_1]; rfl
    refine h190 _ _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, h18, ?_, hn30, BitVec.le_def.1 hc, .inl hn0, hM⟩
      (by unfold NB c73 at hN; unfold NB c95; omega)
    simp only [Tactic.rf]
    rw [hn0]; rfl
  -- the split's check: `nf ≤ nb + nf`
  · intro _ _ _ _ _ _
    have := congrArg BitVec.toNat hc_1
    exact absurd (BitVec.lt_def.1 hc) (by simp only [BitVec.toNat_ofNat] at this; omega)
  -- `alloc`'s `Fits`: the placements' block
  · unfold allocBudget
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    rw [hs4]
    unfold NB c73 nOf at hN
    unfold Fits blBudget nOf at hfit
    omega
  -- `alloc`'s block is not null
  · intro _ _ _ _ _ _
    rw [hc] at hret2_16
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hret2_16
    omega
  · have hn0 : (R .x18).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    obtain ⟨hP1, hP8, hP2, hO1, hO8, hO2⟩ := hP.resolve_left (by omega)
    have hM2 := memOk_call hlim hM hret2_14 hret2_15 hret2_20 fun a h => h.elim
    have hN2 : NB env m (c95 regs) m2 := by
      have h19 := hret2_19
      unfold allocBudget at h19
      simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at h19
      rw [hs4] at h19
      unfold NB c73 nOf at hN
      unfold NB c95 nOf
      omega
    have hn2 := hret2_14.1
    have hE2 := hret2_14.2.1
    rw [hs4] at hret2_18
    have e8 : (r2 .x10 + 8#64).toNat = (r2 .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e8s : (r2 .x10 + 8#64 + R .x18 <<< 4).toNat = (r2 .x10).toNat + 8 + 16 * (R .x18).toNat := by
      rw [BitVec.toNat_add, e8, hs4]; omega
    refine hl2 (R .x19) (M.getMem (top + 18446744073709551512#64)) ((R .x18).toNat - 1) _ _
      ⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, h18, hn30, by omega, hP1, hP8, by omega, hO1, hO8, by omega, ?_, ?_, hret2_17,
        ?_, ?_, ?_, ?_, ?_, hM2⟩, hN2⟩ <;> simp only [Tactic.rf]
    · omega
    · omega
    · omega
    · rw [e8s]; omega
    · rw [e8]; omega
    · omega
    · omega

set_option rv_sym.heap true in
/-- **From the label 95**: the blocks' placements' block (`alloc`), or none. -/
theorem at190B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needA needH : Nat}
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hfit : Fits env blBudget regs m)
    (hnA : env.stackLimit.toNat + 112 + needA ≤ top.toNat) (hnH : env.stackLimit.toNat + 112 + needH ≤ top.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h214 : ∀ R M, Inv107 env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 214, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv95 env m top ret regs R M → NB env m (c95 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 190, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hN
  obtain ⟨hR2, hR8, hR9, hsv, h18, h21, hn30, hle, hQ, hM⟩ := hI
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨hsl, hF0, hS0, hc0⟩ := id hM
  have hnm := hF0.1
  have hnM := hF0.2.1
  have hsub : R .x18 - regs .x12 = regs .x14 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by omega))]; omega)
  have hs4 : (regs .x14 <<< 4).toNat = 16 * (regs .x14).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 hsv))
  rv_introT hR
  rv_symT hp stop [214] with [hL] using [hal, hhe]
  · rw [hsub, hs4]; omega
  -- `alloc`'s `Fits`: the blocks' placements' block
  · unfold allocBudget
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    rw [hsub, hs4]
    unfold NB c95 nOf at hN
    unfold Fits blBudget nOf at hfit
    omega
  -- `alloc`'s block is not null
  · intro _ _ _ _ _ _
    rw [hc] at hret1_16
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hret1_16
    omega
  · rw [hsub, hs4] at hret1_18
    have hM1 := memOk_call hlim hM hret1_14 hret1_15 hret1_20 fun a h => h.elim
    have hn1 := hret1_14.1
    refine h214 _ _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, hsub, hsub, ?_, h21, hn30, ?_, ?_, hret1_17, hM1⟩ <;>
      simp only [Tactic.rf]
    · rw [hsub, hs4]
    · exact hQ.imp_right fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, by omega⟩
    · rcases Nat.eq_zero_or_pos (regs .x14).toNat with h0 | h0
      · exact .inl h0
      · obtain ⟨h1, h2, h3, h4⟩ := hQ.resolve_left (by omega)
        exact .inr ⟨by omega, by omega, hret1_17, by omega⟩
  · have h0 : regs .x14 = 0#64 := by rw [← hsub, hc]; simp
    refine h214 _ _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, hsub, ?_, ?_, h21, hn30, hQ, .inl ?_, ?_, hM⟩ <;>
      try simp only [Tactic.rf]
    · rw [h0]
    · rw [hsub, hs4]
    · rw [h0]; rfl
    · rfl

set_option rv_sym.heap true in
/-- **`bus_layout` with no abort**, with 112 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH needR needM needO needS : Nat} (hnH : 112 + needH ≤ need) (hnA : 112 + needA ≤ need)
    (hnR : 112 + needR ≤ need) (hnM : 112 + needM ≤ need) (hcp : HoldsT env p L.memcpy.idx needM (CopyPreT false env)
      (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut)
    (hnS : 112 + needS ≤ need) (hass : Aborts env p L.assertFailed.idx needS)
    (hnO : 112 + needO ≤ need)
    (hso : HoldsT env p L.stackOffsets.idx needO (Multilinear.StackOffsetsB.PreB env)
      (fun regs m r' m' => ClonePostT env 8 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Multilinear.StackOffsetsB.soBudget regs m) (Spec.Whir.SretOut 32))
    (hhe : Aborts env p L.handleError.idx needH)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hre : ReserveSpecBW env 8 8 p L.reserve.idx needR) :
    SpecB env p i need := by
  rv_autoT hp stop [54] with [hL] using [hhe, hal]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
    have := hpre_14.nextAddr_ge
    have hW1 := hpre_14.heapEnd_le
    have hge := hpre_14.next_ge
    have htop := hpre_14.top_le
    have hM0 := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved] at hM0
    have hnf : (regs .x12).toNat * 8 < 2 ^ 32 := by
      rcases hpre_10 with h | ⟨h1, -, -⟩
      · omega
      · rw [inWindow_iff] at h1; omega
    have hnb : (regs .x14).toNat * 48 < 2 ^ 32 := by
      rcases hpre_11 with h | ⟨-, h2, -⟩
      · omega
      · unfold Env.Live at h2; omega
    have hn : (regs .x14 + regs .x12).toNat = (regs .x14).toNat + (regs .x12).toNat := by
      rw [BitVec.toNat_add]; omega
    have hsh : ((regs .x14 + regs .x12) <<< 3).toNat = 8 * (regs .x14 + regs .x12).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hpre : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, hpre_11⟩
    have hcpT : MemcpySpecT env p L.memcpy.idx needM :=
      Isa.TContract.mono hcp (fun _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq, _⟩, hc⟩ => ⟨⟨ha, hf, hs, hq⟩, hc⟩) fun _ _ _ _ _ _ _ h => h
    have h226 := fin hp hL hk hlim hpre_14 hpre_13 hpre_2 hpre
    have h214 := at214 hp hL hcpT (by omega) hpre_14 hpre_13 h226
    have h190 := at190B hp hL hal hhe hpre_12 (by omega) (by omega) hpre_14 hpre_13 h214
    have h146 := at146B hp hL hal hhe hass hpre_12 (by omega) (by omega) (by omega) hpre_14 hpre_13 h190
      fun P O k R M h => loop2B hp hL hass (by omega) hpre_14 hpre_13 h190 k R M h
    have h118 := at118B hp hL hso hhe hpre_12 (by omega) (by omega) hpre_14 hpre_13 h146
    have h90 := at90B hp hL hpre_14 hpre_11 h118 (loop1B hp hL hlim hpre_14 hpre_13 h118)
    have h74 := at74B hp hL hcp (by omega) hpre_14 hpre_13 hpre_2 hpre_10 h90
    have h54 := at54B hp hL hre (by omega) hpre_14 hpre_13 hpre_12 h74
  · have hN0 : env.next (saved m top ret regs) = env.next m := saved_next hlim
    simp only [saved] at hN0
    refine h54 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨rfl, rfl, rfl⟩, hn, ?_, .inl ?_, hM0⟩ ?_ <;>
      try simp only [Tactic.rf]
    · rw [hc]
    · omega
    · rw [hc]; rfl
    · unfold NB; rw [hN0]; omega
  · rw [hsh]; omega
  -- `alloc`'s `Fits`: the sizes' block
  · unfold allocBudget
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    rw [hsh, hn]
    unfold blBudget nOf at hpre_12
    omega
  · have hM1 := memOk_call hlim hM0 hret1_14 hret1_15 hret1_20 fun a h => h.elim
    rw [hsh] at hret1_18
    have hN1 : NB env m (c27 regs) m1 := by
      have h19 := hret1_19
      unfold allocBudget at h19
      simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at h19
      rw [hsh, hn] at h19
      unfold NB c27 nOf
      omega
    refine h54 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, hn, ?_, .inr ⟨?_, hret1_16, hret1_17, ?_⟩,
      hM1⟩ hN1 <;> simp only [Tactic.rf] <;> omega

/-- `PreB` at the heap end `hE = NEXT + blBudget`: the result's slot `Owned`, so `Placed`; the framework's sizes'
    `WordsT` only weakens at a lower end (`heapEnd ≤ q`); `BufT` reads `NEXT` only. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + blBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨ho, hw, ha, hwt, hb⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  have hlow := env.lowerHeap_heapEnd_le hE
  refine ⟨⟨ho, Multilinear.OwnSliceB.inWin_lower hw ho hlim hn hge, ha, ?_, hb⟩, ?_⟩
  · exact hwt.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.imp id fun h => Nat.le_trans hlow h⟩
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`bus_layout`'s heap use**: `NEXT` at most `blBudget` bytes higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + blBudget regs m)
      (Spec.Whir.SretOut 56) :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Bus.BusLayoutB

/-- info: 'Rv64mc.Proof.Bus.BusLayoutB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusLayoutB.total
