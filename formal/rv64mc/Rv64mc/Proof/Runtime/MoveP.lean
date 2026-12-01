/-
  Rv64mc.Proof.Runtime.MoveP

  `MoveT.lean` for the partial proof of `compiler_builtins`' `memmove` (`Memmove.lean`): the entry's facts without the
  windows (`FxP`, `FxFP`, `FxBP`: the destination in `CopyP.InWinP`, the source not wrapping), the invariants' store
  lemmas over them (`FInv.byteP`, `BInv.byteP`, ...) and the return against `Holds`' continuation (`ContP`,
  `ret_okP`). Declared in `MoveT`'s namespace, so that `MoveT`'s window-free definitions (`Regs`, `FInv`, `BInv`)
  and lemmas serve both proofs and dot notation finds these.

  ## Main definitions

  * `FxP`, `FxFP`, `FxBP`, `ContP`

  ## Main results

  * `FInv.byteP`, `FInv.wordP`, `FInv.slotP`, `BInv.byteP`, `BInv.wordP`, `BInv.slotP`, `FxFP.src`, `FxBP.src`,
    `ret_okP`
-/

import Rv64mc.Proof.Runtime.MoveT
import Rv64mc.Proof.Runtime.CopyP
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Runtime.MoveT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime.CopyT
open Rv64mc.Proof.Runtime.MemsetT (Kept)
open Rv64mc.Gen.CompilerBuiltins.Mem.Memmove (Link tmpl)

/-- What the entry gives every part of the body: `n` bytes, the stack slots (`Fx` without the windows). -/
structure FxP (env : Env) (top dst src : Word) (n : Nat) (m : MachineState) : Prop where
  room : env.stackLimit.toNat + 16 ≤ top.toNat
  al : top.toNat % 16 = 0
  dwin : CopyP.InWinP env dst n
  doff : OffStack env top dst n
  sn : src.toNat + n < 2 ^ 64
  soff : OffStack env top src n

/-- The forward copy's ranges: no destination byte is a source byte at or after it. -/
structure FxFP (env : Env) (top dst src : Word) (n : Nat) (m : MachineState)
    : Prop extends FxP env top dst src n m where
  disj : ∀ k k', k ≤ k' → k' < n → dst.toNat + k ≠ src.toNat + k'

/-- The backward copy's ranges: no destination byte is a source byte before it. -/
structure FxBP (env : Env) (top dst src : Word) (n : Nat) (m : MachineState)
    : Prop extends FxP env top dst src n m where
  disj : ∀ k k', k' < k → k < n → dst.toNat + k ≠ src.toNat + k'

variable {env : Env}

theorem FxP.dn {top dst src : Word} {n : Nat} {m : MachineState} (F : FxP env top dst src n m) :
    dst.toNat + n < 2 ^ 64 :=
  F.dwin.2

theorem FxP.dtop {top dst src : Word} {n : Nat} {m : MachineState} (F : FxP env top dst src n m) {x : Nat}
    (h1 : dst.toNat ≤ x) (h2 : x < dst.toNat + n) : x + 1 ≤ top.toNat - 8 ∨ top.toNat ≤ x := by
  have h := F.doff; have := F.room; unfold OffStack at h; omega

theorem FInv.byteP {top dst src x v s0 : Word} {n j : Nat} {m M : MachineState} (h : FInv env top dst src n s0 m M j)
    (F : FxP env top dst src n m) (hx : x.toNat = dst.toNat + j) (hjn : j < n)
    (hv : extractByte v 0 = bat m (src.toNat + j)) :
    FInv env top dst src n s0 m (Tactic.storeMem .b1 M x v) (j + 1) := by
  have := F.room; have := F.al
  refine ⟨CopyP.Inv.byteP h.1 F.dwin hx hjn hv, ?_⟩
  rw [getMem_saved (by omega) (by omega) (Nat.mod_one _) (F.dtop (x := x.toNat) (by omega) (by omega))]
  exact h.2

theorem FInv.wordP {top dst src x v s0 : Word} {n j : Nat} {m M : MachineState} (h : FInv env top dst src n s0 m M j)
    (F : FxP env top dst src n m) (hx : x.toNat = dst.toNat + j) (hal : x.toNat % 8 = 0) (hjn : j + 8 ≤ n)
    (hv : ∀ t, t < 8 → extractByte v t = bat m (src.toNat + j + t)) :
    FInv env top dst src n s0 m (Tactic.storeMem .b8 M x v) (j + 8) := by
  have := F.room; have := F.al; have := F.doff; unfold OffStack at this
  refine ⟨CopyP.Inv.wordP h.1 F.dwin hx hal hjn hv, ?_⟩
  rw [getMem_saved (w := .b8) (by omega) (by omega) hal (by show _ + 8 ≤ _ ∨ _; omega)]
  exact h.2

/-- A store into the scratch doubleword keeps `FInv`. -/
theorem FInv.slotP {top dst src x v s0 : Word} {n j : Nat} {w : Width} {m M : MachineState}
    (h : FInv env top dst src n s0 m M j) (F : FxP env top dst src n m) (hj : j ≤ n)
    (hx1 : top.toNat - 16 ≤ x.toNat) (hx2 : x.toNat + w.bytes ≤ top.toNat - 8) (hal : x.toNat % w.bytes = 0) :
    FInv env top dst src n s0 m (Tactic.storeMem w M x v) j := by
  have := F.room; have := F.al
  refine ⟨h.1.slot F.doff hj F.dn F.room (by omega) hx1 (by omega) hal, ?_⟩
  rw [getMem_saved (by omega) (by omega) hal (.inl hx2)]
  exact h.2

/-- A source byte at or after the copied ones reads as at entry while the forward copy runs. -/
theorem FxFP.src {top dst src s0 : Word} {n j a : Nat} {m M : MachineState} (F : FxFP env top dst src n m)
    (hI : FInv env top dst src n s0 m M j) (_hj : j ≤ n) (ha : src.toNat + j ≤ a) (hn : a < src.toNat + n) :
    bat M a = bat m a := by
  have hsw := F.sn
  have hs := F.soff
  unfold OffStack at hs
  have := hI.1.src (k := a - src.toNat) (by omega)
    (fun ⟨h1, h2⟩ => F.disj (a - dst.toNat) (a - src.toNat) (by omega) (by omega) (by omega)) (by omega)
  rwa [Nat.add_sub_cancel' (by omega : src.toNat ≤ a)] at this

theorem BInv.byteP {top dst src x v s0 : Word} {n j : Nat} {m M : MachineState}
    (h : BInv env top dst src n s0 m M (j + 1)) (F : FxP env top dst src n m) (hx : x.toNat = dst.toNat + j)
    (hjn : j < n) (hv : extractByte v 0 = bat m (src.toNat + j)) :
    BInv env top dst src n s0 m (Tactic.storeMem .b1 M x v) j := by
  have := F.room; have := F.al
  have h1 : x.toNat % Width.b1.bytes = 0 := Nat.mod_one _
  have hwb : Width.b1.bytes = 1 := rfl
  have hdn := F.dn
  refine ⟨⟨CopyP.Kept.setByteP h.1.1 F.dwin (by omega) (by omega) _, fun k hk1 hk => ?_, fun b hb hn hs => ?_⟩, ?_⟩
  · rw [bat_storeMem h1 (by omega)]
    by_cases hkj : k = j
    · rw [ite_eq_left (by omega), show dst.toNat + k - x.toNat = 0 by omega, hv, hkj]
    · rw [ite_eq_right (by omega)]; exact h.1.2.1 k (by omega) hk
  · rw [bat_storeMem h1 hb, ite_eq_right (by omega)]
    exact h.1.2.2 b hb (by omega) hs
  · rw [getMem_saved (by omega) (by omega) (Nat.mod_one _) (F.dtop (x := x.toNat) (by omega) (by omega))]
    exact h.2

theorem BInv.wordP {top dst src x v s0 : Word} {n j : Nat} {m M : MachineState}
    (h : BInv env top dst src n s0 m M (j + 8)) (F : FxP env top dst src n m) (hx : x.toNat = dst.toNat + j)
    (hal : x.toNat % 8 = 0) (hjn : j + 8 ≤ n) (hv : ∀ t, t < 8 → extractByte v t = bat m (src.toNat + j + t)) :
    BInv env top dst src n s0 m (Tactic.storeMem .b8 M x v) j := by
  have := F.room; have := F.al; have := F.doff; unfold OffStack at this
  have h1 : x.toNat % Width.b8.bytes = 0 := hal
  have hwb : Width.b8.bytes = 8 := rfl
  have hdn := F.dn
  refine ⟨⟨CopyP.Kept.setMemP h.1.1 F.dwin hal (by omega) (by omega) _, fun k hk1 hk => ?_, fun b hb hn hs => ?_⟩, ?_⟩
  · rw [bat_storeMem h1 (by omega)]
    by_cases hkj : k < j + 8
    · rw [ite_eq_left (by omega), hv _ (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega)]; exact h.1.2.1 k (by omega) hk
  · rw [bat_storeMem h1 hb, ite_eq_right (by omega)]
    exact h.1.2.2 b hb (by omega) hs
  · rw [getMem_saved (w := .b8) (by omega) (by omega) hal (by show _ + 8 ≤ _ ∨ _; omega)]
    exact h.2

/-- A store into the scratch doubleword keeps `BInv`. -/
theorem BInv.slotP {top dst src x v s0 : Word} {n j : Nat} {w : Width} {m M : MachineState}
    (h : BInv env top dst src n s0 m M j) (F : FxP env top dst src n m)
    (hx1 : top.toNat - 16 ≤ x.toNat) (hx2 : x.toNat + w.bytes ≤ top.toNat - 8) (hal : x.toNat % w.bytes = 0) :
    BInv env top dst src n s0 m (Tactic.storeMem w M x v) j := by
  have := F.room; have := F.al; have hdoff := F.doff; unfold OffStack at hdoff
  have htl := top.isLt
  refine ⟨⟨Kept.slot h.1.1 F.room hx1 (by omega) hal (by omega), fun k hk1 hk => ?_, fun b hb h1 h2 => ?_⟩, ?_⟩
  · rw [bat_storeMem hal (by have := F.dn; omega), ite_eq_right (by omega)]
    exact h.1.2.1 k hk1 hk
  · rw [bat_storeMem hal hb, ite_eq_right (by omega)]
    exact h.1.2.2 b hb h1 h2
  · rw [getMem_saved (by omega) (by omega) hal (.inl hx2)]
    exact h.2

/-- A source byte before the copied ones reads as at entry while the backward copy runs. -/
theorem FxBP.src {top dst src s0 : Word} {n j a : Nat} {m M : MachineState} (F : FxBP env top dst src n m)
    (hI : BInv env top dst src n s0 m M j) (hj : j ≤ n) (ha : src.toNat ≤ a) (hn : a < src.toNat + j) :
    bat M a = bat m a := by
  have hsw := F.sn
  have hs := F.soff
  unfold OffStack at hs
  exact hI.1.2.2 a (by omega)
    (fun ⟨h1, h2⟩ => F.disj (a - dst.toNat) (a - src.toNat) (by omega) (by omega) (by omega)) (by omega)

/-! ## The return -/

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {G : State rvIsa → Prop} {bud : Nat}
  {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- The continuation a part of the partial body is proved against: the partial contract's, at the return. -/
abbrev ContP (env : Env) (p : Lprog (Op Reg) Reg) (G : State rvIsa → Prop) (bud : Nat) (Q : State rvIsa → Prop)
    (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', Holds.post env (CopyPost env) CopyOut ret top regs m r' m' →
    rvIsa.SafeN p sp1Ctx G bud Q ⟨rest, r', m'⟩

/-- The return, with every byte copied: `s0` restored from its slot. -/
theorem ret_okP' (hp : p[i]? = some (tmpl L)) (hal : top.toNat % 16 = 0)
    (hk : ContP env p G bud Q ret top rest regs m) (hsp : regs .x2 = top)
    {r : Reg → Word} {M : MachineState} (hR : Regs ret top regs r)
    (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (regs .x12).toNat) :
    rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 450, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h1, hx2, ha, h10⟩ := hR
  have h8 : r .x2 + 8#64 = top + 0xfffffffffffffff8#64 := by
    rw [hx2, BitVec.add_assoc]; rfl
  have hx2' : r .x2 + 16#64 = top := by
    rw [hx2, BitVec.add_assoc, show (0xfffffffffffffff0#64 + 16#64 : Word) = 0#64 by decide, BitVec.add_zero]
  rv_sym hp with [h1, hx2]
  rw [h8, hI.2, hx2']
  refine hk _ _ ⟨?_, hI.1.1.1, hI.1.1.2.1, by simpa [updReg_apply] using h10, fun k hk' => ?_, fun b hb hs => ?_⟩
  · unfold AbiRegs at ha ⊢
    simp only [updReg_apply, reduceCtorEq, ↓reduceIte] at ha ⊢
    exact ⟨trivial, ha.2⟩
  · have := hI.1.2.1 k hk'
    simpa only [bat, ofNat_add_toNat] using this
  · have := hI.1.2.2 b.toNat b.isLt (by unfold InRange at hb; omega) (by unfold OffStack at hs; rw [hsp] at hs; omega)
    simpa only [bat, ofNat_toNat'] using this

/-- `ret_okP'` with the stack facts from `FxP`. -/
theorem ret_okP (hp : p[i]? = some (tmpl L)) (F : FxP env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : ContP env p G bud Q ret top rest regs m) (hsp : regs .x2 = top)
    {r : Reg → Word} {M : MachineState} (hR : Regs ret top regs r)
    (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (regs .x12).toNat) :
    rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 450, ret, top⟩ :: rest, r, M⟩ :=
  ret_okP' hp F.al hk hsp hR hI

end Rv64mc.Proof.Runtime.MoveT
