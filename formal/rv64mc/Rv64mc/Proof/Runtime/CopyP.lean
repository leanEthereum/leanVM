/-
  Rv64mc.Proof.Runtime.CopyP

  What the partial proofs of `compiler_builtins`' `memcpy`, `memmove` and `memset` take from the total ones
  (`CopyT.lean`, `MemsetT.lean`), with the windows left out: a partial run needs no access in a window, since one
  outside traps. The destination is apart from the static data and `NEXT` by `InWinP`, which a caller's object
  (`Env.Owned`) gives, in place of the total proofs' `InWin`; a loop is `SafeN.loop`, `Total.loop` for `SafeN`.

  ## Main definitions

  * `InWinP`

  ## Main results

  * `SafeN.loop`, `InWinP.of_owned`, `InWinP.apart`, `Kept.setByteP`, `Kept.setMemP`, `Inv.byteP`, `Inv.wordP`
-/

import Rv64mc.Proof.Runtime.CopyT

namespace Rv64mc.Proof.Runtime.CopyP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Tactic Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime.CopyT
open Rv64mc.Proof.Runtime.MemsetT (Kept)

/-- **A loop**, by strong induction on a measure `k` at its head: `Total.loop` for `SafeN`. -/
theorem SafeN.loop {I : Isa} {p : Lprog I.Op I.Reg} {Ex : Type} {c : Context I Ex} {G : State I → Prop} {n : Nat}
    {Q : State I → Prop} {fn pc : Nat} {rv top : BitVec 64} {rest : List Frame}
    (Inv : Nat → (I.Reg → BitVec 64) → I.M → Prop)
    (hbody : ∀ k regs m, Inv k regs m →
      (∀ k' regs' m', k' < k → Inv k' regs' m' → I.SafeN p c G n Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs', m'⟩) →
      I.SafeN p c G n Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩) :
    ∀ k regs m, Inv k regs m → I.SafeN p c G n Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ :=
  fun k => Nat.strongRecOn k fun k ih regs m h => hbody k regs m h fun k' regs' m' hk => ih k' hk regs' m'

variable {env : Env}

/-- The bytes `[a, a + n)` lie below the heap's end or at or above the stack's limit, without wrapping. -/
def InWinP (env : Env) (a : Word) (n : Nat) : Prop :=
  (a.toNat + n ≤ env.heapEnd.toNat ∨ env.stackLimit.toNat ≤ a.toNat) ∧ a.toNat + n < 2 ^ 64

/-- A caller's object is in `InWinP`. -/
theorem InWinP.of_owned {m : MachineState} {top a : Word} {n : Nat} (h : env.Owned m top a n)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) : InWinP env a n := by
  unfold Env.Owned at h; unfold InWinP; omega

/-- A caller's object is apart from the stack below its callee's stack top. -/
theorem offStack_of_owned {m : MachineState} {top a : Word} {n : Nat} (h : env.Owned m top a n)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) : OffStack env top a n := by
  have := env.layout
  unfold Env.Owned at h; unfold OffStack; omega

/-- A doubleword at most 7 bytes below `[a, a + n)` or in it is neither static data nor `NEXT`. -/
theorem InWinP.apart {a b : Word} {n : Nat} (h : InWinP env a n) (hb1 : a.toNat ≤ b.toNat + 7)
    (hb2 : b.toNat < a.toNat + n) :
    (b.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ b.toNat) ∧ b ≠ env.nextAddr := by
  have hl := env.layout
  unfold InWinP at h
  refine ⟨by omega, fun he => ?_⟩
  rw [he] at hb1 hb2
  omega

/-- A byte store into the destination keeps `Kept`. -/
theorem Kept.setByteP {top dst x : Word} {n : Nat} {m m' : MachineState} (h : Kept env top dst n m m')
    (hw : InWinP env dst n) (hx1 : dst.toNat ≤ x.toNat) (hx2 : x.toNat < dst.toNat + n) (c : BitVec 8) :
    Kept env top dst n m (m'.setByte x c) := by
  have ha := toNat_alignToDword x
  have ⟨hs, hn⟩ := hw.apart (b := alignToDword x) (by omega) (by omega)
  refine ⟨frame_byte_out h.1 ?_ hn, static_byte h.2.1 hs, h.2.2⟩
  unfold DwordsOf InRange
  rw [ha, toNat_alignToDword]
  omega

/-- An aligned doubleword store into the destination keeps `Kept`. -/
theorem Kept.setMemP {top dst x : Word} {n : Nat} {m m' : MachineState} (h : Kept env top dst n m m')
    (hw : InWinP env dst n) (hal : x.toNat % 8 = 0) (hx1 : dst.toNat ≤ x.toNat) (hx2 : x.toNat + 8 ≤ dst.toNat + n)
    (v : Word) : Kept env top dst n m (m'.setMem x v) := by
  have ⟨hs, hn⟩ := hw.apart (b := x) (by omega) (by omega)
  refine ⟨Tactic.frame_out h.1 ?_ hn, Tactic.static_store h.2.1 hs, h.2.2⟩
  unfold DwordsOf InRange
  rw [toNat_alignToDword]
  omega

/-- A byte store of the next byte keeps `Inv`, one byte further. -/
theorem Inv.byteP {top dst src x v : Word} {n j : Nat} {m M : MachineState} (h : Inv env top dst src n m M j)
    (hw : InWinP env dst n) (hx : x.toNat = dst.toNat + j) (hjn : j < n)
    (hv : extractByte v 0 = bat m (src.toNat + j)) : Inv env top dst src n m (storeMem .b1 M x v) (j + 1) := by
  have h1 : x.toNat % Width.b1.bytes = 0 := Nat.mod_one _
  have hdn : dst.toNat + n < 2 ^ 64 := hw.2
  refine ⟨Kept.setByteP h.1 hw (by omega) (by omega) _, fun k hk => ?_, fun b hb hn hs => ?_⟩
  · rw [bat_storeMem h1 (by omega)]
    by_cases hkj : k = j
    · rw [ite_eq_left (by show _ ∧ _ < _ + 1; omega), show dst.toNat + k - x.toNat = 0 by omega, hv, hkj]
    · rw [ite_eq_right (by show ¬ (_ ∧ _ < _ + 1); omega)]; exact h.2.1 k (by omega)
  · rw [bat_storeMem h1 hb, ite_eq_right (by show ¬ (_ ∧ _ < _ + 1); omega)]
    exact h.2.2 b hb (by omega) hs

/-- An aligned doubleword store of the next eight bytes keeps `Inv`, eight bytes further. -/
theorem Inv.wordP {top dst src x v : Word} {n j : Nat} {m M : MachineState} (h : Inv env top dst src n m M j)
    (hw : InWinP env dst n) (hx : x.toNat = dst.toNat + j) (hal : x.toNat % 8 = 0) (hjn : j + 8 ≤ n)
    (hv : ∀ t, t < 8 → extractByte v t = bat m (src.toNat + j + t)) :
    Inv env top dst src n m (storeMem .b8 M x v) (j + 8) := by
  have h1 : x.toNat % Width.b8.bytes = 0 := hal
  have hdn : dst.toNat + n < 2 ^ 64 := hw.2
  refine ⟨Kept.setMemP h.1 hw hal (by omega) (by omega) _, fun k hk => ?_, fun b hb hn hs => ?_⟩
  · rw [bat_storeMem h1 (by omega)]
    by_cases hkj : j ≤ k
    · rw [ite_eq_left (by show _ ∧ _ < _ + 8; omega), hv _ (by omega)]; congr 1; omega
    · rw [ite_eq_right (by show ¬ (_ ∧ _ < _ + 8); omega)]; exact h.2.1 k (by omega)
  · rw [bat_storeMem h1 hb, ite_eq_right (by show ¬ (_ ∧ _ < _ + 8); omega)]
    exact h.2.2 b hb (by omega) hs

end Rv64mc.Proof.Runtime.CopyP
