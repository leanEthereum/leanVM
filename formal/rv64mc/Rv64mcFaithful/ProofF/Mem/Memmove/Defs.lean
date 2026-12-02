/-
  Rv64mcFaithful.ProofF.Mem.Memmove.Defs

  What the parts of the proof that `compiler_builtins`' `memmove` of the faithful image meets `MemmoveGH`
  (`Mem/Defs.lean`) share. The template is the legacy one's with its blocks laid out in another order, so the
  invariants are the legacy proof's (`Proof/Runtime/MoveT.lean`) over `EnvH`: the entry's facts (`Fx`, the forward
  copy's `FxF` and the backward copy's `FxB`, which say which source bytes the copy still reads), the memory frame
  and the static data (`Kept`, over `MemmoveGH`'s write set `MW`), the bytes copied so far forward (`FInv`, the first
  `j`) and backward (`BInv`, those from `j` on), each with `s0` saved at `top - 8`, and the return (`ret_ok`). The
  Env-free lemmas on bytes, loads and stores are the legacy ones (`CopyT`, `MoveT`), imported.

  ## Main definitions

  * `MW`, `Kept`, `Fx`, `FxF`, `FxB`, `Inv`, `FInv`, `InvB`, `BInv`, `Cont`

  ## Main results

  * `Kept.setByte`, `Kept.setMem`, `Kept.slot`
  * `FInv.start`, `FInv.byte`, `FInv.word`, `FInv.slot`, `FxF.read`, `fslot_copy_from`
  * `BInv.byte`, `BInv.word`, `BInv.slot`, `FxB.read`, `bslot_copy_from`, `FInv.toB`, `BInv.toF`
  * `slot_store`, `slot_load`: the scratch doubleword's stores and loads stepped by hand
  * `ret_ok`, `ret_ok'`: the return, every byte copied
-/

import Rv64mcFaithful.ProofF.Mem.Defs
import Rv64mc.Proof.Runtime.MoveT
import Rv64mc.TacticH.SymTH
import Rv64mc.GenF.Tmpl.CompilerBuiltins.Mem.Memmove

namespace Rv64mc.ProofF.Mem.Memmove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.CopyT (bat bat_storeMem storeMem_eq_setMem ofNat_toNat' extractByte_load or_eq_add)
open Rv64mc.Proof.Runtime.MoveT (Regs getMem_saved toNat_top8 ofNat_add_toNat slot_copy16)
open Rv64mc.GenF.CompilerBuiltins.Mem.Memmove (Link tmpl)

/-- `MemmoveGH`'s write set: the callee's stack below `top` and the destination's doublewords. -/
abbrev MW (env : EnvH) (top dst : Word) (n : Nat) : Word → Prop :=
  StackW env top (fun a => dst.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < dst.toNat + n)

/-- **What the copy keeps**: every word outside `MW`, the static data and the code. -/
def Kept (env : EnvH) (top dst : Word) (n : Nat) (m M : MachineState) : Prop :=
  FrameW (MW env top dst n) m M ∧ env.Static M ∧ M.code = m.code

/-- **What the entry gives every part**: the windows, the stack, at least one byte, the destination's doublewords in
the heap or the caller's stack (`DstOk`), the source's in a window and apart from the callee's stack (`ReadOk`). -/
structure Fx (env : EnvH) (top dst src : Word) (n : Nat) (m : MachineState) : Prop where
  win : WindowsH env top m
  room : env.stackLimit.toNat + 16 ≤ top.toNat
  al : top.toNat % 16 = 0
  n0 : 0 < n
  dok : (top.toNat ≤ dst.toNat / 8 * 8 ∧ (dst.toNat + n + 7) / 8 * 8 ≤ 0xc0000000) ∨
    (env.alloc.bottom ≤ dst.toNat / 8 * 8 ∧ (dst.toNat + n + 7) / 8 * 8 ≤ env.alloc.top)
  swin : (0x10000000 ≤ src.toNat / 8 * 8 ∧ (src.toNat + n + 7) / 8 * 8 ≤ 0x78000000) ∨
    (0xa0000000 ≤ src.toNat / 8 * 8 ∧ (src.toNat + n + 7) / 8 * 8 ≤ 0xc0000000)
  soff : (src.toNat + n + 7) / 8 * 8 ≤ env.stackLimit.toNat ∨ top.toNat ≤ src.toNat / 8 * 8

/-- The forward copy's ranges: no destination byte is a source byte at or after it. -/
structure FxF (env : EnvH) (top dst src : Word) (n : Nat) (m : MachineState) : Prop extends
    Fx env top dst src n m where
  disj : ∀ k k', k ≤ k' → k' < n → dst.toNat + k ≠ src.toNat + k'

/-- The backward copy's ranges: no destination byte is a source byte before it. -/
structure FxB (env : EnvH) (top dst src : Word) (n : Nat) (m : MachineState) : Prop extends
    Fx env top dst src n m where
  disj : ∀ k k', k' < k → k < n → dst.toNat + k ≠ src.toNat + k'

set_option hygiene false in
/-- The entry's windows (`hsw` the source's bytes, `hdw` the destination's, `hW`), the stack (`hroom`, `hal`) and the
code map (`hcode`) as hypotheses, for the executor's side goals. -/
scoped macro "fx_facts " F:term:max hI:term:max : tactic => `(tactic| (
  have hsw := ($F).sbytes; have hdw := ($F).dwin; have hW := ($F).win
  have hroom := ($F).room; have hal := ($F).al; have hcode := ($hI).1.1.2.2))

variable {env : EnvH}

namespace Fx

variable {top dst src : Word} {n : Nat} {m : MachineState}

/-- The destination's doublewords in a window, apart from the static data and the callee's stack, as numbers. -/
theorem dnums (F : Fx env top dst src n m) :
    ((0x10000000 ≤ dst.toNat / 8 * 8 ∧ (dst.toNat + n + 7) / 8 * 8 ≤ 0x78000000) ∨
      (0xa0000000 ≤ dst.toNat / 8 * 8 ∧ (dst.toNat + n + 7) / 8 * 8 ≤ 0xc0000000)) ∧
    ((dst.toNat + n + 7) / 8 * 8 ≤ env.staticLo.toNat ∨ env.staticHi.toNat ≤ dst.toNat / 8 * 8) ∧
    ((dst.toNat + n + 7) / 8 * 8 ≤ env.stackLimit.toNat ∨ top.toNat ≤ dst.toNat / 8 * 8) := by
  have hw := F.win.winFacts
  unfold WinFacts at hw
  have := F.dok
  have := F.room
  omega

/-- The destination's bytes in a window. -/
theorem dwin (F : Fx env top dst src n m) :
    (0x10000000 ≤ dst.toNat ∧ dst.toNat + n ≤ 0x78000000) ∨
      (0xa0000000 ≤ dst.toNat ∧ dst.toNat + n ≤ 0xc0000000) := by
  have := F.dnums.1; omega

/-- The source's bytes in a window. -/
theorem sbytes (F : Fx env top dst src n m) :
    (0x10000000 ≤ src.toNat ∧ src.toNat + n ≤ 0x78000000) ∨
      (0xa0000000 ≤ src.toNat ∧ src.toNat + n ≤ 0xc0000000) := by
  have := F.swin; omega

theorem dn (F : Fx env top dst src n m) : dst.toNat + n < 2 ^ 64 := by
  have := F.dnums; omega

theorem sn (F : Fx env top dst src n m) : src.toNat + n < 2 ^ 64 := by
  have := F.swin; omega

end Fx

/-! ## What the copy keeps -/

namespace Kept

variable {top dst src x : Word} {n : Nat} {m M : MachineState}

/-- A byte store into the destination keeps `Kept`. -/
theorem setByte (h : Kept env top dst n m M) (F : Fx env top dst src n m) (hx1 : dst.toNat ≤ x.toNat)
    (hx2 : x.toNat < dst.toNat + n) (c : BitVec 8) : Kept env top dst n m (M.setByte x c) := by
  have ha := toNat_alignToDword x
  have := F.dnums
  exact ⟨h.1.setMem (.inr ⟨by omega, by omega⟩), EnvH.static_setByte h.2.1 (by omega),
    by rw [MachineState.code_setByte, h.2.2]⟩

/-- An aligned doubleword store into the destination keeps `Kept`. -/
theorem setMem (h : Kept env top dst n m M) (F : Fx env top dst src n m) (hal : x.toNat % 8 = 0)
    (hx1 : dst.toNat ≤ x.toNat) (hx2 : x.toNat + 8 ≤ dst.toNat + n) (v : Word) :
    Kept env top dst n m (M.setMem x v) := by
  have := F.dnums
  exact ⟨h.1.setMem (.inr ⟨by omega, by omega⟩), EnvH.static_setMem h.2.1 (by omega),
    by rw [MachineState.code_setMem, h.2.2]⟩

/-- A store aligned for its width into the callee's stack keeps `Kept`. -/
theorem slot {w : Width} {v : Word} (h : Kept env top dst n m M) (hroom : env.stackLimit.toNat + 16 ≤ top.toNat)
    (htop : top.toNat % 16 = 0) (hx1 : top.toNat - 16 ≤ x.toNat) (hx2 : x.toNat < top.toNat)
    (hal : x.toNat % w.bytes = 0) : Kept env top dst n m (Tactic.storeMem w M x v) := by
  obtain ⟨v', hv⟩ := storeMem_eq_setMem w M v hal
  rw [hv]
  have ha := toNat_alignToDword x
  exact ⟨h.1.setMem (.inl ⟨by omega, by omega⟩), EnvH.static_setMem_stack h.2.1 (by omega),
    by rw [MachineState.code_setMem, h.2.2]⟩

end Kept

/-! ## The forward copy -/

/-- **The copy so far**: `j` bytes of `[src, src + n)` copied to `[dst, dst + n)`, every byte outside the copied
ones and apart from the stack below `top` kept, and `Kept`. -/
def Inv (env : EnvH) (top dst src : Word) (n : Nat) (m M : MachineState) (j : Nat) : Prop :=
  Kept env top dst n m M ∧ (∀ k, k < j → bat M (dst.toNat + k) = bat m (src.toNat + k)) ∧
    ∀ b, b < 2 ^ 64 → ¬ (dst.toNat ≤ b ∧ b < dst.toNat + j) →
      (b < env.stackLimit.toNat ∨ top.toNat ≤ b) →
      bat M b = bat m b

/-- `Inv`, `s0` saved at `top - 8`. -/
def FInv (env : EnvH) (top dst src : Word) (n : Nat) (s0 : Word) (m M : MachineState) (j : Nat) : Prop :=
  Inv env top dst src n m M j ∧ M.getMem (top + 0xfffffffffffffff8#64) = s0

variable {top dst src x v s0 : Word} {n j a : Nat} {m M : MachineState}

/-- A destination byte is not in the callee's stack, nor in its saved doubleword. -/
theorem Fx.dtop (F : Fx env top dst src n m) {a : Nat} (h1 : dst.toNat ≤ a) (h2 : a < dst.toNat + n) :
    a + 1 ≤ top.toNat - 8 ∨ top.toNat ≤ a := by
  have := F.dnums; have := F.room; omega

/-- **The start**: nothing copied, `s0` saved at `top - 8`. -/
theorem FInv.start (hroom : env.stackLimit.toNat + 16 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hst : env.Static m) :
    FInv env top dst src n s0 m (Tactic.storeMem .b8 m (top + 0xfffffffffffffff8#64) s0) 0 := by
  have h8 := toNat_top8 (top := top) (by omega)
  have hb8 : Width.b8.bytes = 8 := rfl
  have htl := top.isLt
  refine ⟨⟨Kept.slot ⟨FrameW.refl _ _, hst, rfl⟩ hroom hal (by omega) (by omega) (by rw [h8, hb8]; omega),
    fun _ h => absurd h (Nat.not_lt_zero _), fun b hb _ hs => ?_⟩, ?_⟩
  · rw [bat_storeMem (by rw [h8, hb8]; omega) hb, ite_eq_right (by rw [h8, hb8]; omega)]
  · exact MachineState.getMem_setMem_eq

theorem FInv.byte (h : FInv env top dst src n s0 m M j) (F : Fx env top dst src n m) (hx : x.toNat = dst.toNat + j)
    (hjn : j < n) (hv : extractByte v 0 = bat m (src.toNat + j)) :
    FInv env top dst src n s0 m (Tactic.storeMem .b1 M x v) (j + 1) := by
  have := F.room; have := F.al
  have h1 : x.toNat % Width.b1.bytes = 0 := Nat.mod_one _
  have hwb : Width.b1.bytes = 1 := rfl
  have hdn := F.dn
  refine ⟨⟨h.1.1.setByte F (by omega) (by omega) _, fun k hk => ?_, fun b hb hn hs => ?_⟩, ?_⟩
  · rw [bat_storeMem h1 (by omega)]
    by_cases hkj : k = j
    · rw [ite_eq_left (by omega), show dst.toNat + k - x.toNat = 0 by omega, hv, hkj]
    · rw [ite_eq_right (by omega)]; exact h.1.2.1 k (by omega)
  · rw [bat_storeMem h1 hb, ite_eq_right (by omega)]
    exact h.1.2.2 b hb (by omega) hs
  · rw [getMem_saved (by omega) (by omega) (Nat.mod_one _) (F.dtop (a := x.toNat) (by omega) (by omega))]
    exact h.2

theorem FInv.word (h : FInv env top dst src n s0 m M j) (F : Fx env top dst src n m) (hx : x.toNat = dst.toNat + j)
    (hal : x.toNat % 8 = 0) (hjn : j + 8 ≤ n) (hv : ∀ t, t < 8 → extractByte v t = bat m (src.toNat + j + t)) :
    FInv env top dst src n s0 m (Tactic.storeMem .b8 M x v) (j + 8) := by
  have := F.room; have := F.al; have := F.dnums
  have h1 : x.toNat % Width.b8.bytes = 0 := hal
  have hdn := F.dn
  refine ⟨⟨h.1.1.setMem F hal (by omega) (by omega) _, fun k hk => ?_, fun b hb hn hs => ?_⟩, ?_⟩
  · rw [bat_storeMem h1 (by omega)]
    by_cases hkj : j ≤ k
    · rw [ite_eq_left (by show _ ∧ _ < _ + 8; omega), hv _ (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega)]; exact h.1.2.1 k (by omega)
  · rw [bat_storeMem h1 hb, ite_eq_right (by show ¬ (_ ∧ _ < _ + 8); omega)]
    exact h.1.2.2 b hb (by omega) hs
  · rw [getMem_saved (w := .b8) (by omega) (by omega) hal (by show _ + 8 ≤ _ ∨ _; omega)]
    exact h.2

/-- A store into the scratch doubleword at `top - 16` keeps `FInv`. -/
theorem FInv.slot {w : Width} (h : FInv env top dst src n s0 m M j) (F : Fx env top dst src n m) (hj : j ≤ n)
    (hx1 : top.toNat - 16 ≤ x.toNat) (hx2 : x.toNat + w.bytes ≤ top.toNat - 8) (hal : x.toNat % w.bytes = 0) :
    FInv env top dst src n s0 m (Tactic.storeMem w M x v) j := by
  have := F.room; have := F.al; have := F.dnums
  have hw : 0 < w.bytes := by cases w <;> decide
  refine ⟨⟨h.1.1.slot F.room F.al hx1 (by omega) hal, fun k hk => ?_, fun b hb h1 h2 => ?_⟩, ?_⟩
  · rw [bat_storeMem hal (by have := F.dn; omega), ite_eq_right (by omega)]
    exact h.1.2.1 k hk
  · rw [bat_storeMem hal hb, ite_eq_right (by omega)]
    exact h.1.2.2 b hb h1 h2
  · rw [getMem_saved (by omega) (by omega) hal (.inl hx2)]
    exact h.2

/-- A source byte at or after the copied ones reads as at entry while the forward copy runs. -/
theorem FxF.read (F : FxF env top dst src n m) (hI : FInv env top dst src n s0 m M j)
    (ha : src.toNat + j ≤ a) (hn : a < src.toNat + n) : bat M a = bat m a := by
  have := F.swin
  have := F.soff
  exact hI.1.2.2 a (by omega)
    (fun ⟨h1, h2⟩ => F.disj (a - dst.toNat) (a - src.toNat) (by omega) (by omega) (by omega)) (by omega)

/-- **A narrow copy into the scratch doubleword**, forward: `w` bytes of the source at `i` into byte `i` of the
doubleword at `top - 16`, bytes `lo` to `i` already copied, keeps `FInv` and copies bytes `lo` to `i + w`. -/
theorem fslot_copy_from {X : Word} {lo i B : Nat} {w : Width} (hI : FInv env top dst src n s0 m M j)
    (F : Fx env top dst src n m) (hj : j ≤ n)
    (hS : ∀ t, lo ≤ t → t < i → bat M (top.toNat - 16 + t) = bat m (B + t))
    (hX : X.toNat = top.toNat - 16 + i) (hal : X.toNat % w.bytes = 0) (hiw : i + w.bytes ≤ 8)
    (hv : ∀ u, u < w.bytes → extractByte v u = bat m (B + i + u)) :
    FInv env top dst src n s0 m (Tactic.storeMem w M X v) j ∧
      ∀ t, lo ≤ t → t < i + w.bytes → bat (Tactic.storeMem w M X v) (top.toNat - 16 + t) = bat m (B + t) :=
  have := F.room
  slot_copy16 (P := fun M' => FInv env top dst src n s0 m M' j) (fun _ h => h.slot F hj (by omega) (by omega) hal)
    hI (by omega) hS hX hal hiw hv

/-- `fslot_copy_from` from the slot's first byte. -/
theorem fslot_copy {X : Word} {i B : Nat} {w : Width} (hI : FInv env top dst src n s0 m M j)
    (F : Fx env top dst src n m) (hj : j ≤ n) (hS : ∀ t, t < i → bat M (top.toNat - 16 + t) = bat m (B + t))
    (hX : X.toNat = top.toNat - 16 + i) (hal : X.toNat % w.bytes = 0) (hiw : i + w.bytes ≤ 8)
    (hv : ∀ u, u < w.bytes → extractByte v u = bat m (B + i + u)) :
    FInv env top dst src n s0 m (Tactic.storeMem w M X v) j ∧
      ∀ t, t < i + w.bytes → bat (Tactic.storeMem w M X v) (top.toNat - 16 + t) = bat m (B + t) :=
  let ⟨h1, h2⟩ := fslot_copy_from (lo := 0) hI F hj (fun t _ => hS t) hX hal hiw hv
  ⟨h1, fun t => h2 t (Nat.zero_le t)⟩

/-! ## The backward copy -/

/-- **The backward copy so far**: the bytes from `j` on of `[src, src + n)` copied to `[dst, dst + n)`, every byte
outside the copied ones and apart from the stack below `top` kept, and `Kept`. -/
def InvB (env : EnvH) (top dst src : Word) (n : Nat) (m M : MachineState) (j : Nat) : Prop :=
  Kept env top dst n m M ∧ (∀ k, j ≤ k → k < n → bat M (dst.toNat + k) = bat m (src.toNat + k)) ∧
    ∀ b, b < 2 ^ 64 → ¬ (dst.toNat + j ≤ b ∧ b < dst.toNat + n) →
      (b < env.stackLimit.toNat ∨ top.toNat ≤ b) →
      bat M b = bat m b

/-- `InvB`, `s0` saved at `top - 8`. -/
def BInv (env : EnvH) (top dst src : Word) (n : Nat) (s0 : Word) (m M : MachineState) (j : Nat) : Prop :=
  InvB env top dst src n m M j ∧ M.getMem (top + 0xfffffffffffffff8#64) = s0

/-- Nothing copied, forward or backward. -/
theorem FInv.toB (h : FInv env top dst src n s0 m M 0) : BInv env top dst src n s0 m M n :=
  ⟨⟨h.1.1, fun _ h1 h2 => absurd h2 (by omega), fun b hb _ hs => h.1.2.2 b hb (by omega) hs⟩, h.2⟩

/-- Everything copied, backward or forward. -/
theorem BInv.toF (h : BInv env top dst src n s0 m M 0) : FInv env top dst src n s0 m M n :=
  ⟨⟨h.1.1, fun k hk => by simpa using h.1.2.1 k (Nat.zero_le _) hk,
    fun b hb hn hs => h.1.2.2 b hb (by simpa using hn) hs⟩, h.2⟩

theorem BInv.byte (h : BInv env top dst src n s0 m M (j + 1)) (F : Fx env top dst src n m)
    (hx : x.toNat = dst.toNat + j) (hjn : j < n) (hv : extractByte v 0 = bat m (src.toNat + j)) :
    BInv env top dst src n s0 m (Tactic.storeMem .b1 M x v) j := by
  have := F.room; have := F.al
  have h1 : x.toNat % Width.b1.bytes = 0 := Nat.mod_one _
  have hwb : Width.b1.bytes = 1 := rfl
  have hdn := F.dn
  refine ⟨⟨h.1.1.setByte F (by omega) (by omega) _, fun k hk1 hk => ?_, fun b hb hn hs => ?_⟩, ?_⟩
  · rw [bat_storeMem h1 (by omega)]
    by_cases hkj : k = j
    · rw [ite_eq_left (by omega), show dst.toNat + k - x.toNat = 0 by omega, hv, hkj]
    · rw [ite_eq_right (by omega)]; exact h.1.2.1 k (by omega) hk
  · rw [bat_storeMem h1 hb, ite_eq_right (by omega)]
    exact h.1.2.2 b hb (by omega) hs
  · rw [getMem_saved (by omega) (by omega) (Nat.mod_one _) (F.dtop (a := x.toNat) (by omega) (by omega))]
    exact h.2

theorem BInv.word (h : BInv env top dst src n s0 m M (j + 8)) (F : Fx env top dst src n m)
    (hx : x.toNat = dst.toNat + j) (hal : x.toNat % 8 = 0) (hjn : j + 8 ≤ n)
    (hv : ∀ t, t < 8 → extractByte v t = bat m (src.toNat + j + t)) :
    BInv env top dst src n s0 m (Tactic.storeMem .b8 M x v) j := by
  have := F.room; have := F.al; have := F.dnums
  have h1 : x.toNat % Width.b8.bytes = 0 := hal
  have hdn := F.dn
  refine ⟨⟨h.1.1.setMem F hal (by omega) (by omega) _, fun k hk1 hk => ?_, fun b hb hn hs => ?_⟩, ?_⟩
  · rw [bat_storeMem h1 (by omega)]
    by_cases hkj : k < j + 8
    · rw [ite_eq_left (by show _ ∧ _ < _ + 8; omega), hv _ (by omega)]; congr 1; omega
    · rw [ite_eq_right (by show ¬ (_ ∧ _ < _ + 8); omega)]; exact h.1.2.1 k (by omega) hk
  · rw [bat_storeMem h1 hb, ite_eq_right (by show ¬ (_ ∧ _ < _ + 8); omega)]
    exact h.1.2.2 b hb (by omega) hs
  · rw [getMem_saved (w := .b8) (by omega) (by omega) hal (by show _ + 8 ≤ _ ∨ _; omega)]
    exact h.2

/-- A store into the scratch doubleword at `top - 16` keeps `BInv`. -/
theorem BInv.slot {w : Width} (h : BInv env top dst src n s0 m M j) (F : Fx env top dst src n m)
    (hx1 : top.toNat - 16 ≤ x.toNat) (hx2 : x.toNat + w.bytes ≤ top.toNat - 8) (hal : x.toNat % w.bytes = 0) :
    BInv env top dst src n s0 m (Tactic.storeMem w M x v) j := by
  have := F.room; have := F.al; have := F.dnums
  have hw : 0 < w.bytes := by cases w <;> decide
  refine ⟨⟨h.1.1.slot F.room F.al hx1 (by omega) hal, fun k hk1 hk => ?_, fun b hb h1 h2 => ?_⟩, ?_⟩
  · rw [bat_storeMem hal (by have := F.dn; omega), ite_eq_right (by omega)]
    exact h.1.2.1 k hk1 hk
  · rw [bat_storeMem hal hb, ite_eq_right (by omega)]
    exact h.1.2.2 b hb h1 h2
  · rw [getMem_saved (by omega) (by omega) hal (.inl hx2)]
    exact h.2

/-- A source byte before the copied ones reads as at entry while the backward copy runs. -/
theorem FxB.read (F : FxB env top dst src n m) (hI : BInv env top dst src n s0 m M j) (hj : j ≤ n)
    (ha : src.toNat ≤ a) (hn : a < src.toNat + j) : bat M a = bat m a := by
  have := F.swin
  have := F.soff
  exact hI.1.2.2 a (by omega)
    (fun ⟨h1, h2⟩ => F.disj (a - dst.toNat) (a - src.toNat) (by omega) (by omega) (by omega)) (by omega)

/-- **A narrow copy into the scratch doubleword**, backward: as `fslot_copy_from`, keeping `BInv`. -/
theorem bslot_copy_from {X : Word} {lo i B : Nat} {w : Width} (hI : BInv env top dst src n s0 m M j)
    (F : Fx env top dst src n m) (hS : ∀ t, lo ≤ t → t < i → bat M (top.toNat - 16 + t) = bat m (B + t))
    (hX : X.toNat = top.toNat - 16 + i) (hal : X.toNat % w.bytes = 0) (hiw : i + w.bytes ≤ 8)
    (hv : ∀ u, u < w.bytes → extractByte v u = bat m (B + i + u)) :
    BInv env top dst src n s0 m (Tactic.storeMem w M X v) j ∧
      ∀ t, lo ≤ t → t < i + w.bytes → bat (Tactic.storeMem w M X v) (top.toNat - 16 + t) = bat m (B + t) :=
  have := F.room
  slot_copy16 (P := fun M' => BInv env top dst src n s0 m M' j) (fun _ h => h.slot F (by omega) (by omega) hal)
    hI (by omega) hS hX hal hiw hv

/-- A sign extension from 32 bits keeps a number below `2^31`. -/
theorem toNat_sext4_small {x : Word} (h : x.toNat < 2 ^ 31) : ((UnOp.sext .b4).eval x).toNat = x.toNat := by
  have hm : (x.setWidth 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_setWidth]; omega
  simp only [UnOp.eval, Width.bits]
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

/-- `addiw` of a small number. -/
theorem toNat_sext4_add {x : Word} {c k : Nat} (hx : x.toNat = c) (hc : c + k < 2 ^ 31) :
    ((UnOp.sext .b4).eval (x + BitVec.ofNat 64 k)).toNat = c + k := by
  rw [toNat_sext4_small (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega), BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-- A halfword load's bytes, its address a number. -/
theorem extractByte_lh {M : MachineState} {x : Word} {A u : Nat} (hx : x.toNat = A) (hal : A % 2 = 0)
    (hu : u < 2) : extractByte ((UnOp.sext .b2).eval ((M.getHalfword x).zeroExtend 64)) u = bat M (A + u) := by
  have := extractByte_load (M := M) (x := x) (u := u) (w := .b2) true (by rw [hx]; exact hal) hu
  simp only [↓reduceIte] at this
  rw [show (M.getHalfword x).zeroExtend 64 = Tactic.loadVal .b2 M x from rfl, this, hx]

/-- An `or` of an 8-byte aligned address and a number below 8 is their sum. -/
theorem toNat_or_low {a b : Word} (ha : a.toNat % 8 = 0) (hb : b.toNat < 8) :
    (a ||| b).toNat = a.toNat + b.toNat := by
  rw [or_eq_add ha hb, BitVec.toNat_add]; have := a.isLt; omega

/-! ## The return -/

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret : Word}
  {rest : List Frame} {regs : Reg → Word}

/-- **A store into the callee's stack**, stepped by hand: the executor's closers are slow to give up on an address
that is an `or` of the stack pointer, so the scratch doubleword's narrow stores are stepped by this lemma, their
address rewritten first to a number. -/
theorem slot_store {w : Width} {a e : Lprog.Expr Reg} {fd : Lfundef (Op Reg) Reg} {pc : Nat} {R : Reg → Word}
    (X v : Word) (hf : p[i]? = some fd) (hi : fd.body[pc]? = some (.Lopn (.store w a e))) (ha : a.eval R = X)
    (hv : e.eval R = v) (hW : WindowsH env top m) (hc : M.code = m.code)
    (hlo : env.stackLimit.toNat ≤ X.toNat) (hhi : X.toNat + w.bytes ≤ top.toNat) (hal : X.toNat % w.bytes = 0)
    (h : rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc + 1, ret, top⟩ :: rest, R, Tactic.storeMem w M X v⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩ :=
  have hw := hW.stack hlo hhi
  Tactic.stepT_storew X v hf hi ha hv hw hal
    (hW.noCodeAt_of_code hc hw (by cases w <;> decide)) h

/-- **A load from the callee's stack**, stepped by hand: the executor is slow over a doubleword load from the
scratch doubleword of a memory it knows nothing of. -/
theorem slot_load {d : Reg} {a : Lprog.Expr Reg} {fd : Lfundef (Op Reg) Reg} {pc : Nat} {R : Reg → Word} (X : Word)
    (hf : p[i]? = some fd) (hi : fd.body[pc]? = some (.Lopn (.load d .b8 false a))) (ha : a.eval R = X)
    (hW : WindowsH env top m) (hlo : env.stackLimit.toNat ≤ X.toNat) (hhi : X.toNat + 8 ≤ top.toNat)
    (hal : X.toNat % 8 = 0)
    (h : rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc + 1, ret, top⟩ :: rest, updReg R d (M.getMem X), M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩ := by
  subst ha
  exact TotalRv.ld8 hf hi (hW.stack hlo hhi) hal h

/-- The continuation a part of the body is proved against: `MemmoveGH`'s, at the return. -/
abbrev Cont (env : EnvH) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', HoldsTH.post env
    (fun regs m _ m' => (∀ k, k < (regs .x12).toNat →
        m'.getByte (regs .x10 + BitVec.ofNat 64 k) = m.getByte (regs .x11 + BitVec.ofNat 64 k)) ∧
      ∀ a : Word, ¬ ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) →
        ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) → m'.getByte a = m.getByte a)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) a)
    ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- **The return**, every byte copied: `s0` restored from its slot, the stack pointer from `top - 16`. -/
theorem ret_ok' (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top m)
    (hroom : env.stackLimit.toNat + 16 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hk : Cont env p Q ret top rest regs m) (hsp : regs .x2 = top) {r : Reg → Word} (hR : Regs ret top regs r)
    (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (regs .x12).toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 492, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h1, hx2, ha, h10⟩ := hR
  have h8 : r .x2 + 8#64 = top + 0xfffffffffffffff8#64 := by
    rw [hx2, BitVec.add_assoc]; rfl
  have hx2' : r .x2 + 16#64 = top := by
    rw [hx2, BitVec.add_assoc, show (0xfffffffffffffff0#64 + 16#64 : Word) = 0#64 by decide, BitVec.add_zero]
  have h8' := toNat_top8 (top := top) (by omega)
  rv_symTH hp with [h1, hx2]
  rw [h8, hI.2, hx2']
  refine hk _ _ ⟨⟨?_, ?_, hI.1.1.2.1, fun k hk' => ?_, fun b hb hs => ?_⟩, hI.1.1.2.2⟩
  · unfold AbiRegs at ha ⊢
    simp only [updReg_apply, reduceCtorEq, ↓reduceIte] at ha ⊢
    exact ⟨trivial, ha.2⟩
  · have := hI.1.1.1
    rw [← hsp] at this
    exact this
  · have := hI.1.2.1 k hk'
    simpa only [bat, ofNat_add_toNat] using this
  · have := hI.1.2.2 b.toNat b.isLt (by omega) (by rw [hsp] at hs; omega)
    simpa only [bat, ofNat_toNat'] using this

/-- `ret_ok'` with the windows and the stack from `Fx`. -/
theorem ret_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : Cont env p Q ret top rest regs m) (hsp : regs .x2 = top) {r : Reg → Word} (hR : Regs ret top regs r)
    (hI : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m M (regs .x12).toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 492, ret, top⟩ :: rest, r, M⟩ :=
  ret_ok' hp F.win F.room F.al hk hsp hR hI

end Rv64mc.ProofF.Mem.Memmove
