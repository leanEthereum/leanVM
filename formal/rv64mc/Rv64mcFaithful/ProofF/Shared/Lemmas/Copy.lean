/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Copy

  What a proof of a byte copy (`memcpy`, `memmove`) against `MemcpyGH` or `MemmoveGH` (`Shared/Contracts/Mem.lean`)
  needs from its entry to its return, over `EnvH`: the entry's facts as numbers (`CopyFx`), what the copy keeps
  (`CopyKept`: the frame over `DstW`, the static data, the code), the bytes copied so far from the start (`CopyInv`),
  and the contracts' postcondition, write set and continuation (`CopyPost`, `CopyWr`, `CopyCont`). The byte-level
  facts on stores and loads are the legacy `Proof/Runtime/CopyT.lean`'s, imported.

  ## Main definitions

  * `CopyFx`, `CopyKept`, `CopyInv`, `CopyPost`, `CopyWr`, `CopyCont`
  * the tactic `copy_facts` (the entry's facts the executor's side goals read)

  ## Main results

  * `CopyFx.nums`, `CopyFx.swin`, `CopyFx.dwin`, `CopyFx.dnums`, `CopyFx.off`, `CopyFx.apart`, `CopyFx.dtop`: the
    entry's facts as numbers, with no division where the executor's `omega` reads them
  * `CopyKept.setByte`, `CopyKept.setMem`, `CopyKept.slot`: a store into the destination or the callee's stack
  * `CopyInv.start`, `CopyInv.slot`, `CopyInv.store`, `CopyInv.byte`, `CopyInv.word`: the copy so far, through a
    store
  * `CopyInv.post`: the contract's postcondition from the invariant with every byte copied
-/

import Rv64mcFaithful.ProofF.Shared.Lemmas.Dst
import Rv64mc.Proof.Runtime.MoveT

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.CopyT (bat bat_storeMem storeMem_eq_setMem)
open Rv64mc.Proof.Runtime.MoveT (ofNat_add_toNat)

/-- **What the entry of a copy of `n ≠ 0` bytes gives every part**: the windows, the callee's 16-byte frame below
`top`, the source's doublewords in a window and apart from the callee's stack (`ReadOk`), the destination's in the
heap or the caller's stack (`DstOk`). -/
structure CopyFx (env : EnvH) (top dst src : Word) (n : Nat) (m : MachineState) : Prop where
  win : WindowsH env top m
  room : env.stackLimit.toNat + 16 ≤ top.toNat
  al : top.toNat % 16 = 0
  sw : (0x10000000 ≤ src.toNat / 8 * 8 ∧ (src.toNat + n + 7) / 8 * 8 ≤ 0x78000000) ∨
    (0xa0000000 ≤ src.toNat / 8 * 8 ∧ (src.toNat + n + 7) / 8 * 8 ≤ 0xc0000000)
  soff : (src.toNat + n + 7) / 8 * 8 ≤ env.stackLimit.toNat ∨ top.toNat ≤ src.toNat / 8 * 8
  dw : (top.toNat ≤ dst.toNat / 8 * 8 ∧ (dst.toNat + n + 7) / 8 * 8 ≤ 0xc0000000) ∨
    (env.alloc.bottom ≤ dst.toNat / 8 * 8 ∧ (dst.toNat + n + 7) / 8 * 8 ≤ env.alloc.top)

/-- **What a copy keeps**: every word outside `DstW`, the static data and the code. -/
def CopyKept (env : EnvH) (top dst : Word) (n : Nat) (m M : MachineState) : Prop :=
  FrameW (DstW env top dst n) m M ∧ env.Static M ∧ M.code = m.code

/-- **The copy so far**: `j` bytes of `[src, src + n)` copied to `[dst, dst + n)`, every byte outside the copied
ones and apart from the stack below `top` kept, and `CopyKept`. -/
def CopyInv (env : EnvH) (top dst src : Word) (n : Nat) (m M : MachineState) (j : Nat) : Prop :=
  CopyKept env top dst n m M ∧ (∀ k, k < j → bat M (dst.toNat + k) = bat m (src.toNat + k)) ∧
    ∀ b, b < 2 ^ 64 → ¬ (dst.toNat ≤ b ∧ b < dst.toNat + j) → (b < env.stackLimit.toNat ∨ top.toNat ≤ b) →
      bat M b = bat m b

/-- `MemcpyGH`'s and `MemmoveGH`'s postcondition. -/
abbrev CopyPost (env : EnvH) : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop :=
  fun regs m _ m' => (∀ k, k < (regs .x12).toNat →
      m'.getByte (regs .x10 + BitVec.ofNat 64 k) = m.getByte (regs .x11 + BitVec.ofNat 64 k)) ∧
    ∀ a : Word, ¬ ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) →
      ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) → m'.getByte a = m.getByte a

/-- `MemcpyGH`'s and `MemmoveGH`'s write set. -/
abbrev CopyWr (env : EnvH) : (Reg → Word) → MachineState → Word → Prop :=
  fun regs _ a => StackW env (regs .x2)
    (fun a => (regs .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) a

/-- The continuation a part of a copy is proved against: the contract's, at the return. -/
abbrev CopyCont (env : EnvH) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', HoldsTH.post env (CopyPost env) (CopyWr env) ret top regs m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

open Lean in
/-- `copy_facts F hK`: the entry's windows (`hsw` the source's bytes, `hdw` the destination's, `hW`), the stack
(`hroom`, `hal`) and the code map (`hcode`, from `hK : CopyKept …`) as hypotheses, for the executor's side goals. -/
scoped macro "copy_facts " F:term:max K:term:max : tactic => `(tactic| (
  have $(mkIdent `hsw) := ($F).swin; have $(mkIdent `hdw) := ($F).dwin; have $(mkIdent `hW) := ($F).win
  have $(mkIdent `hroom) := ($F).room; have $(mkIdent `hal) := ($F).al; have $(mkIdent `hcode) := ($K).2.2))

variable {env : EnvH} {top dst src x : Word} {n : Nat} {m M : MachineState}

namespace CopyFx

/-- The entry's facts as numbers, with no disjunction (they slow every `omega` the executor runs). -/
theorem nums (F : CopyFx env top dst src n m) :
    env.stackLimit.toNat + 16 ≤ top.toNat ∧ top.toNat ≤ 0xc0000000 ∧ top.toNat % 16 = 0 ∧
      env.alloc.top ≤ env.staticLo.toNat ∧ env.staticLo.toNat ≤ env.staticHi.toNat ∧
      env.staticHi.toNat ≤ env.stackLimit.toNat ∧ dst.toNat + n ≤ 0xc0000000 ∧ src.toNat + n ≤ 0xc0000000 := by
  have hl := env.layout
  have := F.win.top_le
  have := F.win.heapEnd_le
  have := F.room
  have := F.al
  have := F.sw
  have := F.dw
  omega

/-- The source's bytes in a window, as the executor's `omega` reads them (no rounding: the windows' bounds are
8-aligned). -/
theorem swin (F : CopyFx env top dst src n m) :
    (0x10000000 ≤ src.toNat ∧ src.toNat + n ≤ 0x78000000) ∨ (0xa0000000 ≤ src.toNat ∧ src.toNat + n ≤ 0xc0000000) := by
  have := F.sw
  omega

/-- The destination's bytes in a window, as the executor's `omega` reads them. -/
theorem dwin (F : CopyFx env top dst src n m) :
    (0x10000000 ≤ dst.toNat ∧ dst.toNat + n ≤ 0x78000000) ∨ (0xa0000000 ≤ dst.toNat ∧ dst.toNat + n ≤ 0xc0000000) := by
  have := F.win.top_le
  have := F.win.heapEnd_le
  have := F.win.heap_ge
  have := F.win.stackLimit_ge
  have := F.room
  have := F.dw
  omega

/-- The destination's doublewords in a window, apart from the static data and the callee's stack, as numbers. -/
theorem dnums (F : CopyFx env top dst src n m) :
    ((0x10000000 ≤ dst.toNat / 8 * 8 ∧ (dst.toNat + n + 7) / 8 * 8 ≤ 0x78000000) ∨
      (0xa0000000 ≤ dst.toNat / 8 * 8 ∧ (dst.toNat + n + 7) / 8 * 8 ≤ 0xc0000000)) ∧
    ((dst.toNat + n + 7) / 8 * 8 ≤ env.staticLo.toNat ∨ env.staticHi.toNat ≤ dst.toNat / 8 * 8) ∧
    ((dst.toNat + n + 7) / 8 * 8 ≤ env.stackLimit.toNat ∨ top.toNat ≤ dst.toNat / 8 * 8) := by
  have hw := F.win.winFacts
  unfold WinFacts at hw
  have := F.dw
  have := F.room
  omega

theorem dn (F : CopyFx env top dst src n m) : dst.toNat + n < 2 ^ 64 := by
  have := F.dnums; omega

theorem sn (F : CopyFx env top dst src n m) : src.toNat + n < 2 ^ 64 := by
  have := F.sw; omega

/-- The two ranges apart from the callee's stack. -/
theorem off (F : CopyFx env top dst src n m) :
    (dst.toNat + n ≤ env.stackLimit.toNat ∨ top.toNat ≤ dst.toNat) ∧
      (src.toNat + n ≤ env.stackLimit.toNat ∨ top.toNat ≤ src.toNat / 8 * 8) := by
  have hl := env.layout
  have := F.win.heapEnd_le
  have := F.room
  have := F.soff
  have := F.dw
  omega

/-- A doubleword of the destination's is apart from the static data. -/
theorem apart (F : CopyFx env top dst src n m) {a : Nat} (h1 : dst.toNat / 8 * 8 ≤ a) (h2 : a < dst.toNat + n) :
    a < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a := by
  have hl := env.layout
  have := F.room
  have := F.dw
  omega

/-- A destination byte is not in the callee's stack, nor in its doubleword at `top - 8`. -/
theorem dtop (F : CopyFx env top dst src n m) {a : Nat} (h1 : dst.toNat ≤ a) (h2 : a < dst.toNat + n) :
    a + 1 ≤ top.toNat - 8 ∨ top.toNat ≤ a := by
  have := F.dnums; have := F.room; omega

end CopyFx

/-! ## What the copy keeps -/

namespace CopyKept

/-- A byte store into the destination keeps `CopyKept`. -/
theorem setByte (h : CopyKept env top dst n m M) (F : CopyFx env top dst src n m) (hx1 : dst.toNat ≤ x.toNat)
    (hx2 : x.toNat < dst.toNat + n) (c : BitVec 8) : CopyKept env top dst n m (M.setByte x c) := by
  have ha := toNat_alignToDword x
  have := F.dnums
  exact ⟨h.1.setMem (.inr ⟨by omega, by omega⟩), EnvH.static_setByte h.2.1 (by omega),
    by rw [MachineState.code_setByte, h.2.2]⟩

/-- An aligned doubleword store into the destination keeps `CopyKept`. -/
theorem setMem (h : CopyKept env top dst n m M) (F : CopyFx env top dst src n m) (hal : x.toNat % 8 = 0)
    (hx1 : dst.toNat ≤ x.toNat) (hx2 : x.toNat + 8 ≤ dst.toNat + n) (v : Word) :
    CopyKept env top dst n m (M.setMem x v) := by
  have := F.dnums
  exact ⟨h.1.setMem (.inr ⟨by omega, by omega⟩), EnvH.static_setMem h.2.1 (by omega),
    by rw [MachineState.code_setMem, h.2.2]⟩

/-- A store aligned for its width into the callee's 16-byte frame keeps `CopyKept`. -/
theorem slot {w : Width} {v : Word} (h : CopyKept env top dst n m M) (hroom : env.stackLimit.toNat + 16 ≤ top.toNat)
    (htop : top.toNat % 16 = 0) (hx1 : top.toNat - 16 ≤ x.toNat) (hx2 : x.toNat < top.toNat)
    (hal : x.toNat % w.bytes = 0) : CopyKept env top dst n m (Tactic.storeMem w M x v) := by
  obtain ⟨v', hv⟩ := storeMem_eq_setMem w M v hal
  rw [hv]
  have ha := toNat_alignToDword x
  exact ⟨h.1.setMem (.inl ⟨by omega, by omega⟩), EnvH.static_setMem_stack h.2.1 (by omega),
    by rw [MachineState.code_setMem, h.2.2]⟩

end CopyKept

/-! ## The copy so far -/

namespace CopyInv

theorem start (hst : env.Static m) : CopyInv env top dst src n m m 0 :=
  ⟨⟨FrameW.refl _ _, hst, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩

/-- A store into the callee's 16-byte frame keeps `CopyInv`. -/
theorem slot {v : Word} {j : Nat} {w : Width} (F : CopyFx env top dst src n m) (h : CopyInv env top dst src n m M j)
    (hj : j ≤ n) (hx1 : top.toNat - 16 ≤ x.toNat) (hx2 : x.toNat + w.bytes ≤ top.toNat)
    (hal : x.toNat % w.bytes = 0) : CopyInv env top dst src n m (Tactic.storeMem w M x v) j := by
  have hw : 0 < w.bytes := by cases w <;> decide
  have hN := F.nums
  have hO := F.off
  refine ⟨h.1.slot F.room F.al hx1 (by omega) hal, fun k hk => ?_, fun b hb h1 h2 => ?_⟩
  · rw [bat_storeMem hal (by omega), ite_eq_right (by omega)]
    exact h.2.1 k hk
  · rw [bat_storeMem hal hb, ite_eq_right (by omega)]
    exact h.2.2 b hb h1 h2

/-- A store of the next `w` bytes of the copy keeps `CopyInv`, `w` bytes further. -/
theorem store {v : Word} {j : Nat} {w : Width} (F : CopyFx env top dst src n m) (h : CopyInv env top dst src n m M j)
    (hx : x.toNat = dst.toNat + j) (hal : x.toNat % w.bytes = 0) (hjn : j + w.bytes ≤ n)
    (hv : ∀ t, t < w.bytes → extractByte v t = bat m (src.toNat + j + t)) :
    CopyInv env top dst src n m (Tactic.storeMem w M x v) (j + w.bytes) := by
  have hw : 0 < w.bytes := by cases w <;> decide
  obtain ⟨v', hv'⟩ := storeMem_eq_setMem w M v hal
  have ha := toNat_alignToDword x
  have hN := F.nums
  have hO := F.off
  refine ⟨⟨?_, ?_, ?_⟩, fun k hk => ?_, fun b hb hn hs => ?_⟩
  · rw [hv']; exact h.1.1.setMem (.inr ⟨by omega, by omega⟩)
  · rw [hv']; exact EnvH.static_setMem h.1.2.1 (F.apart (by omega) (by omega))
  · rw [hv', MachineState.code_setMem]; exact h.1.2.2
  · rw [bat_storeMem hal (by omega)]
    by_cases hkj : j ≤ k
    · rw [ite_eq_left (by omega), hv _ (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega)]; exact h.2.1 k (by omega)
  · rw [bat_storeMem hal hb, ite_eq_right (by omega)]
    exact h.2.2 b hb (by omega) hs

/-- A byte store of the next byte keeps `CopyInv`, one byte further. -/
theorem byte {v : Word} {j : Nat} (F : CopyFx env top dst src n m) (h : CopyInv env top dst src n m M j)
    (hx : x.toNat = dst.toNat + j) (hjn : j < n) (hv : extractByte v 0 = bat m (src.toNat + j)) :
    CopyInv env top dst src n m (Tactic.storeMem .b1 M x v) (j + 1) :=
  h.store (w := .b1) F hx (Nat.mod_one _) hjn fun t ht => by
    rw [show t = 0 by simp [Width.bytes] at ht; omega, hv]; rfl

/-- An aligned doubleword store of the next eight bytes keeps `CopyInv`, eight bytes further. -/
theorem word {v : Word} {j : Nat} (F : CopyFx env top dst src n m) (h : CopyInv env top dst src n m M j)
    (hx : x.toNat = dst.toNat + j) (hal : x.toNat % 8 = 0) (hjn : j + 8 ≤ n)
    (hv : ∀ t, t < 8 → extractByte v t = bat m (src.toNat + j + t)) :
    CopyInv env top dst src n m (Tactic.storeMem .b8 M x v) (j + 8) :=
  h.store (w := .b8) F hx hal hjn hv

/-- **The postcondition** from the invariant with every byte copied. -/
theorem post {regs r : Reg → Word}
    (hI : CopyInv env (regs .x2) (regs .x10) (regs .x11) (regs .x12).toNat m M (regs .x12).toNat) :
    FrameW (CopyWr env regs m) m M ∧ env.Static M ∧ CopyPost env regs m r M ∧ M.code = m.code := by
  refine ⟨hI.1.1, hI.1.2.1, ⟨fun k hk => ?_, fun a ha hs => ?_⟩, hI.1.2.2⟩
  · have := hI.2.1 k hk
    simpa only [bat, ofNat_add_toNat] using this
  · have := hI.2.2 a.toNat a.isLt ha (by omega)
    simpa only [bat, BitVec.ofNat_toNat, BitVec.setWidth_eq] using this

end CopyInv

end Rv64mc.ProofF.Shared
