/-
  Rv64mcFaithful.ProofF.Mem.Memcpy.Defs

  What the parts of `compiler_builtins`' `memcpy` proof against `MemcpyGH` (`BytecodeNew/Cut.lean`) share: the
  entry's facts as numbers (`Fx`), the registers the body keeps (`Regs`), the continuation of the contract (`Cont`),
  and the copy's invariant (`Inv`) over `EnvH`: the bytes copied so far, every other byte apart from the stack below
  `top` kept, and `HoldsTH`'s frame over the destination's doublewords and the stack, the static data and the code.
  The byte-level facts about stores and loads (`bat_storeMem`, `extractByte_loadVal`, `extractByte_shr_or_shl`) are
  the legacy `Proof/Runtime/CopyT.lean`'s, imported: they do not read the environment.

  ## Main definitions

  * `Fx`, `Regs`, `Post`, `Wr`, `Cont`, `Inv`
  * the tactics `fx_facts` (the entry's facts the executor's closers read), `regs_ok`, and `hide` (facts out of the
    executor's `omega` while it runs)

  ## Main results

  * `Fx.nums`, `Fx.swin`, `Fx.dwin`, `Fx.off`, `Fx.apart`: the entry's facts as numbers
  * `Inv.start`, `Inv.slot`, `Inv.store`, `Inv.byte`, `Inv.word`, `Inv.read`, `slot_copy_from`, `slot_copy`
  * `Inv.post`: the contract's postcondition from the invariant with every byte copied
  * `sext_add2`: `addiw` of 2 on a small value
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mc.Proof.Runtime.CopyT
import Rv64mc.TacticH.SymTH
import Rv64mc.GenF.Tmpl.CompilerBuiltins.Mem.Memcpy

namespace Rv64mc.ProofF.Mem.Memcpy

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Tactic
open Rv64mc.Proof.Runtime.CopyT (bat bat_storeMem storeMem_eq_setMem)

/-- **What the entry gives every part**: the windows, the 16-byte frame below `top`, the source's doublewords in a
window and apart from the frame, the destination's in the heap or the caller's stack, the two ranges apart. -/
structure Fx (env : EnvH) (top dst src : Word) (n : Nat) (m : MachineState) : Prop where
  win : WindowsH env top m
  room : env.stackLimit.toNat + 16 ≤ top.toNat
  al : top.toNat % 16 = 0
  sw : (0x10000000 ≤ src.toNat / 8 * 8 ∧ (src.toNat + n + 7) / 8 * 8 ≤ 0x78000000) ∨
    (0xa0000000 ≤ src.toNat / 8 * 8 ∧ (src.toNat + n + 7) / 8 * 8 ≤ 0xc0000000)
  soff : (src.toNat + n + 7) / 8 * 8 ≤ env.stackLimit.toNat ∨ top.toNat ≤ src.toNat / 8 * 8
  dw : (top.toNat ≤ dst.toNat / 8 * 8 ∧ (dst.toNat + n + 7) / 8 * 8 ≤ 0xc0000000) ∨
    (env.alloc.bottom ≤ dst.toNat / 8 * 8 ∧ (dst.toNat + n + 7) / 8 * 8 ≤ env.alloc.top)
  disj : dst.toNat + n ≤ src.toNat ∨ src.toNat + n ≤ dst.toNat

/-- The registers the body keeps: the return address, the stack pointer 16 below `top`, the saved registers. -/
def Regs (ret top : Word) (regs r : Reg → Word) : Prop :=
  r .x1 = ret ∧ AbiRegs (top + 0xfffffffffffffff0#64) regs r

theorem Regs.upd {ret top : Word} {regs r : Reg → Word} (h : Regs ret top regs r) {d : Reg}
    (hd : d ∈ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29]) (v : Word) :
    Regs ret top regs (updReg r d v) := by
  obtain ⟨h1, ha⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  refine ⟨?_, (AbiRegs.updReg_iff (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide)).2 ha⟩
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa [updReg_apply]

/-- `Regs` through the body's writes of scratch registers. -/
scoped macro "regs_ok " h:term : tactic => `(tactic| ((repeat (apply Regs.upd _ (by decide))) <;> exact $h))

set_option hygiene false in
/-- The entry's windows (`hsw`, `hdw`, `hW`) and the code map (`hcode`) as hypotheses, for the executor's closers. -/
scoped macro "fx_facts " F:term:max hI:term:max : tactic => `(tactic| (
  have hsw := ($F).swin; have hdw := ($F).dwin; have hW := ($F).win; have hcode := ($hI).1.2.2;
  have hN := ($F).nums))

open Lean in
/-- `hide hG := [h₁, …, hₙ]`: the facts as `hG : True → h₁ ∧ … ∧ hₙ`, out of the executor's `omega` (every fact of the
context it reads slows each of its side goals); `obtain ⟨h₁, …, hₙ⟩ := hG trivial` gives them back. -/
scoped macro "hide " g:ident " := " "[" hs:ident,+ "]" : tactic => do
  let hs := hs.getElems
  let mut t : Term ← `($(hs.back!))
  for h in hs.pop.reverse do t ← `(And.intro $h $t)
  `(tactic| (have $g := fun (_ : True) => $t; clear $hs*))

/-- `memcpy`'s postcondition, `MemcpyGH`'s. -/
abbrev Post (env : EnvH) : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop :=
  fun regs m _ m' => (∀ k, k < (regs .x12).toNat →
      m'.getByte (regs .x10 + BitVec.ofNat 64 k) = m.getByte (regs .x11 + BitVec.ofNat 64 k)) ∧
    ∀ a : Word, ¬ ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) →
      ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) → m'.getByte a = m.getByte a

/-- `memcpy`'s write set, `MemcpyGH`'s. -/
abbrev Wr (env : EnvH) : (Reg → Word) → MachineState → Word → Prop :=
  fun regs _ a => StackW env (regs .x2)
    (fun a => (regs .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) a

/-- The continuation a part is proved against: the contract's, at the return. -/
abbrev Cont (env : EnvH) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', HoldsTH.post env (Post env) (Wr env) ret top regs m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- **The copy so far**: `j` bytes of `[src, src + n)` copied to `[dst, dst + n)`, every byte outside the copied
ones and apart from the stack below `top` kept, the frame over the destination's doublewords and the stack, the static
data and the code kept. -/
def Inv (env : EnvH) (top dst src : Word) (n : Nat) (m M : MachineState) (j : Nat) : Prop :=
  (FrameW (StackW env top fun a => dst.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < dst.toNat + n) m M ∧ env.Static M ∧
    M.code = m.code) ∧
  (∀ k, k < j → bat M (dst.toNat + k) = bat m (src.toNat + k)) ∧
  ∀ b, b < 2 ^ 64 → ¬ (dst.toNat ≤ b ∧ b < dst.toNat + j) → (b < env.stackLimit.toNat ∨ top.toNat ≤ b) →
    bat M b = bat m b

variable {env : EnvH} {top dst src : Word} {n : Nat} {m : MachineState}

theorem ofNat_add_toNat (a : Word) (k : Nat) : BitVec.ofNat 64 (a.toNat + k) = a + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

/-- The entry's facts as numbers, with no disjunction (they slow every `omega` the executor runs). -/
theorem Fx.nums (F : Fx env top dst src n m) :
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

/-- The source in a window, as the executor's `omega` reads it (no rounding: the windows' bounds are 8-aligned). -/
theorem Fx.swin (F : Fx env top dst src n m) :
    (0x10000000 ≤ src.toNat ∧ src.toNat + n ≤ 0x78000000) ∨ (0xa0000000 ≤ src.toNat ∧ src.toNat + n ≤ 0xc0000000) := by
  have := F.sw
  omega

/-- The destination in a window, as the executor's `omega` reads it. -/
theorem Fx.dwin (F : Fx env top dst src n m) :
    (0x10000000 ≤ dst.toNat ∧ dst.toNat + n ≤ 0x78000000) ∨ (0xa0000000 ≤ dst.toNat ∧ dst.toNat + n ≤ 0xc0000000) := by
  have := F.win.top_le
  have := F.win.heapEnd_le
  have := F.win.heap_ge
  have := F.win.stackLimit_ge
  have := F.room
  have := F.dw
  omega

/-- The two ranges apart from the stack frame. -/
theorem Fx.off (F : Fx env top dst src n m) :
    (dst.toNat + n ≤ env.stackLimit.toNat ∨ top.toNat ≤ dst.toNat) ∧
      (src.toNat + n ≤ env.stackLimit.toNat ∨ top.toNat ≤ src.toNat / 8 * 8) := by
  have hl := env.layout
  have := F.win.heapEnd_le
  have := F.room
  have := F.soff
  have := F.dw
  omega

/-- A doubleword of the destination's is apart from the static data. -/
theorem Fx.apart (F : Fx env top dst src n m) {a : Nat} (h1 : dst.toNat / 8 * 8 ≤ a) (h2 : a < dst.toNat + n) :
    a < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a := by
  have hl := env.layout
  have := F.room
  have := F.dw
  omega

/-- `addiw x, x, 2` on a small `x`. -/
theorem sext_add2 {x : Word} (h : x.toNat ≤ 4) : ((UnOp.sext .b4).eval (x + 2#64)).toNat = x.toNat + 2 := by
  have : x = BitVec.ofNat 64 x.toNat := by simp
  generalize x.toNat = c at h this
  subst this
  interval_cases c <;> decide

theorem Inv.start (hst : env.Static m) : Inv env top dst src n m m 0 :=
  ⟨⟨FrameW.refl _ _, hst, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩

/-- A store into the stack frame keeps `Inv`. -/
theorem Inv.slot {x v : Word} {j : Nat} {w : Width} {M : MachineState} (F : Fx env top dst src n m)
    (h : Inv env top dst src n m M j) (hj : j ≤ n) (hx1 : top.toNat - 16 ≤ x.toNat)
    (hx2 : x.toNat + w.bytes ≤ top.toNat) (hal : x.toNat % w.bytes = 0) :
    Inv env top dst src n m (storeMem w M x v) j := by
  have hw : 0 < w.bytes := by cases w <;> decide
  obtain ⟨v', hv⟩ := storeMem_eq_setMem w M v hal
  have ha := toNat_alignToDword x
  have hN := F.nums
  have hO := F.off
  refine ⟨⟨?_, ?_, ?_⟩, fun k hk => ?_, fun b hb h1 h2 => ?_⟩
  · rw [hv]; exact h.1.1.setMem (.inl ⟨by omega, by omega⟩)
  · rw [hv]; exact EnvH.static_setMem_stack h.1.2.1 (by omega)
  · rw [hv, MachineState.code_setMem]; exact h.1.2.2
  · rw [bat_storeMem hal (by omega), ite_eq_right (by omega)]
    exact h.2.1 k hk
  · rw [bat_storeMem hal hb, ite_eq_right (by omega)]
    exact h.2.2 b hb h1 h2

/-- A store of the next `w` bytes of the copy keeps `Inv`, `w` bytes further. -/
theorem Inv.store {x v : Word} {j : Nat} {w : Width} {M : MachineState} (F : Fx env top dst src n m)
    (h : Inv env top dst src n m M j) (hx : x.toNat = dst.toNat + j) (hal : x.toNat % w.bytes = 0)
    (hjn : j + w.bytes ≤ n) (hv : ∀ t, t < w.bytes → extractByte v t = bat m (src.toNat + j + t)) :
    Inv env top dst src n m (storeMem w M x v) (j + w.bytes) := by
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

/-- A byte store of the next byte keeps `Inv`, one byte further. -/
theorem Inv.byte {x v : Word} {j : Nat} {M : MachineState} (F : Fx env top dst src n m)
    (h : Inv env top dst src n m M j) (hx : x.toNat = dst.toNat + j) (hjn : j < n)
    (hv : extractByte v 0 = bat m (src.toNat + j)) : Inv env top dst src n m (storeMem .b1 M x v) (j + 1) :=
  h.store (w := .b1) F hx (Nat.mod_one _) hjn fun t ht => by
    rw [show t = 0 by simp [Width.bytes] at ht; omega, hv]; rfl

/-- An aligned doubleword store of the next eight bytes keeps `Inv`, eight bytes further. -/
theorem Inv.word {x v : Word} {j : Nat} {M : MachineState} (F : Fx env top dst src n m)
    (h : Inv env top dst src n m M j) (hx : x.toNat = dst.toNat + j) (hal : x.toNat % 8 = 0) (hjn : j + 8 ≤ n)
    (hv : ∀ t, t < 8 → extractByte v t = bat m (src.toNat + j + t)) :
    Inv env top dst src n m (storeMem .b8 M x v) (j + 8) :=
  h.store (w := .b8) F hx hal hjn hv

/-- A source byte reads as at entry while the copy runs. -/
theorem Inv.read {j a : Nat} {M : MachineState} (F : Fx env top dst src n m) (hI : Inv env top dst src n m M j)
    (hj : j ≤ n) (ha : src.toNat ≤ a) (hn : a < src.toNat + n) : bat M a = bat m a := by
  have hN := F.nums
  have hO := F.off
  have := F.disj
  exact hI.2.2 a (by omega) (by omega) (by omega)

/-- **A narrow copy into the stack slot**: `w` bytes of the source at `i` into byte `i` of the slot at `top - 8`, bytes
`lo` to `i` already copied, keeps `Inv` and copies bytes `lo` to `i + w`. -/
theorem slot_copy_from {X v : Word} {j lo i B : Nat} {w : Width} {M : MachineState} (F : Fx env top dst src n m)
    (hI : Inv env top dst src n m M j) (hj : j ≤ n)
    (hS : ∀ t, lo ≤ t → t < i → bat M (top.toNat - 8 + t) = bat m (B + t)) (hX : X.toNat = top.toNat - 8 + i)
    (hal : X.toNat % w.bytes = 0) (hiw : i + w.bytes ≤ 8)
    (hv : ∀ u, u < w.bytes → extractByte v u = bat m (B + i + u)) :
    Inv env top dst src n m (storeMem w M X v) j ∧
      ∀ t, lo ≤ t → t < i + w.bytes → bat (storeMem w M X v) (top.toNat - 8 + t) = bat m (B + t) := by
  have hN := F.nums
  have hO := F.off
  refine ⟨hI.slot F hj (by omega) (by omega) hal, fun t ht0 ht => ?_⟩
  rw [bat_storeMem hal (by omega)]
  by_cases hti : i ≤ t
  · rw [ite_eq_left (by omega), hv _ (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega)]; exact hS t ht0 (by omega)

/-- `slot_copy_from` from the slot's first byte. -/
theorem slot_copy {X v : Word} {j i B : Nat} {w : Width} {M : MachineState} (F : Fx env top dst src n m)
    (hI : Inv env top dst src n m M j) (hj : j ≤ n)
    (hS : ∀ t, t < i → bat M (top.toNat - 8 + t) = bat m (B + t)) (hX : X.toNat = top.toNat - 8 + i)
    (hal : X.toNat % w.bytes = 0) (hiw : i + w.bytes ≤ 8)
    (hv : ∀ u, u < w.bytes → extractByte v u = bat m (B + i + u)) :
    Inv env top dst src n m (storeMem w M X v) j ∧
      ∀ t, t < i + w.bytes → bat (storeMem w M X v) (top.toNat - 8 + t) = bat m (B + t) :=
  let ⟨h1, h2⟩ := slot_copy_from (lo := 0) F hI hj (fun t _ => hS t) hX hal hiw hv
  ⟨h1, fun t => h2 t (Nat.zero_le t)⟩

/-- **The postcondition** from the invariant with every byte copied. -/
theorem Inv.post {regs r : Reg → Word} {M : MachineState}
    (hI : Inv env (regs .x2) (regs .x10) (regs .x11) (regs .x12).toNat m M (regs .x12).toNat) :
    FrameW (Wr env regs m) m M ∧ env.Static M ∧ Post env regs m r M ∧ M.code = m.code := by
  refine ⟨hI.1.1, hI.1.2.1, ⟨fun k hk => ?_, fun a ha hs => ?_⟩, hI.1.2.2⟩
  · have := hI.2.1 k hk
    simpa only [bat, ofNat_add_toNat] using this
  · have := hI.2.2 a.toNat a.isLt ha (by omega)
    simpa only [bat, BitVec.ofNat_toNat, BitVec.setWidth_eq] using this

end Rv64mc.ProofF.Mem.Memcpy
