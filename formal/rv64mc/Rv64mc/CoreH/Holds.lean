/-
  Rv64mc.CoreH.Holds

  `Holds` (`Core/Holds.lean`) over `EnvH`, the faithful image's environment (`heap-framework.md` 5.3):

  * `HoldsH.pre` is `Holds.pre` without `NEXT ≤ heapEnd`: what the heap holds at entry is the contract's own
    precondition (`HeapPre`, and `Room` in a no-abort contract, `CoreH/Contract.lean`);
  * `HoldsH.post` replaces `env.Frame top (Out regs m)` by `FrameW (W regs m)`: every word outside a write set `W` is
    kept. `W` is a parameter of `HoldsH` in place of `Out`'s role in the frame; a heap contract supplies
    `MayWriteH env.stackLimit env.alloc live own (regs .x2) (Out regs m)` (its stack, `Out`, the allocator's static
    and the heap outside the protected blocks), closing over its ghost `live` and `own`, and a contract that does not
    touch the heap may supply `StackW` (its stack and `Out`).

  The stack below the entry `sp` is in `W` because the contract puts it there, not because `HoldsH` adds it: so a
  frame lemma about a store into the stack (`FrameW.setMem`) asks that the address be in `W`.

  ## Main definitions

  * `FrameW`, `StackW`, `HoldsH`

  ## Main results

  * `HoldsH.call`, `HoldsH.mono_need`
  * `FrameW.refl`, `FrameW.setMem`, `FrameW.setMem_stack`, `FrameW.trans`, `FrameW.mono`, `FrameW.getMem`
  * `FrameW.of_frameH`: `Heap.FrameH` is `FrameW` at `MayWriteH`
  * `EnvH.static_setMem`: a store outside the static data keeps `Static`
-/

import Rv64mc.CoreH.Env
import Rv64mc.Core.Holds

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff

/-- **The memory frame over a write set**: every word outside `W` is kept. -/
def FrameW (W : Word → Prop) (m m' : MachineState) : Prop :=
  ∀ a, ¬ W a → m'.getMem a = m.getMem a

/-- The write set of a call that does not touch the heap: its own stack below `top`, and `out`. -/
def StackW (env : EnvH) (top : Word) (out : Word → Prop) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ∨ out a

namespace FrameW

variable {W W' : Word → Prop} {m m₁ m₂ : MachineState}

/-- A call that writes nothing. -/
theorem refl (W : Word → Prop) (m : MachineState) : FrameW W m m := fun _ _ => rfl

/-- A store into the write set. -/
theorem setMem {a v : Word} (h : FrameW W m m₁) (ha : W a) : FrameW W m (m₁.setMem a v) := fun b hb => by
  have hba : b ≠ a := fun he => hb (he ▸ ha)
  rw [← h b hb]
  simp [MachineState.getMem, MachineState.setMem, hba]

/-- **Frames compose**, the second's write set within the first's. -/
theorem trans (h₁ : FrameW W m m₁) (h₂ : FrameW W' m₁ m₂) (hW : ∀ a, W' a → W a) : FrameW W m m₂ :=
  fun a ha => by rw [h₂ a fun h => ha (hW a h), h₁ a ha]

/-- A larger write set. -/
theorem mono (h : FrameW W m m₁) (hW : ∀ a, W a → W' a) : FrameW W' m m₁ := fun a ha => h a fun h => ha (hW a h)

/-- A word outside the write set is kept. -/
theorem getMem (h : FrameW W m m₁) {a : Word} (ha : ¬ W a) : m₁.getMem a = m.getMem a := h a ha

/-- `Heap.FrameH` is `FrameW` at `MayWriteH`. -/
theorem of_frameH {stackLimit top : Word} {ae : AllocEnv} {live own : List Hole} {out : Word → Prop}
    (h : FrameH stackLimit ae live own top out m m₁) : FrameW (MayWriteH stackLimit ae live own top out) m m₁ := h

/-- A store into the stack below `top`, with the stack in the write set as `StackW` and `MayWriteH` put it. -/
theorem setMem_stack {env : EnvH} {top a v : Word} (h : FrameW W m m₁)
    (hW : ∀ b, env.stackLimit.toNat ≤ b.toNat → b.toNat < top.toNat → W b) (hlo : env.stackLimit.toNat ≤ a.toNat)
    (hhi : a.toNat < top.toNat) : FrameW W m (m₁.setMem a v) :=
  h.setMem (hW a hlo hhi)

end FrameW

namespace EnvH

variable {env : EnvH}

/-- A store outside the static data keeps `Static`. -/
theorem static_setMem {a v : Word} {m : MachineState} (hs : env.Static m)
    (ha : a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat) : env.Static (m.setMem a v) := by
  refine env.static_frame m _ (fun b hb₁ hb₂ => ?_) hs
  have hba : b ≠ a := fun he => by rw [he] at hb₁ hb₂; omega
  simp [MachineState.getMem, MachineState.setMem, hba]

/-- A store into the stack keeps `Static`. -/
theorem static_setMem_stack {a v : Word} {m : MachineState} (hs : env.Static m)
    (hlo : env.stackLimit.toNat ≤ a.toNat) : env.Static (m.setMem a v) :=
  static_setMem hs (.inr (by have := env.layout; omega))

/-- A frame whose write set misses the static data keeps `Static`. -/
theorem static_frameW {W : Word → Prop} {m m' : MachineState} (hs : env.Static m) (h : FrameW W m m')
    (hW : ∀ a, W a → a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat) : env.Static m' :=
  env.static_frame m m' (fun a h₁ h₂ => h a fun hw => by have := hW a hw; omega) hs

end EnvH

/-! ## The contract -/

namespace HoldsH

/-- The precondition of `HoldsH`: `Holds.pre` without `NEXT`'s bound. -/
def pre (env : EnvH) (need : Nat) (Pre : (Reg → Word) → MachineState → Prop) (ret top : Word)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  Entry ret top regs ∧ env.stackLimit.toNat + need ≤ top.toNat ∧ env.Static m ∧ Pre regs m ∧ top.toNat % 16 = 0

/-- The postcondition of `HoldsH`: the ABI's registers, the frame over `W`, the static data, `Post`. -/
def post (env : EnvH) (Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop)
    (W : (Reg → Word) → MachineState → Word → Prop) (_ret top : Word) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  AbiRegs top regs r' ∧ FrameW (W regs m) m m' ∧ env.Static m' ∧ Post regs m r' m'

end HoldsH

/-- **The partial contract of function `i` of `p` over `EnvH`**: `Holds` with the frame over the write set `W`. -/
def HoldsH (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (need : Nat)
    (Pre : (Reg → Word) → MachineState → Prop)
    (Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop)
    (W : (Reg → Word) → MachineState → Word → Prop) : Prop :=
  rvIsa.Contract p sp1Ctx i (HoldsH.pre env need Pre) (HoldsH.post env Post W)

namespace HoldsH

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {f : Nat} {need : Nat}
  {Pre : (Reg → Word) → MachineState → Prop}
  {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
  {W : (Reg → Word) → MachineState → Word → Prop}

theorem contract (h : HoldsH env p f need Pre Post W) :
    rvIsa.Contract p sp1Ctx f (HoldsH.pre env need Pre) (HoldsH.post env Post W) := h

/-- **A call through a contract**: `Holds.call` without `NEXT`'s bound. -/
theorem call (h : HoldsH env p f need Pre Post W) {fn pc : Nat} {fd : Lfundef (Op Reg) Reg} {ret rv top : Word}
    {tgt : Target Reg} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} (hf : p[fn]? = some fd) (hi : fd.body[pc]? = some (.Lcall ret tgt))
    (hc : rvIsa.callee p regs tgt = some f) (hstack : env.stackLimit.toNat + need ≤ (regs .x2).toNat)
    (hst : env.Static m) (hpre : Pre (updReg regs .x1 ret) m) (halign : (regs .x2).toNat % 16 = 0)
    (hk : ∀ r' m', AbiRegs (regs .x2) (updReg regs .x1 ret) r' →
      FrameW (W (updReg regs .x1 ret) m) m m' → env.Static m' →
      Post (updReg regs .x1 ret) m r' m' → rvIsa.SafeN p sp1Ctx G n Q ⟨⟨fn, pc + 1, rv, top⟩ :: rest, r', m'⟩) :
    rvIsa.SafeN p sp1Ctx G n Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ :=
  SafeN.call_contract hf hi h hc ⟨⟨by simp [updReg_apply], by simp [updReg_apply]⟩, hstack, hst, hpre, halign⟩
    fun r' m' ⟨ha, hfr, hs, hp⟩ => hk r' m' ha hfr hs hp

theorem mono_need (h : HoldsH env p f need Pre Post W) {need' : Nat} (hn : need ≤ need') :
    HoldsH env p f need' Pre Post W :=
  fun G n Q ret top rest regs m ⟨he, hs, hrest⟩ hk => h G n Q ret top rest regs m ⟨he, by omega, hrest⟩ hk

end HoldsH

end Rv64mc
