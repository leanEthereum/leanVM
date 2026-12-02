/-
  Rv64mc.CoreH.HoldsT

  `HoldsT` (`Core/HoldsT.lean`) over `EnvH` (`heap-framework.md` 5.3): `HoldsH`'s pre- and postcondition with the
  statement's machine, `WinOk` at every state and a stopping set, as `HoldsT` is `Holds`'s. Every combinator is
  re-proved over the write-set parameter `W`, not reused from `HoldsT` (review F1, R2-3).

  **`WindowsH`** is `Windows` with its three `NEXT` fields replaced:

  * `alloc_ge`, `alloc_aligned`: the allocator's static at or above the stack window's start, 8-aligned, so that with
    `EnvH.alloc_ok` (the static below `stackLimit`) and `AllocEnv.Fields` every field is an aligned word in a window
    (`WindowsH.alloc`);
  * `heap_ge`: the heap at or above the input and heap window's start (`heapEnd_le` is kept, as `alloc.top`).

  `WindowsH.after` needs only the code map kept: nothing in `WindowsH` reads memory but the code.

  ## Main definitions

  * `WindowsH`, `HoldsTH`

  ## Main results

  * `HoldsTH.call`, `HoldsTH.mono_need`, `HoldsTH.mono_stop`, `HoldsTH.mono_post`, `HoldsTH.mono_pre`
  * `HoldsTH.of_forall_frame`, `HoldsTH.of_forall`: a contract quantified over a ghost gives one whose precondition
    names it
  * `WindowsH.stack`, `stackObj`, `heap`, `heapObj`, `alloc`, `data`, `dataSub`, `noCodeAt`, `callee`, `after`
-/

import Rv64mc.CoreH.Holds
import Rv64mc.Core.HoldsT

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Sym Rv64mc.Heap Rv64mc.Heap.Llff

/-- **Where the windows lie**, over `EnvH`. -/
structure WindowsH (env : EnvH) (top : Word) (m : MachineState) : Prop where
  /-- The stack top at most the stack window's end. -/
  top_le : top.toNat ≤ 0xc0000000
  /-- The allocator's static at least the stack window's start, so the stack above it is in that window. -/
  alloc_ge : 0xa0000000 ≤ env.alloc.heap
  /-- The heap at least the input and heap window's start. -/
  heap_ge : 0x10000000 ≤ env.alloc.bottom
  /-- The heap's end at most the input and heap window's end. -/
  heapEnd_le : env.alloc.top ≤ 0x78000000
  /-- Every static data word in a window and aligned for an 8-byte load. -/
  data_ok : ∀ q ∈ env.data, inWindow q.1 8 = true ∧ q.1.toNat % 8 = 0
  /-- Every code word between the two windows, so a store in a window hits no code. -/
  code_within : CodeWithin 0x78000000 0xa0000000 m

namespace WindowsH

variable {env : EnvH} {top a : Word} {w : Nat} {m : MachineState}

/-- The stack limit is at least the stack window's start. -/
theorem stackLimit_ge (h : WindowsH env top m) : 0xa0000000 ≤ env.stackLimit.toNat := by
  have := env.stat_le_stack; have := h.alloc_ge; omega

/-- An access on the stack, from `stackLimit` to the stack window's end, is in a window. -/
theorem stackObj (h : WindowsH env top m) (hlo : env.stackLimit.toNat ≤ a.toNat) (hhi : a.toNat + w ≤ 0xc0000000) :
    inWindow a w = true := by
  have := h.stackLimit_ge
  exact inWindow_iff.2 <| .inr ⟨by omega, by omega⟩

/-- An access within the stack, between `stackLimit` and the stack top, is in a window. -/
theorem stack (h : WindowsH env top m) (hlo : env.stackLimit.toNat ≤ a.toNat) (hhi : a.toNat + w ≤ top.toNat) :
    inWindow a w = true :=
  h.stackObj hlo (by have := h.top_le; omega)

/-- An access from the input and heap window's start to the heap's end is in a window. -/
theorem heapObj (h : WindowsH env top m) (hlo : 0x10000000 ≤ a.toNat) (hhi : a.toNat + w ≤ env.alloc.top) :
    inWindow a w = true := by
  have := h.heapEnd_le
  exact inWindow_iff.2 <| .inl ⟨by omega, by omega⟩

/-- An access within the heap `[alloc.bottom, alloc.top)` is in a window. -/
theorem heap (h : WindowsH env top m) (hlo : env.alloc.bottom ≤ a.toNat) (hhi : a.toNat + w ≤ env.alloc.top) :
    inWindow a w = true :=
  h.heapObj (by have := h.heap_ge; omega) hhi

/-- An access within the allocator's static is in a window, below a stack top at least `stackLimit`. -/
theorem alloc (h : WindowsH env top m) (hs : env.stackLimit.toNat ≤ top.toNat) (hlo : env.alloc.heap ≤ a.toNat)
    (hhi : a.toNat + w ≤ env.alloc.heap + env.alloc.statSize) : inWindow a w = true := by
  have := env.stat_le_stack
  have := h.alloc_ge
  have := h.top_le
  exact inWindow_iff.2 <| .inr ⟨by omega, by omega⟩

/-- The allocator's static's field at offset `o` (one of `AllocEnv.Fields`' offsets) is an aligned word. -/
theorem alloc_field_aligned {o : Nat} (ho : o % 8 = 0) : (env.alloc.heap + o) % 8 = 0 := by
  have := env.alloc_fields.1; omega

/-- A static data word is in a window. -/
theorem data (h : WindowsH env top m) {q : Word × Word} (hq : q ∈ env.data) : inWindow q.1 8 = true :=
  (h.data_ok q hq).1

/-- An access within a static data word is in a window. -/
theorem dataSub (h : WindowsH env top m) {q : Word × Word} (hq : q ∈ env.data) (hlo : q.1.toNat ≤ a.toNat)
    (hhi : a.toNat + w ≤ q.1.toNat + 8) : inWindow a w = true := by
  have := inWindow_iff.1 (h.data hq)
  exact inWindow_iff.2 (by omega)

/-- **A store in a window hits no code.** -/
theorem noCodeAt (h : WindowsH env top m) (ha : inWindow a w = true) (hw : 0 < w) :
    RiscvZkvm.Rv64.noCodeAt m a w = true := by
  have := inWindow_iff.1 ha
  exact noCodeAt_of_codeWithin h.code_within a w hw (by omega) (by omega)

/-- At a callee's entry, with a stack top no higher. -/
theorem callee {top' : Word} (h : WindowsH env top m) (ht : top'.toNat ≤ top.toNat) : WindowsH env top' m :=
  { h with top_le := by have := h.top_le; omega }

/-- After a call or a store that keeps the code. -/
theorem after {m' : MachineState} (h : WindowsH env top m) (hc : m'.code = m.code) : WindowsH env top m' :=
  { h with code_within := fun a ha => h.code_within a (by rw [← hc]; exact ha) }

end WindowsH

/-! ## The contract -/

namespace HoldsTH

/-- The precondition of `HoldsTH`: `HoldsH`'s, and where the windows lie. -/
def pre (env : EnvH) (need : Nat) (Pre : (Reg → Word) → MachineState → Prop) (ret top : Word)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  HoldsH.pre env need Pre ret top regs m ∧ WindowsH env top m

/-- The postcondition of `HoldsTH`: `HoldsH`'s, and the code map kept. -/
def post (env : EnvH) (Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop)
    (W : (Reg → Word) → MachineState → Word → Prop) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  HoldsH.post env Post W ret top regs m r' m' ∧ m'.code = m.code

end HoldsTH

/-- **The total contract of function `i` of `p` over `EnvH`**: from its entry with `Pre`, the calling convention's
precondition, `need` bytes of stack and the windows where `WindowsH` says, every load and store in a window, the run
either returns, with `Post`, the calling convention, every word outside `W` kept, `env.Static` and the code map
kept, or ends the run at the halting `ECALL` with a nonempty stack and `Stop`. -/
def HoldsTH (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (need : Nat)
    (Pre : (Reg → Word) → MachineState → Prop)
    (Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop)
    (W : (Reg → Word) → MachineState → Word → Prop)
    (Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop := fun _ _ _ _ => False) : Prop :=
  rvIsa.TContract p stmtCtx (WinOk p) i (HoldsTH.pre env need Pre) (HoldsTH.post env Post W)
    (fun _ _ regs m r' m' => Stop regs m r' m')

namespace HoldsTH

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {f : Nat} {need : Nat}
  {Pre : (Reg → Word) → MachineState → Prop}
  {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
  {W : (Reg → Word) → MachineState → Word → Prop}
  {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}

theorem contract (h : HoldsTH env p f need Pre Post W Stop) :
    rvIsa.TContract p stmtCtx (WinOk p) f (HoldsTH.pre env need Pre) (HoldsTH.post env Post W)
      (fun _ _ regs m r' m' => Stop regs m r' m') := h

/-- **A call through a total contract** over `EnvH`. -/
theorem call (h : HoldsTH env p f need Pre Post W Stop) {fn pc : Nat} {fd : Lfundef (Op Reg) Reg}
    {ret rv top : Word} {tgt : Target Reg} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {Q : State rvIsa → Prop} (hf : p[fn]? = some fd) (hi : fd.body[pc]? = some (.Lcall ret tgt))
    (hc : rvIsa.callee p regs tgt = some f) (hstack : env.stackLimit.toNat + need ≤ (regs .x2).toNat)
    (hst : env.Static m) (hpre : Pre (updReg regs .x1 ret) m)
    (halign : (regs .x2).toNat % 16 = 0) (hwin : WindowsH env (regs .x2) m)
    (hstop : ∀ fr st r' m', Stop (updReg regs .x1 ret) m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', AbiRegs (regs .x2) (updReg regs .x1 ret) r' →
      FrameW (W (updReg regs .x1 ret) m) m m' → env.Static m' → m'.code = m.code →
      Post (updReg regs .x1 ret) m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc + 1, rv, top⟩ :: rest, r', m'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ :=
  Total.call_contract hf hi h hc (WinOk.of_ne hf hi nofun)
    ⟨⟨⟨by simp [updReg_apply], by simp [updReg_apply]⟩, hstack, hst, hpre, halign⟩, hwin⟩
    hstop fun r' m' ⟨⟨ha, hfr, hs, hp⟩, hc⟩ => hk r' m' ha hfr hs hc hp

/-- **More stack than a contract needs is enough.** -/
theorem mono_need (h : HoldsTH env p f need Pre Post W Stop) {need' : Nat} (hn : need ≤ need') :
    HoldsTH env p f need' Pre Post W Stop :=
  fun Q ret top rest regs m ⟨⟨he, hs, hrest⟩, hw⟩ hstop hk =>
    h Q ret top rest regs m ⟨⟨he, by omega, hrest⟩, hw⟩ hstop hk

/-- **A larger stopping set**, where the precondition holds. -/
theorem mono_stop (h : HoldsTH env p f need Pre Post W Stop)
    {Stop' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (hs : ∀ regs m r' m', Pre regs m → Stop regs m r' m' → Stop' regs m r' m') :
    HoldsTH env p f need Pre Post W Stop' :=
  Isa.TContract.mono h (fun _ _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp)
    fun _ _ _ _ _ _ hp hst => hs _ _ _ _ hp.1.2.2.2.1 hst

/-- **A weaker postcondition and a larger write set**, where the precondition holds. -/
theorem mono_post (h : HoldsTH env p f need Pre Post W Stop)
    {Post' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {W' : (Reg → Word) → MachineState → Word → Prop}
    (hp : ∀ regs m r' m', Pre regs m → Post regs m r' m' → Post' regs m r' m')
    (hW : ∀ regs m a, Pre regs m → W regs m a → W' regs m a) :
    HoldsTH env p f need Pre Post' W' Stop :=
  Isa.TContract.mono h (fun _ _ _ _ hp => hp)
    (fun _ _ regs m r' m' hpre ⟨⟨ha, hf, hs, hq⟩, hc⟩ =>
      ⟨⟨ha, hf.mono (hW regs m · hpre.1.2.2.2.1), hs, hp regs m r' m' hpre.1.2.2.2.1 hq⟩, hc⟩)
    fun _ _ _ _ _ _ _ hst => hst

/-- **A contract for every ghost `x` gives one whose precondition names some `x`**, the postcondition and the write
set weakened together (the weakening reads the frame). The windows are available to the weakening. -/
theorem of_forall_frame {X : Type} {Pre : X → (Reg → Word) → MachineState → Prop}
    {Post Stop : X → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {W : X → (Reg → Word) → MachineState → Word → Prop} {Pre' : (Reg → Word) → MachineState → Prop}
    {Post' Stop' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {W' : (Reg → Word) → MachineState → Word → Prop}
    (h : ∀ x, HoldsTH env p f need (Pre x) (Post x) (W x) (Stop x))
    (hc : ∀ top regs m, WindowsH env top m → Pre' regs m → ∃ x, Pre x regs m ∧
      (∀ r' m', FrameW (W x regs m) m m' → Post x regs m r' m' → Post' regs m r' m' ∧ FrameW (W' regs m) m m') ∧
      (∀ r' m', Stop x regs m r' m' → Stop' regs m r' m')) :
    HoldsTH env p f need Pre' Post' W' Stop' := by
  intro Q ret top rest regs m ⟨⟨he, hs, hst, hP, hal⟩, hw⟩ hstop hk
  obtain ⟨x, hx, hpo, hS⟩ := hc top regs m hw hP
  exact h x Q ret top rest regs m ⟨⟨he, hs, hst, hx, hal⟩, hw⟩
    (fun fr st r' m' hs' ha => hstop fr st r' m' (hS r' m' hs') ha)
    fun r' m' ⟨⟨ha, hf, hs', hq⟩, hc'⟩ => by
      obtain ⟨hq', hf'⟩ := hpo r' m' hf hq
      exact hk r' m' ⟨⟨ha, hf', hs', hq'⟩, hc'⟩

/-- **A stronger precondition.** -/
theorem mono_pre (h : HoldsTH env p f need Pre Post W Stop) {Pre' : (Reg → Word) → MachineState → Prop}
    (hp : ∀ regs m, Pre' regs m → Pre regs m) : HoldsTH env p f need Pre' Post W Stop :=
  Isa.TContract.mono h
    (fun _ _ _ _ ⟨⟨he, hs, hst, hpr, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hp _ _ hpr, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ hq => hq) fun _ _ _ _ _ _ _ hs => hs

/-- **A contract for every ghost `x` gives one whose precondition names some `x`**, with that `x`'s postcondition,
write set and stop weakened to ones that do not mention it. The windows are available to the weakening. -/
theorem of_forall {X : Type} {Pre : X → (Reg → Word) → MachineState → Prop}
    {Post Stop : X → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {W : X → (Reg → Word) → MachineState → Word → Prop} {Pre' : (Reg → Word) → MachineState → Prop}
    {Post' Stop' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {W' : (Reg → Word) → MachineState → Word → Prop}
    (h : ∀ x, HoldsTH env p f need (Pre x) (Post x) (W x) (Stop x))
    (hc : ∀ top regs m, WindowsH env top m → Pre' regs m → ∃ x, Pre x regs m ∧
      (∀ r' m', Post x regs m r' m' → Post' regs m r' m') ∧ (∀ a, W x regs m a → W' regs m a) ∧
      (∀ r' m', Stop x regs m r' m' → Stop' regs m r' m')) :
    HoldsTH env p f need Pre' Post' W' Stop' :=
  of_forall_frame h fun top regs m hw hP =>
    let ⟨x, hx, hpo, hW, hS⟩ := hc top regs m hw hP
    ⟨x, hx, fun r' m' hf hq => ⟨hpo r' m' hq, hf.mono hW⟩, hS⟩

end HoldsTH

/-! ## Axioms -/

/-- info: 'Rv64mc.HoldsTH.mono_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HoldsTH.mono_pre

/-- info: 'Rv64mc.HoldsTH.of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HoldsTH.of_forall

end Rv64mc
