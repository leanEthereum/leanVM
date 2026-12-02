/-
  Rv64mc.CoreH.Contract

  A heap-using function's two contracts in `heap-framework.md` 5.4's shape, over `HoldsTH`.

  * **`ContractH`, no abort**: for every ghost live set `live`, owned blocks `own` and top bound `τ`, from `Pre`,
    `HeapPre` (the ghost allocator in memory, `own` in use, the top at most `τ`) and `Room` for the peak `P`, the call
    returns with `HeapPost` at drift `D` (some ghost allocator in memory whose live set is a `PostRel` of `live`, and
    `Post` of it) and writes only `HeapW`: its stack, `Out`, the allocator's static and the heap outside the blocks it
    must keep (`Prot live own`). `Pre` reads `live`, `own` and `τ` (review R1-2): a contract that consumes a block its
    arguments name says there that the block is owned.
  * **`ContractTH`, total**: the same without `Room`, allowed to stop with `HeapStop` (`ABORT` only without room).
    Sort-loop regions (`Bytecode::new`) get only `ContractH` (review F1, R2-4): `main` enters `Bytecode::new` on the
    fresh heap, where `Room` holds.
  * **`ScopedH`, `ScopedTH`, a callee that frees what it allocates**: `ContractH`/`ContractTH` owning nothing, at
    drift `0`, the live set returned the entry's (`live' = live`), stopping only with `HeapStop` at its peak. Its call
    (`ScopedTH.call`) hands the caller back its own ghost: the same live set, the top still at most `τ`.
  * **`ContractXTH`, `ScopedXTH`, exact stops**: a function that may panic on inputs meeting `Pre` (an index out of
    bounds on announced data) stops with `a0 = 2` exactly without `Room` or where the Model fails on its arguments
    (`Fail`). Every `ContractTH` is one for any `Fail` (`ContractTH.toXTH`), and one is a `ContractTH` where `Fail`
    holds only without `Room` (`ContractXTH.toTH`).

  **No abort under `Room`** (`ContractTH.toH`, `ScopedTH.toH`, `ContractXTH.toH`, `ScopedXTH.toH`): `HeapStop` cannot
  fire with room for the peak, nor the exact stop where moreover the Model does not fail.

  `Post live own τ regs m r' m' live'` is the function's relation to its result; a contract that returns or regrows a
  buffer says there that the buffer is fresh or recycled (`b ∉ live ∨ b ∈ own`, review F1, R2-1), so that a caller can
  hand it to a later call (`HeapPost.trans`'s side condition).

  **Calls** (`ContractTH.call`, `ContractH.call`, `ScopedTH.call`, `ScopedH.call`): from the caller's ghost allocator
  in memory (`AllocAt`), the owned blocks in use, the top at most `τ` and the callee's `Pre`, the continuation receives
  the allocator in memory on return, the composed `PostRel`, the callee's `Post`, its frame as a `FrameW` and the rest
  of `HoldsTH`'s post; the callee's `HeapStop` is discharged into the caller's at a peak at least as high
  (`HeapStop.mono`).

  ## Main definitions

  * `HeapW`, `ContractH`, `ContractTH`, `ContractXTH`, `ScopedH`, `ScopedTH`, `ScopedXTH`, `AbortsH`, `HaltH`

  ## Main results

  * `HeapW.stack`, `HeapW.out`, `HeapW.static`: what the write set contains
  * `HeapW.keeps`: a word outside the heap, the allocator's static, the stack and `Out` is kept
  * `HeapW.static_apart`: the write set misses the static data where `Out` does
  * `HeapW.mono_own`: a write set owning more is larger
  * `HeapStop.mono`, `GhostOk.bottom_le_hi`
  * `ContractTH.toH`, `ScopedTH.toH`, `ContractXTH.toH`, `ScopedXTH.toH`, `ContractTH.toXTH`, `ScopedTH.toXTH`,
    `ContractXTH.toTH`, `ScopedXTH.toTH`
  * `ContractTH.call`, `ContractH.call`, `ScopedTH.call`, `ScopedH.call`, `ContractXTH.call`, `ScopedXTH.call`
-/

import Rv64mc.CoreH.HoldsT
import Rv64mc.Heap.Ghost

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff

/-- **A heap contract's write set**: its stack below the entry `sp`, `Out`, the allocator's static, and the heap
outside the blocks in use at entry that it does not own (`MayWriteH`). -/
def HeapW (env : EnvH) (live own : List Hole) (Out : (Reg → Word) → MachineState → Word → Prop)
    (regs : Reg → Word) (m : MachineState) : Word → Prop :=
  MayWriteH env.stackLimit env.alloc live own (regs .x2) (Out regs m)

/-- **The no-abort contract** of a function with peak `P` and drift `D`. -/
def ContractH (env : EnvH) (p : Lprog (Op Reg) Reg) (f need : Nat)
    (Pre : List Hole → List Hole → Nat → (Reg → Word) → MachineState → Prop)
    (Post : List Hole → List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → List Hole →
      Prop)
    (Out : (Reg → Word) → MachineState → Word → Prop) (P D : (Reg → Word) → MachineState → Nat) : Prop :=
  ∀ live own τ, HoldsTH env p f need
    (fun regs m => Pre live own τ regs m ∧ HeapPre env.alloc live own τ m ∧ Room env.alloc τ (P regs m))
    (fun regs m r' m' => HeapPost env.alloc live own τ (D regs m) (Post live own τ regs m r' m') m')
    (HeapW env live own Out)

/-- **The total contract**: `ContractH` without `Room`, stopping with `HeapStop` (`ABORT` only without room). -/
def ContractTH (env : EnvH) (p : Lprog (Op Reg) Reg) (f need : Nat)
    (Pre : List Hole → List Hole → Nat → (Reg → Word) → MachineState → Prop)
    (Post : List Hole → List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → List Hole →
      Prop)
    (Out : (Reg → Word) → MachineState → Word → Prop) (P D : (Reg → Word) → MachineState → Nat) : Prop :=
  ∀ live own τ, HoldsTH env p f need
    (fun regs m => Pre live own τ regs m ∧ HeapPre env.alloc live own τ m)
    (fun regs m r' m' => HeapPost env.alloc live own τ (D regs m) (Post live own τ regs m r' m') m')
    (HeapW env live own Out) (fun regs m r' m' => HeapStop env.alloc τ (P regs m) regs m r' m')

/-- **The total contract with exact stops**: `ContractTH` whose run may also stop (`a0 = 2`) where `Fail`, the
Model's failure on the arguments, holds; it stops only without `Room` for `P` or there. -/
def ContractXTH (env : EnvH) (p : Lprog (Op Reg) Reg) (f need : Nat)
    (Pre : List Hole → List Hole → Nat → (Reg → Word) → MachineState → Prop)
    (Post : List Hole → List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → List Hole →
      Prop)
    (Out : (Reg → Word) → MachineState → Word → Prop) (P D : (Reg → Word) → MachineState → Nat)
    (Fail : List Hole → List Hole → Nat → (Reg → Word) → MachineState → Prop) : Prop :=
  ∀ live own τ, HoldsTH env p f need
    (fun regs m => Pre live own τ regs m ∧ HeapPre env.alloc live own τ m)
    (fun regs m r' m' => HeapPost env.alloc live own τ (D regs m) (Post live own τ regs m r' m') m')
    (HeapW env live own Out)
    (fun regs m r' _ => r' .x10 = 2 ∧ (¬ Room env.alloc τ (P regs m) ∨ Fail live own τ regs m))

namespace HeapW

variable {env : EnvH} {live own : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop}
  {regs : Reg → Word} {m : MachineState} {a : Word}

theorem stack (hlo : env.stackLimit.toNat ≤ a.toNat) (hhi : a.toNat < (regs .x2).toNat) :
    HeapW env live own Out regs m a :=
  Or.inl ⟨hlo, hhi⟩

theorem out (h : Out regs m a) : HeapW env live own Out regs m a := Or.inr (Or.inl h)

theorem static (hlo : env.alloc.heap ≤ a.toNat) (hhi : a.toNat < env.alloc.heap + env.alloc.statSize) :
    HeapW env live own Out regs m a :=
  Or.inr (Or.inr (Or.inl ⟨hlo, hhi⟩))

/-- A free byte of the heap, in no block in use at entry. -/
theorem free (hlo : env.alloc.bottom ≤ a.toNat) (hhi : a.toNat < env.alloc.top)
    (hf : ∀ b ∈ live, ¬ b.Mem a.toNat) : HeapW env live own Out regs m a :=
  Or.inr (Or.inr (Or.inr ⟨hlo, hhi, fun ⟨b, hb, _, hm⟩ => hf b hb hm⟩))

/-- A byte of an owned block. -/
theorem owned (hlo : env.alloc.bottom ≤ a.toNat) (hhi : a.toNat < env.alloc.top)
    (hf : ∀ b ∈ live, b.Mem a.toNat → b ∈ own) : HeapW env live own Out regs m a :=
  Or.inr (Or.inr (Or.inr ⟨hlo, hhi, fun ⟨b, hb, hbo, hm⟩ => hbo (hf b hb hm)⟩))

/-- **What a heap contract's frame keeps outside the heap**: the caller's stack, the static data, the input. -/
theorem keeps {m' : MachineState} (h : FrameW (HeapW env live own Out regs m) m m')
    (hs : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat)) (ho : ¬ Out regs m a)
    (hh : a.toNat < env.alloc.bottom ∨ env.alloc.top ≤ a.toNat)
    (hst : a.toNat < env.alloc.heap ∨ env.alloc.heap + env.alloc.statSize ≤ a.toNat) :
    m'.getMem a = m.getMem a :=
  FrameH.keeps h hs ho hh hst

/-- **The write set misses the static data** where `Out` does. -/
theorem static_apart (hO : ∀ a, Out regs m a → a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat)
    (hw : HeapW env live own Out regs m a) : a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat := by
  have hl := env.layout
  have ho := env.alloc_ok.2.2.2.2
  rcases hw with h | h | h | h
  · omega
  · exact hO a h
  · omega
  · omega

/-- **A write set owning more is larger.** -/
theorem mono_own {own' : List Hole} (ho : ∀ b ∈ own, b ∈ own') (h : HeapW env live own Out regs m a) :
    HeapW env live own' Out regs m a := by
  rcases h with h | h | h | ⟨h₁, h₂, hp⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨h₁, h₂, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, hb, fun h => hbo (ho b h), hm⟩⟩))

end HeapW

/-! ## A callee that frees what it allocates -/

/-- **The scoped no-abort contract**: `ContractH` owning nothing, at drift `0`, the live set returned the entry's.
`Pre` and `Post` read the live set and `τ`. -/
def ScopedH (env : EnvH) (p : Lprog (Op Reg) Reg) (f need : Nat)
    (Pre : List Hole → Nat → (Reg → Word) → MachineState → Prop)
    (Post : List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop)
    (Out : (Reg → Word) → MachineState → Word → Prop) (P : (Reg → Word) → MachineState → Nat) : Prop :=
  ContractH env p f need (fun live own τ regs m => own = [] ∧ Pre live τ regs m)
    (fun live _ τ regs m r' m' live' => live' = live ∧ Post live τ regs m r' m') Out P fun _ _ => 0

/-- **The scoped total contract**: `ScopedH` without `Room`, stopping with `HeapStop` at its peak. -/
def ScopedTH (env : EnvH) (p : Lprog (Op Reg) Reg) (f need : Nat)
    (Pre : List Hole → Nat → (Reg → Word) → MachineState → Prop)
    (Post : List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop)
    (Out : (Reg → Word) → MachineState → Word → Prop) (P : (Reg → Word) → MachineState → Nat) : Prop :=
  ContractTH env p f need (fun live own τ regs m => own = [] ∧ Pre live τ regs m)
    (fun live _ τ regs m r' m' live' => live' = live ∧ Post live τ regs m r' m') Out P fun _ _ => 0

/-- **The scoped total contract with exact stops**: `ScopedTH` whose run may also stop (`a0 = 2`) where `Fail`, the
Model's failure on the arguments, holds. -/
def ScopedXTH (env : EnvH) (p : Lprog (Op Reg) Reg) (f need : Nat)
    (Pre : List Hole → Nat → (Reg → Word) → MachineState → Prop)
    (Post : List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop)
    (Out : (Reg → Word) → MachineState → Word → Prop) (P : (Reg → Word) → MachineState → Nat)
    (Fail : List Hole → Nat → (Reg → Word) → MachineState → Prop) : Prop :=
  ContractXTH env p f need (fun live own τ regs m => own = [] ∧ Pre live τ regs m)
    (fun live _ τ regs m r' m' live' => live' = live ∧ Post live τ regs m r' m') Out P (fun _ _ => 0)
    fun live _ τ regs m => Fail live τ regs m

/-- **A callee that ends the run**: from any state, it never returns and stops only with `a0 = 2` (the panic
handler's `halt(ABORT)`), needing `need` bytes of stack. -/
def AbortsH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) (fun _ _ _ _ => False) (fun _ _ _ => False) (fun _ _ r' _ => r' .x10 = 2)

/-- **`halt`**: it never returns, and ends the run with `a0 = 2`, at no stack. -/
abbrev HaltH (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) : Prop := AbortsH env p i 0

/-! ## Calls -/

/-- **A callee's abort is the caller's**, at a peak at least as high above the caller's bound. -/
theorem HeapStop.mono {ae : AllocEnv} {τ P τ₀ P₀ : Nat} {regs regs₀ r' : Reg → Word} {m m₀ m' : MachineState}
    (h : HeapStop ae τ P regs m r' m') (hP : τ + P ≤ τ₀ + P₀) : HeapStop ae τ₀ P₀ regs₀ m₀ r' m' :=
  ⟨h.1, fun hr => h.2 (by unfold Room at hr ⊢; omega)⟩

/-- The top of a heap is at least its bottom. -/
theorem GhostOk.bottom_le_hi {ae : AllocEnv} {h : LHeap} {live : List Hole} (hg : GhostOk ae h live)
    (hbt : ae.bottom ≤ ae.top) : h.list.bottom ≤ h.list.hi := by
  obtain ⟨hb, ht, hc, -⟩ := hg
  unfold HoleList.hi topOf
  rcases hl : h.list.holes.getLast? with _ | g
  · simp only; omega
  · simp only
    have := (hc.hole g (List.mem_of_getLast? hl)).2.2.2.1
    split <;> omega

/-- **The top kept** by a call returning the live set it was entered with. -/
theorem GhostOk.hi_le_of_same {ae : AllocEnv} {h h' : LHeap} {live : List Hole} (hg : GhostOk ae h live)
    (hg' : GhostOk ae h' live) (hbt : ae.bottom ≤ ae.top) : h'.list.hi ≤ h.list.hi := by
  refine hg'.2.2.1.hi_le ?_ ?_ fun b hb => hg.2.2.1.stop_le_hi hb
  · rw [hg'.1, ← hg.1]; exact GhostOk.bottom_le_hi hg hbt
  · rw [hg'.2.1, ← hg.2.1]; exact hg.2.2.1.hi_le_top

/-! ## No abort, and exact stops -/

section Conversions

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {f need : Nat} {Out : (Reg → Word) → MachineState → Word → Prop}
  {P D : (Reg → Word) → MachineState → Nat}
  {Pre : List Hole → List Hole → Nat → (Reg → Word) → MachineState → Prop}
  {Post : List Hole → List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → List Hole →
    Prop}
  {Fail : List Hole → List Hole → Nat → (Reg → Word) → MachineState → Prop}
  {Pre₁ : List Hole → Nat → (Reg → Word) → MachineState → Prop}
  {Post₁ : List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
  {Fail₁ : List Hole → Nat → (Reg → Word) → MachineState → Prop}

/-- **Under `Room` the total contract never stops**: it is the no-abort contract. -/
theorem ContractTH.toH (h : ContractTH env p f need Pre Post Out P D) : ContractH env p f need Pre Post Out P D :=
  fun live own τ => ((h live own τ).mono_pre fun _ _ hp => ⟨hp.1, hp.2.1⟩).mono_stop
    fun _ _ _ _ hp hs => hs.2 hp.2.2

/-- **Under `Room` the scoped total contract never stops.** -/
theorem ScopedTH.toH (h : ScopedTH env p f need Pre₁ Post₁ Out P) : ScopedH env p f need Pre₁ Post₁ Out P :=
  ContractTH.toH h

/-- **Under `Room`, where the Model does not fail, the exact-stop contract never stops**: the no-abort contract whose
precondition adds `¬ Fail`. -/
theorem ContractXTH.toH (h : ContractXTH env p f need Pre Post Out P D Fail) :
    ContractH env p f need (fun live own τ regs m => Pre live own τ regs m ∧ ¬ Fail live own τ regs m) Post Out P D :=
  fun live own τ => ((h live own τ).mono_pre fun _ _ hp => ⟨hp.1.1, hp.2.1⟩).mono_stop
    fun _ _ _ _ hp hs => hs.2.elim (· hp.2.2) hp.1.2

/-- **Under `Room`, where the Model does not fail, the scoped exact-stop contract never stops.** -/
theorem ScopedXTH.toH (h : ScopedXTH env p f need Pre₁ Post₁ Out P Fail₁) :
    ScopedH env p f need (fun live τ regs m => Pre₁ live τ regs m ∧ ¬ Fail₁ live τ regs m) Post₁ Out P :=
  fun live own τ => ((ContractXTH.toH h) live own τ).mono_pre fun _ _ hp => ⟨⟨⟨hp.1.1, hp.1.2.1⟩, hp.1.2.2⟩, hp.2⟩

/-- **A total contract has exact stops for any `Fail`**: its stop is one. -/
theorem ContractTH.toXTH (h : ContractTH env p f need Pre Post Out P D) :
    ContractXTH env p f need Pre Post Out P D Fail :=
  fun live own τ => (h live own τ).mono_stop fun _ _ _ _ _ hs => ⟨hs.1, .inl hs.2⟩

/-- **A scoped total contract has exact stops for any `Fail`.** -/
theorem ScopedTH.toXTH (h : ScopedTH env p f need Pre₁ Post₁ Out P) : ScopedXTH env p f need Pre₁ Post₁ Out P Fail₁ :=
  ContractTH.toXTH h

/-- **An exact-stop contract is a total contract** where the Model fails only without `Room` (in particular where
`Pre` excludes `Fail`). -/
theorem ContractXTH.toTH (h : ContractXTH env p f need Pre Post Out P D Fail)
    (hF : ∀ live own τ regs m, Pre live own τ regs m → HeapPre env.alloc live own τ m → Fail live own τ regs m →
      ¬ Room env.alloc τ (P regs m)) : ContractTH env p f need Pre Post Out P D :=
  fun live own τ => (h live own τ).mono_stop fun _ _ _ _ hp hs =>
    ⟨hs.1, hs.2.elim id (hF live own τ _ _ hp.1 hp.2)⟩

/-- **A scoped exact-stop contract is a scoped total contract** where the Model fails only without `Room`. -/
theorem ScopedXTH.toTH (h : ScopedXTH env p f need Pre₁ Post₁ Out P Fail₁)
    (hF : ∀ live τ regs m, Pre₁ live τ regs m → HeapPre env.alloc live [] τ m → Fail₁ live τ regs m →
      ¬ Room env.alloc τ (P regs m)) : ScopedTH env p f need Pre₁ Post₁ Out P :=
  ContractXTH.toTH h fun live _ τ _ _ hp hh => by obtain ⟨rfl, hp⟩ := hp; exact hF live τ _ _ hp hh

end Conversions

section Calls

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {f need : Nat} {Out : (Reg → Word) → MachineState → Word → Prop}
  {P : (Reg → Word) → MachineState → Nat} {live own : List Hole} {τ : Nat} {g : LHeap}
  {fn pc : Nat} {fd : Lfundef (Op Reg) Reg} {ret rv top : Word} {tgt : Target Reg} {rest : List Frame}
  {regs : Reg → Word} {m : MachineState} {Q : State rvIsa → Prop}

/-- **A call through a total heap contract**: from the caller's ghost allocator `g` in memory with `live` in use,
`own` among them and the top at most `τ`, the continuation receives the allocator on return, the `PostRel`, the
callee's `Post`, its frame and the rest of `HoldsTH`'s post; the callee's `HeapStop` is the caller's `Q`. -/
theorem ContractTH.call
    {Pre : List Hole → List Hole → Nat → (Reg → Word) → MachineState → Prop}
    {Post : List Hole → List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → List Hole →
      Prop} {D : (Reg → Word) → MachineState → Nat}
    (h : ContractTH env p f need Pre Post Out P D) (hf : p[fn]? = some fd)
    (hi : fd.body[pc]? = some (.Lcall ret tgt)) (hc : rvIsa.callee p regs tgt = some f)
    (hstack : env.stackLimit.toNat + need ≤ (regs .x2).toNat) (hst : env.Static m)
    (halign : (regs .x2).toNat % 16 = 0) (hwin : WindowsH env (regs .x2) m)
    (hA : AllocAt env.alloc m g live) (hown : ∀ b ∈ own, b ∈ live) (hτ : g.list.hi ≤ τ)
    (hpre : Pre live own τ (updReg regs .x1 ret) m)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (P (updReg regs .x1 ret) m) (updReg regs .x1 ret) m r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m' g' live', AllocAt env.alloc m' g' live' →
      PostRel live own τ (D (updReg regs .x1 ret) m) live' → Post live own τ (updReg regs .x1 ret) m r' m' live' →
      AbiRegs (regs .x2) (updReg regs .x1 ret) r' → FrameW (HeapW env live own Out (updReg regs .x1 ret) m) m m' →
      env.Static m' → m'.code = m.code → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc + 1, rv, top⟩ :: rest, r', m'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ :=
  (h live own τ).call hf hi hc hstack hst ⟨hpre, g, hA, hown, hτ⟩ halign hwin hstop
    fun r' m' ha hfr hs hcd ⟨g', live', hA', hr, hpo⟩ => hk r' m' g' live' hA' hr hpo ha hfr hs hcd

/-- **A call through a no-abort heap contract**: `ContractTH.call` with `Room` for the callee's peak, and no stop. -/
theorem ContractH.call
    {Pre : List Hole → List Hole → Nat → (Reg → Word) → MachineState → Prop}
    {Post : List Hole → List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → List Hole →
      Prop} {D : (Reg → Word) → MachineState → Nat}
    (h : ContractH env p f need Pre Post Out P D) (hf : p[fn]? = some fd)
    (hi : fd.body[pc]? = some (.Lcall ret tgt)) (hc : rvIsa.callee p regs tgt = some f)
    (hstack : env.stackLimit.toNat + need ≤ (regs .x2).toNat) (hst : env.Static m)
    (halign : (regs .x2).toNat % 16 = 0) (hwin : WindowsH env (regs .x2) m)
    (hA : AllocAt env.alloc m g live) (hown : ∀ b ∈ own, b ∈ live) (hτ : g.list.hi ≤ τ)
    (hpre : Pre live own τ (updReg regs .x1 ret) m) (hroom : Room env.alloc τ (P (updReg regs .x1 ret) m))
    (hk : ∀ r' m' g' live', AllocAt env.alloc m' g' live' →
      PostRel live own τ (D (updReg regs .x1 ret) m) live' → Post live own τ (updReg regs .x1 ret) m r' m' live' →
      AbiRegs (regs .x2) (updReg regs .x1 ret) r' → FrameW (HeapW env live own Out (updReg regs .x1 ret) m) m m' →
      env.Static m' → m'.code = m.code → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc + 1, rv, top⟩ :: rest, r', m'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ :=
  (h live own τ).call hf hi hc hstack hst ⟨hpre, ⟨g, hA, hown, hτ⟩, hroom⟩ halign hwin (fun _ _ _ _ h => h.elim)
    fun r' m' ha hfr hs hcd ⟨g', live', hA', hr, hpo⟩ => hk r' m' g' live' hA' hr hpo ha hfr hs hcd

/-- **A call through an exact-stop heap contract**: `ContractTH.call`, the callee's exact stop handed to the
caller's `Q`. -/
theorem ContractXTH.call
    {Pre : List Hole → List Hole → Nat → (Reg → Word) → MachineState → Prop}
    {Post : List Hole → List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → List Hole →
      Prop} {D : (Reg → Word) → MachineState → Nat}
    {Fail : List Hole → List Hole → Nat → (Reg → Word) → MachineState → Prop}
    (h : ContractXTH env p f need Pre Post Out P D Fail) (hf : p[fn]? = some fd)
    (hi : fd.body[pc]? = some (.Lcall ret tgt)) (hc : rvIsa.callee p regs tgt = some f)
    (hstack : env.stackLimit.toNat + need ≤ (regs .x2).toNat) (hst : env.Static m)
    (halign : (regs .x2).toNat % 16 = 0) (hwin : WindowsH env (regs .x2) m)
    (hA : AllocAt env.alloc m g live) (hown : ∀ b ∈ own, b ∈ live) (hτ : g.list.hi ≤ τ)
    (hpre : Pre live own τ (updReg regs .x1 ret) m)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧
      (¬ Room env.alloc τ (P (updReg regs .x1 ret) m) ∨ Fail live own τ (updReg regs .x1 ret) m) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m' g' live', AllocAt env.alloc m' g' live' →
      PostRel live own τ (D (updReg regs .x1 ret) m) live' → Post live own τ (updReg regs .x1 ret) m r' m' live' →
      AbiRegs (regs .x2) (updReg regs .x1 ret) r' → FrameW (HeapW env live own Out (updReg regs .x1 ret) m) m m' →
      env.Static m' → m'.code = m.code → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc + 1, rv, top⟩ :: rest, r', m'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ :=
  (h live own τ).call hf hi hc hstack hst ⟨hpre, g, hA, hown, hτ⟩ halign hwin hstop
    fun r' m' ha hfr hs hcd ⟨g', live', hA', hr, hpo⟩ => hk r' m' g' live' hA' hr hpo ha hfr hs hcd

variable {Pre : List Hole → Nat → (Reg → Word) → MachineState → Prop}
  {Post : List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}

/-- **A call through a scoped total contract**: the caller's ghost comes back with the same live set and the top
still at most `τ`; the callee's abort is the caller's `HeapStop` at a peak at least as high (`τ₀`, `P₀`). -/
theorem ScopedTH.call (h : ScopedTH env p f need Pre Post Out P) (hf : p[fn]? = some fd)
    (hi : fd.body[pc]? = some (.Lcall ret tgt)) (hc : rvIsa.callee p regs tgt = some f)
    (hstack : env.stackLimit.toNat + need ≤ (regs .x2).toNat) (hst : env.Static m)
    (halign : (regs .x2).toNat % 16 = 0) (hwin : WindowsH env (regs .x2) m)
    (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ) (hpre : Pre live τ (updReg regs .x1 ret) m)
    {τ₀ P₀ : Nat} {regs₀ : Reg → Word} {m₀ : MachineState} (hP : τ + P (updReg regs .x1 ret) m ≤ τ₀ + P₀)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ₀ P₀ regs₀ m₀ r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m' g', AllocAt env.alloc m' g' live → g'.list.hi ≤ τ → Post live τ (updReg regs .x1 ret) m r' m' →
      AbiRegs (regs .x2) (updReg regs .x1 ret) r' → FrameW (HeapW env live [] Out (updReg regs .x1 ret) m) m m' →
      env.Static m' → m'.code = m.code → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc + 1, rv, top⟩ :: rest, r', m'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ :=
  ContractTH.call (own := []) h hf hi hc hstack hst halign hwin hA (by simp) hτ ⟨rfl, hpre⟩
    (fun fr st r' m' hs ha => hstop fr st r' m' (HeapStop.mono hs hP) ha)
    fun r' m' g' live' hA' _ ⟨hl, hpo⟩ => by
      subst hl
      exact hk r' m' g' hA' ((GhostOk.hi_le_of_same hA.1 hA'.1 env.alloc_ok.2.1).trans hτ) hpo

/-- **A call through a scoped no-abort contract**, with `Room` for its peak. -/
theorem ScopedH.call (h : ScopedH env p f need Pre Post Out P) (hf : p[fn]? = some fd)
    (hi : fd.body[pc]? = some (.Lcall ret tgt)) (hc : rvIsa.callee p regs tgt = some f)
    (hstack : env.stackLimit.toNat + need ≤ (regs .x2).toNat) (hst : env.Static m)
    (halign : (regs .x2).toNat % 16 = 0) (hwin : WindowsH env (regs .x2) m)
    (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ) (hpre : Pre live τ (updReg regs .x1 ret) m)
    (hroom : Room env.alloc τ (P (updReg regs .x1 ret) m))
    (hk : ∀ r' m' g', AllocAt env.alloc m' g' live → g'.list.hi ≤ τ → Post live τ (updReg regs .x1 ret) m r' m' →
      AbiRegs (regs .x2) (updReg regs .x1 ret) r' → FrameW (HeapW env live [] Out (updReg regs .x1 ret) m) m m' →
      env.Static m' → m'.code = m.code → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc + 1, rv, top⟩ :: rest, r', m'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ :=
  ContractH.call (own := []) h hf hi hc hstack hst halign hwin hA (by simp) hτ ⟨rfl, hpre⟩ hroom
    fun r' m' g' live' hA' _ ⟨hl, hpo⟩ => by
      subst hl
      exact hk r' m' g' hA' ((GhostOk.hi_le_of_same hA.1 hA'.1 env.alloc_ok.2.1).trans hτ) hpo

/-- **A call through a scoped exact-stop contract**: the caller's ghost comes back with the same live set and the top
still at most `τ`. The callee's stop reaches the caller's `Q` as an exact stop at a peak at least as high (`τ₀`,
`P₀`): `a0 = 2`, and no `Room` for `P₀` above `τ₀` or the callee's `Fail` on its arguments. A caller with exact stops
discharges it by its own `Fail` where the callee's implies it; a caller with `HeapStop` by `Fail` holding only
without `Room` for `P₀` (in particular where it excludes `Fail`). -/
theorem ScopedXTH.call {Fail : List Hole → Nat → (Reg → Word) → MachineState → Prop}
    (h : ScopedXTH env p f need Pre Post Out P Fail) (hf : p[fn]? = some fd)
    (hi : fd.body[pc]? = some (.Lcall ret tgt)) (hc : rvIsa.callee p regs tgt = some f)
    (hstack : env.stackLimit.toNat + need ≤ (regs .x2).toNat) (hst : env.Static m)
    (halign : (regs .x2).toNat % 16 = 0) (hwin : WindowsH env (regs .x2) m)
    (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ) (hpre : Pre live τ (updReg regs .x1 ret) m)
    {τ₀ P₀ : Nat} (hP : τ + P (updReg regs .x1 ret) m ≤ τ₀ + P₀)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ₀ P₀ ∨ Fail live τ (updReg regs .x1 ret) m) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m' g', AllocAt env.alloc m' g' live → g'.list.hi ≤ τ → Post live τ (updReg regs .x1 ret) m r' m' →
      AbiRegs (regs .x2) (updReg regs .x1 ret) r' → FrameW (HeapW env live [] Out (updReg regs .x1 ret) m) m m' →
      env.Static m' → m'.code = m.code → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc + 1, rv, top⟩ :: rest, r', m'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ :=
  ContractXTH.call (own := []) h hf hi hc hstack hst halign hwin hA (by simp) hτ ⟨rfl, hpre⟩
    (fun fr st r' m' ⟨h2, hs⟩ ha => hstop fr st r' m'
      ⟨h2, hs.imp_left fun hr hr₀ => hr (by unfold Room at hr₀ ⊢; omega)⟩ ha)
    fun r' m' g' live' hA' _ ⟨hl, hpo⟩ => by
      subst hl
      exact hk r' m' g' hA' ((GhostOk.hi_le_of_same hA.1 hA'.1 env.alloc_ok.2.1).trans hτ) hpo

end Calls

/-! ## Axioms -/

/-- info: 'Rv64mc.HoldsTH.of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HoldsTH.of_forall

/-- info: 'Rv64mc.ContractTH.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ContractTH.call

/-- info: 'Rv64mc.ContractH.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ContractH.call

/-- info: 'Rv64mc.ScopedTH.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ScopedTH.call

/-- info: 'Rv64mc.ScopedH.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ScopedH.call

/-- info: 'Rv64mc.ContractXTH.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ContractXTH.call

/-- info: 'Rv64mc.ScopedXTH.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ScopedXTH.call

/-- info: 'Rv64mc.HeapW.mono_own' does not depend on any axioms -/
#guard_msgs in #print axioms HeapW.mono_own

/-- info: 'Rv64mc.ContractTH.toH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ContractTH.toH

/-- info: 'Rv64mc.ScopedTH.toH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ScopedTH.toH

/-- info: 'Rv64mc.ContractXTH.toH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ContractXTH.toH

/-- info: 'Rv64mc.ScopedXTH.toH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ScopedXTH.toH

/-- info: 'Rv64mc.ContractTH.toXTH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ContractTH.toXTH

/-- info: 'Rv64mc.ScopedTH.toXTH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ScopedTH.toXTH

/-- info: 'Rv64mc.ContractXTH.toTH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ContractXTH.toTH

/-- info: 'Rv64mc.ScopedXTH.toTH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ScopedXTH.toTH

end Rv64mc
