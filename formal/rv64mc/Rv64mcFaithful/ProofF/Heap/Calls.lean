/-
  Rv64mcFaithful.ProofF.Heap.Calls

  **The allocator's summaries as `ContractTH`s, and their calls.** `Alloc/Hyps.lean` states the summaries of a grow
  (`GrowSummaryT`) and of `finish_grow` (`FinishGrowSummaryT`) as `HoldsTH`s written out by hand, because
  `ContractTH`'s `Pre` could not read `own` when they were written. Now that it can (review R1-2), each is restated as a
  `ContractTH` (`GrowSummaryT.contractTH`, `FinishGrowSummaryT.contractTH`; `GrowSpecT.contractTH` composes it with
  `GrowSpecT.summary`), so that a caller consumes all of them through `ContractTH.call`.

  **Worked examples of a call** (`rustAlloc_call`, `grow_call`): `__rust_alloc` and a grow at a call site, from the
  caller's `AllocAt` to the continuation's `AllocAt` of the new live set, the callee's abort discharged into the
  caller's `HeapStop` at a peak at least as high. A machine proof calls them where the executor stops at the call.

  **A call that reaches no allocator** (`HoldsTH.call_keep`, `HoldsTH.call_keep_apart`): a plain `HoldsTH` writing its
  stack and `Out` (`StackW`, the shape of `memcpy` or `keccak_hash`) keeps the caller's ghost allocator in memory
  (`allocAt_keep'`) where `Out` misses the allocator's static and, inside the heap, lies in blocks in use, which no
  hole meets (`hole_free`).

  ## Main definitions

  * `GrowPreH`, `GrowPostH`, `FgPreH`, `FgPostH`, `fgD`

  ## Main results

  * `GrowSummaryT.contractTH`, `GrowSpecT.contractTH`, `FinishGrowSummaryT.contractTH`, `FinishGrowSpecT.contractTH`
  * `rustAlloc_call`, `grow_call`
  * `HoldsTH.call_keep`, `HoldsTH.call_keep_apart`
-/

import Rv64mcFaithful.ProofF.Heap.Step

namespace Rv64mc.ProofF.Heap

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Alloc.Hyps

/-! ## A grow -/

/-- **A grow's precondition beside `HeapPre`**: its arguments, and the old buffer owned. -/
def GrowPreH (al : Nat) (sz : (Reg → Word) → Nat) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  GrowArgs al (sz regs) live regs m ∧ ∀ b ∈ oldBlocks (hdrCap regs m) (hdrPtr regs m) (sz regs), b ∈ own

/-- **A grow's postcondition**: the new buffer for the old in the live set, fresh; the header's new capacity; the old
bytes copied. -/
def GrowPostH (sz : (Reg → Word) → Nat) (nc : (Reg → Word) → MachineState → Nat) (live _own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  (live' = growLive live (hdrCap regs m) (hdrPtr regs m) (sz regs) (memNat m' ((regs .x10).toNat + 8)) (nc regs m) ∧
      (⟨memNat m' ((regs .x10).toNat + 8), alignSize (sz regs * nc regs m)⟩ : Hole) ∉ live) ∧
    memNat m' (regs .x10).toNat = nc regs m ∧
    Copied m m' (hdrPtr regs m) (memNat m' ((regs .x10).toNat + 8)) (sz regs * hdrCap regs m)

/-! ## `finish_grow` -/

/-- **`finish_grow`'s precondition beside `HeapPre`**: its arguments, and the old block owned. -/
def FgPreH (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) : Prop :=
  FinishGrowArgs live regs ∧ ∀ b ∈ oldBlocks (regs .x11).toNat (regs .x12).toNat (regs .x15).toNat, b ∈ own

/-- `finish_grow`'s drift: nothing on overflow, else the new block's aligned size. -/
def fgD (regs : Reg → Word) (_m : MachineState) : Nat :=
  if GrowOvf (regs .x13).toNat (regs .x14).toNat (regs .x15).toNat then 0
  else alignSize ((regs .x15).toNat * (regs .x13).toNat)

/-- **`finish_grow`'s postcondition**: on overflow `Err(CapacityOverflow)` and the live set unchanged; else `Ok`, the
new block for the old in the live set, fresh, the old bytes copied. -/
def FgPostH (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) (live' : List Hole) : Prop :=
  if GrowOvf (regs .x13).toNat (regs .x14).toNat (regs .x15).toNat then
    live' = live ∧ memNat m' (regs .x10).toNat = 1 ∧ memNat m' ((regs .x10).toNat + 8) = 0
  else
    (live' = growLive live (regs .x11).toNat (regs .x12).toNat (regs .x15).toNat
        (memNat m' ((regs .x10).toNat + 8)) (regs .x13).toNat ∧
      (⟨memNat m' ((regs .x10).toNat + 8), alignSize ((regs .x15).toNat * (regs .x13).toNat)⟩ : Hole) ∉ live) ∧
    memNat m' (regs .x10).toNat = 0 ∧ memNat m' ((regs .x10).toNat + 16) = (regs .x15).toNat * (regs .x13).toNat ∧
    Copied m m' (regs .x12).toNat (memNat m' ((regs .x10).toNat + 8)) ((regs .x15).toNat * (regs .x11).toNat)

end Rv64mc.ProofF.Heap

/-! ## The summaries as `ContractTH`s (in `Hyps`' namespace, for dot notation) -/

namespace Rv64mc.ProofF.Alloc.Hyps

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap

/-- **A grow's summary is a `ContractTH`**, peak and drift the new buffer's aligned size. -/
theorem GrowSummaryT.contractTH {env : EnvH} {al : Nat} {sz : (Reg → Word) → Nat}
    {nc : (Reg → Word) → MachineState → Nat} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : GrowSummaryT env al sz nc p i need) :
    ContractTH env p i need (GrowPreH al sz) (GrowPostH sz nc) (fun regs _ a => a = regs .x10 ∨ a = regs .x10 + 8)
      (fun regs m => alignSize (sz regs * nc regs m)) (fun regs m => alignSize (sz regs * nc regs m)) :=
  fun live own τ => HoldsTH.of_forall (X := Unit) (fun _ => h live own τ)
    fun _ _ _ _ ⟨⟨hargs, hold⟩, hpre⟩ => ⟨(), ⟨hargs, hpre, hold⟩,
      fun _ _ ⟨⟨g', l', hA, hr, hs⟩, hc, hcp⟩ => ⟨g', l', hA, hr, hs, hc, hcp⟩, fun _ h => h, fun _ _ h => h⟩

/-- **A grow's exact contract as a `ContractTH`** (`GrowSpecT.summary`, then `GrowSummaryT.contractTH`). -/
theorem GrowSpecT.contractTH {env : EnvH} {al : Nat} {sz : (Reg → Word) → Nat}
    {nc : (Reg → Word) → MachineState → Nat} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : GrowSpecT env al sz nc p i need) (hae : env.alloc = AllocEnv.image) :
    ContractTH env p i need (GrowPreH al sz) (GrowPostH sz nc) (fun regs _ a => a = regs .x10 ∨ a = regs .x10 + 8)
      (fun regs m => alignSize (sz regs * nc regs m)) (fun regs m => alignSize (sz regs * nc regs m)) :=
  (h.summary hae).contractTH

/-- **`finish_grow`'s summary is a `ContractTH`**, peak the new block's aligned size, drift `fgD`. -/
theorem FinishGrowSummaryT.contractTH {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : FinishGrowSummaryT env p i need) :
    ContractTH env p i need FgPreH FgPostH
      (fun regs _ a => a = regs .x10 ∨ a = regs .x10 + 8 ∨ a = regs .x10 + 16)
      (fun regs _ => alignSize ((regs .x15).toNat * (regs .x13).toNat)) fgD := by
  refine fun live own τ => HoldsTH.of_forall (X := Unit) (fun _ => h live own τ)
    fun _ regs m _ ⟨⟨hargs, hold⟩, hpre⟩ => ⟨(), ⟨hargs, hpre, hold⟩, fun r' m' hpo => ?_, fun _ h => h,
      fun _ _ h => h⟩
  unfold fgD FgPostH
  by_cases ho : GrowOvf (regs .x13).toNat (regs .x14).toNat (regs .x15).toNat
  · simp only [ho, ↓reduceIte] at hpo ⊢
    obtain ⟨h1, h2, g', l', hA, hr, hs⟩ := hpo
    exact ⟨g', l', hA, hr, hs, h1, h2⟩
  · simp only [ho, ↓reduceIte] at hpo ⊢
    obtain ⟨h1, h2, ⟨g', l', hA, hr, hs⟩, hcp⟩ := hpo
    exact ⟨g', l', hA, hr, hs, h1, h2, hcp⟩

/-- **`finish_grow`'s exact contract as a `ContractTH`.** -/
theorem FinishGrowSpecT.contractTH {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : FinishGrowSpecT env p i need) (hae : env.alloc = AllocEnv.image) :
    ContractTH env p i need FgPreH FgPostH
      (fun regs _ a => a = regs .x10 ∨ a = regs .x10 + 8 ∨ a = regs .x10 + 16)
      (fun regs _ => alignSize ((regs .x15).toNat * (regs .x13).toNat)) fgD :=
  (h.summary hae).contractTH

end Rv64mc.ProofF.Alloc.Hyps

namespace Rv64mc.ProofF.Heap

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Alloc.Hyps

/-! ## Worked calls -/

section Calls

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {f need : Nat} {live : List Hole} {τ τ₀ P₀ : Nat} {g : LHeap}
  {fn pc : Nat} {fd : Lfundef (Op Reg) Reg} {ret rv top : Word} {tgt : Target Reg} {rest : List Frame}
  {regs regs₀ : Reg → Word} {m m₀ : MachineState} {Q : State rvIsa → Prop}

/-- **A call of `__rust_alloc`** (`RustAllocSpecT.contractTH`, then `ContractTH.call`): the continuation gets the
allocator in memory with the new block `⟨a0', alignSize a0⟩` in use besides `live`, fresh, and the frame; the abort is
the caller's `HeapStop` at a peak at least as high. -/
theorem rustAlloc_call (hR : RustAllocSpecT env p f need) (hae : env.alloc = AllocEnv.image) (hf : p[fn]? = some fd)
    (hi : fd.body[pc]? = some (.Lcall ret tgt)) (hc : rvIsa.callee p regs tgt = some f)
    (hstack : env.stackLimit.toNat + need ≤ (regs .x2).toNat) (hst : env.Static m)
    (halign : (regs .x2).toNat % 16 = 0) (hwin : WindowsH env (regs .x2) m)
    (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ)
    (hal : (regs .x11).toNat ∣ 8) (hsz : (regs .x10).toNat + (regs .x11).toNat ≤ 2 ^ 63)
    (hP : τ + alignSize (regs .x10).toNat ≤ τ₀ + P₀)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ₀ P₀ regs₀ m₀ r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m' g', AllocAt env.alloc m' g' (⟨(r' .x10).toNat, alignSize (regs .x10).toNat⟩ :: live) →
      (⟨(r' .x10).toNat, alignSize (regs .x10).toNat⟩ : Hole) ∉ live →
      (⟨(r' .x10).toNat, alignSize (regs .x10).toNat⟩ : Hole).stop ≤ τ + alignSize (regs .x10).toNat →
      AbiRegs (regs .x2) (updReg regs .x1 ret) r' →
      FrameW (HeapW env live [] (fun _ _ _ => False) (updReg regs .x1 ret) m) m m' →
      env.Static m' → m'.code = m.code → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc + 1, rv, top⟩ :: rest, r', m'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ := by
  have e10 : (updReg regs .x1 ret) .x10 = regs .x10 := by simp [updReg_apply]
  have e11 : (updReg regs .x1 ret) .x11 = regs .x11 := by simp [updReg_apply]
  refine ContractTH.call (own := []) (hR.contractTH hae) hf hi hc hstack hst halign hwin hA (by simp) hτ
    (by rw [e10, e11]; exact ⟨hal, hsz⟩) (fun fr st r' m' hs ha => hstop fr st r' m' (HeapStop.mono hs ?_) ha)
    fun r' m' g' live' hA' hr ⟨hl, hfr⟩ ha hfw hs hcd => ?_
  · rw [e10]; exact hP
  · rw [e10] at hl hfr hr
    subst hl
    exact hk r' m' g' hA' hfr (hr.2 _ (List.mem_cons_self ..) hfr) ha hfw hs hcd

/-- **A call of a grow** (`GrowSpecT.contractTH`, then `ContractTH.call`), the old buffer owned: the continuation
gets the allocator in memory with `growLive`'s live set, the new buffer fresh and at most `τ` plus its size, the
header's new capacity and the old bytes copied. -/
theorem grow_call {al : Nat} {sz : (Reg → Word) → Nat} {nc : (Reg → Word) → MachineState → Nat} {own : List Hole}
    (hG : GrowSpecT env al sz nc p f need) (hae : env.alloc = AllocEnv.image) (hf : p[fn]? = some fd)
    (hi : fd.body[pc]? = some (.Lcall ret tgt)) (hc : rvIsa.callee p regs tgt = some f)
    (hstack : env.stackLimit.toNat + need ≤ (regs .x2).toNat) (hst : env.Static m)
    (halign : (regs .x2).toNat % 16 = 0) (hwin : WindowsH env (regs .x2) m)
    (hA : AllocAt env.alloc m g live) (hown : ∀ b ∈ own, b ∈ live) (hτ : g.list.hi ≤ τ)
    (hpre : GrowPreH al sz live own τ (updReg regs .x1 ret) m)
    (hP : τ + alignSize (sz (updReg regs .x1 ret) * nc (updReg regs .x1 ret) m) ≤ τ₀ + P₀)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ₀ P₀ regs₀ m₀ r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m' g' live', AllocAt env.alloc m' g' live' →
      PostRel live own τ (alignSize (sz (updReg regs .x1 ret) * nc (updReg regs .x1 ret) m)) live' →
      GrowPostH sz nc live own τ (updReg regs .x1 ret) m r' m' live' →
      AbiRegs (regs .x2) (updReg regs .x1 ret) r' →
      FrameW (HeapW env live own (fun regs _ a => a = regs .x10 ∨ a = regs .x10 + 8) (updReg regs .x1 ret) m) m m' →
      env.Static m' → m'.code = m.code → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc + 1, rv, top⟩ :: rest, r', m'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ :=
  ContractTH.call (hG.contractTH hae) hf hi hc hstack hst halign hwin hA hown hτ hpre
    (fun fr st r' m' hs ha => hstop fr st r' m' (HeapStop.mono hs hP) ha) hk

/-- **A call of a function that reaches no allocator keeps the caller's allocator**: `HoldsTH.call` for a callee
writing its stack and `Out`, where every `Out` address misses the allocator's static and, inside the heap, lies in a
block in use; the continuation also receives the caller's ghost allocator `g` in memory, with the same live set. -/
theorem _root_.Rv64mc.HoldsTH.call_keep {Pre : (Reg → Word) → MachineState → Prop}
    {Post Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    (h : HoldsTH env p f need Pre Post (fun regs m a => StackW env (regs .x2) (Out regs m) a) Stop)
    (hf : p[fn]? = some fd) (hi : fd.body[pc]? = some (.Lcall ret tgt)) (hc : rvIsa.callee p regs tgt = some f)
    (hstack : env.stackLimit.toNat + need ≤ (regs .x2).toNat) (hst : env.Static m)
    (hpre : Pre (updReg regs .x1 ret) m) (halign : (regs .x2).toNat % 16 = 0) (hwin : WindowsH env (regs .x2) m)
    (hA : AllocAt env.alloc m g live)
    (hout : ∀ a, Out (updReg regs .x1 ret) m a →
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
        (env.alloc.bottom ≤ a.toNat → a.toNat < env.alloc.top → ∃ b ∈ live, b.Mem a.toNat))
    (hstop : ∀ fr st r' m', Stop (updReg regs .x1 ret) m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', AllocAt env.alloc m' g live → AbiRegs (regs .x2) (updReg regs .x1 ret) r' →
      FrameW (StackW env (regs .x2) (Out (updReg regs .x1 ret) m)) m m' → env.Static m' → m'.code = m.code →
      Post (updReg regs .x1 ret) m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc + 1, rv, top⟩ :: rest, r', m'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ := by
  have e2 : (updReg regs .x1 ret) .x2 = regs .x2 := by simp [updReg_apply]
  refine h.call hf hi hc hstack hst hpre halign hwin hstop fun r' m' ha hfr hs hcd hp => ?_
  have hfr' : FrameW (StackW env (regs .x2) (Out (updReg regs .x1 ret) m)) m m' := by rw [← e2]; exact hfr
  refine hk r' m' (allocAt_keep' hA hfr' fun a hw => ?_) ha hfr' hs hcd hp
  have hsl := env.stat_le_stack
  have hly := env.layout
  rcases hw with hw | hw
  · exact ⟨by omega, fun g' hg hm => by have := (hole_free hA.1 hg hm).2.1; omega⟩
  · refine ⟨(hout a hw).1, fun g' hg hm => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hole_free hA.1 hg hm
    obtain ⟨b, hb, hbm⟩ := (hout a hw).2 h1 h2
    exact h3 b hb hbm

/-- **`HoldsTH.call_keep` where `Out` misses the allocator's static and the whole heap.** -/
theorem _root_.Rv64mc.HoldsTH.call_keep_apart {Pre : (Reg → Word) → MachineState → Prop}
    {Post Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    (h : HoldsTH env p f need Pre Post (fun regs m a => StackW env (regs .x2) (Out regs m) a) Stop)
    (hf : p[fn]? = some fd) (hi : fd.body[pc]? = some (.Lcall ret tgt)) (hc : rvIsa.callee p regs tgt = some f)
    (hstack : env.stackLimit.toNat + need ≤ (regs .x2).toNat) (hst : env.Static m)
    (hpre : Pre (updReg regs .x1 ret) m) (halign : (regs .x2).toNat % 16 = 0) (hwin : WindowsH env (regs .x2) m)
    (hA : AllocAt env.alloc m g live)
    (hout : ∀ a, Out (updReg regs .x1 ret) m a →
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
        ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top))
    (hstop : ∀ fr st r' m', Stop (updReg regs .x1 ret) m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', AllocAt env.alloc m' g live → AbiRegs (regs .x2) (updReg regs .x1 ret) r' →
      FrameW (StackW env (regs .x2) (Out (updReg regs .x1 ret) m)) m m' → env.Static m' → m'.code = m.code →
      Post (updReg regs .x1 ret) m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc + 1, rv, top⟩ :: rest, r', m'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ :=
  h.call_keep hf hi hc hstack hst hpre halign hwin hA
    (fun a ho => ⟨(hout a ho).1, fun h1 h2 => ((hout a ho).2 ⟨h1, h2⟩).elim⟩) hstop hk

end Calls

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Alloc.Hyps.FinishGrowSpecT.contractTH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FinishGrowSpecT.contractTH

/-- info: 'Rv64mc.ProofF.Heap.rustAlloc_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rustAlloc_call

/-- info: 'Rv64mc.ProofF.Heap.grow_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grow_call

/-- info: 'Rv64mc.HoldsTH.call_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HoldsTH.call_keep

/-- info: 'Rv64mc.HoldsTH.call_keep_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HoldsTH.call_keep_apart

end Rv64mc.ProofF.Heap
