module

public import ProverAsm.Runtime.X64.FinishGrow
public meta import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow2
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow2

/-!
# `finish_grow` of `primitives`, by its cuts

`RawVecInner::finish_grow` of the `primitives` crate does what `lean_vm_core`'s does
(`FinishGrow.lean`) in a frame of 48 bytes (four pushes, a pushed RAX, the callee's return slot),
and calls `realloc` without testing the alignment. Its cuts are `FinishGrow.lean`'s for that frame:
the entry, `mal` before the call of `malloc` (directive 65), `postR` and `postM` after the calls
(29 and 68). Its walks have `lean_vm_core`'s leaves but the second call of `posix_memalign`, and
the leaves' lemmas are `FinishGrow.lean`'s (`entry_mal`, `entry_realloc`, `mal_call`, `post_ok`,
`post_err`, `entry_err`, `no_dangling`, `no_posix`).

`growOne_spec`: `RawVec<F192>::grow_one` of `primitives` meets `GrowOneSpecFor`, by
`GrowOneCopies.f192_spec` and this copy's contract (`fg_spec`).
-/

namespace ProverAsm.Runtime.X64.FinishGrowPrim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64.FinishGrow (fgEntry fgMid nbytes FgPreAl FgSpec FgSpecAl fgSpec_of_al Out
  NoH Done MalP PostP entry_at no_dangling no_posix entry_mal entry_realloc mal_call post_ok post_err
  entry_err)
open ProverAsm.Runtime.X64.GrowOneCopies (primFgSym f192GrowOneSym f192_spec)
open ProverX64V3Clmul.Std.RawVecInnerFinishGrow2

set_option Elab.async false

@[expose] public section

/-- The entry: the frame of 48 bytes; the call of `realloc` returns to directive 29. -/
def entry : Cut2 := fgEntry 48 29

/-- The frame's words: the return address and the four pushed registers. -/
def frameWords : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 15⟩, ⟨0, 32, 8, .var 14⟩, ⟨0, 24, 8, .var 12⟩,
    ⟨0, 16, 8, .var 1⟩]

/-- The registers at a cut inside the function: `out` in RBX, the size in R14, the alignment in
R15, the error `1` in R12. -/
def midRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, nbytes), (.r15, .var 8), (.r12, .lit 1),
    (.rbp, .var 7), (.r13, .var 13)]

/-- A cut inside the function at `i`, its calls returning to `ret`, RAX `rax`. -/
abbrev mid (i ret : Nat) (rax : List (Reg64 × Sym)) : Cut2 := fgMid 48 midRegs frameWords i ret rax

/-- Before the call of `malloc`. -/
def mal : Cut2 := mid 65 68 []

/-- After the call of `realloc`: RAX its result (ghost 20). -/
def postR : Cut2 := mid 29 0 [(.rax, .var 20)]

/-- After the call of `malloc`: RAX its result (ghost 20). -/
def postM : Cut2 := mid 68 0 [(.rax, .var 20)]

end

sym_walk wEntry := run code (jumpTable code) [65] entry.i entry.S

sym_walk wMal := run code (jumpTable code) [] mal.i mal.S

sym_walk wPostR := run code (jumpTable code) [] postR.i postR.S

sym_walk wPostM := run code (jumpTable code) [] postM.i postM.S

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr size : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The entry's walk**: an overflowing size returns the error; capacity `0` goes to `mal`; else
the call of `realloc`. The `posix_memalign` path and the dangling block need a size below `8`. -/
theorem entry_step (hp : Placed code k) (hre : ReallocSpec rt Sr) (hS : Sr + 48 ≤ S)
    (hpre : FgPreAl rt S size σ0 m0) :
    Eventually (step1 Host.exe) (fun st' => Done rt S size σ0 m0 st' ∨
      (∃ g', At2 k m0 48 (Out 48 σ0 S size m0) NoH mal (MalP rt σ0 size m0) g' st') ∨
      (∃ g', At2 k m0 48 (Out 48 σ0 S size m0) NoH postR (PostP rt σ0 S size m0) g' st'))
      ⟨m0, Host.addrOf k⟩ := by
  have hS48 : 48 ≤ S := by omega
  have hA := entry_at (k := k) hpre hS48 29
  refine At2.walk hp hA (cuts := [65]) (jt := jumpTable code) wEntry
    ⟨trivial, trivial, trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro _ ⟨_, hc, _⟩
    exact (no_dangling hpre hA.fixed rfl hc.1 hc.2.2.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inr (.inl ⟨_, entry_mal (regs := midRegs) (words := frameWords) hpre hS48 hA hm
      hpc hc.2.2.1 hc.2.2.2.1 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩))
  · intro _ ⟨_, hc, _⟩
    exact (no_posix hpre hA.fixed rfl hc.1 hc.2.2.2.1).elim
  · intro st1 ⟨hm, hc, hpc⟩
    exact (entry_realloc (regs := midRegs) (words := frameWords) hre hS hpre hA hm hpc hc.1 hc.2.1
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono
      fun _ h => .inr (.inr h)
  · intro _ ⟨hm, hc, hpc⟩
    exact .done _ (.inl (entry_err hpre hS48 hA hm hpc hc.1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)))

/-- **The call of `malloc`**, capacity `0`. -/
theorem mal_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hS : Sr + 48 ≤ S)
    (hpre : FgPreAl rt S size σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out 48 σ0 S size m0) NoH mal (MalP rt σ0 size m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 48 (Out 48 σ0 S size m0) NoH postM (PostP rt σ0 S size m0) g' st')
      st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wMal ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => mal_call hmal hS hpre hA hm hpc rfl rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel), trivial⟩

/-- **After `realloc`.** -/
theorem postR_step (hp : Placed code k) (hS : 48 ≤ S) (hpre : FgPreAl rt S size σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out 48 σ0 S size m0) NoH postR (PostP rt σ0 S size m0) g st) :
    Eventually (step1 Host.exe) (Done rt S size σ0 m0) st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPostR ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (post_ok hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)),
    fun st' ⟨hm, hc, hpc⟩ => .done _ (post_err hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)), trivial⟩

/-- **After `malloc`.** -/
theorem postM_step (hp : Placed code k) (hS : 48 ≤ S) (hpre : FgPreAl rt S size σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out 48 σ0 S size m0) NoH postM (PostP rt σ0 S size m0) g st) :
    Eventually (step1 Host.exe) (Done rt S size σ0 m0) st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPostM ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (post_ok hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)),
    fun st' ⟨hm, hc, hpc⟩ => .done _ (post_err hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)), trivial⟩

end

/-- **`finish_grow` of `primitives` meets its contract for every alignment its code serves**,
given the allocator's. -/
theorem fg_specAl [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} {S Sr size : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 48 ≤ S) :
    FgSpecAl primFgSym rt S size := by
  intro σ0 m0 hpre
  rw [show Kraken.label! primFgSym = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step hp hre hS hpre) fun st h => ?_
  rcases h with h | ⟨g, h⟩ | ⟨g, h⟩
  · exact .done _ h
  · exact Eventually.bind (mal_step hp hmal hS hpre h) fun _ ⟨_, h'⟩ =>
      postM_step hp (by omega) hpre h'
  · exact postR_step hp (by omega) hpre h

/-- **`finish_grow` of `primitives` meets its contract**, given the allocator's. -/
theorem fg_spec [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} {S Sr size : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 48 ≤ S) :
    FgSpec primFgSym rt S size :=
  fgSpec_of_al (fg_specAl hp hmal hre hS)

/-- **`RawVec<F192>::grow_one` of `primitives` meets `GrowOneSpecFor`**, given the allocator's
contracts with `96` bytes less of stack. -/
theorem growOne_spec [Host] {k kf : Nat}
    (hp : Placed ProverX64V3Clmul.Field.Gf264x3F192GrowOne3.code k) (hpf : Placed code kf)
    {rt : Runtime} {S Sr : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hS : Sr + 96 ≤ S) : GrowOneSpecFor f192GrowOneSym 24 8 rt S :=
  f192_spec hp (fg_spec hpf hmal hre (Nat.le_refl _)) (by omega)

end

#guard_axioms growOne_spec

end ProverAsm.Runtime.X64.FinishGrowPrim
