module

public import Elf.X64.Sym.Cfg.RtPost
public import ProverX64V3Clmul.Runtime.Common

/-!
# The last part of `RtPost`, by name

`RtPost` ends with what a call leaves of the runtime for the next one: the GOT slots and the threads. A function's state
between two calls carries it as it stands (`RtTail`), so that a clause that `RtPost` gains there changes this file, not
the functions' proofs.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

/-- **What `RtPost` says last**, from the runtime's state `σ` in memory `d` to `σ'` in `d'`. -/
public abbrev RtTail [Kraken.Labels] (σ σ' : RtState) (_d d' : DataMem) : Prop := GotSlots σ' d' ∧ SameThreads σ σ'

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ1 σ' : RtState} {G W : BitVec 64 → Prop} {d d1 d' : DataMem}
  {m m' : MachineData}

theorem RtPost.tail (h : RtPost rt S σ σ' G m m') : RtTail σ σ' m.dmem m'.dmem :=
  ⟨h.got, h.threads⟩

theorem RtPostRel.tail {Gr : BitVec 64 → Prop} (h : RtPostRel rt S σ σ' G Gr m m') : RtTail σ σ' m.dmem m'.dmem :=
  ⟨h.got, h.threads⟩

/-- No call yet. -/
theorem RtTail.refl (h : GotSlots σ d') : RtTail σ σ d d' := ⟨h, rfl, rfl⟩

theorem RtTail.trans (h1 : RtTail σ σ1 d d1) (h2 : RtTail σ1 σ' d1 d') : RtTail σ σ' d d' :=
  ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- The function's own writes, in no GOT slot. -/
theorem RtTail.frame (h : RtTail σ σ1 d d1) (hs : SameOutside d1 d' W)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) : RtTail σ σ1 d d' :=
  ⟨ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside h.1 hs hg, h.2⟩

end

end ProverAsm.Runtime
