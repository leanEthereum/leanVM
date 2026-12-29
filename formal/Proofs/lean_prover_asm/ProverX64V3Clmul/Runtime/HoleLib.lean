module

public import ProverAsm.Runtime.X64.LoneClaim
public import ProverX64V3Clmul.Runtime.HoleCalls
import ProverAsm.Heavy

/-!
# The contracts that a claim run alone uses

- `loneLib_of_contracts`: `LoneLib` from the runtime's contracts at its budget, where every step of the host keeps the direction flag.
- `loneLib_hole`: `LoneLib` for the runtime that owns the hole.
- `loneLibs_of_contracts`: both from the same two hypotheses.

The contracts and `DfKept` are hypotheses. `DfKept` is about every step of the host, so also about the C library's code, where the host places it.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

variable [Host] {rt : Runtime} {tb cell : BitVec 64} {off : Nat}

theorem loneLib_of_contracts (hk : DfKept) (h : Contracts rt rt.budget tb cell off) : LoneLib rt tb := by
  have hm : MemSpecs rt.budget := .of_contracts h (.of_kept hk h.2.2.2.2.2.1)
  obtain ⟨-, -, -, -, -, -, h7, h8, h9, h10, h11, -, h13, h14, -, h16, -⟩ := h
  exact ⟨hm, h14, h13, h16, h10, h7, h8, h11, h9⟩

theorem loneLib_hole {d0 : DataMem} (h : LoneLib rt tb) : LoneLib (holeRt rt d0) tb :=
  ⟨h.mem, h.plt, tls_get_addr_hole h.tls, cxa_thread_atexit_hole h.cxa, posix_memalign_hole h.memalign, malloc_hole h.malloc, calloc_hole h.calloc,
    free_hole h.free, realloc_hole h.realloc⟩

/-- **`LoneLib` at `rt` and at each runtime that owns the hole.** -/
theorem loneLibs_of_contracts (hk : DfKept) (h : Contracts rt rt.budget tb cell off) :
    LoneLib rt tb ∧ ∀ d0 : DataMem, LoneLib (holeRt rt d0) tb :=
  ⟨loneLib_of_contracts hk h, fun _ ↦ loneLib_hole (loneLib_of_contracts hk h)⟩

end

#guard_axioms loneLib_of_contracts
#guard_axioms loneLib_hole
#guard_axioms loneLibs_of_contracts

end ProverX64V3Clmul.Runtime
