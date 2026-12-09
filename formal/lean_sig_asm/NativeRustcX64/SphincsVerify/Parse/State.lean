module

public import NativeRustcX64.SphincsVerify.Frame

/-!
# The parse's symbolic states (x86-64)

- `fS k b`: region 0 the frame with the return address (`25792`, RSP its base), region 1 the 16
  bytes below it, regions 2 and 3 the memcpy and memset GOT slots, the registers `k` known.
- `entryS`: at `b0`, with region 4 the 36-byte public key (`RDI` its base, `RSP` `25784`).
- `fSig k`: `fS` plus region 4 the 9930-byte raw signature (`RBX` its base).
- `openS`: at `b1`, with region 4 the 198-byte FORS opening (`R15 + R14` aliased at `-18`).
- `sigTurnS i off`: a chain-value copy loop's turn (`b7`, `b15`, `b23`), copying 54 bytes from
  `R15 + i + off` (region 0) to `RSP + i + 14508` (region 1).
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustcX64.Sym

@[expose] public section

/-- The symbolic frame state: RSP the frame's base, the registers `k`, the bounds `b`, the slots
below the frame aliased, and the memcpy and memset GOT slots seeded in regions 2 and 3. -/
def fS (k : List (Reg64 × Sym)) (b : List (Sym × Nat) := []) : SState :=
  Run.frameState k [] b

/-- At `b0` (entry): frame + below + GOT slots + 36-byte public key at region 4 (`RDI`).
Regions 2, 3, 4 (GOT slots and `pk`) are read-only. -/
def entryS : SState :=
  ((initRo [2, 3, 4] [25792, 16, 8, 8, 36] [(.rsp, .ptr 0 25784), (.rdi, .ptr 4 0)] [] []
    (Run.frameAliases ++ [(.gotSlot "memcpy", 2, 0), (.gotSlot "memset", 3, 0)])).withKnownBytes
      2 0 8 (.label "memcpy")).withKnownBytes 3 0 8 (.label "memset")

/-- The frame state plus region 4 the 9930-byte raw signature (`RBX` its base).
Regions 2, 3, 4 (GOT slots and `sig`) are read-only. -/
def fSig (k : List (Reg64 × Sym)) : SState :=
  ((initRo [2, 3, 4] [25792, 16, 8, 8, 9930] ((.rsp, .ptr 0 0) :: (.r15, .ptr 4 0) :: k) [] []
    (Run.frameAliases ++ [(.gotSlot "memcpy", 2, 0), (.gotSlot "memset", 3, 0)])).withKnownBytes
      2 0 8 (.label "memcpy")).withKnownBytes 3 0 8 (.label "memset")

/-- At `b1` (FORS opening turn): frame + below + GOT + the 198-byte opening at region 4 (`R15 + R14`
aliased at `-18`, R14 the opening's offset `198 c`, R15 `sigPtr`), `R13 = 10130`, `R12 = 10112`,
`RBX = memcpy`. Regions 2, 3, 4 are read-only. -/
def openS : SState :=
  ((initRo [2, 3, 4] [25792, 16, 8, 8, 198]
    [(.rsp, .ptr 0 0), (.r13, .ptr 0 10130), (.r12, .ptr 0 10112), (.rbx, .label "memcpy")] [] []
    (Run.frameAliases ++ [(.gotSlot "memcpy", 2, 0), (.gotSlot "memset", 3, 0),
      (.bin .add .W64 (.reg .r15) (.reg .r14), 4, -18)])).withKnownBytes
      2 0 8 (.label "memcpy")).withKnownBytes 3 0 8 (.label "memset")

/-- A layer chain-value copy turn (`b7`, `b15`, `b23`): 54 bytes from `R15 + i + off` (region 0)
to `RSP + i + 14508` (region 1). -/
def sigTurnS (i : Reg64) (off : Nat) : SState :=
  init [54, 54] [] [] []
    [(.bin .add .W64 (.reg .r15) (.reg i), 0, -(off : Int)),
     (.bin .add .W64 (.reg .rsp) (.reg i), 1, -14508)]

end

end NativeRustcX64.SphincsVerifyProof.Parse
