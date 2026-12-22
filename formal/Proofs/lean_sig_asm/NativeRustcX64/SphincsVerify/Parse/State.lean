module

public import NativeRustcX64.SphincsVerify.Frame

/-!
# The parse's symbolic states (x86-64)

- `fS k b`: region 0 the frame with the return address (`16944`, RSP its base), region 1 the 16
  bytes below it, regions 2 and 3 the memcpy and memset GOT slots, the registers `k` known.
- `entryS`: at `b0`, with region 4 the 40-byte public key (`RDI` its base, `RSP` `16936`).
- `fSig k`: `fS` plus region 4 the 6772-byte raw signature (`R12` its base).
- `openS`: at `b1`, with region 4 the 220-byte FORS opening (`R12 + R15` aliased at `-20`).
- `fMsg k`: `fSig` plus region 5 the 40-byte message, whose address the frame holds at `32`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustcX64.Sym

@[expose] public section

/-- The symbolic frame state: RSP the frame's base, the registers `k`, the bounds `b`, the slots
below the frame aliased, and the memcpy and memset GOT slots seeded in regions 2 and 3. -/
def fS (k : List (Reg64 × Sym)) (b : List (Sym × Nat) := []) : SState :=
  Run.frameState k [] b

/-- The GOT slots' aliases. -/
abbrev gotAliases : List (Sym × Nat × Int) :=
  Run.frameAliases ++ [(.label "memcpy@GOTPCREL", 2, 0), (.label "memset@GOTPCREL", 3, 0)]

/-- At `b0` (entry): frame + below + GOT slots + 40-byte public key at region 4 (`RDI`).
Regions 2, 3, 4 (GOT slots and `pk`) are read-only. -/
def entryS : SState :=
  ((initRo [2, 3, 4] [16944, 16, 8, 8, 40] [(.rsp, .ptr 0 16936), (.rdi, .ptr 4 0)] [] []
    gotAliases).withKnownBytes 2 0 8 (.label "memcpy")).withKnownBytes 3 0 8 (.label "memset")

/-- The frame state plus region 4 the 6772-byte raw signature (`R12` its base).
Regions 2, 3, 4 (GOT slots and `sig`) are read-only. -/
def fSig (k : List (Reg64 × Sym)) : SState :=
  ((initRo [2, 3, 4] [16944, 16, 8, 8, 6772] ((.rsp, .ptr 0 0) :: (.r12, .ptr 4 0) :: k) [] []
    gotAliases).withKnownBytes 2 0 8 (.label "memcpy")).withKnownBytes 3 0 8 (.label "memset")

/-- `fSig` plus region 5 the 40-byte message, its address held by the frame at `32`. -/
def fMsg (k : List (Reg64 × Sym)) : SState :=
  (((initRo [2, 3, 4, 5] [16944, 16, 8, 8, 6772, 40] ((.rsp, .ptr 0 0) :: (.r12, .ptr 4 0) :: k)
    [] [] gotAliases).withKnownBytes 2 0 8 (.label "memcpy")).withKnownBytes 3 0 8
      (.label "memset")).withKnownBytes 0 32 8 (.ptr 5 0)

/-- At `b1` (FORS opening turn): frame + below + GOT + the 220-byte opening at region 4 (`R12 + R15`
aliased at `-20`, R15 the opening's offset `220 c`, R12 `sigPtr`), `R14 = 8344`, `R13 = 8364`.
Regions 2, 3, 4 are read-only. -/
def openS : SState :=
  ((initRo [2, 3, 4] [16944, 16, 8, 8, 220]
    [(.rsp, .ptr 0 0), (.r13, .ptr 0 8364), (.r14, .ptr 0 8344)] [] []
    (gotAliases ++ [(.bin .add .W64 (.reg .r12) (.reg .r15), 4, -20)])).withKnownBytes
      2 0 8 (.label "memcpy")).withKnownBytes 3 0 8 (.label "memset")

end

end NativeRustcX64.SphincsVerifyProof.Parse
