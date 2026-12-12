module

public import NativeRustcX64.SphincsVerify.Frame

/-!
# The parse's symbolic states (x86-64)

- `fS k b`: region 0 the frame with the return address (`14400`, RSP its base), region 1 the 16
  bytes below it, regions 2 and 3 the memcpy and memset GOT slots, the registers `k` known.
- `entryS`: at `b0`, with region 4 the 36-byte public key (`RDI` its base, `RSP` `14392`).
- `fSig k`: `fS` plus region 4 the 5646-byte raw signature (`RBP` its base).
- `openS`: at `b1`, with region 4 the 198-byte FORS opening (`RBP + R13` aliased at `-18`).
- `fMsg k`: `fSig` plus region 5 the 36-byte message, whose address the frame holds at `32`.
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
  Run.frameAliases ++ [(.gotSlot "memcpy", 2, 0), (.gotSlot "memset", 3, 0)]

/-- At `b0` (entry): frame + below + GOT slots + 36-byte public key at region 4 (`RDI`).
Regions 2, 3, 4 (GOT slots and `pk`) are read-only. -/
def entryS : SState :=
  ((initRo [2, 3, 4] [14400, 16, 8, 8, 36] [(.rsp, .ptr 0 14392), (.rdi, .ptr 4 0)] [] []
    gotAliases).withKnownBytes 2 0 8 (.label "memcpy")).withKnownBytes 3 0 8 (.label "memset")

/-- The frame state plus region 4 the 5646-byte raw signature (`RBP` its base).
Regions 2, 3, 4 (GOT slots and `sig`) are read-only. -/
def fSig (k : List (Reg64 × Sym)) : SState :=
  ((initRo [2, 3, 4] [14400, 16, 8, 8, 5646] ((.rsp, .ptr 0 0) :: (.rbp, .ptr 4 0) :: k) [] []
    gotAliases).withKnownBytes 2 0 8 (.label "memcpy")).withKnownBytes 3 0 8 (.label "memset")

/-- `fSig` plus region 5 the 36-byte message, its address held by the frame at `32`. -/
def fMsg (k : List (Reg64 × Sym)) : SState :=
  (((initRo [2, 3, 4, 5] [14400, 16, 8, 8, 5646, 36] ((.rsp, .ptr 0 0) :: (.rbp, .ptr 4 0) :: k)
    [] [] gotAliases).withKnownBytes 2 0 8 (.label "memcpy")).withKnownBytes 3 0 8
      (.label "memset")).withKnownBytes 0 32 8 (.ptr 5 0)

/-- At `b1` (FORS opening turn): frame + below + GOT + the 198-byte opening at region 4 (`RBP + R13`
aliased at `-18`, R13 the opening's offset `198 c`, RBP `sigPtr`), `R14 = 120`, `R15 = 138`.
Regions 2, 3, 4 are read-only. -/
def openS : SState :=
  ((initRo [2, 3, 4] [14400, 16, 8, 8, 198]
    [(.rsp, .ptr 0 0), (.r15, .ptr 0 138), (.r14, .ptr 0 120)] [] []
    (gotAliases ++ [(.bin .add .W64 (.reg .rbp) (.reg .r13), 4, -18)])).withKnownBytes
      2 0 8 (.label "memcpy")).withKnownBytes 3 0 8 (.label "memset")

end

end NativeRustcX64.SphincsVerifyProof.Parse
