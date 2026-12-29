module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Vec

/-!
# `driftsort_main`'s cuts

`core::slice::sort::stable::driftsort_main` for `stack_offsets`' closure, as the ingested code
`ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec.code`. Directive numbers are the code's.

The frame (region 0) is the six pushes, 4096 bytes of scratch, one more word and a callee's return
slot below the return address: 4160 bytes, 4168 with it. The scratch, 512 words, is at the frame's
offset 16. Regions 1 and 2 are the GOT slots of `malloc` and `free`.

`driftsort_main` sizes the scratch `drift::sort` needs, `r = max(min(len, 1000000), len - len / 2)`
(ghost 20): up to 512 words the frame's, above it a block of `max(r, 48)` words (ghost 21) from
`malloc`, `free`d after the sort. It sorts by `drift::sort` with the eager flag `len ≤ 64`.

The cuts, with their directives:
- `entry` (0): `capacity_overflow`, a stop, returns to 34;
- `ma` (38): the call of `malloc`, of `8 max(r, 48)` bytes (ghost 22), which returns to 44;
- `pm` (44): after it, RAX its result (ghost 23); `handle_error`, a stop, returns to 74;
- `ds` (50): the call of `drift::sort` on the scratch (ghost 23) of `k` words (ghost 21), which
  returns to 57;
- `rd` (57): after it; `free` returns to 61;
- `x` (61): the return.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The GOT slots `driftsort_main` calls through. -/
def syms : List Label := ["malloc", "free"]

/-- The GOT slots' words. -/
def gotW : List Write := gotWords 0 syms

/-- The entry: the frame, the GOT slots; `capacity_overflow` returns to 34. -/
def entry : Cut2 := Cut2.entryGot 4160 [] syms 34

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) := [(17, 4168), (18, 8), (19, 8)]

/-- The GOT slots' label regions. -/
def labels0 : List (Label × Nat) := [(gotLabel "malloc", 1), (gotLabel "free", 2)]

/-- The read-only regions: the GOT slots. -/
def ro0 : List Nat := [1, 2]

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 4160, 8, .var 16⟩, ⟨0, 4152, 8, .var 7⟩, ⟨0, 4144, 8, .var 15⟩, ⟨0, 4136, 8, .var 14⟩,
    ⟨0, 4128, 8, .var 13⟩, ⟨0, 4120, 8, .var 12⟩, ⟨0, 4112, 8, .var 1⟩]

/-- The words every cut knows. -/
def words0 : List Write := pushW ++ gotW

/-- A cut after the entry: the regions `rs0`, the words `words0`, the frame dirty. -/
def dcut (i : Nat) (regs : List (Reg64 × Sym)) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs0
  regs := (.rsp, .ptr 0 8) :: regs
  words := words0
  dirty := [(0, 0, 4160)]
  labels := labels0
  ro := ro0
  ret := ret

/-- The call of `malloc`: `v` (RDI) and `len` (RSI), the closure (RBX), `r` (R12), `max(r, 48)`
(RAX) and its bytes (R15). -/
def ma : Cut2 :=
  dcut 38 [(.rdi, .var 5), (.rsi, .var 4), (.rbx, .var 3), (.r12, .var 20), (.rax, .var 21),
    (.r15, .var 22)] 44

/-- After `malloc`: RAX its result (ghost 23), `v` in R14, `len` in R13, `max(r, 48)` in RBP. -/
def pm : Cut2 :=
  dcut 44 [(.r14, .var 5), (.r13, .var 4), (.rbx, .var 3), (.r12, .var 20), (.rbp, .var 21),
    (.r15, .var 22), (.rax, .var 23)] 74

/-- The call of `drift::sort`: the scratch in R14 (ghost 23), its `k` words in RCX (ghost 21). -/
def ds : Cut2 :=
  dcut 50 [(.rdi, .var 5), (.rsi, .var 4), (.rbx, .var 3), (.r12, .var 20), (.r14, .var 23),
    (.rcx, .var 21)] 57

/-- After `drift::sort`; `free` returns to 61. -/
def rd : Cut2 := dcut 57 [(.r12, .var 20), (.r14, .var 23)] 61

/-- The return. -/
def x : Cut2 := dcut 61 []

/-- The cuts' directives. -/
def cuts : List Nat := [38, 44, 50, 57, 61]

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain
