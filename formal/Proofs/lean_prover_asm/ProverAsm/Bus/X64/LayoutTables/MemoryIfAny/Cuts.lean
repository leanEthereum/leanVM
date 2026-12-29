module

public import ProverAsm.Bus.X64.LayoutTables.Memory.Counted
public meta import ProverAsm.Bus.X64.LayoutTables.Memory.Counted
public import ProverAsm.Bus.X64.LayoutTables.Arith.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.Cuts
public import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesMemoryIfAny
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesMemoryIfAny

/-!
# `Flushes::memory_if_any`'s cuts

The frame (region 0) is the six pushes, 856 bytes of locals and the callees' return slot: 912 bytes below the return
address, RSP 8 into it, so the assembly's `o(%rsp)` is the frame's `o + 8`. Region 1 is the form `address` moved in
(RCX, 24 bytes, read-only); regions 2 to 5 are read-only label regions, as in `Memory.Cuts`. The loop's head has the
flag (8 bytes, read-only) as region 6. The blocks that the code fills are the regions from 6 on, born.

The counter: `col(count, 0)` built inline at the frame's 504 (`e1`), then the sum with `Form::default()` at 56 (`a1`),
at 24 at the loop's head (`cL`), at 248 after a flag (`s2`), at 272 after the loop (`q`). For each flag, `prod(flag,
count, 1)` at 104 (`p1`) and `prod(flag, count, 0)` built inline at 168 (`n4`); two additions (`s1`, `s2`). Then as
`memory`: `prefix` at 496, the closure at 24, the rows at 56 and 104, `col(count, 0)` at 328.

Ghosts: 2, 4, 3, 5, 8, 9 the entry's RCX (the address), RSI and RDX (the flags), RDI (the `Flushes`), R8 (`count`), R9
(the values); 18 to 21 the label regions; 22 to 24 the address's words; 25 the flag's address, 26 to 28 the counter's
words, 29 the flags left, 30 the flag, 31 the second product's leaf; 50 to 58 the blocks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryIfAny

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Arith (litsW)
open ProverAsm.Bus.X64.LayoutTables.Tables (keyW)
open ProverAsm.Bus.X64.LayoutTables.Memory (addrWr envWr)

set_option Elab.async false

@[expose] public section

/-- `Flushes::memory_if_any`'s constant. -/
abbrev lcpi : Label := ".LCPI1188_0"

/-- The label regions: `malloc`'s GOT slot, `.LCPI1188_0`, `E::GEN`, `E::ONE`. -/
def labs : List (Label × Nat) := gotLabs ["malloc"] ++ [(lcpi, 32), (genLabel, 24), (oneLabel, 24)]

/-- The label regions' words. -/
def labW : List Write := gotWords 1 ["malloc"] ++ litsW 3 [0, 0, 8, 0] ++ litsW 4 [2, 0, 0] ++ litsW 5 [1, 0, 0]

/-- `.LCPI1188_0` 32-byte aligned, which `vmovaps` reads. -/
def lcpiAligned : List (Sym × Nat) := [alignFactAt 3 0 32]

/-- The entry: the frame, the address, the label regions; `malloc` returns to 22. -/
def entry : Cut2 := Cut2.entry 912 [(2, 24)] labs labW 22 [1, 2, 3, 4, 5]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 912, 8, .var 16⟩, ⟨0, 904, 8, .var 7⟩, ⟨0, 896, 8, .var 15⟩, ⟨0, 888, 8, .var 14⟩, ⟨0, 880, 8, .var 13⟩,
    ⟨0, 872, 8, .var 12⟩, ⟨0, 864, 8, .var 1⟩]

/-- The label regions of every cut after the entry. -/
def labsAt : List (Label × Nat) := [(gotLabel "malloc", 2), (lcpi, 3), (genLabel, 4), (oneLabel, 5)]

/-- The regions of every cut of the head and the loop. -/
def rs0 : List (Nat × Nat) := [(17, 920), (2, 24), (18, 8), (19, 32), (20, 24), (21, 24)]

/-- A cut at `pc` with the registers `regs` besides RSP, the words `words` besides the pushes' and the label
regions', the blocks `bl` (base ghost, bytes; regions from 6 on, born); its walk's call returns to `ret`. -/
def mk (pc ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (bl : List (Nat × Nat) := [])
    (bounds : List (Sym × Nat) := []) : Cut2 where
  i := pc
  ret := ret
  rs := rs0 ++ bl
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ labW ++ words
  dirty := (0, 0, 912) :: bl.zipIdx.map fun (q, j) => (6 + j, 0, q.2)
  born := bl.zipIdx.map fun (_, j) => 6 + j
  labels := labsAt
  ro := [1, 2, 3, 4, 5]
  bounds := bounds

/-! ## `col(count, 0)` and the first sum -/

/-- The arguments' registers: the address (R15), the values (R13), the `Flushes` (R12). -/
def kR : List (Reg64 × Sym) := [(.r15, .ptr 1 0), (.r13, .var 9), (.r12, .var 5)]

/-- The flags' end. -/
abbrev endS : Sym := .bin .add .W64 (.var 4) (.bin .mul .W64 (.var 3) (.lit 8))

/-- The iterator over the flags: no front and no back iterator, the flags' slice, `count`'s address. -/
def itW : List Write :=
  [⟨0, 216, 8, .var 8⟩, ⟨0, 696, 8, .lit 0⟩, ⟨0, 768, 8, .lit 0⟩, ⟨0, 840, 8, .var 4⟩, ⟨0, 848, 8, endS⟩,
    ⟨0, 856, 8, .ptr 0 216⟩]

/-- After `malloc(8)`, its result RAX (ghost 50); `handle_alloc_error` returns to 343. -/
def m1 : Cut2 := mk 22 343 (kR ++ [(.r14, .var 8), (.rax, .var 50)]) itW

/-- The key's buffer (region 6); `malloc(544)` returns to 28. -/
def b1 : Cut2 := mk 24 28 (kR ++ [(.r14, .var 8), (.rax, .ptr 6 0)]) itW [(50, 8)]

/-- After `malloc(544)`, its result RAX (ghost 51), the key `[count]` in region 6; `handle_alloc_error` returns to
348. -/
def m2 : Cut2 := mk 28 348 (kR ++ [(.rbx, .ptr 6 0), (.rax, .var 51)]) (itW ++ [⟨6, 0, 8, .var 8⟩]) [(50, 8)]

/-- The leaf (region 7). -/
def b2 : Cut2 :=
  mk 30 0 (kR ++ [(.rbx, .ptr 6 0), (.rax, .ptr 7 0)]) (itW ++ [⟨6, 0, 8, .var 8⟩]) [(50, 8), (51, 544)]

/-- The words after `col(count, 0)`: the iterator, its copy's front, the values. -/
def itW1 : List Write := itW ++ [⟨0, 224, 8, .var 9⟩, ⟨0, 528, 8, .lit 0⟩]

/-- `col(count, 0)` a record at the frame's 504; `add` returns to 80. -/
def e1 : Cut2 := mk 67 80 [(.r15, .ptr 1 0), (.r12, .var 5)] itW1

/-- After `add(Form::default(), col(count, 0))`: the counter at the frame's 56. -/
def a1 : Cut2 := mk 80 0 [(.r15, .ptr 1 0), (.r12, .var 5)] itW1

/-! ## The loop over the flags -/

/-- The words that the loop keeps: the address, the `Flushes`, `count` (twice), the values, no back iterator. -/
def kW : List Write :=
  [⟨0, 16, 8, .ptr 1 0⟩, ⟨0, 200, 8, .var 5⟩, ⟨0, 208, 8, .var 8⟩, ⟨0, 216, 8, .var 8⟩, ⟨0, 224, 8, .var 9⟩,
    ⟨0, 400, 8, .lit 0⟩]

/-- The flag's address and the flags left. -/
def lW : List Write := [⟨0, 232, 8, .var 25⟩, ⟨0, 240, 8, .var 29⟩]

/-- The counter's words at the frame's 24, also in RBX, R13 and R14. -/
def cW : List Write := [⟨0, 24, 8, .var 26⟩, ⟨0, 32, 8, .var 27⟩, ⟨0, 40, 8, .var 28⟩]

/-- The registers with the counter's words, and `malloc`'s address. -/
def cR : List (Reg64 × Sym) := [(.rbx, .var 26), (.r13, .var 27), (.r14, .var 28), (.r12, .label "malloc")]

/-- The loop's head: the flag region 6, at R8 (ghost 25); `prod` returns to 135. -/
def cL : Cut2 where
  i := 128
  ret := 135
  rs := rs0 ++ [(25, 8)]
  regs := (.rsp, .ptr 0 8) :: cR ++ [(.r8, .var 25)]
  words := pushW ++ labW ++ kW ++ lW ++ cW
  dirty := [(0, 0, 912)]
  labels := labsAt
  aliases := [(.var 25, 6, 0)]
  ro := [1, 2, 3, 4, 5, 6]

/-- After `prod(flag, count, 1)` into the frame's 104, the flag in R15 (ghost 30); `malloc(16)` returns to 137. -/
def p1 : Cut2 := mk 135 137 (cR ++ [(.r15, .var 30)]) (kW ++ lW ++ cW)

/-- After `malloc(16)`, its result RAX (ghost 52); `handle_alloc_error` returns to 333. -/
def p2 : Cut2 := mk 137 333 (cR ++ [(.r15, .var 30), (.rax, .var 52)]) (kW ++ lW ++ cW)

/-- The key's buffer (region 6); `malloc(544)` returns to 149. -/
def n2 : Cut2 := mk 139 149 (cR ++ [(.r15, .var 30), (.rax, .ptr 6 0)]) (kW ++ lW ++ cW) [(52, 16)]

/-- After `malloc(544)`, its result RAX (ghost 53), the key `[min, max]` (ghosts 55, 56) in region 6;
`handle_alloc_error` returns to 338. -/
def p3 : Cut2 :=
  mk 149 338 (cR ++ [(.rbp, .ptr 6 0), (.rax, .var 53)]) (kW ++ lW ++ cW ++ keyW 6 [.var 55, .var 56]) [(52, 16)]

/-- The leaf (region 7); the frame's 296, which `vmovaps` writes, 16-byte aligned. -/
def n3 : Cut2 :=
  mk 151 0 (cR ++ [(.rbp, .ptr 6 0), (.rax, .ptr 7 0)]) (kW ++ lW ++ cW ++ keyW 6 [.var 55, .var 56])
    [(52, 16), (53, 544)] [alignFactAt 0 296 16]

/-- The second product's words at the frame's 168, its leaf ghost 31. -/
def tW : List Write := [⟨0, 168, 8, .var 31⟩, ⟨0, 176, 8, .lit 0⟩, ⟨0, 184, 8, .lit 1⟩]

/-- Before the first `add`: the counter at the frame's 56, the first product at 80, the second at 168; it returns to
188. -/
def n4 : Cut2 := mk 182 188 [(.r12, .label "malloc"), (.r15, .var 31), (.rbx, .ptr 0 80)] (kW ++ lW ++ tW)

/-- After the first `add`, its sum at the frame's 248; the second `add` returns to 199; the frame's 56 16-byte
aligned. -/
def s1 : Cut2 :=
  mk 188 199 [(.r12, .label "malloc"), (.r15, .var 31), (.rbx, .ptr 0 80), (.r14, .ptr 0 248), (.r13, .ptr 0 56)]
    (kW ++ lW ++ tW) [] [alignFactAt 0 56 16]

/-- After the second `add`: the counter at the frame's 248. -/
def s2 : Cut2 := mk 199 0 [(.r12, .label "malloc")] (kW ++ lW)

/-! ## `prefix` and the push row -/

/-- `count` and the values. -/
def vW : List Write := [⟨0, 216, 8, .var 8⟩, ⟨0, 224, 8, .var 9⟩]

/-- After the loop: the counter at the frame's 272; `malloc(544)` returns to 263. -/
def q : Cut2 := mk 260 263 [(.r15, .ptr 1 0), (.r12, .var 5)] vW

/-- After `malloc(544)`, its result RAX (ghost 54); `handle_alloc_error` returns to 353. -/
def q1 : Cut2 := mk 263 353 [(.r15, .ptr 1 0), (.r12, .var 5), (.rax, .var 54)] vW

/-- The constant's leaf (region 6). -/
def q2 : Cut2 := mk 265 0 [(.r15, .ptr 1 0), (.r12, .var 5), (.rax, .ptr 6 0)] vW [(54, 544)] lcpiAligned

/-- The ghosts 22 to 24 that the leaf from `q2` names: the address's words. -/
def addrLoads : List (Nat × Sym) := [(22, .load 1 0 8), (23, .load 1 8 8), (24, .load 1 16 8)]

/-- `constant(SEP_MEM)` at the frame's 496 (a record), the address copied; the first `counted` returns to 289. -/
def q3 : Cut2 := mk 278 289 [(.r12, .var 5)] (vW ++ addrWr 520)

/-! ## `col(count, 0)` and the pull row -/

/-- The words of `prefix`'s address and of the closure. -/
def eW : List Write := addrWr 520 ++ envWr 24 496 9

/-- After the first `counted` into the frame's 56; `malloc(8)` returns to 291. -/
def r1 : Cut2 := mk 289 291 [(.r12, .var 5), (.r14, .var 8)] eW

/-- After `malloc(8)`, its result RAX (ghost 57); `handle_alloc_error` returns to 358. -/
def r2 : Cut2 := mk 291 358 [(.r12, .var 5), (.r14, .var 8), (.rax, .var 57)] eW

/-- The key's buffer (region 6); `malloc(544)` returns to 297. -/
def r3 : Cut2 := mk 293 297 [(.r12, .var 5), (.r14, .var 8), (.rax, .ptr 6 0)] eW [(57, 8)]

/-- After `malloc(544)`, its result RAX (ghost 58), the key `[count]` in region 6; `handle_alloc_error` returns to
363. -/
def r4 : Cut2 := mk 297 363 [(.r12, .var 5), (.rbx, .ptr 6 0), (.rax, .var 58)] (eW ++ [⟨6, 0, 8, .var 8⟩]) [(57, 8)]

/-- The leaf (region 7). -/
def r5 : Cut2 :=
  mk 299 0 [(.r12, .var 5), (.rbx, .ptr 6 0), (.rax, .ptr 7 0)] (eW ++ [⟨6, 0, 8, .var 8⟩]) [(57, 8), (58, 544)]

/-- `col(count, 0)` at the frame's 328 (a record); the second `counted` returns to 314. -/
def r6 : Cut2 := mk 310 314 [(.r12, .var 5)] eW

/-! ## `pair`, the drop and the return -/

/-- A cut of the tail at `pc`: the frame alone. -/
def mkT (pc ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := pc
  ret := ret
  rs := [(17, 920)]
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ words
  dirty := [(0, 0, 912)]

/-- After the second `counted` into the frame's 104; `pair` returns to 318. -/
def t1 : Cut2 := mkT 314 318 [(.r12, .var 5)] (addrWr 520)

/-- After `pair`; `drop_glue::<[Form]>` returns to 321. -/
def t2 : Cut2 := mkT 318 321 [] []

/-- After `drop_glue::<[Form]>`: the return. -/
def t3 : Cut2 := mkT 321 0 [] []

/-- The cuts' directives. -/
def cuts : List Nat :=
  [22, 24, 28, 30, 67, 80, 128, 135, 137, 139, 149, 151, 182, 188, 199, 260, 263, 265, 278, 289, 291, 293, 297, 299,
    310, 314, 318, 321]

/-- The smaller and the larger of `x` and `y`, as the code's `cmov`s compute them. -/
def minS (x y : Sym) : Sym := .ite (.cmp .ult .W64 x y) x y
def maxS (x y : Sym) : Sym := .ite (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))) x y

end

end ProverAsm.Bus.X64.LayoutTables.MemoryIfAny
