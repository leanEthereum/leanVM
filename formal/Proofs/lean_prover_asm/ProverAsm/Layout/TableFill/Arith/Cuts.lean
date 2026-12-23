module

public import ProverAsm.Layout.TableFill.Deref.Cuts

/-!
# `Arith::fill`: the cuts

`<Arith as Table>::fill` (`ProverX64V3Clmul.Witness.TableFill5.code`), `XOR`'s and `MUL`'s, is `DEREF`'s code
(`Layout.TableFill.Deref.Cuts`) with three more directives before the windows' checks: it reads `is_xor` (the byte at
RDI, `x`) and takes the trace's rows of its table at `32 * (1 - x)` in the trace (`traceRowsOff`). Its frame, its
columns, the windows' slots and registers, the padding block and the job's environment are `DEREF`'s, the directives
from the closure on `DEREF`'s plus `3`, so the cuts reuse `DEREF`'s words.

The entry (`entry x`) has the byte at RDI as a read-only region (`3`, ghost `5`), the read-only data's from `4` on; the
head (`head x`) is after the read (11), RAX the byte. The cuts from the head on depend on `x` only by the rows' offset
(`O x`).
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.TableFill.Deref (tagL addrL lenR slots slotWords doneRegs doneWords todoRegs wordsW arrayWords
  padWords offBlock envWords)

@[expose] public section

/-- `Arith`'s frame and columns, `is_xor` `x`: the rows' count at `24` (`XOR`) or `56` (`MUL`) in the trace. -/
def O (x : Bool) : Offs := ⟨8176, 15, if x then 24 else 56⟩

/-- The jumps (`jumpTable code`, a literal). -/
def jt : List (Nat × Nat) :=
  [(25, 554), (27, 561), (31, 195), (34, 543), (41, 201), (45, 543), (53, 207), (57, 543), (65, 213), (69, 543),
    (77, 219), (81, 543), (89, 225), (93, 543), (101, 231), (105, 543), (113, 237), (117, 543), (125, 243),
    (129, 543), (136, 249), (140, 543), (147, 255), (151, 543), (157, 261), (161, 543), (167, 267), (171, 543),
    (177, 273), (181, 543), (187, 279), (191, 543), (194, 281), (200, 42), (206, 54), (212, 66), (218, 78), (224, 90),
    (230, 102), (236, 114), (242, 126), (248, 137), (254, 148), (260, 158), (266, 168), (272, 178), (278, 188),
    (336, 665), (350, 334), (376, 566), (381, 571), (384, 497), (388, 497), (391, 574), (399, 577), (403, 584),
    (408, 591), (421, 603), (425, 514), (435, 431), (440, 447), (446, 442), (452, 610), (456, 617), (461, 623),
    (467, 472), (471, 653), (476, 634), (478, 484), (483, 659), (489, 644), (491, 504), (496, 632), (499, 504),
    (518, 524), (523, 426), (527, 520), (530, 520), (535, 520), (542, 520), (573, 382), (576, 392), (583, 404),
    (590, 409), (602, 632), (609, 632), (616, 457), (622, 462), (642, 479), (643, 484), (651, 504), (652, 492),
    (656, 472), (658, 472), (662, 484), (664, 484), (671, 673), (704, 700), (709, 682), (714, 710), (715, 682)]
/-- The panic calls the walks end at, none reached (decision 14(c)): the windows' `assert_failed` (553), the column
count's (560), the rows' `panic_fmt` (565), `IN_TASK`'s (570), the padding row's `panic_bounds_check` (669). -/
def panicCalls : List Nat := [553, 560, 565, 570, 669]

/-- The directives after window `j`'s test: nonempty (`nIdx`), empty (`eIdx`). -/
def nIdx : List Nat := [0, 42, 54, 66, 78, 90, 102, 114, 126, 137, 148, 158, 168, 178, 188]
def eIdx : List Nat := [0, 201, 207, 213, 219, 225, 231, 237, 243, 249, 255, 261, 267, 273, 279]

/-- The read-only data's words (`labWords`), their regions from `4` on. -/
def labWordsA : List Write :=
  [⟨4, 16, 4, .lit 0⟩, ⟨5, 8, 4, .lit 0⟩, ⟨6, 0, 8, .lit 0⟩, ⟨7, 0, 8, .label "syscall"⟩, ⟨8, 0, 8, .label "memcpy"⟩]

/-- **The entry**: `c0`'s regions with the byte at RDI (region `3`, ghost `5`) before the read-only data's. -/
def entry (x : Bool) : Cut2 :=
  Cut2.entry (O x).fsz [(4, 96), (3, 16 * (O x).nCols), (5, 1)] labs
    (labWordsA ++ selfWords slots ++ [⟨3, 0, 1, .lit (if x then 1 else 0)⟩]) 0 [1, 2, 3, 4, 5, 6, 7, 8]

/-- **The head**, after `is_xor`'s read (11): `c1`'s, RAX the byte in place of RDI (the byte's address, a region of
the entry's only). -/
def head (x : Bool) : Cut2 :=
  { c1 (O x) 11 slotWords with
    regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0), (.rcx, .var 2), (.rax, .lit (if x then 1 else 0))] ++
      savedRegs }

/-- **Window `j`'s test done** (`1 ≤ j ≤ 14`), nonempty (`ne`) or empty: `DEREF`'s. -/
def cW (x : Bool) (j : Nat) (ne : Bool) : Cut2 where
  i := if ne then nIdx.getD j 0 else eIdx.getD j 0
  rs := rsH (O x)
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0), (.r14, .var 60), (lenR j, .var (140 + j))] ++
    doneRegs j ++ todoRegs j
  words := wordsW ++ doneWords j
  aliases := aliasH (O x)
  dirty := [(0, 0, (O x).fsz)]
  labels := labsR
  ro := roH

/-- **The windows' checks done** (281). -/
def cJ (x : Bool) : Cut2 where
  i := 281
  ret := 358
  rs := rsH (O x)
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.r14, .var 60)] ++ doneRegs 15
  words := wordsW ++ doneWords 15
  aliases := aliasH (O x)
  dirty := [(0, 0, (O x).fsz)]
  labels := labsR
  ro := roH

/-- **`memcpy`'s return** (358). -/
def cM (x : Bool) : Cut2 where
  i := 358
  ret := 375
  rs := rsH (O x)
  regs := [(.rsp, .ptr 0 8), (.r14, .var 60), (.rbx, .ptr 0 448), (.r12, .ptr 0 4288)]
  words := wordsW ++ doneWords 15 ++ arrayWords ++ padWords 4288 ++ [⟨10, 0, 8, .lit 15⟩]
  aliases := aliasH (O x)
  dirty := [(0, 0, (O x).fsz), (10, 0, 8)]
  labels := labsR
  ro := roH

/-- `cM` with the copy's words in place of the block's, written out (`cM'_words`). -/
def cM' (x : Bool) : Cut2 :=
  { cM x with words := wordsW ++ doneWords 15 ++ arrayWords ++ [⟨10, 0, 8, .lit 15⟩] ++ padWords 448 }

/-- **`__tls_get_addr`'s return** (375), R12 the job's environment. -/
def cT (x : Bool) : Cut2 where
  i := 375
  rs := rsH (O x)
  regs := [(.rsp, .ptr 0 8), (.rax, .var 63), (.r14, .var 60), (.r15, .var 64), (.r12, .ptr 0 4288)]
  words := wordsW ++ doneWords 15 ++ arrayWords ++ padWords 448 ++ envWords ++ [⟨10, 0, 8, .lit 15⟩]
  aliases := aliasH (O x)
  dirty := [(0, 0, (O x).fsz), (10, 0, 8)]
  labels := labsR
  ro := roH

/-- **After the dispatch** (506). -/
def cD (x : Bool) : Cut2 := cBack (O x) 506

/-- The cuts' directives. -/
def cuts : List Nat := [11] ++ nIdx.drop 1 ++ eIdx.drop 1 ++ [281, 358, 375, 506] ++ panicCalls

/-- The frame and `filled`. -/
def frF : List (Nat × Nat × Nat) := [(0, 0, 8176), (10, 0, 8)]

/-- The frame. -/
def fr : List (Nat × Nat × Nat) := [(0, 0, 8176)]

end

end ProverAsm.Layout.TableFill.Arith
