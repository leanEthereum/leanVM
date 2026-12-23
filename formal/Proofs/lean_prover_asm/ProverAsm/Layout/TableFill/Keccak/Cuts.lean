module

public import ProverAsm.Layout.TableFill.Cuts

/-!
# `KeccakTable::fill`: the cuts

`<KeccakTable as Table>::fill` (`ProverX64V3Clmul.Witness.TableFill4.code`), its frame `72408` bytes below the six
pushes (`Offs`: `72464` bytes from the frame's bottom to the return address), `137` committed columns, the rows' count
at `184` in the trace (`160 + 24`). The regions are `Layout.TableFill.Cuts`'; a frame offset below is region `0`'s,
`8` above the code's `(%rsp)`.

The code does not unroll its loops: the stack probe (seventeen pages, unrolled by the entry's walk), the windows'
checks (`.LTableFill4_5`, directive `43`), which write the windows' array at `2272` (entry `j` its tag, then its
address or its length `0`), the array's copy to `80` (`memcpy` of `2192` bytes), the padding block (`.LTableFill4_11`,
directive `65`), column `j` at `2272 + 256 j` the `RUN` copies of the padding row's word `j`, and its copy to `37344`
(`memcpy` of `35072` bytes). A loop's cut is one per turn `i` (`cK i`, `cP i`): its counters literal, so that every
turn's walk is concrete, the turns checked at once over `i` (`Keccak.Walks`). What the turns wrote (the array, the
padding block) is no cut's words but the facts the cuts carry (`Keccak.Steps`).

Ghosts: `60` the height, `61` the table's rows' count, `62` the padding row's length, `63` the thread's block
(`__tls_get_addr`'s result), `64` the tasks' count.
-/

namespace ProverAsm.Layout.TableFill.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `KECCAK`'s frame and columns. -/
def O : Offs := ⟨72464, 137, 184⟩

/-- The jumps (`jumpTable code`, a literal). -/
def jt : List (Nat × Nat) :=
  [(13, 9), (27, 284), (29, 291), (32, 43), (42, 54), (47, 34), (50, 273), (53, 36), (67, 395), (81, 65), (106, 296),
    (111, 301), (114, 227), (118, 227), (121, 304), (129, 307), (133, 314), (138, 321), (151, 333), (155, 244),
    (165, 161), (170, 177), (176, 172), (182, 340), (186, 347), (191, 353), (197, 202), (201, 383), (206, 364),
    (208, 214), (213, 389), (219, 374), (221, 234), (226, 362), (229, 234), (248, 254), (253, 156), (257, 250),
    (260, 250), (265, 250), (272, 250), (303, 112), (306, 122), (313, 134), (320, 139), (332, 362), (339, 362),
    (346, 187), (352, 192), (372, 209), (373, 214), (381, 234), (382, 222), (386, 202), (388, 202), (392, 214),
    (394, 214), (401, 403), (434, 430), (439, 412), (444, 440), (445, 412)]

/-- The panic calls the walks end at, none reached (decision 14(c); `Keccak.Steps` refutes each from its leaf's
tests): a window's `assert_failed` (283), the column count's (290), the rows' `panic_fmt` (295), the padding row's
`panic_bounds_check` (399). -/
def panicCalls : List Nat := [283, 290, 295, 399]

/-- The entry. -/
def entry : Cut2 := c0 O []

/-- The head, after the prologue and the stack probe. -/
def head : Cut2 := c1 O 15 []

/-- The frame's words from the head's walk on: the saved registers and the return address, the read-only data's, the
height twice (`32(%rsp)`, `40(%rsp)`), the rows' count, the closure (the context, then `40(%rsp)`'s address). -/
def wordsK : List Write :=
  savedWords O ++ labWords ++
    [⟨0, 40, 8, .var 60⟩, ⟨0, 48, 8, .var 60⟩, ⟨0, 56, 8, .var 61⟩, ⟨0, 64, 8, .ptr 1 0⟩, ⟨0, 72, 8, .ptr 0 48⟩]

/-- `filled`, set to the column count. -/
def filledW : List Write := [⟨10, 0, 8, .lit 137⟩]

/-- A cut with the head's regions, aliases and labels. -/
def cutH (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (dirty : List (Nat × Nat × Nat)) : Cut2 where
  i := i
  ret := ret
  rs := rsH O
  regs := regs
  words := words
  aliases := aliasH O
  dirty := dirty
  labels := labsR
  ro := roH

/-- **The windows' checks, turn `i`** (43, `.LTableFill4_5`): RCX `i`, RAX `16 i`, the height in R13. -/
def cK (i : Nat) : Cut2 :=
  cutH 43 60 [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rdx, .ptr 2 0), (.r13, .var 60), (.rcx, .lit i),
    (.rax, .lit (16 * i))] wordsK [(0, 0, O.fsz)]

/-- **The array's copy's return** (60). -/
def cM1 : Cut2 :=
  cutH 60 0 [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r13, .var 60), (.r14, .ptr 0 80)] wordsK [(0, 0, O.fsz)]

/-- **The padding block, turn `i`** (65, `.LTableFill4_11`): RCX `i`, RAX column `i`'s end less `32`, RDI the
padding row's length; `filled` set. -/
def cP (i : Nat) : Cut2 :=
  cutH 65 89 [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r13, .var 60), (.r14, .ptr 0 80), (.rdi, .var 62),
    (.rcx, .lit i), (.rax, .ptr 0 (2496 + 256 * i))] (wordsK ++ filledW) [(0, 0, O.fsz), (10, 0, 8)]

/-- **The padding block's copy's return** (89): RBX the copy, R12 the block. -/
def cM2 : Cut2 :=
  cutH 89 105 [(.rsp, .ptr 0 8), (.rbx, .ptr 0 37344), (.r12, .ptr 0 2272), (.r13, .var 60), (.r14, .ptr 0 80)]
    (wordsK ++ filledW) [(0, 0, O.fsz), (10, 0, 8)]

/-- The job's environment's five words at `2272`: the height's word, the padding block's copy, the rows' count's
word, the closure, the windows' array. -/
def envWords : List Write :=
  [⟨0, 2272, 8, .ptr 0 40⟩, ⟨0, 2280, 8, .ptr 0 37344⟩, ⟨0, 2288, 8, .ptr 0 56⟩, ⟨0, 2296, 8, .ptr 0 64⟩,
    ⟨0, 2304, 8, .ptr 0 80⟩]

/-- **`__tls_get_addr`'s return** (105): RAX the thread's block, R12 the job's environment, R13 the height, R15 the
tasks' count. -/
def cT : Cut2 :=
  cutH 105 0 [(.rsp, .ptr 0 8), (.rax, .var 63), (.r12, .ptr 0 2272), (.r13, .var 60), (.r15, .var 64)]
    (wordsK ++ envWords ++ filledW) [(0, 0, O.fsz), (10, 0, 8)]

/-- **After the dispatch** (236, after `IN_TASK`'s clear, the dispatch kit's end). -/
def cD : Cut2 := cBack O 236

/-- The cuts' directives: the head, the loops' heads, the copies' returns, `__tls_get_addr`'s return, the dispatch's
end, the panic calls. -/
def cuts : List Nat := [15, 43, 60, 65, 89, 105, 236] ++ panicCalls

end

end ProverAsm.Layout.TableFill.Keccak
