module

public import ProverAsm.Layout.TableFill.Cuts

/-!
# `SetTable::fill`: the cuts

`<SetTable as Table>::fill` (`ProverX64V3Clmul.Witness.TableFill.code`), its frame `2296` bytes below the six
pushes (`Offs`: `2352` bytes from the frame's bottom to the return address), eight committed columns, the rows'
count at `88` in the trace (`64 + 24`). The regions are `Layout.TableFill.Cuts`'.

The windows' checks (`FillCtx::runs`, `crates/prover/lean_vm_core/src/tables.rs`): window `c`'s length in RCX (RDI
for the last), tested empty (`eIdx c`, its tag `0`) or not (`nIdx c`, then checked against the height,
`assert_eq!` at tables.rs:165: `assert_failed` at directive 449). Each window leaves a tag (`tagR`, `1` for a window
of the height) and, for a window of the height, its address: in the frame's slots at `16`, `8` and `88` for the
first three (ghosts `50` to `52`, named at the entry by `selfWords`, so that a cut names them whether the window wrote
them or not), in `ptrR` for the others (ghosts `53` to `57`; an empty window leaves the register as it was).

Ghosts: `30 + c` window `c`'s tag, `50 + c` its address (or what its slot or register held), `60` the height
(`ctx + 88`), `61` the table's rows' count, `62` the table's rows (`trace + 64`, the closure's second word), `63`
`__tls_get_addr`'s result (the thread's block), `64` the tasks' count (`tasksS`), `70 + c` window `c`'s length, `80 + c`
the padding row's word `c`.

The cuts: `entry` (0); `head` (8, after the prologue); `cW c ne` (window `c`'s test done, `1 ≤ c ≤ 7`); `cJ` (150,
the windows' checks done); `cT` (266, `__tls_get_addr`'s return); `cD` (398, after the dispatch); the stops
(`stops`: the panics' calls).
-/

namespace ProverAsm.Layout.TableFill.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `SET`'s frame and columns. -/
def O : Offs := ⟨2352, 8, 88⟩

/-- The jumps (`jumpTable code`, a literal). -/
def jt : List (Nat × Nat) :=
  [(20,450), (22,457), (26,106), (29,439), (36,112), (40,439), (47,118), (51,439), (58,124), (62,439), (68,130),
    (72,439), (78,136), (82,439), (88,142), (92,439), (98,148), (102,439), (105,150), (111,37), (117,48),
    (123,59), (129,69), (135,79), (141,89), (147,99), (173,568), (267,462), (272,468), (275,390), (279,390),
    (282,472), (290,476), (294,484), (299,492), (313,505), (317,409), (328,324), (333,340), (339,335),
    (345,513), (349,520), (354,526), (360,365), (364,556), (369,537), (371,377), (376,562), (382,547),
    (384,398), (389,535), (392,398), (413,419), (418,318), (422,415), (425,415), (430,415), (438,415),
    (471,273), (475,283), (483,295), (491,300), (504,535), (512,535), (519,350), (525,355), (545,372),
    (546,377), (554,398), (555,385), (559,365), (561,365), (565,377), (567,377), (573,575), (606,602),
    (611,584), (616,612), (617,584)]

/-- The calls that panic (the windows' `assert_failed` at 449, the column count's at 456, the rows' `panic_fmt` at
461, `IN_TASK`'s at 467, the padding row's `panic_bounds_check` at 571) and the pool's stops. -/
def stops : List Nat := [388, 449, 456, 461, 467, 503, 511, 534, 571]

/-- The frame's slots of the first three windows' addresses. -/
def slots : List Nat := [16, 8, 88]

/-- Each window's tag register. -/
def tagR : List Reg64 := [.r10, .r9, .r11, .r14, .r12, .rbp, .r8, .rdx]

/-- The registers of windows `3` to `7`'s addresses. -/
def ptrR : List Reg64 := [.rbx, .r15, .r13, .rcx, .rax]

/-- The directives after window `c`'s test: nonempty (`nIdx`), empty (`eIdx`). -/
def nIdx : List Nat := [0, 37, 48, 59, 69, 79, 89, 99]
def eIdx : List Nat := [0, 112, 118, 124, 130, 136, 142, 148]

/-- The slots' words, ghosts `50` to `52`. -/
def slotWords : List Write := slots.zipIdx.map fun (o, j) => ⟨0, o, 8, .var (50 + j)⟩

/-- The entry. -/
def entry : Cut2 := c0 O slots

/-- The head, after the prologue. -/
def head : Cut2 := c1 O 8 slotWords

/-- The words every cut from the windows' checks on keeps: the saved registers and the return address, the read-only
data's, the slots, the height, the context's address, the rows' count, the closure's two words (`232(%rsp)`). -/
def wordsW : List Write :=
  savedWords O ++ labWords ++ slotWords ++
    [⟨0, 24, 8, .var 60⟩, ⟨0, 96, 8, .ptr 1 0⟩, ⟨0, 104, 8, .var 61⟩, ⟨0, 240, 8, .ptr 0 96⟩, ⟨0, 248, 8, .var 62⟩]

/-- Windows `j < c`'s tags and, from `3` on, their addresses' registers. -/
def doneRegs (c : Nat) : List (Reg64 × Sym) :=
  ((List.range c).map fun j => (tagR.getD j .rax, .var (30 + j))) ++
    ((List.range c).filterMap fun j => if 3 ≤ j then some (ptrR.getD (j - 3) .rax, .var (50 + j)) else none)

/-- The callee-saved registers of windows `c` to `5`'s addresses, as at the entry. -/
def todoRegs (c : Nat) : List (Reg64 × Sym) :=
  [(.rbx, .var 1), (.r15, .var 15), (.r13, .var 13)].zipIdx.filterMap fun (q, j) =>
    if c ≤ 3 + j then some q else none

/-- **Window `c`'s test done** (`1 ≤ c ≤ 7`), nonempty (`ne`) or empty: its length in RCX (RDI for the last), the
height in RAX. -/
def cW (c : Nat) (ne : Bool) : Cut2 where
  i := if ne then nIdx.getD c 0 else eIdx.getD c 0
  rs := rsH O
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0), (.rax, .var 60),
    (if c = 7 then .rdi else .rcx, .var (70 + c))] ++ doneRegs c ++ todoRegs c
  words := wordsW
  aliases := aliasH O
  dirty := [(0, 0, O.fsz)]
  labels := labsR
  ro := roH

/-- **The windows' checks done** (150, `.LBB447_34`): the tags and the addresses' registers. -/
def cJ : Cut2 where
  i := 150
  rs := rsH O
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0)] ++ doneRegs 8
  words := wordsW
  aliases := aliasH O
  dirty := [(0, 0, O.fsz)]
  labels := labsR
  ro := roH

/-- The job's environment's five words at `40(%rsp)`: the height's word, the padding block, the rows' count's word,
the closure, the windows' array. -/
def envWords : List Write :=
  [⟨0, 48, 8, .ptr 0 24⟩, ⟨0, 56, 8, .ptr 0 256⟩, ⟨0, 64, 8, .ptr 0 104⟩, ⟨0, 72, 8, .ptr 0 240⟩,
    ⟨0, 80, 8, .ptr 0 112⟩]

/-- The windows' array at `104(%rsp)`: entry `j` its tag and its address (or what its slot or register held). -/
def arrayWords : List Write :=
  (List.range 8).flatMap fun j => [⟨0, 112 + 16 * j, 8, .var (30 + j)⟩, ⟨0, 120 + 16 * j, 8, .var (50 + j)⟩]

/-- The padding block at `248(%rsp)`: column `c`, `RUN` copies of the padding row's word `c`. -/
def padWords : List Write :=
  (List.range 8).flatMap fun c => (List.range 32).map fun i => ⟨0, 256 + 256 * c + 8 * i, 8, .var (80 + c)⟩

/-- The tasks' count, `⌈height / 32⌉` as the code computes it (directives 247 to 253: `height >> 5`, plus one by
`sbb $-1` when the low five bits are not all clear). -/
def tasksS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.var 60) (.lit 5)) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 (.var 60)) (.lit 31)) (.lit 1)) (.lit 1) (.lit 0))

/-- **`__tls_get_addr`'s return** (266): RAX the thread's block, R14 the height, R15 the tasks' count; `filled` set;
the job's environment written. -/
def cT : Cut2 where
  i := 266
  rs := rsH O
  regs := [(.rsp, .ptr 0 8), (.rax, .var 63), (.r14, .var 60), (.r15, .var 64)]
  words := wordsW ++ envWords ++ arrayWords ++ padWords ++ [⟨10, 0, 8, .lit 8⟩]
  aliases := aliasH O
  dirty := [(0, 0, O.fsz), (10, 0, 8)]
  labels := labsR
  ro := roH

/-- **After the dispatch** (398, `.LBB447_42`, the inline call's return and the join's end): RBP `IN_TASK`'s byte
(region `11`). -/
def cD : Cut2 where
  i := 398
  rs := rsH O ++ [(26, 1)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 11 0)]
  words := savedWords O ++ labWords
  aliases := aliasH O
  dirty := [(0, 0, O.fsz), (10, 0, 8), (11, 0, 1)]
  labels := labsR
  ro := roH

/-- The cuts' directives: the head, the windows' tests, the checks' end, `__tls_get_addr`'s return, the dispatch's
end, the stops. -/
def cuts : List Nat := [8] ++ nIdx.drop 1 ++ eIdx.drop 1 ++ [150, 266, 398] ++ stops

/-- The frame, the walks' writes up to the windows' checks' end. -/
def fr : List (Nat × Nat × Nat) := [(0, 0, O.fsz)]

/-- The frame and `filled`, the writes up to `__tls_get_addr`'s call. -/
def frF : List (Nat × Nat × Nat) := [(0, 0, O.fsz), (10, 0, 8)]

end

end ProverAsm.Layout.TableFill.Set
