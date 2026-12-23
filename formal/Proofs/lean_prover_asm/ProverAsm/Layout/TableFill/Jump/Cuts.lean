module

public import ProverAsm.Layout.TableFill.Deref.Cuts

/-!
# `JumpTable::fill`: the cuts

`<JumpTable as Table>::fill` (`ProverX64V3Clmul.Witness.TableFill3.code`), its frame `7608` bytes below the six
pushes (`Offs`: `7664` bytes from the frame's bottom to the return address), fourteen committed columns, the rows'
count at `152` in the trace (`128 + 24`). The shape is `DEREF`'s (`Layout.TableFill.Deref.Cuts`): the windows'
checks, each window's tag and address in a frame slot or a register (`tagL`, `addrL`), the padding block built in the
frame and copied by `memcpy`, the job's environment, `__tls_get_addr`.

The closure differs from `DEREF`'s: four words at `400` (the trace's rows, the context's 16 bytes at `56` copied to
`432`, its word at `32` copied to `160`, the context), ghosts `65` to `67` the context's words at `32`, `56` and `64`.

Ghosts: `100 + j` window `j`'s tag, `120 + j` its address (or what its slot or register held), `140 + j` its
length, `60` the height, `61` the table's rows' count, `62` the table's rows (`trace + 128`).
-/

namespace ProverAsm.Layout.TableFill.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.TableFill.Deref (Loc)

@[expose] public section

/-- `JUMP`'s frame and columns. -/
def O : Offs := ⟨7664, 14, 152⟩

/-- The jumps (`jumpTable code`, a literal). -/
def jt : List (Nat × Nat) :=
  [(28, 535), (30, 542), (34, 186), (37, 524), (44, 192), (48, 524), (56, 198), (60, 524), (68, 204), (72, 524),
    (80, 210), (84, 524), (92, 216), (96, 524), (104, 222), (108, 524), (116, 228), (120, 524), (127, 234),
    (131, 524), (138, 240), (142, 524), (148, 246), (152, 524), (158, 252), (162, 524), (168, 258), (172, 524),
    (178, 264), (182, 524), (185, 266), (191, 45), (197, 57), (203, 69), (209, 81), (215, 93), (221, 105),
    (227, 117), (233, 128), (239, 139), (245, 149), (251, 159), (257, 169), (263, 179), (317, 646), (331, 315),
    (357, 547), (362, 552), (365, 478), (369, 478), (372, 555), (380, 558), (384, 565), (389, 572), (402, 584),
    (406, 495), (416, 412), (421, 428), (427, 423), (433, 591), (437, 598), (442, 604), (448, 453), (452, 634),
    (457, 615), (459, 465), (464, 640), (470, 625), (472, 485), (477, 613), (480, 485), (499, 505), (504, 407),
    (508, 501), (511, 501), (516, 501), (523, 501), (554, 363), (557, 373), (564, 385), (571, 390), (583, 613),
    (590, 613), (597, 438), (603, 443), (623, 460), (624, 465), (632, 485), (633, 473), (637, 453), (639, 453),
    (643, 465), (645, 465), (652, 654), (685, 681), (690, 663), (695, 691), (696, 663)]

/-- The panic calls the walks end at, none reached (decision 14(c)): the windows' `assert_failed` (534), the column
count's (541), the rows' `panic_fmt` (546), `IN_TASK`'s (551), the padding row's `panic_bounds_check` (650). -/
def panicCalls : List Nat := [534, 541, 546, 551, 650]

/-- Each window's tag. -/
def tagL : List Loc :=
  [.reg .rcx, .slot 24, .slot 16, .slot 72, .slot 64, .slot 56, .slot 48, .reg .r11, .reg .r8, .reg .r10, .reg .rbx,
    .reg .r12, .reg .rbp, .reg .rdi]

/-- Each window's address. -/
def addrL : List Loc :=
  [.slot 152, .slot 144, .slot 136, .slot 128, .slot 120, .slot 112, .slot 104, .slot 96, .slot 88, .reg .r15,
    .reg .r13, .reg .rax, .reg .r9, .reg .rdx]

/-- The register of window `j`'s length at its test. -/
def lenR (j : Nat) : Reg64 := if 12 ≤ j then .rdi else .rax

/-- The directives after window `j`'s test: nonempty (`nIdx`), empty (`eIdx`). -/
def nIdx : List Nat := [0, 45, 57, 69, 81, 93, 105, 117, 128, 139, 149, 159, 169, 179]
def eIdx : List Nat := [0, 192, 198, 204, 210, 216, 222, 228, 234, 240, 246, 252, 258, 264]

/-- The address slots' offsets. -/
def slots : List Nat := [152, 144, 136, 128, 120, 112, 104, 96, 88]

/-- The address slots' words, ghosts `120 + j`. -/
def slotWords : List Write := slots.zipIdx.map fun (o, j) => ⟨0, o, 8, .var (120 + j)⟩

/-- The entry. -/
def entry : Cut2 := c0 O slots

/-- The head, after the prologue. -/
def head : Cut2 := c1 O 10 slotWords

/-- Windows `i < j`'s tags and addresses in registers. -/
def doneRegs (j : Nat) : List (Reg64 × Sym) :=
  (List.range j).flatMap fun i =>
    (match tagL.getD i (.slot 0) with | .reg r => [(r, .var (100 + i))] | .slot _ => []) ++
    (match addrL.getD i (.slot 0) with | .reg r => [(r, .var (120 + i))] | .slot _ => [])

/-- Windows `i < j`'s tags in slots. -/
def doneWords (j : Nat) : List Write :=
  (List.range j).filterMap fun i => match tagL.getD i (.reg .rax) with
    | .slot o => some ⟨0, o, 8, .var (100 + i)⟩
    | .reg _ => none

/-- The callee-saved registers of windows `j` on, as at the entry. -/
def todoRegs (j : Nat) : List (Reg64 × Sym) :=
  [(9, Reg64.r15, Sym.var 15), (10, .rbx, .var 1), (10, .r13, .var 13), (11, .r12, .var 12),
    (12, .rbp, .var 7)].filterMap
    fun (i, r, s) => if j ≤ i then some (r, s) else none

/-- The words every cut of the windows' checks keeps: the saved registers and the return address, the read-only
data's, the address slots, the height, the context's word at `32`, the rows' count, the closure's four words
(`400`), the context's 16 bytes at `56`. -/
def wordsW : List Write :=
  savedWords O ++ labWords ++ slotWords ++
    [⟨0, 80, 8, .var 60⟩, ⟨0, 160, 8, .var 65⟩, ⟨0, 168, 8, .var 61⟩, ⟨0, 400, 8, .var 62⟩, ⟨0, 408, 8, .ptr 0 432⟩,
      ⟨0, 416, 8, .ptr 0 160⟩, ⟨0, 424, 8, .ptr 1 0⟩, ⟨0, 432, 8, .var 66⟩, ⟨0, 440, 8, .var 67⟩]

/-- **Window `j`'s test done** (`1 ≤ j ≤ 13`), nonempty (`ne`) or empty: its length in `lenR j`, the height in R14. -/
def cW (j : Nat) (ne : Bool) : Cut2 where
  i := if ne then nIdx.getD j 0 else eIdx.getD j 0
  rs := rsH O
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0), (.r14, .var 60), (lenR j, .var (140 + j))] ++
    doneRegs j ++ todoRegs j
  words := wordsW ++ doneWords j
  aliases := aliasH O
  dirty := [(0, 0, O.fsz)]
  labels := labsR
  ro := roH

/-- **The windows' checks done** (266, `.LTableFill3_58`): the tags and the addresses. -/
def cJ : Cut2 where
  i := 266
  ret := 339
  rs := rsH O
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.r14, .var 60)] ++ doneRegs 14
  words := wordsW ++ doneWords 14
  aliases := aliasH O
  dirty := [(0, 0, O.fsz)]
  labels := labsR
  ro := roH

/-- The windows' array at `168(%rsp)`: entry `j` its tag and its address (or what its slot or register held). -/
def arrayWords : List Write :=
  (List.range 14).flatMap fun j => [⟨0, 176 + 16 * j, 8, .var (100 + j)⟩, ⟨0, 184 + 16 * j, 8, .var (120 + j)⟩]

/-- The padding block at `o`: column `j`, `RUN` copies of the padding row's word `j` (ghost `160 + j`). -/
def padWords (o : Nat) : List Write :=
  (List.range 14).flatMap fun j => (List.range 32).map fun i => ⟨0, o + 256 * j + 8 * i, 8, .var (160 + j)⟩

/-- **`memcpy`'s return** (339): the padding block built at `4024(%rsp)`, RBX its copy's address `440(%rsp)`, R12 the
block's; `filled` set; the windows' array written. -/
def cM : Cut2 where
  i := 339
  ret := 356
  rs := rsH O
  regs := [(.rsp, .ptr 0 8), (.r14, .var 60), (.rbx, .ptr 0 448), (.r12, .ptr 0 4032)]
  words := wordsW ++ doneWords 14 ++ arrayWords ++ padWords 4032 ++ [⟨10, 0, 8, .lit 14⟩]
  aliases := aliasH O
  dirty := [(0, 0, O.fsz), (10, 0, 8)]
  labels := labsR
  ro := roH

/-- A word off the padding block (`4032` to `7616`, region `0`). -/
def offBlock (w : Write) : Bool := !(w.r == 0 && decide (4032 ≤ w.off) && decide (w.off < 7616))

/-- `cM` with the copy's words in place of the block's, written out (`cM'_words`). -/
def cM' : Cut2 := { cM with words := wordsW ++ doneWords 14 ++ arrayWords ++ [⟨10, 0, 8, .lit 14⟩] ++ padWords 448 }

/-- The job's environment's five words at `4024(%rsp)`: the height's word, the padding block's copy, the rows' count's
word, the closure, the windows' array. -/
def envWords : List Write :=
  [⟨0, 4032, 8, .ptr 0 80⟩, ⟨0, 4040, 8, .ptr 0 448⟩, ⟨0, 4048, 8, .ptr 0 168⟩, ⟨0, 4056, 8, .ptr 0 400⟩,
    ⟨0, 4064, 8, .ptr 0 176⟩]

/-- **`__tls_get_addr`'s return** (356): RAX the thread's block, R14 the height, R15 the tasks' count, R12 the job's
environment; `filled` set; the windows' array, the padding block's copy and the job's environment written. -/
def cT : Cut2 where
  i := 356
  rs := rsH O
  regs := [(.rsp, .ptr 0 8), (.rax, .var 63), (.r14, .var 60), (.r15, .var 64), (.r12, .ptr 0 4032)]
  words := wordsW ++ doneWords 14 ++ arrayWords ++ padWords 448 ++ envWords ++ [⟨10, 0, 8, .lit 14⟩]
  aliases := aliasH O
  dirty := [(0, 0, O.fsz), (10, 0, 8)]
  labels := labsR
  ro := roH

/-- **After the dispatch** (487, after `IN_TASK`'s clear, the dispatch kit's end). -/
def cD : Cut2 := cBack O 487

/-- The cuts' directives: the head, the windows' tests, the checks' end, `memcpy`'s and `__tls_get_addr`'s returns,
the dispatch's end, the panic calls. -/
def cuts : List Nat := [10] ++ nIdx.drop 1 ++ eIdx.drop 1 ++ [266, 339, 356, 487] ++ panicCalls

/-- The frame and `filled`. -/
def frF : List (Nat × Nat × Nat) := [(0, 0, O.fsz), (10, 0, 8)]

/-- The frame, the walks' writes up to the windows' checks' end. -/
def fr : List (Nat × Nat × Nat) := [(0, 0, O.fsz)]

end

end ProverAsm.Layout.TableFill.Jump
