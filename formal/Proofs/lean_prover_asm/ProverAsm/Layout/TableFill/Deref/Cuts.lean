module

public import ProverAsm.Layout.TableFill.Set.Cuts
public import ProverAsm.Layout.TableFill.Memcpy

/-!
# `DerefTable::fill`: the cuts

`<DerefTable as Table>::fill` (`ProverX64V3Clmul.Witness.TableFill2.code`), its frame `8120` bytes below the six
pushes (`Offs`: `8176` bytes from the frame's bottom to the return address), fifteen committed columns, the rows'
count at `120` in the trace (`96 + 24`). The regions are `Layout.TableFill.Cuts`'.

The windows' checks (`FillCtx::runs`): window `j`'s length in RAX (RCX for windows `12` and `13`, R11 for the
last), tested empty (`eIdx j`) or not (`nIdx j`, then checked against the height in R14). Each window leaves a tag
(`1` for a window of the height) and, for a window of the height, its address, each in a frame slot or a register
(`tagL`, `addrL`). An empty window leaves its address's slot or register as it was.

Ghosts: `100 + j` window `j`'s tag, `120 + j` its address (or what its slot or register held), `140 + j` its
length, `60` the height, `61` the table's rows' count, `62` the table's rows (`trace + 96`, the closure's second
word).
-/

namespace ProverAsm.Layout.TableFill.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `DEREF`'s frame and columns. -/
def O : Offs := ⟨8176, 15, 120⟩

/-- The jumps (`jumpTable code`, a literal). -/
def jt : List (Nat × Nat) :=
  [(22,551), (24,558), (28,192), (31,540), (38,198), (42,540), (50,204), (54,540), (62,210), (66,540), (74,216),
    (78,540), (86,222), (90,540), (98,228), (102,540), (110,234), (114,540), (122,240), (126,540), (133,246),
    (137,540), (144,252), (148,540), (154,258), (158,540), (164,264), (168,540), (174,270), (178,540), (184,276),
    (188,540), (191,278), (197,39), (203,51), (209,63), (215,75), (221,87), (227,99), (233,111), (239,123),
    (245,134), (251,145), (257,155), (263,165), (269,175), (275,185), (333,662), (347,331), (373,563), (378,568),
    (381,494), (385,494), (388,571), (396,574), (400,581), (405,588), (418,600), (422,511), (432,428), (437,444),
    (443,439), (449,607), (453,614), (458,620), (464,469), (468,650), (473,631), (475,481), (480,656), (486,641),
    (488,501), (493,629), (496,501), (515,521), (520,423), (524,517), (527,517), (532,517), (539,517), (570,379),
    (573,389), (580,401), (587,406), (599,629), (606,629), (613,454), (619,459), (639,476), (640,481), (648,501),
    (649,489), (653,469), (655,469), (659,481), (661,481), (668,670), (701,697), (706,679), (711,707), (712,679)]
/-- The panic calls the walks end at, none reached (decision 14(c)): the windows' `assert_failed` (550), the column
count's (557), the rows' `panic_fmt` (562), `IN_TASK`'s (567), the padding row's `panic_bounds_check` (666). -/
def panicCalls : List Nat := [550, 557, 562, 567, 666]

/-- Where a window's value lives: a frame word (region `0`'s offset) or a register. -/
inductive Loc where
  | slot (o : Nat)
  | reg (r : Reg64)

/-- Each window's tag. -/
def tagL : List Loc :=
  [.reg .r8, .slot 24, .slot 16, .slot 80, .slot 72, .slot 64, .slot 56, .slot 48, .reg .r15, .reg .r10, .reg .rbx,
    .reg .r12, .reg .rbp, .reg .rdi, .reg .r11]

/-- Each window's address. -/
def addrL : List Loc :=
  [.slot 168, .slot 160, .slot 152, .slot 144, .slot 136, .slot 128, .slot 120, .slot 112, .slot 104, .slot 96,
    .reg .r13, .reg .rax, .reg .r9, .reg .rcx, .reg .rdx]

/-- The register of window `j`'s length at its test. -/
def lenR (j : Nat) : Reg64 := if j = 14 then .r11 else if 12 ≤ j then .rcx else .rax

/-- The directives after window `j`'s test: nonempty (`nIdx`), empty (`eIdx`). -/
def nIdx : List Nat := [0, 39, 51, 63, 75, 87, 99, 111, 123, 134, 145, 155, 165, 175, 185]
def eIdx : List Nat := [0, 198, 204, 210, 216, 222, 228, 234, 240, 246, 252, 258, 264, 270, 276]

/-- The address slots' offsets. -/
def slots : List Nat := addrL.filterMap fun | .slot o => some o | .reg _ => none

/-- The address slots' words, ghosts `120 + j`. -/
def slotWords : List Write := (addrL.zipIdx).filterMap fun
  | (.slot o, j) => some ⟨0, o, 8, .var (120 + j)⟩
  | (.reg _, _) => none

/-- The entry. -/
def entry : Cut2 := c0 O slots

/-- The head, after the prologue. -/
def head : Cut2 := c1 O 10 slotWords

/-- Windows `i < j`'s tags and addresses in registers, and their tags in slots. -/
def doneRegs (j : Nat) : List (Reg64 × Sym) :=
  (List.range j).flatMap fun i =>
    (match tagL.getD i (.slot 0) with | .reg r => [(r, .var (100 + i))] | .slot _ => []) ++
    (match addrL.getD i (.slot 0) with | .reg r => [(r, .var (120 + i))] | .slot _ => [])

def doneWords (j : Nat) : List Write :=
  (List.range j).filterMap fun i => match tagL.getD i (.reg .rax) with
    | .slot o => some ⟨0, o, 8, .var (100 + i)⟩
    | .reg _ => none

/-- The callee-saved registers of windows `j` on, as at the entry. -/
def todoRegs (j : Nat) : List (Reg64 × Sym) :=
  [(8, Reg64.r15, Sym.var 15), (10, .rbx, .var 1), (10, .r13, .var 13), (11, .r12, .var 12),
    (12, .rbp, .var 7)].filterMap
    fun (i, r, s) => if j ≤ i then some (r, s) else none

/-- The words every cut of the windows' checks keeps: the saved registers and the return address, the read-only
data's, the address slots, the height, the context's address, the rows' count, the closure's two words (`432(%rsp)`). -/
def wordsW : List Write :=
  savedWords O ++ labWords ++ slotWords ++
    [⟨0, 88, 8, .var 60⟩, ⟨0, 176, 8, .ptr 1 0⟩, ⟨0, 184, 8, .var 61⟩, ⟨0, 432, 8, .ptr 0 176⟩, ⟨0, 440, 8, .var 62⟩]

/-- **Window `j`'s test done** (`1 ≤ j ≤ 14`), nonempty (`ne`) or empty: its length in `lenR j`, the height in R14. -/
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

/-- **The windows' checks done** (278, `.LTableFill2_62`): the tags and the addresses. -/
def cJ : Cut2 where
  i := 278
  ret := 355
  rs := rsH O
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.r14, .var 60)] ++ doneRegs 15
  words := wordsW ++ doneWords 15
  aliases := aliasH O
  dirty := [(0, 0, O.fsz)]
  labels := labsR
  ro := roH

/-- The windows' array at `184(%rsp)`: entry `j` its tag and its address (or what its slot or register held). -/
def arrayWords : List Write :=
  (List.range 15).flatMap fun j => [⟨0, 192 + 16 * j, 8, .var (100 + j)⟩, ⟨0, 200 + 16 * j, 8, .var (120 + j)⟩]

/-- The padding block at `o`: column `j`, `RUN` copies of the padding row's word `j` (ghost `160 + j`). -/
def padWords (o : Nat) : List Write :=
  (List.range 15).flatMap fun j => (List.range 32).map fun i => ⟨0, o + 256 * j + 8 * i, 8, .var (160 + j)⟩

/-- **`memcpy`'s return** (355): the padding block built at `4280(%rsp)`, RBX its copy's address `440(%rsp)`, R12 the
block's; `filled` set; the windows' array written. -/
def cM : Cut2 where
  i := 355
  ret := 372
  rs := rsH O
  regs := [(.rsp, .ptr 0 8), (.r14, .var 60), (.rbx, .ptr 0 448), (.r12, .ptr 0 4288)]
  words := wordsW ++ doneWords 15 ++ arrayWords ++ padWords 4288 ++ [⟨10, 0, 8, .lit 15⟩]
  aliases := aliasH O
  dirty := [(0, 0, O.fsz), (10, 0, 8)]
  labels := labsR
  ro := roH

/-- A word off the padding block (`4288` to `8128`, region `0`). -/
def offBlock (w : Write) : Bool := !(w.r == 0 && decide (4288 ≤ w.off) && decide (w.off < 8128))

/-- `cM` with the copy's words in place of the block's, written out (`cM'_words`: `copyW`'s, which the kernel is too
slow to filter in every check). -/
def cM' : Cut2 := { cM with words := wordsW ++ doneWords 15 ++ arrayWords ++ [⟨10, 0, 8, .lit 15⟩] ++ padWords 448 }

/-- The job's environment's five words at `4280(%rsp)`: the height's word, the padding block's copy, the rows' count's
word, the closure, the windows' array. -/
def envWords : List Write :=
  [⟨0, 4288, 8, .ptr 0 88⟩, ⟨0, 4296, 8, .ptr 0 448⟩, ⟨0, 4304, 8, .ptr 0 184⟩, ⟨0, 4312, 8, .ptr 0 432⟩,
    ⟨0, 4320, 8, .ptr 0 192⟩]

/-- The tasks' count, `⌈height / 32⌉` as the code computes it (`height >> 5`, plus one by `sbb $-1` when the low five
bits are not all clear). -/
def tasksS : Sym := Set.tasksS

/-- **`__tls_get_addr`'s return** (372): RAX the thread's block, R14 the height, R15 the tasks' count, R12 the job's
environment; `filled` set; the windows' array, the padding block's copy and the job's environment written. -/
def cT : Cut2 where
  i := 372
  rs := rsH O
  regs := [(.rsp, .ptr 0 8), (.rax, .var 63), (.r14, .var 60), (.r15, .var 64), (.r12, .ptr 0 4288)]
  words := wordsW ++ doneWords 15 ++ arrayWords ++ padWords 448 ++ envWords ++ [⟨10, 0, 8, .lit 15⟩]
  aliases := aliasH O
  dirty := [(0, 0, O.fsz), (10, 0, 8)]
  labels := labsR
  ro := roH

/-- **After the dispatch** (503, after `IN_TASK`'s clear, the dispatch kit's end). -/
def cD : Cut2 := cBack O 503

/-- The cuts' directives: the head, the windows' tests, the checks' end, `memcpy`'s and `__tls_get_addr`'s returns,
the dispatch's end, the panic calls. -/
def cuts : List Nat := [10] ++ nIdx.drop 1 ++ eIdx.drop 1 ++ [278, 355, 372, 503] ++ panicCalls

/-- The frame and `filled`. -/
def frF : List (Nat × Nat × Nat) := [(0, 0, O.fsz), (10, 0, 8)]

/-- The frame, the walks' writes up to the windows' checks' end. -/
def fr : List (Nat × Nat × Nat) := [(0, 0, O.fsz)]

end

end ProverAsm.Layout.TableFill.Deref
