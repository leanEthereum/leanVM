module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueHeadWalks
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampCuts

/-!
# `AtInstance::value`'s dispatch: the inline path, its cuts (x86-64)

With fewer than two tasks or threads `fold_reduce` runs its tasks itself (`.LBB220_282`, directive
`1558`), the trampoline's loops inlined: it reads `WORKER_ID` (`w0`, at the TLS block (code `72`)
plus `WORKER_ID@DTPOFF`), takes the accumulator `buf + 128 w0` (panicking unless `w0 < T`), sets it
to tag `1`, value zero (`.LBB220_312`, `1822`) unless its tag's low four bytes are `1`, then runs
the tasks (`.LBB220_315`, `1847`), each its `chunk` steps (`.LBB220_317`, `1863`: `eq[t]`'s and
`sums[t]`'s bounds checked, then `eq[t].mul_unreduced(sums[t][0])` XORed into the accumulator,
`1869`), and at the end (`.LBB220_277`, `1526`) clears `IN_TASK` (`1528`) and reaches the
dispatch's end (`1529`).

The cuts hold `topoCut`'s regions; from `c1559` on also the accumulator (region `10`, ghost `152`,
`56` bytes, born) and `IN_TASK` (`11`, ghost `112`, one byte, born); `c1559` also `WORKER_ID`'s
cell (`12`, ghost `151`), `c1869` `eq[t]` (`12`, ghost `175`) and `sums[t]`'s first element (`13`,
ghost `176`), both born and read-only.

Ghosts: `150` the worker `w0`, `151` the cell, `152` the accumulator, `160` its tag word, `161`–`166`
its six qwords (`accI`), `170` R14 (`24 · chunk · i`), `171` RBP (the task `i`, the next one from
`c1863` on), `172` RDI (the step `t`), `173` R10 (the steps left), `174` R13 (`24 t`), `175`, `176`
`eq[t]`'s and `sums[t]`'s addresses.
-/

namespace NativeRustcX64

@[expose] public section

/-- The value reads only the environment's ghosts below `n` and its regions' bases (and labels). -/
def Sym.ghostsBelow (n : Nat) : Sym → Bool
  | .lit _ => true
  | .var j => decide (j < n)
  | .ptr _ _ => true
  | .label _ => true
  | .bin _ _ a b => a.ghostsBelow n && b.ghostsBelow n
  | .un _ _ a => a.ghostsBelow n
  | _ => false

end

public section

variable [Kraken.Labels]

/-- **A value of the ghosts below `n`** is the same in two environments with those ghosts and the
same regions. -/
theorem Sym.eval_ghostsBelow {env env' : Env} {n : Nat} (hv : ∀ j < n, env.vars j = env'.vars j)
    (hr : env.regions = env'.regions) : ∀ s : Sym, s.ghostsBelow n = true → s.eval env = s.eval env'
  | .lit _, _ => rfl
  | .var i, h => by
    simp only [Sym.ghostsBelow, decide_eq_true_eq] at h
    simp only [Sym.eval, hv i h]
  | .ptr r o, _ => by simp only [Sym.eval, Env.base, hr]
  | .label _, _ => rfl
  | .bin op w a b, h => by
    simp only [Sym.ghostsBelow, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_ghostsBelow hv hr a h.1, eval_ghostsBelow hv hr b h.2]
  | .un op w a, h => by
    simp only [Sym.ghostsBelow] at h
    simp only [Sym.eval, eval_ghostsBelow hv hr a h]
  | .reg _, h => by simp [Sym.ghostsBelow] at h
  | .load .., h => by simp [Sym.ghostsBelow] at h
  | .loadx .., h => by simp [Sym.ghostsBelow] at h
  | .retAddr, h => by simp [Sym.ghostsBelow] at h
  | .vreg .., h => by simp [Sym.ghostsBelow] at h
  | .tern .., h => by simp [Sym.ghostsBelow] at h
  | .ite .., h => by simp [Sym.ghostsBelow] at h

end

end NativeRustcX64

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `WORKER_ID`'s cell: the TLS block (code `72`, ghost `113`) plus `WORKER_ID@DTPOFF`. -/
def cellI : Sym := .bin .add .W64 (.var 113) (.label VTramp.dtpLabel)

/-- The accumulator `buf + (w0 << 7)`. -/
def slotI : Sym := .bin .add .W64 (.var 131) (.bin .shl .W64 (.var 150) (.lit 7))

/-- The frame's words the inline path keeps: the dispatch's end's (`xorWords`), the job's
(`envWords`), `IN_TASK`'s address (code `32`), the task count (code `128`). -/
def inlWords : List Write :=
  xorWords ++ envWords ++ [⟨0, 48, 8, .var 112⟩, ⟨0, 144, 8, .var 123⟩]

/-- The TLS block's address (code `72`), until the panic's location replaces it (`1838`). -/
def tbWord : Write := ⟨0, 88, 8, .var 113⟩

/-- **The inline path's head** (directive `1558`), `c1394`'s regions. -/
def c1558 : Cut2 := topoCut 1558 [] (inlWords ++ [tbWord])

/-- The regions the inline path adds: the accumulator (`10`), `IN_TASK` (`11`). -/
def inlRs : List (Nat × Nat) := [(152, 56), (112, 1)]

/-- A cut of the inline path at directive `i`: `topoCut`'s, the accumulator and `IN_TASK` (born,
dirty, aliased by `slotI` and `IN_TASK`'s address), more regions `ex` (born `exB`, read-only
`exRo`, aliases `exAl`). -/
def inlCut (i : Nat) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym))
    (words : List Write) (ex : List (Nat × Nat)) (exB exRo : List Nat)
    (exAl : List (Sym × Nat × Int)) : Cut2 :=
  let c := topoCut i regs (inlWords ++ words)
  let c1 : Cut2 := { c with vregs := vregs }
  let rs := c1.rs ++ inlRs ++ ex
  let bn : List Nat := [10, 11] ++ exB
  let dt := c1.dirty ++ [(10, 0, 56), (11, 0, 1)]
  let ro := c1.ro ++ exRo
  let c' : Cut2 := { c1 with rs := rs, born := bn, dirty := dt, ro := ro }
  { c' with toCut := { c'.toCut with aliases := [(slotI, 10, 0), (.var 112, 11, 0)] ++ exAl } }

/-- **Past the label** (directive `1559`): the regions added, the cell (`12`). -/
def c1559 : Cut2 := inlCut 1559 [] [] [tbWord] [(151, 8)] [] [12] [(cellI, 12, 0)]

/-- The words of the new regions at `1559`: the cell holds `w0` (ghost `150`), the accumulator's
tag word `0`. -/
def newWords : List Write := [⟨12, 0, 8, .var 150⟩, ⟨10, 0, 8, .lit 0⟩]

/-- **`c1559` with the new regions' words**, which an edge cannot give (`At2.addWords`). -/
def c1559w : Cut2 := { c1559 with toCut := { c1559.toCut with words := c1559.words ++ newWords } }

/-- The accumulator's ghosts: `161`–`166`, its qwords in order. -/
def accI : List Nat := [161, 162, 163, 164, 165, 166]

/-- The accumulator's tag word (ghost `160`) and its value's six qwords. -/
def accWordsI : List Write :=
  [⟨10, 0, 8, .var 160⟩, ⟨10, 8, 8, .var 161⟩, ⟨10, 16, 8, .var 162⟩, ⟨10, 24, 8, .var 163⟩,
    ⟨10, 32, 8, .var 164⟩, ⟨10, 40, 8, .var 165⟩, ⟨10, 48, 8, .var 166⟩]

/-- YMM0: the accumulator's last four qwords. -/
def accV : List (RegMm × List Sym) := [(.mm0, [.var 163, .var 164, .var 165, .var 166])]

/-- `&slot.1` at code `24`. -/
def slot8Word : Write := ⟨0, 40, 8, .bin .add .W64 slotI (.lit 8)⟩

/-- **The accumulator ready** (`.LBB220_313`, directive `1830`): RAX the accumulator, RCX `&fold`'s
address (`run`'s third word), R8 its second qword. -/
def c1830 : Cut2 :=
  inlCut 1830 [(.rax, slotI), (.rcx, .ptr 0 192), (.r8, .var 162)] accV (accWordsI ++ [slot8Word])
    [] [] [] []

/-- The words of the loops: `24 · chunk` at code `16`, `&slot.1`, the accumulator. -/
def loopWordsI : List Write := accWordsI ++ [⟨0, 32, 8, times24 (.var 122)⟩, slot8Word]

/-- The registers of the loops: RAX the accumulator, RDX the chunk, R9 `fold`'s address, R8 the
accumulator's second qword, R14 `24 · chunk · i`, RBP the task. -/
def loopRegsI : List (Reg64 × Sym) :=
  [(.rax, slotI), (.rdx, .var 122), (.r9, .ptr 0 592), (.r8, .var 162), (.r14, .var 170),
    (.rbp, .var 171)]

/-- **A task's start** (`.LBB220_315`, directive `1847`). -/
def c1847 : Cut2 := inlCut 1847 loopRegsI accV loopWordsI [] [] [] []

/-- The registers of a step: RDI the step, RSI `eq`'s length, RCX the `AtInstance`'s address, RBX
`eq`'s buffer, R15 the accumulator's first qword, R10 the steps left, R13 `24 t`. -/
def stepRegsI : List (Reg64 × Sym) :=
  loopRegsI ++ [(.rdi, .var 172), (.rsi, .var 53), (.rcx, .ptr 0 360), (.rbx, .var 52),
    (.r15, .var 161), (.r10, .var 173), (.r13, .var 174)]

/-- **A step's start** (`.LBB220_317`, directive `1863`): RBP the next task. -/
def c1863 : Cut2 := inlCut 1863 stepRegsI accV loopWordsI [] [] [] []

/-- `eq[t]`'s and `sums[t]`'s addresses. -/
def eqI : Sym := .bin .add .W64 (.var 52) (.var 174)
def sumsI : Sym := .bin .add .W64 (.var 82) (.bin .mul .W64 (.var 174) (.lit 2))

/-- **A step past its bound checks** (directive `1869`): R12 `sums`' length, `eq[t]` (region `12`),
`sums[t]`'s first element (`13`). -/
def c1869 : Cut2 :=
  inlCut 1869 (stepRegsI ++ [(.r12, .var 83)]) accV loopWordsI [(175, 24), (176, 24)] [12, 13]
    [12, 13] [(eqI, 12, 0), (sumsI, 13, 0)]

/-- **The tasks done** (`.LBB220_277`, directive `1526`). -/
def c1526 : Cut2 := inlCut 1526 [] [] accWordsI [] [] [] []

/-- The cuts the inline path's walks stop at. -/
def inlCuts : List Nat := [1559, 1830, 1847, 1863, 1869, 1526, 1529]

/-! ## The edges' ghosts -/

/-- From the head: the accumulator cleared, tag `1`, value zero. -/
def σClearI : List (Nat × Sym) :=
  [(160, .lit 1), (161, .lit 0), (162, .lit 0), (163, .lit 0), (164, .lit 0), (165, .lit 0),
    (166, .lit 0)]

/-- Into the tasks: R14 and the task `0`. -/
def σTasksI : List (Nat × Sym) := [(170, .lit 0), (171, .lit 0)]

/-- The next task. -/
def i1I : Sym := .bin .add .W64 (.var 171) (.lit 1)

/-- R14 at the next task. -/
def r14N : Sym := .bin .add .W64 (times24 (.var 122)) (.var 170)

/-- From a task with no step to the next. -/
def σSkipI : List (Nat × Sym) := [(170, r14N), (171, i1I)]

/-- From a task's start to its first step. -/
def σInnerI : List (Nat × Sym) :=
  [(171, i1I), (172, .bin .mul .W64 (.var 171) (.var 122)), (173, .var 122), (174, .var 170)]

/-- Past a step's bound checks: `eq[t]` and `sums[t]`. -/
def σElemI : List (Nat × Sym) := [(175, eqI), (176, sumsI)]

/-- A step's product: `eq[t]` at region `12`, `sums[t][0]` at `13`. -/
def σBodyI : List (Nat × Sym) := VTramp.σBodyOf 12 13 accI

/-- From a step to the next. -/
def σStepI : List (Nat × Sym) :=
  [(172, .bin .add .W64 (.var 172) (.lit 1)), (173, .bin .sub .W64 (.var 173) (.lit 1)),
    (174, .bin .add .W64 (.lit 24) (.var 174))] ++ σBodyI

/-- From a task's last step to the next task. -/
def σNextI : List (Nat × Sym) := (170, r14N) :: σBodyI

end

end ProverX64V3Clmul.KeccakGkr.Prove
