/-
  LeanVM.Guest.CoreMode.Assemble

  The certificates closed from the core route's (`CoreFacts`), their residuals and termination facts
  with them.
-/

module

public import LeanVM.Guest.CoreMode.CertAssemble
public import LeanVM.Guest.CoreMode.Fam.ResS
public import LeanVM.Guest.CoreMode.ListLit
public import LeanVM.Guest.CoreMode.SigTrie
public import LeanVM.Guest.CoreMode.Fam.ResT
import LeanVM.Guest.EndExecEntry
import Clean.Circuit.Basic

/-!
# The core route's certificates closed

The end theorem's certificates are the core route's `Kc` (every function, its frame interface the
core route's `FnSpecC`). `CoreFacts` is what the core route's data gives of `Kc`: each one's static
facts, frame interface, code, termination facts and residuals (`NzOnly`: none but listed parameters'
nonzero values), its callees' signatures among `Kc`, no entry twice, `main` among them. `assemble`
closes `Kc` (`ModeCerts`) with the residuals (`ResTop`) and termination facts (`TermNode`) the end
theorem's assembly takes.
-/

/-!
# The core route

The guest's executability (on the honest hints every instruction finds its inputs written,
`GuestExecutionComplete`) is proved from per-function facts about the zkDSL core IR and the compiled
code, checked by the kernel, and generic theorems about the compilation proved once. Every compiled
function is on the core route. Hand proofs cite core names (a value or statement by `val%`, `pos%`,
a function by `fn%`), never bytecode offsets; what cites offsets is generated.

## Decomposition

Modedness is split by what each half needs to see.

* **Frame cells** (values, and the plumbing: header, callee frame pointers, jump targets, pooled
  constants, shared cells, range-check temporaries, hint cells) stay at the ISA:
  `CoreMode/Frame.lean`'s `frameOk`, one forward pass over the code as `Exec.exec` cuts it, a set of
  written frame offsets updated by the executor's own rules (`XOR`, `MUL` forward or back-solved by
  a divisor it knows nonzero, `KECCAK`, a `JUMP`'s cells, a `DEREF`'s pointer; a `DEREF` of mode
  `cell` stores when its frame side is written, loads when its heap side is known written or its
  offset is in the oracle `O`; through a cell holding the frame's own address it loads from a
  written cell of the frame, at a store's offset too). It has no certificate of its own: its data is
  the function's interface (`FFun`), the oracle and stores from the pairing, and its residual
  divisors from its own walk. The kernel decides it as `FK.frameOkK` and a window as `FK.frameWinK`
  (`CoreMode/FrameK.lean`): the same walk, one dispatch per instruction to a small function per
  kind, its state forced at each offset, the code's chunks walked one by one; `FrameKEq.lean` proves
  it is `frameRun` and gives `frameOk` and `frameWinS`; the generated checks decide their kernel
  copies (`CoreMode/FrameFast.lean`). A function with frame runs (`frameAddr`) walked whole is
  decided by the core route itself, the walk also checking at each offset its residual divisors and
  its frame run cells at the returns and the tail call (`frameCoreK`, `FaRetK.lean`), which
  `nzrOkK`, `faRetK` and `faTailK` would each check by a walk of their own. A heap certificate may
  also name frame run cells at a call (`HCert.fac`, `(ks, kp, k)`: at a call, `callIf`, dispatch or
  loop tail call on the values numbered `ks`, cell `k` of the `frameAddr (V.n kp) run`), which the
  call's needs may cite (`FaC`, `ReqOk`); the walk discharges them (`faCallOk`, its kernel form
  `callQ` in `frameCoreK` or `faCallK`): each `frameAddr` comes before the calls naming it in their
  block or an enclosing one (`facDomL`), so it is on their path and its pointer is its run's first
  cell's address (`HonB.fa`), and the walk's state at the call's `JUMP` (a call site's, by its
  callee frame cell, or a loop's tail call) has the cell written. Likewise at a read (`HCert.far`,
  `(d, kp, k)`: a `load` into `V.n d` may read cell `k` of the `frameAddr (V.n kp) run`, which the
  read's witness may cite, `FaR`): the walk's state at every `DEREF` of mode `cell` into the read's
  frame cell has it written, and the pairing never passes such a read before its own `DEREF`
  (`isFarRead`, `stopS`).
* **Heap cells**, the only part that needs reasoning, are proved at the core: one pass over the body
  over cells named by monomials of core values (`CCell`), each read's witnesses (`Wit`: an earlier
  event of its path, a precondition, a run, a residual) in a generated certificate (`HCert`). A call
  meets its callee's heap signature (`HSig`, `CoreMode/HeapCSig.lean`: points and runs over slots)
  and gains its guarantees; a loop helper's tail call meets its own preconditions, chained or
  covered. The kernel checks the pass as lean items (`CoreMode/HeapLoc.lean`, `HLoc`): each witness,
  and each value's monomial another item cites, an item checked on its own against rows of packed
  tables live at its position, and a walk of the body's positions tying the items to its statements,
  in pieces (`okBody`, `okLoop`; `okSplit` for a body split at a selector, `okSel` for one checked
  arm by arm at a dispatch's selector). The route takes any heap check through its interface,
  `HeapCSpec` (`CoreMode/HeapCSpec.lean`). The functions of `heaploc.py`'s `HEAPC`, each with what
  the items do not express yet, keep the pass as one evaluation, `CoreMode/HeapC.lean`'s `heapOkC`,
  in windows past a budget. A function with no call and no loop may instead pass `heapOk`
  (`CoreMode/Heap.lean`), whose guarantees are cells its own loads witness (`postOk`).
* **The pairing** ties the two: `CoreMode/PairDefs.lean`'s `pairOk`, an in-order pass over code and
  body pairing the code's flow hints and jumps with body positions, the heap events consumed in
  order, each `DEREF` of a `load` at its certificate cells, each `KECCAK` of its atom at its output
  cells, reads before it passed (so the bridge sees each `KECCAK`'s atom ahead, `Bridge.KeccakAt`);
  it checks the oracle `O` (the offsets whose `DEREF` reads a cell the heap certificate proves
  written) and the stores `S` that the frame walk reads. The route reads it only through its
  interface, `CoreMode/PairSpec.lean`'s `PairSpec`: the body position at each offset (`CFun.posAt`)
  and what each offset's hints and instruction do to it, by positions, which the pass meets
  (`pairOk_spec`). The hint bridge reads the same positions through its own interface,
  `Bridge/AlignSpec.lean`'s `AlignSpec` (the hints' flow atoms and the jumps' successors, past atoms
  that are no flow hints), which `PairSpec` refines (`PairSpec.align`, `aligned_of_pairOk`): a check
  proving `PairSpec` serves both.
* **Residuals**: the statements on core names a heap certificate's witnesses use (`CRes`: `lt`,
  `sub`, `nz`), each of a family (below), a decidable check on the function's own code whose
  soundness at its honest instances is proved once per family from B1.
* **Signatures** are contracts: each function's `Fn.«k».csig : Mode.Sig`
  (`CoreMode/Sig/<group>.lean`, tracked: the contracts' source, which `sigc.py` keeps as written) or
  one given in its rule file (`CONTRACTS`, below, written with `sigseed.py`'s literals), its frame
  cells checked against the frame layout and held by the route's checks to its heap signature
  (`CoreMode.ownOk`, `fitB`). A new function, or one whose frame layout changed, needs one in its
  rule file.

## The generic theorems

* `CoreMode/Spec.lean`, `FrameSpec`: what the stack invariant needs of one function, for any frame
  predicate `Q`; `Mode/InvRule.lean`'s `inv_rule_of_specs` builds `InvRule` from every function's,
  and `execute_complete_guest` follows.
* `CoreMode/CoreSound.lean`, `frameSpec_core`: a function whose core data its checks accept
  (`CoreOk`: its heap check's interface `HeapCSpec`, which the lean items give (`HLoc.okBody_spec`
  and the others) or, for `HEAPC`'s functions, the kernel-checked `heapOkC` (`heapOkC_spec`), or
  `heapOk`, `pairOk`, `frameOk` with its windows' `FrameAcc`, the signature's `ownOk`, `retVOk`,
  `shapeOk`, `jumpCallOk`, `jtdOk`) meets `FrameSpec` at the core route's frame predicate `CoreAt`
  (the frame's honest valuation, its cells written as the passes say), wherever its frames have
  honest valuations. `CoreMode/CoreLoopC.lean`, `frameSpec_loopC`: the same for a loop helper
  (`LoopOkC`), whose body may hold calls, branches, `match`es and dispatches, take a frame run's
  address and, beside a pointer run, guarantee its cells within the run (`fas`, `faIn`: written at
  its return, `faRetOk`, and at its tail call, `faTailOk`, from where the next iteration's
  guarantees reach this one's), and read memory beside its `load`s (a range check, a `touch`, a
  `frameAddr`) when it guarantees no pointer run; a bound of its entry runs may be a parameter's
  exponent plus a constant, where the tail call passes the parameter on and a residual leaves room
  for the constant (`offRes`). Both share their step and call lemmas (`CoreFacts.lean`,
  `CoreJump.lean`: `heapRd_pair`, `fall_wrk`, `call_split`, `entry_fitB`, `post_wrk`, `resume_wrk`).
* `CoreMode/HeapCSound.lean`, `heapOkC_spec` (its parts `HeapCRun`, `HeapCInv`, `HeapCStmt`):
  `heapOkC` meets `HeapCSpec` (`CoreMode/HeapCSpec.lean`): every read of a path is written by the
  events before it, the guarantees written at return (`HeapCSpec.sound_all`, `soundW`).
  `HeapLocSound.lean`, `okBody_spec`, `okSplit_spec`, `okSel_spec`, and `HeapLocLoop.lean`,
  `okLoop_spec`: the lean items' checks meet `HeapCSpec` (their parts `HeapLoc*`: an item's rows,
  `HeapLocItem`, the walk's steps, `HeapLocStep`). `PairSound.lean`, `FrameSound.lean`: the
  pairing's and the frame walk's passes give their facts at each offset they reach. `PairSpec.lean`,
  `aligned_of_pairOk`: a function passing its pairing meets the hint bridge's alignment
  (`Bridge/AlignSpec.lean`'s `AlignSpec`) at the pairing's positions; the bridge's alignment is
  checked that way only (`CoreMode/AlignOk/`).
* Long functions are checked in windows from named states: `HeapCWin*` (the heap pass of `HEAPC`'s
  functions; the lean items cut theirs into pieces), `LoopWin` and `RouteWin` (a long body's other
  passes, chained by `Wins`), `PairRun` and `PairSlice` (the pairing: `pairOk_of_chainS`),
  `FrameWin` and `FrameSlice` (the frame walk: `chainFS_wins`). A window over a slice reads the code
  chunks it covers (`Bridge.slice`), not the code before it.
* `CoreMode/Assemble.lean`, `CoreFacts.of`, `assemble`: the generated certificates (`EndExec.CertE`,
  written one line each by `core_cert%`, `CoreMode/CertLit.lean`) closed into the end theorem's
  `ModeCerts`, with their termination facts and residuals.
* `EndExecCore.lean`, `coreHonAll_X`: on the tracks' invariant each frame of a function is an honest
  instance, its valuation the core route's; `EndExecCoreRes.lean`, `resFam_inst`: each family's
  residuals hold there. `EndExecFinal.lean` wires them into `ExecGaps` (`execGaps`).

## Semantic contracts

The heap pass proves "written before read" from static facts: cells, runs and pointer facts over the
parameters, and residuals that are value facts of one frame. A cell whose being written rests on a
fact of the run (that every query of a level has its fold written once the level's paths are
walked) has no such statement. For those, and only those, a function has a semantic
contract, `CoreMode.SemC` (`CoreMode/Core.lean`): a set of addresses it needs written at its entry
(`pre`) and one it guarantees written at its return (`post`), each a predicate of the final memory
and the words of its frame's slots. The table is `FnReg.semOf` (the registry kind `sems`, each entry
in its function's `CoreMode/Fn/<f>/Data.lean`); every function's core data holds it (`CFun.sm`), and
all but a few functions have none.

* **In the contracts.** A function with a semantic contract has the contract `semCt`: its mode or
  heap contract, and its entry set written at entry (`SemPre`), its return set at return
  (`SemPost`), at the words of its frame's slots in the reference image. `CtOk` names them at a
  function's own entry and at its callees'; the program's contracts are `ctOfS`
  (`CoreMode/Contracts.lean`), which `CoreFacts.of` ties to each function's core data (`CtLink`).
  `Mode.Ctr`, the pass, `HSig`, `Mode.Sig` and `HeapCSpec` know nothing of it.
* **In the frame predicate.** `CoreIn` has one clause for it: at every honest valuation, the
  addresses the contracts give after the events so far (`SemW`: the own entry set, and the return
  set of each call entered among them) are written. A call entered is told from the other events by
  `Quiet` (`HeapCSig.lean`), which the pairing's lemmas conclude of the events between two offsets.
* **The obligations**, `SemF`, a field of the honest valuation (`HonF.sem`), proved by hand for the
  functions on the registry's list `semFns` (`EndExec.SemFnOk`, proved in
  `CoreMode/Fn/<f>/Sem*.lean` and listed in its `Sound.lean`; an entry names the function and, as
  two Bool tests, the runs it may have exempt at entry and at return, which `semB` checks its core
  data against, with the frame run cells guaranteed at return (`faNeed`) where its contract may name
  them, but in a loop; the kernel decides `semB` as `semBK`, which reads the registries' keys as
  bits, `semsBits` and `semFnsBits`, and checks a function off the list without a search of the
  lists) and trivial for the others (`semF_none`, from the Bool `semB` of `CfOk`: neither the
  function nor a callee has a contract, and no run is exempt): a contract's slot counts are its
  function's; a callee's entry set is written before its call, and the own return set at the return,
  each by the events before (`WrittenS`, a part of `WrittenC`) or by a contract (`SemW`). Of a call
  among those events a hand proof may cite the cells, runs, pointer facts and pointer runs its
  function lists under the registry's kind `semPosts`, which `semB` checks are the callee's heap
  signature's guarantees. A loop's tail call is a call of itself: its entry set is asked there (`SemF.tail`),
  where it may also be cells of the frame's own runs (`FaS`: the next iteration reads this one's
  frame run), which the frame walk's state at the tail call has written (`faTailOk`, a field of
  `LoopOkC`); the return set of an iteration follows from the next one's (`Back`).
* **Two exemptions** tie the static signatures to it, data of `CFun` read by `sigOk` and `sigOkLP`:
  `xpost`, runs the mode signature guarantees that the heap signature does not give (written at
  return by `SemF.xpost`), so that callers see an ordinary guarantee; and `xpre`, runs of the heap
  signature's preconditions that the mode signature does not have (written at entry by `SemF.xpre`,
  from the own entry set), which may name a ghost word. A ghost word that is a value of the
  function's own body is listed in the registry kind `vgLoops` (`CoreMode.vgK`), its residual of the
  family `vgSub`.

The contracts in use are the fold cells of a WHIR level's query records
(`CoreMode/Fam/FoldDefs.lean`: `Folds`, the level's `n` fold cells, `FoldsAt` at a frame's slot
words) and the sets of `CoreMode/Fam/OpenSemDefs.lean`, which name a fold cell by its query's mark:
`level0_row` and `level0_rows` guarantee their queries' folds; `opening_first` the fold of the query
marked `0` and its run's windows (`oqFirstAt`); the loop of `opening_queries` at `x = g^i` of `N`
the folds of the queries marked `g^k`, `c·i ≤ k < c·N` (`oqTop`, `c` paths an iteration: a set of
the final memory, as no memory cell ties an iteration to its query but its mark), its entry set the
windows of the run before, its `xpre` runs; `opening_queries` the folds of all the level's queries
(`FoldsAt`, its `xpost` run), as the paths' marks are distinct and every query has one
(`B1/Opening/Marks.lean`). The counts the opening functions' obligations rest on, and that the marks
are distinct and cover the level, are carried to their instances (`EndExec.OqM`,
`Fn/opening_queries/OqM.lean`).

## Linked streams

A semantic contract's sets depend on the reader and the words of the frame's slots. A run whose base is a word of a
frame above the function's, which no parameter reaches, is neither such a set nor a run of a mode signature: the
leanPCS verifier's stream is a local of `pcs_open`, hinted whole there, and each level reads it through a cursor
loaded from its record. A mode signature's link `.hp 1 D` (the proof stream's cursor loops, `st`) names a cell of the
caller's frame, and the caller's check takes it only where that cell is one of the caller's parameters, written at
its entry (`hpArgOk`); a frame two calls above is no base at all. So a contract may carry a link, `SemC.lk = some
(h, D, L)` (`Core.lean`, "Linked streams"): the run `[M]·[0, L)` is written at entry (`SemPre`), `M` the word that the
reference image holds at cell `D` of the frame `h` header hops above (`LkAt`). No cell has to be written yet for the
link, only the run's.

* **In the heap signature** the run is over one more ghost slot, after the own parameter words' (`lkRun`), and it is
  one of the runs exempt from the mode signature (`CFun.xpre`). The registry kind `lkLoops` lists the function with
  its `L`, and `lkGl` (`CoreResG.lean`) checks the shape: no linked cell, that one ghost, that one run.
* **Its residuals** are its family's (`lkFams`, `lkSub`), over the ghost's value number, of any shape the family
  proves.
* **At a call** the caller's heap certificate has nothing of the callee's run: a caller reads its callee's mode
  signature. That the run is written there is an obligation of the caller's honest valuation, `LkF.call`, with `LkF.own`
  (the exempt run is the link's, at the word it names) and `LkF.self` (for a loop's tail call, whose frame has the
  same header). A function with a linked contract in sight has a family (`lkCl` in `semB`), whose soundness
  `EndExec.LkFnOk` gives the word, the residuals and the calls; `EndExecCoreLk.lean`'s `lkF_of` assembles `LkF`.
  The semantic obligations (`SemF`) are asked at the core data without the linked run (`CFun.semV`).

## Module names

The `CoreMode/` modules are named by what they check and a suffix for the variant: `C` the check
with calls (`HeapC`, `CoreLoopC`, `LoopBC`, `PairLoopC`; `PairC`, `PairJumpC` over its written
cells, the definition `WrittenC` in `HeapCSig.lean`), `L` a loop helper (`DataLC`), `HL` the heap
check's lean items (`GenHL`; their check `HeapLoc`, its proofs `HeapLoc*`), `W` or `Win` in windows
(`GenW`, `HeapCWin`, `FrameWin`, `RouteWin`, `LoopWin`), `Slice` windows over code slices
(`FrameSlice`, `PairSlice`), and, for the heap check's windows, `F` a function body's (`HeapCWinF`);
the generated data combine them (`GenDataC`, `GenDataLC`). The generated glue is by what it holds:
`GlueA` the advice, `GlueC` the code, `GlueE` the entries, `GlueG` the program's constants, `GlueP`
the powers of `g`. A family's shared definitions are `Fam/*Defs.lean` and its shared proofs
`Fam/Res*.lean`; a function's own facts carried down from its callers (`*Q.lean`: `CsQ`, `ExpQv`,
`TermQ`) and proofs (`Res*.lean`, `EndExecCore*.lean`) are in its own `Fn/<f>/` (below).

The executor's completeness on the guest (`Guest/EndExec*.lean`, the fields of `ExecGaps`, wired in
`EndExecFinal`) is named by the track each module follows: `EndExecA*` the bump pointer's (`YAlloc`:
`ACur` its cursor along the tree track, `AFrame` and `AFrSize` a callee frame's hint, `AReady` and
`AUsed` what an allocation hint needs and uses, `AKeep` each step keeping it, `ADyn` a dynamic
`HeapBuf`'s size a power of `g`, `AExtra` the hint-only cells' values, `AGaps` assembled),
`EndExecY*` the witness streams' (`YCur` the cursor, `YWit` a witness hint's pop, `YStep` the
entries a step pops, `YKeep` each step keeping it, `YAdv`, `YAl` and `YAdvAl` the advice the track
reads, `YPtr` and `YWitCells` the heap witness pointers and the witness atoms' destinations,
`YShape` the honest pushes' shape, `YDeployed` on the deployed alignment), `EndExecC*` the computed
hints' (`hintComputed`, `CAlign` on the deployed alignment; `CDeref` the `DEREF` pointers, `CUsed`
the cells a hint writes), `EndExecX*` the tracks' invariant `X` (`XOp` an instruction along the
reference, `XTrace` the tree track along a node's run) (`EndExecHonest` the theorems, given
`ExecGaps`, for a node within the deployed limits whose children the guest program accepts, and for
every node within them `NodeRelation` admits), and `EndExecCore*` the core route at the honest
instances (`Core` each frame an honest instance, `CoreRes` and `CoreResAll` the residual families,
then a family each: `CoreSplit`, `CoreSt`, `CoreLink`, `CoreLk` the linked streams, `CoreFn` the predicates of a
function's own entries; a function's own, `EndExecCoreVt` `verify_tables`, `EndExecCoreDa` `da_pad`,
`EndExecCoreMono` `child_claim_list_mono`, are in its `CoreMode/Fn/<f>/`). The rest are named for
what they prove: `EndExec` the final chain, `EndExecParts` the prologue's and the reference's fields
discharged, `EndExecPro` the prologue, `EndExecEntry` the entries distinct, `EndExecJumpCells` the
jumps' cells, `EndExecChain` the chained `match`es' arms, `EndExecW` the facts carried down at
listed parameters. In `Guest/B1/`, a piece's module with `C` after its prefix proves its
completeness (on the honest values every statement holds: `Gkr/GlC*`, `KeccakGkr/VkC*`) and the
plain one its soundness (`Gkr/GlLayer`, `Gkr/GlTail`). `verify_tables`' completeness,
`B1/Tables/VtC/`, follows its body's windows: `A*` the whole function (its honest data `AHon`,
memory and buffers `ADefs`, oracle `AOracle`, the `Rel`-level statement `AMain`, placed, bounded and
weighed `AWeight`), `S*` the statements before the bus sides (`SAll`; `SSortAll` and `SSort` the
block certification, `SGrpT` its generated groups, `SP2` the heights and the paddings, `SShared` the
shared selector tables, `SLoads` where they read, `SBase` helpers), `B*` the bus sides (`BMain`, the
selectors `BSel`, `BSels`, the bytecode share `BBc`; the totals they read are `Vt/`'s, on `VtP`),
`Z*` the table sumcheck and the tail (`ZSetup` its rounds, `ZTail` the binding and the return,
`ZBase` their values and the loop `verify_tables_loop0`, `ZInBuf` their reads), `F*` the table
evaluations, forms, air terms and final check (`FComplete`, with the honest window `FData`; the
evaluations, forms and air terms are `Vt/`'s, on `VtF`). The unprefixed ones serve every window: the
honest valuation `Hon` and its relation statement by statement `Glue`, the body as the evaluator
walks it `Flat`, where loads read `InBuf`, the stores `Stores` (generated) and the loads that are
none (in `Hon`), the range checks' reads `Agree`, the callees `Kids` and `Calls`, and the placed
form `Lift`.

## Each function's own files

What the route knows of one guest function alone lives in that function's own files, read
generically; the generators and the shared Lean files name no function, but for the exceptions
listed after the files.

* `scripts/core-mode/fn/<f>.py`, for a source function `f` that needs rules of its own (its
  specializations and loops, `fnrules.src`; a function the generic rules cover has none), merged by
  `scripts/core-mode/fnrules.py`: its inference features (`FEATURES`), its exponent and dimension
  facts (`EXP_FACTS`, `DIM_FACTS`, `EXP_VALS`, by parameter name where a parameter is meant), its
  stream-cursor loops (`ST_LOOPS`), its contracts given by hand (`CONTRACTS`, which `sigc.py` takes
  before a kept one), its semantic contract's exemptions (`SEM_XPOST`, `SEM_XPRE`, which `sem.py`
  reads into `CFun.xpost` and `xpre`), whether its loads through its own frame runs' addresses are
  stores (`FA_STORES`: a cell its frame has written, read back through the run's address), its own
  window sizes where the shared ones of `scripts/windows.py` would make a module too large
  (`FRAME_WIN`, `CORE_WIN`, `PAIR_WIN`), and hooks for its own families (`fam`, `ghost`, `sub`,
  `exp_bound`); `OWN` lists its own hand files beside its B1 modules, its `CoreMode/Fn/<f>/`
  implied: what a change to that function alone may change by hand, the checklist of an edit to it
  and the reference of a locality review. `fnreg.py` checks every list (`own_files`): each entry
  matches a file, no file is on two lists, and each `CoreMode/Fn/<f>/` has its rule file. A file
  about a callee as its caller sees it (a budget module counting a callee by its tree's shape, a
  family carried down from a caller, a dispatch's B1 module) is on the list of the function whose
  proof it is, so an edit to the other function can still reach it.
* `LeanVM/Guest/CoreMode/Fn/<f>/Data.lean`, `Fam.lean`, `Sound.lean` (namespace `CoreMode.Own.<f>`),
  for a function with data of its own (a subset of those with rule files): lists by kind
  (`expFacts`, `dimFacts`, `expVals`, `stLoops`, `nzs`, `stCallers`, `mlLoops`, `cmLoops`,
  `glCallers`, `expCarry`, `sems`, `semFns`, `vgLoops`, `lkLoops`, `fams`, `gwFams`, `lkFams`) and each
  entry's soundness (`<kind>_ok`, of the kind's predicate in `EndExecCoreFn.lean`: `ExpOk`, `StLoopOk`, `MlLoopOk`,
  `CmLoopOk`, `SemFnOk`, `OwnOk`, `LkFnOk`, …). Beside them, the proofs `Sound.lean` uses (`Res*.lean`, the
  facts carried down from its callers `*Q.lean`, `EndExecCore*.lean`), imported by its own
  `Sound.lean` and its callers' files, never by a shared file. `scripts/core-mode/fnreg.py`
  concatenates them into the registries (`Gen/FnData.lean`, `Gen/FnFams.lean`, read through
  `CoreMode/FnReg.lean`) and their soundness (`Gen/FnSound.lean`); the shared checks
  (`CoreRes.lean`, `CoreResG.lean`'s `resFamG`, `Nzs.lean`, `Fam/SelDefs.lean`, `Fam/TermDefs.lean`)
  and theorems (`EndExecCore.lean`, `NzsOk.lean`) read only the registries.
* The function's meaning, its B1 module (`Guest/B1/…`): a template equation `Fn.body (fn% «f») = …`,
  or a proof by the `vc` tactic (`Guest/VcTactic.lean`), or one from its reference function
  (`Guest/Ref`).
* For a callee whose loops enter its callers' completeness budget, its words interface:
  `B1/Tables/VtWords.lean` (`verify_tables`) and `B1/Gkr/VbgWords.lean` (`verify_bus_gkr`), proved
  by `VtWordsC.lean`, `VerifySub/H/KidsB.lean`, instantiated at the deployed sizes in
  `Count/Fn/<f>.lean`. Its callers name only the interface.

The exceptions, each a place an edit to the function it names can reach outside that function's own
files:

* The root, `main`: the generators treat the entry point apart (`infer.py`, where only `main`'s
  preconditions may be absolute cells, the public input's; `callc.py`, `callhc.py`, `pair.py`,
  `frame_gen.py`).
* Budget modules owned by a caller that name its callees with literal sizes or offsets: `main`'s
  `Budget/MvCount.lean` (the claim list's chain loops, `da_pad_loop0`) and `Count/Instances.lean`,
  `verify_sub`'s `Count/VsBound.lean` and `Count/VsWords.lean`. Editing such a callee's cost can
  force an edit there, in its caller's files.
* The claim lists, compiled at each entry size (`B1.Digest.listFnsAll`): `scripts/core-mode/monocall.py`
  writes the checks of `child_claim_list_mono` and its callees at each size (`EndExec.MonoOk`'s fields,
  over `Fn/child_claim_list_mono/`), and `anylink.py` the links of `child_claim_list_any`, one a size
  (their origins and parameters read from the rule file, `ANY_ORIGIN`, `ANY_PARAMS`); the shared
  `CoreRes.lean`, `CoreResG.lean`, `Fam/LinkDefs.lean` and
  `EndExecCoreLink.lean` read their callers' cells `2` (the entries parameter) and `5` (the bound
  times `g`), so a change to that frame layout is an edit there.
* `Fam/CarryDefs.lean`'s `carried`: the callees whose parameters carry a fact down (`main_loop0`,
  `main_loop1`, `main_loop6`, `main_loop7`, `verify_sub`, two `log2_ceil_in_the_exponent`
  specializations, `certify_placement`, `verify_tables`, `claim_list_chain` and `claim_list_digest` at each
  entry size), by parameter position.
* The ranges the facts carried to callees split the functions into (`resgen.py`'s `DOWN_RANGES`,
  which `down.py` checks, every family in one walk of each body, and `carry.py`, `termcall.py`,
  `monocall.py` and `anylink.py` chain): each from a function named by stable name to the next, the
  heavy functions alone or in small ranges, so a renumbering keeps them; an edit that grows a range
  can push its module over the memory cap (a failed build, never soundness) until they are retuned,
  and one that removes a range's first function fails the generator.
* An inlined helper (`fs_perm`, `squeeze`, `fs_load`, …) has no core function: an edit to it is an
  edit to every function that inlines it (the last section).

## Names

A core value or top-level statement is cited by name: `val% «f» "name"`, `pos% «f» "name"`, `valf%
«f» "name"` across the specializations `f__L…`, and a slice's length `span% «f» "a" "b"` (the
statements from `a`'s to `b`'s) (`Guest/ValRef.lean`): the zkDSL variable the value is first bound
to, as `guest-core --names` lists them. `scripts/val-names/gen.py` (the `core` step) writes the
numerals of the names cited, `Guest/Data/ValNames/<f>.lean` (generated); a name the core IR no
longer has fails there, naming the proofs that cite it. `scripts/val-names/rewrite.py [--write]
FILE…` rewrites the numerals it can name for certain; `scripts/val-names/fnmap.tsv` (tracked) says
which function a file or declaration is about where its source names none.

## The families

`resFamG` (`CoreMode/CoreResG.lean`) takes a residual of one of them, each function's own listed in
its own files (`FnReg.fams`, `FnReg.gwFams`). `resFam` (`CoreMode/CoreRes.lean`), read off the
function's own code: `rc` (a value range checked against a constant on every returning path), `sel`
(a top-level selector's arms), `exp` (an exponent an entry run bounds), `addr` (addresses
dereferenced and bits' powers), `rcv` and `rcn` (range checked against another value), `under`
(beneath branch conditions), `neg`, `path` (a range check on the path down nested branches the
conditions name, `pathRc`). Beside it: `resQ` (the instance's exponent and dimension facts), `split`
(`g`-powers split from hinted bits, `splitRes`, `EndExecCoreSplit.lean`), `rcPts` (a cell at a
range-checked index among the points it can be), `rcTab` (a range-checked table read's order). Each
function's own, in `CoreMode/Fn/<f>/Fam.lean`: `column_selector`'s strided table (`csSub`), `vtStC`
and `vtPerm` (`verify_tables`, `Fn/verify_tables/EndExecCoreVt.lean`), `cpPerm`
(`certify_placement`), `vsExp` (`verify_sub`), `layQC` (`keccak_layer`), `daPadGap` and
`daVerifyGap` (`da_pad`, `da_verify`, `Fn/da_pad/EndExecCoreDa.lean`), `vkQC` (`verify_keccak`,
`Fn/verify_keccak/Sound.lean`), `glQC` (`gkr_layer`'s reads past its cursors, carried down from
`verify_bus_gkr` through its several callers, `callersM`). The ghost families, each entry's
soundness its function's (`MlLoopOk`, `CmLoopOk`, `StLoopOk`): `ml` (`child_claim_list_mono_last`'s
reads in its caller's table, `Fn/child_claim_list_mono/EndExecCoreMono.lean`), `cm` (a frame loop's
reads in its caller's table), `st` (a loop's reads past its cursor in its caller's proof stream,
`EndExecCoreSt.lean`) and `verify_tables`' exponents (`vtExp`); the claim lists' linked callers
(`EndExecCoreLink.lean`); and a linked stream's family, `lk` (`lkSub`, "Linked streams" above,
`EndExecCoreLk.lean`). Their shared mathematics on the reference is in `CoreMode/Fam/` (the
definitions `*Defs`, `RefAll.lean`'s `insts_all` carrying a fact down the honest tree from the
callers, the shared proofs `Res*`, stated over core names), and each function's own in its
`CoreMode/Fn/<f>/`.

## The regeneration

`regen-guest.sh`'s `core-mode` step writes each function's data, by pack (`scripts/core-mode/`, each
generator with `--check`, all through `scripts/genfiles.py`; the small per-pack families, `Sig`,
`GlueE`, `GlueA`, `GlueC`, `Pows`, `AlignOk`, `GenSig`, `GenDataC`, `GenDataLC`, `GenOk`, `GenPair`,
`GenCert`, the lean heap items' `GenHL/<group>/Heap*` and the bridge's `Align` and `Chk`, in one
module a group of packs, `genfiles.pack_module`, as a module costs more to start than one pack's
part checks): its own registries (`fnreg.py`: `Gen/Fn*`), the claim list's linked callees
(`anylink.py`), its signature and entry (`sigc.py`: `CoreMode/Sig/`, kept as written, `GlueE/`), its
powers of `g` and glue to its global index (`pows.py`, `glue.py`), its heap certificate and its
callees' heap signatures (`callc.py` for a body with calls, `loopcc.py` for a loop helper with
`loopc.py`'s signature translation, `heap.py` for the rest: `GenDataC/`, `GenDataLC/` (and
`GenSig/`, the signatures the callers name), and `GenOk/` with its checks; a long one of `HEAPC` in
windows `GenW/`), its lean heap items (`heaploc.py`: `GenHL/<group>/`, a long function's in
`GenHL/<pack>/<f>/`), its pairing's oracle and stores (`pair.py`: `GenPair/`, a long function's
windows `Gen/<pack>/<fn>/W*`, two to a module, and the hint bridge's alignment from them,
`AlignOk/`), its frame walk (`frame_gen.py`: `CoreMode/Pack/<pack>/Frame*`, with its powers of `g`
when it is the pack's one module, one `frame_fn%` a function, `CoreMode/FrameLit.lean`), its core
data and route checks (`core.py`: `Gen/<pack>/Core`, the route data after the checks; a pack with
many checks of long functions has its core data in `Defs` and its independent checks in windows
`CoreW<i>`, `RouteW<i>`, which build side by side), and its certificate with its facts (`certs.py`:
`GenCert/`, `Gen/Certs*`). The `bridge` step (`scripts/bridge-cert/`) writes the hint bridge's
checks per function (`Bridge/Align`, `AllocChk` with `bridge_chk%`, which states a function's
allocation, witness, computed hints' and jump cells' checks in one declaration, a window's witness,
computed hints' and jump cells' in its `WitChk` module, `JumpCells` and `PairChk` their links,
`ProgAl`; a link module's checks of the four in one module, `Bridge/Chk`, by `checks.py`); the `res`
step the callers' facts carried down: `down.py` checks every family in one walk of each body at the
generator's hints (`Res.downH`, `Fam/DownDefs.lean`, its soundness `Fam/ResDown.lean`; each search
over the sub-spine `carrywit.py` names, each list of names read through its table, `Gen/CarryTab`,
`ExpCarryTab`, `DownTab`, pinned by `tabOk`), by ranges, each from a function named by stable name
to the next (`resgen.DOWN_RANGES`, `Gen/Down{k}`, which import only definitions; a long function's
walk in windows, `resgen.DOWN_WINDOWS`, `Res.downWins`), and states each family's range theorems
(`Gen/DownOk`), which `carry.py`, `termcall.py`, `monocall.py` and `anylink.py` chain into their
aggregates. A function no check takes fails `frame_gen.py`. The generators over the whole program
run in order: `fnreg.py` and `anylink.py` first in the `core-mode` step (the registries and the
claim list's links, which the others read), then `monocall.py`, `carry.py`, `termcall.py` and
`down.py` in the `res` step, and `loopcheck.py` (the loop helpers' entries, `Gen/LoopCheck*`) in the
`count` step, after `count/gen.py` has written the callees it reads. `scripts/check-fresh` runs
these generators on a copy of the tree without the files they write, which they must write again.

## What a guest edit touches

A one-function edit changes that function's core IR, so its generated data above; a changed
signature regenerates its callers' heap certificates (data only). The bytecode offsets move for
every function laid out after it, so their generated data that cites offsets (the bundles, frame
walks, pairings, bridge checks) is regenerated too, with no hand proof involved. The hand files an
edit can touch are the edited functions' own: their B1 modules, their rule files
(`scripts/core-mode/fn/<f>.py`, `CoreMode/Fn/<f>/`), their contracts in `CoreMode/Sig/` when their
frame layout changed, a callee's words interface and its `Count/Fn/<f>.lean` when its loops change,
and their budget modules, the proofs about a function's body that count its callees (`main`'s
`Budget/{Main,MainCount,MainExact,Instrs,Closed*,Final*,Deployed*,End,L5Count,MvCount}` and
`Count/Instances`, `verify_sub`'s `Budget/VsCount` and `Count/{VsBound,VsWords,VsWB}`), all on their
rule files' `OWN` lists (above). A rule file and its function's Lean data name core values and
statements as the proofs do, never by number: `fnrules.val('f', 'name')`, `valf`, `pos` in Python
(resolved through `Data/ValNames/`, which `val-names/gen.py` also writes for the rule files'
citations) and `val%`, `valf%`, `pos%` in Lean; a table both sides hold (`EXP_FACTS`, `ST_LOOPS`,
the families' constants) is written once, in the Lean data, and read by the rule file with
`fnrules.lean_def`, so a renumbering changes neither. That covers renumbering only. A positional
name (an expansion path, `@k`, `~k`) can shift when an edit inserts a statement or a binding before
it: the citing proof then fails to elaborate or the kernel rejects it, at that site, so the cost is
a diagnostic, never soundness. An inlined helper (`fs_perm`, `squeeze`, `fs_load`, …) has no core
function of its own: its body is in every function that inlines it, and their proofs cite values on
its expansion paths (`…:helper.…`), so an edit to it is an edit to each of them and touches their
own files. The count generators (`scripts/count/`) likewise read each function's roots, words and
parts from its rule file. `regen-guest.sh`'s `changes` step lists the hand modules that read a
changed function, and `val-names/gen.py` the proofs citing a name it no longer has.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Mode LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B2C (idxOf entryOf fn_of_idx)
open LeanVM.Guest.Bridge (FnAl)
open LeanVM.Guest.Res (allV allV_get)
open LeanVM.Prover.Exec

@[expose] public section

/-! ## Residuals: listed parameters' nonzero values -/

/-- A residual a core-route certificate may carry at function `j`: a listed parameter's nonzero
value (`Res.nzB`), or a name. -/
noncomputable def nzOnlyB (nzs : List (FnId × V)) (j : ℕ) : Mode.Res → Bool
  | .nz o => Res.nzB nzs j o
  | .name _ => true
  | _ => false

/-- **A certificate's residuals are listed parameters' nonzero values**: it has none, or each is,
at its function's index `j`. -/
def NzOnly (nzs : List (FnId × V)) (K : Mode.Cert) : Prop :=
  K.F.res = .nil ∨ ∃ j, j < nFns ∧ (fnOf j).entryPc = K.F.entry ∧ allV (fun l ↦ l.all (nzOnlyB nzs j)) K.F.res = true

theorem nzOnly_nil {nzs : List (FnId × V)} {K : Mode.Cert} (h : K.F.res = .nil) : NzOnly nzs K := .inl h

theorem nzOnly_of {nzs : List (FnId × V)} {K : Mode.Cert} {j : ℕ}
    (h : (decide (j < nFns) && (fnOf j).entryPc == K.F.entry && allV (fun l ↦ l.all (nzOnlyB nzs j)) K.F.res) = true) :
    NzOnly nzs K := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact .inr ⟨j, h.1.1, h.1.2, h.2⟩

/-- **The residuals at the honest frames** of certificates whose residuals are listed parameters'
nonzero values. -/
theorem resTop_nzOnly {Ks : List Mode.Cert} {nzs : List (FnId × V)} {A : FnId → FnAl}
    (hok : ∀ K ∈ Ks, NzOnly nzs K) (hnz : ∀ p ∈ nzs, NzVal p.1 p.2) : ResTop Ks A := by
  intro r hr K hK i hi e j t x hx hin
  rcases hok K hK with h0 | ⟨j0, hj0, hent, hall⟩
  · rw [h0] at hx
    simp [Exec.Trie.get] at hx
  obtain rfl : j = j0 := by
    obtain ⟨_, -, -, -, -, -, -, -, -, hj⟩ := fn_of_idx t.idx
    refine fnOf_entry_inj hj hj0 ?_
    have := t.entry
    simp only [entryOf, t.idx] at this
    rw [this, hent]
  cases hg : K.F.res.get i with
  | none => rw [hg] at hx; cases hx
  | some l =>
    rw [hg, Option.getD_some] at hx
    have hf := List.all_eq_true.mp (allV_get hall hg) x hx
    cases x with
    | nz o => exact nzPar_top t hr hnz hf
    | name o => exact rres_name
    | lt a b => simp [nzOnlyB] at hf
    | sub a bs => simp [nzOnlyB] at hf

/-- An entry of a trie is its value at that key. -/
theorem trie_get_of_mem_entries {α : Type} :
    ∀ {t : Exec.Trie α} {n : ℕ} {a : α}, (n, a) ∈ t.entries → t.get n = some a
  | .nil, _, _, h => by simp [Exec.Trie.entries] at h
  | .node v l r, n, a, h => by
    rw [Exec.Trie.get_node]
    simp only [Exec.Trie.entries, List.mem_append, List.mem_map] at h
    rcases h with (h | ⟨⟨m, b⟩, hm, he⟩) | ⟨⟨m, b⟩, hm, he⟩
    · cases v with
      | none => simp at h
      | some w =>
        simp only [Option.toList_some, Option.map_some, List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have h0 : 2 * m + 1 ≠ 0 := by omega
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      simp only [h0, h1, ↓reduceIte, show (2 * m + 1) / 2 = m by omega]
      exact trie_get_of_mem_entries hm
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have h0 : 2 * m + 2 ≠ 0 := by omega
      have h1 : ¬ (2 * m + 2) % 2 = 1 := by omega
      simp only [h0, h1, ↓reduceIte, show (2 * m + 2) / 2 - 1 = m by omega]
      exact trie_get_of_mem_entries hm

theorem foldl_sigTrie_get : ∀ {l : List Sig} {t : Exec.Trie Sig} {n : ℕ} {a : Sig},
    (l.foldl (fun t G ↦ t.set G CoreMode.sigDepth G.pc) t).get n = some a → (a ∈ l ∧ n = a.pc) ∨ t.get n = some a
  | [], _, _, _, h => Or.inr h
  | G :: l, t, n, a, h => by
    rcases foldl_sigTrie_get (l := l) h with ⟨hm, hn⟩ | h'
    · exact Or.inl ⟨List.mem_cons_of_mem _ hm, hn⟩
    · rcases Exec.Trie.get_set h' with ⟨rfl, rfl⟩ | h''
      · exact Or.inl ⟨List.mem_cons_self, rfl⟩
      · exact Or.inr h''

/-- **A signature trie's entries are its list's signatures, each at its entry.** -/
theorem sigTrie_entries {l : List Sig} {p : ℕ × Sig} (h : p ∈ (CoreMode.sigTrie l).entries) :
    p.2 ∈ l ∧ p.1 = p.2.pc := by
  rcases foldl_sigTrie_get (trie_get_of_mem_entries h) with h' | h'
  · exact h'
  · simp at h'

/-- `SigsIn` from the environment's list of callee signatures (`CoreMode.envOf l`), in any order. -/
theorem sigsIn_of_list {Kc : List Mode.Cert} {K : Mode.Cert} {l : List Sig}
    (h : K.E.sigs = CoreMode.sigTrie l) (h' : ∀ G ∈ l, SigIn Kc (G.pc, G)) : SigsIn Kc K := by
  intro p hp
  rw [h] at hp
  obtain ⟨hm, he⟩ := sigTrie_entries hp
  obtain ⟨n, G⟩ := p
  simp only at hm he
  subst he
  exact h' G hm

/-- **What the core route's data gives of its certificates `Kc`**, at its core data `T`, the
residuals' listed parameters `nzs` and `main`'s `Km`. -/
structure CoreFacts (tab : List CoreMode.HcEnt) (Kc : List Mode.Cert) (T : List CoreMode.CFun) (nzs : List (FnId × V))
    (Km : Mode.Cert) : Prop where
  table : ∀ Cf ∈ T, CoreMode.CfOk Cf
  st : ∀ K ∈ Kc, CertSt K
  spec : ∀ K ∈ Kc, FnSpec tab guestE0 T K
  fn : ∀ K ∈ Kc, FnLink K
  sigs : ∀ K ∈ Kc, SigsIn Kc K
  term : ∀ K ∈ Kc, TermOk K
  res : ∀ K ∈ Kc, NzOnly nzs K
  nzs : ∀ p ∈ nzs, NzVal p.1 p.2
  nodup : nodupB (Kc.map (·.F.entry)) 0 = true
  main : Km ∈ Kc
  mainF : Km.F.main = true
  mainR : Km.code.all (fun i ↦ !isRet i) = true
  mainT : Km.F.sig.term = []
  mainC : CoreMode.hcNone tab Km.F.entry = true
  mainS : ∀ Cf ∈ T, Cf.frame.entry = Km.F.entry → Cf.sm Cf.fn.id = none

/-- **The certificates closed**, with their residuals and termination facts and no entry `__jump_tables`'s. -/
theorem assemble {tab : List CoreMode.HcEnt} {Kc : List Mode.Cert} {T : List CoreMode.CFun} {nzs : List (FnId × V)}
    {Km : Mode.Cert} {A : FnId → FnAl} (hc : CoreFacts tab Kc T nzs Km) :
    ModeCerts Kc Km guestE0 ∧ (∀ K ∈ Kc, K.F.entry ≠ 0) ∧ ResTop Kc A ∧ TermNode Kc :=
  ⟨modeCerts_of hc.table hc.st hc.spec hc.fn hc.sigs hc.nodup hc.main hc.mainF hc.mainR hc.mainT hc.mainC hc.mainS,
    entry_ne_zero hc.st, resTop_nzOnly hc.res hc.nzs, termNode_of hc.term⟩


/-! ## The core route's certificates with their facts -/

/-- **A routed function's certificate `K` with its core data `cf`** and the facts `CoreFacts` takes of
each: its core data the deployed guest's, its static facts, its entry, mode signature and `main` flag the core data's,
its frame interface the core route's at `cf` (agreeing with the table `tab`), its code, its termination facts and its
residuals. -/
structure CertE (tab : List CoreMode.HcEnt) (nzs : List (FnId × V)) where
  K : Mode.Cert
  cf : CoreMode.CFun
  ok : CoreMode.CfOk cf
  st : CertSt K
  entry : cf.frame.entry = K.F.entry
  fsig : cf.frame.sig = K.F.sig
  fmain : K.F.main = cf.X.main
  spec : FnSpecC K cf
  ct : CoreMode.ctB tab K cf = true
  fn : FnLink K
  term : TermOk K
  nz : NzOnly nzs K

/-- A fact of each certificate of a list of lists of `CertE`s, list by list. -/
theorem CertE.fa {tab : List CoreMode.HcEnt} {nzs : List (FnId × V)} {P : Mode.Cert → Prop}
    {ls : List (List (CertE tab nzs))} (h : ∀ l ∈ ls, ∀ e ∈ l, P e.K) : ∀ K ∈ ls.flatten.map (·.K), P K := by
  intro K hK
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hK
  obtain ⟨l, hl, he⟩ := List.mem_flatten.1 he
  exact h l hl e he

/-- A certificate of one of the lists is among the certificates. -/
theorem CertE.mem {tab : List CoreMode.HcEnt} {nzs : List (FnId × V)} {ls : List (List (CertE tab nzs))}
    {l : List (CertE tab nzs)} (e : CertE tab nzs) (hl : l ∈ ls) (he : e ∈ l) : e.K ∈ ls.flatten.map (·.K) :=
  List.mem_map_of_mem (List.mem_flatten.2 ⟨l, hl, he⟩)

/-- **What the core route's data gives of its certificates** `ls`, list by list: their facts, with
their callees' signatures, no entry twice and `main` among them. -/
theorem CoreFacts.of {tab : List CoreMode.HcEnt} {nzs : List (FnId × V)} {Km : Mode.Cert}
    (ls : List (List (CertE tab nzs)))
    (sigs : ∀ K ∈ ls.flatten.map (·.K), SigsIn (ls.flatten.map (·.K)) K)
    (nzs_ok : ∀ p ∈ nzs, NzVal p.1 p.2) (nodup : nodupB ((ls.flatten.map (·.K)).map (·.F.entry)) 0 = true)
    (main : Km ∈ ls.flatten.map (·.K)) (mainF : Km.F.main = true) (mainR : Km.code.all (fun i ↦ !isRet i) = true)
    (mainT : Km.F.sig.term = []) (mainC : CoreMode.hcNone tab Km.F.entry = true) :
    CoreFacts tab (ls.flatten.map (·.K)) (ls.flatten.map (·.cf)) nzs Km := by
  have fa {P : Mode.Cert → Prop} (h : ∀ e : CertE tab nzs, P e.K) : ∀ K ∈ ls.flatten.map (·.K), P K := by
    intro K hK
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hK
    exact h e
  have hK : ∀ e ∈ ls.flatten, e.K ∈ ls.flatten.map (·.K) := fun e he ↦ List.mem_map_of_mem he
  have huniq := uniq_of_nodupB nodup
  -- no two core data at one entry
  have hnd : ((ls.flatten.map (·.cf)).map (·.frame.entry)).Nodup := by
    have : (ls.flatten.map (·.cf)).map (·.frame.entry) = (ls.flatten.map (·.K)).map (·.F.entry) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun e _ ↦ e.entry
    rw [this]
    exact (nodupB_sound nodup).1
  -- the certificate with a given entry
  have hat : ∀ e ∈ ls.flatten, ∀ e' ∈ ls.flatten, e'.K.F.entry = e.K.F.entry → e'.K = e.K := fun e he e' he' h ↦
    huniq _ (hK e' he') _ (hK e he) h
  refine ⟨?_, fa (·.st), ?_, fa (·.fn), sigs, fa (·.term), fa (·.nz), nzs_ok, nodup, main, mainF, mainR, mainT, mainC,
    ?_⟩
  · intro Cf hCf
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hCf
    exact e.ok
  · intro K hK'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hK'
    refine fnSpec_core (List.mem_map_of_mem he) e.entry e.spec e.ct ⟨?_, e.fsig, ?_, fun t G f hG hf ↦ ?_⟩
    · rw [← e.entry]
      exact CoreMode.find_entry hnd (List.mem_map_of_mem he)
    · obtain ⟨-, -, -, h1, h2, -⟩ := staticB_spec e.st.b
      exact ⟨h1, h2⟩
    · -- the callee: the certificate at `t`, its core data, its function
      obtain ⟨K', hK'', ht, hG', -⟩ := sigs e.K hK' (t, G) (Exec.Trie.mem_entries hG)
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hK''
      simp only at ht hG'
      obtain ⟨j, -, -, -, -, hx, -, hsm, -⟩ := e.ok
      obtain ⟨j', hj', hent', hfn', -, -, -, hsm', -⟩ := e'.ok
      rw [← hx] at hf
      obtain ⟨-, c, hc, hct, hcg⟩ := CoreMode.ctxOf_callee hf
      have hjc : j' = c := fnOf_entry_inj hj' hc (by rw [hent', e'.entry, ht, hct])
      refine ⟨e'.cf, ?_, e'.fsig.trans hG', by rw [← hfn', hjc, hcg], by rw [hsm, hsm']⟩
      rw [← ht, ← e'.entry]
      exact CoreMode.find_entry hnd (List.mem_map_of_mem he')
  · -- `main` has no semantic contract
    intro Cf hCf hent
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hCf
    obtain ⟨eM, heM, rfl⟩ := List.mem_map.1 main
    have := hat eM heM e he (e.entry.symm.trans hent)
    exact e.ok.semMain (by rw [← e.fmain, this]; exact mainF)

end

end LeanVM.Guest.EndExec
