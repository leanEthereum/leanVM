/-
  LeanVM.Guest.KernelLit

  `kernel_lit`: a value the kernel computes once, written into a definition, and the kernel's
  check that it is the value of the term it was computed from; `kernel_rfl`: an equation by `rfl`
  that only the kernel checks.
-/

module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Basic
public import Lean.Expr

/-!
# Values computed once by the kernel

The kernel shares no evaluation between declarations: two `decide +kernel` checks that start from
the same costly term evaluate it twice. `kernel_lit x : T := e` evaluates `e` once and adds

* `def x : T := v`, `v` the kernel's normal form of `e`: constructors and literals only;
* `theorem x_eq : e = x`, by `rfl`,

and the kernel checks both, the theorem by evaluating `e` and comparing it with `v`. A check that
starts from `x` (rewritten by `x_eq`) reads `v` instead of evaluating `e`.

The normal form is found here, outside the kernel's checks, by the kernel's weak head normal form
(`Kernel.whnf`) on the fields of each constructor in turn, each subterm once. Nothing here is
trusted: a wrong `v` fails the kernel's check of `x_eq`.
-/

/-!
# Kernel-checked certificates: how they are built, and what they cost

The guest's proofs rest on per-function facts that the kernel checks by evaluation. This section is
the maintainer's guide to how such a check is built (any family: the verified emitter's checks,
heap, pairing, frame walk, bridge, counts, memory), what makes the kernel fast or slow on it, and
how to measure a change. The families' own module docs say what each checks; `Guest/Emit/Emit.lean`
describes the emitter and `Guest/CoreMode/Assemble.lean` says how the core route assembles the rest.

## The pattern

Every family has the same five parts.

1. **A checker**: a `Bool` function of plain data (`HLoc.okBody`, `Emit.emitOkK2C`,
   `Emit.emitOkK2CLS`, `CoreMode.pairOk`, `CoreMode.frameOk`, `Bridge.allocChk`, …), in a data-free
   module that no program's data reaches (`GenericFirewall.lean`, `ViewFirewall.lean`,
   `B2C/CertFirewall.lean` fail the build otherwise). It is written for the kernel, not for the
   interpreter (below).
2. **Its soundness, proved once**: `check data = true → P data` for any data (`okBody_spec`,
   `cplOk_of_emitOkK2C`, `shareOk_of_emitOkK2CLS`, `heapOkC_spec`, `aligned_of_pairOk`,
   `CheckSound`'s `atomOk_sound`). Nothing about a particular function is proved by hand.
3. **A generator** that writes each function's data and one theorem per piece, `theorem … : check
   data = true := by decide +kernel`: `lake exe guest-cert` (the links and the windows' obligations
   `Checked/*`) and the `scripts/emit/packs.py` it runs (the emitter's checks `Pack/*/Emit*`),
   `scripts/core-mode/` (the heap's lean items `heaploc.py`, `GenHL/<pack>/`; the heap checks with
   calls `callc.py`, `GenDataC/`; the pairings `pair.py`; the frame walks `frame_gen.py`; the route
   data `core.py`; the certificates `certs.py`), `scripts/bridge-cert/` (the hint bridge),
   `scripts/count/` (the completeness budget), `lake exe guest-memory` (the memory checks). The
   generator only proposes: a wrong datum fails the kernel's check, never soundness. A piece is what
   one module can hold under the memory cap: a function's body cut into windows or slices from named
   states, each its own theorem, chained by a lemma of the family (`Wins`, `pairOk_of_chainS`,
   `chainFS_wins`, `Emit.emitOkK2CLS_of_winsRCS`).
4. **Glue**, generated too, that turns the pieces into the family's statement about function `j` of
   the whole program, through a view of its callees (`Emit/Glue/*`, `CoreMode/GenCert/*`,
   `CoreFacts.of`).
5. **An interface**, the only thing the proofs read, so that a family's checker can change without
   touching its consumers:
   * `HeapCSpec` (`CoreMode/HeapCSpec.lean`): the heap check of a function with calls and loops,
     given by the lean items (`okBody_spec`, `okLoop_spec`, `okSplit_spec`, `okSel_spec`) or by
     `heapOkC` (`heapOkC_spec`);
   * `CplOk j` (`B2C/CplOk.lean`): function `j` runs from entry to return within its counts, returns
     only at its end, its call sites apart; `B2C/CplAll.lean`'s `cplOk_all` is where the emitter's
     completeness check enters;
   * `ShareOk j` (`B2C/ShareOk.lean`): one word per cell on every returning path, the values' cells
     and lists;
   * `RunSound j` (`Emit/Spec.lean`): what a function's passing emitter check gives its soundness
     proof, and `StaticOk` (`CheckStatic.lean`): every window of a function passes its static
     checks;
   * `FrameSpec` (`CoreMode/Spec.lean`), which `frameSpec_core` and `frameSpec_loopC` give from a
     function's `CoreOk` (its heap check's `HeapCSpec`, `pairOk`, `frameOk`, `ownOk`, `retVOk`,
     `shapeOk`, `jumpCallOk`, `jtdOk`).

A new family follows the same order: the checker and its soundness first, in a data-free module;
then the interface its consumers need; then the generator and the glue.

### Reading by position

The heap's lean items read a function's statements by position rather than walking the code:
`Local/Pos.lean` numbers the body's statements in pre-order (a statement's subtree is an interval of
positions), and `Local/Fold.lean`'s `foldL` walks positions in pre-order with a state.

`Packed/Lanes.lean` holds a vector of `n` lanes of `w` bits in one `ℕ` and checks it against a list
in one pass of big-number operations (`lanesEq`), its meaning lane by lane proved once
(`lanesEq_getD`): the heap's tables (`HeapLoc.lean`'s `LT`) and the cells of a function's frame
reads (`CellLanes.lean`) are such vectors.

## How the kernel evaluates

`decide +kernel` leaves the whole check to the kernel, which reduces the checker's `Bool` to `true`
when it adds the theorem. Its evaluator is not compiled code:

* **Substitution, no sharing.** It beta-reduces by substitution and shares no evaluation between the
  copies of a term, nor between declarations: two theorems that start from the same costly term
  evaluate it twice. A value read many times is evaluated first and handed on as a value
  (`Exec.natSeq`, `seqN`, the `seq` of `ExecCore.lean`, `Bridge.AlignCtx.seq`), and a common part of
  several checks is computed once into a literal (`kernel_lit`, `KernelLit.lean`; `KernelRfl.lean`;
  a heap certificate's tries, `HLoc.gOfL`).
* **Caches.** It caches `whnf` and definitional-equality results, keyed by the term's hash, so a
  term met again costs a lookup.
* **Literals.** On literals it computes `Nat.succ`, `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`,
  `Nat.mod`, `Nat.gcd`, `Nat.beq`, `Nat.ble`, `Nat.land`, `Nat.lor`, `Nat.xor`, the shifts and
  `Nat.pow` natively (GMP), in one step whatever their size (`Nat.blt` unfolds to `Nat.ble` first),
  up to the numeral cap (`LEAN_NAT_MAX_SIZE`, 128 MB: `Nat.pow` is refused when the base's size
  times the exponent passes it, so `2 ^ k` stops at `k = 2^24`).
* **Recursors.** A `List.rec`, `Nat.rec` or `Stmt.rec` applied to a constructor takes one iota step.
  A definition by structural recursion goes through its `brecOn` encoding and its `match`, several
  steps more per element (`B2C/KernelList.lean`).

## Rules

Each rule below holds on this toolchain: checked against the kernel's source, by a small test
(Measuring, below), or by the change that adopted it in the repository.

### Numbers

* **Write raw `Nat.*` on literals.** `a + b`, `a < b`, `decide (a ≤ b)` and `x % 7` go through
  `HAdd.hAdd`, `instHAdd`, `instAddNat` and the `Decidable` instances, unfolded at every evaluation
  before the native operation fires; `Nat.add a b`, `Nat.blt a b`, `Nat.ble`, `Nat.beq`, `Nat.mod`
  fire at once. The same holds for a `match` on a literal (`| m + 1 =>`), which the kernel reduces
  through the matcher, `Nat.casesOn` and an unevaluated `m + 1`: force a number with `seqN` (by the
  recursor) and use the value.
* **Hand on a successor as `Nat.succ m`, and step a key with `Nat.beq`, `Nat.mod`, `Nat.div`,
  `Nat.sub`.** On a literal `n`, `Nat.rec` gives its minor premise the literal below `n`: a forcing
  helper (`Exec.natSeq`, `Local.seqN`) passes `Nat.succ m`, which the kernel computes at once, where
  `m + 1` is a term that every use unfolds through the instances of `+`. A position the fold steps
  on is `Nat.succ p` likewise (`Local.leafF`). A trie steps its key by the raw operations
  (`Trie.get`, `Trie.set`), never by `==`, `%`, `/` and `-`, which go through `BEq`, `DecidableEq`
  and the instances first.
* **Keep the varying field in the low 64 bits.** The kernel hashes a `Nat` literal by its low 64
  bits (`Literal.hash` is `UInt64.ofNat`). Numbers that differ only above bit 63 (records whose low
  field is constant) share a hash and collide in the caches. Put the field that varies (a cell, a
  position, a counter) at bit 0: the heap items keep their cell in the low bits (`HeapLoc.lean`'s
  item layout). Do not case a number of more than 63 bits (`natSeq` on a record): bind it with `let`
  to the term that names it and read its fields in place.
* **Bound a lemma by `2 ^ κ` for a variable `κ`.** A lemma whose binder `k < 2 ^ e` was elaborated
  with Mathlib's `Monoid.npow`, applied where the goal has core's `instPowNat`, makes the kernel
  unify the two through `Nat.pow` literal reduction, which reduces `e` to normal form: if `e` is
  computed from data (an image's size), that builds the data. Bound the lemma by a variable (`k < 2
  ^ κ`) and let the caller rewrite.
* **Read a big number in place, or chunk it.** A shift or remainder of a big number copies it, and
  the kernel keeps every intermediate number of a declaration in its caches, so reading a long
  vector lane by lane is quadratic in time and memory. Keep leaves of a few kilobits (`HLoc.chunk`),
  and check a whole vector against its list in one pass rather than lane by lane (`Packed.lanesEq`).

### Walks and state

* **An unevaluated accumulator is evaluated where it is read, as deep as it is nested.** `List.rec …
  (fun x _ ih a => ih (f a x))` passes `f a x` unevaluated: after `n` elements the accumulator is a
  term nested `n` deep. Compared once with a literal at the walk's end, the kernel evaluates it
  once, recursing `n` deep (compared with another term, it unfolds both): the completeness
  companion's `ok`, `cnt` and `nm` stay unevaluated over a function's or a window's walk and are
  compared with the generator's literals (`Emit/WinC.lean`). The depth is bounded by `maxRecDepth`:
  at its default the kernel fails with `deep recursion detected` past about two thousand nested
  `Nat.add`s or `&&`s; the emitter's modules (`packs.py`, `win.py`) set it to `100000`, which a fold
  over a hundred thousand elements passes. Likewise a `Bool` fold whose recursive result comes first
  (`ih && test x`). Past the bound, keep the recursive call in tail position (`test x && ih`, `cond
  (test x) ih false`, as `HLoc.items`), force the accumulator at each step (`seqN (f a x) ih`), or
  cut the walk into slices of at most `2048` elements, each its own theorem (`Compiled.chunkSize`,
  the generators' windows).
* **A step that reduces to the recursive result goes through a constant.** The kernel's head
  reduction follows a recursor's minor premise into the next iota step by a nested call, so a walk
  whose step is `Bool.rec false ih (test x)` or `bif test x then ih else …` nests one call per
  element and fails with `deep recursion detected` on a long list. Return the step through a
  constant (`CoreMode.FK.andK`, `FK.advStep`): head reduction stops at it and the kernel's outer
  loop unfolds it, one element at a time.
* **Force a counter by the recursor, not by `Nat.succ`.** A counter handed on as `Nat.succ v` is
  already in weak head normal form, so nothing evaluates it: after `n` steps it is a chain `n` deep,
  and the kernel compares such chains term by term in its caches, quadratic in the walk. Pass it
  through `Nat.rec` on `Nat.succ v` (the emitter's `nseqK`), whose minor premise receives the
  literal predecessor. A count that a walk decrements at each step and hands on as a term
  (`Nat.sub n 1`) is such a chain too, and on a long walk the kernel's cost per step grows with its
  depth: force it every few thousand steps at least (`Emit.chunksOk` forces its count at each
  chunk).
* **Take a state or a carried tuple apart by `casesOn`.** A field built as a projection of the
  previous state (`{ st with n := st.n + 1 }`) grows a chain that the kernel reduces again at each
  read; likewise a pending record read as `q.1`, `q.2.1` (`CodeK.lean`'s `pendJ`) passes projection
  terms into the check. Destructure it (`casesOn`, `Prod.casesOn`, the setters of `HeapLoc.lean`'s
  `Cn`) and rebuild the state from forced fields.
* **Evaluate a shared check's arguments first.** The caches key a term, not its value: an argument
  handed on unevaluated (`s.args.length` of each call site) is a different term at each use, so a
  check every use shares is evaluated again each time. Force such arguments (`natSeq`) so equal
  values meet one cached result (`dspPc`, `jumpCallOk`).
* **Substitution is the cost.** Each forced value (`natSeq … fun v => body`) substitutes into the
  rest of its body: a long chain of forced values over a large body costs the body once per value.
  Give the part after the forced values a definition of its own, called with them (`HLoc.witRuns`).
* **Look up where the result is read.** A per-offset lookup whose result only some instructions read
  is done after the dispatch on the instruction, not before it (`tgtGo` reads the frame walk's
  tables at the jumps only); a search over a whole table at every element is a trie built once per
  check (`codeOkK`'s `tgtT`).
* **Test the cheap fields first.** A disjunction the kernel evaluates left to right walks the body
  for a first disjunct that a field of the certificate would have settled (`faNeedK`, `armExpB`
  before the spine's scan in `open_stacked`'s family); state the fast order as its own definition
  and an equation.
* **Emit only what a check reads.** A generator that states a row or an item nothing cites pays its
  check and its walk anyway: the heap items' environment rows are kept only where an item cites them
  (`heaploc.py`, `Gen.kept`).

### Branching and dispatch

* **Branch with the recursor.** `bif c then t else e` is `cond c t e`, which the kernel unfolds
  through `cond`, its matcher, `Bool.casesOn` and a thunk at every evaluation before `Bool.rec`
  fires. `Option.getD`, `Option.isSome`, `a == b` on numbers and `if a < b then` cost as much or
  more, through their matchers and `Decidable` instances. Write `Bool.rec`, `Option.rec`, `Nat.beq`
  and `Nat.ble` in a checker's hot functions (`HLoc`'s `kif`, a macro for `Bool.rec` that the proofs
  read by `simp`, which reduces it at a constructor, or by `kif_eq`). `&&` and `||` cost less (one
  unfolding each) and can stay.
* **Dispatch once.** A `match` on an inductive type costs in proportion to its number of
  constructors at every evaluation, a wildcard arm included (it is compiled to every constructor).
  Dispatch on a statement once per position and hand the case's data on (`HLoc.stepWith`); store a
  kind as a number field and test it with `Nat.beq` (`HLoc.item`'s `kind`). A dispatch on a number
  is a chain of closed cases applied to the fields after it (`HLoc.defSel`): a chain of cases
  applied in place substitutes every field into every case at each use. A set of kinds tested at
  every item is one bit of a constant (`Nat.land (Nat.shiftRight m k) 1`, `HLoc.guardOkK`).
* **Recursors in hot loops.** Write a checker's per-element functions with the recursor (`allK`,
  `anyK`, `foldlK`, `ListK.lean`; `mapR`, `B2C/KernelList.lean`; `bindO` for `Option`), and state
  their structural form by an equation lemma for the proofs. A search tree is read by its recursor
  too: a structural `find` with `if` on `Nat.beq` or `Nat.blt` goes through `brecOn`, the matcher
  and the `Decidable` instances at every node, where `NTree.rec` with `Bool.rec` on the raw tests
  does not (`NTree.find`).

### Lookups and lists

* **A trie for many lookups, a cursor for a walk in order.** A lookup in a list costs a step per
  entry before it; a trie costs a step per bit of the key, and building one from a list costs that
  per entry, once per declaration. A trie pays off after a few lookups into a long list
  (`Check.getF`, `trieFrom`, `CellLanes.lean`); a walk that reads entries in key order streams the
  list instead (`prodsOk`'s cursors), and a table read in every module is written as a trie literal
  by the generator.
* **Carry a cursor, not an index.** A walk that reads `gs[i]?` at its `i`-th step walks `gs` from
  its head each time, quadratic in its length (`allAnyPos`, a callee's guarantees against its mode
  signature's); hand the next step the tail.
* **Read the n-th entry through a drop by the count.** `getR l n` as the head of `dropC l n`
  (`Nat.rec` on the count, a tail a step) makes the term at `n + 1` the tail of the term at `n`, so
  the kernel's cache evaluates each prefix once for all the indices a check reads (a window's
  pending arms of one `match`); a walk that counts down inside the list (`List.rec` then `Nat.rec`)
  shares nothing between indices.
* **A set read at every step is bits from a list, not a trie built in the check.** Building `offsT
  l` stores each key down a path of the trie, far more work than the `Nat.lor` that adds it to a
  number; a walk that tests membership at every offset reads the list's bits (`FK.frameOkK` the
  pairing's stores and oracle, through `offs_list%`), and a lemma relates the two (`FK.has_offsT`).
* **Search a body's atoms by key.** A check that searches a body for the atom defining a value
  (`atoms.any (isLoadAt x …)`, `mulOf atoms x`) passes over the body per search; reading the bucket
  of `x` in an index of the atoms by the value each defines costs a few steps
  (`B1/Digest/AtomIdx.lean`: `atomIdx`, its buckets equal to the filtered body, `cands_eq`, so the
  kernel's forms equal the checks). Building the index costs a pass over the body per declaration:
  where several checks read one body, write it as a literal (`atom_idx%`) stated equal to `atomIdx`
  once by `kernel_rfl`.
* **Write a context several checks read out once.** A context each check builds from the certificate
  (an alignment context's tries of cells) costs its construction per check. The generator writes it
  as one literal (`Fn.«k».alignLit`, `data%`), stated equal to the built one once (`alignLit_eq`,
  `kernel_rfl`), and each check reads the literal (`Bridge/Align/`, `Bridge.fnChkJcL`); with a
  single reader the equation costs what the literal saves.
* **Join pieces with `List.flatten`.** `c0 ++ c1 ++ …` nests to the left, so reaching an entry of
  `ck` walks every earlier chunk's `++`; `List.flatten [c0, c1, …]` reaches it past whole chunks.
* **Walk a join by the recursor.** `List.flatten` and `++` reduce through their structural
  encodings, several times the steps of the same join by `List.rec` (`Core.flatR`, `Core.appR`), and
  a walk of a list by structural recursion (`Exec.listSeq`) costs several times one by `List.rec`: a
  list a check walks whole, such as a certificate's cells (`Check.Cert.locs`) or a function's code
  (`CompiledFunction.code`), is cheaper joined by `flatR`.

### Checks over the statement's definitions

* **Compare lists, not arrays.** The kernel decides `DecidableEq (Array α)` more slowly than
  `DecidableEq (List α)`; a permutation or an equality of messages held as arrays is decided on
  their `toList`s (`perm_as_lists` in the arithmetization tests, by `List.map_perm_map_iff`). A
  decision that fails early can stay on arrays.
* **Build a Clean component's expressions once.** The kernel builds a component's rows of
  expressions through Clean's vectors (`varFromOffset`, `componentsFromElements`, `Vector.take`,
  `drop`, `mapRange`), which costs much per field read; every decision about its constraints or
  messages pays it again. Decide all of them in one declaration and read the facts off it
  (`LeanIsa.opcodeOk`).
* **An equation that holds by evaluation over symbolic values is `kernel_rfl`.** Where both sides
  reduce to one term with free variables in it (the state a fold of array writes builds over
  symbolic lanes, `KeccakCells.lean`'s `stateOfCells_laneCells`), `kernel_rfl` (`KernelRfl.lean`)
  closes it by `rfl` checked by the kernel alone: `decide` does not apply, the elaborator's `rfl`
  unfolds the fields' instances until it runs out of heartbeats, and `simp` evaluates the term
  position by position.
* **Decide a walk on its kernel copy.** `kernel_copy` (`KernelCopy.lean`) copies a check's
  definitions with what the kernel would unfold on the way to a recursor already unfolded (matchers,
  `casesOn`s, `cond`, `&&`, `||`, projection functions, `ℕ` numerals) and every beta-redex reduced,
  each copy equal to its original by its own equation: a check rewrites to the copy and decides that
  (`emitOkK2CLS.kc_eq`, `FK.frameWinK.kc_eq`). A redex left in a definition is reduced again at each
  evaluation, its body instantiated; and an `rfl` between a copy and its original unfolds every copy
  below it, where each copy's equation from those it uses is checked locally. `kernel_copy verbatim`
  copies the values with the `replace` replacements alone (`++`, `List.map`, `List.range`, `if` and
  `g ^ e` by their forms on the recursors and on words, `ListK`, `B2C.mapR`, `FormsK`), so that each
  equation compares two terms that differ only there: B1's templates, one copy module a family
  (`Sig/XmssSegK`, `Whir/TemplatesK`, `Bits/QueryWindowsK`, `Opening/TemplatesK`), so that a
  template's edit reruns only its family's checks. Two copy modules that may be imported together
  never copy the same definition (both would declare `d.kc`): one copies it and the other `keep`s it
  (`Opening/TemplatesK` keeps `qFold`, `qMark` and `qWins`). `kernel_rfl x : body = T … on_copies`
  checks a body against its template's copy, the statement naming the template.
* **Rewrite to the fast form first.** A definition with a proved `@[csimp]` form is decided faster
  on that form: `rw [keccakF_eq_keccakFScalar]` before deciding Keccak-f[1600] of a test state.
  `K`'s product is a 64-step carry-less loop (`K.clmul`), costly next to a list step; a power `g ^
  i` is `i` of them. A decision that multiplies in `K` multiplies the words as numbers instead:
  `mulN` (`Common/Generator/MulN.lean`), the same loop on the kernel's native operations, with
  `ofBits_mulN` and `K.mul_eq_ofBits_mulN` to rewrite a product to it.

### Elaboration and the build

* **Generated data is `noncomputable def`, one by one.** A plain `def` inside a `noncomputable
  section` is still compiled (the section only marks what fails to compile), and compiling large
  literals costs more than checking them. Declare each generated literal `noncomputable def`, except
  the decoder's site cells (`Guest/Sites/Cells.lean`), which the compiled decoder program reads.
* **Large literals through `data%` and `nat_hex%`.** The elaborator reads a numeral in time
  quadratic in its length and elaborates a list of constructors operand by operand, and Lean's term
  parser reads constructor text slowly (it tries every imported notation at each token): write
  numbers as `nat_hex% "…"` (`Packed/NatLit.lean`) and other literals as `data% t` (`DataLit.lean`),
  by `scripts/packed.py`. `data% t` takes `t`'s text as one token, read by its own reader and built
  into the term; the text runs to the end of its brackets, or at its outer level to a `,`, a closing
  bracket or a line indented no further than its first. Both are decoded by native libraries that
  Lake builds (`precompileModules`) and loads for `lake build` and `lake lean`; `lake env lean` does
  not load them and runs the decoders interpreted, so time a module with `lake lean`
  (`tools/profile.py` does).
* **Literal indices are bounded by `decide`.** `xs[i]` proves `i < size` by `get_elem_tactic`, whose
  core extensions for ranges rewrite every hypothesis of the context before `omega`;
  `LeanVM/GetElemDecide.lean` (imported with the fields) decides a closed bound first.
* **A recursive price is opaque.** `ram_compile` defines a recursive function's price by
  well-founded recursion, which the kernel does not unfold: a bound on it goes through `f.price_eq`
  and the branch equations, never `decide` or `rfl`, which would evaluate it.
* **A recursion names its argument.** Without `termination_by`, Lean tries each argument of each
  function of a `mutual` block for structural recursion before falling back to well-founded
  recursion: a large block (the expander's lowering, `Guest/Local/Pos.lean`'s proofs over positions)
  says `termination_by structural x => x`, or the measure when the recursion is not structural
  (`Guest/Check.lean`'s walk).
* **A project elaborator that walks goals or the environment runs compiled.** Code of this package
  that is not precompiled runs in Lean's interpreter: a tactic or command that walks every goal,
  hypothesis or constant imports only Lean, names the constants it applies by `Name` (`mkIdent` in a
  quotation), and is a root of a `precompileModules` library (`Elaborators`, `lakefile.toml`: the
  price links' tactics, `Ram/Price/Tactic.lean`; `FastElaborators`, `Proofs/fast`: the copier).
* **Generated modules run no linter.** Each linter runs on every declaration, and `set_option
  linter.all false` still runs them all, each to read the option. A generated module says
  `generated_module` after its imports (`Proofs/lean_vm/LeanVM/Generated.lean`), which clears the
  process's linters; the generators add it with `mark` (the Lean generators'
  `LeanVM.Generated.mark`, `scripts/genfiles.py`'s, which `sync` and `write` apply); `regen-guest.sh
  --check` fails on a generated module without it (`genfiles.py --unmarked`), the export's aside.
* **A hand module turns a linter off per declaration.** `linter.constructorNameAsVariable` puts each
  named binder's type in weak head normal form, which can unfold a large statement. Where a
  declaration pays for it, turn it off with `set_option … in` on that declaration, under a one-line
  comment saying what it unfolds, never file-wide.
* **An `rfl` about a field of generated data is stated of the fields.** The elaborator checks `rfl :
  d.f = c` by lazy unfolding, and a structure's projection of a constant is not a candidate for it:
  it unfolds the other side instead, down to its value (a trie built key by key, say) before it
  unfolds `d`. State the lemma the `rfl` feeds of the structure's fields (`CoreMode.FK.frameOk_of_K`
  of `⟨F, …, S, …⟩`), so that unifying its conclusion with the check's unfolds `d` once and the
  `rfl` compares two names.
* **Break long lines.** Writing a module's `.ilean` costs each reference its line's length, so a
  line holding thousands of references (a list of constructors, a tree literal) is quadratic.
  Generators write a node or a few entries per line (`emitc.wrap`, `packed.ntree`); a `nat_hex%`
  string is one token and may stay on one line.
* **`import all` widens rebuilds.** A module that `import all`s another sees its private parts, and
  Lake's trace then includes them: an edit to a private proof there rebuilds the importer. Import
  privately what only a proof needs, and `import all` only the data a check evaluates
  (`Spec.Data.Bytecode`, `AdviceHints`); `tools/deps.py cone FILE` shows the effect.
* **Decide a function's checks in one declaration.** Each declaration pays its elaboration, its
  kernel check and its export, and the kernel shares nothing between declarations: checks of one
  function that read the same data (its context, body and code) are one decision of their kernel
  forms' conjunction, concluding a structure of the readable checks that the consumers read whole
  (`Bridge.FnChk`, `bridge_chk%`), not a theorem per check or per conjunct.
* **Keep checks away from proofs.** A module of kernel checks imports only the functions it
  evaluates and their facts, never the proofs that use the checks, so an edit to a proof does not
  re-run them (`formal/AGENTS.md`, the firewalls). Keep a slow check in a module of its own for the
  same reason; do not otherwise split into small modules, since each pays a fixed cost to import the
  guest's stack.

## Measuring

* Count instructions, not seconds: `perf stat -x, -e instructions:u lake lean FILE` (from the file's
  project, its imports built) is stable under load, where wall and CPU time vary with the machine's
  other jobs. Compare against the same file without the theorem under study, or with the change
  reverted, in the same session; `lake-build.tsv`'s CPU times are for scheduling, not for comparing
  two versions.
* `python3 -I tools/profile.py FILE` names the costly declarations and steps; the kernel's share is
  `typechecking declarations`.
* Which definitions a check spends its steps in: `set_option diagnostics true in` and `set_option
  diagnostics.threshold N in` before the theorem make the kernel list each definition and recursor
  it unfolded at least `N` times (`[kernel] unfolded declarations`). A count that grows with a
  list's length times the number of call sites is a search to replace by a trie (`EmitK2.lean`'s
  `sigT`, a call's arity by callee); a count of projection functions, matchers, `casesOn`s, `cond`
  or `and` in a hot walk is a step its kernel copy removes (`KernelCopy.lean`).
* For a kernel rule, a test in plain Lean (no imports, run with the toolchain's `lean`) isolates it:
  a check over a list built by `Nat.rec` at two sizes gives the cost per element, the difference of
  the two counts divided by the difference of the sizes.
* A failing check says only `false`: `tools/explain-check.py MODULE` reports where it fails (below).

## A failing check

A failed `decide +kernel` says only that the check is false. `python3 -I
../../tools/explain-check.py MODULE [THEOREM…]`, from `lean_vm` with the module's imports built,
says where. It copies the module outside the build (`.lake/explain/`, outside the module system, so
that every declaration is visible), drops its theorems and turns each chosen check into
`#explain_check NAME : STMT` (`tools/ExplainCheck.lean`). That command asks the kernel for the
check's value and, when it is `false`, steps the checker's head reduction itself, the kernel
evaluating each test, recursor major premise and `match` discriminant on the way: at `a && b` it
follows the side that is false, at `cond` and `ite` the branch taken, at a `||` of false
alternatives the one whose first test holds (a rule's guard), down to a primitive test (`Nat.beq`,
`Nat.ble`, …). It prints each test it descends into with its numeric arguments' values, the element
of each walk (`List.rec`) it was at, named by the checker that walks, and the failing test's
operands. A family's decoder (`FAMILIES` in the script: a pattern on the check's statement and a
function of the printed lines) then says what the numbers mean: for the heap's lean items, the
failing item's fields and kind (`HeapLoc.lean`'s item layout) and which field the test reads. A new
family adds its decoder there. The script is a test tool: nothing it writes is in the build.
-/

public meta section

namespace LeanVM.Guest.KernelLit

open Lean Elab Command

/-- Which fields of constructor `c` hold data, to be normalized: not proofs, not types. -/
def dataFields (c : ConstructorVal) : MetaM (Array Bool) :=
  Meta.forallTelescopeReducing c.type fun xs _ ↦ do
    let mut m := #[]
    for h : k in [c.numParams:xs.size] do
      m := m.push (!(← Meta.isProp (← Meta.inferType xs[k])) && !(← Meta.isType xs[k]))
    return m

/-- The state of `nf`: the normal forms found, and each constructor's data fields. -/
structure NfState where
  done : Std.HashMap Expr Expr := {}
  ctors : Std.HashMap Name (Array Bool) := {}

/-- The data fields of constructor `c`. -/
def fieldsOf (ci : ConstructorVal) : StateT NfState MetaM (Array Bool) := do
  match (← get).ctors.get? ci.name with
  | some m => return m
  | none =>
    let m ← dataFields ci
    modify fun s ↦ { s with ctors := s.ctors.insert ci.name m }
    return m

/-- The kernel's normal form of `e`: a literal, or a constructor applied to its parameters and
fields, its data fields in normal form. A constructor application is kept and its fields
normalized; anything else is first put in weak head normal form by the kernel. -/
partial def nf (e : Expr) : StateT NfState MetaM Expr := do
  if let some r := (← get).done.get? e then return r
  let env ← getEnv
  let ctorOf (w : Expr) : Option ConstructorVal := match w.getAppFn with
    | .const c _ => match env.find? c with
      | some (.ctorInfo ci) => if w.getAppNumArgs == ci.numParams + ci.numFields then some ci else none
      | _ => none
    | _ => none
  -- the subterms already normalized are replaced by their normal forms first, so that a term
  -- naming another (`index segs`, `segs` normalized) reads its normal form, not evaluating it again
  let w ← if e.isLit || (ctorOf e).isSome then pure e
    else
      let done := (← get).done
      match Kernel.whnf env {} (e.replace fun x ↦ done.get? x) with
      | .ok w => pure w
      | .error _ => throwError "kernel_lit: the kernel's weak head normal form failed"
  let r ← if w.isLit then pure w
    else match ctorOf w with
      | some ci =>
        let mask ← fieldsOf ci
        let args := w.getAppArgs
        let mut out := #[]
        for h : k in [0:args.size] do
          out := out.push (← if k < ci.numParams || !(mask[k - ci.numParams]?.getD false) then
            pure args[k] else nf args[k])
        pure (mkAppN w.getAppFn out)
      | none => throwError "kernel_lit: no constructor at the head of a weak head normal form"
  modify fun s ↦ { s with done := s.done.insert e r }
  return r

/-- `kernel_lit x : T := e` adds `def x : T := v`, `v` the kernel's normal form of `e` (constructors
and literals), and `theorem x_eq : e = x`, by `rfl`; the kernel checks both. `kernel_lit compiled x`
also compiles `x`, for compiled code that reads it. -/
syntax (name := kernelLit) (docComment)? "kernel_lit " (&"compiled ")? ident " : " term " := " term :
  command

@[command_elab kernelLit] def elabKernelLit : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[3].getId
  let (ty, e, u, v) ← liftTermElabM do
    let ty ← Term.elabType stx[5]
    let e ← Term.elabTermEnsuringType stx[7] ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let e ← instantiateMVars e
    if ty.hasMVar || e.hasMVar then throwError "kernel_lit: the term or its type is not known"
    let u ← Meta.getLevel ty
    let v ← (nf e).run' {}
    pure (ty, e, u, v)
  -- the value is exported: checks in other modules read it
  liftCoreM <| addDecl (forceExpose := true)
    (.defnDecl (mkDefinitionValEx name [] ty v .abbrev .safe []))
  if !stx[2].isNone then liftCoreM <| compileDecls #[name]
  if let some doc := stx[0].getOptional? then
    liftTermElabM <| addDocString name (mkNullNode #[]) ⟨doc⟩
  let c := mkConst name
  liftCoreM <| addDecl
    (.thmDecl ⟨⟨name.appendAfter "_eq", [], mkApp3 (mkConst ``Eq [u]) ty e c⟩,
      mkApp2 (mkConst ``Eq.refl [u]) ty c, []⟩)

/-- `kernel_rfl x : a = b` adds `theorem x : a = b` by `rfl` (`private kernel_rfl`, a private one),
checked by the kernel alone: the elaborator's unifier walks a long list one recursive call per
element (`coreOf j`, `certOf j` far into the guest's functions), where the kernel does not.
`kernel_rfl x : a = b using h` proves it as `h rfl` instead, `h` a lemma whose conclusion is the
statement and whose last hypothesis an equation the kernel checks by `rfl`: `h` reads `a` in a
faster form (an entry of a list by index, from a trie, `Bridge.fnOf_of_idx`).
`kernel_rfl x : a = b on_copies` checks `a` against `b` with each definition that has a
`kernel_copy` copy read as the copy (`onCopies`); each template `b` is made of must have one. -/
syntax (name := kernelRfl) (docComment)? ("private ")? "kernel_rfl " ident " : " term
  ((" using " ident) <|> " on_copies")? : command

/-- `h rfl : ty`, `h`'s arguments but the last found by matching its conclusion with `ty`
(reducibly: a mismatch fails, never evaluates), the last `Eq.refl` of its equation's left side. -/
def usingRfl (h : Syntax) (ty : Expr) : Term.TermElabM Expr := do
  let hc ← Meta.mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverloadWithInfo h)
  let (xs, _, concl) ← Meta.forallMetaTelescopeReducing (← Meta.inferType hc)
  unless ← Meta.withReducible (Meta.isDefEq concl ty) do
    throwError "kernel_rfl: the conclusion of {hc} is not the statement"
  let some x := xs.back? | throwError "kernel_rfl: {hc} has no hypothesis"
  let some (β, a, _) := (← instantiateMVars (← Meta.inferType x)).eq? |
    throwError "kernel_rfl: the last hypothesis of {hc} is not an equation"
  x.mvarId!.assign (mkApp2 (mkConst ``Eq.refl [← Meta.getLevel β]) β a)
  let v ← instantiateMVars (mkAppN hc xs)
  if v.hasMVar then throwError "kernel_rfl: the arguments of {hc} are not all known"
  return v

/-- The templates of `b`: its head constant, or those of the operands of `++`. -/
partial def templates (b : Expr) : List Name :=
  if b.isAppOfArity ``HAppend.hAppend 6 then templates b.appFn!.appArg! ++ templates b.appArg!
  else b.getAppFn.constName?.toList

/-- A proof of `a = b` whose check by the kernel compares `a` with `b'`, `b` with each definition
`c` that has a `kernel_copy` copy (`c.kc`, `c.kc_eq : @c.kc = @c`) read as `c.kc`: the congruence
of `fun x₁ … xₖ ↦ b[cᵢ := xᵢ]` with the copies' equations, of type `b' = b` up to β, which the
kernel checks against `a = b`. Fails when a template of `b` (`templates`) has no copy. -/
def onCopies (ty : Expr) : MetaM Expr := do
  let some (_, _, b) := ty.eq? | throwError "kernel_rfl: not an equality"
  let env ← getEnv
  let hasCopy c := env.contains (c.str "kc") && env.contains (c.str "kc_eq")
  let qs := b.getUsedConstants.filter hasCopy
  let missing := (templates b).filter (!hasCopy ·)
  if qs.isEmpty then throwError "kernel_rfl: no definition in{indentExpr b}\nhas a copy"
  unless missing.isEmpty do
    throwError "kernel_rfl: the templates {missing} of{indentExpr b}\nhave no copy"
  let decls ← qs.mapM fun q ↦ do
    let some qi := env.find? q | unreachable!
    let ls := ((b.find? (·.isConstOf q)).map Expr.constLevels!).getD []
    return (q, qi.instantiateTypeLevelParams ls, ls)
  Meta.withLocalDeclsDND (decls.map fun (q, t, _) ↦ (q.eraseMacroScopes, t)) fun xs ↦ do
    let body := b.replace fun t ↦ match t with
      | .const m _ => (qs.findIdx? (· == m)).map (xs[·]!)
      | _ => none
    let mut pf ← Meta.mkEqRefl (← Meta.mkLambdaFVars xs body)
    for (q, _, ls) in decls do
      pf ← Meta.mkCongr pf (.const (q.str "kc_eq") ls)
    instantiateMVars pf

@[command_elab kernelRfl] def elabKernelRfl : CommandElab := fun stx => do
  let name := (← getCurrNamespace) ++ stx[3].getId
  let env ← getEnv
  let name := if stx[1].isNone then name else mkPrivateName env name
  let (ty, v) : Expr × Expr ← liftTermElabM do
    let ty ← Term.elabType stx[5]
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    if ty.hasMVar then throwError "kernel_rfl: the statement is not known"
    if ty.hasSorry then throwAbortCommand
    let some (α, a, _) := ty.eq? | throwError "kernel_rfl: not an equality"
    match stx[6].getOptional? with
    | some m => match m.getArgs with
      | #[_, h] => pure (ty, ← usingRfl h ty)
      | _ => pure (ty, ← onCopies ty)
    | none => pure (ty, mkApp2 (mkConst ``Eq.refl [← Meta.getLevel α]) α a)
  liftCoreM <| addDecl (.thmDecl ⟨⟨name, [], ty⟩, v, []⟩)
  if let some doc := stx[0].getOptional? then
    liftTermElabM <| addDocString name (mkNullNode #[]) ⟨doc⟩

end LeanVM.Guest.KernelLit
