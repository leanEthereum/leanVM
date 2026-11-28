# Per-function cones for the guest's proofs

Goal: an edit of one function of `guests/lean_ethereum.py` rebuilds that function's generated data, certificates and proofs plus a small glue layer, not the whole guest. Its firewall rule (below) is what `tools/deps.py` and `tools/firewall-canary.py` implement; the steps done and those not pursued are listed at the end. What an edit still rebuilds is the checks that read absolute positions, which only relocation would remove.

## Why an edit rebuilds nearly everything

1. **Data at the root.** Every check is stated over a global index (`WinOk j i` unfolds `glob`, `fnOf j`, `coreOf j`, `certOf j`; `cplWin` also `plumbOf`, `fsN`, `sigT`, a trie of every signature; the Memory families walk ranges of `coreProgram`), so every check module imports the aggregated data through `Glob`, and B1 through `CoreData`.
2. **Generic modules carry data.** `Exec` imports `Guest.Bytecode`, `ExecC` imports `Glob`, and `Statement/LeanVmGuest.lean` holds both the generic node statement and `guestProgram`, so whatever needs a claim or a child imports the bytecode.
3. **Absolute positions.** Branch and call targets are `SET`s of `g^pc` (decoded through `Data.powTree`, which lists every pc), return addresses `DEREF .pc`, the jump table holds pcs, `Sig.entry` is compared with call targets. A length change moves every later function, so import isolation alone leaves most of the cone of a typical edit.
4. **Unstable keys.** The generated data names functions by global index (`Data.core{j}`, `certOf j`, `Cert.callees`). The compiler names loops per function (`__loop{k}_{caller}`), and the proofs cite stable names (`{caller}_loop{k}`, `Guest/CoreRef.lean`), so a loop added elsewhere renames none.
5. **Totals in certificates.** Count and Memory certificates hold call-tree totals, so a cheaper function changes its ancestors'.

## Firewalls

Lake (`ModuleImportInfo.addImport`) puts into a module's trace each import's public olean and those of its public imports, transitively; a `meta import` brings in everything below, `import all` the private parts; a file outside the module system sees everything. So a proof-only edit rebuilds that module alone, a changed declaration or import list rebuilds the modules that see it, and a private `import` stops the rebuild at the first module whose olean is unchanged. `tools/deps.py` follows this rule, and `tools/firewall-canary.py` (run by `check-all.sh` and CI) checks it against Lake on `tests/LeanVMTests/Firewall/`.

## What stays global

The statement keeps its meaning. Global by nature: the bytecode and its layout (`Statement/Data/`), facts about the bytecode as a whole (`deployedSeed`, the decoder tables), the jump table, `main`'s entry and the halting pc. Only late glue modules import them; every per-function and generic module is data-free (checked in the build, like `Guest/Fast/Firewall.lean`), and the glue imports per-function modules privately. One statement change is for the user to decide: moving `guestProgram` and its import of `Statement.Data.Bytecode` out of `Statement/LeanVmGuest.lean`, with no definition changed.

## The layout

**Packs.** A function's generated data sits under `Guest/Pack/`, keyed by its stable name (`Data/Names.lean`: its name, a loop's `{caller}_loop{k}`), never by index: in the hash pack `Pack/P{k}/` with `k = packOf 64 key` (`PackHash.lean`, FNV-1a of the key, so an added or removed function moves no other one), or, when it is too large for one module, in `Pack/<key>/`. Each function's definitions live in its namespace `LeanVM.Guest.Fn.«key»`. A pack holds the core IR (`Core.lean`, a long function's `Core{n}.lean`), the function's code, certificate, completeness and sharing data (`Bundle.lean`), what a caller reads (`Sig.lean`: its own module, so that a body edit keeping the interface rebuilds no caller), and the kernel checks over these and the callees' `Sig` (`Checked`, `Cplw*`, `Shared*`); the plan adds relative code (below) and the checks `Mem` and `Cnt`.

**Glue**, late: the aggregates as lists of references to the packs (`Data/Core.lean`'s `coreFunctions`, each `Fn.«key».core`, so a link is `rfl`), and what is about the whole program (`End*`, `Budget`, the decoder tables).

## Migration, each step green

Done:

1. **Tools.** `deps.py` follows Lake's rule and reports by family; the firewall canary is in the gate.
2. **Stable names.** The hand-written proofs name functions by stable name (`fn% «s»`, `idx% «s»`, `name% «s»`, `Guest/CoreRef.lean`), so a renumbering changes no proof; `scripts/guest-changes` and the walk generators read the same keys.
3. **Core IR in packs.** `guest-core` writes each function's core IR into its pack (`Pack/P{k}/Core.lean`, `Pack/<key>/Core*.lean`), and `Data/Core.lean` lists references to them.
- **Steps 5, 6 and 8 for Checked and B2C.** The packs hold each function's code, certificate, signature, completeness and sharing data (`Bundle.lean`, `Sig.lean`) and its checks over its own data and view (`Checked*`, `Cplw*`, `Shared*`: `Check.checkWinCF`, `B2C.cplWinD`, `B2C.shareWinD`, defined in the data-free `CheckView`, `B2C/CplCheck`, `ShareCheck`, `ChainCheck`, guarded by `ViewFirewall.lean`); the completeness walk finds a callee among the function's callees (`calleeS`), the context restricted to them (`Glob.restrict`). The glue (`Checked/Link*`, `Checked/Fn*`, `B2C/Cplw/Fn*`, `B2C/Shared/Fn*`) links them to `WinOk`, `CplOk`, `ShareOk` (`Check.Link`, `cplOk_of_link`, `shareOk_of_link`). Still global: `main_loop2`'s split windows and chained `match`es (`Checked/X*`, `F*`, `B2C/Cplw/E*`, `B2C/Shared/T*`, `B2C/Chained/`).
- **Step 4 in part.** The definitions about any program import no program's data: the powers of `g` (`Pow`, over the digit tables `Data.GTab`; the powers the guest names and its jump table stay in `Data.Pows`), the honest memory (`Memory`; `main`'s jump table cells in `Memory.TableCells`), the checkers' walk by ranges (`Memory.StaticRun`; the families' steps in `StaticCut`) and the heap check in windows (`CoreMode.HeapCWin*`), so no position-free heap window rebuilds on another function's edit; `GenericFirewall.lean` guards them.

Also done: `Statement/Data/`'s bodies hidden, the modules that evaluate them importing all (`formal/AGENTS.md`); the guest's constants in their own module (`Guest/Data/Consts.lean`), so what reads only constants does not rebuild on a body edit.

Not pursued:

4. **Untaint, the rest.** `Exec` (only `guest_fetches` reads the bytecode), `ExecC` (`fnOf_wellChunked`), `B1.Common.Basic`, ...; `CheckSound` and what needs a claim or a child stay behind `Statement/LeanVmGuest.lean` until, with the user's go, `guestProgram` moves in the statement.
5. **The rest of the packs.** The Memory and Count data in the packs (Checked's and B2C's are).
6. **`main_loop2`'s split windows local**, the rest of Checked and B2C: the group checks over the pack's data (`win_lit` on terms), the assemblies as glue.
7. **Relocation.** Tagged pointers, `Sym.code`/`.ent`, soundness for every `ρ`, `link` and the `g^pc` table in the glue.
9. **Memory and Count local.**
10. **B1 parametric**, directory by directory, old names kept as glue instantiations; can run beside 6 to 9 after 5.
11. **Glue diet.** `SoundFacts` split, generators recomputing only changed functions, relative windows for `main_loop2`.
