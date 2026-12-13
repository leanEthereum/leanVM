/-
  LeanVM.Guest.PackHash

  Which pack module holds a function's generated checks: a stable hash of its stable name.
-/

module

/-!
# Packs

A family's per-function checks are written into `K` pack modules, not one module per function:
module startup dominates small modules. A function goes into pack `packOf K key`, a hash of its
stable name `key` (`Data/NameStrings.lean`), so an added or removed function moves no other one;
a function too large for one module has modules of its own. The generators import this module.
-/

/-!
# Per-function cones

An edit of one function of `guests/lean_ethereum.py` should rebuild that function's generated data,
certificates and proofs plus a small glue layer, not the whole guest. `tools/deps.py` and
`tools/firewall-canary.py` implement the firewall rule below.

## Why an edit rebuilds much

1. **Data at the root.** A check stated over a global index (`WinOk j i` unfolds `glob`, `fnOf j`,
   `coreOf j`, `certOf j`; the Memory families walk ranges of `coreProgram`) imports the aggregated
   data through `Glob`, and B1 through `CoreData`.
2. **Generic modules carry data.** `Exec` imports `Guest.Bytecode`, and
   `Spec/LeanVmGuest.lean` holds both the generic node statement and `guestProgram`, so
   whatever needs a claim or a child imports the bytecode.
3. **Absolute positions.** Branch and call targets are `SET`s of `g^pc` (decoded through
   `Data.powTree`, which lists every pc), return addresses `DEREF .pc`, the jump table holds pcs,
   `Sig.entry` is compared with call targets. A length change moves every later function, so import
   isolation alone leaves most of the cone of a typical edit.
4. **Unstable keys.** The generated data names functions by global index (`Data.core{j}`, `certOf
   j`, `Cert.callees`). The compiler names loops per function (`__loop{k}_{caller}`), and the proofs
   cite stable names (`{caller}_loop{k}`, `Guest/CoreRef.lean`), so a loop added elsewhere renames
   none.
5. **Totals in certificates.** Count and Memory certificates hold call-tree totals, so a cheaper
   function changes its ancestors'.

## Firewalls

Lake (`ModuleImportInfo.addImport`) puts into a module's trace each import's public olean and those
of its public imports, transitively; a `meta import` brings in everything below, `import all` the
private parts; a file outside the module system sees everything. So a proof-only edit rebuilds that
module alone, a changed declaration or import list rebuilds the modules that see it, and a private
`import` stops the rebuild at the first module whose olean is unchanged. `tools/deps.py` follows
this rule, and `tools/firewall-canary.py` (run by `check-all.sh` and CI) checks it against Lake on
`tests/LeanVMTests/Firewall/`.

## What stays global

Global by nature: the bytecode and its layout (`Spec/Data/`), facts about the bytecode as a
whole (`deployedIv`, the decoder tables), the jump table, `main`'s entry, the halting pc, and the
table of `g^pc` for the pcs used. Only late glue modules import them; every per-function and generic
module is data-free (checked in the build: `GenericFirewall.lean`, `ViewFirewall.lean`,
`B2C/CertFirewall.lean`), and the glue imports per-function modules privately. Everything importing
`guestProgram` rebuilds on every edit; moving it and its import of `Spec.Data.Bytecode` out of
`Spec/LeanVmGuest.lean` is a statement change, for the user to decide. The checks that read
absolute positions rebuild on an edit that moves later functions, which only relative code
(code-pointer `SET`s tagged by offset or callee slot, linked to real pcs in the glue) would remove.

## The layout

**Packs.** A function's generated data sits under `Guest/Pack/`, keyed by its stable name
(`Data/Names.lean`: its name, a loop's `{caller}_loop{k}`), never by index: in the hash pack
`Pack/P{k}/` with `k = packOf packCount key` (this module, FNV-1a of the key, so an added or removed
function moves no other one), or, when it is too large for one module, in `Pack/<key>/`. Each
function's definitions live in its namespace `LeanVM.Guest.Fn.«key»`. A pack holds the core IR
(`Core.lean`, a long function's `Core{n}.lean`), the function's code, certificate, completeness and
sharing data (`Bundle.lean`), what a caller reads (`Sig.lean`: its own module, so that a body edit
keeping the interface rebuilds no caller), and the kernel checks over these and the callees' `Sig`
(`Core*`, `Cells*`, `Emit*`).

**Glue**, late: the aggregates as lists of references to the packs (`Data/Core.lean`'s
`coreFunctions`, each `Fn.«key».core`, so a link is `rfl`), link modules importing the packs
privately and stating `WinOk j i`, `CplOk j`, the specs about `coreProgram`, the assemblies
(`Checked.all_ok`, `CplAll`, `RangeOk`), and what is about the whole program (`SoundFacts`, `Sound`,
`End*`, `Budget`, the decoder tables).

**Projection rule.** A check reads `Glob` only through `calleeAt`, the call and tail-call cases and
`armsOk`/`tableCallsOk`, so a pack's check runs over a per-function view (its callees, its
jump-table view) as a closed `decide +kernel`. Completeness and sharing are the emitter's one walk
of each function over its own data (`Emit.emitOkK2CLS`); the completeness walk finds a callee among
the function's callees, the context restricted to them (`Glob.restrict`). Still global:
`main_loop2`'s chained `match`es (`B2C/Chained/`) and its emitter check in windows (`Emit/Win*`),
the Memory and Count families' call-tree totals.

**Risks.** More, smaller modules add startup to a cold build, so tiny groups are merged, as the
packs do. The firewall rests on Lake's rule and on every guest file being a `module`; the canary
fails the gate if either breaks. A changed `Sig` or summary rebuilds the callers' checks.
-/

namespace LeanVM.Guest

@[expose] public section

/-- 32-bit FNV-1a of a string's UTF-8 bytes. -/
def packHash (s : String) : Nat :=
  s.toUTF8.foldl (fun h b => ((h ^^^ b.toNat) * 16777619) % 2 ^ 32) 2166136261

/-- The pack, of `K`, of the function of stable name `key`. -/
def packOf (K : Nat) (key : String) : Nat := packHash key % K

/-- **The number of packs** of the per-function families (`Pack/P{k}`, and the families that follow them): fewer
packs share more of their modules' fixed cost of starting, more keep an edit of one function to smaller modules. -/
def packCount : Nat := 16

end
end LeanVM.Guest
