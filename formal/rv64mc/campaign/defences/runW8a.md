# Defence: run W8a, rv64mc's static-data facts at the image

- Worktree `/home/devops/leanEthereum/leanVM-t12`, branch `formal/rv64mc-env-facts`.
- Base `d46e12052` (merge of track T7). Head `d1cb508c7`.
- Commits: `6907cb6ec feat(formal): rv64mc's static-data facts at the image; HaltsSafely image with no hypothesis`, `d1cb508c7 docs(formal): rv64mc's environment facts discharged (EnvFacts, HaltsSafelyImage)`.
- New files only: `formal/rv64mc/Rv64mc/Final/EnvFacts.lean`, `formal/rv64mc/Rv64mc/Final/HaltsSafelyImage.lean`. Docs edited: `notes/total-status.md` (legend's closing sentence, summary's closing paragraph), `README.md` (`Final/` bullet), `campaign/README.md` ("Where it stands", "Next" no longer lists this step). No existing `Final/`, `Core/`, `Tactic/`, `Gen/` or `EndStatement.lean` file touched (`git diff --stat d46e12052 -- formal/rv64mc/Rv64mc` shows only the two new files).

## Decision 1: one Boolean check per `InData` fact, over `image.data` compared by `toNat`

- **What**: `inEnvData q := image.data.any (fun p => p.1.toNat == q.1.toNat && p.2.toNat == q.2.toNat) && q.1.toNat != nextAddr.toNat`; `inDataCheck ts := (DataRef.pairs ts).all inEnvData`; `inData_of_check : inDataCheck ts = true → DataRef.InData env ts`. Each of the 36 `InData`-shaped hypotheses (including the abbrevs `HashT.KeccakTables`, `FieldT.ClmulTable`, `Field.ESumProjectT.Tab`, whose lists are written out) gets `kernel_eq <name>_check : inDataCheck <list> = true` and `theorem <name> : <type> := inData_of_check <name>_check`.
- **Why**: `env.data = image.data.filter (·.1 != nextAddr)` by definition, so membership in `image.data` plus the address test is exactly membership in `env.data` (`mem_of_inEnvData`, through `List.mem_filter`); `DataRef.pairs` lists exactly the pairs `InData` asks for. Comparing by `toNat` uses the kernel's GMP-accelerated `Nat.beq` instead of `BitVec`'s `DecidableEq`; it halved the slowest check.
- **Claims**: no fact is weakened: every theorem's type is the variable's type in `MainSpecTProof.lean` (the generator copied each type verbatim from the `variable` block, and `rv64_haltsSafely_image` type-checks only if each argument's type is the hypothesis's, up to definitional unfolding of the abbrevs). The check functions are `noncomputable def`s: compiling a definition that mentions `image` panics the code generator on this toolchain (`PANIC at ...LCNF.ExplicitBoxing ... unreachable code`, fatal under `LEAN_ABORT_ON_PANIC=1`); the kernel does not care.
- **Evidence**: first probe (contains-based), `campaign/scripts/lean-check.sh <probe> 1800`: `kernel_eq keccak_check : inDataCheck (Proof.Hash.KeccakFT.tables Verifier.Hash.KeccakF.link) = true` -> `type checking took 534ms`. Profiled copy of the whole file (`set_option profiler true`, `profiler.threshold 50`, a `#print` before each check), contains-based: `hk 547ms, ha2 228ms, ha3 330ms, hck 70ms, hin 140ms, hnc 68ms, hw 72ms, hpr 71ms, hemb 307ms, hpi 75ms, hq 9.06s, countColumns 732ms`. Same with `toNat` comparison (committed): `hk_check 236ms, ha2_check 93.5ms, ha3_check 140ms, hin_check 61.5ms, hemb_check 132ms, hpi_check 57.6ms, hq_check 3.89s, countColumns_check 310ms`; every other check (including `rho_check`) under the 50 ms threshold. `time 14.31 s, peak 7945492 KB` for the whole single-file check, imports included.

## Decision 2: `COUNT_COLUMNS` from its own check, not from `hin`

- **What**: `countColumnsCheck`: for each `k < 6`, with `q := (d_c96_da3654e1_words link).getD (2k) 0` and `cs := Model.countColumnsRust.getD k []`, the pairs `(d + 16k, q)`, `(d + 16k + 8, ofNat cs.length)`, the bound `q.toNat + 8 cs.length < 2^64`, and `(q + 8j, ofNat cs[j])` for `j < cs.length` are all `inEnvData`. `countColumns_at` unpacks it; `hcd` (`CountColumnsData`) takes `q` as the witness and reads each word through `env.static_data`; `hcc` (`CountColumnsIn`) rewrites the pointer word to `q` the same way and gives the slice's word.
- **Why**: both `Prop`s quantify over `m` with `env.Static m`, which only gives the words of `env.data`; the pointer is whatever the link relocated, so the check reads it from the template's generated words and then demands those slice words in the image. Self-contained, so it does not depend on `hin`'s proof.
- **Claims**: the address terms are syntactically those of `CountColumnsData` (`d.hi + d.lo + BitVec.ofNat 64 (16 * k)` and `(16 * k + 8)`), so no address arithmetic lemma is used.
- **Evidence**: `countColumns_check` 310 ms (above); the file builds.

## Decision 3: `RhoAt` from `hrhoD` and halves of doublewords

- **What**: `rhoCheck`: the table base 8-aligned, its 13 doublewords not wrapping, and for each `k < 25`, `k / 2 < 13` and `extractWord32 (ws.getD (k/2) 0) (k % 2) = ofNat 32 (keccakRhoRust.getD k 0)`. `hrho` applies `DataRef.Words.load` (`Core/ReprBytes.lean`) at width `.b4`, doubleword `k / 2`, byte `4 (k % 2)`, to `hrhoD.words`, then strips `zeroExtend 64` by `toNat`.
- **Why**: `RhoAt` is about `getWord32`, which reads the aligned doubleword; the existing narrow-load lemma is the intended bridge.
- **Evidence**: `rho_check` under 50 ms; the file builds.

## Decision 4: the final theorem in a new module `Final/HaltsSafelyImage.lean`

- **What**: `theorem rv64_haltsSafely_image : HaltsSafely image := rv64_haltsSafely hk ... hst` (`open EnvFacts in`), with `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]`.
- **Why**: `Final/HaltsSafely.lean` already exists (what `HaltsSafely` says of runs, imported by `Headline.lean`). I briefly overwrote it while probing, noticed it in `git status` (`M Rv64mc/Final/HaltsSafely.lean`), restored it with `git checkout`, and rebuilt it and `Headline` (`Built Rv64mc.Final.HaltsSafely (1.2s)`); the committed tree never contained the overwrite.
- **Claims**: the library lists no modules explicitly (`lakefile.toml`: `globs = ["Rv64mc.+"]`, no `Rv64mc.lean`), so nothing else to register.
- **Evidence**: `export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots; campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Final.EnvFacts Rv64mc.Final.HaltsSafelyImage` -> `Built Rv64mc.Final.EnvFacts (6.8s)`, `Built Rv64mc.Final.HaltsSafelyImage (1.5s)`, `Build completed successfully (6946 jobs).` (wall 10.78 s, peak 6.9 GB); rerun at head: `Build completed successfully (6946 jobs).`, no line of output mentions either module (the only warnings are pre-existing `module system` notes on `Proof/Field/Reverse` and `ESumBlockT`). The `#guard_msgs` passes, so the axioms are exactly `[propext, Classical.choice, Quot.sound]`. No `sorry`, `native_decide`, `bv_decide`, `axiom`, `implemented_by` (grep empty); no line over 120 characters (awk empty); no en or em dashes (grep -P on U+2013/U+2014 empty in both Lean files and the three Markdown files).

## Not done

- Nothing in scope. No fact was false at the image.

## Where to look hardest

- `mem_of_inEnvData`: the only place `env`'s definition is used (`List.mem_filter` on `image.data.filter`); the `toNat` comparisons are turned back into equalities by `BitVec.eq_of_toNat_eq`.
- `hcd`: the witness `q` is read from the generated `d_c96_da3654e1_words`, and the check demands the pair `(d + 16k, q)` in `env.data`, so the witness is not trusted.
- `hq_check` (3.89 s) is the one check above a second; a sorted or indexed lookup could cut it, not needed at this size.
