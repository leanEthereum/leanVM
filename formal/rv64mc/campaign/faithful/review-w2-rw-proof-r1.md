# Review W2 RW proof r1: `RingWeight::evaluate`'s proofs and image

Scope: fddc98be83 (RingWeight's parts, `total`, `total_image`) and 28ef207053 (Closure 1's and VSO's images), `git diff ba18d820a1..28ef207053`. Verdict: **no blocking finding**. Nothing medium. Seven low findings, two deferred.

## Checks run

- **Frozen statements.** `Cuts.lean`, `Parts.lean` and `Contract.lean` are unchanged since 9b7cd3f7ce: `git diff` from there is empty for all three.
- **Data facts.** The generated link (`Rv64mc/GenF/Link/Verifier/RingSwitch.lean:37-38`) puts `d_c8_d07a1b83` at `0xa0000348` and `d_c8_6893a08c` at `0xa00003e0`. The template's tables (`Rv64mc/GenF/Tmpl/Verifier/RingSwitch/RingWeight/Evaluate.lean:46,52`) give the words `0x8888…` and `0xaaaa…`. `out/genF.elf`, whose sha256 `8174ecc2…` matches `GenF/Image.lean`, holds exactly those words at those addresses, in a read-only PT_LOAD segment.
- **Legitimacy of the data hypotheses.** They have the same form as the existing `hd` facts: environment facts about `env.data`, which E3's `envF` discharges by a kernel check against `GenF.image.data`, as `LayoutData.lean` describes. The `0xaaaa…` fact already appears inline as a hypothesis in `Frobenius8Image`, `Field/EPow.total_image`, `RingSwitch2` and `Layout/*Image` (as `hd'`). There is no shared definition for it: `Keccak/Data.lean` has `ClassMaskData` for `0x8888…` only. So a new hypothesis is needed, and it matches the precedent.
- **Nothing assumes what it should prove.** `p0_proof` and `p7_proof` take only their data word. `total_image` takes the allocator and the two data words, and discharges every callee contract with a proved image theorem. Its axioms are pinned at `[propext, Classical.choice, Quot.sound]`.
- **Builds.** I ran `lake build` of `RingWeight.Image` and `Closure1.Image` (rc 0). All 18 RingWeight modules and `Closure1/Image.lean` compile synchronously with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false`: rc 0, no warnings. I did not build VSO's image.
- **Heartbeats** (`#count_heartbeats in` on scratch copies, under `Elab.async=false`):
  - `P0Defs.s1`: 702189 against a limit of 1050000 (1.50x).
  - `p7_proof`: 380706 against 570000 (1.50x).
  - `p1_proof`: 235527 against 360000 (1.53x). The raise is justified and keeps the 1.5x margin.
  - `P0.s2b`: 175151 with no raise (finding 1).
  - Everything else is at or below 95142 (`P0.s2a`).
  - Each raise comment gives a reason and contains no number.
- **Text bans.** None of the 20 files contains sorry, axiom, native_decide, bv_decide, implemented_by, an em dash or an en dash. No line exceeds 120 characters.
- **Probe.** `goal-taut-probe.sh --selftest`: all 8 controls as expected. On `RingWeight/Parts.lean`: 11 goals, 11 ok, no tautology, nothing inconclusive.

## Findings

1. **low**: `P0.lean:216-217`, `s2b`. It measures 175151 heartbeats under `Elab.async=false`, with no raise. That is a 1.14x margin under the default limit, the nearest to 200k of any declaration without a raise. **Fix:** add `set_option maxHeartbeats 265000 in` with a reason comment (for example, the run from label 52 through `buf`'s copy and the masks to I0). Or split the run at a cut.
2. **low**: `Lemmas.lean:212-214`, `zq_cons`. It is dead: nothing uses it. **Fix:** delete it, and the extra blank line after it (216).
3. **low**: `PX.lean:31` `slot_step` and `P0Defs.lean:176` `slot_nstep` are the same theorem with the same proof. **Fix:** keep one in `Lemmas.lean`, which both modules import, next to `tmpW_slot`, and delete the other.
4. **low**: `Bits.lean:24` `inner_snoc` is the first component of `Tail.lean:31` `innerP_snoc`. **Fix:** move `innerP_snoc` into `Lemmas.lean`, next to `inner_len`, and replace `inner_snoc` with `congrArg Prod.fst (innerP_snoc …)` at its single use in `prodAt_succ`, or delete it.
5. **low**: `P0Defs.lean:143`, `limbs0`. It only renames `Model.limbs_zero`. **Fix:** use `Model.limbs_zero` at its uses in `P0.lean` (lines 99-107, 208-209 and 252-253) and delete it.
6. **low, docstring**: `Lemmas.lean:5` names `at_ne`, which does not exist; the lemma is `at_inj`. **Fix:** write `at_inj`.
7. **low, docstring**: the `P7.lean` module header's "Main results" does not mention that `p7_proof` assumes the static word `0xaaaa…`. P0's header does mention its `0x8888…` word. Also, `P0Defs.lean`'s header says "`s0`, `s1`: labels 0 to 20" while its prose says "from label 0 to label 21". **Fix:** add "under the static word `0xaaaaaaaaaaaaaaaa` the reversal reads" to P7's header, and make both P0Defs lines say "to label 21".
8. **low, axiom pins**: only `total` and `total_image` are pinned. Closure 1 pins each part proof (`Closure1/P1.lean`, `P2.lean`, `P3.lean`). `total_image` covers every part transitively, so soundness does not depend on this. **Fix (optional):** pin `p0_proof` to `pr_proof`, as Closure 1 does.

## Deferred (dedup pass 2)

- `Bits.lean`'s `cls3`, `cls3_top`, `swap1_hi`, `top_bit` and `shr1_shl1` repeat `Whir/FoldRow/Values.lean` word for word. `shr1_shl1` also appears in `GluedEval/P10.lean` and `Multilinear/EqKernel/InnerModel.lean`. Importing `FoldRow.Values` and writing `open FoldRow (…)` would remove five theorems cheaply. Its imports are much like `Lemmas.lean`'s, plus FoldRow's template. But it couples two tracks, so I leave the choice to pass 2.
- `P0Defs.lean`'s `ofNat_ne` and `ofNat_inj`, and `Coef.lean`'s `limbs_add`, repeat lemmas in several other tracks: `NovelEval/Lemmas`, `Closure1/P1`, `StackedOpening/PA2`, `TableSumcheck/WCut`, `BytecodeNew/Members/RunOrder` and `Bytecode/Evaluate/Model`.

## Comments

No comment or docstring gives a measurement or history. Apart from findings 6 and 7, the docstrings I checked match the code: every part's label ranges agree with `Parts.lean`, and the image docstrings in `RingWeight/Image.lean`, `Closure1/Image.lean` and `StackedOpening/Image.lean` were updated.
