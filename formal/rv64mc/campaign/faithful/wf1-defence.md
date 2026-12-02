# Wave F1 defence: `clmul`, `E::mul`, `E::pow`, `poly_eval`, `dot`, `eq_eval`, `index_mle`

Worktree `leanVM-t9`, branch `formal/rv64mc-faithful-wf1`, base `51668e0ce` (`formal/rv64mc-faithful`). Brief: wave F1 of `waves.md` 3.2, freezing and proving F's shared contracts `ClmulC`, `EMulC`, `EPowC`, `PolyEvalC`, `DotC`, `EqEvalC`, `IndexMleC` (2.3), `clmul` first as the probe of section 9.

## 1. The `clmul` probe (written as it closed)

**Outcome: it closes by the legacy route, `simp only` with the Model's unfoldings and `ac_rfl`, with no `BitVec` block lemma, once the executor is stopped three times to name registers by their Model values.**

- **First try, one executor run, then the legacy closers on the final goals.** `rv_autoTH` runs all 273 instructions in about 5 s; the low word closes by `simp only [Model.clmulLow, classMask_*]; ac_rfl` (about 0.5M heartbeats with the executor). The high word does not: its goal prints as 261,379 lines, because O3 reuses each operand's bit reversal 16 times and the reversed product's reversal network uses it 2^6 times, so the goal's tree is exponentially larger than its graph; `simp only [swapBits, bswap]` alone timed out at 4M heartbeats.
- **What closed it.** `rv_autoTH hp stop [50]`, `rv_symTH hp stop [314]`, `rv_symTH hp stop [418]`, `rv_symTH hp`: at each stop a register is replaced by its Model value through `total_upd` (`Shared/Lemmas/Exec.lean`): at pc 50 the class-mask load (`env.data`, `getMem_data`); at pc 314 the two operands' reversals (`reverse_net`, closed by `simp only [swapBits, bswap]` alone); at pc 418 the reversed operands' product (`Model.clmulLow`, `ac_rfl`). The final goals are then small: the low word by `ac_rfl`, the high word by `reverse_net` and `simp only`. Program counters are template positions (two per instruction: a label, then the operation).
- **Cost.** 139,742 heartbeats for the whole theorem (under the default 200,000: no raise); `lake build` of the module about 9 s wall.
- **The method for the other field kernels.** (1) Stop where a reused value is complete and name it by its Model form. (2) Where the compiler drops a term it knows is zero (here none; in `E::mul` the product's high word's top bit), a Model-level fact and a normalizing `simp only` set (`field_norm`, `Shared/Lemmas/FieldBlocks.lean`) before `ac_rfl`. No bit-level case split was needed for `clmul` or `E::mul`.
