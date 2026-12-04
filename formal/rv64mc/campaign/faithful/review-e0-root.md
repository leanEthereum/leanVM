# Review: `walk`'s cut change (the root) and the two helper contracts (wave E0 close-out)

A fresh statement reviewer, diff only, after the cut twins found `C10.md.root` false on the `Ok` run.

## Item 1: `root` out of `Md` (`Walk/Cut.lean`)

The change: `root : DigestAtH m (sl R0 0x260) v.root` left `Md` and is a field of `C6`, `C7`, `CT`, `C8`, `C8x`, `C9`; `C10` states none. `verify_stacked_opening` takes the caller's 32-byte copy by reference and overwrites it (`VsoOut`).

- Nothing after label 998 reads `sp + 0x260`: the listing writes it at 253 to 256 and passes its address at 994 only; no later cut, join or the Model's `finish` names it. `C10.result`'s `v.root` is the Model value fixed by `RunB`, not a memory fact.
- `C6` to `C9` carry the root, so the part from `C9` to `C10` meets the callee's `Pre` from `C9.root`; no store between 908 and 994 touches `0x260` to `0x27f`.
- No cut lost a fact: `Md` is used in `Cut.lean` only. The docstrings are accurate.

Verdict: no finding.

## Item 2: `ZipNextC` and `FoldTablesC` (`Walk/Helpers/Defs.lean`)

Checked against the templates (27 and 32 instructions).

- `ZipNextC`: the post holds on every run from the precondition (the loads precede the slot's stores, the slot apart from the zip, `start ≤ end ≤ 2` keeps the loads off the stored words); the write set covers the slot and the two start words; the precondition holds at 752 (stores 733 to 748) and at 803 (the post keeps the ranges, nothing between 756 and 803 writes `0x418` to `0x468`); the pairs are the public input's words. Minor: the docstrings called the zip 80 bytes where walk builds 96; the contract reads the first 80. Fixed.
- `FoldTablesC`: the count `mulhu(len, 0xcccccccccccccccd) >> 6` is `len / 80` under the precondition's bound; the loop's sum is `nConstraintsRust` at each opcode; the panic branch is excluded by `opcode < 6`, which the part derives from `RunA.built`; no stores. Minor: `N_CONSTRAINTS` (`d_c48_401b839e`) is not in the precondition, so the image theorem takes its six words in `env.data`, as `ColImage.lean` does for `ColC`; the docstring now names the data reference.

Verdict: two minors, both fixed in the docstrings; the statements unchanged.
