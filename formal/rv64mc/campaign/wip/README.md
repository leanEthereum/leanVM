# Unfinished proof files

Each file here is a proof module that was being written when the campaign stopped. They sit outside `Rv64mc/` so that the library's build (which builds every file under `Rv64mc/`) ignores them. To resume one, copy it to the same path under `formal/rv64mc/` in your worktree, finish it, and commit it there; delete it here in the same commit.

## `Rv64mc/Proof/Bus/GkrT/ProductsOk.lean`: `verify_gkr_grand_products` (152), the products part

The committed parts of 152 are `Rv64mc/Proof/Bus/GkrT/{Base,Fin,Entry,Head,Shunt,Children,Products}.lean` (they build; the defence `campaign/defences/runW7c3.md`, once copied, describes them): from the entry to the children collected (instruction 202, `DInv k`). This file is the next part's executor run (`pr_ok`, from 202), with its ten leftover goals closed by `sorry`:

1. 850, 856 (residual set, collection niche): `err_ok` with `XInv` (`BaseM` from `hX`).
2. 574 (replay, `checked = 0`): `GInv` (the store `[sp + 0x58] = x21`, `bmf`; the challenges' `VecOk` from `Core`'s with the pointer now read at `sp + 0x58`; `R .x20 = M[sp + 0xe8]` gives `Blk`/`ChOk` from `DInv`).
3. Two `RsPre` goals (`k = 0` from `k <<< 4 = 0` on the `x24 = 0` path; else after `alloc(16 k)`): the header stores at `sp + 0x88..0x98` read by `rdf`/`rdq`, `BufT` of the fresh block (`AllocPost`, `bufT_of_alloc`) or capacity `0`, `BaseM` by `bmf`/`bq_slot` after `base_none` over `alloc`.
4. `alloc`'s size `(ofNat k <<< 4).toNat < 2^63` (`k ≤ 3`).
5. Two impossible paths (`k <<< 4 = 0` with `k ≠ 0`; `k <<< 4 ≠ 0` with `k = 0`): `exfalso` from `k ≤ 3`.
6. Two continuations: 508 (the products' loop, `k ≥ 1`) and 546 (`poly_eval`, `k = 0`). State `QInv k i` (loop head: `x20 = q`, `x23 = k`, `x25 = pp`, `x26 = x27 = i`, `i < k`; `BaseM`, `[0x30]`, `[0x68]`, the challenges' words at `0x60`/`0x58`/`0x18`, `[0x8] = k <<< 4`, `Blk q 96`, `ChOk q k`, the products' block `q + 96 ≤ pp`, `pp + 16 k ≤ NEXT`, aligned) and `PeInv k` (at 546: `x26 = k`, the products `OwnSlice`), replace `hG` by three continuations, and prove the loop (`Total.loop` at 508, measure `k - i`, with the fold over child `i` at 532, measure `len - j`, `E::mul` through `EMulT.specT`, reads in the child's buffer from `ChOk`'s `BufT`, stores at `pp + 16 i`) and the `poly_eval` part (546 to 574 or `err_ok` 882).

After it: the values part (287 to 367/373: `grind_check`, `samples` with a sealed `SamplesT` wrapper, the shunt over `multilinear_eval` (172) with a wrapper like `ss_sealed`, its collect loop as `ch_loop`), the tail (367/373: residual and niche checks, `concat` (110), back to `HInv` or `okr_ok`), the layer loop (`Total.loop` at 162, measure `layer`, step `2 - layer % 2 ≤ layer`), `total`, the `Table` instance, the ledger row and obligations.
