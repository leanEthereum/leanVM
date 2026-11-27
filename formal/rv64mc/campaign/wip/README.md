# Unfinished proof files

Each file here is a proof module that was being written when the campaign stopped. They sit outside `Rv64mc/` so that the library's build (which builds every file under `Rv64mc/`) ignores them. To resume one, copy it to the same path under `formal/rv64mc/` in your worktree, finish it, and commit it there; delete it here in the same commit.

## `verify_gkr_grand_products` (152): what is left

The committed parts of 152 are `Rv64mc/Proof/Bus/GkrT/{Base,Fin,Entry,Head,Shunt,Children,Products,ProductsOk}.lean` (they build; the defence `campaign/defences/runW7c3.md`, once copied, describes them): from the entry to the products' loop head (instruction 254, `QInv k q pp 0`) or `poly_eval` with no children (273, `PeInv`), with the replay's skip to 287 (`GInv`) and the error paths done (`ProductsOk.pr_ok`).

Left: the products' loop (`Total.loop` at 254, measure `k - i`, with the fold over child `i` at 266, measure `len - j`, `E::mul` through `EMulT.specT`, reads in the child's buffer from `ChOk`'s `BufT`, stores at `pp + 16 i`), the `poly_eval` part (273 to 287 or `err_ok` 441); the values part (287 to 367/373: `grind_check`, `samples` with a sealed `SamplesT` wrapper, the shunt over `multilinear_eval` (172) with a wrapper like `ss_sealed`, its collect loop as `ch_loop`), the tail (367/373: residual and niche checks, `concat` (110), back to `HInv` or `okr_ok`), the layer loop (`Total.loop` at 81, measure `layer`, step `2 - layer % 2 ≤ layer`), `total`, the `Table` instance, the ledger row and obligations. (Template labels here; program counter = 2 * label.)
