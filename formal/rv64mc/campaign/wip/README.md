# Unfinished proof files

Each file here is a proof module that was being written when the campaign stopped. They sit outside `Rv64mc/` so that the library's build (which builds every file under `Rv64mc/`) ignores them. To resume one, copy it to the same path under `formal/rv64mc/` in your worktree, finish it, and commit it there; delete it here in the same commit.

## `verify_gkr_grand_products` (152): what is left

The committed parts of 152 are `Rv64mc/Proof/Bus/GkrT/{Base,Fin,Entry,Head,Shunt,Children,Products,ProductsOk,ProductsLoop,Values}.lean` (they build; the defence `campaign/defences/runW7c3.md`, once copied, describes them): from the entry to the values' part (instruction 287, `GInv`), with the error paths done (`ProductsLoop.prod_ok` from 202), and the values' part's sealed callees (`Values.sa_sealed`, `se_sealed`).

Left: the values part (287 to 367/373: `grind_check`, `samples` with a sealed `SamplesT` wrapper, the shunt over `multilinear_eval` (172) with a wrapper like `ss_sealed`, its collect loop as `ch_loop`), the tail (367/373: residual and niche checks, `concat` (110), back to `HInv` or `okr_ok`), the layer loop (`Total.loop` at 81, measure `layer`, step `2 - layer % 2 ≤ layer`), `total`, the `Table` instance, the ledger row and obligations. (Template labels here; program counter = 2 * label.)
