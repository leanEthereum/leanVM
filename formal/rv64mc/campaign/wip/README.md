# Unfinished proof files

Each file here is a proof module that was being written when the campaign stopped. They sit outside `Rv64mc/` so that the library's build (which builds every file under `Rv64mc/`) ignores them. To resume one, copy it to the same path under `formal/rv64mc/` in your worktree, finish it, and commit it there; delete it here in the same commit.

## `verify_gkr_grand_products` (152): what is left

The committed parts of 152 are `Rv64mc/Proof/Bus/GkrT/{Base,Fin,Entry,Head,Shunt,Children,Products,ProductsOk,ProductsLoop,Values,ValuesOk}.lean` (they build; the defence `campaign/defences/runW7c3.md`, once copied, describes them): from the entry to the values' part (instruction 287, `GInv`), with the error paths done (`ProductsLoop.prod_ok` from 202), and the values' first part (`ValuesOk.va_ok`: 287 to the values' loop head 351, `VInv`, or no values at 378, `TInv`).

Left: the values' loop at 351 (`Total.loop`, measure `k - t`, `se_sealed` at `S = sp + 0x120`, `H = sp + 0x88` (kS 288, kH 136), the push at 345 into the 64-byte block, the `reserve` branch refuted since `t + 1 < 4`; the exits through 373 to `TInv` or `err_ok` 870/872), the tail (367/373: residual and niche checks, `concat` (110), back to `HInv` or `okr_ok`), the layer loop (`Total.loop` at 81, measure `layer`, step `2 - layer % 2 ≤ layer`), `total`, the `Table` instance, the ledger row and obligations. (Template labels here; program counter = 2 * label.)
