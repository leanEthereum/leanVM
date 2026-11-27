# Unfinished proof files

Each file here is a proof module that was being written when the campaign stopped. They sit outside `Rv64mc/` so that the library's build (which builds every file under `Rv64mc/`) ignores them. To resume one, copy it to the same path under `formal/rv64mc/` in your worktree, finish it, and commit it there; delete it here in the same commit.

## `verify_gkr_grand_products` (152): what is left

The committed parts of 152 are `Rv64mc/Proof/Bus/GkrT/{Base,Fin,Entry,Head,Shunt,Children,Products,ProductsOk,ProductsLoop,Values,ValuesOk,ValuesLoop,Tail}.lean` (they build; the defence `campaign/defences/runW7c3.md`, once copied, describes them): from the entry to the loop's head and the whole layer loop (`Tail.lp_loop` at 81, chaining `hd_ok`, `c1_ok`, `ch_loop`, `ProductsLoop.prod_ok`, `ValuesLoop.val_ok`, `Tail.tl_ok`).

Left: `total` (the prologue to `EInv` at 14, `ent_ok`, `lp_loop`, `fin_ok`), the `Table` instance, the ledger row and obligations. (Template labels here; program counter = 2 * label.)
