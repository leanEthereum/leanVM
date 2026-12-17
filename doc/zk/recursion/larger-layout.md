# Fitting a large batch in the VM

**Design notes. No execution theorem yet.** Consider `2^22` calls, a memory of `2^27` words and a stack of log size 30. The columns of the permutation table together with `q_keccak` take `99·2^22` base entries. Memory takes `4·2^27`. This leaves `29·2^22` for bytecode counts and the other tables. The WHIR lane length is `L=2^24`. The input and middle state occupy separate groups of lanes. Their opened symbols are extra linear measurements that must be included in a proof.

## Reducing the memory cost

A full even call needs thirteen input words and writes thirteen. The two-word mode leaves the same virtual output and reduction but writes just two words. The first two output cells are mandatory. This follows from `flushes_keccak` in `crates/verifier/src/layout.rs`. Use full calls for the actual work. For dummy calls the two-word mode would take fifteen words per call if all their inputs were independent. In the [linear construction](linear.md) an edge can change just one cell. Each copy of an edge can use the same addresses for the unchanged groups of input cells. A changed cell in a contiguous group can still require its whole group, up to four cells. Thus a switch copy can cost six memory words plus a shared constant part. Full calls for some subgroups remain possible. With fixed public flags the table checks on the hash data are linear in the virtual values. The additional control dependence and the new claims still need a complete list.

The earlier [unused-memory argument](passive.md) uses seven entire unused sectors of length `L`. A possible extension uses five whole sectors and a common starting interval of each of two more. In the zero quartic calculation, for four ordinary children the saving from five sectors is ten field dimensions and the cost of the two word tests on each child is eight. The five sectors alone would be short for the nonzero quartic bound as written. There one can use some blocks of seven, and for the rest use the following observation. For any finite linear output `G` and any complex phase `h` of modulus one,

`sum_χ |E h χ(G)|² ≤ sum_χ |E χ(G)|²`.

Indeed the left side is the group size times the sum over outputs of the squared absolute masses with the phase. Each is at most the corresponding untwisted squared mass. The inequality also holds for each conditional law. This permits a sparse supply of full blocks. One must redo the joint linear and bus argument for partial sectors before using this estimate.

## Varying a counter without changing a hash input

One candidate for masking upper products is to vary which count is used by a dummy hash access. Consider a known cell and a different cell of the same value. Use one extra read just before the hash and another after it. One reads the target and one the other cell. A fair bit selects the order through two hinted `DEREF` pointers in cell mode, reading into a third fixed equal cell. The readings and the selected hash access have constant values. The final count at each address is fixed. The hash access count changes between two successive values. For an output the initial word can be provided by a hint before the first read. The eventual write must agree. No part of the guest's actual verification relies on this dummy equality.

At a cell used nowhere else, put `X` for the fingerprint without its counter, and `d` for the counter weight. Write `g` for the count generator. The two choices give factor pairs

`(X+d, X+gd)` and `(X+gd, X+g²d)`.

Only the order of the sides depends on the convention. This changes no trajectory. For the hash table the variable column is one count. For the other table there are also the pointers and the access counts. All of these are affine on each isolated pair's bit, as are their linear openings. The changes to their bus products are nonlinear jointly over the bits. A proof needs the distribution of these products at several heights, the lower sumcheck data, the two auxiliary reads themselves and the openings. Unused output positions with the counter fixed to zero cannot use this device unless the corresponding dummy instruction is in a mode that actually writes there.

## Size of the quadratic rank bound

The [large proof](batch.md) charges every nonzero alternating matrix in a pack just two binary ranks. With half as many packs this estimate cannot pay for all lower coefficient choices by the same counting rule. Even with a public test letting us fix the input pairs in advance, one half of a `2^22` batch has only 131072 packs. The earlier count considers differences of rank up to twice the threshold. A [new count](graph-count.md) uses the full rank of each pack. Its arithmetic passes with public rejection for the hash data considered there. It does not include any symbols opened from the extra lanes.

## Current bus candidate

The [two-read construction](paired-reads.md) can use the two cells as targets of two adjacent calls in the same column. The two possible counts exchange places in the hash table. All count products above the leaves then stay fixed. A [calculation for the other two trees](tree-energy.md) covers the products of ten selected blocks and weighted sums within them on that column. It leaves two questions about the rows. First, a proof needs enough independent directions in an opening that uses binary choices. Second, the new dereferences have their own table and memory entries. The comparison cannot reveal their products as side information. A possible saving is to use different values at the two adjacent cells and take them from the independent pairs already used for the pack ranks. This also makes the local values of the dereferences depend on the order.

## Proposed allocation for the extra reads

Increasing the bytecode length to `4M` by padding skipped instructions puts all the extra dereferences in a sector separate from the hash columns. With `M/2` dereference rows and `M/4` multiplication rows their last products have the form in [the last sector](read-products.md). A collision estimate there only needs two different orderings to give different formal products. The arithmetic uses separate averages for the two sides. A [variant of the column calculation](tree-energy.md#using-distinct-values-throughout) allows the pairs to use independent full inputs throughout.
